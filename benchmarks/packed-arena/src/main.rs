//! Experimental packed structural arena, not a proof checker. It handles
//! metadata derivation and closed DAG lifts only; it never validates a proof.
use serde_json::Value;
use std::collections::HashMap;
use std::fs::File;
use std::io::{self, BufRead, BufReader, BufWriter, Read, Write};
use std::mem::size_of;

const GENERATED_LIMIT: usize = 65_536;
const REWRITE_LIMIT: usize = 32_768;
const QUERY_LIMIT: usize = 10_000;
const QUERY_BYTES: u64 = 1024 * 1024;
#[repr(u8)]
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
enum Tag {
    Bvar,
    Sort,
    Const,
    Nat,
    Str,
    App,
    Lam,
    Forall,
    Let,
    Proj,
}
impl Tag {
    fn name(self) -> &'static str {
        match self {
            Tag::Bvar => "bvar",
            Tag::Sort => "sort",
            Tag::Const => "const",
            Tag::Nat => "natVal",
            Tag::Str => "strVal",
            Tag::App => "app",
            Tag::Lam => "lam",
            Tag::Forall => "forallE",
            Tag::Let => "letE",
            Tag::Proj => "proj",
        }
    }
}
#[repr(C)]
#[derive(Copy, Clone, Debug)]
struct Expr {
    first: u32,
    second: u32,
    third: u32,
    free_depth: u32,
    tag: Tag,
    has_params: bool,
}
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
struct Key {
    first: u32,
    second: u32,
    third: u32,
    tag: Tag,
}
impl Expr {
    fn key(self) -> Key {
        Key {
            first: self.first,
            second: self.second,
            third: self.third,
            tag: self.tag,
        }
    }
}
struct Arena {
    terms: Vec<Expr>,
    levels: Vec<bool>,
    generated: HashMap<Key, u32>,
    rewrites: HashMap<(u32, u32, u32), u32>,
}
fn number(v: &Value) -> Result<u32, String> {
    v.as_u64()
        .and_then(|n| u32::try_from(n).ok())
        .ok_or_else(|| "expected bounded unsigned index".into())
}
fn reference(v: &Value, len: usize) -> Result<u32, String> {
    let index = number(v)?;
    if (index as usize) >= len {
        Err(format!("reference {index} outside {len}"))
    } else {
        Ok(index)
    }
}
impl Arena {
    fn new() -> Self {
        Self {
            terms: Vec::new(),
            levels: vec![false],
            generated: HashMap::new(),
            rewrites: HashMap::new(),
        }
    }
    fn derive(&self, k: Key, leaf_params: bool) -> Result<Expr, String> {
        let get = |i: u32| {
            self.terms
                .get(i as usize)
                .copied()
                .ok_or_else(|| "bad child".to_string())
        };
        let (free_depth, has_params) = match k.tag {
            Tag::Bvar => (k.first.checked_add(1).ok_or("binder overflow")?, false),
            Tag::Sort | Tag::Const | Tag::Nat | Tag::Str => (0, leaf_params),
            Tag::Proj => {
                let a = get(k.first)?;
                (a.free_depth, a.has_params)
            }
            _ => {
                let a = get(k.first)?;
                let b = get(k.second)?;
                let mut d = a.free_depth.max(if k.tag == Tag::App {
                    b.free_depth
                } else {
                    b.free_depth.saturating_sub(1)
                });
                let mut p = a.has_params || b.has_params;
                if k.tag == Tag::Let {
                    let c = get(k.third)?;
                    d = d.max(c.free_depth);
                    p |= c.has_params;
                }
                (d, p)
            }
        };
        Ok(Expr {
            first: k.first,
            second: k.second,
            third: k.third,
            free_depth,
            tag: k.tag,
            has_params,
        })
    }
    fn read<R: BufRead>(&mut self, reader: R) -> Result<usize, String> {
        let mut names = 1;
        let mut records = 0;
        for line in reader.lines() {
            let line = line.map_err(|e| e.to_string())?;
            records += 1;
            let row: Value =
                serde_json::from_str(&line).map_err(|e| format!("row {records}: {e}"))?;
            if records == 1 {
                if row["meta"]["format"]["version"].as_str() != Some("3.1.0") {
                    return Err("expected NDJSON 3.1.0 header".into());
                }
                continue;
            }
            if let Some(v) = row.get("in") {
                if number(v)? as usize != names {
                    return Err("nonsequential name id".into());
                }
                let part = row
                    .get("str")
                    .or_else(|| row.get("num"))
                    .ok_or("unknown name tag")?;
                reference(&part["pre"], names)?;
                names += 1;
                continue;
            }
            if let Some(v) = row.get("il") {
                if number(v)? as usize != self.levels.len() {
                    return Err("nonsequential level id".into());
                };
                let p = if let Some(v) = row.get("param") {
                    reference(v, names)?;
                    true
                } else if let Some(v) = row.get("succ") {
                    self.levels[reference(v, self.levels.len())? as usize]
                } else if let Some(v) = row.get("max").or_else(|| row.get("imax")) {
                    let pair = v.as_array().ok_or("invalid level pair")?;
                    if pair.len() != 2 {
                        return Err("invalid level pair".into());
                    }
                    let a = reference(&pair[0], self.levels.len())?;
                    let b = reference(&pair[1], self.levels.len())?;
                    self.levels[a as usize] || self.levels[b as usize]
                } else {
                    return Err("unsupported level".into());
                };
                self.levels.push(p);
                continue;
            }
            let Some(v) = row.get("ie") else {
                if ["def", "thm", "opaque", "axiom", "quot", "inductive"]
                    .iter().any(|tag| row.get(*tag).is_some()) {
                    // Declaration payloads are intentionally not validated by
                    // this untrusted benchmark. The verifier remains Lucash.
                    continue;
                }
                return Err(format!("unsupported record at row {records}"));
            };
            if number(v)? as usize != self.terms.len() {
                return Err("nonsequential expression id".into());
            };
            let n = self.terms.len();
            let mut k = Key {
                first: 0,
                second: 0,
                third: 0,
                tag: Tag::Nat,
            };
            let mut params = false;
            if let Some(v) = row.get("bvar") {
                k.tag = Tag::Bvar;
                k.first = number(v)?;
            } else if let Some(v) = row.get("sort") {
                k.tag = Tag::Sort;
                k.first = reference(v, self.levels.len())?;
                params = self.levels[k.first as usize];
            } else if let Some(v) = row.get("const") {
                k.tag = Tag::Const;
                k.first = reference(&v["name"], names)?;
                for universe in v["us"].as_array().ok_or("bad const universes")? {
                    params |= self.levels[reference(universe, self.levels.len())? as usize];
                }
            } else if row.get("natVal").is_some() {
                k.tag = Tag::Nat;
            } else if row.get("strVal").is_some() {
                k.tag = Tag::Str;
            } else if let Some(v) = row.get("app") {
                k.tag = Tag::App;
                k.first = reference(&v["fn"], n)?;
                k.second = reference(&v["arg"], n)?;
            } else if let Some(v) = row.get("proj") {
                k.tag = Tag::Proj;
                k.first = reference(&v["struct"], n)?;
                k.second = reference(&v["typeName"], names)?;
                k.third = number(&v["idx"])?;
            } else if let Some(v) = row
                .get("lam")
                .or_else(|| row.get("forallE"))
                .or_else(|| row.get("letE"))
            {
                k.tag = if row.get("lam").is_some() {
                    Tag::Lam
                } else if row.get("forallE").is_some() {
                    Tag::Forall
                } else {
                    Tag::Let
                };
                k.first = reference(&v["type"], n)?;
                k.second = reference(&v["body"], n)?;
                if k.tag == Tag::Let {
                    k.third = reference(&v["value"], n)?;
                }
            } else {
                return Err(format!("unsupported expression at row {records}"));
            }
            self.terms.push(self.derive(k, params)?);
        }
        if records == 0 {
            return Err("missing header".into());
        }
        Ok(records)
    }
    fn node(&mut self, k: Key) -> Result<u32, String> {
        if let Some(id) = self.generated.get(&k) {
            return Ok(*id);
        }
        let index = u32::try_from(self.terms.len()).map_err(|_| "arena exhausted")?;
        self.terms.push(self.derive(k, false)?);
        if self.generated.len() >= GENERATED_LIMIT {
            self.generated.clear();
        }
        self.generated.insert(k, index);
        Ok(index)
    }
    fn lift(
        &mut self,
        index: u32,
        cutoff: u32,
        amount: u32,
        depth: u32,
        fuel: &mut u64,
    ) -> Result<u32, String> {
        *fuel = fuel.checked_sub(1).ok_or("lift fuel exhausted")?;
        if depth >= 100 {
            return Err("lift depth exceeded".into());
        }
        let term = *self.terms.get(index as usize).ok_or("bad lift index")?;
        if term.free_depth <= cutoff {
            return Ok(index);
        }
        if term.tag == Tag::Bvar {
            let mut k = term.key();
            k.first = k.first.checked_add(amount).ok_or("binder overflow")?;
            return self.node(k);
        }
        let cache = (index, cutoff, amount);
        if let Some(id) = self.rewrites.get(&cache) {
            return Ok(*id);
        }
        let mut k = term.key();
        k.first = self.lift(k.first, cutoff, amount, depth + 1, fuel)?;
        if term.tag != Tag::Proj {
            if term.tag == Tag::Let {
                k.third = self.lift(k.third, cutoff, amount, depth + 1, fuel)?;
            }
            k.second = self.lift(
                k.second,
                if term.tag == Tag::App {
                    cutoff
                } else {
                    cutoff.checked_add(1).ok_or("cutoff overflow")?
                },
                amount,
                depth + 1,
                fuel,
            )?;
        }
        let id = if k == term.key() {
            index
        } else {
            self.node(k)?
        };
        if self.rewrites.len() >= REWRITE_LIMIT {
            self.rewrites.clear();
        }
        self.rewrites.insert(cache, id);
        Ok(id)
    }
}
fn read_queries(reader: impl Read) -> Result<String, String> {
    let mut text = String::new();
    reader
        .take(QUERY_BYTES + 1)
        .read_to_string(&mut text)
        .map_err(|e| e.to_string())?;
    if text.len() as u64 > QUERY_BYTES {
        return Err("query file exceeds byte limit".into());
    }
    Ok(text)
}
fn query_unsigned(text: &str) -> Result<u32, String> {
    if text.is_empty() || text.len() > 10 || !text.bytes().all(|byte| byte.is_ascii_digit()) {
        return Err("invalid query".into());
    }
    text.parse().map_err(|_| "invalid query".into())
}
fn parse_queries(text: &str, initial: usize) -> Result<Vec<[u32; 3]>, String> {
    if text.lines().count() > QUERY_LIMIT {
        return Err("too many queries".into());
    }
    text.lines().map(|line| {
        let mut fields = line.strip_suffix('\r').unwrap_or(line).split([' ', '\t']).filter(|part| !part.is_empty());
        let (Some(index), Some(cutoff), Some(amount), None) = (fields.next(), fields.next(), fields.next(), fields.next()) else {
            return Err("invalid query".into());
        };
        let row = [query_unsigned(index)?, query_unsigned(cutoff)?, query_unsigned(amount)?];
        if row[2] == 0 || (row[0] as usize) >= initial {
            return Err("invalid query".into());
        }
        Ok(row)
    }).collect()
}
fn bounded_file(path: &str, max: u64, error: &str) -> Result<File, String> {
    let meta = std::fs::metadata(path).map_err(|e| e.to_string())?;
    if !meta.is_file() || meta.len() > max {
        return Err(error.into());
    }
    let file = File::open(path).map_err(|e| e.to_string())?;
    let meta = file.metadata().map_err(|e| e.to_string())?;
    if !meta.is_file() || meta.len() > max {
        return Err(error.into());
    }
    Ok(file)
}
fn run() -> Result<(), String> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let (mode, path, queries) = match args.as_slice() {
        [mode, path] if mode == "metadata" => (mode, path, None),
        [mode, path, queries] if mode == "lift" => (mode, path, Some(queries)),
        _ => return Err("expected metadata INPUT or lift INPUT QUERIES".into()),
    };
    let file = bounded_file(
        path,
        128 * 1024 * 1024,
        "prototype input exceeds 128 MiB or is not a regular file",
    )?;
    let mut arena = Arena::new();
    let records = arena.read(BufReader::new(file))?;
    let initial = arena.terms.len();
    let mut out = BufWriter::new(io::stdout().lock());
    match mode.as_str() {
        "metadata" => {
            for e in &arena.terms {
                writeln!(out, "{}\t{}", e.free_depth, u8::from(e.has_params))
                    .map_err(|e| e.to_string())?;
            }
        }
        "lift" => {
            let file = bounded_file(
                queries.ok_or("expected queries")?,
                QUERY_BYTES,
                "query file exceeds byte limit or is not a regular file",
            )?;
            let text = read_queries(file)?;
            let mut fuel = 10_000_000u64;
            for [index, cutoff, amount] in parse_queries(&text, initial)? {
                let id = arena.lift(index, cutoff, amount, 0, &mut fuel)?;
                writeln!(out, "result\t{id}").map_err(|e| e.to_string())?;
            }
            for e in &arena.terms[initial..] {
                let second = match e.tag {
                    Tag::App | Tag::Lam | Tag::Forall | Tag::Let | Tag::Proj => {
                        e.second.to_string()
                    }
                    _ => String::new(),
                };
                let third = match e.tag {
                    Tag::Let | Tag::Proj => e.third.to_string(),
                    _ => String::new(),
                };
                writeln!(
                    out,
                    "node\t{}\t{}\t{}\t{}\t{}\t{}",
                    e.tag.name(),
                    e.first,
                    second,
                    third,
                    e.free_depth,
                    u8::from(e.has_params)
                )
                .map_err(|e| e.to_string())?;
            }
        }
        _ => return Err("unknown mode".into()),
    }
    out.flush().map_err(|e| e.to_string())?;
    eprintln!("records={records} input_nodes={initial} total_nodes={} bytes_per_node={} arena_capacity_bytes={}",arena.terms.len(),size_of::<Expr>(),arena.terms.capacity()*size_of::<Expr>());
    Ok(())
}
fn main() {
    if let Err(error) = run() {
        eprintln!("prototype: {error}");
        std::process::exit(1)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;
    const HEADER: &str = r#"{"meta":{"format":{"version":"3.1.0"}}}"#;
    fn load(rows: &str) -> Result<Arena, String> {
        let mut arena = Arena::new();
        arena.read(Cursor::new(format!("{HEADER}\n{rows}")))?;
        Ok(arena)
    }
    #[test]
    fn query_contract_is_bounded_and_keeps_final_unterminated_row() {
        assert_eq!(
            parse_queries("000 1 2\r\n0 2 3", 1).unwrap(),
            vec![[0, 1, 2], [0, 2, 3]]
        );
        assert_eq!(parse_queries("0 0 1\r", 1).unwrap(), vec![[0, 0, 1]]);
        for invalid in [
            "0 0 0",
            "1 0 1",
            "0 0 4294967296",
            "0 +1 2",
            "0 1 2 3",
            "0 1 2\0",
            "\n",
        ] {
            assert!(parse_queries(invalid, 1).is_err(), "{invalid:?}");
        }
        assert!(parse_queries(&"0 0 1\n".repeat(QUERY_LIMIT + 1), 1).is_err());
        assert!(read_queries(Cursor::new(vec![b'x'; QUERY_BYTES as usize + 1])).is_err());
    }
    #[test]
    fn generated_cache_admits_new_exact_keys_after_capacity() {
        let mut arena = Arena::new();
        for first in 0..=GENERATED_LIMIT as u32 {
            let key = Key {
                tag: Tag::Bvar,
                first,
                second: 0,
                third: 0,
            };
            assert_eq!(arena.node(key).unwrap(), first);
        }
        let last = Key {
            tag: Tag::Bvar,
            first: GENERATED_LIMIT as u32,
            second: 0,
            third: 0,
        };
        assert_eq!(arena.generated.len(), 1);
        assert_eq!(arena.node(last).unwrap(), GENERATED_LIMIT as u32);
        assert_eq!(arena.terms.len(), GENERATED_LIMIT + 1);
        assert_eq!(arena.terms[1].first, 1);
    }
    #[test]
    fn rewrite_cache_admits_new_exact_keys_after_capacity() {
        let mut arena = load(
            r#"{"ie":0,"bvar":0}
{"ie":1,"app":{"fn":0,"arg":0}}"#,
        )
        .unwrap();
        let mut fuel = 10_000_000;
        let mut last = 0;
        for amount in 1..=REWRITE_LIMIT as u32 + 1 {
            last = arena.lift(1, 0, amount, 0, &mut fuel).unwrap();
        }
        assert_eq!(arena.rewrites.len(), 1);
        let before = fuel;
        assert_eq!(
            arena
                .lift(1, 0, REWRITE_LIMIT as u32 + 1, 0, &mut fuel)
                .unwrap(),
            last
        );
        assert_eq!(fuel, before - 1);
    }
    #[test]
    fn verifies_local_dag_shape_for_metadata_and_lift() {
        let mut arena = load(
            r#"{"in":1,"str":{"pre":0,"str":"u"}}
{"il":1,"param":1}
{"ie":0,"sort":1}
{"ie":1,"bvar":0}
{"ie":2,"bvar":1}
{"ie":3,"lam":{"name":1,"type":0,"body":2,"binderInfo":"default"}}
{"ie":4,"letE":{"name":1,"type":0,"body":1,"value":3,"nondep":false}}
"#,
        )
        .unwrap();
        assert_eq!(arena.terms[3].free_depth, 1);
        assert_eq!(arena.terms[4].free_depth, 1);
        assert!(arena.terms[4].has_params);
        let mut fuel = 100;
        let shifted = arena.lift(4, 0, 1, 0, &mut fuel).unwrap();
        let value = arena.terms[arena.terms[shifted as usize].third as usize];
        assert_eq!(arena.terms[value.second as usize].first, 2);
        assert_eq!(arena.terms[shifted as usize].second, 1); // bound body unchanged
        let repeated = arena.lift(4, 0, 1, 0, &mut fuel).unwrap();
        assert_eq!(shifted, repeated);
        assert_eq!(arena.lift(4, 1, 1, 0, &mut fuel).unwrap(), 4);
    }
    #[test]
    fn rejects_forward_ref_and_exhaustion() {
        assert!(load(r#"{"ie":0,"app":{"fn":0,"arg":0}}"#).is_err());
        assert!(load(r#"{"ie":0,"bvar":4294967295}"#).is_err());
        assert!(load(r#"{"ie":0,"mdata":{}}"#).is_err());
        assert!(load(r#"{"unknown":{}}"#).is_err());
        assert!(Arena::new().read(Cursor::new("")).is_err());
        let mut arena = load(r#"{"ie":0,"bvar":0}"#).unwrap();
        assert!(arena.lift(0, 0, 1, 0, &mut 0).is_err());
    }
}
