#!/usr/bin/env python3
"""Compare the exact published Riemann/GRH challenge against its compact solution.

This SHA-256 structural comparator is a separate acceptance gate, not a type
checker. It does not accept a Lean proof, establish definitional equality for
nonidentical terms, or grant trust to any declaration. Lanoda must still check
all declarations and exact approved axiom types in the solution.
"""
import argparse
from contextlib import contextmanager
import hashlib
import json
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys

TARGETS = frozenset(("riemannHypothesis", "riemannZeta_eq_zero_re",
                     "LFunction_ne_zero_of_half_lt_re", "LFunction_eq_zero_re",
                     "LFunction_eq_zero_re_of_isPrimitive"))
AXIOMS = frozenset(("propext", "Classical.choice", "Quot.sound"))
PINNED = {
    "challenge": ("20eb99a04b40f6afe1b44931e7ee82b15208542517dc588ace9634acffc41694",
                  6_568_062, 6_182_041, 52_173, 354_827_875),
    "solution": ("ab7b4223b9bd748a1aa68bdb63afb6d6264121fc834aadba7ba3d3796c32115b",
                 94_888_225, 93_313_601, 204_583, 5_172_274_528),
}
LEAN_COMMIT = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
MAX_RECORD_BYTES = 16 * 1024 * 1024
DECLARATIONS = ("axiom", "def", "thm", "opaque", "inductive", "quot")
APP = re.compile(rb'^\{"app":\{"arg":(0|[1-9][0-9]*),"fn":(0|[1-9][0-9]*)\},"ie":(0|[1-9][0-9]*)\}\n$')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def uint(value):
    require(type(value) is int and 0 <= value < 2**64, "invalid unsigned integer")
    return struct.pack(">Q", value)


def encoded_text(value):
    require(isinstance(value, str), "expected text")
    data = value.encode("utf-8")
    return uint(len(data)) + data


def qualified_name(*parts):
    digest = sha(b"anonymous")
    for part in parts:
        digest = sha(digest + b"s" + encoded_text(part))
    return digest.hex()


AXIOM_KEYS = frozenset(qualified_name(*name.split(".")) for name in AXIOMS)
PLACEHOLDER_KEY = qualified_name("sorryAx")


def at(buffer, index, count):
    require(type(index) is int and 0 <= index < count, "invalid or forward DAG reference")
    return buffer[32*index:32*(index+1)]


def fields(value, keys):
    require(isinstance(value, dict) and value.keys() == set(keys), "unexpected record fields")
    return value


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "duplicate JSON key")
        result[key] = value
    return result


class Reader:
    """A packed, bounded array of structural digests, never a proof environment."""
    def __init__(self, expression_cap):
        self.expr = bytearray(32 * expression_cap)
        self.expression_cap = expression_cap
        self.expr_count = 0
        self.names = bytearray(sha(b"anonymous"))
        self.name_count = 1
        self.labels = [""]
        self.root_names = {0: ""}
        self.levels = bytearray(sha(b"zero"))
        self.level_count = 1
        self.declarations = {}
        self.member_names = set()
        self.targets = {}
        self.axioms = {}

    def name(self, i):
        return at(self.names, i, self.name_count).hex()

    def E(self, i):
        return at(self.expr, i, self.expr_count)

    def L(self, i):
        return at(self.levels, i, self.level_count)

    def store(self, index, digest):
        require(type(index) is int and index == self.expr_count < self.expression_cap,
                "nonsequential expression or cap exceeded")
        self.expr[32*index:32*(index+1)] = digest
        self.expr_count += 1

    def app(self, index, fn, arg):
        # Fast-path source records have exact, validated integer shape.
        self.store(index, sha(b"A" + self.E(fn) + self.E(arg)))

    def read_name(self, index, tag, v):
        require(type(index) is int and index == self.name_count, "nonsequential name")
        require(tag in ("num", "str"), "unsupported name")
        fields(v, ("pre", "str" if tag == "str" else "i"))
        parent = v["pre"]
        prefix = at(self.names, parent, self.name_count)
        if tag == "str":
            tail = v["str"]
            encoded = b"s" + encoded_text(tail)
            if parent == 0:
                self.root_names[index] = tail
        else:
            tail = f"#{v['i']}"
            encoded = b"n" + uint(v["i"])
        self.names.extend(sha(prefix + encoded))
        self.labels.append(f"{self.labels[parent]}.{tail}" if parent else tail)
        self.name_count += 1

    def read_level(self, index, tag, v):
        require(type(index) is int and index == self.level_count, "nonsequential level")
        if tag == "param":
            require(v != 0, "anonymous universe parameter")
            d = sha(b"p" + at(self.names, v, self.name_count))
        elif tag == "succ":
            d = sha(b"s" + self.L(v))
        elif tag in ("max", "imax"):
            require(isinstance(v, list) and len(v) == 2, "invalid level pair")
            d = sha((b"m" if tag == "max" else b"i") + self.L(v[0]) + self.L(v[1]))
        else:
            raise ValueError("unsupported level")
        self.levels.extend(d)
        self.level_count += 1

    def read_expr(self, index, tag, v):
        if tag == "app":
            fields(v, ("fn", "arg"))
            self.app(index, v["fn"], v["arg"])
            return
        if tag == "sort":
            d = sha(b"S" + self.L(v))
        elif tag == "bvar":
            d = sha(b"B" + uint(v))
        elif tag == "const":
            fields(v, ("name", "us"))
            require(isinstance(v["us"], list), "invalid universe vector")
            d = sha(b"C" + at(self.names, v["name"], self.name_count)
                    + uint(len(v["us"])) + b"".join(self.L(j) for j in v["us"]))
        elif tag in ("lam", "forallE"):
            fields(v, ("name", "type", "body", "binderInfo"))
            self.name(v["name"])
            require(v["binderInfo"] in ("default", "implicit", "strictImplicit", "instImplicit"),
                    "invalid binder annotation")
            d = sha((b"L" if tag == "lam" else b"F") + self.E(v["type"]) + self.E(v["body"]))
        elif tag == "letE":
            fields(v, ("name", "type", "body", "value", "nondep"))
            self.name(v["name"])
            require(type(v["nondep"]) is bool, "invalid let annotation")
            d = sha(b"E" + self.E(v["type"]) + self.E(v["value"]) + self.E(v["body"]))
        elif tag == "proj":
            fields(v, ("typeName", "idx", "struct"))
            d = sha(b"P" + at(self.names, v["typeName"], self.name_count) + uint(v["idx"]) + self.E(v["struct"]))
        elif tag in ("natVal", "strVal"):
            if tag == "natVal":
                require(isinstance(v, str) and re.fullmatch(r"0|[1-9][0-9]*", v), "invalid natural literal")
            d = sha((b"N" if tag == "natVal" else b"T") + encoded_text(v))
        else:
            raise ValueError(f"unsupplied fingerprint rule for {tag}")
        self.store(index, d)

    def normalize_entry(self, entry, theorem=False):
        require(isinstance(entry, dict), "expected declaration entry")
        normalized = {}
        for key, value in entry.items():
            if key in ("name", "induct", "ctor"):
                normalized[key] = self.name(value)
            elif key in ("all", "levelParams", "ctors"):
                require(isinstance(value, list), "expected name vector")
                normalized[key] = [self.name(j) for j in value]
            elif key in ("type", "rhs", "value"):
                d = self.E(value).hex()
                if key != "value" or not theorem:
                    normalized[key] = d
            elif key == "rules":
                require(isinstance(value, list), "expected rule vector")
                normalized[key] = [self.normalize_entry(fields(rule, ("ctor", "nfields", "rhs"))) for rule in value]
            elif key in ("cidx", "numFields", "numParams", "numIndices", "numNested", "numMinors", "numMotives", "nfields"):
                uint(value)
                normalized[key] = value
            elif key in ("isUnsafe", "isRec", "isReflexive", "k"):
                require(type(value) is bool, "invalid boolean metadata")
                normalized[key] = value
            elif key in ("safety", "hints", "kind"):
                normalized[key] = value
            else:
                raise ValueError(f"unsupported declaration field {key}")
        return normalized

    def read_decl(self, tag, v, row):
        if tag == "inductive":
            fields(v, ("types", "ctors", "recs"))
            require(isinstance(v["types"], list) and v["types"], "empty inductive group")
            index = v["types"][0]["name"]
            normalized = {}
            members = []
            shapes = {
                "types": ("name", "levelParams", "type", "numParams", "numIndices", "all", "ctors", "numNested", "isRec", "isUnsafe", "isReflexive"),
                "ctors": ("name", "levelParams", "type", "induct", "cidx", "numParams", "numFields", "isUnsafe"),
                "recs": ("name", "levelParams", "type", "all", "numParams", "numIndices", "numMotives", "numMinors", "rules", "k", "isUnsafe"),
            }
            for group, shape in shapes.items():
                require(isinstance(v[group], list), "expected inductive vector")
                normalized[group] = [self.normalize_entry(fields(x, shape)) for x in v[group]]
                members += [self.name(x["name"]) for x in v[group]]
        else:
            shapes = {
                "def": ("name", "type", "value", "levelParams", "all", "safety", "hints"),
                "thm": ("name", "type", "value", "levelParams", "all"),
                "opaque": ("name", "type", "value", "levelParams", "all", "isUnsafe"),
                "axiom": ("name", "type", "levelParams", "isUnsafe"),
                "quot": ("name", "type", "levelParams", "kind"),
            }
            fields(v, shapes[tag])
            index = v["name"]
            members = [self.name(index)]
            normalized = self.normalize_entry(v, tag == "thm")
            if tag == "axiom":
                self.axioms[self.name(index)] = self.labels[index]
            if tag == "thm" and self.root_names.get(index) in TARGETS:
                self.targets[self.root_names[index]] = normalized["type"]
        require(len(members) == len(set(members)) and not self.member_names.intersection(members),
                "duplicate declaration member")
        self.member_names.update(members)
        key = self.name(index)
        signature = sha(json.dumps([tag, normalized], separators=(",", ":"), sort_keys=True,
                                   ensure_ascii=False).encode()).hex()
        self.declarations[key] = (self.labels[index], tag, signature, row)

    def record(self, raw, row):
        match = APP.match(raw)
        if match:
            arg, fn, index = map(int, match.groups())
            self.app(index, fn, arg)
            return
        v = json.loads(raw, object_pairs_hook=unique_object)
        require(isinstance(v, dict), "invalid record")
        if len(v) == 1 and next(iter(v)) in DECLARATIONS:
            tag, value = next(iter(v.items()))
            self.read_decl(tag, value, row)
            return
        for key, reader in (("in", self.read_name), ("il", self.read_level), ("ie", self.read_expr)):
            if key in v and len(v) == 2:
                tag = next(k for k in v if k != key)
                reader(v[key], tag, v[tag])
                return
        raise ValueError("unsupported record")


def scan(source, expected):
    expected_hash, rows, exprs, decls, expected_bytes = expected
    reader = Reader(exprs)
    digest = hashlib.sha256()
    row = 0
    byte_count = 0
    for row, raw in enumerate(iter(lambda: source.readline(MAX_RECORD_BYTES + 1), b""), 1):
        byte_count += len(raw)
        require(len(raw) <= MAX_RECORD_BYTES and byte_count <= expected_bytes, "byte cap exceeded")
        require(row <= rows, "record cap exceeded")
        digest.update(raw)
        if row == 1:
            header = json.loads(raw, object_pairs_hook=unique_object)
            require(isinstance(header, dict)
                    and isinstance(header.get("meta"), dict)
                    and isinstance(header["meta"].get("format"), dict)
                    and isinstance(header["meta"].get("lean"), dict)
                    and header["meta"]["format"].get("version") == "3.1.0"
                    and header["meta"]["lean"].get("githash") == LEAN_COMMIT,
                    "unexpected pinned export header")
        else:
            reader.record(raw, row)
    require(digest.hexdigest() == expected_hash and row == rows and reader.expr_count == exprs
            and len(reader.declarations) == decls and byte_count == expected_bytes, "pinned digest or counts do not match")
    return {"declarations": reader.declarations, "member_names": reader.member_names,
            "targets": reader.targets, "axioms": reader.axioms}


def compare(challenge, solution):
    require(set(challenge["axioms"]) == AXIOM_KEYS | {PLACEHOLDER_KEY}, "unexpected challenge axiom inventory")
    require(set(solution["axioms"]) == AXIOM_KEYS, "unexpected solution axiom inventory")
    require(PLACEHOLDER_KEY not in solution["member_names"], "unexpected solution placeholder declaration")
    require(set(challenge["targets"]) == set(solution["targets"]) == TARGETS, "missing theorem target")
    matches = {key: challenge["targets"][key] == solution["targets"][key] for key in sorted(TARGETS)}
    missing, different, excluded = [], [], []
    matched = 0
    for key, (name, tag, digest, row) in challenge["declarations"].items():
        if key == PLACEHOLDER_KEY and tag == "axiom":
            excluded.append(name)
        elif key not in solution["declarations"]:
            missing.append({"name": name, "kind": tag, "challenge_row": row})
        elif digest != solution["declarations"][key][2]:
            different.append({"name": name, "kind": tag, "challenge_row": row,
                              "solution_row": solution["declarations"][key][3]})
        else:
            matched += 1
    require(excluded == ["sorryAx"], "challenge placeholder exclusion mismatch")
    passed = all(matches.values()) and not missing and not different
    return {"structural_match": passed, "proof_verified": False, "target_types": matches,
            "challenge_declarations": len(challenge["declarations"]),
            "solution_declarations": len(solution["declarations"]), "matching_declarations": matched,
            "excluded": excluded, "missing": missing, "different": different,
            "solution_axiom_names": sorted(solution["axioms"].values())}


@contextmanager
def source(path):
    if path.suffix != ".zst":
        with path.open("rb") as stream:
            yield stream
        return
    zstd = shutil.which("zstd")
    require(zstd is not None, "zstd executable required for compressed exports")
    with subprocess.Popen([zstd, "-dc", "--", str(path.resolve())], stdout=subprocess.PIPE) as process:
        try:
            yield process.stdout
            require(process.wait() == 0, "decompression failed")
        finally:
            if process.poll() is None:
                process.terminate()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("challenge", type=Path)
    parser.add_argument("solution", type=Path)
    args = parser.parse_args()
    try:
        with source(args.challenge) as stream:
            challenge = scan(stream, PINNED["challenge"])
        with source(args.solution) as stream:
            solution = scan(stream, PINNED["solution"])
        report = compare(challenge, solution)
    except (ValueError, OSError, KeyError, TypeError, OverflowError) as error:
        print(f"comparison failed: {error}", file=sys.stderr)
        return 1
    print(json.dumps(report, indent=2))
    return 0 if report["structural_match"] else 1


if __name__ == "__main__":
    sys.exit(main())
