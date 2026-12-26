import Lanoda
open Lanoda

instance : Inhabited Level := ⟨.zero⟩
instance : Inhabited Expr := ⟨.sort .zero⟩
instance : Inhabited Decl := ⟨.ax 0 [] default⟩

abbrev Gen := StateM Nat

def pick (n : Nat) : Gen Nat := do
  let s := ((← get) * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
  set s
  return (s >>> 33) % n

partial def genLevel (d : Nat) : Gen Level := do
  match ← pick (if d = 0 then 3 else 6) with
  | 0 => return .zero
  | 1 | 2 => return .param (1 + (← pick 2))
  | 3 => return .succ (← genLevel (d - 1))
  | 4 => return .max (← genLevel (d - 1)) (← genLevel (d - 1))
  | _ => return .imax (← genLevel (d - 1)) (← genLevel (d - 1))

partial def genExpr (d scope : Nat) (defined : Bool) : Gen Expr := do
  let leaf : Gen Expr := do
    if scope > 0 && (← pick 4) != 0 then return .bvar (← pick scope)
    if defined && (← pick 3) == 0 then return .const 3 [← genLevel 1, ← genLevel 1]
    return .sort (← genLevel 2)
  if d = 0 then leaf else
  match ← pick 9 with
  | 0 => leaf
  | 1 | 2 => return .lam (← genExpr (d - 1) scope defined) (← genExpr (d - 1) (scope + 1) defined)
  | 3 | 4 => return .pi (← genExpr (d - 1) scope defined) (← genExpr (d - 1) (scope + 1) defined)
  | 5 =>
    let t ← genExpr (d - 1) scope defined
    let b ← genExpr (d - 1) (scope + 1) defined
    return .letE t b (← genExpr (d - 1) scope defined)
  | 6 =>
    let A ← genExpr (d - 1) scope defined
    return .app (.lam A (← genExpr (d - 1) (scope + 1) defined)) (← genExpr (d - 1) scope defined)
  | _ => return .app (← genExpr (d - 1) scope defined) (← genExpr (d - 1) scope defined)

structure Out where
  lines : Array String := #[]
  levels : Nat := 1
  exprs : Nat := 0

abbrev Emit := StateM Out

def row (s : String) : Emit Unit := modify fun o => { o with lines := o.lines.push s }

def emitLevel : Level → Emit Nat
  | .zero => return 0
  | .param n => next s!"\"param\":{n}"
  | .succ a => do next s!"\"succ\":{← emitLevel a}"
  | .max a b => do next s!"\"max\":[{← emitLevel a},{← emitLevel b}]"
  | .imax a b => do next s!"\"imax\":[{← emitLevel a},{← emitLevel b}]"
where next (body : String) : Emit Nat := do
  let i := (← get).levels
  row s!"\{\"il\":{i},{body}}"
  modify fun o => { o with levels := i + 1 }
  return i

partial def emitExpr (e : Expr) : Emit Nat := do
  let body ← match e with
    | .bvar i => pure s!"\"bvar\":{i}"
    | .sort l => do pure s!"\"sort\":{← emitLevel l}"
    | .const c ls => do pure s!"\"const\":\{\"name\":{c},\"us\":[{",".intercalate ((← ls.mapM emitLevel).map toString)}]}"
    | .app f a => do pure s!"\"app\":\{\"fn\":{← emitExpr f},\"arg\":{← emitExpr a}}"
    | .lam d b => do pure s!"\"lam\":\{\"binderInfo\":\"default\",\"name\":0,\"type\":{← emitExpr d},\"body\":{← emitExpr b}}"
    | .pi d b => do pure s!"\"forallE\":\{\"binderInfo\":\"default\",\"name\":0,\"type\":{← emitExpr d},\"body\":{← emitExpr b}}"
    | .letE t b v => do pure s!"\"letE\":\{\"name\":0,\"nondep\":false,\"type\":{← emitExpr t},\"body\":{← emitExpr b},\"value\":{← emitExpr v}}"
  let i := (← get).exprs
  row s!"\{\"ie\":{i},{body}}"
  modify fun o => { o with exprs := i + 1 }
  return i

def emitDecl : Decl → Emit Unit
  | .defn c us A v => do
    let a ← emitExpr A; let b ← emitExpr v
    row s!"\{\"def\":\{\"all\":[{c}],\"hints\":\"abbrev\",\"levelParams\":{us},\"name\":{c},\"safety\":\"safe\",\"type\":{a},\"value\":{b}}}"
  | .thm c us A v => do
    let a ← emitExpr A; let b ← emitExpr v
    row s!"\{\"thm\":\{\"all\":[{c}],\"levelParams\":{us},\"name\":{c},\"type\":{a},\"value\":{b}}}"
  | .opaque c us A v => do
    let a ← emitExpr A; let b ← emitExpr v
    row s!"\{\"opaque\":\{\"all\":[{c}],\"isUnsafe\":false,\"levelParams\":{us},\"name\":{c},\"type\":{a},\"value\":{b}}}"
  | .ax .. => pure ()

def fuel := 60
def params := [1, 2]

partial def inferable (E : Env) (defined : Bool) : Gen (Expr × Expr) := do
  let v ← genExpr 4 0 defined
  match infer lanodaLevels E params fuel [] v with
  | some T => return (v, T)
  | none => inferable E defined

def declaration (E : Env) (c : Nat) (defined : Bool) : Gen Decl := do
  let (v, T) ← inferable E defined
  let A ← match ← pick 5 with
    | 0 => return .defn c params (← genExpr 3 0 defined) v
    | 1 => pure (← inferable E defined).2
    | 2 => pure (.app (.lam (.sort (← genLevel 2)) (.bvar 0)) T)
    | 3 => pure (.letE (.sort (.succ .zero)) (T.lift 1 0) (.sort .zero))
    | _ => pure T
  match ← pick 4 with
  | 0 => return .thm c params A v
  | 1 => return .opaque c params A v
  | _ => return .defn c params A v

def meta1 := "{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"},\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"githash\":\"0\",\"version\":\"4.34.0\"}}}"

def main (args : List String) : IO Unit := do
  let [dir, count, seed] := args | throw (.userError "usage: DIR COUNT SEED")
  let mut state := seed.toNat!
  for i in [0:count.toNat!] do
    let ((v, T), s1) := (inferable .empty false).run state
    let first := Decl.defn 3 params T v
    let E := (checkDecl lanodaLevels (fun _ _ _ => false) fuel .empty first).getD .empty
    let (second, s2) := (declaration E 4 (E 3).isSome).run s1
    state := s2
    let ds := [first, second]
    let verdict := (checkAll lanodaLevels (fun _ _ _ => false) fuel .empty ds).isSome
    let names := ["u", "v", "first", "second"].mapIdx fun j n =>
      s!"\{\"in\":{j + 1},\"str\":\{\"pre\":0,\"str\":\"{n}\"}}"
    let (_, out) := (ds.forM emitDecl).run {}
    let tag := if verdict then "accept" else "reject"
    IO.FS.writeFile s!"{dir}/{i}.{tag}.ndjson"
      ("\n".intercalate (meta1 :: names ++ out.lines.toList) ++ "\n")
