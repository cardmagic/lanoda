# lanoda

lanoda independently type-checks small Lean 4 NDJSON 3.1.0 exports.
The checker is written in [Lucash](https://github.com/lucash-org/lucash)
with gradual typing. It runs without Lean, a separate JSON parser or a solver.

The examples cover polymorphic reflexivity, composition of implications and
a theorem about `Nat.succ`. They range from 1.8 to 6.8 KB. This experimental
subset cannot check full Mathlib or multi-GB exports.

## Run from a checkout

Use Lucash 0.5.0. Check that `lucash`, `lsc`, `lv` and `lvx` on your PATH come
from the same installation. Run these commands from the repository root.

```sh
lucash --version
lv sync
lv run bin/lanoda.lsh --file fixtures/nat.ndjson --verbose
```

`lv sync` installs the locked test dependency, [lest](https://github.com/lucash-org/lest).
The CLI also runs directly from the checkout. The package has no published tag.
Lucash 0.5 reads `lucash.toml`. The accompanying `lucash.json` mirrors the entry points.

```console
$ lucash bin/lanoda.lsh --verbose fixtures/nat.ndjson
Checked def keep
Checked thm keepSuccessor
Checked 1 theorem(s), 0 axiom assumption(s)
$ lucash bin/lanoda.lsh fixtures/eq_refl.ndjson
Checked 1 theorem(s), 0 axiom assumption(s)
$ lucash bin/lanoda.lsh fixtures/broken.ndjson
lanoda: unbound variable 0 at expression 1
$ echo $?
1
```

Pass one path, optionally with `--file`. Use `--verbose` for declaration names
and `--fuel N` to limit kernel work (default 50,000, maximum 999,999).
The parser reads the export into memory before this budget starts.
Exit 0 means the supported declarations passed. Check the theorem and
assumption counts. An export containing only definitions can pass with zero
theorems. Exit 1 signals a rejected file, missing input path on disk or an
exhausted budget. Exit 2 signals a usage error or a Lucash type or contract error,
including malformed JSON.

## What a successful check means

* The parser checks the format header, sequential table indices and backward
  references. Names and universes start at 1 with implicit anonymous and zero
  entries. Expressions start at 0.
* In declaration order, the checker validates types and checks the inferred type
  of each body against its declaration. A theorem must state a proposition.
  A definition enters the unfolding environment only after its body passes.
  Opaque values and theorem proofs stay opaque.
* The kernel uses de Bruijn variables, capture-avoiding substitution and
  weak-head reduction of lambda applications, definitions and lets (β, δ, ζ).
  It compares reduced terms structurally, ignoring binder names and visibility.
  It compares universe levels by splitting parameters into zero and positive
  cases and comparing maxima of successor offsets. A comparison supports
  up to six distinct parameters.
* The only supported inductive groups are `Eq` and `Nat`. Built-in signatures
  constrain the types and constructors. The checker ignores recursor rules
  and redundant metadata and never registers those recursors. It does not
  implement general inductives, recursion, projections, quotients, string
  literals, η reduction or proof irrelevance. Valid Lean exports can fail.
* **Axioms are assumptions.** Only `propext`, `Classical.choice` and `Quot.sound`
  can be admitted. The checker validates that the supplied type is well-formed
  and reports the name and type index on stderr. It does not authenticate the
  type against Lean's standard library. Inspect any reported assumptions.
  All three positive examples use zero axioms.
* The input subset uses ordinary name components, decimal natural literals,
  indices of up to eight decimal digits and bounded recursion. Use trusted small files.
  This is an experimental checker, unsuitable as a security boundary.

## Check the checker

```sh
lucash scripts/self-check.lsh
```

This runs `lsc --level strong` on every source and test file and executes the
full suite with `lvx lest tests`. For a focused run use `lucash tests/tc.test.lsh`.

| Property | Evidence on Lucash 0.5.0 |
| --- | --- |
| Function and contract types, literal preconditions | Static checks by `lsc` |
| Child indices, positive fuel, axiom names | Runtime contracts in `src/guards.lsh` |
| Shift and decrement bounds | Runtime contracts in `src/debruijn.lsh` on the computed indices |
| Substitution, level comparison, reduction and proof checking | Positive and negative tests |
| Z3 proofs | Unavailable on 0.5.0 |

The last line of a successful 0.5.0 self-check reads
`Static proof unavailable with lsc 0.5.0. Strong checks and runtime tests passed.`

For a future `lsc` with `--verify`, install Z3 and run
`lucash scripts/self-check.lsh --require-verify`. This mode fails if verification
is unavailable. It requests `lsc --level strong --verify src/guards.lsh src/debruijn.lsh`,
then inverts a postcondition in a temporary copy and requires a counterexample.
This path awaits a compatible release. Even a successful guard proof would cover
only those contracts. CI uses 0.5.0 by default and accepts a different release
tag for the verification run.

## Reproduce the fixtures

The [3.1.0 format](https://github.com/leanprover/lean4export/blob/v4.34.0/format_ndjson.md)
fixtures come from `fixtures/Samples.lean` using Lean 4.34.0 and
[lean4export v4.34.0](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680).
With that Lean toolchain available, run from the lanoda checkout.

```sh
fixtures="$PWD/fixtures"
work="$(mktemp -d)"
git clone --depth 1 --branch v4.34.0 https://github.com/leanprover/lean4export "$work/export"
cd "$work/export"
lake build
cp "$fixtures/Samples.lean" .
lean -o Samples.olean Samples.lean
for theorem in reflexive keepSuccessor composeProof; do
  LEAN_PATH=. lake env .lake/build/bin/lean4export Samples -- "$theorem" > "$theorem.ndjson"
done
cmp reflexive.ndjson "$fixtures/eq_refl.ndjson"
cmp keepSuccessor.ndjson "$fixtures/nat.ndjson"
cmp composeProof.ndjson "$fixtures/composition.ndjson"
```

`broken.ndjson` changes the reflexivity theorem's proof index from 52 to 51,
removing the outer binder. The remaining small parser and axiom cases are
synthetic.
