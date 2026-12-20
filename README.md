# lanoda

lanoda independently type-checks small Lean 4 NDJSON 3.1.0 exports.
The checker is written in [Lucash](https://github.com/lucash-org/lucash)
with gradual typing. It runs without Lean, a separate JSON parser or a solver.

The examples cover polymorphic reflexivity, composition of implications,
natural numerals and a small set of Prelude inductives. The checked-in real
exports range from 1.3 to 11.3 KB. This experimental subset cannot check full
Mathlib or multi-GB exports.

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
* Supported inductive groups are `Eq`, `Nat`, `True`, `False`, `Bool`, `And`,
  `Iff`, `Nonempty` and `OfNat`. The checker validates the exact types and
  constructor signatures, rejects repeated/reserved declarations and never
  registers recursors or their rules. The only implemented projection is field
  0 of the validated `OfNat` structure, used by Lean's elaborated natural
  numerals. Other projections, general inductives, recursion, quotients,
  string literals, metadata expressions, η reduction and proof irrelevance
  are unsupported. The parser reports unsupported records explicitly.
  Valid Lean exports can fail.
* **Axioms are assumptions.** The checker pins the exact Lean 4.34.0 signatures
  of `propext`, `Classical.choice` and `Quot.sound`, including the number and
  positions of universe parameters. It compares expression structure and
  universe arguments, not just names; binder names and the name of the one
  bound universe parameter may differ. It also checks the admitted type and
  reports the name and type index on stderr. `propext` and `Classical.choice`
  can be admitted; even a matching `Quot.sound` is rejected because the
  quotient primitives are not implemented. Inspect all reported assumptions.
* The input subset uses ordinary name components, decimal natural literals,
  indices of up to eight decimal digits, numeric name components of up to ten
  digits (including Lean's hygienic binder names), and bounded kernel work.
  Use small files; this experimental checker is unsuitable as a security
  boundary or a replacement for Lean's kernel.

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
| Exact axiom/primitive signatures and restricted projections | Runtime checks and positive and adversarial negative tests; not statically proven |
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

The additional audit fixtures in `fixtures/Audit.lean` are produced by the
same exact Lean and exporter versions. They cover real hygienic names,
numerals, Prelude inductives and valid axiom signatures, as well as deliberately
unsupported constructs. From the exporter checkout used above:

```sh
cp "$fixtures/Audit.lean" .
lean -o Audit.olean Audit.lean
for declaration in unusedBinder zeroEq succEq trueTrivial falseIdentity boolRefl andIntro iffIntro usePropext choiceWitness quotientSound projectionRefl; do
  LEAN_PATH=. lake env .lake/build/bin/lean4export Audit -- "$declaration" > "audit-$declaration.ndjson"
  cmp "audit-$declaration.ndjson" "$fixtures/audit-$declaration.ndjson"
done
LEAN_PATH=. lake env .lake/build/bin/lean4export Audit -- stringRefl > audit-stringRefl.ndjson
```

The last export is much larger and is not checked in. Lanoda rejects it;
the tests also exercise a small explicit `strVal` record and a forged
`propext` axiom intended to prove an arbitrary proposition.

## License

[MIT](LICENSE).
