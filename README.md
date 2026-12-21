# lanoda

lanoda independently type-checks small Lean 4 NDJSON 3.1.0 exports.
The checker is written in a strongly typed bash alternative called [Lucash](https://github.com/lucash-org/lucash).
It runs without Lean, a separate JSON parser or a solver.

The examples cover polymorphic reflexivity, composition of implications,
natural numerals, small inductive families and quotient computations. The
checked-in exports are small, reproducible examples. This experimental subset
cannot check full Mathlib or multi-GB exports.

## Run without a checkout

With Lucash 0.5 or newer installed, use `lvx` to run the released checker
without cloning the repository. Download a small real Lean export and check it:

```sh
curl -fsSLo example.ndjson https://raw.githubusercontent.com/lucash-org/lanoda/v0.1.0/fixtures/eq_refl.ndjson
lvx gh:lucash-org/lanoda@0.1.0 --file example.ndjson
```

Expected output:

```text
Checked 1 theorem(s), 0 axiom assumption(s)
```

The version is pinned. The first run fetches and checks the package against
Lucash's checksum log; subsequent runs can use the cached package. Pass your
own export path in place of `example.ndjson`.

## Run from a checkout

Use Lucash 0.5.0. Check that `lucash`, `lsc`, `lv` and `lvx` on your PATH come
from the same installation. Run these commands from the repository root.

```sh
lucash --version
lv sync
lv run bin/lanoda.lsh --file fixtures/nat.ndjson --verbose
```

`lv sync` installs the locked test dependency, [lest](https://github.com/lucash-org/lest).
The CLI also runs directly from the checkout, including unreleased changes.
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
  `Iff`, `Nonempty` and `OfNat`. The checker validates exact types and
  constructor signatures and rejects repeated/reserved declarations. For these fixed
  primitives, exact `Nat.rec`, `Bool.rec`, `Eq.rec` and `False.rec` signatures
  are registered. The first three have built-in checked constructor reductions;
  empty `False` has no computation rule. Exporter-provided rewrite rules are
  ignored. `Eq.ndrec` works as an ordinary checked definition.
* Non-mutual, first-order inductive families are checked independently of their
  names, including universe-conditional results such as `PUnit`. This includes
  empty families, multiple constructors, direct uniform recursion, and indexed
  families such as `Nat.le`. The checker validates parameter/index telescopes,
  constructor field domains and universe bounds, exact ordered original
  parameters, typechecked index arguments, and group identities before
  registering any name. Fields and indices may depend on prior nonrecursive
  fields, but not prior recursive fields. For every family whose result is not
  exactly Prop, field universes must be bounded by the result for all universe
  assignments. Nested/higher-order recursion remains unsupported.
* For a validated nonindexed, always-Type-valued, nonrecursive family having
  exactly one constructor, projections use the checked constructor signature
  and field index for inference. Earlier dependent fields are substituted using
  projections of the same checked receiver. Projections reduce only on the
  fully applied registered constructor; neutral projections remain stuck and
  distinct field indices remain distinct. Examples include `OfNat`, `PProd`,
  `Fin.val`, and dependent record fields. Projections from recursive, indexed
  or conditionally Prop-valued families remain unsupported. Exactly Prop-valued
  single-constructor nonrecursive nonindexed families may expose a checked
  proof-only prefix of fields, never data.
* For independently checked single-family, first-order inductives, Lanoda
  synthesizes the dependent recursor type from validated constructor fields,
  indices, and direct recursive fields. Large elimination is admitted only if
  the checked result is always Type, or empty/singleton elimination satisfies
  the checked field/index restrictions. The supplied signature must match the
  synthesized signature; exported rewrite rules are never used. Checked
  reductions apply the selected minor to fields then induction hypotheses.
* Typed conversion includes proof irrelevance: candidate terms must independently
  check at the same strictly definitionally equal proposition. Context-free
  normalization and inductive/recursor signature matching remain strict.
  Canonical `Eq.rec` also reduces a neutral proof major only when checked
  endpoints agree and the synthesized reflexivity proof has the required type.
  General K reduction, mutual and nested inductive recursors, string literals,
  metadata expressions, and eta reduction remain unsupported. Valid Lean
  exports can fail.
* The four canonical quotient declarations (`Quot`, `Quot.mk`, `Quot.lift`,
  `Quot.ind`) must have exact signatures and universe parameters, be in order,
  and form a complete package. The two eliminators reduce only on an actual
  saturated `Quot.mk` constructor in a well-typed application. Neutral major
  premises remain stuck; no supplied reduction rules are trusted.
* **Axioms are assumptions.** The checker pins the exact Lean 4.34.0 signatures
  of `propext`, `Classical.choice` and `Quot.sound`, including the number and
  positions of universe parameters. It compares expression structure and
  universe arguments, not just names; binder names and the name of the one
  bound universe parameter may differ. It also checks the admitted type and
  reports the name and type index on stderr. All three may be admitted after
  signature and type checks; `Quot.sound` additionally requires the complete
  canonical quotient package. Inspect all reported assumptions.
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
| Exact axiom/primitive signatures, restricted projections and reductions | Runtime checks and positive and adversarial negative tests; not statically proven |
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
numerals, Prelude inductives, valid axiom signatures and a real single-field
structure projection. From the exporter checkout used above:

```sh
cp "$fixtures/Audit.lean" .
lean -o Audit.olean Audit.lean
for declaration in unusedBinder zeroEq succEq trueTrivial falseIdentity boolRefl andIntro iffIntro usePropext choiceWitness quotientSound projectionRefl; do
  LEAN_PATH=. lake env .lake/build/bin/lean4export Audit -- "$declaration" > "audit-$declaration.ndjson"
  cmp "audit-$declaration.ndjson" "$fixtures/audit-$declaration.ndjson"
done
LEAN_PATH=. lake env .lake/build/bin/lean4export Audit -- stringRefl > audit-stringRefl.ndjson
```

The recursor and quotient computation exports use the same toolchain:

```sh
cp "$fixtures/Recursors.lean" "$fixtures/Quotient.lean" .
lean -o Recursors.olean Recursors.lean
lean -o Quotient.olean Quotient.lean
for file in "$fixtures"/rec-*.ndjson "$fixtures"/quot-*.ndjson; do
  leaf="${file##*/}"
  declaration="${leaf#*-}"
  declaration="${declaration%.ndjson}"
  case "$leaf" in rec-*) module=Recursors;; quot-*) module=Quotient;; esac
  LEAN_PATH=. lake env .lake/build/bin/lean4export "$module" -- "$declaration" > "$leaf"
  cmp "$leaf" "$file"
done
```

The generic structure tests include actual single-field and dependent-parameter
structures, plus valid Lean constructs this checker conservatively rejects:

```sh
cp "$fixtures/Structures.lean" .
lean -o Structures.olean Structures.lean
for file in "$fixtures"/struct-*.ndjson; do
  leaf="${file##*/}"
  declaration="${leaf#struct-}"
  declaration="${declaration%.ndjson}"
  LEAN_PATH=. lake env .lake/build/bin/lean4export Structures -- "$declaration" > "$leaf"
  cmp "$leaf" "$file"
done
```

The general family tests include real list and tree constructors, indexed
propositions, dependent index telescopes, `Fin`, `PUnit`, `PProd`, and valid Lean families
outside the supported subset:

```sh
cp "$fixtures/Families.lean" .
lean -o Families.olean Families.lean
for file in "$fixtures"/family-*.ndjson; do
  leaf="${file##*/}"
  declaration="${leaf#family-}"
  declaration="${declaration%.ndjson}"
  LEAN_PATH=. lake env .lake/build/bin/lean4export Families -- "$declaration" > "$leaf"
  cmp "$leaf" "$file"
done
```

The multi-field projection fixtures are reproducible from the same toolchain:

```sh
cp "$fixtures/Projections.lean" .
lean -o Projections.olean Projections.lean
for file in "$fixtures"/proj-*.ndjson; do
  leaf="${file##*/}"
  declaration="${leaf#proj-}"
  declaration="${declaration%.ndjson}"
  LEAN_PATH=. lake env .lake/build/bin/lean4export Projections -- "$declaration" > "$leaf"
  cmp "$leaf" "$file"
done
```

The constructor equality for `Fin.isLt` now checks using typed proof
irrelevance; the regression test verifies the real exported proof.

The independently synthesized recursor fixtures and exact empty-proposition
elimination fixtures are reproducible from the same toolchain:

```sh
cp "$fixtures/GenericRecursors.lean" "$fixtures/FalseElimination.lean" .
lean -o GenericRecursors.olean GenericRecursors.lean
lean -o FalseElimination.olean FalseElimination.lean
for file in "$fixtures"/generic-*.ndjson "$fixtures"/primitive-false*.ndjson; do
  leaf="${file##*/}"
  case "$leaf" in
    generic-*) module=GenericRecursors; declaration="${leaf#generic-}" ;;
    primitive-*) module=FalseElimination; declaration="${leaf#primitive-}" ;;
  esac
  declaration="${declaration%.ndjson}"
  LEAN_PATH=. lake env .lake/build/bin/lean4export "$module" -- "$declaration" > "$leaf"
  cmp "$leaf" "$file"
done
```

The indexed elimination and checked conversion fixtures use the same
toolchain:

```sh
for module in IndexedRecursors ProofIrrelevance EqualityConversion ProofProjections; do
  cp "$fixtures/$module.lean" .
  lean -o "$module.olean" "$module.lean"
  case "$module" in
    IndexedRecursors) prefix=indexed-rec ;;
    ProofIrrelevance) prefix=proof ;;
    EqualityConversion) prefix=eqconv ;;
    ProofProjections) prefix=proof-proj ;;
  esac
  for file in "$fixtures"/"$prefix"-*.ndjson; do
    leaf="${file##*/}"
    if [ "$module" = ProofIrrelevance ]; then
      case "$leaf" in proof-proj-*) continue ;; esac
    fi
    declaration="${leaf#"$prefix"-}"
    declaration="${declaration%.ndjson}"
    LEAN_PATH=. lake env .lake/build/bin/lean4export "$module" -- "$declaration" > "$leaf"
    cmp "$leaf" "$file"
  done
done
```

The string export is much larger and is not checked in. Lanoda rejects it;
the tests also exercise a small explicit `strVal` record and a forged
`propext` axiom intended to prove an arbitrary proposition.

## Measure an export

```sh
lucash scripts/measure-export.lsh fixtures/rec-natRecTwenty.ndjson 999999
# macOS: include elapsed time and peak resident memory
/usr/bin/time -l lucash scripts/measure-export.lsh fixtures/audit-succEq.ndjson
# Linux: use /usr/bin/time -v instead
```

The measurement entry point reports parsed and retained DAG sizes, actual
proof-checking verdict and kernel fuel spent. A rejected proof remains a
failure. See the [staged large-proof verification plan](docs/verification-roadmap.md)
for measured baselines and remaining acceptance gates. Lanoda has checked 23
dependency theorems through record 7010 of the pinned Lean 4.35 compact proof
export, including `Decidable.reflects_decide`, `Nat.zero_le`,
`Nat.lt_of_lt_of_le` and `Nat.lt_irrefl`, with zero axiom assumptions. This
separate prefix is not generated by the Lean 4.34 fixture reproduction steps.
Lanoda has not checked the Riemann Hypothesis or Generalized Riemann Hypothesis.

### Bounded diagnostics for incremental development

Optional Python 3 tooling (not a kernel dependency) runs the same checker
in a fresh process on a byte-identical, declaration-complete prefix:

```sh
python3 scripts/probe-export.py fixtures/eq_refl.ndjson
python3 scripts/probe-export.py /path/to/export.ndjson --records 2732 --fuel 999999 --timeout 120
python3 scripts/test-probe-export.py
```

The compact JSON contains the selected input digest and format metadata, last
completed and first unfinished declarations, theorem and axiom counts, retained
DAG sizes, fuel, elapsed seconds, peak RSS, and rejection reason. Bounds are
explicit (default 10,000 input records and 2 MiB; opt-in max 100,000 records
and 8 MiB, plus hard caps of 999,999 fuel and 300 seconds).
A nonzero exit status remains a failure. The report is diagnostic evidence
only: no saved checkpoint or JSON record bypasses independent checking.
The optional [bounded Prelude gate](docs/prelude-gate.md) separately measures
full-export acceptance, pinned toolchain, and axiom accounting.

## License

[MIT](LICENSE).
