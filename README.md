# lanoda

lanoda independently type-checks Lean 4 NDJSON 3.1.0 exports.
The checker is written in a strongly typed bash alternative called [Lucash](https://github.com/lucash-org/lucash).
It runs without Lean, a separate JSON parser or a solver.

The repository has two checkers. The interpreted checker in `src/` is the
default. Its examples cover polymorphic reflexivity, composition of
implications, natural numerals, small inductive families and quotient
computations. It checks small exports only, and it cannot check full Mathlib or
multi-GB exports. The kernel in `kernel/` checks complete exports. Typed Lucash
compiles it to WebAssembly, and Lucash runs it as machine code. It needs no
Python and no C compiler.

## Riemann Hypothesis proof export

**Lanoda checked the complete formal proof of the Riemann Hypothesis from
[grh-lean](https://github.com/lsernau/grh-lean), and accepted it.** The
[compiled kernel](docs/compiled-kernel.md) did this check on 24 December 2026.
It read the compact export of commit `72fead10` (Lean 4.35.0, Mathlib
`56a00585`).

| Item | Result |
|---|---|
| Declarations | 204,583 of 204,583 checked |
| Theorems | 165,589, each with its proof body |
| Target | `riemannHypothesis`, the Mathlib statement `RiemannHypothesis` |
| Statements | All 5 target statements are identical to the challenge export |
| Axioms | Only `propext`, `Classical.choice` and `Quot.sound` |

The authors of `grh-lean` wrote the proof. Lanoda only checked it. The result
depends on the correctness of the compiled kernel, which is new and has a larger
trusted base than the interpreted checker. It is not a review of the
mathematics. The [kernel document](docs/compiled-kernel.md) gives the input
digests, the command, the trusted base and the known limits.

## Run without a checkout

With Lucash 0.6.0 or newer installed, use `lvx` to run the released checker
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

Use Lucash 0.6.0 or newer. Check that `lucash`, `lsc`, `lv` and `lvx` on your PATH come
from the same installation. Run these commands from the repository root.

```sh
lucash --version
lv sync
lv run bin/lanoda.lsh --file fixtures/nat.ndjson --verbose
```

`lv sync` installs the locked test dependency, [lest](https://github.com/lucash-org/lest).
The CLI also runs directly from the checkout, including unreleased changes.
Lucash reads `lucash.toml`. The accompanying `lucash.json` mirrors the entry points.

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

For an experimental, explicitly opt-in native structural backend with Lucash
0.8.0 or newer, run:

```sh
LANODA_NATIVE=1 lucash bin/lanoda.lsh fixtures/eq_refl.ndjson
```

The default stays pure Lucash. The native backend accelerates bounded structural
rewrites; it does not replace proof rules or accept external proof verdicts.
See [native arena scope and evidence](docs/native-arena-pilot.md), including the optional compact/batched host experiment.

Pass one path, optionally with `--file`. Use `--verbose` for declaration names
and `--fuel N` to limit kernel work (default 50,000, maximum 999,999).
For explicitly budgeted larger experiments, `--total-fuel N` (maximum
999,999,999,999) and `--per-declaration-fuel N` (maximum 999,999) must be
provided together instead of `--fuel`. Each declaration receives the lesser
of its local cap and the remaining total; neither cap resets accumulated
work. This does not bypass any proof rules, recursion guard or unsupported
construct. The parser still retains the export in memory, so enforce separate
wall-time and memory limits when experimenting on large files.
The parser reads the export into memory before this budget starts.
Exit 0 means the supported declarations passed. Check the theorem and
assumption counts. An export containing only definitions can pass with zero
theorems. Exit 1 signals a rejected file, missing input path on disk or an
exhausted budget. Exit 2 signals a usage error or a Lucash type or contract error,
including malformed JSON, or a fatal native host resource-limit error. Both nonzero
statuses mean verification did not complete.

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
* Non-mutual inductive families are checked independently of their
  names, including universe-conditional results such as `PUnit`. This includes
  empty families, multiple constructors, direct uniform recursion, higher-order
  positive recursive fields, and indexed
  families such as `Nat.le`. The checker validates parameter/index telescopes,
  constructor field domains and universe bounds, exact ordered original
  parameters, typechecked index arguments, and group identities before
  registering constructors or eliminators. Fields and indices may depend on prior nonrecursive
  fields, but not prior recursive fields. For every family whose result is not
  exactly Prop, field universes must be bounded by the result for all universe
  assignments. Formation and constructors of nonindexed nested data families
  are supported when recursive occurrences pass only through independently
  certified unary positive type constructors (such as List and Array).
  The certification derives from checked constructor fields, not names;
  nested recursors are not registered or trusted. Higher-order recursive
  fields (including the accessibility family `Acc`) must end in the same
  uniform family and have only independently checked, nonrecursive binder
  domains. Mutual recursion, dependencies on earlier recursive fields and
  nested indexed families remain unsupported.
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
* For independently checked single-family inductives, Lanoda
  synthesizes the dependent recursor type from validated constructor fields,
  indices, and direct or higher-order recursive fields. Large elimination is admitted only if
  the checked result is always Type, or empty/singleton elimination satisfies
  the checked field/index restrictions. The supplied signature must match the
  synthesized signature; exported rewrite rules are never used. Checked
  reductions apply the selected minor to fields then induction hypotheses;
  for higher-order fields, the hypotheses and reductions preserve the
  dependent binder telescope.
* Typed conversion includes proof irrelevance: candidate terms must independently
  check at the same strictly definitionally equal proposition. Nested proof
  re-inference is bounded to four levels; at the limit only strict conversion
  succeeds. Context-free normalization and inductive/recursor signature
  matching remain strict. See [nested proof rechecks](docs/nested-proof-rechecks.md).
  Canonical `Eq.rec` also reduces a neutral proof major only when checked
  endpoints agree and the synthesized reflexivity proof has the required type.
  Typed function eta compares a lambda against a non-lambda only after
  independently inferring its function domain and checking the domain
  matches, then compares the lifted application under a fresh binder.
  Context-free signature comparison and normalization do not use eta.
  This supports the genuine `funext` theorem via checked quotient reduction
  and the exact permitted `Quot.sound` axiom.
  Lean string literals have checked `String` typing and compare by exact
  decoded contents. The checker first checks `String.ofList (List.nil : List Char)`
  from previously verified declarations. It does not expand literals into
  constructors or implement string computation. General K reduction, mutual
  and nested inductive recursors, metadata expressions, and structure eta
  remain unsupported. Valid Lean exports can fail.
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

Install Z3 for the self-check. Running lanoda on an export does not need Z3.

```sh
lv sync
lucash scripts/self-check.lsh
```

The self-check needs Lucash 0.10.0 or newer, because it also tests the compiled
kernel. CI runs it on Linux and macOS with Lucash 0.10.0 and Z3 4.15.4.
It runs `lsc --level strong --verify` on every source and test file, then
executes the suite with `lvx lest tests`. For a focused run use
`lucash tests/tc.test.lsh`.

To check just the pure contracts, run:

```sh
lsc --level strong --verify src/guards.lsh src/debruijn.lsh src/arity.lsh
```

| Module | What Z3 checks |
| --- | --- |
| `guards.lsh` | Export header, nonempty declarations, child order, projection syntax, fuel decrement, universe cap, declaration freshness, axiom names and quotient availability |
| `debruijn.lsh` | Shift and lowering bounds, context positions, binder cutoffs, field bounds and reversed projection slots |
| `arity.lsh` | Family sizes, argument counts, recursor saturation, minor positions and the bounds of the equality recursor spine |

The compiled kernel has 22 more proven postconditions in `kernel/rules.lsh`. See
[its contracts](docs/compiled-kernel.md#proven-contracts).

CI requires all of these postconditions to be proven and checks that reversing the
child-order postcondition produces a counterexample. The proofs assume each
function’s preconditions and use exact arithmetic. Calls involving mutable
shell state or test blocks can report a skip. Their preconditions remain
runtime checks. Tests cover parsing, signatures, substitution, reduction
and proof checking. These local proofs do not establish kernel soundness.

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

The nested family fixtures use Lean 4.35.0 with its bundled `leanexport`
(NDJSON 3.1.0). They cover Array nesting, stacked List/Array constructors,
and the explicit rejection of an unsupported nested eliminator:

```sh
# Set this to the unpacked, separate Lean 4.35.0 installation.
lean435=/path/to/lean-4.35.0
cp "$fixtures/NestedFamilies.lean" .
"$lean435/bin/lean" -o NestedFamilies.olean NestedFamilies.lean
for declaration in arrayIdentity wrappedConstructor nestedElimination; do
  PATH="$lean435/bin:$PATH" LEAN_PATH=. "$lean435/bin/leanexport" NestedFamilies -- "$declaration" > "nested-$declaration.ndjson"
  cmp "nested-$declaration.ndjson" "$fixtures/nested-$declaration.ndjson"
done
```

Higher-order recursive fixtures exercise the genuine accessibility family,
its recursor (including a concrete recursive accessibility-child reduction),
and data-valued elimination with dependent binder telescopes.
The tests also reject a forged negative binder domain, a false reflexivity
flag, and an altered recursor signature; exported reduction bodies are never
used as rules.

```sh
cp "$fixtures/HigherOrderRecursors.lean" .
"$lean435/bin/lean" -o HigherOrderRecursors.olean HigherOrderRecursors.lean
for declaration in accessibilityIntro accessibilityRec accessibilityLargeRec accessibilityChildRec higherOrderRec indexedHigherOrderRec dependentHigherOrderRec mixedHigherOrderRec; do
  PATH="$lean435/bin:$PATH" LEAN_PATH=. "$lean435/bin/leanexport" HigherOrderRecursors -- "$declaration" > "higher-order-$declaration.ndjson"
  cmp "higher-order-$declaration.ndjson" "$fixtures/higher-order-$declaration.ndjson"
done
```

Typed function eta fixtures include both directions, dependent functions,
nested binders, and capture/type-mismatch adversaries. The genuine `funext`
export is generated from Lean's `Init` module, not assumed as an axiom.

```sh
cp "$fixtures/FunctionEta.lean" .
"$lean435/bin/lean" -o FunctionEta.olean FunctionEta.lean
for declaration in etaDependent etaReverse etaNested etaDifferentDomain etaCapture; do
  PATH="$lean435/bin:$PATH" LEAN_PATH=. "$lean435/bin/leanexport" FunctionEta -- "$declaration" > "function-eta-$declaration.ndjson"
  cmp "function-eta-$declaration.ndjson" "$fixtures/function-eta-$declaration.ndjson"
done
PATH="$lean435/bin:$PATH" "$lean435/bin/leanexport" Init -- funext > function-eta-funext.ndjson
cmp function-eta-funext.ndjson "$fixtures/function-eta-funext.ndjson"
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

The full standard-library string export from `Audit.lean` is not checked in.
`fixtures/string-literals.ndjson` is a separate real export from an isolated
test prelude in `fixtures/StringLiterals.lean`. With Lean 4.35.0 and its bundled
NDJSON 3.1.0 exporter on PATH:

```sh
cd fixtures
lean -o StringLiterals.olean StringLiterals.lean
LEAN_PATH=. leanexport StringLiterals -- emptyStringRefl unicodeStringRefl > string-literals.ndjson
rm StringLiterals.olean
```

The natural comparison fixture uses the same pinned Lean 4.35.0 toolchain:

```sh
lean435=/path/to/lean-4.35.0
cd "$work/export"
cp "$fixtures/LargeNatComparison.lean" .
"$lean435/bin/lean" -o LargeNatComparison.olean LargeNatComparison.lean
PATH="$lean435/bin:$PATH" LEAN_PATH=. "$lean435/bin/leanexport" LargeNatComparison -- falseComparison trueComparison largeNatLe largeNatGt largeNatEq largeNatBoundary > large-nat-comparison.ndjson
cmp large-nat-comparison.ndjson "$fixtures/large-nat-comparison.ndjson"
cp "$fixtures/LargeNatArithmetic.lean" .
"$lean435/bin/lean" -o LargeNatArithmetic.olean LargeNatArithmetic.lean
PATH="$lean435/bin:$PATH" LEAN_PATH=. "$lean435/bin/leanexport" LargeNatArithmetic -- wrongArithmetic largeNatAdd largeNatMul largeNatPow natPowZero natMulZero natAddBoundary > large-nat-arithmetic.ndjson
cmp large-nat-arithmetic.ndjson "$fixtures/large-nat-arithmetic.ndjson"
```

The checker accelerates closed, bounded `Nat.ble` comparisons only after
checking the declared `Nat -> Nat -> Bool` signature and deriving all three
symbolic recurrence equations by strict conversion in the already checked
environment. The name alone never authorizes reduction. The fast path accepts
natural literals of at most 15 decimal digits with fewer than 200 successor
steps, keeping arithmetic below exact integer precision; other operands use
ordinary normalization. Both forged always-true and always-false definitions
with the same signature are rejected when used to prove the fixture theorems.
Closed addition, multiplication and power use the same certification pattern:
check the base and successor equations of the already checked `Nat -> Nat -> Nat`
definition. Multiplication requires certified addition, and power requires
certified multiplication. The result is bounded to 15 decimal digits; a
pre-multiplication overflow guard keeps every intermediate exact. If the
certificate or a numeric guard fails, normal reduction remains in force.
The arithmetic fixtures check large values as well as zero, and reject
same-signature forged arithmetic definitions.

The probe diagnostics test distinct string literals. The kernel tests also
reject a forged `propext` axiom.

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
The entire fixed 19,841-record sample of the same export now passes:
538 declaration records, 114 dependency theorems, one validated standard
axiom (`propext`), and 160,777 fuel remaining under the unchanged 999,999
cap. It independently checks `Acc`, `WellFounded.fix`, `Nat.strongRecOn`
and the final theorem `Nat.gcd.induction`. Extending the same input to
record 20,822 now also passes: 545 declaration records, 118 dependency
theorems, two validated standard axioms (`propext`, `Quot.sound`), and
46,122 fuel remaining. It checks the actual `funext` and
`WellFounded.Nat.fix_eq` theorems. These are only prefixes of the
complete export.
The interpreted checker has not checked the Riemann Hypothesis. The
[compiled kernel](docs/compiled-kernel.md) did.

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
and 8 MiB, plus a default hard cap of 999,999 fuel and 300 seconds).
The optional diagnostic `--per-declaration-fuel N` enables an explicit
larger `--fuel` total up to 999,999,999,999, preserving the same cumulative
trace accounting and the 300-second timeout cap.
A nonzero exit status remains a failure. The report is diagnostic evidence
only: no saved checkpoint or JSON record bypasses independent checking.
The optional [bounded Prelude gate](docs/prelude-gate.md) separately measures
full-export acceptance, pinned toolchain, and axiom accounting.

## License

[MIT](LICENSE).
