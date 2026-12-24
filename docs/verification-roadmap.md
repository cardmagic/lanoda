# Large-proof verification milestones

The goal is independent checking in Lucash of a complete, precisely identified
Lean export and its intended statements. Lean and other checkers are useful
oracles for generating fixtures and differential tests, never substitutes for
Lanoda's verification result. The compiled kernel reached this goal for the
pinned Riemann Hypothesis (RH) export. See the
[verified export](compiled-kernel.md#verified-export). The interpreted checker
has not reached it.

The milestones below describe the interpreted checker in `src/`. The
[compiled kernel](compiled-kernel.md) is a separate implementation for the
complete export, with a larger trusted base. "Lanoda" means the interpreted
checker in the sections after the pinned target.

## Pinned target

Andrew Sutherland's [verification report](https://math.mit.edu/~drew/shortgrh/)
identifies the compact export of [grh-lean](https://github.com/lsernau/grh-lean)
commit `72fead10`, Lean 4.35.0, Mathlib `56a00585`. The reported challenge
includes Mathlib's `RiemannHypothesis` and four additional universally quantified
zeta/Dirichlet L-function statements. The target is the full statement, not a
finite-height calculation. The report records only the three standard axioms.
The compiled kernel checked these proof terms and statements. The interpreted
checker did not.
The pinned compact source names the RH target `riemannHypothesis`, whose proof
is `New.zeta_zeros_on_line New.grh`. A one-target export would still include
the central GRH proof; the size and verification frontier of that closure
have not yet been measured.

| Input | Uncompressed bytes | Declaration records | SHA-256 (uncompressed) |
|---|---:|---:|---|
| [Compact solution](https://math.mit.edu/~drew/shortgrh/compact-solution.ndjson.zst) | 5,172,274,528 | 204,583 | `ab7b4223b9bd748a1aa68bdb63afb6d6264121fc834aadba7ba3d3796c32115b` |
| [Challenge](https://math.mit.edu/~drew/shortgrh/challenge.ndjson.zst) | 354,827,875 | 52,173 | `20eb99a04b40f6afe1b44931e7ee82b15208542517dc588ace9634acffc41694` |

### Target-specific constructor inventory

A streaming census of the complete compact solution with the SHA-256 digest
above found 2,419 inductive groups: 2,407 ordinary non-mutual groups, 11
reflexive groups and one nested group (`Lean.Syntax`). No mutual groups
occur. The nested group's emitted recursor name IDs 1754, 1765 and 1766
have no new constant-expression nodes after the declaration at record
10,297. To check reuse of earlier expressions, the three existing
recursor-constant nodes (8073, 8086 and 8134) and all their transitive
dependent expression nodes before that declaration were collected (87
DAG nodes total including the seeds). An independent streaming pass
found zero later direct expression-edge or declaration references to
any of these 87 nodes. General mutual and nested eliminators are still
unsupported by Lanoda, but neither is referenced outside the nested
group's own exported rule bodies in these particular proof bytes.
The 11 reflexive groups are `Acc`, `TopologicalSpace.GenerateOpen`,
`ChainClosure`, `MeasurableSpace.GenerateMeasurable`,
`MeasurableSpace.DynkinSystem.GenerateHas`,
`HasSmallInductiveDimensionLT`, `Filter.CountableGenerateSets`,
`WType`, `Envelope.SolutionName`, `CategoryTheory.Precoverage.Saturate`,
and `CategoryTheory.Coverage.Saturate`. Only `Acc` has been
reached and independently checked in the real prefix so far.

The compact solution contains 93,313,601 expression records, all in existing
parser-syntax categories: 85,466,249 application, 4,260,565 lambda, 2,337,464
forall, 614,897 constant, 601,404 let, 20,736 projection, 10,476 natural
literal, 480 string literal, 713 bound variable, and 617 sort records. No
metadata, free-variable or metavariable expression records occur. Counting
a syntax category does not establish that its typing and conversion
judgments will pass. These observations prioritize work against the exact
pinned target; they are not a verification result.

Both are NDJSON 3.1.0 (Lean `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`).
[Exporter format](https://github.com/leanprover/lean4export/blob/v4.35.0/format_ndjson.md).
The published compact solution and challenge compressed files are roughly 664 MB
and 47 MB. Full inputs must be authenticated by their uncompressed digest before
an end-to-end check; a downloaded prefix cannot authenticate the full file.

## Empirical milestones

### Current large-prefix frontier

The fixed, declaration-complete 19,841-record sample is 1,113,199 bytes,
SHA-256 `0dfef12ee968951a27e4e416147101b0ef64d73308debea7c7da96a1718d751e`.
Before the following optimizations, on Lucash 0.7 with the 999,999 fuel
cap, verified positive nested constructors reached record 11,353 (57 dependency theorems, no axioms), then
exhausted fuel in the theorem `_private.Init.Prelude.#0.isValidChar_UInt32`.

Computing the required enclosing binder depth from DAG children, sharing
identical generated universes, and certifying `Nat.ble`'s three symbolic
recurrences before bounded numeral reduction advances that frontier:

| Metric at record 11,353 | Before | After |
|---|---:|---:|
| Fuel used | 697,293 | 494,566 |
| Retained expression nodes | 62,622 | 57,183 |
| Retained level nodes | 4,054 | 715 |

The comparison-only build checked `isValidChar_UInt32` and
`Char.ofNatAux._private_1`, then rejected at record 11,428
(`Char.ofNatAux`) with the recursion-depth limit: 315 declaration records,
58 theorems, zero axiom assumptions.

Extending that certificate approach to the independently checked base and
successor equations of natural addition, multiplication and exponentiation
now passes `Char.ofNatAux` (computing the power-of-two bound) and advances to
`Nat.succ_add` at record 17,662: 497 declaration records, 92 theorems, and
one admitted standard axiom (`propext`, after its exact signature check).
At record 17,364, 88 theorems had been checked without axiom assumptions;
`propext` was verified at record 17,372. The next rejection is
`Nat.add_comm._f` at record 17,746 with kernel fuel exhaustion under the
same 999,999 cap. At the last completed record, 6,388 fuel remained.

With bounded pure universe and conversion memoization, the same sample
now reaches record 19,197: 522 declaration records, 109 theorems, and
validated `propext`. The next rejection is unsupported `Acc` at record
19,271. The selected candidate retains 179,874 fuel, versus 135,660
for universe-only optimization.

After independently synthesizing higher-order recursive constructor
and eliminator rules, the same entire fixed sample passes through
`Nat.gcd.induction` (record 19,841), including `Acc` (record 19,271),
`WellFounded.fixF`, `WellFounded.fix` and `Nat.strongRecOn`.
The diagnostic reports 538 declaration records, **114 dependency
theorems**, one validated standard axiom (`propext`), 98,419 expression
nodes, 1,048 levels, and 839,222 fuel used (160,777 remaining).
The wall time of 386.54 seconds is not a controlled benchmark because
other tests ran concurrently.

Extending the original sample to the complete declaration boundary at
record 20,822 (SHA-256
`3cc0ebd8e0934a06e897eeceb52bfb0d0ad57dc2e59554f00190b434c3efd8da`),
the higher-order-only checker reaches record 20,042 (541 declarations,
115 theorems, `propext` and `Quot.sound`, 150,859 fuel remaining) and
rejects `funext` (record 20,122) with a type mismatch. The exact genuine
Lean 4.35.0 dependency closure obtained with
`leanexport Init -- WellFounded.Nat.fix_eq` consists of 5,067 records
(SHA-256 `9bd76e762dbd0d4078b0c497901af355d3a9d025101be489f9ae412531b5e76e`).
It rejected the same `funext` dependency at record 4,191. With typed
function eta, the complete separate dependency closure now passes:
116 declaration records, 27 theorems, exact `Quot.sound`, 29,700
retained expression nodes, 408 levels and 221,437 fuel used. This
checks the theorem `WellFounded.Nat.fix_eq` itself, rather than using
a trusted oracle.

The exact **20,822-record** compact solution prefix then independently
passes with typed eta: 545 declaration records, **118 dependency
theorems**, two validated standard axioms (`propext`, `Quot.sound`),
110,250 retained expression nodes, 1,087 levels, and **953,877 fuel
used** (46,122 remaining under the unchanged 999,999 cap). The last
checked theorem is `WellFounded.Nat.fix_eq`. Elapsed time 455.65 seconds
is not a controlled timing comparison because other tests ran
concurrently. The separate dependency closure and fixed prefix both
now validate the actual theorem.

A separate diagnostic of the authenticated compact solution at later
Mathlib declarations accepted `TopologicalSpace.GenerateOpen` and
`MeasurableSpace.GenerateMeasurable`, including their `recOn` wrappers.
The independently reference-checked exact dependency slice for
`TopologicalSpace.le_generateFrom_iff_subset_isOpen` (source record
634,004) exercises the actual higher-order eliminator: 17,756 reindexed
records, 439 declarations and 114 theorems, using only exact `propext`
and `Quot.sound`. It passed in a local integration of this kernel and
the separate budget/scaling changes. That integrated checker adds a
per-declaration fuel budget: this run used 2,000,000 total fuel and a
999,999 per-declaration cap. The earlier kernel-only checker
retained its original total fuel cap of 999,999. The slice SHA-256 is
`3dc5f09323e7a64d8fb15d198835d6e0a020bfd2803a8b70fc598f8bf7422497`.
This is targeted dependency verification, not contiguous prefix progress.
`ChainClosure` and the first `GenerateMeasurable`-using theorem exceeded
the diagnostic extraction bound and have not been checked here.

In a separate same-input benchmark of the SHA-256-pinned 7,010-record
prefix, cache entries containing only successful closed-expression inference
judgments (fixed universe scope and declaration epoch, strict conversion
tracked separately) preserve 197 checked declarations, 23 theorems and zero
axioms. Merged #17 spent 231,735 fuel (112.44 seconds), versus 220,141
(108.38 seconds) with the closed-inference cache, a 5.0% reduction in
kernel fuel. Timing was collected in separate processes while other jobs
shared the Mac, so it is not a controlled speedup measurement. Peak RSS was
56,164,352 and 56,082,432 bytes, respectively. This is a modest optimization,
not the orders-of-magnitude acceleration required for the full export.
The selected exact-context variant additionally keys completed open-term
inference by an exact, depth-bounded prefix of all binder type IDs, within
the same fixed declaration/strict-mode epoch. On the 19,841-record sample,
it preserves the exact same 522-declaration/109-theorem frontier and `Acc`
rejection, with 96,654 expression and 987 level nodes. It spends 706,644
fuel instead of #17's 820,125 (13.84% less); wall elapsed 341.65 vs 394.82s
again reflects overlapping workloads, not a controlled timing result.

A separate combined kernel/performance experiment on the same exact
25,982-record, 1,424,975-byte prefix (SHA-256
`b09865f8208551b8bd161bd1de507b25c358d12f9a8ca04823d0d9ce66332b0e`;
5,000,000 total / 999,999 per-declaration fuel) exposed cache saturation as
an important scaling limit. Pure caches formerly stopped admitting new keys
when full, until the next declaration. The revised policy leaves half of each
bounded cache free at declaration boundaries and refreshes a full map on an
in-declaration miss, without removing any immutable arena node or changing
conversion rules. On `Nat.gcd_zero_right` at record 23,793, the old policy
added 91,489 expressions and spent 247,627 fuel; the revised policy added
8,363 expressions and spent 44,648 fuel (10.94× fewer nodes and 5.55× less
fuel for that exact theorem). Earlier declarations retained 8,978 additional
nodes with the new policy, because clearing a pure cache can lose sharing.
At the common completed theorem the total retained expressions were 242,789
and 168,641 respectively, with both runs having checked 150 theorems under
the same two standard axiom assumptions. These are declaration-local
measurements, not a whole-export timing claim or a verified RH proof.
On that entire bounded prefix, however, the old policy timed out at 900 s
(605 completed declaration records, 159 theorems, 275,711 expressions,
1,162 levels and 1,574,592 fuel used). The revised policy completed all 626
source declaration records and 177 theorems, with the same two validated
standard axioms, in 777.45 s; 209,540 expressions, 1,169 levels and 1,442,235
fuel used. Peak process RSS was 232,554,496 versus 198,950,912 bytes. Other
jobs shared the computer during both measurements, so wall time is not a
controlled comparative benchmark. Both runs used the same input bytes,
checker combination and fuel caps; the only candidate change was cache policy
and diagnostic logging of cache refreshes. No full-export acceptance is
claimed.

The optional [packed arena experiment](../benchmarks/packed-arena/README.md)
independently reproduces every structural metadata row and 1,500 real DAG
lift queries (including all generated node records) on the same 19,841-row
sample, with native metadata throughput measured up to 100 MiB. It does
not replace or run the kernel and its timing is not a full-proof speedup.
The experiment identifies the need for a stateful, batch-capable Lucash
extension ABI before using Wasm to accelerate these operations.

An explicitly enabled combined total and per-declaration fuel mode now
sets each local budget to the lesser of its cap and the remaining total,
without changing the defaults or the recursion guard. The diagnostic driver
continues to report total fuel consumption instead of a renewed local
allowance. This makes future larger experiments possible under auditable
caps, but it does not make the 5 GB artifact memory-safe to load or change
whether the kernel accepts any given proof.

The full compact file is not yet accepted, and none of the five named challenge
statements have been verified. These bounded measurements are not an estimate
of percentage completion.



On a small 64 KiB HTTP range sample from the compact solution, the previous
checker at `0fd385c` stopped at record 65 (`Quot.type`). The current checker
independently admits the complete declaration prefix through record 121:

```
Parsed: 26 names, 87 expressions, 4 levels, 5 declaration records
Checked 0 theorem(s), 0 axiom assumption(s)
Verified: 87 expressions (+0), 4 levels (+0), 180 fuel used
```

The prefix is exactly 6,301 bytes with SHA-256
`34f325afef758de761141af185eb69818794d4da4f9d30bcd580a7abca275410`.
Given a local verified full export, extract this small reproducible checkpoint
with `head -n 121 compact-solution.ndjson > prefix.ndjson`, check the digest,
and run `lucash scripts/measure-export.lsh prefix.ndjson`. Do not download the
entire export merely to reproduce the small test.

With independently validated nonrecursive one-field structures enabled, the
next stage accepts the complete prefix through record 454. It checks `Zero`,
`Add`, `HAdd` (including the dependent third parameter annotated by `outParam`)
and `NSMul`, as well as the checked definitions using their projections:

```
Parsed: 87 names, 335 expressions, 15 levels, 18 declaration records
Checked 0 theorem(s), 0 axiom assumption(s)
Verified: 643 expressions (+308), 122 levels (+107), 2866 fuel used
```

This prefix is 27,444 bytes, SHA-256
`1a13e1e9f55d2627dbda2ec5444263cda81ff29c4bd589a3569c27c7e7bcffd3`.
The next stage independently admits direct-recursive, nonindexed Type-valued
inductive families, advancing beyond `List` (record 511), then `Array` (536),
`LT` (565) and a checked projection definition at 572:

```
Parsed: 105 names, 431 expressions, 15 levels, 22 declaration records
Checked 0 theorem(s), 0 axiom assumption(s)
Verified: 772 expressions (+341), 154 levels (+139), 3298 fuel used
```

This prefix is 35,611 bytes, SHA-256
`98d1bf2c04ea322a904d241cb30f20dc95c712f2313787d83cf44a61fcf70e09`.
With independently checked indexed families and nonrecursive field
dependencies, the next stage passes `Nat.le` (640), `Fin` (692), `HPow` (730),
`HPow.hPow` (741), `Pow` (782), `Pow.pow` (791), `instHPow` (823),
`NatPow` (853), `NatPow.pow` (860), and `instPowNat` (886):

```
Parsed: 147 names, 691 expressions, 15 levels, 34 declaration records
Checked 0 theorem(s), 0 axiom assumption(s)
Verified: 1406 expressions (+715), 283 levels (+268), 6694 fuel used
```

This prefix is 55,900 bytes, SHA-256
`b0c2b439e3029776b1917c1ae7494e49f9ce2aef8f4551a4f273c134aa079fdc`.
Requiring the field universe bound for every universe assignment admits
universe-conditional `PUnit` (900) and preserves the always-Type projection
restriction. The next accepted declarations are `PProd` (940), `Nat.below`
(960), and `Nat.brecOn.go` (1009), using already checked primitive recursors:

```
Parsed: 160 names, 794 expressions, 18 levels, 38 declaration records
Checked 0 theorem(s), 0 axiom assumption(s)
Verified: 2107 expressions (+1313), 325 levels (+307), 11097 fuel used
```

This prefix is 63,287 bytes, SHA-256
`4144ba997364bb72adffc87ecbe73e004d584a9ad889c2a8e6a8f690a6958a3c`.
With independently checked multi-field and dependent projections for
always-Type nonindexed, nonrecursive single-constructor structures, the next
stage passes `Nat.brecOn` (1021), `Nat.add` (1235), `Nat.mul` (1265),
`Nat.pow` (1307), `BitVec` (1365), `UInt8` (1389), `ByteArray` (1409),
`UInt32` (1431), `Or` (1484), `And` (1518), `Fin.val` (1548) and
the final accepted declaration `Char` (1613), using the projection-only build
before the generic recursor registration and interning changes:

```
Parsed: 282 names, 1247 expressions, 18 levels, 67 declaration records
Checked 0 theorem(s), 0 axiom assumption(s)
Verified: 17612 expressions (+16365), 1119 levels (+1101), 109053 fuel used
```

This prefix is 100,127 bytes, SHA-256
`ac623641cbd67832656a398b54b401506725411f1d83e768f42cb792f339bdb1`.
The next blocker was `List.below` (1638), which needs `List.rec`.
Independently synthesizing nonindexed, always-Type single-family recursor
signatures and constructor rules (including direct recursion, nonrecursive
families and empty families) admits this dependency and subsequent
definitions. No exported rule is trusted. At that earlier stage, a real
export using indexed proposition recursor `Nat.le.rec` failed explicitly;
that gap was resolved by the later indexed-elimination milestone below.

The first actual theorem in the pinned compact export now independently
checks: `Decidable.reflects_decide` at record 2732. The byte-identical
prefix is 164,675 bytes, SHA-256
`b351e72e7c6f46b15d3acac156dea792e4e826284aef3f07eb992f7452fe98d5`.
A fresh bounded diagnostic run reports 107 declaration records, one theorem,
zero axioms, 11,520 expressions, 2,288 levels and 109,398 fuel used
(27.832 seconds, 24.7 MB peak RSS).

After checking the exact empty-proposition eliminator `False.rec` (without
adding any reduction rule), a fresh probe through row 3392 succeeds:
130 declaration records, four theorems and zero axiom assumptions,
16,674 retained expressions, 2,911 levels, 200,051 fuel, 54.330 seconds,
26,984,448 bytes peak RSS. This prefix is 202,393 bytes, SHA-256
`d8a2136a2f8de30515dd0c0c8d4275801310caef86fdd93127a69840e639085b`.
The four checked theorem records are:

| Record | Theorem |
|---:|---|
| 2732 | `Decidable.reflects_decide` |
| 3263 | `_private.Init.Prelude.#0.noConfusion_of_Nat.aux` |
| 3327 | `congrArg` |
| 3378 | `noConfusion_of_Nat` |

Before pure rewrite memoization, a 3982-record prefix at 233,460 bytes
timed out under the 120-second diagnostic budget. Its trace reported the same last completed
record 3392 and the first unfinished definition at record 3575
(`_private.Init.Prelude.#0.Nat.le_of_ble_eq_true.match_1_1`). A timeout does
not establish that the next declaration is unsupported or invalid. These are
real dependency theorems, not verification of RH or GRH.

Exact generated-expression interning (bounded map, no conversion shortcuts)
reduced the same 100,127-byte prefix at record 1613, using the generic
recursor stage before/after the optimization (the added recursor signature
synthesis explains the difference from the earlier projection-only baseline):

| Metric | Before | After |
|---|---:|---:|
| Retained expressions | 17,695 | 3,980 |
| Fuel used | 109,606 | 36,326 |
| Elapsed seconds | 42.660 | 10.605 |
| Peak RSS bytes | 24,084,480 | 20,267,008 |

The bounded diagnostic driver emits this evidence as compact JSON using an
unmodified exact input prefix and fresh verifier process, with the first
unfinished declaration and rejection reason. Reports are never trusted as
checked state. This one sample shows a substantial reduction in duplicated
normalization work, not a full-proof scaling guarantee.

Pure composite rewrite memoization extends this improvement. A bounded
32,768-entry map caches completed lift, substitution, and universe-instantiation
results, keyed by the immutable DAG node ID, operation, cutoff and full
ordered arguments. It is cleared on each parse; it contains no type judgments,
proof results or environment-dependent normalization. Every lookup spends
fuel; a successful hit avoids repeating the same traversal. Exact same input
through record 3392 (SHA-256 `d8a2136a2f8de30515dd0c0c8d4275801310caef86fdd93127a69840e639085b`):

| Metric | Before | After |
|---|---:|---:|
| Retained expressions | 16,674 | 10,404 |
| Retained levels | 2,911 | 1,333 |
| Fuel used | 200,051 | 83,449 |
| Elapsed seconds | 54.330 | 25.827 |
| Peak RSS bytes | 26,984,448 | 29,540,352 |

At the earlier rewrite-cache milestone, the previously unfinished definition
checked in a standalone prefix through record 3575 in 38.895 seconds. The same 3982-record prefix that timed
out at 120 seconds reached a deterministic rejection in 39.241 seconds:
`Nat.le.brecOn` (record 3798) referenced the then-unsupported indexed
proposition recursor `Nat.le.rec`. The later milestone resolves that gap.

A separate successful fresh prefix through record 3757 verifies 135 declaration
records, **five dependency theorems** (the additional theorem is `Nat.zero_le`
at 3631), zero axiom assumptions, 12,853 expressions, 1,394 levels and
114,143 fuel, in 38.447 seconds at 33,046,528 bytes peak RSS.
The 221,423-byte prefix has SHA-256
`567758ea6691c19ed9a3be9c989c3427452ba3f87cb92e308e3d17adab29c3f6`.
This is still a bounded prefix, not a proof of the five RH/GRH challenge
statements. Indexed proposition elimination was the next gap at that time;
the current state is recorded below.

The checked-in genuine Lean 4.34.0 fixtures exercise Eq transport, dependent
Nat induction, Boolean and natural recursor computation, and quotient
computation. `audit-quotientSound.ndjson` additionally verifies a theorem with
one explicitly reported assumption. Synthetic adversarial tests reject forged
signatures and false proofs; no general recursor rule is accepted from input.

Use `scripts/measure-export.lsh` to measure accepted proof DAG growth, declaration
counts, and fuel. Example retained expression counts on Lucash 0.5.1, comparing
the previous checker at `0fd385c` and this stage (same fixture):

| Real fixture | Input expressions | Previous after checking | Current after checking |
|---|---:|---:|---:|
| `audit-choiceWitness` | 35 | 64 | 50 |
| `audit-usePropext` | 97 | 160 | 146 |
| `audit-zeroEq` | 144 | 312 | 275 |
| `audit-succEq` | 149 | 358 | 312 |

Reusing unchanged nodes and exact generated-node interning reduce allocation,
but the verifier is not streaming and does not provide a general memory bound. On the previous checker,
a synthetic control appending 50 valid simple proof declarations with shared
term DAGs to `composition.ndjson` took 1.28 seconds and about 17 MiB peak RSS;
adding 1,000 unused name records took about 0.38 seconds. This deliberately
small non-Mathlib workload says nothing reliable about full-proof runtime or
memory. The published report gives much faster independent-checker results on
substantial hardware, including compact `lean4lean` around 29 minutes and 7 GB.
The current all-records-in-memory representation, 999,999 maximum total fuel,
recursion limit and limited supported constructs prevent a full check today.

## Acceptance ladder

### Indexed elimination and typed conversion

General checked non-mutual, first-order indexed recursors now independently
synthesize the dependent motive, indexed constructor minors and direct recursive
induction hypotheses, including Prop families. Type-valued elimination from
Prop is constrained by the checked empty/singleton criterion. Typed conversion
now supports carefully checked proof irrelevance and canonical Eq.rec reduction
on a neutral proof only after checking its proposition, endpoints and
reflexivity constructor. The ordinary strict signature comparison remains
unchanged. This verifies the actual Lean 4.35 compact proof dependency prefix
through record 6282 (`Nat.lt_of_lt_of_le`): 183 declarations and **17
dependency theorems**, with
zero axiom assumptions, 27,567 expressions, 2,178 levels and 389,465 fuel.
The selected 7,010-record sample (392,633 bytes) has SHA-256
`4ea0d1ade87f14589e9f42c1f1bdc6b16e44d9edb618988940510e8c597a44d1`.
The initial run rejected the next declaration, `And.casesOn` (6307),
at an unsupported projection (178.070 seconds, 44,285,952 bytes peak RSS).
Checked proof-only projections from exact Prop-valued nonrecursive nonindexed
singleton families, plus independently synthesized And/Iff recursors, resolve
that gap. The entire available 7,010-record declaration-complete sample
now passes: **197 declaration records, 23 dependency theorems, zero axiom
assumptions**, last theorem `Nat.lt_irrefl`, 30,455 expressions, 2,356
levels, 448,850 fuel, 216.975 seconds, 45,924,352 bytes peak RSS.
The next declaration beyond this bounded sample remains unmeasured.
Strict Nanoda also accepts exactly these bytes; no verification of the
five target statements is claimed.

The independent [bounded Prelude gate](prelude-gate.md) records the exact
export digest, native replay result, full accounting and checker verdict.
The pinned 4.34.0 export is not the 4.35 challenge, and the default safe-root
export includes the unapproved `sorryAx` declaration. Strict whole-export
acceptance remains blocked, even beyond unsupported kernel constructs.

Every milestone needs actual exporter-produced positives, independently
constructed or mutated negatives, deterministic exit status, full strong checks
and Lest suite. A proof with an unsupported construct should fail, not be skipped.

1. **Primitive kernel bootstrap:** exact approved axiom signatures,
   canonical quotient declarations and eliminator computations, small fixed
   Prelude inductives and recursors. Primitive checkpoint through record 121.
2. **First Mathlib dependency closure:** validate inductive types and constructors
   with positivity, universe restrictions, parameters, indices, field typing and
   generated eliminator signatures/rules. Implement general checked projections,
   termination/recursors and dependent transport. Checked one-field structures
   (`Zero`, `Add`, `HAdd`, `NSMul`) advance the actual prefix through 454. Next is
   direct-recursive, nonindexed Type-valued `List`, now checked through record 572
   together with `Array` and `LT`. Checked indexed `Nat.le` and dependent-field
   `Fin` advance through 886. The universal field-universe bound admits `PUnit` and advances through
   `Nat.brecOn.go` (1009); independently checked multi-field
   projections advance through `Char` (1613). With independently synthesized
   recursor types and rules such as `List.rec`, the target export prefix probe
   checked five actual dependency theorems through record 3757; that earlier gap
   in indexed proposition recursor `Nat.le.rec` is now resolved. Recursor minors take constructor
   fields then induction hypotheses, in field order;
   do not trust metadata or exported RHS as rules. Exercise real exports and
   adversarial counterfeit rules. Extend prefix
   verification only at declaration boundaries; separately verify a small genuine
   Mathlib theorem and its complete dependency closure with no unsupported terms. The current measured
   progress is 118 dependency theorems through all 20,822 records of the fixed
   larger sample (two validated standard axioms); mutual families and nested
   eliminators remain unsupported. The higher-order single-family fragment now
   verifies genuine exported `Acc` constructors and recursors, including
   dependent functional induction hypotheses.
3. **Core conversions:** extend the conservative checked proof irrelevance and
   canonical Eq conversion; typed function eta now checks the genuine
   `funext` dependency. Implement remaining general K, structure eta, universe
   equivalence and Lean's literal computations. Cross-check genuine and crafted
   cases against the independent reference kernel. Refuse unknown declarations,
   unsafe constants, malformed DAG references and unapproved axioms.
4. **Scalable checking:** independently checking the exact 7,010-record
   MIT prefix takes Nanoda about 0.014 seconds, while Lanoda takes 216.975
   seconds. These are different implementations and
   counts (Nanoda expands inductive groups); the wall-clock gap is real.
   Instrument per-declaration inference, conversion and substitution hits,
   misses and repeated DAG traversals. Avoid rebuilding application spines,
   universe maps and constructor telescopes on each comparison by indexing
   immutable canonical data once upon validated registration. Profile
   before introducing context-keyed caches; ensure environments and
   binder depths are represented, budgets bounded, and each acceptance
   rechecked without oracle shortcuts. Profile increasing declaration-closed exports
   under explicit time/RSS/disk budgets; introduce DAG sharing, safe memoization
   and per-declaration budgets or persistent checked state without skipping any
   checks. Measure peak RSS, elapsed time and checked declaration count. Establish
   a bounded 1 MB, 10 MB, 100 MB and then 1 GB benchmark before permitting full-size
   resources. Eliminate quadratic copies and verify replay consistency after
   interrupted runs. Never load a multi-GB artifact on a machine without measured
   headroom.
5. **Statement comparator:** parse the pinned challenge separately, requiring
   exact statement identity modulo only kernel-valid equivalence and validated
   dependency definitions. The five pinned target names are
   `riemannHypothesis`, `riemannZeta_eq_zero_re`, `LFunction_ne_zero_of_half_lt_re`,
   `LFunction_eq_zero_re`, and `LFunction_eq_zero_re_of_isPrimitive` (see the
   [pinned statements](https://github.com/lsernau/grh-lean/blob/72fead10/grh-compact/src/Statements.lean)).
   Challenge placeholders are not accepted as axioms in
   the solution. Negative tests must reject renamed or weakened statements,
   missing/extra target theorems, changed definitions, and disallowed axioms.
6. **Final acceptance:** both pinned source hashes and full artifact digests
   verified; every declaration of the complete solution checked; all five exact
   challenge statements matched; only the three exact approved axiom signatures
   reported. Record full tool versions, wall time, peak RSS, theorem/declaration
   counts, hashes, and exit status. A timeout, skipped proof, accepted prefix or
   external checker's success is not completion.
