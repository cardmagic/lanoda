# Experimental native structural arena

The default Lanoda verifier still uses its pure Lucash implementation and
works on Lucash 0.6.0 or later. The native path is explicit opt-in: set `LANODA_NATIVE=1` with Lucash 0.8.0 or newer, which ships the experimental `std:terms` native arena and its packed-term commands. Older Lucash rejects the opt-in clearly instead of
silently accepting a proof or silently falling back. The pure default does not
require any new runtime or external extension package.

The generic native arena stores immutable term IDs, exact numeric fields and
explicit child/binder masks. Native code performs checked structural lift and
substitution only. Lanoda's parser validates input, shell code retains opaque
leaf payloads and materialized term views, and every inference, conversion,
inductive-family, recursor and axiom rule remains in Lucash. The native
structural library is part of the verifier's trusted computing base when
selected; the verifier does not accept an untrusted native or Wasm proof
verdict. Structural IDs, generated interning keys, rewrite counts/epochs,
resource caps and result fuel are reconciled across the native and shell
views. Shell recursion and native logical traversal depth have separate
explicit resource bounds: native calls preserve the conservative shell-side
guard of fewer than 124 function frames and request at most the host's
unchanged hard limit of 100 traversal steps. The host does not allocate shell
frames. Memo hits enforce the required relative native traversal depth,
including nested hits; they consume one fuel unit. The pure checker keeps its
existing shell recursion and fuel checks. Before using the arena, the checker
requires every command the selected modes can call and names the first missing
one. Each native call must report success, and its outputs start as invalid
receipts, so a failed or incomplete operation rejects the export immediately.
Fuel or depth exhausted inside a native rewrite rejects the check. Depending on
host behavior, the diagnostic may be `native structural lift failed`,
`native structural substitute failed`, `structural fuel exhausted` or
`structural recursion limit exceeded`. Fatal host failures can exit with status 2.

`LANODA_PACKED_DEBUG=1` additionally compares each source or shell-generated
row with the fields the shell submitted. For rows appended by a native rewrite
it requires backward child references and empty unused fields. It then
recomputes the metadata of both kinds in shell and rejects a discrepancy. It
does not recompute the lift or substitution itself; the differential tests
below compare those results with the pure checker.

## Test reproducibly

With Lucash 0.8.0 and ordinary offline package installation:

```sh
python3 scripts/test-native-parity.py --lucash /path/to/lucash-0.8.0 \
  --baseline-lucash /path/to/lucash-0.6.0
```

The fixture suite compares pure, native and metadata-debug native traces and
axiom assumptions for genuine positive exports. It also checks rejection of a
forged axiom, malformed projection, unbound term, unsupported axiom, insufficient
fuel and explicit missing-runtime error on older Lucash. Rejections must
produce the same trace in all modes. Three fixtures must pass at their exact
pure fuel cost and fail at smaller budgets. If the host lacks an optional
command, the test checks that selecting its mode rejects. A separate warmed
40-level term rewrite through 90 shell frames reproduces the former shared
ceiling rejection and compares exact ID and fuel in all three modes; a
130-frame shell call must still reject in all modes. It is opt-in because this backend is experimental and the pure checker remains the independent reference. Default
`lucash scripts/self-check.lsh` continues to test the pure checker on the
existing minimum runtime. Both paths use the same checker budgets and input.

Before the opt-in wrapper, the isolated native backend and pure shell
reference checked the exact 19,841-record real prefix with byte-identical
traces: 522 completed declarations, 109 theorems, one validated axiom,
101,486 expressions, 987 levels and 264,621 remaining fuel. On the same
optimized binary, absolute elapsed times were 374.95 seconds pure and 204.95
seconds native (CPU 370.82 and 200.52 seconds). A separate exact 25,982-record
combined checker experiment completed 626 declarations and 177 theorems,
with two standard axiom assumptions, 209,540 expressions, 1,169 levels and
1,442,235 fuel used in 323.28 seconds. The complete trace matched the prior
successful pure reference byte-for-byte. These are bounded workload results,
not verification of the full compact export. The opt-in wrapper itself has
separate genuine fixture parity, negative tests and the existing 0.6 default
full-suite regression.

Review hardened the native cache so that a result cannot bypass a tighter
traversal limit. Under the earlier conservative shared-stack caller this
rejected the genuine compact prefix at `Char.ofNatAux` (record 11,428).
With separate bounded shell and native stacks, the reviewed host accepted
the complete same 25,982-record input in 312.397 seconds, with exactly the
same complete trace hash
`a293fe5b3b0503404b19f30151cd53e309f78073f3575210ce92761cbcdc6a70`,
626 declarations, 177 dependency theorems, 2 validated standard axioms,
209,540 expressions, 1,169 levels and 1,442,235 fuel. This was an isolated
combined-checker experiment under an unchanged total 5,000,000 fuel /
999,999 per-declaration cap and 900-second time cap. It is not a full
mathematical proof, nor an assertion of full-export scale. Maximum RSS was
325,648,384 bytes; elapsed timing is absolute, not a controlled comparison.

## Released Lucash 0.8.0 integration

On the merged kernel and performance changes, both modes of the released
Lucash 0.8.0 binary checked the same exact 25,982-record compact export prefix
(input SHA-256 `b09865f8208551b8bd161bd1de507b25c358d12f9a8ca04823d0d9ce66332b0e`),
under the same total 5,000,000 and per-declaration 999,999 fuel caps. Both
returned 177 verified dependency theorems, two validated standard axioms,
209,540 expressions, 1,169 levels and 1,442,235 used fuel. The complete
trace was byte-identical to the previous reference (hash above).

| Mode | Wall seconds | User CPU seconds | Peak RSS bytes |
| --- | ---: | ---: | ---: |
| Pure | 801.00 | 795.12 | 151,257,088 |
| Native | 337.57 | 333.06 | 216,514,560 |

The observed speedup is about 2.37× in elapsed time and 2.37× in user CPU;
the native run overlapped the integration test suite, so these are one-run
measurements, not a universal speed guarantee. Native retains duplicate shell
views and used more memory. The default 0.6.0 reference passed 214 tests,
27 verified guard postconditions, and all 33 diagnostic tests. All 22
fixture/budget cases passed in pure, native and metadata-debug native modes,
plus independent shell/native depth guards and old-runtime rejection.

This is a bounded prototype, not full-export support. The native term arena
is limited here to 2,000,000 rows; the supporting generic runtime also imposes
a 2 GiB native / 64 MiB 32-bit allocation cap. A seven-word row uses 28 bytes;
the 93,313,601 expression records in the full compact Lean export alone would
exceed the current cap before generated expressions or environment data. A
future production path needs compact segmented host storage and efficient
packed field access instead of keeping all shell term arrays as views. The native structural path uses the released Lucash 0.8.0 runtime. No proof of the Riemann Hypothesis is claimed.


## Optional compact rows and canonical application batches

A host build that includes these experimental primitives can additionally run
with `LANODA_COMPACT=1 LANODA_BATCH_APP=1 LANODA_NATIVE=1`. The ordinary
released 0.8.0 native path and pure default are unchanged. The compact store
preserves exact original row fields and IDs. The batch parser accepts only
canonical application records with sequential IDs, already-defined children
and bounded input (256 records / 32 KiB). Other valid record shapes fall
back to the existing typed parser. After each batch, the expression counter
and the native row count must both have advanced by exactly the number of
submitted records. A malformed batch fails closed; its diagnostic gives the
last line read, at or after the bad record. Debug mode disables batching
and independently rechecks row structure and metadata. There is no separate
non-native fast path for application records.

`scripts/test-native-parity.py --scalable --lucash /path/to/candidate`
checks the explicit compact/batch mode against the pure reference and
metadata-debug native checking. Trace counters reuse the existing dense
next-ID counters, with an explicit diagnostic cross-check against array
lengths. No proof rule, assumption whitelist, or fuel ceiling changes.


## Experimental explicit structural and inference work stacks

A host supporting the iterative term operations can be selected with
`LANODA_NATIVE=1 LANODA_DEEP_STRUCTURAL=1 LANODA_ITERATIVE_INFER=1`.
The last two switches are independent opt-ins and also work without
`LANODA_NATIVE=1`, using pure Lucash work stacks. The old recursive paths,
100-level native traversal limit, shell call-frame guard, and fuel limits
remain the defaults. Each visited expression still pays the same fuel,
with the same child order and completed memoization. All type, conversion,
binder, recursor and axiom checks remain in the checker.

Each pure work stack holds at most 512 frames, including the root. A
structural rewrite therefore accepts 511 nested child levels and rejects 512
with `structural work stack limit exceeded`; inference rejects likewise with
`inference work stack limit exceeded`. The native deep operations receive the
same limit of 512, but the host does its own frame accounting and may reject
at the edge. The shell guards still apply: nested checker calls, such as
conversion, normalization and projection, use ordinary shell frames.

`scripts/test-iterative-parity.py --lucash /path/to/candidate` compares the
default pure checker with the pure, native and metadata-debug iterative modes.
It covers both stack limits, fuel exhaustion and the shell guard.
`tests/structural-depth.test.lsh` covers the pure structural limits without
a native host.

The previously rejected 3,889-record diagnostic dependency slice of a genuine
List.Sublist definition passed both the pure and native iterative paths with
identical traces (25 declaration records, four dependency theorems, zero
axiom assumptions; 243,976 fuel). Changing the final declaration's value
to its type was rejected by both. This is evidence for that isolated
definition, not verification of the full proof export.
