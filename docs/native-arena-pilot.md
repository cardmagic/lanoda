# Experimental native structural arena

The default Lanoda verifier still uses its pure Lucash implementation and
works on Lucash 0.6.0 or later. This local prototype's native path is explicit
opt-in: set `LANODA_NATIVE=1` with a Lucash build that provides the experimental
packed-term host commands. Older Lucash rejects the opt-in clearly instead of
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
views. A rejected operation fails closed. `LANODA_PACKED_DEBUG=1` independently
recomputes every structural metadata row in shell and rejects a discrepancy.

## Test reproducibly

With a supporting Lucash build and ordinary offline package installation:

```sh
python3 scripts/test-native-parity.py --lucash /path/to/native/lucash \
  --baseline-lucash /path/to/lucash-0.6.0
```

The fixture suite compares pure, native and metadata-debug native traces and
axiom assumptions for genuine positive exports. It also checks rejection of a
forged axiom, malformed projection, unbound term, unsupported axiom, insufficient
fuel and explicit missing-runtime error on older Lucash. It is opt-in because
published Lucash does not expose the prototype commands yet. Default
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

This is a bounded prototype, not full-export support. The native term arena
is limited here to 2,000,000 rows; the supporting generic runtime also imposes
a 2 GiB native / 64 MiB 32-bit allocation cap. A seven-word row uses 28 bytes;
the 93,313,601 expression records in the full compact Lean export alone would
exceed the current cap before generated expressions or environment data. A
future production path needs compact segmented host storage and efficient
packed field access instead of keeping all shell term arrays as views. The
native structural path requires a separately reviewed and released Lucash
runtime before it can ship. No proof of the Riemann Hypothesis is claimed.
