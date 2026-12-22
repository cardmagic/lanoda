# Packed arena experiment (not in the proof checker)

This optional Rust prototype deliberately does **not** verify Lean proofs,
axioms, names, declaration signatures, or the complete export schema. It
reads the expression and universe DAG shape, computes two structural flags
(free binder depth and whether a universe parameter occurs), and performs
batched de Bruijn lifts. It retains leaf identities but not literal contents
or constant universe lists. No prototype output is trusted by Lanoda, and
no Rust build or binary is needed to run the actual verifier. The prototype
has bounded input (128 MiB), query files (1 MiB), lift requests (10,000),
recursion (100 nested calls), fuel (10M recursive lift invocations), and
generated/rewrite cache sizes; these are experimental operation bounds,
**not** the kernel's bounds. Both runners validate the complete query file before performing any lift: three unsigned decimal u32 fields per
line, a prior input expression ID, a cutoff, and a nonzero lift amount. The
final line may omit its newline.

## Reproduce and test

From the Lanoda root, with Rust/Cargo and the normal Lucash toolchain installed:

```sh
cargo test --locked --manifest-path benchmarks/packed-arena/Cargo.toml
cargo build --release --locked --manifest-path benchmarks/packed-arena/Cargo.toml
python3 benchmarks/packed-arena/differential.py fixtures/eq_refl.ndjson --queries 12
python3 benchmarks/packed-arena/differential.py /path/to/19841-record-prefix.ndjson
```

The second differential command expects the pinned 1,113,199-byte prefix
SHA-256 `0dfef12ee968951a27e4e416147101b0ef64d73308debea7c7da96a1718d751e`
from [the larger-proof roadmap](../../docs/verification-roadmap.md).
The harness itself compares arbitrary supported inputs up to 8 MiB, checks
complete metadata and lift output byte-for-byte, and rejects any discrepancy.
Lifts are selected deterministically from actual open composite terms with
small tree depth, then repeated to exercise sharing. This is differential
structural testing, not fuzzing or a proof-checking result.

## Initial measurements

Apple M2 Ultra / Lucash 0.7.0 / Rust 1.97.0, measured on the exact 19,841-row
prefix (process elapsed time and peak resident set size from `/usr/bin/time -l`):

| Operation | Lucash wall s / RSS | native prototype wall s / RSS | Differential result |
|---|---:|---:|---|
| Parse and emit structural metadata | 13.88 / 28.61 MB | 0.11 / 3.05 MB | All 16,121 rows matched |
| Parse and 1,500 lift queries, emit results and generated nodes | 24.58 / 35.45 MB | 0.02 / 4.52 MB | All 1,500 result IDs and 8,562 generated node records matched |

The native prototype is not doing all the validation the Lucash parser does.
These short timings were not controlled for other workloads, platform and
file cache effects; they establish potential in bulk operations, not a
full-kernel speedup or a production-quality parser. Measure actual proof
acceptance separately using `scripts/measure-export.lsh`.

Native-only structural metadata throughput on progressively larger, complete-
declaration prefixes of the same authenticated compact export (does not
check any declaration or claim equality with Lucash at these sizes):

| Input bytes | Records | Expressions | Wall seconds | Peak RSS |
|---:|---:|---:|---:|---:|
| 1,043,054 | 18,604 | 15,060 | 0.02 | 3.00 MB |
| 10,479,239 | 196,688 | 174,756 | 0.14 | 7.72 MB |
| 104,817,331 | 1,945,846 | 1,791,830 | 1.39 | 40.21 MB |

Input SHA-256 respectively:
`a3927f5cc5f61a856bb29850f0a4a8894cb720ac3ef6b9b05ed42f6d38d7bca0`,
`c7de9656c527a52d9d78d560cc671b61052cbc64fe62a68ac30b79840f918f2c`,
`ea0176b99d774ba3d186b366e61b099d44ddcd90e0eac2306351ca0664a89d48`.

On macOS, for one of these exact extracts using the locally built prototype binary:

```sh
/usr/bin/time -l benchmarks/packed-arena/target/release/lanoda-arena-prototype metadata /path/to/prefix.ndjson > /dev/null
```

A packed input-expression record uses 20 bytes in this prototype (three u32
fields, free-depth u32, tag and universe flag plus padding). The complete
compact export has 93,313,601 expression records, or roughly 1.87 GB at 20
bytes each before any allocation headroom, literal storage, universe argument
lists, generated expressions, maps, or checked environment. Thus even this
representation needs serious additional accounting for full verification.

## Integration design

Keep the verifier and all proof rules in Lucash. Move immutable DAG storage,
metadata, lift, substitution, exact interning and bounded pure normalization
operations to a narrow, reviewed structural backend. Every result needs the
same validation invariants and differential fixtures; reject mismatches,
traps, stale handles, invalid IDs, and resource exhaustion rather than assume
anything about a proof. Type inference, context checking, inductive positivity,
elimination and axiom/target checks must remain independent kernel decisions.

The Lucash 0.7 `lucash-v1` Wasm API permits at most 16 signed i64 arguments,
one signed i64 result, and 4 MiB guest memory with one million Wasm fuel units.
Each call instantiates fresh state, with no byte buffers, array parameters,
or host imports. It cannot transport these batches or retain a packed arena.
Making one scalar call per DAG operation is not an acceleration strategy.

A useful next API is an opt-in, capability-bounded `lucash-v2` extension session
with reusable guest state, an exact typed bytes/record-vector input/output ABI,
and explicit create/reset/close operations. A session needs bounded transfer,
memory, instructions, recursion, and total work accounting; validate every
length/offset/index and reject or invalidate the session on trap. Avoid
arbitrary guest filesystem/network access. A full proof may need more than
wasm32's 4 GiB address space once generated nodes are included, so use a
host-owned segmented packed arena or bounded guest windows with explicit
handles rather than assuming a single unbounded guest heap. Prototype batch
lift and substitution first; then compare identical proof frontiers and
negative fixtures before enabling acceleration. No such production ABI or
proof-verification speedup is implemented by this experiment.
