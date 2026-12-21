# Bounded Init.Prelude gate

The first Lean module is `Init.Prelude`. This optional development diagnostic
runs locally against pinned Lean **4.34.0** and lean4export **v4.34.0**, or
Lean **4.35.0** with its bundled exporter and Nanoda, rather than
treating progress on a prefix of a larger Mathlib export as Prelude coverage.
It uses Python 3.11+ for orchestration only. The independent checker is still
Lanoda, written in Lucash.

Pinned sources:
- [Lean 4.34.0 Prelude](https://github.com/leanprover/lean4/blob/293d5d0c0c3f3dded4688b3ccd6a33939ac5102b/src/Init/Prelude.lean) (commit 293d5d0c0c3f3dded4688b3ccd6a33939ac5102b).
- [Lean native replay tool](https://github.com/leanprover/lean4/blob/293d5d0c0c3f3dded4688b3ccd6a33939ac5102b/src/LeanChecker.lean).
- [lean4export v4.34.0](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680), NDJSON 3.1.0.

With the pinned tools already installed and exporter built according to its
README (this command downloads and installs nothing):

```sh
python3 scripts/prelude-gate.py \
  --lean-bin /path/to/lean-4.34.0/bin \
  --exporter-root /path/to/lean4export \
  --out /path/to/new/prelude-baseline
```

For the checksum-pinned official **Darwin ARM64** 4.35.0 distribution
with its bundled tools (other architecture binaries are not yet pinned):

```sh
python3 scripts/prelude-gate.py --lean-version 4.35.0 \
  --lean-bin /path/to/lean-4.35.0/bin \
  --out /path/to/new/prelude435-baseline
```

This verifies the bundled Lean, leanchecker, leanexport and Nanoda
executable hashes from the official checksum-verified archive before execution,
and additionally records an independent strict Nanoda result on the exact
export bytes; failure prevents full acceptance. No unapproved axiom is
permitted by the gate.

The driver checks the Lean commit and, for 4.34.0, tracked exporter checkout,
runs `lean4export Init.Prelude` (or bundled `leanexport Init.Prelude` in 4.35.0) (default safe/non-internal roots and transitive
dependencies; not unsafe or all private declarations), then
`leanchecker --fresh --verbose Init.Prelude` against the original compiled
environment. The latter replays constants via Lean's own kernel into a fresh
environment and is not an external Lean checker or a recheck of the NDJSON.
The final step invokes the actual Lanoda bounded probe. No exporter code or
oracle judgment is used to change Lanoda's verdict.

The exporter is capped at 32 MiB and 60 seconds; Lean oracle at 120 seconds.
The Lanoda probe defaults to at most 10,000 records, 2 MiB, 999,999 fuel and
120 seconds. Explicitly use `--full` on the Prelude gate to attempt the entire
export, still capped at 100,000 records, 8 MiB, 999,999 fuel and 300 seconds
(the caller may choose a shorter timeout). This does not imply the current
checker can complete it. Acceptance requires successful replay plus exactly
matching full byte count, record count, SHA-256, final declaration count, EOF
selection, zero exit status from Lanoda, and no unapproved axiom names. Prefix success is never full success. The command returns 1 when
the gate is incomplete or rejected and records the reasons in `ledger.json`
alongside the export, probe JSON and oracle log.

## Measured baseline

On an Apple Silicon Mac, both independent exports of the local 4.34.0 module
had the same SHA-256:

- 3,741,967 bytes; 64,110 NDJSON records.
- 1,824 declaration records: 1,527 definitions, 154 theorems, 126 inductive
  groups, 10 opaque definitions, 4 quotient primitives, 3 axiom records.
- SHA-256 `722f07cb6dad191bcdd176eb17fe77db8635dc53b364b4ad174081f7d340848d`.
- The axiom records are `Quot.sound`, `Classical.choice` and `sorryAx`. The last is not approved. Strict full acceptance must fail rather than silently grant this axiom or skip any declarations.
- Native replay exit 0 in approximately 0.3 seconds.
- Lanoda prefix selected 9,989 records (551,187 bytes), last completed
  declaration 14: `rfl` at record 470. Rejected declaration 15:
  `eq_of_heq` at record 568, because `HEq.rec` is unknown. Roughly 7 seconds,
  25 MiB RSS. Zero theorems accepted on this prefix.

This baseline measures the installed 4.34.0 artifact, not MIT's Lean 4.35.0
compact GRH export or its target statements. The exact 4.35.0 Prelude should
later be measured separately using the matching exporter/toolchain
and hashes; no large toolchain download is required for this baseline.

## Independent export oracle

Lean native replay is a useful reference for the original compiled module, not
an independent check of the NDJSON bytes. Lean 4.35.0 pins
[nanoda](https://github.com/ammkrn/nanoda_lib/tree/3a2407216ee84a75f9e1aead6803d0578be06ae7)
at a revision whose parser supports format 3.1.0. An external comparison must
check exactly the same export digest and reject unapproved axioms; neither
oracle output nor exporter rule metadata is used as proof evidence by Lanoda.
### Lean 4.35 cross-check

On a separate Apple Silicon machine, an isolated official Lean 4.35.0
distribution (archive SHA-256
`c0c6f34f35ba1dcc5c4a5fd106fefab9eb5e8469712624dd2c868d51b63177c2`)
provided the exact kernel commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`,
`leanexport` and bundled Nanoda 0.4.19. Two exports were byte-identical:
65,406 records, 3,811,816 bytes, 1,840 declaration records, SHA-256
`c0bf61671862bccf835bf742babc112328defb59ffba1c4cbd7bd74e03152768`.
Lean native replay passed (0.637 seconds). Nanoda independently accepted an
actual `eq_of_heq` dependency export (257 records, 13,153 bytes), and rejected
the same export with a loose bound-variable theorem value. The strict whole
Prelude export was rejected for the unapproved `sorryAx` at record 54683.
A separately labeled diagnostic run skipping unapproved axioms did not
permit the axiom and explicitly reported checking 2,120 expanded declarations
with `sorryAx` skipped. This
is not a strict pass and does not prove Lanoda accepts the Prelude.

The paired Lanoda 4.34.0 run advanced to record 5998 (181 declarations,
13 dependency theorems, zero axiom assumptions) before the 180-second timeout,
not a deterministic rejection. The separate MIT 4.35 prefix progress is
recorded in the [verification roadmap](verification-roadmap.md). Neither
verifier nor replay result is used to bypass a Lanoda proof check.

On the exact [MIT compact solution](https://math.mit.edu/~drew/shortgrh/compact-solution.ndjson.zst)
bytes (published full uncompressed SHA-256
`ab7b4223b9bd748a1aa68bdb63afb6d6264121fc834aadba7ba3d3796c32115b`, not
verified for the whole file), the 6,282-record prefix
(354,591 bytes; SHA-256
`e8f11161af8a4a8bd5382c36462f6f25b56bb10a5fc21f947bbbd448f66802df`)
passed strict Nanoda in 0.015 seconds (258 expanded declarations). The
7,010-record prefix SHA-256
`4ea0d1ade87f14589e9f42c1f1bdc6b16e44d9edb618988940510e8c597a44d1`
also passed in 0.014 seconds (272 expanded declarations). Only the first
65,536 compressed bytes were fetched, by a verified HTTP 206 range; the
selected complete-line bytes matched the prior independently fetched bounded
MacBook sample used for Lanoda prefix measurement exactly. This is
an independent oracle, not a substitute for Lanoda checking.
