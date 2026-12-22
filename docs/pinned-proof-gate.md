# Pinned proof comparison gate

The target is Andrew Sutherland's [published compact solution and challenge](https://math.mit.edu/~drew/shortgrh/), exported from `grh-lean` commit `72fead10` with Lean 4.35.0. This page documents **structural comparison only**; Lanoda has not independently verified the complete Riemann or Generalized Riemann Hypothesis proof.

The comparison tool reads the exact pinned NDJSON 3.1.0 artifacts, rejects digest/count mismatches, and computes ID-independent SHA-256 structural fingerprints over the expression DAG. It ignores binder names, binder-info and `let` nondependence annotations (all semantically irrelevant here). Declaration fingerprints cover declaration kinds, type signatures, universe parameters, definition and opaque values, inductive/constructor/recursor metadata and rules. Theorem proof bodies are deliberately excluded: two different proofs can inhabit the same statement, but the actual solution proofs must separately be checked by Lanoda.

```sh
# From the Lanoda checkout, provide the previously downloaded published files.
python3 scripts/compare-pinned-exports.py /path/to/challenge.ndjson.zst /path/to/compact-solution.ndjson.zst
```

Python 3 and `zstd` (for compressed inputs) are required for this diagnostic only. The tool streams compressed inputs without writing the uncompressed 5 GB file to disk. It preallocates 32 bytes per input expression, so allow at least 3.2 GB RAM for the compact expression fingerprints **plus** name, level, declaration and runtime overhead. No network calls are made. The exact decompressed byte counts and expression counts, plus a 16 MiB per-record cap, bound the input, and the tool never supplies trusted state to the proof checker.

A comparison exit of 0 means structural fingerprints match for the five target theorem statements and all non-placeholder challenge declarations, with the three expected solution axiom names. The single `sorryAx` declaration in the challenge is excluded; it must not occur in the solution. The tool prints `proof_verified: false` even on a structural match. A difference is a rejection of this strict comparison, not a conclusion that two Lean terms are definitionally unequal.

## Measured full comparison

On an Apple Silicon Mac, the bounded comparator ran against the complete authenticated compressed exports in 238.05 seconds (other work concurrently running; not a controlled timing measurement), with 3,164,372,992 bytes peak RSS. The report returned `structural_match: true` and `proof_verified: false`: all five target types matched, and 52,172 of 52,173 challenge declaration records matched, excluding only `sorryAx` (zero missing or differing records). The solution contained 204,583 declaration records and exactly the three expected axiom names. This is a structural comparison of the complete files, not any claim that their proof terms have been independently checked.

## Required final proof acceptance

- Authenticate the complete published export and challenge by their SHA-256 digests, not a prefix.
- Independently verify every solution declaration with Lanoda; no unsupported constructs, skipped judgments, or proof-checking errors.
- Verify the exact signatures (not merely names) of `propext`, `Classical.choice`, and `Quot.sound`. Reject any other solution axiom.
- Require the exact structural comparison to pass, or extend the comparator with independently verified kernel equivalence rather than accepting a difference without checking it.
- Record checker revision, version, full input digest, declaration/theorem counts, time, peak memory, resource bounds, and verdict. A matching statement or other checker's acceptance alone cannot establish this gate.

The lightweight regression suite (`python3 scripts/test-compare-pinned-exports.py`) exercises matching statements with renumbered names and harmless binder annotations, distinct theorem proofs, altered targets and definitions, missing declarations, placeholder rejection, hash pinning, DAG-reference errors, duplicate declarations, oversized inputs, and a genuine Lean-export altered recursor record. It does not exercise a full proof check.
