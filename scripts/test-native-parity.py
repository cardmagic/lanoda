#!/usr/bin/env python3
"""Differential for an explicitly opt-in generic packed-term host.

Run with the released Lucash 0.8.0 native primitives.
The default proof verifier remains the pure Lucash implementation.
"""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent


def run(lucash, path, fuel, native, debug=False, scalable=False):
    env = {**os.environ, "LANODA_NATIVE": str(int(native)),
           "LANODA_PACKED_DEBUG": str(int(debug)), "LUCASH_OFFLINE": "1",
           "LANODA_COMPACT": str(int(scalable and native)),
           "LANODA_BATCH_APP": str(int(scalable and native and not debug)),
           "LANODA_FAST_APP": "0", "LANODA_TRACE_COUNTS_DEBUG": "1"}
    return subprocess.run([lucash, "scripts/measure-export.lsh", str(path), str(fuel), "--trace"],
                          cwd=ROOT, env=env, capture_output=True, timeout=120)


def compare(lucash, path, fuel, expected, diagnostic=None, scalable=False):
    control = run(lucash, path, fuel, False)
    pilot = run(lucash, path, fuel, True, scalable=scalable)
    debug = run(lucash, path, fuel, True, True, scalable=scalable)
    for mode, result in (("pure", control), ("native", pilot), ("native debug", debug)):
        if result.returncode != expected:
            raise AssertionError(f"{path.name} {mode}: expected {expected}, got {result.returncode}: "
                                 f"{result.stderr.decode(errors='replace')}")
        if expected:
            assert b"Checked " not in result.stdout, f"{path.name}: false acceptance"
            assert diagnostic in result.stderr, f"{path.name}: wrong rejection {result.stderr!r}"
    if expected == 0:
        assert control.stdout == pilot.stdout == debug.stdout, f"{path.name}: trace mismatch"
        assert control.stderr == pilot.stderr == debug.stderr, f"{path.name}: assumptions mismatch"
    else:
        # Fail-closed is the required result; a stricter native resource ceiling
        # can reject earlier, but no native proof verdict may be manufactured.
        assert control.stdout.startswith(b"Parsed:") or not control.stdout
    print(f"PASS {path.name} fuel={fuel}: expected exit {expected}")


def compare_warm_depth(lucash):
    outputs = []
    for native, debug in ((False, False), (True, False), (True, True)):
        env = {**os.environ, "LANODA_NATIVE": str(int(native)),
               "LANODA_PACKED_DEBUG": str(int(debug)), "LUCASH_OFFLINE": "1"}
        args = [lucash, "scripts/check-native-depth.lsh"]
        result = subprocess.run(args, cwd=ROOT, env=env, capture_output=True, timeout=120)
        assert result.returncode == 0, result.stderr
        outputs.append(result.stdout)
        too_deep = subprocess.run(args + ["shell-limit"], cwd=ROOT, env=env,
                                  capture_output=True, timeout=120)
        assert too_deep.returncode == 1, (too_deep.returncode, too_deep.stderr)
        assert b"recursion limit exceeded" in too_deep.stderr, too_deep.stderr
        assert b"warm depth parity" not in too_deep.stdout, too_deep.stdout
    assert outputs == [b"warm depth parity: 81 9918\n"] * 3, outputs
    print("PASS warm native structural depth and independent shell guard in all three modes")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lucash", required=True)
    parser.add_argument("--baseline-lucash", help="older compatible Lucash without packed-term primitives")
    parser.add_argument("--scalable", action="store_true", help="exercise compact and batched opt-in native mode")
    args = parser.parse_args()
    fixtures = ROOT / "fixtures"
    accepted = ["eq_refl.ndjson", "nat.ndjson", "composition.ndjson", "rec-natInduction.ndjson",
                "rec-eqRecRefl.ndjson", "proj-finValue.ndjson", "proj-dependentTypeProjection.ndjson",
                "family-natLeElimination.ndjson",
                "large-nat-comparison.ndjson", "large-nat-arithmetic.ndjson",
                "higher-order-accessibilityChildRec.ndjson", "higher-order-dependentHigherOrderRec.ndjson",
                "higher-order-mixedHigherOrderRec.ndjson", "function-eta-funext.ndjson",
                "function-eta-etaDependent.ndjson", "function-eta-etaNested.ndjson",
                "proof-nestedRecheck.ndjson", "proof-nestedRecheckDataValid.ndjson", "proof-nestedEtaProof.ndjson",
                "proof-nestedTransportProof.ndjson", "rec-nonemptyElim.ndjson"]
    for name in accepted:
        compare(args.lucash, fixtures / name, 999999, 0, scalable=args.scalable)
    rejected = [("broken.ndjson", b"unbound variable"), ("axiom.ndjson", b"axiom"),
                ("forged-propext.ndjson", b"axiom"),
                ("nested-nestedElimination.ndjson", b"unsupported nested recursor"),
                ("proof-nestedRecheckWrongDomain.ndjson", b"type mismatch"),
                ("proof-nestedRecheckDataWrong.ndjson", b"type mismatch at expression 98 (expected 97)"),
                ("proof-nestedEtaDataWrong.ndjson", b"type mismatch at expression 132 (expected 93)"),
                ("proof-nestedTransportDataWrong.ndjson", b"type mismatch at expression 172 (expected 113)"),
                ("rec-nonemptyLargeElimination.ndjson", b"wrong generic recursor signature Nonempty.rec")]
    for name, error in rejected:
        compare(args.lucash, fixtures / name, 999999, 1, error, scalable=args.scalable)
    compare(args.lucash, fixtures / "eq_refl.ndjson", 1, 1, b"fuel exhausted", scalable=args.scalable)
    with tempfile.TemporaryDirectory(prefix="lanoda-native-negative-") as scratch:
        forged = Path(scratch) / "altered-projection.ndjson"
        text = (fixtures / "proj-pprodSecond.ndjson").read_text()
        old = '"idx":1,"struct":1,"typeName":15'
        assert old in text
        forged.write_text(text.replace(old, '"idx":2,"struct":1,"typeName":15', 1))
        compare(args.lucash, forged, 999999, 1, b"projection", scalable=args.scalable)
    compare_warm_depth(args.lucash)
    if args.baseline_lucash:
        result = run(args.baseline_lucash, fixtures / "eq_refl.ndjson", 999999, False)
        assert result.returncode == 0, result.stderr
        result = run(args.baseline_lucash, fixtures / "eq_refl.ndjson", 999999, True)
        assert result.returncode == 1 and b"native arena requires Lucash packed term support" in result.stderr
        print("PASS older Lucash pure default and native missing-runtime rejection")
    print(f"{len(accepted) + len(rejected) + 2} fixture/budget cases passed in all three modes")


if __name__ == "__main__":
    main()
