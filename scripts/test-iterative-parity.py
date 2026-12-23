#!/usr/bin/env python3
"""Differential for an explicitly opt-in generic packed-term host.

Run with the released Lucash 0.8.0 native primitives.
The default proof verifier remains the pure Lucash implementation.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent


def run(lucash, path, fuel, native, debug=False, deep=False):
    env = {**os.environ, "LANODA_NATIVE": str(int(native)),
           "LANODA_PACKED_DEBUG": str(int(debug)), "LUCASH_OFFLINE": "1",
           "LANODA_DEEP_STRUCTURAL": str(int(deep)), "LANODA_ITERATIVE_INFER": str(int(deep)),
           "LANODA_COMPACT": str(int(deep and native)), "LANODA_BATCH_APP": str(int(deep and native and not debug)),
           "LANODA_TRACE_COUNTS_DEBUG": "1"}
    return subprocess.run([lucash, "scripts/measure-export.lsh", str(path), str(fuel), "--trace"],
                          cwd=ROOT, env=env, capture_output=True, timeout=120)


def compare(lucash, path, fuel, expected, diagnostic=None):
    control = run(lucash, path, fuel, False)
    pure_deep = run(lucash, path, fuel, False, deep=True)
    pilot = run(lucash, path, fuel, True, deep=True)
    debug = run(lucash, path, fuel, True, True, deep=True)
    for mode, result in (("pure", control), ("pure iterative", pure_deep), ("native iterative", pilot), ("native iterative debug", debug)):
        if result.returncode != expected:
            raise AssertionError(f"{path.name} {mode}: expected {expected}, got {result.returncode}: "
                                 f"{result.stderr.decode(errors='replace')}")
        if expected:
            assert b"Checked " not in result.stdout, f"{path.name}: false acceptance"
            assert diagnostic in result.stderr, f"{path.name}: wrong rejection {result.stderr!r}"
    if expected == 0:
        assert control.stdout == pure_deep.stdout == pilot.stdout == debug.stdout, f"{path.name}: trace mismatch"
        assert control.stderr == pure_deep.stderr == pilot.stderr == debug.stderr, f"{path.name}: assumptions mismatch"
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
    print("PASS warm native structural depth and independent shell guard in all differential modes")


def deep_application_fixture(path, wrong=False):
    """Synthetic 150-deep application, with an independently obvious type."""
    records = [json.loads((ROOT / "fixtures/composition.ndjson").read_text().splitlines()[0])]
    for idx, name in enumerate(("deepAppProof", "P", "f", "x"), 1):
        records.append({"in": idx, "str": {"pre": 0, "str": name}})
    next_id = 0

    def expr(tag, payload):
        nonlocal next_id
        idx = next_id
        next_id += 1
        records.append({"ie": idx, tag: payload})
        return idx

    def binder(tag, name, domain, body):
        return expr(tag, {"binderInfo": "default", "name": name, "type": domain, "body": body})

    prop = expr("sort", 0)
    zero, one, two = (expr("bvar", index) for index in range(3))
    func_type = binder("forallE", 4, zero, one)
    theorem_type = binder("forallE", 2, prop,
                          binder("forallE", 3, func_type,
                                 binder("forallE", 4, one, two)))
    body = zero
    for idx in range(150):
        fn = two if wrong and idx == 0 else one
        body = expr("app", {"fn": fn, "arg": body})
    value = binder("lam", 2, prop, binder("lam", 3, func_type,
                                        binder("lam", 4, one, body)))
    records.append({"thm": {"all": [1], "name": 1, "levelParams": [],
                            "type": theorem_type, "value": value}})
    path.write_text("".join(json.dumps(record, separators=(",", ":"), sort_keys=True) + "\n"
                            for record in records))


def compare_deep_application(lucash):
    with tempfile.TemporaryDirectory(prefix="lanoda-deep-") as scratch:
        valid = Path(scratch) / "deep-app.ndjson"
        wrong = Path(scratch) / "deep-app-wrong.ndjson"
        deep_application_fixture(valid)
        deep_application_fixture(wrong, wrong=True)
        reference = run(lucash, valid, 999999, False)
        assert reference.returncode == 1 and b"recursion limit exceeded" in reference.stderr, reference.stderr
        accepted = [run(lucash, valid, 999999, native, debug, deep=True)
                    for native, debug in ((False, False), (True, False), (True, True))]
        assert all(result.returncode == 0 and b"Checked 1 theorem" in result.stdout for result in accepted), accepted
        assert accepted[0].stdout == accepted[1].stdout == accepted[2].stdout
        for native, debug in ((False, False), (True, False), (True, True)):
            result = run(lucash, wrong, 999999, native, debug, deep=True)
            assert result.returncode == 1 and b"non-function" in result.stderr, result.stderr
        print("PASS 150-deep application requires explicit iterative modes; corrupted term rejects")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lucash", required=True)
    parser.add_argument("--baseline-lucash", help="older compatible Lucash without packed-term primitives")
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
        compare(args.lucash, fixtures / name, 999999, 0)
    rejected = [("broken.ndjson", b"unbound variable"), ("axiom.ndjson", b"axiom"),
                ("forged-propext.ndjson", b"axiom"),
                ("nested-nestedElimination.ndjson", b"unsupported nested recursor"),
                ("proof-nestedRecheckWrongDomain.ndjson", b"type mismatch"),
                ("proof-nestedRecheckDataWrong.ndjson", b"type mismatch at expression 98 (expected 97)"),
                ("proof-nestedEtaDataWrong.ndjson", b"type mismatch at expression 132 (expected 93)"),
                ("proof-nestedTransportDataWrong.ndjson", b"type mismatch at expression 172 (expected 113)"),
                ("rec-nonemptyLargeElimination.ndjson", b"wrong generic recursor signature Nonempty.rec")]
    for name, error in rejected:
        compare(args.lucash, fixtures / name, 999999, 1, error)
    compare(args.lucash, fixtures / "eq_refl.ndjson", 1, 1, b"fuel exhausted")
    with tempfile.TemporaryDirectory(prefix="lanoda-native-negative-") as scratch:
        forged = Path(scratch) / "altered-projection.ndjson"
        text = (fixtures / "proj-pprodSecond.ndjson").read_text()
        old = '"idx":1,"struct":1,"typeName":15'
        assert old in text
        forged.write_text(text.replace(old, '"idx":2,"struct":1,"typeName":15', 1))
        compare(args.lucash, forged, 999999, 1, b"projection")
    compare_warm_depth(args.lucash)
    compare_deep_application(args.lucash)
    if args.baseline_lucash:
        result = run(args.baseline_lucash, fixtures / "eq_refl.ndjson", 999999, False)
        assert result.returncode == 0, result.stderr
        result = run(args.baseline_lucash, fixtures / "eq_refl.ndjson", 999999, True)
        assert result.returncode == 1 and b"native arena requires Lucash packed term support" in result.stderr
        print("PASS older Lucash pure default and native missing-runtime rejection")
    print(f"{len(accepted) + len(rejected) + 2} fixture/budget cases passed in all differential modes")


if __name__ == "__main__":
    main()
