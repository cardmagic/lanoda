#!/usr/bin/env python3
"""Differential for the opt-in iterative structural and inference work stacks.

Run with a host that provides the compact, batched and deep packed-term commands.
The default proof verifier remains the pure Lucash implementation.
"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
FUEL = b"kernel fuel exhausted"
NATIVE_LIMIT = b"lanoda: native structural "
# Native and debug switches for the three explicit iterative modes.
DEEP_MODES = ((False, False), (True, False), (True, True))


def environment(native, debug=False, deep=False):
    """Select every checker mode explicitly; inherited switches must not leak in."""
    switches = {"NATIVE": native, "PACKED_DEBUG": debug, "DEEP_STRUCTURAL": deep, "ITERATIVE_INFER": deep,
                "COMPACT": deep and native, "BATCH_APP": deep and native and not debug,
                "TRACE_COUNTS_DEBUG": True}
    env = {name: value for name, value in os.environ.items() if not name.startswith("LANODA_")}
    env.update({f"LANODA_{name}": str(int(value)) for name, value in switches.items()})
    return {**env, "LUCASH_OFFLINE": "1"}


def run(lucash, path, fuel, native, debug=False, deep=False):
    return subprocess.run([lucash, "scripts/measure-export.lsh", str(path), str(fuel), "--trace"],
                          cwd=ROOT, env=environment(native, debug, deep), capture_output=True, timeout=120)


def compare(lucash, path, fuel, expected, diagnostic=None, resource=False):
    control = run(lucash, path, fuel, False)
    pure_deep = run(lucash, path, fuel, False, deep=True)
    pilot = run(lucash, path, fuel, True, deep=True)
    debug = run(lucash, path, fuel, True, True, deep=True)
    for mode, result in (("pure", control), ("pure iterative", pure_deep), ("native iterative", pilot), ("native iterative debug", debug)):
        # Native hosts abort directly with status 2 on a bounded resource failure.
        # Permit only the exact documented resource diagnostic, never a crash.
        native_resource = resource and mode.startswith("native")
        status_ok = result.returncode == expected or (native_resource and expected == 1 and result.returncode == 2 and b"structural fuel exhausted" in result.stderr)
        if not status_ok:
            raise AssertionError(f"{path.name} {mode}: expected {expected}, got {result.returncode}: "
                                 f"{result.stderr.decode(errors='replace')}")
        if expected:
            assert b"Checked " not in result.stdout, f"{path.name}: false acceptance"
            # Fuel can run out inside a native rewrite, which reports its own error.
            allowed = (diagnostic, NATIVE_LIMIT, b"structural fuel exhausted") if native_resource else (diagnostic,)
            assert any(text in result.stderr for text in allowed), \
                f"{path.name} {mode}: wrong rejection {result.stderr!r}"
    # Rejections must also stop at the same declaration with the same trace.
    assert control.stdout == pure_deep.stdout == pilot.stdout == debug.stdout, f"{path.name}: trace mismatch"
    assert control.stderr == pure_deep.stderr, f"{path.name}: pure diagnostics mismatch"
    if not resource:
        assert control.stderr == pilot.stderr == debug.stderr, f"{path.name}: diagnostics mismatch"
    print(f"PASS {path.name} fuel={fuel}: expected exit {expected}")


def compare_fuel_boundary(lucash, path):
    """Accept at the exact pure fuel cost and reject at smaller budgets in every mode."""
    reference = run(lucash, path, 999999, False)
    assert reference.returncode == 0, reference.stderr
    used = int(re.search(rb", (\d+) fuel used", reference.stdout).group(1))
    compare(lucash, path, used, 0)
    for fuel in sorted({1, used // 2, used - 1}):
        compare(lucash, path, fuel, 1, FUEL, resource=True)
    print(f"PASS {path.name}: exact fuel boundary {used} in all differential modes")


def compare_depth(lucash):
    """Exercise the iterative structural operations themselves, including their stack cap."""
    def check(native, debug, *scenario):
        return subprocess.run([lucash, "scripts/check-native-depth.lsh", *scenario], cwd=ROOT,
                              env=environment(native, debug, deep=True), capture_output=True, timeout=120)

    def rejects(result, error, native_error=None):
        if native_error is not None and result.returncode == 2:
            assert native_error in result.stderr, result
        else:
            assert result.returncode == 1 and error in result.stderr, result
        assert b"depth parity" not in result.stdout, result

    for scenario, output in (((), b"warm depth parity: 81 9918\n"),
                             (("depth", "150"), b"structural depth parity: 150 301 9699\n")):
        for native, debug in DEEP_MODES:
            result = check(native, debug, *scenario)
            assert result.returncode == 0 and result.stdout == output, (native, debug, result)
    for native, debug in DEEP_MODES:
        rejects(check(native, debug, "shell-limit"), b"recursion limit exceeded")
        rejects(check(native, debug, "fuel-limit"), b"native structural lift failed" if native else FUEL,
                b"structural fuel exhausted" if native else None)
        # 600 nested levels cannot fit in 512 frames under any frame accounting.
        rejects(check(native, debug, "depth", "600"),
                b"native structural lift failed" if native else b"structural work stack limit exceeded",
                b"structural recursion limit exceeded" if native else None)
    # The pure stack holds the root and 511 nested children. The host counts its
    # own frames, so near the cap it may only agree exactly or fail closed.
    boundary = b"structural depth parity: 511 1023 8977\n"
    result = check(False, False, "depth", "511")
    assert result.returncode == 0 and result.stdout == boundary, result
    rejects(check(False, False, "depth", "512"), b"structural work stack limit exceeded")
    for debug in (False, True):
        result = check(True, debug, "depth", "511")
        if result.returncode == 0:
            assert result.stdout == boundary, result
        else:
            rejects(result, b"native structural lift failed", b"structural recursion limit exceeded")
    print("PASS iterative structural depth, fuel, shell guard and 512-frame boundary")


def deep_application_fixture(path, wrong=False, depth=150):
    """Synthetic nested application, with an independently obvious type."""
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
    for idx in range(depth):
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


def compare_inference_boundary(lucash):
    """Three lambda frames and one variable leave room for 508 nested applications."""
    with tempfile.TemporaryDirectory(prefix="lanoda-stack-") as scratch:
        fits = Path(scratch) / "stack-fits.ndjson"
        overflow = Path(scratch) / "stack-overflow.ndjson"
        deep_application_fixture(fits, depth=508)
        deep_application_fixture(overflow, depth=509)
        accepted = [run(lucash, fits, 999999, native, debug, deep=True) for native, debug in DEEP_MODES]
        assert all(result.returncode == 0 and b"Checked 1 theorem" in result.stdout for result in accepted), accepted
        assert accepted[0].stdout == accepted[1].stdout == accepted[2].stdout
        for native, debug in DEEP_MODES:
            result = run(lucash, overflow, 999999, native, debug, deep=True)
            assert result.returncode == 1 and b"inference work stack limit exceeded" in result.stderr, result
            assert b"Checked " not in result.stdout, result
    print("PASS exact 512-frame inference stack boundary in all iterative modes")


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
    for name in ("eq_refl.ndjson", "composition.ndjson"):
        compare_fuel_boundary(args.lucash, fixtures / name)
    with tempfile.TemporaryDirectory(prefix="lanoda-native-negative-") as scratch:
        forged = Path(scratch) / "altered-projection.ndjson"
        text = (fixtures / "proj-pprodSecond.ndjson").read_text()
        old = '"idx":1,"struct":1,"typeName":15'
        assert old in text
        forged.write_text(text.replace(old, '"idx":2,"struct":1,"typeName":15', 1))
        compare(args.lucash, forged, 999999, 1, b"projection")
    compare_depth(args.lucash)
    compare_deep_application(args.lucash)
    compare_inference_boundary(args.lucash)
    if args.baseline_lucash:
        result = run(args.baseline_lucash, fixtures / "eq_refl.ndjson", 999999, False)
        assert result.returncode == 0, result.stderr
        result = run(args.baseline_lucash, fixtures / "eq_refl.ndjson", 999999, True)
        assert result.returncode == 1 and b"native arena requires Lucash packed term support" in result.stderr
        print("PASS older Lucash pure default and native missing-runtime rejection")
    print(f"{len(accepted) + len(rejected) + 1} fixtures and 2 fuel boundaries passed in all differential modes")


if __name__ == "__main__":
    main()
