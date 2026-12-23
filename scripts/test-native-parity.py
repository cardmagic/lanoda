#!/usr/bin/env python3
"""Differential for an explicitly opt-in generic packed-term host.

Run with the released Lucash 0.8.0 native primitives.
The default proof verifier remains the pure Lucash implementation.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
FUEL = b"kernel fuel exhausted"
NATIVE_LIMIT = b"lanoda: native structural "


def environment(native, debug=False, scalable=False, **selected):
    """Select every checker mode explicitly; inherited switches must not leak in."""
    switches = {"NATIVE": native, "PACKED_DEBUG": debug, "COMPACT": scalable and native,
                "BATCH_APP": scalable and native and not debug, "TRACE_COUNTS_DEBUG": True, **selected}
    env = {name: value for name, value in os.environ.items() if not name.startswith("LANODA_")}
    env.update({f"LANODA_{name}": str(int(value)) for name, value in switches.items()})
    return {**env, "LUCASH_OFFLINE": "1"}


def run(lucash, path, fuel, native, debug=False, scalable=False, **selected):
    return subprocess.run([lucash, "scripts/measure-export.lsh", str(path), str(fuel), "--trace"],
                          cwd=ROOT, env=environment(native, debug, scalable, **selected),
                          capture_output=True, timeout=120)


def compare(lucash, path, fuel, expected, diagnostic=None, scalable=False, resource=False):
    control = run(lucash, path, fuel, False)
    pilot = run(lucash, path, fuel, True, scalable=scalable)
    debug = run(lucash, path, fuel, True, True, scalable=scalable)
    for mode, result in (("pure", control), ("native", pilot), ("native debug", debug)):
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
    assert control.stdout == pilot.stdout == debug.stdout, f"{path.name}: trace mismatch"
    if not resource:
        assert control.stderr == pilot.stderr == debug.stderr, f"{path.name}: diagnostics mismatch"
    print(f"PASS {path.name} fuel={fuel}: expected exit {expected}")


def compare_fuel_boundary(lucash, path, scalable=False):
    """Accept at the exact pure fuel cost and reject at smaller budgets in every mode."""
    reference = run(lucash, path, 999999, False)
    assert reference.returncode == 0, reference.stderr
    used = int(re.search(rb", (\d+) fuel used", reference.stdout).group(1))
    compare(lucash, path, used, 0, scalable=scalable)
    for fuel in sorted({1, used // 4, used // 2, used * 3 // 4, used - 1}):
        compare(lucash, path, fuel, 1, FUEL, scalable=scalable, resource=True)
    print(f"PASS {path.name}: exact fuel boundary {used} in all three modes")


def compare_depth(lucash, scalable=False):
    modes = ((False, False), (True, False), (True, True))

    def check(native, debug, *scenario):
        return subprocess.run([lucash, "scripts/check-native-depth.lsh", *scenario], cwd=ROOT,
                              env=environment(native, debug, scalable), capture_output=True, timeout=120)

    for scenario, output in (((), b"warm depth parity: 81 9918\n"),
                             (("depth", "60"), b"structural depth parity: 60 121 9879\n")):
        for native, debug in modes:
            result = check(native, debug, *scenario)
            assert result.returncode == 0 and result.stdout == output, (native, debug, result)
    # The 150-level chain exceeds both the pure guard and the native ceiling of
    # 100. A failed native operation must never yield a usable result.
    for scenario, pure_error, native_error in (
            (("shell-limit",), b"recursion limit exceeded", b"recursion limit exceeded"),
            (("fuel-limit",), FUEL, b"native structural lift failed"),
            (("depth", "150"), b"recursion limit exceeded", b"native structural lift failed")):
        for native, debug in modes:
            result = check(native, debug, *scenario)
            host_abort = native and scenario[0] != "shell-limit" and result.returncode == 2
            if host_abort:
                diagnostic = b"structural fuel exhausted" if scenario[0] == "fuel-limit" else b"structural recursion limit exceeded"
                assert diagnostic in result.stderr, (native, debug, result)
            else:
                assert result.returncode == 1, (native, debug, result)
                assert (native_error if native else pure_error) in result.stderr, (native, debug, result)
            assert b"depth parity" not in result.stdout, (native, debug, result)
    print("PASS structural depth, fuel and independent shell guards in all three modes")


def check_capabilities(lucash):
    """A host lacking an optional command must reject that mode, naming the command."""
    with tempfile.TemporaryDirectory(prefix="lanoda-capability-") as scratch:
        for switch, command in (("COMPACT", "packed_terms_reset_compact"),
                                ("BATCH_APP", "packed_terms_append_app_batch"),
                                ("DEEP_STRUCTURAL", "packed_terms_lift_deep")):
            probe = Path(scratch) / f"{command}.lsh"
            probe.write_text(f"command -v {command} >/dev/null\n")
            found = subprocess.run([lucash, str(probe)], cwd=ROOT, env=environment(False),
                                   capture_output=True, timeout=120)
            if found.returncode == 0:
                print(f"SKIP missing-command rejection: host provides {command}")
                continue
            result = run(lucash, ROOT / "fixtures/eq_refl.ndjson", 999999, True, **{switch: True})
            message = f"native arena requires Lucash packed term support (missing {command})".encode()
            assert result.returncode == 1 and message in result.stderr, (switch, result)
            assert b"Checked " not in result.stdout, (switch, result)
            print(f"PASS LANODA_{switch}=1 rejects a host without {command}")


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
    for name in ("eq_refl.ndjson", "composition.ndjson", "rec-natInduction.ndjson"):
        compare_fuel_boundary(args.lucash, fixtures / name, scalable=args.scalable)
    with tempfile.TemporaryDirectory(prefix="lanoda-native-negative-") as scratch:
        forged = Path(scratch) / "altered-projection.ndjson"
        text = (fixtures / "proj-pprodSecond.ndjson").read_text()
        old = '"idx":1,"struct":1,"typeName":15'
        assert old in text
        forged.write_text(text.replace(old, '"idx":2,"struct":1,"typeName":15', 1))
        compare(args.lucash, forged, 999999, 1, b"projection", scalable=args.scalable)
    compare_depth(args.lucash, scalable=args.scalable)
    check_capabilities(args.lucash)
    if args.baseline_lucash:
        result = run(args.baseline_lucash, fixtures / "eq_refl.ndjson", 999999, False)
        assert result.returncode == 0, result.stderr
        for selected in ({}, {"COMPACT": True}, {"BATCH_APP": True}, {"DEEP_STRUCTURAL": True}):
            result = run(args.baseline_lucash, fixtures / "eq_refl.ndjson", 999999, True, **selected)
            assert result.returncode == 1, (selected, result)
            assert b"native arena requires Lucash packed term support" in result.stderr, (selected, result)
        print("PASS older Lucash pure default and native missing-runtime rejection")
    print(f"{len(accepted) + len(rejected) + 1} fixtures and 3 fuel boundaries passed in all three modes")


if __name__ == "__main__":
    main()
