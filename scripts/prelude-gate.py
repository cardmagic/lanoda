#!/usr/bin/env python3
"""Bounded, reproducible Prelude baseline, using a locally installed Lean/exporter.

Lean's own replay is an oracle for its environment, not evidence that Lanoda
checked the exported bytes. A full gate needs both successful replay and a
complete independent Lanoda check of the exact same export.
"""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import time

LEAN_HASHES = {
    "4.34.0": "293d5d0c0c3f3dded4688b3ccd6a33939ac5102b",
    "4.35.0": "eb6cafb7290e8bd5f2937522d8d804f58f02bafc",
}
# Hashes measured from the checksum-verified official Darwin ARM64 archive.
PINNED_435_MAC_TOOLS = {
    "lean": "d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf",
    "leanchecker": "d70e645ea2b0e597d0ff4cf67aa0c268483fac0b5b2b991ca2d4cd7fb78ab73c",
    "leanexport": "01327b83d6a69dbc84fa04fd671c61068b2f074e51d1bf607bf6a6b9aed5339e",
    "nanoda_bin": "b5a75a50d07b06a25b3ddb9519144ebdeed8e0f3489222c88ba4049dfe8ce627",
}
EXPORTER_HASH = "076e8e57707e813375e8f9da8bf989799ace9680"
EXPORT_CAP = 32 * 1024 * 1024
APPROVED_AXIOMS = frozenset(("propext", "Classical.choice", "Quot.sound"))
DECLS = ("axiom", "def", "thm", "opaque", "inductive", "quot")


def digest(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def mismatched_tools(directory, expected):
    return [name for name, sha in expected.items()
            if not (directory / name).is_file() or digest(directory / name) != sha]


def census(path):
    counts = Counter()
    names = {0: ()}
    axioms = []
    with path.open("rb") as source:
        meta = json.loads(source.readline())["meta"]
        for line in source:
            row = json.loads(line)
            counts["records"] += 1
            if "in" in row:
                part = row.get("str", row.get("num"))
                key = "str" if "str" in row else "i"
                suffix = str(part[key]) if key == "str" else f"#{part[key]}"
                names[row["in"]] = names[part["pre"]] + (suffix,)
            if "axiom" in row:
                axioms.append(".".join(names[row["axiom"]["name"]]))
            for tag in DECLS:
                if tag in row:
                    counts[tag] += 1
                    break
    counts["records"] += 1
    return {"version": meta, "bytes": path.stat().st_size, "sha256": digest(path),
            "records": counts.pop("records"), "declarations": dict(counts),
            "axioms": axioms, "unapproved_axioms": sorted(set(axioms) - APPROVED_AXIOMS)}


def strict_nanoda_config(artifact):
    return {"export_file_path": str(artifact), "use_stdin": False,
            "permitted_axioms": sorted(APPROVED_AXIOMS),
            "unpermitted_axiom_hard_error": True, "unsafe_permit_all_axioms": False,
            "nat_extension": True, "string_extension": True,
            "pp_to_stdout": True, "print_success_message": True}


def complete_gate(oracle, export, probe, external_oracle=None):
    selected = probe.get("input", {})
    return (oracle.get("exit_code") == 0 and probe.get("exit_code") == 0
            and (external_oracle is None or external_oracle.get("exit_code") == 0)
            and probe.get("status") == "checked_prefix"
            and len(export.get("axioms", [])) == export["declarations"].get("axiom", 0)
            and set(export.get("axioms", [])) <= APPROVED_AXIOMS
            and selected.get("selection") == "eof"
            and all(selected.get(k) == export[k] for k in ("records", "bytes", "sha256"))
            and probe.get("first_unfinished") is None
            and (probe.get("last_completed") or {}).get("declaration") == sum(export["declarations"].values()))


def capped_output():
    resource.setrlimit(resource.RLIMIT_FSIZE, (EXPORT_CAP, EXPORT_CAP))


def run_logged(command, env, cwd, output, timeout, cap=False):
    started = time.monotonic()
    with output.open("wb") as stdout, output.with_suffix(output.suffix + ".stderr").open("wb") as stderr:
        try:
            result = subprocess.run(command, env=env, cwd=cwd, stdout=stdout, stderr=stderr,
                                    timeout=timeout, preexec_fn=capped_output if cap else None)
            code = result.returncode
        except subprocess.TimeoutExpired:
            code = 124
    return {"exit_code": code, "elapsed_seconds": round(time.monotonic() - started, 3)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-version", choices=LEAN_HASHES, default="4.34.0")
    parser.add_argument("--lean-bin", type=Path, required=True, help="pinned Lean bin directory")
    parser.add_argument("--exporter-root", type=Path, help="built lean4export checkout (4.34.0 only)")
    parser.add_argument("--out", type=Path, required=True, help="new directory for export and ledger")
    parser.add_argument("--probe-timeout", type=int, choices=range(1, 301), default=120, metavar="1..300")
    scope = parser.add_mutually_exclusive_group()
    scope.add_argument("--records", type=int, choices=range(1, 100001), default=10000, metavar="1..100000")
    scope.add_argument("--full", action="store_true",
                       help="explicitly attempt the entire export within 100k records, 8 MiB, 999999 fuel")
    parser.add_argument("--max-bytes", type=int, default=2 * 1024 * 1024,
                        metavar="BYTES", help="prefix cap, max 8 MiB; full mode chooses exact export size")
    args = parser.parse_args()
    if not 1 <= args.max_bytes <= 8 * 1024 * 1024:
        parser.error("expected --max-bytes in 1..8388608")
    lean_version = args.lean_version
    lean_hash = LEAN_HASHES[lean_version]
    lean_bin, out = args.lean_bin.resolve(), args.out.resolve()
    lean, oracle = lean_bin / "lean", lean_bin / "leanchecker"
    nanoda = None
    if lean_version == "4.34.0":
        if args.exporter_root is None:
            parser.error("--exporter-root is required for Lean 4.34.0")
        exporter_root = args.exporter_root.resolve()
        exporter = exporter_root / ".lake/build/bin/lean4export"
        exporter_hash = EXPORTER_HASH
    else:
        if args.exporter_root is not None:
            parser.error("Lean 4.35.0 uses bundled leanexport and nanoda_bin")
        exporter = lean_bin / "leanexport"
        nanoda = lean_bin / "nanoda_bin"
        exporter_hash = lean_hash
        if (os.uname().sysname, os.uname().machine) != ("Darwin", "arm64"):
            parser.error("only the checksum-pinned official Darwin ARM64 Lean 4.35.0 distribution is supported")
        wrong_tools = mismatched_tools(lean_bin, PINNED_435_MAC_TOOLS)
        if wrong_tools:
            parser.error("unexpected or missing pinned bundled executable: " + ", ".join(wrong_tools))
    env = dict(os.environ)
    env["PATH"] = str(lean_bin) + os.pathsep + env.get("PATH", "")
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SYSROOT", None)
    env["LUCASH_OFFLINE"] = "1"
    if subprocess.check_output([str(lean), "--githash"], env=env, text=True).strip() != lean_hash:
        parser.error(f"expected the pinned Lean {lean_version} commit")
    if lean_version == "4.34.0":
        if not exporter.is_file():
            parser.error("expected built lean4export executable")
        if subprocess.check_output(["git", "-C", str(exporter_root), "rev-parse", "HEAD"], text=True).strip() != exporter_hash:
            parser.error("expected lean4export v4.34.0 commit")
        if subprocess.run(["git", "-C", str(exporter_root), "diff", "--quiet", "HEAD", "--"]).returncode:
            parser.error("exporter tracked files changed")
    out.mkdir()  # Never overwrite an existing baseline directory.
    artifact = out / "prelude.ndjson"
    ledger = {"schema": 1, "module": "Init.Prelude", "scope": "default safe, non-internal roots and dependencies",
              "lean_commit": lean_hash, "exporter_commit": exporter_hash, "lean_version": lean_version, "export_cap_bytes": EXPORT_CAP,
              "artifact": str(artifact), "full_gate": False}
    if nanoda is not None:
        ledger["verified_bundled_executables"] = dict(PINNED_435_MAC_TOOLS)
    ledger["export_run"] = run_logged([str(exporter), "Init.Prelude"], env, out, artifact, 60, cap=True)
    if ledger["export_run"]["exit_code"] == 0:
        metadata = census(artifact)
        ledger["export"] = metadata
        if metadata["version"].get("lean", {}).get("githash") != lean_hash:
            raise SystemExit("exporter header mismatched pinned Lean")
        if metadata["version"].get("format", {}).get("version") != "3.1.0":
            raise SystemExit("unexpected export format")
        ledger["oracle"] = run_logged([str(oracle), "--fresh", "--verbose", "Init.Prelude"],
                                      env, out, out / "leanchecker.log", 120, cap=True)
        if nanoda is not None:
            config = out / "nanoda-strict.json"
            config.write_text(json.dumps(strict_nanoda_config(artifact), indent=2) + "\n")
            ledger["nanoda_strict"] = run_logged([str(nanoda), str(config)], env, out,
                                                  out / "nanoda-strict.log", 120, cap=True)
        # The probe tests EOF via one-byte lookahead, not checked payload.
        records = metadata["records"] if args.full else args.records
        max_bytes = metadata["bytes"] if args.full else args.max_bytes
        if records > 100000 or max_bytes > 8 * 1024 * 1024:
            ledger["lanoda_probe"] = {"status": "full_export_exceeds_probe_bound"}
        else:
            probe_command = [sys.executable, str(Path(__file__).resolve().parent / "probe-export.py"), str(artifact),
                             "--records", str(records), "--max-bytes", str(max_bytes),
                             "--timeout", str(args.probe_timeout)]
            ledger["probe_run"] = run_logged(probe_command, env, out, out / "probe.json", args.probe_timeout + 30)
            try:
                ledger["lanoda_probe"] = json.loads((out / "probe.json").read_text())
                ledger["full_gate"] = complete_gate(ledger["oracle"], metadata, ledger["lanoda_probe"], ledger.get("nanoda_strict"))
            except (ValueError, OSError):
                ledger["lanoda_probe"] = {"status": "missing_or_invalid_report"}
    (out / "ledger.json").write_text(json.dumps(ledger, indent=2) + "\n")
    print(json.dumps(ledger, indent=2))
    return 0 if ledger["full_gate"] else 1


if __name__ == "__main__":
    sys.exit(main())
