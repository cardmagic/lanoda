#!/usr/bin/env python3
"""Bounded diagnostic driver; never provides input or trusted state to the kernel.

Runs the real Lucash checker from a fresh process on a byte-identical prefix
and reports its most recent completed declaration and first failure.
"""
import argparse
import hashlib
import json
from pathlib import Path
import resource
import re
import subprocess
import sys
import tempfile
import time

DECLARATIONS = ("axiom", "def", "thm", "opaque", "inductive", "quot")


def bounded_int(lower, upper):
    def parse(value):
        result = int(value)
        if not lower <= result <= upper:
            raise argparse.ArgumentTypeError(f"expected {lower}..{upper}")
        return result
    return parse


def select_prefix(path, max_records, max_bytes):
    lines, annotations, names = [], {}, {0: ""}
    limit, size, boundary = "eof", 0, 0
    version = {}
    with path.open("rb") as source:
        while len(lines) < max_records:
            line = source.readline(max_bytes - size + 1)
            if not line:
                break
            if size + len(line) > max_bytes:
                limit = "byte_cap"
                break
            lines.append(line)
            size += len(line)
            try:
                row = json.loads(line)
                if not isinstance(row, dict):
                    raise ValueError("expected object")
            except (ValueError, UnicodeError):
                # Keep the exact invalid record so Lanoda, not this driver,
                # rejects it. Do not discard malformed input.
                return lines, annotations, version, "malformed_record"
            if len(lines) == 1:
                version = row.get("meta", {})
            if "in" in row:
                part = row.get("str", row.get("num", {}))
                if isinstance(part, dict) and isinstance(row["in"], int) and isinstance(part.get("pre"), int):
                    prefix = names.get(part["pre"], "")
                    component = part.get("str", f"#{part.get('i')}")
                    names[row["in"]] = f"{prefix}.{component}" if prefix else str(component)
            for tag in DECLARATIONS:
                if tag not in row:
                    continue
                boundary = len(lines)
                entry = row[tag]
                if tag == "inductive":
                    types = entry.get("types", []) if isinstance(entry, dict) else []
                    label = ",".join(names.get(t["name"], "?") for t in types if isinstance(t, dict) and isinstance(t.get("name"), int)) if isinstance(types, list) else "?"
                else:
                    label = names.get(entry["name"], "?") if isinstance(entry, dict) and isinstance(entry.get("name"), int) else "?"
                annotations[boundary] = {"kind": tag, "name": label}
                break
        else:
            # One-byte EOF lookahead does not enter the checked payload.
            limit = "record_cap" if source.read(1) else "eof"
    # A prefix that stops at a cap ends at the last declaration, unless full
    # input was read. No malformed rows from a full input are discarded.
    if limit != "eof":
        lines = lines[:boundary]
    return lines, annotations, version, limit


def decode(value):
    return value.decode("utf-8", errors="replace") if isinstance(value, bytes) else value or ""


def trace_report(stdout, stderr, annotations, fuel):
    started = completed = None
    for line in stdout.splitlines():
        fields = line.split("\t")
        if len(fields) < 2 or fields[0] != "lanoda-trace":
            continue
        if fields[1] == "start" and len(fields) == 4:
            position, record = map(int, fields[2:])
            started = {"declaration": position + 1, "record": record, **annotations.get(record, {})}
        elif fields[1] == "checked" and len(fields) == 9:
            position, record, theorems, axioms, exprs, levels, remaining = map(int, fields[2:])
            completed = {"declaration": position + 1, "record": record, **annotations.get(record, {}),
                         "theorems": theorems, "axioms": axioms, "expressions": exprs,
                         "levels": levels, "fuel_used": fuel - remaining}
    error = next((line.removeprefix("lanoda: ") for line in reversed(stderr.splitlines())
                  if line.startswith("lanoda: ")), None)
    if error is None:
        error = next((message for message in ("structural fuel exhausted", "structural recursion limit exceeded")
                      if message in stderr), None)
    if started == completed or (started and completed and started["record"] == completed["record"]):
        started = None
    if started is None and completed is None and error:
        parser_failure = re.match(r"line ([0-9]+):", error)
        if parser_failure:
            started = {"record": int(parser_failure.group(1)), "phase": "parse"}
    return completed, started, error


def has_completion_receipt(stdout):
    lines = stdout.splitlines()
    return len(lines) >= 2 and bool(
        re.fullmatch(r"Checked [0-9]+ theorem\(s\), [0-9]+ axiom assumption\(s\)", lines[-2])
        and re.fullmatch(r"Verified: [0-9]+ expressions \(\+[0-9]+\), [0-9]+ levels \(\+[0-9]+\), [0-9]+ fuel used", lines[-1])
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path)
    parser.add_argument("--records", type=bounded_int(1, 100000), default=10000)
    parser.add_argument("--max-bytes", type=bounded_int(1, 8 * 1024 * 1024), default=2 * 1024 * 1024)
    parser.add_argument("--fuel", type=bounded_int(1, 999999999999), default=999999)
    parser.add_argument("--per-declaration-fuel", type=bounded_int(1, 999999))
    parser.add_argument("--timeout", type=bounded_int(1, 300), default=120)
    args = parser.parse_args()
    if args.per_declaration_fuel is None and args.fuel > 999999:
        parser.error("large --fuel requires --per-declaration-fuel")
    if args.per_declaration_fuel is not None and args.per_declaration_fuel > args.fuel:
        parser.error("--per-declaration-fuel cannot exceed --fuel")
    lines, annotations, version, limit = select_prefix(args.file, args.records, args.max_bytes)
    blob = b"".join(lines)
    report = {"schema": 1, "input": {"records": len(lines), "bytes": len(blob),
              "sha256": hashlib.sha256(blob).hexdigest(), "version": version,
              "selection": limit, "fuel_limit": args.fuel, "timeout_seconds": args.timeout}}
    if args.per_declaration_fuel is not None:
        report["input"]["per_declaration_fuel_limit"] = args.per_declaration_fuel
    if not blob:
        report.update(status="no_declaration_prefix", exit_code=2)
        print(json.dumps(report, separators=(",", ":")))
        return 2
    root = Path(__file__).resolve().parent.parent
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="lanoda-probe-") as directory:
        path = Path(directory) / "prefix.ndjson"
        path.write_bytes(blob)
        command = ["lucash", str(root / "scripts/measure-export.lsh"), str(path), str(args.fuel), "--trace"]
        if args.per_declaration_fuel is not None:
            command.extend(["--per-declaration-fuel", str(args.per_declaration_fuel)])
        try:
            result = subprocess.run(command, cwd=root, capture_output=True, timeout=args.timeout)
            code, stdout, stderr = result.returncode, decode(result.stdout), decode(result.stderr)
            if code == 0 and not has_completion_receipt(stdout):
                code = 1
                if trace_report("", stderr, {}, args.fuel)[2] is None:
                    stderr += "\nlanoda: verification completion receipt missing\n"
            status = "checked_prefix" if code == 0 else "rejected"
        except subprocess.TimeoutExpired as error:
            code, stdout, stderr, status = 124, decode(error.stdout), decode(error.stderr), "timeout"
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    completed, started, error = trace_report(stdout, stderr, annotations, args.fuel)
    report.update(status=status, exit_code=code, last_completed=completed,
                  first_unfinished=started, reason=error or (status if code else None),
                  elapsed_seconds=round(time.monotonic() - start, 3),
                  peak_rss_bytes=usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024))
    print(json.dumps(report, separators=(",", ":")))
    return code


if __name__ == "__main__":
    sys.exit(main())
