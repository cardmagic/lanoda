#!/usr/bin/env python3
"""Integration tests for the optional diagnostic driver."""
import hashlib
import json
import os
import re
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent.parent


class ProbeTest(unittest.TestCase):
    def probe(self, fixture, *args):
        result = subprocess.run(
            [sys.executable, str(ROOT / "scripts/probe-export.py"),
             str(ROOT / "fixtures" / fixture), *args],
            capture_output=True, text=True, cwd=ROOT,
        )
        self.assertTrue(result.stdout, result.stderr)
        return result.returncode, json.loads(result.stdout)

    def test_valid(self):
        code, report = self.probe("eq_refl.ndjson")
        self.assertEqual(code, 0)
        self.assertEqual(report["status"], "checked_prefix")
        self.assertEqual(report["last_completed"]["theorems"], 1)
        self.assertIsNone(report["first_unfinished"])
        self.assertEqual(report["input"]["sha256"],
                         hashlib.sha256((ROOT / "fixtures/eq_refl.ndjson").read_bytes()).hexdigest())
        self.assertGreater(report["peak_rss_bytes"], 0)
        self.assertGreater(report["last_completed"]["fuel_used"], 0)

    def test_verification_completion_all_budgets(self):
        # This requires many independent processes; keep it outside lest's
        # short per-test timeout. The small valid composition requires 111 fuel.
        env = {name: value for name, value in os.environ.items() if not name.startswith("LANODA_")}
        for fuel in range(1, 112):
            commands = (
                ["lucash", "bin/lanoda.lsh", "--fuel", str(fuel), "fixtures/composition.ndjson"],
                ["lucash", "scripts/check-library-status.lsh", str(fuel)],
            )
            for command in commands:
                with self.subTest(fuel=fuel, entry=command[1]):
                    result = subprocess.run(command, cwd=ROOT, env=env, capture_output=True, text=True, timeout=20)
                    if fuel < 111:
                        self.assertEqual(result.returncode, 1, result)
                        self.assertEqual(result.stdout, "")
                        self.assertIn("fuel exhausted", result.stderr)
                    else:
                        self.assertEqual(result.returncode, 0, result)
                        self.assertIn("Checked 1 theorem", result.stdout)

    def test_library_completion_on_valid_families(self):
        env = {name: value for name, value in os.environ.items() if not name.startswith("LANODA_")}
        for fixture in ("proj-finValue", "nested-arrayIdentity", "struct-propBox"):
            path = f"fixtures/{fixture}.ndjson"
            reference = subprocess.run(["lucash", "scripts/measure-export.lsh", path, "999999"],
                                       cwd=ROOT, env=env, capture_output=True, text=True, timeout=20)
            self.assertEqual(reference.returncode, 0, reference)
            used = int(re.search(r", ([0-9]+) fuel used", reference.stdout).group(1))
            for fuel in sorted({1, used // 4, used // 2, 3 * used // 4, used - 1, used}):
                with self.subTest(fixture=fixture, fuel=fuel):
                    result = subprocess.run(["lucash", "scripts/check-library-status.lsh", str(fuel), path],
                                            cwd=ROOT, env=env, capture_output=True, text=True, timeout=20)
                    self.assertEqual(result.returncode, int(fuel < used), result)
                    if fuel < used:
                        self.assertNotIn("Checked ", result.stdout)
                        self.assertIn("fuel exhausted", result.stderr)
                    else:
                        self.assertIn("Checked 1 theorem", result.stdout)

    def test_missing_completion_receipt_rejects(self):
        # A successful subprocess exit alone is not a verification result.
        with tempfile.TemporaryDirectory() as directory:
            fake = Path(directory) / "lucash"
            fake.write_text("#!/bin/sh\nexit 0\n")
            fake.chmod(0o755)
            result = subprocess.run(
                [sys.executable, str(ROOT / "scripts/probe-export.py"),
                 str(ROOT / "fixtures/eq_refl.ndjson")],
                capture_output=True, text=True, cwd=ROOT,
                env={**os.environ, "PATH": f"{directory}{os.pathsep}{os.environ['PATH']}"},
                timeout=20,
            )
        self.assertEqual(result.returncode, 1)
        report = json.loads(result.stdout)
        self.assertEqual(report["status"], "rejected")
        self.assertIn("completion receipt missing", report["reason"])

    def test_bad_proof(self):
        code, report = self.probe("broken.ndjson")
        self.assertEqual(code, 1)
        self.assertIn("unbound", report["reason"])
        self.assertIsNotNone(report["first_unfinished"])
        self.assertEqual(report["first_unfinished"]["kind"], "thm")
        self.assertEqual(report["status"], "rejected")

    def test_parser_failure_is_not_reported_as_checked(self):
        header = (ROOT / "fixtures/eq_refl.ndjson").read_bytes().splitlines(keepends=True)[0]
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "malformed.ndjson"
            path.write_bytes(header + b'{"ie":0,"mdata":{"expr":0,"data":{}}}\n')
            result = subprocess.run(
                [sys.executable, str(ROOT / "scripts/probe-export.py"), str(path)],
                capture_output=True, text=True, cwd=ROOT,
            )
        self.assertEqual(result.returncode, 1)
        report = json.loads(result.stdout)
        self.assertIsNone(report["last_completed"])
        self.assertEqual(report["first_unfinished"], {"record": 2, "phase": "parse"})
        self.assertIn("unsupported expression mdata", report["reason"])

    def test_lean_string_literal_export(self):
        code, report = self.probe("string-literals.ndjson")
        self.assertEqual(code, 0, report)
        self.assertEqual(report["last_completed"]["theorems"], 2)
        self.assertEqual(report["last_completed"]["axioms"], 0)

    def test_string_literal_conversion_is_exact(self):
        rows = [json.loads(line) for line in
                (ROOT / "fixtures/string-literals.ndjson").read_text(encoding="utf-8").splitlines()]
        theorem = rows[-1]["thm"]
        by_expr = {row["ie"]: row for row in rows if "ie" in row}
        type_row = by_expr[theorem["type"]]
        literal = by_expr[type_row["app"]["arg"]]
        text = literal["strVal"]
        last_id = max(by_expr)
        for left, right, expected in (
            (text, text, 0),  # same decoded text, independently indexed
            (text, text.upper(), 1),
            (text, "e\u0301" + text[1:], 1),
            ("end\n", "end", 1),
            ("a\0b", "a", 1),
            ("a\0b", "a\0b", 0),
            ("star", "*", 1),
        ):
            with self.subTest(left=left, right=right):
                literal["strVal"] = left
                variant = rows[:-1] + [
                    {"ie": last_id + 1, "strVal": right},
                    {"ie": last_id + 2, "app": {"fn": type_row["app"]["fn"], "arg": last_id + 1}},
                    {"thm": {**theorem, "type": last_id + 2}},
                ]
                code, report = self.probe_string_variant(variant, escaped_literal_id=last_id + 1)
                self.assertEqual(code, expected, report)
                if expected:
                    self.assertIn("type mismatch", report["reason"])

    def test_string_literal_requires_a_checked_witness(self):
        rows = [json.loads(line) for line in
                (ROOT / "fixtures/string-literals.ndjson").read_text(encoding="utf-8").splitlines()]
        rows = [row for row in rows if "def" not in row]
        code, report = self.probe_string_variant(rows)
        self.assertEqual(code, 1, report)
        self.assertIn("string literal requires checked", report["reason"])
        self.assertEqual(report["last_completed"]["theorems"], 0)

    def test_string_literal_rejects_a_witness_of_the_wrong_type(self):
        rows = [json.loads(line) for line in
                (ROOT / "fixtures/string-literals.ndjson").read_text(encoding="utf-8").splitlines()]
        definition = next(row["def"] for row in rows if "def" in row)
        by_expr = {row["ie"]: row for row in rows if "ie" in row}
        signature = by_expr[definition["type"]]["forallE"]
        signature["body"] = signature["type"]  # List Char → List Char
        binder_zero = next(row["ie"] for row in rows if row.get("bvar") == 0)
        by_expr[definition["value"]]["lam"]["body"] = binder_zero
        code, report = self.probe_string_variant(rows)
        self.assertEqual(code, 1, report)
        self.assertEqual(report["last_completed"]["name"], "String.ofList")
        self.assertIn("requires a checked String.ofList witness", report["reason"])

    def probe_string_variant(self, rows, *, escaped_literal_id=None):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "string-literals.ndjson"
            # Keep the fixture literal as UTF-8, but escape the newly indexed literal.
            lines = [
                json.dumps(row, ensure_ascii=escaped_literal_id is not None
                           and row.get("ie") == escaped_literal_id)
                for row in rows
            ]
            path.write_text("\n".join(lines) + "\n", encoding="utf-8")
            return self.probe(path)

    def test_fuel(self):
        code, report = self.probe("eq_refl.ndjson", "--fuel", "1")
        self.assertEqual(code, 1)
        self.assertIn("fuel exhausted", report["reason"])
        self.assertIsNone(report["last_completed"])

    def test_explicit_per_declaration_budget_preserves_cumulative_trace(self):
        code, control = self.probe("eq_refl.ndjson")
        self.assertEqual(code, 0, control)
        code, report = self.probe("eq_refl.ndjson", "--fuel", "1000000",
                                  "--per-declaration-fuel", "999999")
        self.assertEqual(code, 0, report)
        self.assertEqual(report["input"]["per_declaration_fuel_limit"], 999999)
        self.assertEqual(report["last_completed"], control["last_completed"])
        code, report = self.probe("eq_refl.ndjson", "--fuel", "1000000",
                                  "--per-declaration-fuel", "1")
        self.assertEqual(code, 1)
        self.assertIn("fuel exhausted", report["reason"])
        self.assertIsNone(report["last_completed"])

    def test_timeout_retains_partial_trace(self):
        with tempfile.TemporaryDirectory() as directory:
            fake = Path(directory) / "lucash"
            fake.write_text(
                "#!/bin/sh\n"
                "printf 'lanoda-trace\\tstart\\t0\\t60\\n'\n"
                "printf 'lanoda-trace\\tchecked\\t0\\t60\\t0\\t0\\t53\\t3\\t999940\\n'\n"
                "printf 'lanoda-trace\\tstart\\t1\\t74\\n'\n"
                "exec sleep 10\n"
            )
            fake.chmod(0o755)
            result = subprocess.run(
                [sys.executable, str(ROOT / "scripts/probe-export.py"),
                 str(ROOT / "fixtures/eq_refl.ndjson"), "--timeout", "1"],
                capture_output=True, text=True, cwd=ROOT,
                env={**os.environ, "PATH": f"{directory}{os.pathsep}{os.environ['PATH']}"},
            )
        self.assertEqual(result.returncode, 124)
        report = json.loads(result.stdout)
        self.assertEqual(report["status"], "timeout")
        self.assertEqual(report["last_completed"]["record"], 60)
        self.assertEqual(report["first_unfinished"]["record"], 74)
        self.assertEqual(report["last_completed"]["theorems"], 0)

    def test_exact_payload_cap_detects_eof(self):
        payload = (ROOT / "fixtures/eq_refl.ndjson").read_bytes()
        code, report = self.probe("eq_refl.ndjson", "--records", str(len(payload.splitlines())),
                                  "--max-bytes", str(len(payload)))
        self.assertEqual(code, 0)
        self.assertEqual(report["input"]["selection"], "eof")
        self.assertEqual(report["input"]["sha256"], hashlib.sha256(payload).hexdigest())
        self.assertEqual(report["input"]["bytes"], len(payload))

    def test_prefix_cap(self):
        lines = (ROOT / "fixtures/eq_refl.ndjson").read_bytes().splitlines(keepends=True)
        first = next(i for i, line in enumerate(lines, 1)
                     if line.startswith(b'{"inductive"'))
        code, report = self.probe("eq_refl.ndjson", "--records", str(first))
        self.assertEqual(code, 0)
        self.assertEqual(report["input"]["records"], first)
        self.assertEqual(report["input"]["sha256"], hashlib.sha256(b"".join(lines[:first])).hexdigest())
        self.assertEqual(report["last_completed"]["theorems"], 0)
        self.assertEqual(report["input"]["selection"], "record_cap")
        code, report = self.probe("eq_refl.ndjson", "--max-bytes", "1")
        self.assertEqual(code, 2)
        self.assertEqual(report["status"], "no_declaration_prefix")


if __name__ == "__main__":
    unittest.main()
