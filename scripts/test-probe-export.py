#!/usr/bin/env python3
"""Integration tests for the optional diagnostic driver."""
import hashlib
import json
import os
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
            path.write_bytes(header + b'{"ie":0,"strVal":"not-supported"}\n')
            result = subprocess.run(
                [sys.executable, str(ROOT / "scripts/probe-export.py"), str(path)],
                capture_output=True, text=True, cwd=ROOT,
            )
        self.assertEqual(result.returncode, 1)
        report = json.loads(result.stdout)
        self.assertIsNone(report["last_completed"])
        self.assertEqual(report["first_unfinished"], {"record": 2, "phase": "parse"})
        self.assertIn("unsupported expression strVal", report["reason"])

    def test_fuel(self):
        code, report = self.probe("eq_refl.ndjson", "--fuel", "1")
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
