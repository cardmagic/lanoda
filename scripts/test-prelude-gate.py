#!/usr/bin/env python3
"""No-toolchain unit tests for fail-closed Prelude acceptance accounting."""
import hashlib
import importlib.util
import json
import tempfile
from pathlib import Path
import unittest
import sys

sys.dont_write_bytecode = True

spec = importlib.util.spec_from_file_location("prelude_gate", Path(__file__).with_name("prelude-gate.py"))
gate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gate)


class PreludeGateTest(unittest.TestCase):
    def setUp(self):
        self.oracle = {"exit_code": 0}
        self.export = {"records": 10, "bytes": 200, "sha256": "example", "declarations": {"thm": 2, "def": 1}}
        self.probe = {"exit_code": 0, "status": "checked_prefix", "input": {
            "records": 10, "bytes": 200, "sha256": "example", "selection": "eof"},
            "last_completed": {"declaration": 3}, "first_unfinished": None}

    def test_complete(self):
        self.assertTrue(gate.complete_gate(self.oracle, self.export, self.probe))

    def test_reject_unapproved_axioms(self):
        export = dict(self.export, declarations={"thm": 1, "def": 1, "axiom": 1}, axioms=["sorryAx"])
        self.assertFalse(gate.complete_gate(self.oracle, export, self.probe))
        self.assertFalse(gate.complete_gate(self.oracle, dict(export, axioms=[]), self.probe))
        self.assertTrue(gate.complete_gate(self.oracle, dict(export, axioms=["Classical.choice"]), self.probe))

    def test_census_actual_rows(self):
        rows = [{"meta": {"format": {"version": "3.1.0"}}},
                {"in": 1, "str": {"pre": 0, "str": "Classical"}},
                {"in": 2, "str": {"pre": 1, "str": "choice"}},
                {"axiom": {"name": 2}}, {"in": 3, "str": {"pre": 0, "str": "sorryAx"}},
                {"axiom": {"name": 3}}, {"thm": {"name": 1}}]
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "sample.ndjson"
            path.write_text("".join(json.dumps(row) + "\n" for row in rows))
            actual = gate.census(path)
            self.assertEqual(actual["sha256"], gate.digest(path))
            self.assertEqual(actual["bytes"], path.stat().st_size)
        self.assertEqual(actual["records"], len(rows))
        self.assertEqual(actual["declarations"], {"axiom": 2, "thm": 1})
        self.assertEqual(actual["axioms"], ["Classical.choice", "sorryAx"])
        self.assertEqual(actual["unapproved_axioms"], ["sorryAx"])

    def test_pinned_tools_reject_missing_or_changed_files(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            tool = root / "oracle"
            expected = {"oracle": hashlib.sha256(b"pinned").hexdigest()}
            self.assertEqual(gate.mismatched_tools(root, expected), ["oracle"])
            tool.write_bytes(b"not pinned")
            self.assertEqual(gate.mismatched_tools(root, expected), ["oracle"])
            tool.write_bytes(b"pinned")
            self.assertEqual(gate.mismatched_tools(root, expected), [])

    def test_pinned_external_oracle(self):
        self.assertTrue(gate.complete_gate(self.oracle, self.export, self.probe, {"exit_code": 0}))
        self.assertFalse(gate.complete_gate(self.oracle, self.export, self.probe, {"exit_code": 1}))
        self.assertFalse(gate.complete_gate(self.oracle, self.export, self.probe, {}))
        config = gate.strict_nanoda_config(Path("/tmp/export.ndjson"))
        self.assertTrue(config["unpermitted_axiom_hard_error"])
        self.assertFalse(config["unsafe_permit_all_axioms"])
        self.assertNotIn("sorryAx", config["permitted_axioms"])

    def test_reject_wrong_inputs(self):
        for key, wrong in (("records", 9), ("bytes", 199), ("sha256", "other"), ("selection", "record_cap")):
            with self.subTest(key=key):
                probe = dict(self.probe, input=dict(self.probe["input"], **{key: wrong}))
                self.assertFalse(gate.complete_gate(self.oracle, self.export, probe))

    def test_reject_failed_oracle_or_checker(self):
        self.assertFalse(gate.complete_gate({"exit_code": 1}, self.export, self.probe))
        for key, wrong in (("exit_code", 1), ("status", "timeout"), ("first_unfinished", {"record": 9}),
                           ("last_completed", {"declaration": 2}), ("last_completed", None)):
            with self.subTest(key=key):
                self.assertFalse(gate.complete_gate(self.oracle, self.export, dict(self.probe, **{key: wrong})))


if __name__ == "__main__":
    unittest.main()
