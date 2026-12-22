#!/usr/bin/env python3
"""Synthetic structural comparator tests; not test proofs or a Lean kernel."""
import hashlib
import io
import json
from pathlib import Path
import runpy
import unittest

G = runpy.run_path(str(Path(__file__).with_name("compare-pinned-exports.py")))
TARGETS = sorted(G["TARGETS"])


def fixture(*, challenge=False, reverse_names=False, rename_binder=False, changed_target=False,
            changed_definition=False, missing_definition=False, missing_target=False,
            bad_axiom=False, alternate_proof=False, flat_axiom=False):
    rows = [{"meta": {"format": {"version": "3.1.0"}, "lean": {"githash": G["LEAN_COMMIT"]}}}]
    names = {(): 0}

    def name(*parts):
        if parts in names:
            return names[parts]
        parent = name(*parts[:-1])
        index = len(names)
        names[parts] = index
        rows.append({"in": index, "str": {"pre": parent, "str": parts[-1]}})
        return index

    roots = TARGETS + ["propext", "Classical", "Quot", "helper", "x", "y"]
    if reverse_names:
        roots.reverse()
    for root in roots:
        name(root)
    axiom_ids = [name("propext"), name("Classical.choice") if flat_axiom else name("Classical", "choice"), name("Quot", "sound")]
    if challenge or bad_axiom:
        axiom_ids.append(name("sorryAx"))
    rows += [{"il": 1, "succ": 0}, {"ie": 0, "sort": 0}, {"ie": 1, "sort": 1},
             {"ie": 2, "bvar": 0}, {"ie": 3, "forallE": {
                 "name": name("y" if rename_binder else "x"), "type": 0, "body": 2,
                 "binderInfo": "implicit" if rename_binder else "default"}},
             {"ie": 4, "const": {"name": name("helper"), "us": []}}]
    for aid in axiom_ids:
        rows.append({"axiom": {"name": aid, "type": 0, "levelParams": [], "isUnsafe": False}})
    if not missing_definition:
        aid = name("helper")
        rows.append({"def": {"name": aid, "type": 1, "value": 1 if changed_definition else 0,
                             "all": [aid], "levelParams": [], "safety": "safe", "hints": {"regular": 1}}})
    for i, root in enumerate(TARGETS):
        if missing_target and i == 0:
            continue
        aid = name(root)
        rows.append({"thm": {"name": aid, "type": 0 if changed_target and i == 0 else 3,
                             "value": 4 if alternate_proof else 0, "all": [aid], "levelParams": []}})
    return rows


def parse(rows, expected_hash=None):
    payload = b"".join(json.dumps(r, separators=(",", ":")).encode() + b"\n" for r in rows)
    digest = expected_hash or hashlib.sha256(payload).hexdigest()
    count = sum(any(key in row for key in G["DECLARATIONS"]) for row in rows)
    return G["scan"](io.BytesIO(payload), (digest, len(rows), sum("ie" in r for r in rows), count, len(payload)))


class ComparatorTest(unittest.TestCase):
    def setUp(self):
        self.challenge = parse(fixture(challenge=True))

    def compare(self, **kwargs):
        return G["compare"](self.challenge, parse(fixture(**kwargs)))

    def test_same_statements_with_renumbered_names_and_different_proofs(self):
        report = self.compare(reverse_names=True, rename_binder=True, alternate_proof=True)
        self.assertTrue(report["structural_match"])
        self.assertFalse(report["proof_verified"])
        self.assertEqual(report["matching_declarations"], 9)
        self.assertEqual(report["excluded"], ["sorryAx"])

    def test_altered_target_fails(self):
        report = self.compare(changed_target=True)
        self.assertFalse(report["structural_match"])
        self.assertEqual(len(report["different"]), 1)
        self.assertFalse(report["target_types"][TARGETS[0]])

    def test_changed_definition_value_fails(self):
        report = self.compare(changed_definition=True)
        self.assertFalse(report["structural_match"])
        self.assertEqual(report["different"][0]["name"], "helper")
        self.assertTrue(all(report["target_types"].values()))

    def test_missing_definition_fails(self):
        report = self.compare(missing_definition=True)
        self.assertFalse(report["structural_match"])
        self.assertEqual(report["missing"][0]["name"], "helper")

    def test_missing_target_fails_closed(self):
        with self.assertRaisesRegex(ValueError, "missing theorem target"):
            self.compare(missing_target=True)

    def test_solution_sorry_axiom_fails_closed(self):
        with self.assertRaisesRegex(ValueError, "unexpected solution axiom"):
            self.compare(bad_axiom=True)

    def test_flattened_axiom_name_cannot_impersonate_hierarchical_name(self):
        with self.assertRaisesRegex(ValueError, "unexpected solution axiom"):
            self.compare(flat_axiom=True)

    def test_solution_non_axiom_placeholder_name_fails_closed(self):
        rows = fixture()
        next_name = 1 + max(row["in"] for row in rows if "in" in row)
        rows.append({"in": next_name, "str": {"pre": 0, "str": "sorryAx"}})
        rows.append({"def": {"name": next_name, "type": 1, "value": 0,
                             "all": [next_name], "levelParams": [], "safety": "safe", "hints": {"regular": 1}}})
        with self.assertRaisesRegex(ValueError, "unexpected solution placeholder declaration"):
            G["compare"](self.challenge, parse(rows))

    def test_malformed_header_rejected_without_attribute_error(self):
        for header in (None, [], {"meta": []}, {"meta": {"format": [], "lean": {}}},
                       {"meta": {"format": {"version": "3.1.0"}, "lean": None}}):
            with self.subTest(header=header):
                rows = fixture()
                rows[0] = header
                payload = json.dumps(header).encode() + b"\n"
                with self.assertRaisesRegex(ValueError, "unexpected pinned export header"):
                    G["scan"](io.BytesIO(payload), (hashlib.sha256(payload).hexdigest(), 1, 0, 0, len(payload)))

    def test_mismatched_pinned_digest_fails(self):
        with self.assertRaisesRegex(ValueError, "digest or counts"):
            parse(fixture(), "0" * 64)

    def test_size_cap_rejects_input_larger_than_pinned_budget(self):
        rows = fixture()
        payload = b"".join(json.dumps(r).encode() + b"\n" for r in rows)
        expected = (hashlib.sha256(payload).hexdigest(), len(rows), 5, 9, len(payload)-1)
        with self.assertRaisesRegex(ValueError, "byte cap exceeded"):
            G["scan"](io.BytesIO(payload), expected)

    def test_forward_reference_rejected(self):
        rows = fixture()
        next(row for row in rows if row.get("ie") == 3)["forallE"]["type"] = 3
        with self.assertRaisesRegex(ValueError, "forward DAG reference"):
            parse(rows)

    def test_real_inductive_export_signature_and_rule_changes(self):
        fixture_path = Path(__file__).resolve().parent.parent / "fixtures/nested-arrayIdentity.ndjson"
        rows = [json.loads(row) for row in fixture_path.read_bytes().splitlines()]
        reference = parse(rows)
        group = next(row["inductive"] for row in rows if "inductive" in row and row["inductive"]["recs"] and row["inductive"]["recs"][0]["rules"])
        rule = group["recs"][0]["rules"][0]
        # Keep the reference backward rather than fabricating an invalid index.
        rule["rhs"] = 0 if rule["rhs"] != 0 else 1
        mutated = parse(rows)
        changed = [key for key in reference["declarations"] if reference["declarations"][key][2] != mutated["declarations"][key][2]]
        self.assertEqual(len(changed), 1)
        self.assertEqual(reference["declarations"][changed[0]][1], "inductive")

    def test_duplicate_declaration_rejected(self):
        rows = fixture()
        rows.append(rows[-1])
        with self.assertRaisesRegex(ValueError, "duplicate declaration member"):
            parse(rows)


if __name__ == "__main__":
    unittest.main()
