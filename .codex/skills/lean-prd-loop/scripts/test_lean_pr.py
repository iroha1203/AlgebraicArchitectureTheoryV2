"""Run with python3 -B .codex/skills/lean-prd-loop/scripts/test_lean_pr.py."""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

import lean_pr


class LeanPRTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.git("init", "-q")
        self.put("lean-toolchain", "v1")
        self.put("Formal/Core.lean", "def n := 1")
        self.put("Formal/Old.lean", "def f := 0")
        self.put("Formal/Gone.lean", "def g := 0")
        self.base = self.commit()
        self.put("Formal/Old.lean", "/- note --/\nimport Formal.Core\ndef f := n")
        self.put("Formal/New.lean", "/- import Formal.Gone -/\npublic import Formal.Old\ndef h := f")
        self.put("Formal/notes.md", "notes")
        self.put("Formal.lean", "import Formal.New\nimport Formal.Core\n/-! Entry -/")
        self.put("Formal/AxiomAudit/Group.lean", "import Formal.New\n#check h")
        (self.root / "Formal/Gone.lean").unlink()
        self.head = self.commit()

    def put(self, path, content):
        dst = self.root / path
        dst.parent.mkdir(exist_ok=True, parents=True)
        dst.write_text(content)

    def git(self, *args):
        return subprocess.check_output(["git", "-c", "user.name=Test", "-c",
                                        "user.email=test@example.invalid", *args],
                                       cwd=self.root, text=True).strip()

    def commit(self):
        self.git("add", ".")
        self.git("commit", "-qm", "test", "--no-gpg-sign")
        return self.git("rev-parse", "HEAD")

    def cli(self, *args, status=0):
        proc = subprocess.run([sys.executable, lean_pr.__file__, *args],
                              cwd=self.root, text=True, capture_output=True)
        self.assertEqual(proc.returncode, status, proc.stderr)
        return json.loads(proc.stdout)

    def test_comment_delimiters_in_headers(self):
        source = "/- outer /- inner --/ end -/ import Formal.Core -- skip /-"
        self.assertEqual(lean_pr.header(source), ({"Formal/Core.lean"}, True))
        with self.assertRaises(ValueError):
            lean_pr.header("/- open\nimport Formal.Core")

    def test_impact_counts_each_module_once(self):
        result = self.cli("impact", self.head, "Formal/Core.lean", "Formal/New.lean")
        self.assertEqual(result["including_self"], {"Formal/Core.lean": 5, "Formal/New.lean": 3})
        self.assertEqual(result["union_count"], 5)

    def test_inventory_and_overlap_against_diverged_peer(self):
        self.git("switch", "-q", "--detach", self.base)
        self.put("Formal.lean", "import Formal.Old")
        other = self.commit()
        result = self.cli("report", self.base, self.head, "--peer", other, status=1)
        self.assertEqual(result["shared"], ["Formal.lean", "Formal/AxiomAudit/Group.lean"])
        self.assertEqual(result["overlap"], {other: ["Formal.lean"]})
        self.assertEqual(result["removed"], ["Formal/Gone.lean"])
        self.assertEqual(result["files"]["Formal/Old.lean"]["change"], "modified")
        self.assertEqual(result["files"]["Formal/New.lean"]["change"], "added")
        self.assertEqual(result["pending"], ["Formal/New.lean", "Formal/Old.lean"])
        self.assertIsNone(result["max_seconds"])

    def record_inputs(self):
        report = self.cli("report", self.base, self.head, status=1)
        for target, row in report["files"].items():
            log = dict(target=target, sha256=row["sha256"], source_after=row["sha256"],
                       inputs_sha256=row["inputs_sha256"], seconds=30, exit=0, extra_options=[],
                       has_sorry_dependency=False)
            self.put("logs/" + Path(target).stem + ".json", json.dumps(log))
        return ("--receipts", "logs")

    def test_dependency_changed_only_on_base(self):
        self.git("switch", "-q", "--detach", self.base)
        self.put("Formal/Core.lean", "def n := 3")
        newer = self.commit()
        result = self.cli("report", newer, self.head, *self.record_inputs(), status=1)
        for path in ("Formal/New.lean", "Formal/Old.lean"):
            self.assertEqual(result["files"][path]["status"], "sync_required")
            self.assertEqual(result["files"][path]["changed_on_base"], ["Formal/Core.lean"])
        self.assertIsNone(result["max_seconds"])

    def test_receipts_depend_on_sources_and_toolchain(self):
        args = self.record_inputs()
        ok = self.cli("report", self.base, self.head, *args)
        self.assertEqual(ok["max_seconds"], 30)
        self.put("lean-toolchain", "v2")
        stale = self.cli("report", self.base, self.commit(), *args, status=1)
        self.assertEqual(stale["files"]["Formal/New.lean"]["status"], "verify_inputs")
        self.put("lean-toolchain", "v1")
        self.put("Formal/Core.lean", "def n := 2")
        stale = self.cli("report", self.base, self.commit(), *args, status=1)
        self.assertEqual(stale["files"]["Formal/New.lean"]["status"], "verify_inputs")
        self.assertIsNone(stale["max_seconds"])

    def test_already_integrated_head_is_not_a_fresh_result(self):
        old = self.cli("report", self.head, self.base, status=1)
        self.assertTrue(old["head_in_base"])
        self.assertEqual(old["merge_base"], self.base)
        self.assertIsNone(old["max_seconds"])

    def test_incomplete_and_conflicting_measurements(self):
        good = dict(sha256="a", source_after="a", inputs_sha256="b", seconds=1,
                    exit=0, extra_options=[], has_sorry_dependency=False)
        incomplete = good.copy()
        del incomplete["has_sorry_dependency"]
        self.assertEqual(lean_pr.match_receipt([("missing", incomplete)], "a", "b")["status"],
                         "incomplete")
        for change in (dict(has_sorry_dependency=None), dict(source_unchanged=False),
                       dict(exit=1), dict(exit=False), dict(seconds=30.1), dict(seconds=0),
                       dict(source_after="c"), dict(extra_options=["-Dprofiler=true"]),
                       dict(has_sorry_dependency=True), dict(exploratory_only=True),
                       dict(inputs_sha256=None), dict(performance_gate_pass=False)):
            with self.subTest(change=change):
                result = lean_pr.match_receipt([("one", {**good, **change})], "a", "b")
                self.assertNotEqual(result["status"], "matched")
        outcome = lean_pr.match_receipt([("one", good), ("two", good)], "a", "b")
        self.assertEqual(outcome["status"], "ambiguous")


if __name__ == "__main__":
    unittest.main()
