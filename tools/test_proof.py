"""Local regression tests: python3 -B tools/test_proof.py"""
import contextlib
import io
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

import proof

SAMPLE = proof.ROOT / "examples/wowii-298"
PROJECT = proof.ROOT / "releases/2026-12-13-batch1/WOWII298"


class IntakeTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.base = self.root / "contributions"
        self.folder = shutil.copytree(SAMPLE, self.base / "sample")
        self.manifest = self.folder / "proof.json"
        self.record = json.loads(self.manifest.read_text())
        self.note = self.folder / "README.md"
        self.record["proof"] = self.record["proof"].replace("WOTMCCR/lean-math-research", "example/fixture")
        self.write()

    def write(self, **changes):
        self.manifest.write_text(json.dumps({**self.record, **changes}))

    def check(self):
        return list(proof.entries(self.root))

    def local(self):
        self.write(proof="Solution.lean")
        for pattern in ("*.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json"):
            for path in PROJECT.glob(pattern):
                shutil.copy(path, self.folder)

    def test_example_matches_public_project(self):
        self.assertEqual(len(self.check()), 1)
        self.assertEqual(self.record["toolchain"], proof.text(PROJECT / "lean-toolchain").strip())
        self.assertIn(self.record["theorem"], json.loads(proof.text(PROJECT / "comparator.json"))["theorem_names"])
        log = proof.text(PROJECT / "verification/298-replay-full.log")
        self.assertIn(f"'{self.record['theorem']}' depends on axioms: [{', '.join(self.record['axioms'])}]", log)

    def test_catalog_paths(self):
        rows = list(proof.catalog(proof.ROOT))
        self.assertTrue(any("Root392.not_conjecture392f" in r["theorems"] for r in rows))
        self.assertTrue(any(self.record["theorem"] in r["theorems"] for r in rows))
        for row in rows:
            self.assertTrue((proof.ROOT / row["path"] / "README.md").is_file())

    def test_draft_is_not_a_submission(self):
        with contextlib.redirect_stdout(io.StringIO()):
            proof.new(self.root, "draft", PROJECT)
        folder = self.base / "draft"
        self.assertEqual({p.name for p in folder.iterdir()}, {"proof.json", "README.md"})
        data = json.loads(proof.text(folder / "proof.json"))
        self.assertEqual(data["theorem"], self.record["theorem"])
        self.assertEqual(data["toolchain"], self.record["toolchain"])
        self.assertIsNone(data["axioms"])
        with self.assertRaisesRegex(ValueError, "fill problem"):
            self.check()
        for bad in ("draft", "", "../escape", "/tmp/escape", "a b", "A1"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                proof.new(self.root, bad)

    def test_local_source_and_lock(self):
        self.local()
        self.assertEqual(len(self.check()), 1)
        lock = self.folder / "lake-manifest.json"
        lock.write_text('{"packages":[{"type":"git","rev":"main"}]}')
        with self.assertRaisesRegex(ValueError, "full Git revisions"):
            self.check()
        lock.unlink()
        with self.assertRaisesRegex(ValueError, "both Lake"):
            self.check()

    def test_local_proof_screen(self):
        self.local()
        helper = self.folder / "Helper.lean"
        for snippet in ("theorem t : False := by sorry", "axiom arbitrary : False", "by admit",
                        "by native_decide", "public import Challenge"):
            helper.write_text(snippet)
            with self.subTest(snippet=snippet), self.assertRaisesRegex(ValueError, "Helper.lean"):
                self.check()
        helper.unlink()
        (self.folder / "Axioms.lean").unlink()
        with self.assertRaisesRegex(ValueError, "#print axioms"):
            self.check()

    def test_bad_metadata(self):
        for change in (dict(ai=""), dict(license="TODO"), dict(credit=None), dict(verified=True),
                       dict(source="file:///foo"), dict(source="https://name:secret@example.org"),
                       dict(axioms=["sorryAx"]), dict(axioms=[{}]), dict(axioms=["propext"] * 2),
                       dict(theorem="Other.target"), dict(kind="discovery"), dict(toolchain="stable"),
                       dict(proof="https://github.com/a/b/blob/main/Proof.lean"), dict(proof="Solution.lean"),
                       dict(proof=self.record["proof"].replace("Solution.lean", "../Proof.lean"))):
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.write(**change)
                self.check()
        self.manifest.write_text('{"key":1,"key":2}')
        with self.assertRaisesRegex(ValueError, "duplicate JSON"):
            self.check()

    def test_axiom_receipt_must_agree_with_record(self):
        self.write(axioms=[])
        with self.assertRaisesRegex(ValueError, "actual axiom output"):
            self.check()
        self.note.write_text(self.note.read_text().replace(
            "depends on axioms: [propext, Classical.choice, Quot.sound]", "does not depend on any axioms"))
        self.assertEqual(len(self.check()), 1)

    def test_incomplete_note(self):
        for note in ("TODO:", "a link", self.note.read_text().replace("Proof and prior work", "Proof")):
            self.note.write_text(note)
            with self.assertRaises(ValueError):
                self.check()

    def test_reposting_the_sample_is_not_a_contribution(self):
        proof.check_folder(SAMPLE)
        shutil.copy(SAMPLE / "proof.json", self.manifest)
        with self.assertRaisesRegex(ValueError, "already in this repository"):
            self.check()

    def test_search_normalizes_problem_ids(self):
        for query in ("WOW II #392f", "wowii-392F", "Root392.not_conjecture392f"):
            with self.subTest(query=query):
                hits = proof.search(proof.ROOT, query)
                self.assertTrue(any("Root392.not_conjecture392f" in hit["theorems"] for hit in hits))

    def test_duplicate_target(self):
        shutil.copytree(self.folder, self.base / "repeat")
        with self.assertRaisesRegex(ValueError, "same proof"):
            self.check()

    def test_no_symlinks_binaries_or_scripts(self):
        extra = self.folder / "LICENSE"
        extra.symlink_to(SAMPLE / "README.md")
        with self.assertRaisesRegex(ValueError, "non-regular"):
            self.check()
        extra.unlink()
        for content in (b"\0", b"\xff", b"x" * (proof.LIMIT + 1)):
            extra.write_bytes(content)
            with self.assertRaises(ValueError):
                self.check()
        extra.rename(self.folder / "build.sh")
        with self.assertRaisesRegex(ValueError, "unexpected file"):
            self.check()

    def test_isolated_cli_reads_candidate_as_data(self):
        tools = self.root / "tools"
        tools.mkdir()
        (tools / "proof.py").write_text('raise RuntimeError("wrong checker")')
        command = [sys.executable, "-I", "-B", str(proof.ROOT / "tools/proof.py"), "check", "--incoming", "."]
        ok = subprocess.run(command, cwd=self.root, capture_output=True, text=True, check=True)
        self.assertIn("Format OK: 1", ok.stdout)
        self.write(axioms=["sorryAx"])
        bad = subprocess.run(command, cwd=self.root, capture_output=True, text=True)
        self.assertNotEqual(bad.returncode, 0)
        self.assertIn("permitted axioms", bad.stderr)


class DiscoveryTest(unittest.TestCase):
    def hits(self, query):
        return {row["problem"]: row["match"]["role"] for row in proof.search(proof.ROOT, query)
                if row["path"].startswith("releases/2026-12-13-batch1/")}

    def test_source_topic_and_prior_work_are_distinct(self):
        for term in ("linear uniform hypergraphs", "arXiv:1802.01825", "https://arxiv.org/abs/1802.01825"):
            self.assertEqual(self.hits(term), {"LinearThreshold": "problem"})
        for term in ("Henning Yeo", "YEO & HENNING", "Henning–Yeo"):
            self.assertEqual(self.hits(term), {"LinearThreshold": "problem", "SharpAll": "related",
                                               "WOWII298": "related"})
        for term in ("Tuza", "10.1016/j.dam.2021.07.004", "https://doi.org/10.1016/j.dam.2021.07.004"):
            self.assertEqual(self.hits(term), {"LinearThreshold": "related"})
        self.assertEqual(self.hits("Bujtas Jakovac"), {"SharpAll": "problem", "WOWII298": "related"})
        self.assertEqual(self.hits("sharp graphs"), {"SharpAll": "topic"})

    def test_negatives_and_cross_paper_matches(self):
        for term in ("Tuza triangle packing", "Tuza Blinovsky", "10.1016/j.dam.2021.07.0049",
                     "10.1016/j.dam.2021.004.07", "Marie Curie", "arXiv:1802.01826", "!!!"):
            with self.subTest(term=term):
                self.assertEqual(self.hits(term), {})

    def test_unquoted_cli_and_scope(self):
        cmd = [sys.executable, "-I", "-B", str(proof.ROOT / "tools/proof.py"), "find", "Henning", "Yeo", "--json"]
        hits = json.loads(subprocess.check_output(cmd))
        match = next(row for row in hits if row["problem"] == "LinearThreshold")
        self.assertIn("not its exact value", match["scope"])
        self.assertIn("arXiv:1802.01825", match["match"]["ids"])

    def test_paper_qualified_questions_via_cli(self):
        cmd = [sys.executable, "-I", "-B", str(proof.ROOT / "tools/proof.py"), "find"]
        barriers = {k: "obstruction" for k in ("HardGap", "SparseGap", "RefineGap", "CoverGap")}
        cactus = {"CactusGap": "criterion"}
        total = {"CactusEquality": "exact"}
        for query, expected in [
            ("arXiv:1904.12141 Problem 5.1", cactus),
            ("Yue 5.3 cactus", cactus),
            ("Yue et al. Problem 5.3", cactus),
            ("arXiv:1904.12141 Problem 5.2", barriers),
            ("arXiv 1904.12141v1 5.2", barriers),
            ("https://doi.org/10.1016/j.disc.2019.111707 5.2", barriers),
            ("Yue 5.3 general", barriers),
            ("https://arxiv.org/pdf/1904.12141#page=13 general question following 5.3", barriers),
            ("Bujtás Jakovac Problem 5.2", total),
            ("Bujtas–Jakovac 5.1", total),
            ("10.26493/1855-3974.1378.11d Problem 5.2", total),
            ("Problem 5.2", {**barriers, **total}),
            ("Yue Problem 5.4", {}),
            ("Yue Problem 2.5", {}),
            ("DOI 10.1016/j.disc.2019.111708 5.2", {}),
            ("Yue 5.2 cactus", {}),
            ("Yue Jakovac 5.2", {}),
            ("arXiv:1904.12142 Problem 5.2", {}),
            ("Bujtás Jakovac 5.3", {}),
            ("WOW II #299", {"SharpSpectrum": "corollary"}),
        ]:
            with self.subTest(query=query):
                rows = json.loads(subprocess.check_output(cmd + query.split() + ["--json"]))
                self.assertEqual(len(rows), len(expected))
                self.assertEqual({r["problem"]: r["match"]["relationship"] for r in rows}, expected)
                for row in rows:
                    self.assertEqual(row["match"]["role"], "problem")
                    self.assertIn(row["match"]["question"], query)
                    if row["problem"] in barriers:
                        self.assertIn("not a structural classification", row["match"]["note"])
                    if row["problem"] == "SharpSpectrum":
                        self.assertIn("uhd.edu", row["match"]["url"])
                        self.assertEqual(row["match"]["theorem"], "SharpSpectrum.wowii299")
        printed = subprocess.check_output(cmd + ["Yue", "5.2"], text=True)
        self.assertEqual(printed.count("5.2 · obstruction"), 4)
        self.assertNotIn("CactusGap", printed)

    def test_broad_search_keeps_extensions_and_registry_hits(self):
        def matches(q):
            return {r["problem"]: r["match"] for r in proof.search(proof.ROOT, q)}
        self.assertEqual(len(matches("10.1016/j.disc.2019.111707")), 8)
        self.assertEqual(matches("Bujtas Jakovac")["SharpSpectrum"]["relationship"], "extension")
        self.assertEqual(matches("#384b")["WOWII384b"]["role"], "problem")
        self.assertEqual(matches("Question after Theorem 1.2")["SharpAll"]["role"], "problem")
        self.assertEqual(matches("WOWII299")["SharpSpectrum"]["relationship"], "corollary")
        self.assertEqual(matches("10.1016/j.dam.2021.07.0049"), {})

    def test_new_batch_and_stale_outputs(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name, value in (("snapshot/PACKAGES.json", "[]"), ("tools/legacy-sources.json", "{}"),
                                ("contributions/README.md", "Test only")):
                (root / name).parent.mkdir()
                (root / name).write_text(value)
            (root / "tools/questions.json").write_text("{}")
            batch = root / "releases/mock"
            project = batch / "TestProject"
            project.mkdir(parents=True)
            (project / "README.md").write_text("# Test only")
            (project / "comparator.json").write_text('{"theorem_names":["Test.bound"]}')
            (project / "lean-toolchain").write_text("leanprover/lean4:v4.35.0-rc2")
            manifest = batch / "proof-release.json"
            item = dict(project=project.name, claim="Fixture only", scope="Upper bound only",
                        source_url="https://example.org/problem")
            for enrich in (False, True):
                if enrich:
                    item.update(source_title="Fixture question", source_ids=["Case 147"],
                                source_authors=["Sample Author"], aliases=["Mock estimate"],
                                related=[dict(title="Earlier work", url="https://example.org/earlier")])
                manifest.write_text(json.dumps(dict(schema=1, projects=[item])))
                self.assertEqual(proof.generate(root), 1)
                proof.generate(root, check=True)
                records = json.loads((root / "catalog/proofs.json").read_text())["records"]
                self.assertEqual(records, proof.search(root, ""))
                self.assertIn(item["scope"], (root / "catalog/README.md").read_text())
            self.assertEqual(proof.search(root, "Earlier work")[0]["match"]["role"], "related")
            self.assertEqual(proof.search(root, "Case 147")[0]["match"]["role"], "problem")
            for name in ("proofs.json", "README.md"):
                (root / "catalog" / name).write_text("hand-edited")
                with self.assertRaisesRegex(ValueError, "stale"):
                    proof.generate(root, check=True)
                proof.generate(root)
            annotation = dict(projects=[project.name], source="Wrong citation",
                              questions=[dict(question="5.1", relationship="exact", note="Only a fixture.")])
            (root / "tools/questions.json").write_text(json.dumps({"mock": [annotation]}))
            with self.assertRaisesRegex(ValueError, "unannotated source"):
                proof.generate(root)
            annotation["source"] = "Case 147"
            annotation["questions"][0]["theorem"] = "Missing.target"
            (root / "tools/questions.json").write_text(json.dumps({"mock": [annotation]}))
            with self.assertRaisesRegex(ValueError, "unknown question theorem"):
                proof.generate(root)
            manifest.write_text(json.dumps(dict(schema=1, projects=[item, item])))
            with self.assertRaisesRegex(ValueError, "duplicate"):
                proof.generate(root)


if __name__ == "__main__":
    unittest.main()
