import contextlib
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "tools/worker"))

from formalchem_worker.claims import Claims, MARKER
from formalchem_worker.cli import main, parser
from formalchem_worker.repo import CommandError, run, tasks
from formalchem_worker.review import trusted_base


def marker(action, owner):
    data = dict(action=action, owner=owner, target="TASK-01", timestamp="2026-12-19", note="")
    return {"body": MARKER + json.dumps(data) + "-->"}


class Offline(unittest.TestCase):
    def setUp(self):
        self.issue = dict(number=102, title="[TASK-01] example", state="OPEN", body="text", comments=[])
        self.issues = [self.issue]
        self.posts = []
        gh = patch("formalchem_worker.claims.run", side_effect=self.github)
        self.calls = gh.start()
        self.addCleanup(gh.stop)

    def github(self, *args, **kwargs):
        self.assertEqual(args[:2], ("gh", "issue"))
        self.assertIn("FormalChem/FormalChem", args)
        if args[2] == "list":
            self.assertIn("claimable", args)
            self.assertIn("open", args)
            return json.dumps(self.issues)
        self.assertEqual(args[3], "102")
        if args[2] == "view":
            return json.dumps(self.issue)
        self.assertEqual(args[2], "comment")
        body = kwargs["data"]
        self.posts.append(body)
        self.issue["comments"].append({"body": body})
        return "url"

    def invoke(self, *args, code=0):
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            actual = main(list(args))
        self.assertEqual(actual, code, err.getvalue())
        return err.getvalue() if code else out.getvalue()

    def board_repo(self, board):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        repo = Path(folder.name).resolve()
        (repo / "scripts").mkdir()
        (repo / "scripts/run_review.py").write_text("", encoding="utf-8")
        (repo / "formalization.yaml").write_text("schema_version: 1\n", encoding="utf-8")
        (repo / "roadmap").mkdir()
        (repo / "roadmap/open_tasks.yaml").write_text(board, encoding="utf-8")
        return repo

    def test_doctor(self):
        with patch("formalchem_worker.cli.shutil.which", side_effect=lambda name, path: name):
            result = json.loads(self.invoke("doctor", "--repo", str(ROOT), "--json"))
        self.assertEqual(result["repo"], str(ROOT))
        self.assertEqual(set(result), {"repo", "git", "gh", "lake", "lean", "python3"})

    def test_status(self):
        self.issue["comments"] = [marker("claim", "a"), {"body": MARKER + "bad-->"}]
        self.issue["comments"][0]["body"] = "Taking this task.\n" + self.issue["comments"][0]["body"]
        self.issues.append(dict(self.issue, number=103, comments=[marker("claim", "a"), marker("release", "a")]))
        rows = json.loads(self.invoke("status", "--json"))
        self.assertEqual([r["state"] for r in rows], ["claimed", "unclaimed"])
        self.assertEqual(json.loads(self.invoke("status", "--owner", "a", "--json")), rows[:1])

    def test_status_strict_five_fields_and_multiple_markers(self):
        incomplete = {"body": MARKER + json.dumps({"action": "claim", "owner": "a"}) + "-->"}
        self.issue["comments"] = [incomplete]
        rows = json.loads(self.invoke("status", "--json"))
        self.assertEqual(rows[0]["state"], "unclaimed")
        mixed = {"body": MARKER + "malformed-->\n" + marker("claim", "alice")["body"]}
        self.issue["comments"] = [mixed]
        rows = json.loads(self.invoke("status", "--json"))
        self.assertEqual(rows[0]["state"], "claimed")
        self.assertEqual(rows[0]["owner"], "alice")

    def test_cli_status_accepts_repo_without_abbrev(self):
        parsed = parser().parse_args(["status", "--repo", str(ROOT)])
        self.assertEqual(parsed.repo, str(ROOT))
        self.assertEqual(parsed.repo_slug, "FormalChem/FormalChem")

    def test_resolution(self):
        claims = Claims()
        for target in ("102", "#102"):
            self.assertEqual(claims.resolve(target, ROOT), 102)
        self.calls.assert_not_called()
        repo = self.board_repo(
            "schema_version: 1\ntasks:\n"
            "- id: TASK-43b\n  issue_number: 102\n"
            "- id: TASK-42\n  status: completed\n  issue_number: 103\n")
        self.assertEqual(claims.resolve("TASK-43b", repo), 102)
        self.calls.assert_not_called()
        with patch.dict(os.environ, FORMALCHEM_REPO=""), patch(
                "formalchem_worker.claims.discover", side_effect=ValueError):
            self.assertEqual(claims.resolve("TASK-01"), 102)
        self.assertIn("[TASK-01]", self.calls.call_args.args)

    def test_board_excludes_completed_and_accepts_suffixed_task_ids(self):
        board = tasks(ROOT)
        self.assertEqual(len(board), 11)
        for completed in ("TASK-42", "TASK-43a"):
            self.assertNotIn(completed, board)
        self.assertIn("TASK-43b", board)
        self.issue["title"] = "[TASK-43b] example"
        self.assertEqual(Claims().resolve("TASK-43b", ROOT), 102)

    def test_acquire_conflict_force_release(self):
        args = ("claim", "acquire", "TASK-01", "--repo", str(ROOT), "--owner")
        result = json.loads(self.invoke(*args, "a", "--note", "a --> b", "--json"))
        self.assertIn(result["timestamp"], self.posts[0])
        self.assertIn("a claimed TASK-01", self.posts[0])
        self.assertEqual(json.loads(self.posts[0][len(MARKER):].split("-->")[0])["note"], "a --> b")
        self.assertIn("already claimed by a", self.invoke(*args, "b", code=1))
        self.assertEqual(len(self.posts), 1)
        self.invoke(*args, "b", "--force")
        self.invoke("claim", "release", "#102", "--owner", "b")
        self.assertIn('"action":"release"', self.posts[-1])
        self.assertEqual(json.loads(self.invoke("status", "--json"))[0]["state"], "unclaimed")

    def test_work(self):
        self.issues.insert(0, dict(self.issue, number=101, comments=[marker("claim", "a")]))
        repo = self.board_repo(
            "schema_version: 1\ntasks:\n"
            "- id: TASK-36\n  status: open\n  issue_number: 102\n"
            "  acceptance_command: lake build FormalChem.Example && python3 -B scripts/check_repo.py --skip-axioms\n"
            "- id: TASK-42\n  status: completed\n  issue_number: 103\n"
            "  acceptance_command: echo done\n")
        args = ("work", "--repo", str(repo), "--owner", "b", "--worker-command", "worker -q", "--json")
        with patch("formalchem_worker.work.subprocess.run") as execute:
            plan = json.loads(self.invoke(*args, "--dry-run"))
            self.assertEqual(plan["number"], 102)
            self.assertFalse(self.posts)
            execute.assert_not_called()
            self.invoke(*args)
            self.assertEqual(execute.call_args_list[0].args[0], ["worker", "-q"])
            self.assertEqual(execute.call_args_list[0].kwargs["cwd"], repo)
            self.assertEqual(execute.call_args_list[-1].args[0],
                             ["python3", "-B", "scripts/check_repo.py", "--skip-axioms"])
            self.assertEqual(len(self.posts), 2)

    def test_work_without_worker_command_claims_only(self):
        repo = self.board_repo(
            "schema_version: 1\ntasks:\n"
            "- id: TASK-43b\n  status: open\n  issue_number: 102\n"
            "  acceptance_command: lake build FormalChem.Example && python3 -B scripts/check_repo.py --skip-axioms\n")
        args = ("work", "--repo", str(repo), "--target", "TASK-43b", "--owner", "b", "--json")
        with patch("formalchem_worker.work.subprocess.run") as execute:
            res = json.loads(self.invoke(*args))
        self.assertEqual(res["action"], "claim")
        self.assertTrue(res["acceptance_command"])
        execute.assert_not_called()
        self.assertEqual(len(self.posts), 1)

    def test_work_real_board_target_populates_acceptance(self):
        self.issue["title"] = "[TASK-43b] FilmTheory: reaction-enhanced absorption"
        args = ("work", "--repo", str(ROOT), "--target", "TASK-43b", "--owner", "b",
                "--dry-run", "--json")
        plan = json.loads(self.invoke(*args))
        self.assertEqual(plan["number"], 102)
        self.assertIsNotNone(plan["acceptance_command"])
        self.assertIn("lake build FormalChem.ChemicalEngineering.FilmTheory",
                      plan["acceptance_command"])
        self.assertFalse(self.posts)

    def test_work_matches_task_from_issue_title_without_issue_number(self):
        self.issue["title"] = "[TASK-36] example"
        repo = self.board_repo(
            "schema_version: 1\ntasks:\n"
            "- id: TASK-36\n  status: open\n"
            "  acceptance_command: echo ok\n")
        args = ("work", "--repo", str(repo), "--target", "#102", "--owner", "b",
                "--dry-run", "--json")
        plan = json.loads(self.invoke(*args))
        self.assertEqual(plan["number"], 102)
        self.assertEqual(plan["acceptance_command"], "echo ok")

    def test_work_missing_acceptance_command_refuses_real_work(self):
        repo = self.board_repo(
            "schema_version: 1\ntasks:\n"
            "- id: TASK-43b\n  status: open\n  issue_number: 102\n")
        args = ("work", "--repo", str(repo), "--target", "TASK-43b", "--owner", "b",
                "--worker-command", "worker -q", "--json")
        with patch("formalchem_worker.work.subprocess.run") as execute:
            error = self.invoke(*args, code=1)
        self.assertIn("acceptance_command", error)
        execute.assert_not_called()
        self.assertFalse(self.posts)

    def test_review_real_scoreboard(self):
        sha = "a" * 40

        def review_run(*args, **kwargs):
            if "--output-dir" in args:
                return json.dumps(dict(target_commit=sha, selected_rubrics=[dict(stage=1, angle="scope")]))
            if args[0] == "reviewer":
                self.assertEqual(kwargs["data"], "prompt")
                self.assertNotIn("REVIEW_SIGNING_KEY", kwargs["env"])
                return json.dumps(dict(verdict="pass", summary="ok", findings=[]))
            self.assertEqual(args[3], ROOT / "scripts/run_review.py")
            self.assertIn("--render-scoreboard", args)
            self.assertNotIn("--post", args)
            return run(*args, **kwargs)

        with patch("formalchem_worker.review.head", return_value=(sha, "main")), \
                patch("formalchem_worker.review.verify_trusted_scripts", return_value="main") as verify_mock, \
                patch("formalchem_worker.review.run", side_effect=review_run), \
                patch.object(Path, "read_text", return_value="prompt"), \
                patch.dict(os.environ, FORMALCHEM_PYTHON=sys.executable):
            output = self.invoke("review", "12", "--repo", str(ROOT), "--reviewer-command",
                                 "reviewer", "--signing-key", "offline")
        self.assertEqual(verify_mock.call_count, 2)
        self.assertIn("formalchem-scoreboard", output)
        self.assertIn("hmac_sha256", output)

    def test_review_refuses_changed_head(self):
        manifest = dict(target_commit="old", selected_rubrics=[dict(stage=1, angle="scope")])
        responses = [json.dumps(manifest), json.dumps(dict(verdict="pass", summary="ok", findings=[]))]
        with patch("formalchem_worker.review.head", side_effect=[("old", "main"), ("new", "main")]), \
                patch("formalchem_worker.review.verify_trusted_scripts", return_value="main"), \
                patch("formalchem_worker.review.run", side_effect=responses), \
                patch.object(Path, "read_text", return_value="prompt"):
            error = self.invoke("review", "12", "--repo", str(ROOT), "--post",
                                "--reviewer-command", "reviewer", code=1)
        self.assertIn("head changed", error)

    def test_trusted_base_fallback_and_missing(self):
        seen = []

        def fake_origin_only(*args, **kwargs):
            seen.append(args[-1])
            if args[-1].startswith("upstream/"):
                raise CommandError("git: unknown revision")
            return "deadbeef\n"

        with patch("formalchem_worker.review.run", side_effect=fake_origin_only):
            self.assertEqual(trusted_base(ROOT, "main"), "origin/main")
        self.assertEqual(seen, ["upstream/main^{commit}", "origin/main^{commit}"])

        with patch("formalchem_worker.review.run", side_effect=CommandError("git: missing")):
            with self.assertRaises(ValueError):
                trusted_base(ROOT, "main")

    def test_review_refuses_modified_review_script(self):
        def fake_git(*args, **kwargs):
            if args[:2] == ("git", "rev-parse"):
                return "deadbeef\n"
            if args[:2] == ("git", "status"):
                return ""
            if args[:2] == ("git", "diff"):
                return "scripts/yaml.py\n"
            raise AssertionError(f"Should not execute untrusted command: {args}")

        with patch("formalchem_worker.review.head", return_value=("a" * 40, "main")), \
                patch("formalchem_worker.review.run", side_effect=fake_git):
            error = self.invoke("review", "12", "--repo", str(ROOT), "--reviewer-command",
                                "reviewer", "--signing-key", "secret", code=1)
        self.assertIn("untrusted review code", error)

    def test_review_refuses_untracked_shadow_module_in_scripts(self):
        def fake_git(*args, **kwargs):
            if args[:2] == ("git", "rev-parse"):
                return "deadbeef\n"
            if args[:2] == ("git", "status"):
                self.assertIn("--untracked-files=all", args)
                return "?? scripts/yaml.py\n"
            raise AssertionError(f"Should not execute untrusted command: {args}")

        with patch("formalchem_worker.review.head", return_value=("a" * 40, "main")), \
                patch("formalchem_worker.review.run", side_effect=fake_git):
            error = self.invoke("review", "12", "--repo", str(ROOT), "--reviewer-command",
                                "reviewer", "--signing-key", "secret", code=1)
        self.assertIn("dirty or untracked", error)

    def test_review_rechecks_scripts_after_reviewer_before_signing(self):
        sha = "a" * 40
        manifest = dict(target_commit=sha, selected_rubrics=[dict(stage=1, angle="scope")])

        def review_run(*args, **kwargs):
            if "--output-dir" in args:
                return json.dumps(manifest)
            if args[0] == "reviewer":
                return json.dumps(dict(verdict="pass", summary="ok", findings=[]))
            raise AssertionError(f"Should not invoke signing command after tampering: {args}")

        with patch("formalchem_worker.review.head", return_value=(sha, "main")), \
                patch("formalchem_worker.review.verify_trusted_scripts",
                      side_effect=["main", ValueError("Refusing to execute review scripts with dirty or untracked files under scripts/ or formalchem.toml")]), \
                patch("formalchem_worker.review.run", side_effect=review_run), \
                patch.object(Path, "read_text", return_value="prompt"):
            error = self.invoke("review", "12", "--repo", str(ROOT), "--reviewer-command",
                                "reviewer", "--signing-key", "secret", code=1)
        self.assertIn("dirty or untracked", error)


if __name__ == "__main__":
    unittest.main()
