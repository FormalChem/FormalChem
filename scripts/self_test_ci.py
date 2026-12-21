#!/usr/bin/env python3
"""Run the repository checks on a temporary project with one fault at a time."""

import argparse
from contextlib import contextmanager, redirect_stdout
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from unittest.mock import patch

import yaml

import audit
from audit import check_tail, internal_imports
from check_repo import EXPR_AST, FINGERPRINT_LOCK, active_local, read_fingerprints
from docs_build import result_type, witness_result

ROOT = Path(__file__).resolve().parents[1]
STATEMENT = Path("Conjectures/Locked.lean")
PROOF = Path("FormalChem/Example/Probe.lean")
MODULE = "FormalChem.Example.Probe"
LOCK = Path("scripts/statement_hashes.json")
METADATA = Path("catalog/semantic_metadata.yaml")
QUEUE = Path("catalog/expert_review_queue.yaml")
POLICY = Path("docs/DEPRECATION_POLICY.md")
CHECK = [sys.executable, "-B", "scripts/check_repo.py", "--skip-axioms"]


def prepare(root, env):
    for name in ("scripts/check_repo.py", "scripts/verify_axioms.sh", "scripts/docs_build.py", "lean-toolchain",
                 "scripts/run_review.py", "formalchem.toml", "review/schema.yaml", "review/rubrics/scope.md",
                 ".lake/packages/chemlib/Chemlib/Megatheorems/registry.yaml"):
        target = root / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(ROOT / name, target)

    # This miniature repository has no historical ledger or migration commits.
    (root / "scripts/audit.py").write_text(
        "def check_audit(*args, **kwargs):\n"
        "    return {'example': {'record_id': 'SA-example-v1', 'verdict': 'verified_with_caveats'}}\n")
    base = root / ".lake/packages/chemlib/Chemlib/Foundations/Premises.lean"
    base.parent.mkdir()
    base.touch()
    (root / PROOF).parent.mkdir(parents=True)

    # Keep the release pin and project metadata used by the production validator.
    header, marker, _ = (ROOT / "formalization.yaml").read_text().partition("\nentries:\n")
    if not marker:
        raise ValueError("missing entries section in formalization.yaml")
    (root / "formalization.yaml").write_text(header + marker + f"""  - id: example
    title: Example
    domain: Foundations
    kind: core_library
    status: proved
    axioms: standard_only
    path: {PROOF}
    verified_declarations:
      - module: {MODULE}
        declarations: [exampleProof]
""")
    (root / "docs/zh-CN").mkdir(parents=True)
    for folder in ("docs", "docs/zh-CN"):
        (root / folder / "AI-POLICY.md").write_text("# Policy\n")
        (root / folder / POLICY.name).write_text("Deprecation policy fixture.\n" * 10)
    (root / METADATA).parent.mkdir()
    shutil.copy2(ROOT / "catalog/lineage.yaml", root / "catalog/lineage.yaml")
    upstream = {"id": "upstream_example", "domain": "Foundations", "status": "proved"}
    (root / ".lake/packages/chemlib/formalization.yaml").write_text(
        json.dumps({"schema_version": 1, "entries": [upstream]}))
    target = {"domain": "Foundations", "priority_tier": "P1_hub", "status": "queued",
              "selection_rationale": "Synthetic review queue fixture.",
              "reviewer": None, "reviewed_commit": None, "verdict": None}
    (root / QUEUE).write_text(json.dumps({
        "schema_version": 1,
        "formalchem_targets": [dict(target, id="example", repo="FormalChem/FormalChem")],
        "upstream_chemlib_targets": [dict(target, id=upstream["id"], repo="FormalChem/chemlib")],
    }))
    item = {"record_id": "SA-example-v1", "derivation_depth": "L0_mathematical_foundation",
            "primary_theorem": "exampleProof",
            "rationale": "Minimal toy theorem verifying standard propositional truth in the test harness.",
            "caveats": ["Synthetic test fixture entry used solely by CI fault injection."]}
    (root / METADATA).write_text(json.dumps({"schema_version": 1, "entries": {"example": item}}))
    (root / "docs/STATEMENTS.md").write_text(
        "| ID | Domain | Statement / Target | Status | Path |\n|---|---|---|---|---|\n")
    (root / "docs/PROOFS.md").write_text(
        "| ID | Domain | Path | Verified Theorems | Axioms |\n|---|---|---|---|---|\n"
        f"| example | Foundations | {PROOF} | `exampleProof` | standard_only |\n")
    (root / "FormalChem.lean").touch()
    (root / STATEMENT).parent.mkdir(parents=True)
    (root / STATEMENT).write_text("def ExampleClaim : Prop := True\n")
    (root / PROOF).write_text(
        "import Init\ntheorem exampleProof : True := True.intro\n")
    digest = hashlib.sha256((root / STATEMENT).read_bytes()).hexdigest()
    (root / LOCK).write_text(json.dumps({str(STATEMENT): digest}) + "\n")
    subprocess.run(["git", "init", "-q", "-b", "ci-probe"], cwd=root, env=env, check=True)
    subprocess.run(["git", "add", "--force", "."], cwd=root, env=env, check=True)
    return digest


def expect(root, env, command, case, diagnostic, *, reject):
    result = subprocess.run(command, cwd=root, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    lines = result.stdout.splitlines()
    # Lean prefixes its diagnostic with the location in the generated audit source.
    matched = any(line == diagnostic or line.endswith(": error: " + diagnostic) for line in lines)
    if result.returncode != int(reject) or not matched:
        raise ValueError(f"{case}: exit {result.returncode}, expected {diagnostic!r}\n{result.stdout}")
    print(f"PASS {case} (exit {result.returncode}): {diagnostic}", flush=True)


def check_review(root, env):
    # Only the two index snapshots are needed. Exercise the review tool on
    # real Git trees without creating commits or consulting the caller's HEAD.
    def snapshot():
        return subprocess.check_output(["git", "write-tree"], cwd=root, env=env, text=True).strip()

    before = snapshot()
    moved = STATEMENT.with_name("Renamed.lean")
    subprocess.run(["git", "mv", STATEMENT, moved], cwd=root, env=env, check=True)
    after = snapshot()
    run = ("import sys; sys.path.insert(0, 'scripts'); import run_review as review; "
           f"review.commit = {{'base': {before!r}, 'HEAD': {after!r}}}.__getitem__; review.main()")
    command = [sys.executable, "-B", "-c", run, "--base", "base",
               "--angle", "scope", "--output-dir", "prompts", "--json"]
    result = json.loads(subprocess.check_output(command, cwd=root, env=env))
    warnings = result["protected_path_warnings"]
    prompt = (root / "prompts/stage1-scope.md").read_text()
    if ([w["path"] for w in warnings if w["hash_locked"]] != [str(STATEMENT)]
            or str(moved) not in prompt or (root / "review/rubrics/scope.md").read_text() not in prompt):
        raise ValueError("review did not flag the locked rename or include the selected rubric")
    print("PASS review of renamed locked statement", flush=True)


def check_static(root, env, digest):
    expect(root, env, CHECK, "static control", "Lean source scan passed.", reject=False)
    changed = "def ExampleClaim : Prop := False\n"
    actual = hashlib.sha256(changed.encode()).hexdigest()
    proof = (root / PROOF).read_text()
    index = Path("docs/STATEMENTS.md")
    private_path = "/".join(("", "Users", "someone", "secret"))
    local = PROOF
    base_env = {k: v for k, v in env.items() if k not in ("CI", "GITHUB_ACTIONS")}
    for flag in ("CI", "GITHUB_ACTIONS"):
        for val in ("1", ""):
            expect(root, {**base_env, flag: val}, [*CHECK, "--pre-audit"],
                   f"reject pre-audit under {flag}={val!r}",
                   "[audit] --pre-audit is forbidden in CI", reject=True)
            expect(root, {**base_env, flag: val}, [*CHECK[:-1], "--update-fingerprints"],
                   f"reject lock update under {flag}={val!r}",
                   "[audit] --update-fingerprints is forbidden in CI", reject=True)
    orphan = PROOF.with_name("Orphan.lean")
    (root / orphan).write_text("import Init\n")
    expect(root, env, CHECK, "unregistered module", f"[audit] unregistered module: {orphan}", reject=True)
    (root / orphan).unlink()
    collision = root / ".lake/packages/chemlib/Chemlib/Example/Probe.lean"
    collision.parent.mkdir()
    collision.write_bytes((root / local).read_bytes())
    expect(root, env, CHECK, "two-repo collision",
           "[audit] duplicate module: Example/Probe.lean", reject=True)
    collision.unlink()
    # Move the index entry too, so the hygiene scan reaches the policy check.
    backup = POLICY.with_suffix(".bak")
    subprocess.run(["git", "mv", POLICY, backup], cwd=root, env=env, check=True)
    expect(root, env, CHECK, "missing deprecation policy", f"[audit] missing policy: {POLICY}", reject=True)
    subprocess.run(["git", "mv", backup, POLICY], cwd=root, env=env, check=True)
    cases = [
        (POLICY, (root / POLICY).read_text() + "ChemPaperLib", "stale deprecation policy",
         f"[audit] policy drift in {POLICY}: ChemPaperLib"),
        (Path("docs/AI-POLICY.md"), "not stored in this repository", "stale English policy",
         "[audit] policy drift in docs/AI-POLICY.md: not stored in this repository"),
        (Path("docs/AI-POLICY.md"), "See vendor/custom-pkg for details.", "stale vendor path in policy",
         "[audit] policy drift in docs/AI-POLICY.md: vendor/"),
        (Path("docs/zh-CN/AI-POLICY.md"), "待核定", "stale Chinese policy",
         "[audit] policy drift in docs/zh-CN/AI-POLICY.md: 待核定"),
        (local, "import Mathlib.Init import Papers.Example.Proof\n", "cross-layer import", f"[core import] {local}:1"),
        (local, "import\nPapers.Example\n", "multiline cross-layer import", f"[core import] {local}:1"),
        (local, "import /-\ncomment\n-/ Mathlib\n", "comment before Mathlib", f"[bare Mathlib import] {local}:1"),
        (STATEMENT, changed, "changed conclusion",
         f"[statement-hash] {STATEMENT}: expected {digest}, actual {actual}"),
        (PROOF, proof.replace("True.intro", "by sorry"), "incomplete proof", f"[sorry] {PROOF}:2"),
        (PROOF, proof + "axiom fake : False\n", "custom axiom", f"[axiom] {PROOF}:3"),
        (PROOF, proof + "example : True := by native_decide\n", "native decision procedure",
         f"[native_decide] {PROOF}:3"),
        (index, private_path + "\n\n" + (root / index).read_text(), "private path", f"[local-path] {index}:1"),
    ]
    for field, changes, issue in (
        ("formalchem_targets", {"id": "unknown"}, "unknown expert review ID in FormalChem/FormalChem: unknown"),
        ("upstream_chemlib_targets", {"id": "unknown"}, "unknown expert review ID in FormalChem/chemlib: unknown"),
        ("formalchem_targets", {"reviewer": "Reviewer"}, "invalid reviewer for queued target: example"),
        ("formalchem_targets", {"status": "reviewed", "reviewer": "Reviewer",
                               "reviewed_commit": "a" * 39, "verdict": "verified_faithful"},
         "invalid reviewed_commit: example"),
    ):
        queue = json.loads((root / QUEUE).read_bytes())
        queue[field][0].update(changes)
        cases.append((QUEUE, json.dumps(queue), issue, f"[audit] {issue}"))
    for field, value, issue in (("caveats", [], "missing caveats"),
                                ("caveats", ["short"], "invalid caveats"),
                                ("rationale", "brief", "missing or brief rationale"),
                                ("record_id", "SA-example-v2", "semantic record_id mismatch"),
                                ("derivation_depth", "invalid", "invalid derivation_depth")):
        data = json.loads((root / METADATA).read_bytes())
        data["entries"]["example"][field] = value
        cases.append((METADATA, json.dumps(data), issue, f"[audit] {issue}: example"))
    # Reject FormalChem.lean / proof_path bypass and cross-entry duplicate verified declarations.
    catalog_text = (root / "formalization.yaml").read_text()
    cases.append((
        Path("formalization.yaml"),
        catalog_text + f"""  - id: example_copy
    title: Example Copy
    domain: Foundations
    kind: core_library
    status: proved
    axioms: standard_only
    path: FormalChem.lean
    proof_path: {PROOF}
    verified_declarations:
      - module: {MODULE}
        declarations: [exampleProof]
""",
        "FormalChem.lean entry path bypass",
        "[audit] FormalChem.lean cannot be an entry path: example_copy",
    ))
    cases.append((
        Path("formalization.yaml"),
        catalog_text + f"""  - id: paper_dup
    title: Duplicate Decl Copy
    domain: Foundations
    kind: paper
    status: proved
    axioms: standard_only
    path: {STATEMENT}
    proof_path: {PROOF}
    verified_declarations:
      - module: {MODULE}
        declarations: [exampleProof]
""",
        "cross-entry duplicate verified declaration",
        "[audit] duplicate verified declaration across entries: paper_dup",
    ))
    cases.append((
        Path("scripts/audit.py"),
        "def check_audit(*args, **kwargs):\n"
        "    return {'example': {'record_id': 'SA-example-v1', 'verdict': 'needs_revision'}}\n",
        "active proved entry needs_revision",
        "[audit] active entry needs revision: example",
    ))
    cases.append((PROOF, "-- line\n" * 1501, "line limit", f"[audit] line limit: {PROOF}: 1501 > 1500"))
    for source, issue in [
        ("sorryAx", "sorryAx"), ("Lean.ofReduceBool", "Lean.ofReduceBool"),
        ("Lean . trustCompiler", "Lean.trustCompiler"), ("«sorryAx»", "sorryAx"),
        ("_root_.«Lean».«ofReduceBool»", "Lean.ofReduceBool"), ("decide +native", "decide +native"),
        ("-- CAT-THERMO-001", "process marker"), ("/- stage2_catalog_fix -/", "process marker"),
        ("-- KT2", "process marker"),
    ]:
        cases.append((PROOF, proof + source + "\n", source, f"[{issue}] {PROOF}:3"))
    for path, contents, case, diagnostic in cases:
        target = root / path
        original = target.read_bytes()
        target.write_text(contents)
        expect(root, env, CHECK, case, diagnostic, reject=True)
        target.write_bytes(original)

    new = Path("Conjectures/Example.lean")
    (root / new).write_bytes((root / STATEMENT).read_bytes())
    expect(root, env, CHECK, "unregistered statement",
           f"[statement-hash] {new}: expected <unregistered>, actual {digest}", reject=True)
    (root / new).unlink()
    statement = (root / STATEMENT).read_bytes()
    (root / STATEMENT).unlink()
    expect(root, env, CHECK, "missing statement",
           f"[statement-hash] {STATEMENT}: expected {digest}, actual <missing>", reject=True)
    (root / STATEMENT).write_bytes(statement)


def check_parsers():
    header = """/- /- import FormalChem.Hidden -/
import Chemlib.Hidden
-/
module
public import FormalChem.A /- comment -/ import Chemlib.B -- import FormalChem.Hidden
-- import FormalChem.Hidden
import Chemlib.C
namespace FormalChem.Phantom
"""
    if list(internal_imports(header)) != ["FormalChem/A.lean", "Chemlib/B.lean", "Chemlib/C.lean"]:
        raise ValueError("incorrect import closure edges")
    for source in ("import\nFormalChem.A", "import /-\ncomment\n-/ FormalChem.A",
                   "import FormalChem.A\nnamespace FormalChem.B"):
        if list(internal_imports(source)) != ["FormalChem/A.lean"]:
            raise ValueError(f"incorrect import edges: {source}")
    accepted = ("M", "M ⊤ ⊥", "Nonempty (M ℝ)", "∃ (m : M ⊤) (x : Nat), True",
                "∃ x, Nonempty (M x)", "True ∧ Nonempty M", "∀ x : ℝ, 0 < x → Nonempty (M x)",
                "∀ (x : Real) (y : Nat), 0 < x → Nonempty (M x y)", "∀ x : ℤ, Nonempty M")
    rejected = ("False → Nonempty M", "Nonempty M → Nonempty M", "∀ h : False, Nonempty M",
                "∀ h : Nonempty M, Nonempty M", "Nonempty (Option M)", "∀ x : ℝ, False → Nonempty M")
    for value in accepted + rejected:
        if witness_result(result_type(value + " := by trivial", 0), {"M"}) != (value in accepted):
            raise ValueError(f"incorrect witness result: {value}")
    print("PASS import and witness parsers", flush=True)


def check_superseded_vote():
    entry = {"status": "proved", "path": str(PROOF),
             "verified_declarations": [{"module": MODULE, "declarations": ["exampleProof"]}]}
    first = {"record_id": "SA-example-v1", "entry_id": "example", "module": str(PROOF),
             "audit_kind": "catalog_entry", "audited_commit": "a" * 40,
             "audited_declarations": ["exampleProof"], "audited_declarations_count": 1,
             "watched_files": [str(PROOF), "lake-manifest.json", "lean-toolchain"],
             "auditors": {"gpt": "verified_faithful", "claude": "invalid"},
             "verdict": "verified_faithful"}
    second = dict(first, record_id="SA-example-v2", supersedes=first["record_id"],
                  auditors={"gpt": "verified_faithful", "claude": "verified_faithful"})
    try:
        check_tail([json.dumps(first), json.dumps(second)], {}, lambda _: (entry, "import Init\n"))
    except ValueError as error:
        if str(error) != "invalid auditor vote: SA-example-v1":
            raise
    else:
        raise ValueError("accepted an invalid superseded vote")
    print("PASS invalid superseded audit vote", flush=True)

    # Use the real tail offset (1-based block numbers 795..846 are legacy; 847+
    # must each carry schema v2 evidence, even after supersession).
    legacy = []
    for version in range(1, audit.V051_HISTORY_LEN - audit.RESEARCH_HISTORY_LEN):
        row = dict(second, record_id=f"SA-example-v{version}",
                   supersedes=legacy[-1]["record_id"] if legacy else None)
        legacy.append(row)
    current = dict(second, record_id=f"SA-example-v{len(legacy) + 1}",
                   supersedes=legacy[-1]["record_id"], verdict="verified_with_caveats",
                   auditors={"gpt": "verified_faithful", "claude": "verified_with_caveats"},
                   caveats=["Synthetic test caveat describing an explicit idealization boundary."],
                   provenance={"independent_of_author": True,
                               "review_commit": first["audited_commit"]})
    successor = dict(current, record_id=f"SA-example-v{len(legacy) + 2}", supersedes=current["record_id"])

    def replay(tail):
        check_tail(map(json.dumps, legacy + tail), {}, lambda _: (entry, "import Init\n"))

    replay([current, successor])
    for field, issue in (("caveats", "missing caveats field"), ("provenance", "invalid provenance")):
        bad = current.copy()
        del bad[field]
        for suffix in ([], [successor]):
            try:
                replay([bad, *suffix])
            except ValueError as error:
                if str(error) != f"{issue}: {current['record_id']}":
                    raise
            else:
                raise ValueError(f"accepted missing {field}")
            print(f"PASS missing {field} ({'superseded' if suffix else 'active'})", flush=True)
    # Reject verified_faithful missing caveats field, and needs_revision with malformed caveats.
    faithful_missing = dict(current, verdict="verified_faithful",
                            auditors={"gpt": "verified_faithful", "claude": "verified_faithful"})
    del faithful_missing["caveats"]
    for bad, label, expected_msg in (
        (faithful_missing, "faithful missing caveats field", f"missing caveats field: {current['record_id']}"),
        (dict(current, verdict="needs_revision",
              auditors={"gpt": "verified_faithful", "claude": "needs_revision"},
              caveats="not-a-list"),
         "needs_revision non-list caveats", f"missing or invalid caveats: {current['record_id']}"),
    ):
        try:
            replay([bad])
        except ValueError as error:
            if str(error) != expected_msg:
                raise
        else:
            raise ValueError(f"accepted {label}")
        print(f"PASS {label}", flush=True)
    # Reject invalid manifest fields and competing lakefile.lean.
    manifest_data = json.loads((ROOT / audit.MANIFEST).read_bytes())
    bad_subdir = json.loads(json.dumps(manifest_data))
    for pkg in bad_subdir["packages"]:
        if pkg["name"] == "chemlib":
            pkg["subDir"] = "evil"
    try:
        audit.upstream_package(json.dumps(bad_subdir).encode())
    except ValueError as error:
        if str(error) != "invalid chemlib dependency":
            raise
    else:
        raise ValueError("accepted chemlib manifest subDir override")
    print("PASS reject chemlib manifest subDir override", flush=True)
    with tempfile.TemporaryDirectory() as dep_dir:
        dep_root = Path(dep_dir)
        (dep_root / "lakefile.lean").write_text("-- shadows lakefile.toml\n")
        (dep_root / "lakefile.toml").write_text('name = "formalchem"\n')
        try:
            audit.current_dependency(dep_root, dep_root)
        except ValueError as error:
            if str(error) != "competing lakefile.lean shadows lakefile.toml":
                raise
        else:
            raise ValueError("accepted competing lakefile.lean")
        (dep_root / "lakefile.lean").unlink()
        (dep_root / ".lake").mkdir()
        (dep_root / ".lake/package-overrides.json").write_text(
            json.dumps({"packages": [{"name": "chemlib", "type": "path", "dir": "../chemlib"}]})
        )
        try:
            audit.current_dependency(dep_root, dep_root)
        except ValueError as error:
            if str(error) != "package-overrides.json is forbidden during audit":
                raise
        else:
            raise ValueError("accepted .lake/package-overrides.json override")
        (dep_root / ".lake/package-overrides.json").unlink()
        with patch.dict(os.environ, {"LAKE_PKG_URL_MAP": json.dumps({"chemlib": "https://example.invalid"})}):
            try:
                audit.current_dependency(dep_root, dep_root)
            except ValueError as error:
                if str(error) != "LAKE_PKG_URL_MAP override is forbidden during audit":
                    raise
            else:
                raise ValueError("accepted LAKE_PKG_URL_MAP override")
    print("PASS reject competing lakefile.lean, package-overrides.json, and LAKE_PKG_URL_MAP", flush=True)
    # Reject non-descendant of V051_BASE in check_audit.
    entries_real = audit.inventory((ROOT / "formalization.yaml").read_bytes())
    with patch.object(audit, "is_ancestor", return_value=False):
        try:
            audit.check_audit(ROOT, entries_real, kernel=False)
        except ValueError as error:
            if str(error) != "audit history does not descend from v0.5.1":
                raise
        else:
            raise ValueError("accepted audit history not descending from v0.5.1")
    print("PASS reject audit history not descending from v0.5.1", flush=True)


def check_release_chain(lineage):
    releases = lineage["chemlib_releases"]
    with patch.object(audit, "CHEMLIB_RELEASES_HEAD", "0" * 64), rejected("invalid chemlib releases head"):
        audit.check_lineage(ROOT)
    for field, value in (("tag_sha", "0" * 40), ("frozen_blocks", 1022), ("promoted_entries", [])):
        changed = [dict(releases[0], **{field: value}), *releases[1:]]
        with rejected("invalid v0.16.0 chain_sha256"):
            audit.validate_releases(changed)
    for i in (0, 1):
        changed = [dict(entry) for entry in releases]
        changed[i]["tag_sha"] = "0" * 40
        previous = None
        for entry in changed:
            previous = entry["chain_sha256"] = audit.release_digest(entry, previous)
        with patch.object(audit, "CHEMLIB_RELEASES_HEAD", previous), rejected(
                f"changed chemlib release prefix: {changed[i]['tag']}"):
            audit.validate_releases(changed)
    original = Path.read_bytes
    changed = json.loads(json.dumps(lineage))
    changed["repositories"]["chemlib"]["pinned_tag"] = releases[0]["tag"]

    def modified(file):
        return json.dumps(changed).encode() if file == ROOT / "catalog/lineage.yaml" else original(file)

    with patch.object(Path, "read_bytes", modified), rejected("lineage mismatch: lineage.repositories.chemlib.pinned_tag"):
        audit.check_lineage(ROOT)


def check_author_sources():
    for family, aliases in {"openai": ("GPT-5", "openai", "Codex"), "google": ("Gemini", "google"),
                            **{name: (name,) for name in ("claude", "deepseek", "kimi", "qwen", "llama", "grok")}}.items():
        if any(audit.auditor_family(alias) != family for alias in aliases):
            raise ValueError(f"incorrect family normalization: {family}")
    row = {"record_id": "example", "auditors": {"GPT-5": None, "gemini": None}}
    for source in ({"author_kind": "human"}, {"generating_model_family": "claude"},
                   {"generating_model_families": ["Kimi", "Qwen3"]}):
        audit.check_author_provenance(dict(row, provenance=source))
    for source, error in (
        ({}, "expected one author source: example"),
        ({"author_kind": "human", "generating_model_family": "kimi"}, "expected one author source: example"),
        ({"generating_model_family": "kimi", "generating_model_families": ["qwen"]}, "expected one author source: example"),
        ({"author_kind": "other"}, "invalid author kind: example"),
        ({"generating_model_family": "gptfake"}, "unknown auditor family: gptfake"),
        ({"generating_model_families": []}, "invalid author families: example"),
        ({"generating_model_families": ["GPT", "codex"]}, "duplicate author family: example"),
        ({"generating_model_family": "codex"}, "author and auditor families overlap: example"),
        ({"generating_model_families": ["kimi", "Google"]}, "author and auditor families overlap: example"),
    ):
        with rejected(error):
            audit.check_author_provenance(dict(row, provenance=source))
    with rejected("expected distinct auditor families: example"):
        audit.check_author_provenance(dict(row, auditors={"GPT": None, "codex": None},
                                           provenance={"author_kind": "human"}))


def check_lineage_and_export(env, staged):
    lineage = audit.check_lineage(ROOT)
    check_release_chain(lineage)
    releases = lineage["chemlib_releases"]
    print("PASS repository lineage", flush=True)
    original = Path.read_bytes
    for field, value in (("v051_frozen_blocks", audit.V051_HISTORY_LEN + 1), ("v05_base_commit", "0" * 40)):
        changed = dict(lineage, anchors={**lineage["anchors"], field: value})

        def modified(file):
            if file == ROOT / "catalog/lineage.yaml":
                return json.dumps(changed).encode()
            return original(file)

        with patch.object(Path, "read_bytes", modified):
            try:
                audit.check_lineage(ROOT)
            except ValueError as error:
                if str(error) != f"lineage mismatch: lineage.anchors.{field}":
                    raise
            else:
                raise ValueError(f"accepted changed lineage anchor: {field}")
        print(f"PASS reject changed lineage anchor: {field}", flush=True)

    command = [sys.executable, "-B", "scripts/export_corpus.py"]
    expect(ROOT, env, [*command, "--out", "scripts"], "reject in-repository corpus",
           "[corpus] --out must be outside the repository", reject=True)
    expected = "Corpus: 362 entries / 7431 declarations / v2=152"
    entries = audit.inventory((ROOT / "formalization.yaml").read_bytes())
    if staged is not None:
        expect(ROOT, env, [*command, "--check-only"], "reject incomplete corpus",
               f"[corpus] missing {releases[-1]['record_id']}", reject=True)
        audit.check_audit(ROOT, entries, kernel=False, offline=True)
    else:
        expect(ROOT, env, [*command, "--check-only"], "offline corpus", expected, reject=False)

    # Exercise the migration-only state even after the reviews have been published.
    def check_missing_reviews(first_block, omitted, expected_pending):
        omitted = omitted & entries.keys()

        def without_reviews(blocks, *args, **kwargs):
            # Keep frozen promotion histories and omit later successors of active entries too.
            if kwargs.get("first_block", 0) >= first_block:
                blocks = [raw for raw in blocks if yaml.safe_load(raw).get("entry_id") not in omitted]
            return check_tail(blocks, *args, **kwargs)

        output = io.StringIO()
        with patch.object(audit, "check_tail", without_reviews), redirect_stdout(output):
            audit.check_audit(ROOT, entries, kernel=False, pre_audit=True, offline=True)
            version = {
                audit.CHEMLIB_V0130_FROZEN_BLOCKS + 2: "v0.13.0",
                audit.CHEMLIB_V0140_FROZEN_BLOCKS + 2: "v0.14.0",
                audit.CHEMLIB_V0150_FROZEN_BLOCKS + 2: "v0.15.0",
                **{r["frozen_blocks"] + 2: r["tag"] for r in releases},
            }.get(first_block)
            if version:
                errors = {f"missing post-{version} audit: {key}" for key in omitted}
                try:
                    audit.check_audit(ROOT, entries, kernel=False, offline=True)
                except audit.Stale as error:
                    if str(error) not in errors:
                        raise
                else:
                    raise ValueError(f"accepted missing {version} reviews")
        pending = {line.strip() for line in output.getvalue().splitlines() if line.startswith("  ")}
        if pending != expected_pending:
            raise ValueError(f"unexpected pending reviews: {sorted(pending ^ expected_pending)}")
        print(f"PASS missing reviews from block {first_block} ({len(pending)} pending)", flush=True)

    baseline = staged or set()
    check_missing_reviews(audit.CHEMLIB_V0110_FROZEN_BLOCKS + 2, V0110_AFFECTED,
                          (V0110_AFFECTED & entries.keys()) | baseline)
    check_missing_reviews(audit.CHEMLIB_V0120_FROZEN_BLOCKS + 2, V0120_AFFECTED,
                          (V0120_AFFECTED & entries.keys()) | baseline)
    check_missing_reviews(audit.CHEMLIB_V0130_FROZEN_BLOCKS + 2, V0130_AFFECTED,
                          (V0130_AFFECTED & entries.keys()) | baseline)
    check_missing_reviews(audit.CHEMLIB_V0140_FROZEN_BLOCKS + 2, V0140_AFFECTED,
                          (V0140_AFFECTED & entries.keys()) | baseline)
    check_missing_reviews(audit.CHEMLIB_V0150_FROZEN_BLOCKS + 2, V0150_AFFECTED,
                          (V0150_AFFECTED & entries.keys()) | baseline)
    for i, release in enumerate(releases):
        if i == len(releases) - 1 and staged is not None:
            break
        _, affected, _ = audit.release_snapshot(ROOT, ROOT / ".lake/packages/chemlib", releases, i)
        if affected & entries.keys():
            check_missing_reviews(release["frozen_blocks"] + 2, affected, (affected & entries.keys()) | baseline)
    return baseline or None


def check_chemlib_upgrade():
    index = audit.CHEMLIB_V051_HISTORY_LEN
    blocks = audit.BLOCK.findall((ROOT / audit.REGISTRY).read_bytes())
    record = yaml.load(blocks[index], Loader=audit.Loader)
    before = audit.blob(ROOT, audit.CHEMLIB_V051_BASE, audit.MANIFEST)
    after = audit.blob(ROOT, record["migration_commit"], audit.MANIFEST)
    for field in ("mathlib", "inherited"):
        manifest = json.loads(after)
        if field == "mathlib":
            next(p for p in manifest["packages"] if p["name"] == "mathlib")["rev"] = "0" * 40
        else:
            next(p for p in manifest["packages"] if p["name"] == "chemlib")["inherited"] = 0
        try:
            audit.check_chemlib_bump_manifest(
                before, json.dumps(manifest).encode(), audit.upstream_rev(before), "v0.5.0",
                audit.CHEMLIB_V051_TO_COMMIT, audit.CHEMLIB_V051_TO_REV)
        except ValueError as error:
            if str(error) != "invalid chemlib upgrade manifest delta":
                raise
        else:
            raise ValueError(f"accepted changed manifest field: {field}")
        print(f"PASS reject changed chemlib upgrade manifest: {field}", flush=True)

    entries = audit.inventory((ROOT / "formalization.yaml").read_bytes())
    original = Path.read_bytes
    first_up_file = next(iter(record["changed_watched_upstream_files"]))
    first_up_hash = record["changed_watched_upstream_files"][first_up_file]["after_sha256"]
    dropped_map = dict(record, changed_watched_upstream_files={
        k: v for k, v in record["changed_watched_upstream_files"].items() if k != first_up_file
    })
    for replacement, diagnostic in (
        (b"", "missing SA-MIGRATION-CHEMLIB-v051"),
        (blocks[index].replace(record["statement_fingerprints_sha256"].encode(), b"a" * 64),
         "unbound chemlib upgrade statement_fingerprints_sha256"),
        (blocks[index].replace(first_up_hash.encode(), b"b" * 64),
         f"unbound changed upstream file: {first_up_file}"),
        (yaml.safe_dump(dropped_map, sort_keys=False).encode(),
         "changed_watched_upstream_files set mismatch"),
    ):
        # Change both registries in memory, so bilingual parity still holds.
        def modified(file):
            data = original(file)
            if file not in (ROOT / audit.REGISTRY, ROOT / audit.MIRROR):
                return data
            if not replacement:
                return data[:list(audit.BLOCK.finditer(data))[index].start()]
            return data.replace(blocks[index], replacement, 1)

        with patch.object(Path, "read_bytes", modified):
            try:
                audit.check_audit(ROOT, entries, kernel=False)
            except ValueError as error:
                if str(error) != diagnostic:
                    raise
            else:
                raise ValueError(f"accepted tampered upgrade: {diagnostic}")
        print(f"PASS reject {diagnostic}", flush=True)

    # Reject Lean source or lean-toolchain edits during the chemlib upgrade commit.
    real_changed = audit.changed
    for bad_path in ("lean-toolchain", "FormalChem/Thermodynamics/Thermochemistry.lean"):
        def fake_changed(repo, start, end):
            if repo == ROOT and start == audit.CHEMLIB_V051_BASE and end == record["migration_commit"]:
                return real_changed(repo, start, end) | {bad_path}
            return real_changed(repo, start, end)

        with patch.object(audit, "changed", fake_changed):
            try:
                audit.check_chemlib_upgrade(
                    ROOT, ROOT / ".lake/packages/chemlib",
                    audit.git(ROOT, "rev-parse", "HEAD").decode().strip(),
                    blocks, audit.upstream_rev(before), offline=True)
            except ValueError as error:
                if str(error) != "changed Lean source or toolchain during chemlib upgrade":
                    raise
            else:
                raise ValueError(f"accepted {bad_path} change during chemlib upgrade")
        print(f"PASS reject chemlib upgrade edit to {bad_path}", flush=True)

    # Reject duplicate migration block at block #879 with clean ValueError (not KeyError),
    # and verify post-upgrade block #879 enforces schema v2 provenance.
    try:
        check_tail([blocks[index]], {}, lambda _: (None, ""),
                   first_block=audit.CHEMLIB_V051_HISTORY_LEN + 2)
    except ValueError as error:
        if str(error) != f"expected catalog_entry at block {audit.CHEMLIB_V051_HISTORY_LEN + 2}":
            raise
    else:
        raise ValueError("accepted duplicate migration block at #879")
    print("PASS reject duplicate migration block at #879", flush=True)

    post_entry = {"status": "proved", "path": str(PROOF),
                  "verified_declarations": [{"module": MODULE, "declarations": ["exampleProof"]}]}
    post_row = {"record_id": "SA-postExample-v1", "entry_id": "postExample", "module": str(PROOF),
                "audit_kind": "catalog_entry", "audited_commit": "a" * 40,
                "audited_declarations": ["exampleProof"], "audited_declarations_count": 1,
                "watched_files": [str(PROOF), "lake-manifest.json", "lean-toolchain"],
                "auditors": {"gpt": "verified_faithful", "claude": "verified_faithful"},
                "verdict": "verified_faithful", "caveats": [],
                "provenance": {"independent_of_author": True, "review_commit": "a" * 40}}
    check_tail([json.dumps(post_row)], {}, lambda _: (post_entry, "import Init\n"),
               first_block=audit.CHEMLIB_V051_HISTORY_LEN + 2)
    with rejected("expected one author source: SA-postExample-v1"):
        check_tail([json.dumps(post_row)], {}, None, first_block=900, require_author=True)
    overlap = dict(post_row, provenance=dict(post_row["provenance"], generating_model_family="codex"))
    with rejected("author and auditor families overlap: SA-postExample-v1"):
        check_tail([json.dumps(overlap)], {}, None, first_block=900)
    no_prov = dict(post_row)
    del no_prov["provenance"]
    try:
        check_tail([json.dumps(no_prov)], {}, lambda _: (post_entry, "import Init\n"),
                   first_block=audit.CHEMLIB_V051_HISTORY_LEN + 2)
    except ValueError as error:
        if str(error) != "invalid provenance: SA-postExample-v1":
            raise
    else:
        raise ValueError("accepted post-upgrade block #879 without provenance")
    print("PASS post-upgrade block #879 schema v2 replay", flush=True)


def check_chemlib_v060(staged_pending=None):
    upstream = ROOT / ".lake/packages/chemlib"
    head = audit.git(ROOT, "rev-parse", "HEAD").decode().strip()
    frozen = audit.blob(ROOT, audit.CHEMLIB_V060_BASE, audit.REGISTRY)
    blocks = audit.BLOCK.findall(frozen)
    record, _, _ = audit.chemlib_v060_snapshot(ROOT, upstream)
    encoded = yaml.safe_dump(record, sort_keys=False).encode()
    watched = record["changed_watched_upstream_files"].copy()
    del watched["Chemlib/Thermodynamics/ChemicalPotential.lean"]
    for field, value in (
        ("changed_watched_upstream_files", watched),
        ("changed_local_files", {}),
        ("changed_fingerprint_declarations", record["changed_fingerprint_declarations"][1:]),
        ("statement_fingerprints_after_sha256", "0" * 64),
    ):
        replacement = yaml.safe_dump({**record, field: value}).encode()
        try:
            audit.check_chemlib_v060(ROOT, upstream, head, blocks + [replacement], offline=True)
        except ValueError as error:
            if str(error) != f"unbound v0.6.0 {field}":
                raise
        else:
            raise ValueError(f"accepted tampered v0.6.0 {field}")
        print(f"PASS reject tampered v0.6.0 {field}", flush=True)

    try:
        check_tail([encoded], {}, lambda _: (None, ""), first_block=audit.CHEMLIB_V060_HISTORY_LEN + 2)
    except ValueError as error:
        if str(error) != "expected catalog_entry at block 880":
            raise
    else:
        raise ValueError("accepted duplicate v0.6.0 migration")
    print("PASS reject duplicate migration block at #880", flush=True)

    expected = {
        "M4-W12-CorrosionMixedPotential", "M4-W12-OverpotentialDecomposition", "M5-W19-NernstPlanck",
        "M5-W20-FugacityModel", "M5-W22-DonnanEquilibrium", "M5-W22-GasParticlePartitioning",
        "M5-W24-MembraneSeparation", "M5-W26-LimitingCurrent", "M5-W28-Bioaccumulation",
        "M5-W38-MicroMacroBridges", "M5-W39-MultiPointFalsification",
    }
    entries = audit.inventory((ROOT / "formalization.yaml").read_bytes())

    # Promoted entries cannot be pending, even in pre-audit mode.
    for promoted, diagnostic in (
        ("M5-W19-NernstPlanck", "stale catalog: M5-W19-NernstPlanck"),
        ("M5-W26-LimitingCurrent", "missing post-v0.6.0 audit: M5-W26-LimitingCurrent"),
    ):
        def without_promoted(blocks, *args, **kwargs):
            if kwargs.get("first_block", 0) >= audit.CHEMLIB_V060_HISTORY_LEN + 2:
                blocks = [raw for raw in blocks if yaml.safe_load(raw).get("entry_id") != promoted]
            return check_tail(blocks, *args, **kwargs)

        with patch.object(audit, "check_tail", without_promoted), rejected(diagnostic, audit.Stale):
            audit.check_audit(ROOT, entries, kernel=False, pre_audit=True, offline=True)
        expected.remove(promoted)

    # LimitingCurrent kept its declaration set across v0.6.0. Inject catalog drift separately.
    frozen_entry = audit.inventory(audit.blob(ROOT, audit.CHEMLIB_V0140_BASE, "formalization.yaml"))[
        "M5-W26-LimitingCurrent"]
    names = {n for group in frozen_entry["verified_declarations"] for n in group["declarations"]}
    with rejected("stale catalog: M5-W26-LimitingCurrent", audit.Stale):
        audit.check_entry(frozen_entry, frozen_entry["path"], names - {min(names)})

    # Omit later successors too, to avoid a version gap.
    def without_reviews(blocks, *args, **kwargs):
        if kwargs.get("first_block", 0) >= audit.CHEMLIB_V060_HISTORY_LEN + 2:
            blocks = [raw for raw in blocks if yaml.safe_load(raw).get("entry_id") not in expected]
        return check_tail(blocks, *args, **kwargs)

    with patch.object(audit, "check_tail", without_reviews):
        output = io.StringIO()
        with redirect_stdout(output):
            audit.check_audit(ROOT, entries, kernel=False, pre_audit=True, offline=True)
        pending = {line.strip() for line in output.getvalue().splitlines() if line.startswith("  ")}
        baseline = staged_pending or set()
        if pending != expected | baseline:
            raise ValueError(f"unexpected v0.6.0 pending difference: {sorted(pending ^ (expected | baseline))}")
        if baseline:
            print(f"PASS missing v0.6.0 reviews add {len(expected - baseline)} pending", flush=True)
            return
        try:
            audit.check_audit(ROOT, entries, kernel=False, offline=True)
        except audit.Stale as error:
            if str(error) not in {f"missing post-v0.6.0 audit: {key}" for key in expected}:
                raise
        else:
            raise ValueError("accepted missing v0.6.0 reviews")
    print(f"PASS reject missing v0.6.0 reviews ({len(expected)} pending)", flush=True)


def check_chemlib_v070():
    upstream = ROOT / ".lake/packages/chemlib"
    head = audit.git(ROOT, "rev-parse", "HEAD").decode().strip()
    frozen = audit.blob(ROOT, audit.CHEMLIB_V070_BASE, audit.REGISTRY)
    blocks = audit.BLOCK.findall(frozen)
    record, _, _ = audit.chemlib_v070_snapshot(ROOT, upstream)
    encoded = yaml.safe_dump(record, sort_keys=False).encode()
    watched = record["changed_watched_upstream_files"].copy()
    del watched["Chemlib/Meta/Attributes.lean"]
    for field, value in (
        ("changed_watched_upstream_files", watched),
        ("statement_fingerprints_after_sha256", "0" * 64),
        ("upstream_to_commit", audit.CHEMLIB_V060_TO_COMMIT),
        ("manifest_after_sha256", "0" * 64),
    ):
        replacement = yaml.safe_dump({**record, field: value}).encode()
        try:
            audit.check_chemlib_v070(ROOT, upstream, head, blocks + [replacement], offline=True)
        except ValueError as error:
            if str(error) != f"unbound v0.7.0 {field}":
                raise
        else:
            raise ValueError(f"accepted tampered v0.7.0 {field}")
        print(f"PASS reject tampered v0.7.0 {field}", flush=True)

    try:
        check_tail([encoded], {}, lambda _: (None, ""), first_block=audit.CHEMLIB_V070_HISTORY_LEN + 2)
    except ValueError as error:
        if str(error) != "expected catalog_entry at block 906":
            raise
    else:
        raise ValueError("accepted duplicate v0.7.0 migration")
    print("PASS reject duplicate migration block at #906", flush=True)


def check_chemlib_v080():
    upstream = ROOT / ".lake/packages/chemlib"
    head = audit.git(ROOT, "rev-parse", "HEAD").decode().strip()
    frozen = audit.blob(ROOT, audit.CHEMLIB_V080_BASE, audit.REGISTRY)
    blocks = audit.BLOCK.findall(frozen)
    record, _, _ = audit.chemlib_v080_snapshot(ROOT, upstream)
    encoded = yaml.safe_dump(record, sort_keys=False).encode()
    try:
        audit.check_chemlib_v080(ROOT, upstream, head, blocks, offline=True)
    except ValueError as error:
        if str(error) != "missing SA-MIGRATION-CHEMLIB-v080":
            raise
    else:
        raise ValueError("accepted missing v0.8.0 migration")
    print("PASS reject missing v0.8.0 migration", flush=True)
    watched = record["changed_watched_upstream_files"].copy()
    del watched["Chemlib/Foundations/Units.lean"]
    for field, value in (
        ("changed_watched_upstream_files", watched),
        ("statement_fingerprints_after_sha256", "0" * 64),
        ("upstream_to_commit", audit.CHEMLIB_V070_TO_COMMIT),
        ("manifest_after_sha256", "0" * 64),
    ):
        replacement = yaml.safe_dump({**record, field: value}).encode()
        try:
            audit.check_chemlib_v080(ROOT, upstream, head, blocks + [replacement], offline=True)
        except ValueError as error:
            if str(error) != f"unbound v0.8.0 {field}":
                raise
        else:
            raise ValueError(f"accepted tampered v0.8.0 {field}")
        print(f"PASS reject tampered v0.8.0 {field}", flush=True)

    try:
        check_tail([encoded], {}, lambda _: (None, ""), first_block=audit.CHEMLIB_V080_HISTORY_LEN + 2)
    except ValueError as error:
        if str(error) != "expected catalog_entry at block 914":
            raise
    else:
        raise ValueError("accepted duplicate v0.8.0 migration")
    print("PASS reject duplicate migration block at #914", flush=True)
    return encoded


@contextmanager
def rejected(message, error_type=ValueError):
    try:
        yield
    except error_type as error:
        if str(error) != message:
            raise
    else:
        raise ValueError(f"expected rejection: {message}")
    print(f"PASS reject {message}", flush=True)


def check_pde_lineage():
    lineage = audit.check_lineage(ROOT)
    repos = lineage["repositories"]
    toolchain = repos["formalchem"]["toolchain"] + "-probe"
    repos["formalchem"]["toolchain"] = toolchain
    original = Path.read_bytes

    def modified(file):
        if file == ROOT / "catalog/lineage.yaml":
            return json.dumps(lineage).encode()
        return original(file)

    with patch.object(Path, "read_bytes", modified), patch.object(Path, "read_text", return_value=toolchain):
        audit.check_lineage(ROOT)
        print("PASS independent PDE pins", flush=True)
        for field in ("toolchain", "mathlib_rev"):
            previous = repos["pde"][field]
            repos["pde"][field] += "-probe"
            with rejected(f"lineage mismatch: lineage.repositories.pde.{field}"):
                audit.check_lineage(ROOT)
            repos["pde"][field] = previous


def check_toolchain_migrations():
    # Use an actual single-parent pair for ancestry and isolate the synthetic Git blobs/diff.
    source, target = audit.CHEMLIB_V090_BASE, audit.CHEMLIB_V090_COMMIT
    watched = str(PROOF)
    lock = str(FINGERPRINT_LOCK)

    def digest(data):
        return hashlib.sha256(data).hexdigest()

    def replay(fault=None):
        row = {"record_id": "SA-MIGRATION-TOOLCHAIN-v1", "audit_kind": "migration",
               "migration_type": "toolchain", "source_commit": source, "migration_commit": target,
               "changed_files": {}, "changed_fingerprint_declarations": [MODULE]}
        trees = {}
        for rev, side, direction in ((source, "before", "from"), (target, "after", "to")):
            after = rev == target
            upgrade = after and fault != "empty"
            tag, pin = ("v4.37.0", "b" * 40) if upgrade else ("v4.36.0", "a" * 40)
            chain = "leanprover/lean4:" + tag
            packages = [{"name": "mathlib", "rev": pin, "inputRev": tag}]
            if after and fault == "manifest":
                packages.append({"name": "unexpected"})
            name = "other" if after and fault == "lakefile" else "formalchem"
            lake = f'name = "{name}"\nversion = "1"\n[[require]]\nname = "mathlib"\nrev = "{tag}"'
            tree = trees[rev] = {
                "lean-toolchain": chain.encode(), "lakefile.toml": lake.encode(),
                audit.MANIFEST: json.dumps({"packages": packages}).encode(),
                lock: json.dumps({"fingerprints": {MODULE: digest(side.encode())}}).encode(),
                watched: b"modified" if after and fault == "watch" else b"original",
            }
            row[f"toolchain_{side}"] = chain
            row[f"mathlib_{direction}_input_rev"] = tag
            row[f"mathlib_{direction}_commit"] = pin
            for field, path in (("toolchain", "lean-toolchain"), ("lakefile", "lakefile.toml"),
                                ("manifest", audit.MANIFEST), ("statement_fingerprints", lock)):
                row[f"{field}_{side}_sha256"] = digest(tree[path])
        delta = {p for p in trees[source] if trees[source][p] != trees[target][p]}
        for path in delta - audit.CURRENT_CONFIG:
            row["changed_files"][path] = {"before_sha256": digest(trees[source][path]),
                                          "after_sha256": digest(trees[target][path])}
        if fault == "fingerprints":
            row["changed_fingerprint_declarations"] = []
        if fault == "files":
            row["changed_files"].clear()

        original_git = audit.git

        def git(repo, command, *args):
            if command == "diff":
                return b"".join(p.encode() + b"\0" for p in delta)
            if command == "ls-tree":
                return b"100644 blob"
            return original_git(repo, command, *args)

        def blob(repo, rev, path):
            return trees[rev][str(path)]

        with patch.object(audit, "git", git), patch.object(audit, "blob", blob):
            validated = audit.validate_toolchain_migrations([row], source, ROOT, head=target)
            previous = {"existing": {"record_id": "SA-existing-v1"}}
            rows = check_tail([yaml.safe_dump(row)], previous, None, first_block=1,
                              toolchain_migrations={0: validated[0]})
            if rows != previous:
                raise ValueError("toolchain migration changed predecessors")
            audit.check_toolchain_watch(watched, validated)

    replay()
    print("PASS toolchain migration replay", flush=True)
    for fault, message in (("manifest", "unauthorized manifest change"),
                           ("lakefile", "unauthorized lakefile change"), ("empty", "empty migration"),
                           ("files", "incomplete changed_files"),
                           ("fingerprints", "invalid changed_fingerprint_declarations")):
        with rejected(message):
            replay(fault)
    with rejected(f"stale watched file: {watched}", audit.Stale):
        replay("watch")


V090_AFFECTED = {"M5-W26-RouseDynamics", "M5-W27-RubberElasticity", "M5-W29-FloryExponent",
                 "M5-W33-FloryRehnerSwelling", "M5-W33-ReptationDynamics", "M5-W33-ZimmDynamics"}


def check_chemlib_v090():
    upstream = ROOT / ".lake/packages/chemlib"
    head = audit.git(ROOT, "rev-parse", "HEAD").decode().strip()
    blocks = audit.BLOCK.findall(audit.blob(ROOT, audit.CHEMLIB_V090_BASE, audit.REGISTRY))
    record, affected, watches, promoted = audit.chemlib_v090_snapshot(ROOT, upstream)
    key = "M5-W19-GaussianChainSpring"
    entry = record["promoted_entries"][key]
    names = entry["removed_declarations"]
    if (promoted != {key} or len(names) != 18 or affected != V090_AFFECTED
            or record["changed_local_files"][entry["from_module"]]["after_sha256"] is not None):
        raise ValueError("unexpected v0.9.0 promotions or affected entries")
    encoded = yaml.safe_dump(record, sort_keys=False).encode()
    result = audit.check_chemlib_v090(ROOT, upstream, head, blocks + [encoded], offline=True)
    if result != (set(record["changed_watched_upstream_files"]), affected, watches, promoted):
        raise ValueError("incorrect v0.9.0 migration replay")
    print("PASS v0.9.0 promotion (18 declarations, six affected entries)", flush=True)
    for forged in ({key: dict(entry, removed_declarations=names[:-1])}, {key: entry, "bogus": entry}):
        block = yaml.safe_dump(dict(record, promoted_entries=forged)).encode()
        with rejected("unbound v0.9.0 promoted_entries"):
            audit.check_chemlib_v090(ROOT, upstream, head, blocks + [block], offline=True)


V0110_AFFECTED = {"M5-W38-HammettMicroscopic", "M5-W38-MicroMacroBridges", "M5-W39-DimensionalChains"}


def check_chemlib_v0110():
    upstream = ROOT / ".lake/packages/chemlib"
    head = audit.git(ROOT, "rev-parse", "HEAD").decode().strip()
    blocks = audit.BLOCK.findall(audit.blob(ROOT, audit.CHEMLIB_V0110_BASE, audit.REGISTRY))
    with rejected(f"missing {audit.CHEMLIB_V0110_RECORD}"):
        audit.check_chemlib_v0110(ROOT, upstream, head, blocks, offline=True)
    record, affected, watches = audit.chemlib_v0110_snapshot(ROOT, upstream)
    promoted = record["promoted_entries"]
    counts = {key: len(entry["removed_declarations"]) for key, entry in promoted.items()}
    remote = record["changed_watched_upstream_files"]
    if (counts != {"M2-KineticsBridge": 7, "M2-ThermoBridge": 7, "M5-W38-UnitsBridge": 11}
            or affected != V0110_AFFECTED or len(remote) != 20
            or len(record["changed_fingerprint_declarations"]) != 1
            or any(record["changed_local_files"][entry["from_module"]]["after_sha256"] is not None
                   or remote[entry["to_module"]]["before_sha256"] is not None for entry in promoted.values())):
        raise ValueError("unexpected v0.11.0 promotions or affected entries")
    encoded = yaml.safe_dump(record, sort_keys=False).encode()
    result = audit.check_chemlib_v0110(ROOT, upstream, head, blocks + [encoded], offline=True)
    if result != (set(remote), affected, watches, set(promoted)):
        raise ValueError("incorrect v0.11.0 migration replay")
    print("PASS v0.11.0 promotions (25 declarations, three affected entries)", flush=True)
    entry = promoted["M2-KineticsBridge"]
    forged = dict(entry, removed_declarations=entry["removed_declarations"][:-1])
    for field, value in (
        ("promoted_entries", {**promoted, "M2-KineticsBridge": forged}),
        ("promoted_entries", {k: v for k, v in promoted.items() if k != "M2-ThermoBridge"}),
        ("changed_watched_upstream_files", {p: v for p, v in remote.items() if p != "Chemlib/Meta/Tactics.lean"}),
        ("changed_fingerprint_declarations", []),
        ("upstream_to_tag_sha", audit.CHEMLIB_V0110_TO_COMMIT),
    ):
        block = yaml.safe_dump({**record, field: value}).encode()
        with rejected(f"unbound v0.11.0 {field}"):
            audit.check_chemlib_v0110(ROOT, upstream, head, blocks + [block], offline=True)
    return encoded


V0120_AFFECTED = {
    "M3-Stereochemistry", "M4-W14-ProchiralityAndStereotopicFaces", "M4-W14-SN2WaldenInversion",
    "M4-W15-GaussianIntegrals", "M4-W2-ConformationalAveraging", "M5-W23-EnsembleEquivalence",
    "M5-W23-FreeEnergyPerturbation", "M5-W24-JouleThomson", "M5-W24-MaxwellConstruction",
    "M5-W24-VirialExpansion", "M5-W27-LeChatelierBraun", "M5-W28-ChiralityCriterion",
    "M5-W29-ThirdLawNernst", "M5-W30-GlobalAttractor", "M5-W30-PoincareBendixson",
    "M5-W35-StereoisomerCounting", "M5-W36-CenterManifold", "M5-W37-GruneisenExpansion",
    "M5-W37-OscillatoryInstability", "M5-W38-HopfBifurcation",
}


def check_chemlib_v0120():
    upstream = ROOT / ".lake/packages/chemlib"
    head = audit.git(ROOT, "rev-parse", "HEAD").decode().strip()
    blocks = audit.BLOCK.findall(audit.blob(ROOT, audit.CHEMLIB_V0120_BASE, audit.REGISTRY))
    with rejected(f"missing {audit.CHEMLIB_V0120_RECORD}"):
        audit.check_chemlib_v0120(ROOT, upstream, head, blocks, offline=True)
    with rejected("changed pre-chemlib v0.12.0 audit history"):
        audit.check_chemlib_v0120(ROOT, upstream, head, blocks[:-1] + [b"{}"], offline=True)
    record, affected, watches = audit.chemlib_v0120_snapshot(ROOT, upstream)
    promoted = record["promoted_entries"]
    counts = {key: len(entry["removed_declarations"]) for key, entry in promoted.items()}
    local = record["changed_local_files"]
    remote = record["changed_watched_upstream_files"]
    if (counts != {"M5-W20-LaSalle": 18, "M5-W19-HeatCapacityRelations": 17, "M4-W9-VanDerWaals": 22}
            or affected != V0120_AFFECTED or len(local) != 17 or len(remote) != 10
            or any(local[entry["from_module"]]["after_sha256"] is not None
                   or remote[entry["to_module"]]["before_sha256"] is not None for entry in promoted.values())):
        raise ValueError(f"unexpected v0.12.0 promotions or affected entries: {sorted(affected ^ V0120_AFFECTED)}")
    encoded = yaml.safe_dump(record, sort_keys=False).encode()
    result = audit.check_chemlib_v0120(ROOT, upstream, head, blocks + [encoded], offline=True)
    if result != (set(remote), affected, watches, set(promoted)):
        raise ValueError("incorrect v0.12.0 migration replay")
    print("PASS v0.12.0 promotions (57 declarations, 20 affected entries)", flush=True)
    entry = promoted["M5-W20-LaSalle"]
    forged = dict(entry, removed_declarations=entry["removed_declarations"][:-1])
    for field, value in (
        ("promoted_entries", {**promoted, "M5-W20-LaSalle": forged}),
        ("promoted_entries", {k: v for k, v in promoted.items() if k != "M4-W9-VanDerWaals"}),
        ("changed_local_files", {p: v for p, v in local.items() if p != "FormalChem/Structure/Stereochemistry.lean"}),
        ("changed_watched_upstream_files", {p: v for p, v in remote.items() if p != "Chemlib/Thermodynamics/All.lean"}),
        ("changed_fingerprint_declarations", record["changed_fingerprint_declarations"] + ["unknown"]),
        ("upstream_to_tag_sha", audit.CHEMLIB_V0120_TO_COMMIT),
    ):
        block = yaml.safe_dump({**record, field: value}).encode()
        with rejected(f"unbound v0.12.0 {field}"):
            audit.check_chemlib_v0120(ROOT, upstream, head, blocks + [block], offline=True)
    return encoded


V0130_AFFECTED = {
    "M3-Stereochemistry", "M4-W14-ProchiralityAndStereotopicFaces", "M4-W14-SN2WaldenInversion",
    "M4-W18-MossbauerRecoilFreeFraction", "M5-W20-EinsteinSolid", "M5-W21-PlanckRadiation",
    "M5-W22-EntropyProduction", "M5-W23-FreeEnergyPerturbation", "M5-W25-CaratheodoryIntegrability",
    "M5-W26-LimitingCurrent", "M5-W27-DebyeModel", "M5-W28-ChiralityCriterion",
    "M5-W28-KuboLinearResponse", "M5-W28-LiquidJunction", "M5-W29-ChainBranching", "M5-W29-RRKMRate",
    "M5-W30-FokkerPlanck", "M5-W30-PoincareBendixson", "M5-W31-BoseEinsteinCondensation",
    "M5-W31-OnsagerReciprocity", "M5-W33-CottrellResponse", "M5-W33-DebyeHeatCapacity",
    "M5-W33-RotatingDisk", "M5-W34-DeDonderAffinity", "M5-W35-NonequilibriumWork",
    "M5-W35-StereoisomerCounting", "M5-W37-GruneisenExpansion", "M5-W37-OscillatoryInstability",
    "M5-W37-SandEquation", "M5-W38-HopfBifurcation",
}


def check_chemlib_v0130():
    upstream = ROOT / ".lake/packages/chemlib"
    head = audit.git(ROOT, "rev-parse", "HEAD").decode().strip()
    blocks = audit.BLOCK.findall(audit.blob(ROOT, audit.CHEMLIB_V0130_BASE, audit.REGISTRY))
    with rejected(f"missing {audit.CHEMLIB_V0130_RECORD}"):
        audit.check_chemlib_v0130(ROOT, upstream, head, blocks, offline=True)
    with rejected("changed pre-chemlib v0.13.0 audit history"):
        audit.check_chemlib_v0130(ROOT, upstream, head, blocks[:-1] + [b"{}"], offline=True)
    record, affected, watches = audit.chemlib_v0130_snapshot(ROOT, upstream)
    promoted = record["promoted_entries"]
    counts = {key: len(entry["removed_declarations"]) for key, entry in promoted.items()}
    local = record["changed_local_files"]
    remote = record["changed_watched_upstream_files"]
    if (counts != dict(zip(audit.CHEMLIB_V0130_PROMOTED, (17, 27, 16, 16, 25)))
            or affected != V0130_AFFECTED or len(local) != 23 or len(remote) != 8
            or any(local[entry["from_module"]]["after_sha256"] is not None
                   or remote[entry["to_module"]]["before_sha256"] is not None for entry in promoted.values())):
        raise ValueError(f"unexpected v0.13.0 promotions or affected entries: {sorted(affected ^ V0130_AFFECTED)}")
    encoded = yaml.safe_dump(record, sort_keys=False).encode()
    result = audit.check_chemlib_v0130(ROOT, upstream, head, blocks + [encoded], offline=True)
    if result != (set(remote), affected, watches, set(promoted)):
        raise ValueError("incorrect v0.13.0 migration replay")
    print(f"PASS v0.13.0 promotions (101 declarations, {len(affected)} affected entries)", flush=True)
    entry = promoted["M5-W19-BrownianLangevin"]
    target = entry["to_module"]
    forged = dict(entry, removed_declarations=entry["removed_declarations"][:-1])
    for field, value in (
        ("promoted_entries", {**promoted, "M5-W19-BrownianLangevin": forged}),
        ("promoted_entries", {k: v for k, v in promoted.items() if k != "M5-W19-NernstPlanck"}),
        ("changed_local_files", {p: v for p, v in local.items() if p != "FormalChem/Dynamics/BendixsonDulac.lean"}),
        ("changed_watched_upstream_files", {**remote, target: dict(remote[target], after_sha256="0" * 64)}),
        ("changed_watched_upstream_files", {p: v for p, v in remote.items() if p != "Chemlib/Thermodynamics/All.lean"}),
        ("statement_fingerprints_after_sha256", record["statement_fingerprints_before_sha256"]),
        ("changed_fingerprint_declarations", record["changed_fingerprint_declarations"] + ["unknown"]),
        ("upstream_to_tag_sha", audit.CHEMLIB_V0130_TO_COMMIT),
    ):
        block = yaml.safe_dump({**record, field: value}).encode()
        with rejected(f"unbound v0.13.0 {field}"):
            audit.check_chemlib_v0130(ROOT, upstream, head, blocks + [block], offline=True)
    return encoded


V0140_AFFECTED = {
    "M4-W11-ErgunPackedBed", "M4-W12-KernelMachineLearningPotentials", "M4-W14-ChemicalEquilibriumStatMech",
    "M4-W5-DarcyFlow", "M4-W6-MolecularMechanicsForceField",
    "M5-W20-ContaminantTransport", "M5-W21-AlkaneIsomers", "M5-W25-GibbsAdsorption",
    "M5-W29-StreeterPhelps", "M5-W29-SurfaceComplexation", "M5-W30-PorousElectrodeImpedance",
    "M5-W31-OnsagerReciprocity", "M5-W32-DegreeBoundedTrees", "M5-W33-CottrellResponse",
    "M5-W33-RotatingDisk", "M5-W34-DeDonderAffinity", "M5-W35-StereoisomerCounting", "M5-W37-SandEquation",
}


def check_chemlib_v0140():
    upstream = ROOT / ".lake/packages/chemlib"
    head = audit.git(ROOT, "rev-parse", "HEAD").decode().strip()
    blocks = audit.BLOCK.findall(audit.blob(ROOT, audit.CHEMLIB_V0140_BASE, audit.REGISTRY))
    with rejected(f"missing {audit.CHEMLIB_V0140_RECORD}"):
        audit.check_chemlib_v0140(ROOT, upstream, head, blocks, offline=True)
    with rejected("changed pre-chemlib v0.14.0 audit history"):
        audit.check_chemlib_v0140(ROOT, upstream, head, blocks[:-1] + [b"{}"], offline=True)
    record, affected, watches = audit.chemlib_v0140_snapshot(ROOT, upstream)
    promoted = record["promoted_entries"]
    counts = {key: len(entry["removed_declarations"]) for key, entry in promoted.items()}
    local = record["changed_local_files"]
    remote = record["changed_watched_upstream_files"]
    if (counts != dict(zip(audit.CHEMLIB_V0140_PROMOTED, (7, 16, 16, 25, 23, 31)))
            or affected != V0140_AFFECTED or len(local) != 21 or len(remote) != 8
            or any(local[entry["from_module"]]["after_sha256"] is not None
                   or remote[entry["to_module"]]["before_sha256"] is not None for entry in promoted.values())):
        raise ValueError(f"unexpected v0.14.0 promotions or affected entries: {sorted(affected ^ V0140_AFFECTED)}")
    encoded = yaml.safe_dump(record, sort_keys=False).encode()
    result = audit.check_chemlib_v0140(ROOT, upstream, head, blocks + [encoded], offline=True)
    if result != (set(remote), affected, watches, set(promoted)):
        raise ValueError("incorrect v0.14.0 migration replay")
    print(f"PASS v0.14.0 promotions (118 declarations, {len(affected)} affected entries)", flush=True)
    entry = promoted["M3-Equivariance"]
    target = entry["to_module"]
    forged = dict(entry, removed_declarations=entry["removed_declarations"][:-1])
    for field, value in (
        ("promoted_entries", {**promoted, "M3-Equivariance": forged}),
        ("promoted_entries", {k: v for k, v in promoted.items() if k != "M5-W26-LimitingCurrent"}),
        ("changed_local_files", {p: v for p, v in local.items() if p != "FormalChem/Structure/AlkaneIsomers.lean"}),
        ("changed_watched_upstream_files", {**remote, target: dict(remote[target], after_sha256="0" * 64)}),
        ("changed_watched_upstream_files", {p: v for p, v in remote.items() if p != "Chemlib/Thermodynamics/All.lean"}),
        ("statement_fingerprints_after_sha256", record["statement_fingerprints_before_sha256"]),
        ("changed_fingerprint_declarations", record["changed_fingerprint_declarations"] + ["unknown"]),
        ("upstream_to_tag_sha", audit.CHEMLIB_V0140_TO_COMMIT),
    ):
        block = yaml.safe_dump({**record, field: value}).encode()
        with rejected(f"unbound v0.14.0 {field}"):
            audit.check_chemlib_v0140(ROOT, upstream, head, blocks + [block], offline=True)
    return encoded


V0150_AFFECTED = {
    "M5-W22-GasParticlePartitioning", "M5-W27-GraphicalLinearAlgebra", "M5-W29-StreeterPhelps",
    "M5-W33-CottrellResponse", "M5-W33-LandauTheory", "M5-W33-ReptationDynamics", "M5-W33-ZimmDynamics",
    "M5-W34-LatticeGas", "M5-W34-MarkovComposition", "M5-W34-PassiveNetworks", "M5-W37-SandEquation",
}


def check_chemlib_v0150():
    upstream = ROOT / ".lake/packages/chemlib"
    head = audit.git(ROOT, "rev-parse", "HEAD").decode().strip()
    blocks = audit.BLOCK.findall(audit.blob(ROOT, audit.CHEMLIB_V0150_BASE, audit.REGISTRY))
    with rejected(f"missing {audit.CHEMLIB_V0150_RECORD}"):
        audit.check_chemlib_v0150(ROOT, upstream, head, blocks, offline=True)
    with rejected("changed pre-chemlib v0.15.0 audit history"):
        audit.check_chemlib_v0150(ROOT, upstream, head, blocks[:-1] + [b"{}"], offline=True)
    record, affected, watches = audit.chemlib_v0150_snapshot(ROOT, upstream)
    promoted = record["promoted_entries"]
    counts = {key: len(entry["removed_declarations"]) for key, entry in promoted.items()}
    local = record["changed_local_files"]
    remote = record["changed_watched_upstream_files"]
    if (counts != dict(zip(audit.CHEMLIB_V0150_PROMOTED, (39, 31, 31, 18, 23)))
            or affected != V0150_AFFECTED or len(local) != 16 or len(remote) != 6
            or any(local[entry["from_module"]]["after_sha256"] is not None
                   or remote[entry["to_module"]]["before_sha256"] is not None for entry in promoted.values())):
        raise ValueError(f"unexpected v0.15.0 promotions or affected entries: {sorted(affected ^ V0150_AFFECTED)}")
    encoded = yaml.safe_dump(record, sort_keys=False).encode()
    result = audit.check_chemlib_v0150(ROOT, upstream, head, blocks + [encoded], offline=True)
    if result != (set(remote), affected, watches, set(promoted)):
        raise ValueError("incorrect v0.15.0 migration replay")
    print(f"PASS v0.15.0 promotions (142 declarations, {len(affected)} affected entries)", flush=True)
    entry = promoted["M5-W20-SignalFlowGraphs"]
    target = entry["to_module"]
    forged = dict(entry, removed_declarations=entry["removed_declarations"][:-1])
    for field, value in (
        ("promoted_entries", {**promoted, "M5-W20-SignalFlowGraphs": forged}),
        ("promoted_entries", {k: v for k, v in promoted.items() if k != "M4-W5-DarcyFlow"}),
        ("changed_local_files", {p: v for p, v in local.items() if p != "FormalChem/Composition/GraphicalLinearAlgebra.lean"}),
        ("changed_watched_upstream_files", {**remote, target: dict(remote[target], after_sha256="0" * 64)}),
        ("changed_watched_upstream_files", {p: v for p, v in remote.items() if p != "Chemlib/StatisticalMechanics/All.lean"}),
        ("statement_fingerprints_after_sha256", record["statement_fingerprints_before_sha256"]),
        ("changed_fingerprint_declarations", record["changed_fingerprint_declarations"] + ["unknown"]),
        ("upstream_to_tag_sha", audit.CHEMLIB_V0150_TO_COMMIT),
    ):
        block = yaml.safe_dump({**record, field: value}).encode()
        with rejected(f"unbound v0.15.0 {field}"):
            audit.check_chemlib_v0150(ROOT, upstream, head, blocks + [block], offline=True)
    return encoded


V0160_AFFECTED = {
    "M5-W28-CharacterTables", "M5-W28-ChiralityCriterion",
    "M5-W35-StereoisomerCounting", "M5-W35-JahnTeller",
}


def check_chemlib_v0160(releases):
    release = releases[0]
    upstream = ROOT / ".lake/packages/chemlib"
    head = audit.git(ROOT, "rev-parse", "HEAD").decode().strip()
    blocks = audit.BLOCK.findall(audit.blob(ROOT, release["base_commit"], audit.REGISTRY))
    with rejected(f"missing {release['record_id']}"):
        audit.check_release(ROOT, upstream, head, blocks, releases, 0, offline=True)
    with rejected("changed pre-chemlib v0.16.0 audit history"):
        audit.check_release(ROOT, upstream, head, blocks[:-1] + [b"{}"], releases, 0, offline=True)
    record, affected, watches = audit.release_snapshot(ROOT, upstream, releases, 0)
    promoted = record["promoted_entries"]
    counts = {key: len(entry["removed_declarations"]) for key, entry in promoted.items()}
    local = record["changed_local_files"]
    remote = record["changed_watched_upstream_files"]
    if (counts != dict(zip(release["promoted_entries"], (16, 26)))
            or affected != V0160_AFFECTED or len(remote) != 3
            or set(local) != {f"FormalChem/Structure/{name}.lean" for name in (
                "AutomorphismActions", "PointGroupOperations", "CharacterTables", "ChiralityCriterion",
                "StereoisomerCounting")}
            or any(local[entry["from_module"]]["after_sha256"] is not None
                   or remote[entry["to_module"]]["before_sha256"] is not None for entry in promoted.values())):
        raise ValueError(f"unexpected v0.16.0 promotions or affected entries: {sorted(affected ^ V0160_AFFECTED)}")
    encoded = yaml.safe_dump(record, sort_keys=False).encode()
    result = audit.check_release(ROOT, upstream, head, blocks + [encoded], releases, 0, offline=True)
    if result != (set(remote), affected, watches):
        raise ValueError("incorrect v0.16.0 migration replay")
    print(f"PASS v0.16.0 promotions (42 declarations, {len(affected)} affected entries)", flush=True)
    entry = promoted["M4-W4-AutomorphismActions"]
    target = entry["to_module"]
    forged = dict(entry, removed_declarations=entry["removed_declarations"][:-1])
    for field, value in (
        ("promoted_entries", {**promoted, "M4-W4-AutomorphismActions": forged}),
        ("promoted_entries", {k: v for k, v in promoted.items() if k != "M5-W19-PointGroupOperations"}),
        ("changed_local_files", {p: v for p, v in local.items() if p != "FormalChem/Structure/CharacterTables.lean"}),
        ("changed_watched_upstream_files", {**remote, target: dict(remote[target], after_sha256="0" * 64)}),
        ("changed_watched_upstream_files", {p: v for p, v in remote.items() if p != "Chemlib/Structure/All.lean"}),
        ("statement_fingerprints_before_sha256", record["statement_fingerprints_after_sha256"]),
        ("statement_fingerprints_after_sha256", record["statement_fingerprints_before_sha256"]),
        ("changed_fingerprint_declarations", record["changed_fingerprint_declarations"] + ["unknown"]),
        ("upstream_to_tag_sha", release["commit"]),
    ):
        block = yaml.safe_dump({**record, field: value}).encode()
        with rejected(f"unbound v0.16.0 {field}"):
            audit.check_release(ROOT, upstream, head, blocks + [block], releases, 0, offline=True)
    return encoded


V0170_AFFECTED = set()


def check_chemlib_v0170(releases):
    release = releases[1]
    upstream = ROOT / ".lake/packages/chemlib"
    head = audit.git(ROOT, "rev-parse", "HEAD").decode().strip()
    blocks = audit.BLOCK.findall(audit.blob(ROOT, release["base_commit"], audit.REGISTRY))
    with rejected(f"missing {release['record_id']}"):
        audit.check_release(ROOT, upstream, head, blocks, releases, 1, offline=True)
    with rejected("changed pre-chemlib v0.17.0 audit history"):
        audit.check_release(ROOT, upstream, head, blocks[:-1] + [b"{}"], releases, 1, offline=True)
    record, affected, watches = audit.release_snapshot(ROOT, upstream, releases, 1)
    remote = record["changed_watched_upstream_files"]
    if ("promoted_entries" in record or affected != V0170_AFFECTED or len(remote) != 45
            or record["changed_local_files"] != {} or record["changed_fingerprint_declarations"] != []
            or record["statement_fingerprints_before_sha256"] != record["statement_fingerprints_after_sha256"]):
        raise ValueError("unexpected v0.17.0 upstream or local changes")
    encoded = yaml.safe_dump(record, sort_keys=False).encode()
    result = audit.check_release(ROOT, upstream, head, blocks + [encoded], releases, 1, offline=True)
    if result != (set(remote), set(), watches):
        raise ValueError("incorrect v0.17.0 migration replay")
    target = next(iter(remote))
    for field, value in (
        ("changed_watched_upstream_files", {p: v for p, v in remote.items() if p != target}),
        ("changed_watched_upstream_files", {**remote, target: dict(remote[target], after_sha256="0" * 64)}),
        ("changed_local_files", {"FormalChem/Unknown.lean": {}}),
        ("changed_fingerprint_declarations", ["unknown"]),
        ("statement_fingerprints_before_sha256", "0" * 64),
        ("statement_fingerprints_after_sha256", "0" * 64),
        ("upstream_to_tag_sha", release["commit"]),
    ):
        block = yaml.safe_dump({**record, field: value}).encode()
        with rejected(f"unbound v0.17.0 {field}"):
            audit.check_release(ROOT, upstream, head, blocks + [block], releases, 1, offline=True)
    with rejected("invalid v0.17.0 migration fields"):
        block = yaml.safe_dump(dict(record, promoted_entries={})).encode()
        audit.check_release(ROOT, upstream, head, blocks + [block], releases, 1, offline=True)
    print("PASS v0.17.0 migration (45 upstream files, 0 affected entries)", flush=True)
    return encoded


@contextmanager
def migration_fixture(releases):
    release = releases[-1]
    # Only the exact lock commit precedes publication of the bilingual record.
    # All later revisions must exercise the actual registries.
    head = audit.git(ROOT, "rev-parse", "HEAD").decode().strip()
    if (head != release["lock_commit"] or
            len(audit.BLOCK.findall((ROOT / audit.REGISTRY).read_bytes())) != release["frozen_blocks"]):
        yield None
        return

    record, affected, _ = audit.release_snapshot(ROOT, ROOT / ".lake/packages/chemlib", releases, len(releases) - 1)
    encoded = yaml.safe_dump(record, sort_keys=False).encode()
    original = Path.read_bytes

    def with_migration(file):
        data = original(file)
        if file in (ROOT / audit.REGISTRY, ROOT / audit.MIRROR):
            return data + b"\n```yaml\n" + encoded + b"```\n"
        return data

    print(f"Using in-memory {release['tag']} migration at lock commit", flush=True)
    with patch.object(Path, "read_bytes", with_migration):
        yield affected


def check_upgrade_watches(staged_pending=None):
    # Exercise production replay on the real frozen commits. Inject only the
    # worktree bytes, leaving the dependency checkout and Git history intact.
    entries = audit.inventory((ROOT / "formalization.yaml").read_bytes())
    path = "Chemlib/Dynamics/Flow.lean"
    upstream = ROOT / ".lake/packages/chemlib"
    graph = audit.import_graph(ROOT, upstream)
    active = active_local(entries)
    importers = {key for key in active if path in audit.closure(entries[key]["path"], graph)}
    original = Path.read_bytes

    for target, watched, expected in ((ROOT / audit.MANIFEST, audit.MANIFEST, active),
                                      (upstream / path, path, importers)):
        def modified(file):
            data = original(file)
            return data + b"\n" if file == target else data

        with patch.object(Path, "read_bytes", modified):
            output = io.StringIO()
            with redirect_stdout(output):
                audit.check_audit(ROOT, entries, kernel=False, pre_audit=True)
            pending = {line.strip() for line in output.getvalue().splitlines() if line.startswith("  ")}
            if not expected or not expected <= pending:
                raise ValueError(f"drift escaped active watches: {target.name}")
            if staged_pending:
                if not expected - staged_pending:
                    raise ValueError(f"no fresh entries for {target.name}")
                print(f"PASS {target.name}: {len(pending)} pending", flush=True)
                continue
            try:
                audit.check_audit(ROOT, entries, kernel=False)
            except audit.Stale as error:
                if str(error) != f"stale watched file: {watched}":
                    raise
            else:
                raise ValueError(f"accepted watched file drift: {watched}")
        print(f"PASS {target.name}: transferred watches frozen, {len(pending)} local entries stale", flush=True)


def check_large_type(env):
    module = "FormalChem.ComputationalChemistry.TensorNetworkDMRG"
    source = f"import {module}\n" + EXPR_AST + r"""
set_option maxHeartbeats 0 in
run_cmd do
  let name := `FormalChem.ComputationalChemistry.TensorNetworkDMRG.canonical_forms_equivalent
  let some info := (← getEnv).find? name | throwError "missing large theorem"
  for premise in [`True, `False] do
    let ty := mkForall `h .default (mkConst premise) info.type
    IO.println (premise.toString ++ "\t" ++ (← typeAst info.levelParams ty))
"""
    result = subprocess.run(["lake", "env", "lean", "--stdin"], input=source.encode(), env=env,
                            cwd=ROOT, stdout=subprocess.PIPE, check=True)
    requests = [("standard_only", module, p) for p in ("True", "False")]
    hashes = read_fingerprints(io.BytesIO(result.stdout), requests)
    if hashes["True"] == hashes["False"]:
        raise ValueError("large theorem type collision")
    print(f"PASS canonical_forms_equivalent True={hashes['True']} False={hashes['False']}", flush=True)


def check_kernel(root, env):
    (root / "lakefile.toml").write_text(
        'name = "ci_probe"\nallowNonModules = true\n[[lean_lib]]\nname = "FormalChem"\n')
    lib = root / ".lake/build/lib/lean"

    def compile_module(path, source):
        target = lib / path.with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        (root / path).write_text(source)
        subprocess.run(["lake", "env", "lean", "-o", target, path], cwd=root, env=env, check=True)

    audit = ["bash", "scripts/verify_axioms.sh", "--no-build", "--profile", "standard_only", MODULE]
    setup = "import sys; sys.path.insert(0, 'scripts'); import check_repo as c; "
    batch = [sys.executable, "-B", "-c", setup + "c.verify_kernel(c.validate_entries()[0])"]
    clean = "theorem exampleProof : True := True.intro\n"
    compile_module(PROOF, clean)
    local = {k: v for k, v in env.items() if k not in ("CI", "GITHUB_ACTIONS")}
    expect(root, local, [*CHECK[:-1], "--update-fingerprints"], "generate miniature lock",
           f"Updated {FINGERPRINT_LOCK} (1 fingerprints: +1 added, ~0 changed, -0 removed).", reject=False)
    expect(root, env, [*audit, "exampleProof"], "kernel control",
           "[standard_only] exampleProof #[]", reject=False)
    expect(root, env, batch, "batch control",
           "Kernel: 1 modules, 1 constants, 1 declarations, 0 witnesses", reject=False)
    compile_module(PROOF, clean + "theorem «quoted helper» : True := True.intro\n")
    expect(root, local, [*CHECK[:-1], "--stats"], "stats counts quoted unregistered theorem",
           "Public API: 1 registered, 1 unregistered explicit theorems, 0 generated/internal theorems",
           reject=False)
    compile_module(PROOF, clean)
    compile_module(PROOF, "theorem exampleProof : True ∧ True := ⟨True.intro, True.intro⟩\n")
    expect(root, env, CHECK[:-1], "changed kernel type at same name",
           "[audit] [statement-fingerprint] mismatch: exampleProof", reject=True)
    compile_module(Path("External.lean"), "axiom cheat : True\n")
    compile_module(PROOF, "import External\n" + clean + "theorem tainted : True := cheat\n")
    message = "tainted depends on unapproved axiom cheat from External"
    expect(root, env, [*audit, "tainted"], "kernel custom axiom", message, reject=True)
    expect(root, env, batch, "unregistered tainted theorem", message, reject=True)
    compile_module(PROOF, clean + "axiom unused : True\n")
    expect(root, env, batch, "local axiom", f"forbidden local axiom unused in {MODULE}", reject=True)
    compile_module(PROOF, clean + """structure ModelAssumptions where
  x : Nat
section
variable (h : False)
include h
theorem fake : Nonempty ModelAssumptions := h.elim
end
""")
    expect(root, env, batch, "hidden section hypothesis",
           "invalid witness type: fake for ModelAssumptions", reject=True)
    compile_module(PROOF, clean + "@[ext] structure HiddenAssumptions where\n  x : Nat\n")
    expect(root, env, batch, "attributed structure without witness",
           "ValueError: missing public witnesses: ['HiddenAssumptions']", reject=True)
    # Omit the target as if source extraction missed it. Lean must still see it.
    omitted = [sys.executable, "-B", "-c", setup + f"c.kernel_probe(['{MODULE}'], [], [], {{}})"]
    expect(root, env, omitted, "omitted kernel witness target",
           "missing public witness for HiddenAssumptions", reject=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--fast", action="store_true", help="run only the static checks")
    args = parser.parse_args()
    if Path(tempfile.gettempdir()).resolve().is_relative_to(ROOT):
        raise ValueError("set TMPDIR to a directory outside the checkout")
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory).resolve()
        # A caller running from a Git hook may have exported paths to its real index.
        env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        env.update(TMPDIR=str(root), PYTHONDONTWRITEBYTECODE="1")
        env["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + env["PATH"]
        check_parsers()
        check_superseded_vote()
        check_chemlib_upgrade()
        check_chemlib_v070()
        check_chemlib_v080()
        check_pde_lineage()
        check_toolchain_migrations()
        check_chemlib_v090()
        check_chemlib_v0110()
        check_chemlib_v0120()
        check_chemlib_v0130()
        check_chemlib_v0140()
        check_chemlib_v0150()
        check_author_sources()
        releases = audit.check_lineage(ROOT)["chemlib_releases"]
        check_chemlib_v0160(releases)
        check_chemlib_v0170(releases)
        with migration_fixture(releases) as staged:
            staged_pending = check_lineage_and_export(env, staged)
            check_chemlib_v060(staged_pending)
            if not args.fast:
                check_upgrade_watches(staged_pending)
        digest = prepare(root, env)
        check_static(root, env, digest)
        if not args.fast:
            check_kernel(root, env)
            check_large_type(env)
        check_review(root, env)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"[self-test] {error}")
