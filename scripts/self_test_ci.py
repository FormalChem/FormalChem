#!/usr/bin/env python3
"""Run the repository checks on a temporary project with one fault at a time."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from audit import check_tail, internal_imports
from docs_build import result_type, witness_result

ROOT = Path(__file__).resolve().parents[1]
STATEMENT = Path("Conjectures/Locked.lean")
PROOF = Path("FormalChem/Example/Probe.lean")
MODULE = "FormalChem.Example.Probe"
LOCK = Path("scripts/statement_hashes.json")
CHECK = [sys.executable, "-B", "scripts/check_repo.py", "--skip-axioms"]


def prepare(root, env):
    for name in ("scripts/check_repo.py", "scripts/verify_axioms.sh", "scripts/docs_build.py", "lean-toolchain",
                 "scripts/run_review.py", "formalchem.toml", "review/schema.yaml", "review/rubrics/scope.md",
                 ".lake/packages/chemlib/Chemlib/Megatheorems/registry.yaml"):
        target = root / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(ROOT / name, target)

    # This miniature repository has no historical ledger or migration commits.
    (root / "scripts/audit.py").write_text("def check_audit(*args, **kwargs): pass\n")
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
    (root / "docs").mkdir()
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
    for flag in ("CI", "GITHUB_ACTIONS"):
        expect(root, {**env, flag: "1"}, [*CHECK, "--pre-audit"], f"reject pre-audit under {flag}",
               "[audit] --pre-audit is forbidden in CI", reject=True)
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
    cases = [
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
    expect(root, env, [*audit, "exampleProof"], "kernel control",
           "[standard_only] exampleProof #[]", reject=False)
    expect(root, env, batch, "batch control",
           "Kernel: 1 modules, 1 constants, 1 declarations, 0 witnesses", reject=False)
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
        digest = prepare(root, env)
        check_static(root, env, digest)
        check_review(root, env)
        if not args.fast:
            check_kernel(root, env)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"[self-test] {error}")
