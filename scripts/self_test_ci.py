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

ROOT = Path(__file__).resolve().parents[1]
STATEMENT = Path("Papers/Example/Statement.lean")
PROOF = Path("Papers/Example/Proof.lean")
LOCK = Path("scripts/statement_hashes.json")
CHECK = [sys.executable, "-B", "scripts/check_repo.py", "--skip-axioms"]


def prepare(root, env):
    for name in ("scripts/check_repo.py", "scripts/verify_axioms.sh", "lean-toolchain",
                 ".lake/packages/chemlib/Chemlib/Megatheorems/registry.yaml"):
        target = root / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(ROOT / name, target)

    # This miniature repository has no historical ledger or migration commits.
    (root / "scripts/audit.py").write_text("def check_audit(*args, **kwargs): pass\n")
    local = root / "FormalChem/Example/Probe.lean"
    local.parent.mkdir(parents=True)
    local.write_text("import Mathlib.Data.Real.Basic\n")

    # Keep the release pin and project metadata used by the production validator.
    header, marker, _ = (ROOT / "formalization.yaml").read_text().partition("\nentries:\n")
    if not marker:
        raise ValueError("missing entries section in formalization.yaml")
    (root / "formalization.yaml").write_text(header + marker + f"""  - id: example
    title: Example
    domain: Foundations
    kind: paper
    status: proved
    axioms: standard_only
    path: {STATEMENT}
    proof_path: {PROOF}
    verified_declarations:
      - module: Papers.Example.Proof
        declarations: [exampleProof]
""")
    (root / "STATEMENTS.md").write_text(
        "| ID | Domain | Statement / Target | Status | Path |\n|---|---|---|---|---|\n"
        f"| example | Foundations | Example | proved | {STATEMENT} |\n")
    (root / "PROOFS.md").write_text(
        "| ID | Domain | Path | Verified Theorems | Axioms |\n|---|---|---|---|---|\n"
        f"| example | Foundations | {PROOF} | `exampleProof` | standard_only |\n")
    (root / "FormalChem.lean").touch()
    (root / STATEMENT).parent.mkdir(parents=True)
    (root / STATEMENT).write_text("def ExampleClaim : Prop := True\n")
    (root / PROOF).write_text(
        "import Papers.Example.Statement\ntheorem exampleProof : ExampleClaim := True.intro\n")
    digest = hashlib.sha256((root / STATEMENT).read_bytes()).hexdigest()
    (root / LOCK).write_text(json.dumps({str(STATEMENT): digest}) + "\n")
    subprocess.run(["git", "init", "-q"], cwd=root, env=env, check=True)
    subprocess.run(["git", "add", "--force", "."], cwd=root, env=env, check=True)
    return digest


def expect(root, env, command, case, diagnostic, *, reject):
    result = subprocess.run(command, cwd=root, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    lines = result.stdout.splitlines()
    # Lean prefixes its diagnostic with the location in the generated audit source.
    matched = any(line == diagnostic or line.endswith(": error: " + diagnostic) for line in lines)
    if (result.returncode != 0) != reject or not matched:
        raise ValueError(f"{case}: exit {result.returncode}, expected {diagnostic!r}\n{result.stdout}")
    print(f"PASS {case} (exit {result.returncode}): {diagnostic}", flush=True)


def check_static(root, env, digest):
    expect(root, env, CHECK, "static control", "Lean source scan passed.", reject=False)
    changed = "def ExampleClaim : Prop := False\n"
    actual = hashlib.sha256(changed.encode()).hexdigest()
    proof = (root / PROOF).read_text()
    index = Path("STATEMENTS.md")
    private_path = "/".join(("", "Users", "someone", "secret"))
    local = Path("FormalChem/Example/Probe.lean")
    collision = root / ".lake/packages/chemlib/Chemlib/Example/Probe.lean"
    collision.parent.mkdir()
    collision.write_bytes((root / local).read_bytes())
    expect(root, env, CHECK, "two-repo collision",
           "[audit] duplicate module: Example/Probe.lean", reject=True)
    collision.unlink()
    cases = [
        (local, "import Papers.Example.Proof\n", "cross-layer import", f"[core import] {local}:1"),
        (STATEMENT, changed, "changed conclusion",
         f"[statement-hash] {STATEMENT}: expected {digest}, actual {actual}"),
        (PROOF, proof.replace("True.intro", "by sorry"), "incomplete proof", f"[sorry] {PROOF}:2"),
        (PROOF, proof + "axiom fake : False\n", "custom axiom", f"[axiom] {PROOF}:3"),
        (PROOF, proof + "example : True := by native_decide\n", "native decision procedure",
         f"[native_decide] {PROOF}:3"),
        (index, private_path + "\n\n" + (root / index).read_text(), "private path", f"[local-path] {index}:1"),
    ]
    for path, contents, case, diagnostic in cases:
        target = root / path
        original = target.read_bytes()
        target.write_text(contents)
        expect(root, env, CHECK, case, diagnostic, reject=True)
        target.write_bytes(original)

    new = Path("Conjectures/Example.lean")
    (root / new).parent.mkdir()
    (root / new).write_bytes((root / STATEMENT).read_bytes())
    expect(root, env, CHECK, "unregistered statement",
           f"[statement-hash] {new}: expected <unregistered>, actual {digest}", reject=True)
    (root / new).unlink()
    (root / STATEMENT).unlink()
    expect(root, env, CHECK, "missing statement",
           f"[statement-hash] {STATEMENT}: expected {digest}, actual <missing>", reject=True)


def check_kernel(root, env):
    (root / "lakefile.toml").write_text(
        'name = "ci_probe"\nallowNonModules = true\n[[lean_lib]]\nname = "Probe"\n')
    source = root / "Probe.lean"
    source.write_text("theorem clean : True := True.intro\n")
    audit = ["bash", "scripts/verify_axioms.sh", "--profile", "standard_only", "Probe"]
    expect(root, env, [*audit, "clean"], "kernel control", "[standard_only] clean #[]", reject=False)
    source.write_text("axiom cheat : True\ntheorem tainted : True := cheat\n")
    expect(root, env, [*audit, "tainted"], "kernel custom axiom",
           "tainted depends on unapproved axiom cheat from Probe", reject=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fast", action="store_true", help="run only the static checks")
    args = parser.parse_args()
    if Path(tempfile.gettempdir()).resolve().is_relative_to(ROOT):
        raise ValueError("set TMPDIR to a directory outside the checkout")
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory).resolve()
        # A caller running from a Git hook may have exported paths to its real index.
        env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        env.update(TMPDIR=str(root), PYTHONDONTWRITEBYTECODE="1")
        digest = prepare(root, env)
        check_static(root, env, digest)
        if not args.fast:
            check_kernel(root, env)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"[self-test] {error}")
