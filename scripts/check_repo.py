#!/usr/bin/env python3
"""Check FormalChem metadata, public indices, source policy and Lean declarations."""

import argparse
import hashlib
import io
import json
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path, PurePosixPath

import yaml

ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = Path(".lake/packages/chemlib")
REGISTRY = UPSTREAM / "Chemlib/Megatheorems/registry.yaml"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
DOMAINS = [
    "Foundations", "Structure", "QuantumChemistry", "Thermodynamics", "StatisticalMechanics",
    "Kinetics", "SurfaceAndCatalysis", "Electrochemistry", "MaterialsAndSolidState",
    "OrganicAndInorganic", "Biochemistry", "Dynamics",
    "AnalyticalChemistry", "PolymerAndSoftMatter", "ChemicalEngineering",
    "SpectroscopyAndPhotochemistry", "NuclearAndRadiochemistry",
    "ComputationalChemistry", "EnvironmentalAndGeochemistry", "Composition",
    "Megatheorems", "Meta",
]
TRACKS = {"paper", "conjecture", "comparator"}
IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z0-9_'!?]*(?:\.[A-Za-z_][A-Za-z0-9_'!?]*)*")
STATEMENT_LOCK = Path("scripts/statement_hashes.json")
STATEMENT_GLOBS = ("Conjectures/*.lean", "Conjectures/*/Statement.lean", "ComparatorChallenges/*.lean", "Papers/*/Statement.lean")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_statement_hashes():
    def unique_entries(pairs):
        entries = dict(pairs)
        require(len(entries) == len(pairs), "duplicate path in lock")
        return entries

    try:
        locked = json.loads((ROOT / STATEMENT_LOCK).read_text(encoding="utf-8"),
                            object_pairs_hook=unique_entries)
        require(isinstance(locked, dict), "expected a mapping of paths to SHA-256 digests")
        for path, digest in locked.items():
            require(isinstance(digest, str) and re.fullmatch(r"[0-9a-f]{64}", digest),
                    f"invalid SHA-256 digest for {path}")
    except (OSError, ValueError) as exc:
        print(f"[statement-hash] {STATEMENT_LOCK}: {exc}")
        good = False
    else:
        good = True
        sources = {p.relative_to(ROOT).as_posix(): p for glob in STATEMENT_GLOBS
                   for p in ROOT.glob(glob)}
        for name in sorted(locked.keys() | sources.keys()):
            expected = locked.get(name, "<unregistered>")
            actual = "<missing>"
            if name in sources:
                source = sources[name]
                if source.is_file() and source.resolve().is_relative_to(ROOT):
                    actual = hashlib.sha256(source.read_bytes()).hexdigest()
                else:
                    actual = "<invalid source>"
            if expected != actual:
                print(f"[statement-hash] {name}: expected {expected}, actual {actual}")
                good = False
    if not good:
        print(f"Update {STATEMENT_LOCK} explicitly only after independent semantic review "
              "confirms an intentional statement revision.")
    return good


class UniqueLoader(yaml.SafeLoader):
    def construct_mapping(self, node, deep=False):
        mapping = super().construct_mapping(node, deep)
        require(len(mapping) == len(node.value), "duplicate YAML key")
        return mapping


def load_yaml(path):
    try:
        data = yaml.load(path.read_text(encoding="utf-8"), Loader=UniqueLoader)
    except yaml.YAMLError as exc:
        # Parser context can include source lines with unpublished data.
        raise ValueError("invalid YAML") from exc
    require(isinstance(data, dict), "expected a YAML mapping")
    require(type(data.get("schema_version")) is int and data["schema_version"] == 1,
            "expected schema_version 1")
    return data


def nonempty(value):
    return isinstance(value, str) and bool(value.strip())


def identifier(value):
    return isinstance(value, str) and IDENTIFIER.fullmatch(value) is not None


def registry_entries(path):
    data = load_yaml(path)
    standard = data.get("allowed_standard_axioms")
    require(isinstance(standard, list) and all(identifier(s) for s in standard)
            and len(standard) == len(STANDARD) and set(standard) == STANDARD,
            "incorrect standard axiom set")
    entries = data.get("megatheorems")
    require(isinstance(entries, list), "expected megatheorems list")
    seen = set()
    active = {}
    for entry in entries:
        require(isinstance(entry, dict), "invalid megatheorem entry")
        name, module = entry.get("axiom_name"), entry.get("module")
        require(identifier(name) and name.startswith("Chemlib.Megatheorems.") and name not in seen,
                "invalid or duplicate megatheorem axiom name")
        require(identifier(module) and module.startswith("Chemlib.Megatheorems."),
                "invalid megatheorem module")
        require(all(nonempty(entry.get(k)) for k in ("reference", "justification", "review_record")),
                "missing megatheorem audit details")
        status = entry.get("discharge_status")
        require(status in ("open", "in_progress", "discharged"), "invalid discharge_status")
        seen.add(name)
        if status != "discharged":
            active[name] = module
    return active


def entry_path(value):
    require(nonempty(value), "missing entry path")
    path = PurePosixPath(value)
    require(path.parts and not path.is_absolute() and ".." not in path.parts
            and str(path) == value and "\\" not in value, "expected canonical relative path")
    result = ROOT / path
    require(result.resolve().is_relative_to(ROOT), "path leaves repository")
    return result


def lean_files(path):
    files = set(path.rglob("*.lean")) if path.is_dir() else {path}
    require(files and all(f.suffix == ".lean" and f.is_file() and f.resolve().is_relative_to(ROOT)
                          for f in files), "expected Lean sources within repository")
    return files


def validate_entries():
    data = load_yaml(ROOT / "formalization.yaml")
    pin = re.fullmatch(r"(leanprover/lean4:v(\d+\.\d+\.\d+(?:-rc\d+)?))\n?",
                       (ROOT / "lean-toolchain").read_text())
    require(pin, "expected a pinned Lean release in lean-toolchain")
    for key, expected in {
        "project": "FormalChem", "core_library": "FormalChem", "license": "Apache-2.0",
        "upstream_core_library": "Chemlib", "upstream_repo": "FormalChem/chemlib",
        "upstream_rev": "v0.5.0", "lean_version": pin[2], "toolchain": pin[1], "domains": DOMAINS,
    }.items():
        require(data.get(key) == expected, f"invalid {key}")
    require(isinstance(data.get("entries"), list), "expected entries list")
    entries = {}
    proved_files = set()
    for entry in data["entries"]:
        require(isinstance(entry, dict), "invalid entry")
        fields = ("id", "title", "domain", "kind", "path", "status", "axioms")
        require(all(nonempty(entry.get(k)) for k in fields), "missing entry field")
        key, status = entry["id"], entry["status"]
        require(key not in entries, "duplicate entry ID")
        entries[key] = entry
        require(entry["domain"] in DOMAINS and entry["kind"] in TRACKS | {"core_library"},
                "invalid domain or kind")
        require(status in {"proved", "statement_audited", "in_progress", "planned"}, "invalid status")
        require(entry["axioms"] in {"standard_only", "megatheorems", "pending_proof"}, "invalid profile")
        path = entry_path(entry["path"])
        if "proof_path" in entry:
            require(status == "proved" and path.is_file(),
                    "proof_path requires a proved statement file")
        if status not in {"proved", "statement_audited"}:
            continue
        if status == "proved":
            require(entry["axioms"] != "pending_proof", "proved entry has pending_proof")
            field = "verified_declarations"
        else:
            require(nonempty(entry.get("semantic_audit_record")), "missing semantic_audit_record")
            field = "audited_declarations"
        files = lean_files(path)
        if status == "proved":
            proved_files.update(files)
            if "proof_path" in entry:
                proof_path = entry_path(entry["proof_path"])
                require(proof_path.is_file(), "expected proof_path to name a Lean file")
                files = lean_files(proof_path)
                proved_files.update(files)
        groups = entry.get(field)
        require(isinstance(groups, list) and groups, f"empty {field}")
        seen = set()
        for group in groups:
            require(isinstance(group, dict) and identifier(group.get("module")), "invalid module")
            source = ROOT.joinpath(*group["module"].split(".")).with_suffix(".lean")
            require(source in files, "declaration module outside entry path")
            names = group.get("declarations")
            require(isinstance(names, list) and names and all(identifier(n) for n in names),
                    "invalid declarations list")
            require(len(names) == len(set(names)) and seen.isdisjoint(names), "duplicate declaration")
            seen.update(names)
    return entries, proved_files


def table_rows(path, header):
    rows = []
    blocks = []
    fence = ""
    for line in path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if fence:
            if line.startswith(fence) and not line.strip(fence[0]):
                fence = ""
            continue
        opening = re.match(r"^(`{3,}|~{3,})", line)
        if opening:
            fence = opening[1]
        if not opening and "|" in line:
            # GFM permits either outer pipe to be omitted, including in body rows.
            cells = re.split(r"(?<!\\)\|", line)
            if cells[0] == "":
                cells.pop(0)
            if cells and cells[-1] == "":
                cells.pop()
            rows.append([cell.strip() for cell in cells])
        elif rows:
            blocks.append(rows)
            rows = []
    if rows:
        blocks.append(rows)
    tables = [block[i-1:] for block in blocks for i in range(1, len(block))
              if block[i] and all(re.fullmatch(r":?-+:?", c) for c in block[i])]
    require(len(tables) == 1 and tables[0][0] == header,
            "expected one table with the Rev 2 header")
    _, separator, *body = tables[0]
    require(len(separator) == len(header), "invalid table delimiter")
    require(all(len(row) == len(header) for row in body), "incorrect column count")
    return body


def unquote(value):
    match = re.fullmatch(r"`([^`]+)`", value)
    return match[1] if match else value


def check_table(path, entries, proofs):
    header = (["ID", "Domain", "Path", "Verified Theorems", "Axioms"] if proofs
              else ["ID", "Domain", "Statement / Target", "Status", "Path"])
    if proofs:
        expected = {k for k, e in entries.items() if e["status"] == "proved"}
    else:
        expected = {k for k, e in entries.items() if e["kind"] in TRACKS or e["status"] == "statement_audited"}
    seen = set()
    for row in table_rows(path, header):
        key, domain, third, fourth, fifth = map(unquote, row)
        require(key in expected and key not in seen, "unexpected or duplicate ID")
        seen.add(key)
        entry = entries[key]
        require(domain == entry["domain"], "domain mismatch")
        if proofs:
            require(third == entry.get("proof_path", entry["path"]) and fifth == entry["axioms"],
                    "path or axioms mismatch")
            cells = [re.fullmatch(r"\s*`([^`]+)`\s*", part) for part in row[3].split(",")]
            require(all(cells), "theorem names must be backtick-wrapped and comma-separated")
            names = [m[1] for m in cells]
            declared = {n for g in entry["verified_declarations"] for n in g["declarations"]}
            require(len(names) == len(declared) and set(names) == declared, "theorem set mismatch")
        else:
            require(third and fourth == entry["status"] and fifth == entry["path"],
                    "target, status or path mismatch")
    require(seen == expected, "missing IDs")


# Consume comments and literals before considering policy-sensitive identifiers.
LEX = re.compile(
    r'--[^\n]*|/-|r(?P<hashes>\#*)"|"(?:(?:\\.)|[^"\\])*(?:"|\Z)|'
    r'(?P<interpolated>[smf]!\s*")|«[^»]*»|'
    r"""'(?:\\.|[^'\\\n])'|\w[\w'!?]*|@\[|\S""",
    re.S,
)
COMMENT = re.compile(r"/-|-/")
INTERPOLATION = re.compile(r'\\.|["{]', re.S)


def lean_tokens(source):
    pos = 0
    # A zero depth denotes literal text. Positive depths delimit embedded Lean terms.
    interpolation_depth = []
    while pos < len(source):
        if interpolation_depth and interpolation_depth[-1] == 0:
            boundary = INTERPOLATION.search(source, pos)
            if not boundary:
                return
            pos = boundary.end()
            if boundary[0] == '"':
                interpolation_depth.pop()
            elif boundary[0] == "{":
                interpolation_depth[-1] = 1
            continue
        match = LEX.search(source, pos)
        if not match:
            return
        pos = match.end()
        token = match[0]
        if token.startswith("--"):
            continue
        if token == "/-":
            depth = 1
            for delimiter in COMMENT.finditer(source, pos):
                depth += 1 if delimiter[0] == "/-" else -1
                if not depth:
                    pos = delimiter.end()
                    break
            else:
                return
        elif match["hashes"] is not None:
            end = '"' + match["hashes"]
            close = source.find(end, pos)
            pos = len(source) if close == -1 else close + len(end)
        elif match["interpolated"] is not None:
            interpolation_depth.append(0)
        elif interpolation_depth and token in {"{", "}"}:
            interpolation_depth[-1] += 1 if token == "{" else -1
        else:
            yield token, match.start()


AUTOMATION = {"simp", "grind", "grind!", "grind?", "grind!?", "aesop", "instance", "default_instance"}
DECL_MODIFIERS = {"private", "public", "protected", "meta", "noncomputable", "unsafe", "partial", "nonrec"}
NAME_PART = re.compile(r"(?:[^\W\d][\w'!?]*|«[^»]+»)")
DECLARATIONS = {"axiom", "theorem", "lemma", "def", "abbrev", "opaque", "instance",
                "class", "structure", "inductive"}
COMMANDS = DECLARATIONS | DECL_MODIFIERS | {"in", "end", "namespace", "section", "open", "attribute", "example"}


def attribute_list(tokens, start):
    """Read attribute heads, skipping their arguments and nested delimiters."""
    heads = []
    depth = 0
    at_head = True
    for i in range(start, len(tokens)):
        token = tokens[i]
        if depth == 0:
            if token == "]":
                return heads, i + 1
            if token == ",":
                at_head = True
                continue
            if at_head and token not in {"local", "scoped"}:
                local = i > start and tokens[i - 1] in {"local", "scoped"}
                heads.append((token.strip("«»"), local))
                at_head = False
        if token in {"(", "[", "@[", "{", "⟨"}:
            depth += 1
        elif token in {")", "]", "}", "⟩"}:
            depth -= 1
    return heads, len(tokens)


def lean_names(tokens, start):
    """Read consecutive Lean names, including quoted and qualified components."""
    i = start
    while i < len(tokens) and NAME_PART.fullmatch(tokens[i]):
        # These keywords start or terminate commands, and cannot be bare target names.
        if tokens[i] in COMMANDS:
            break
        parts = [tokens[i].strip("«»")]
        i += 1
        while i + 1 < len(tokens) and tokens[i] == "." and NAME_PART.fullmatch(tokens[i + 1]):
            parts.append(tokens[i + 1].strip("«»"))
            i += 2
        yield ".".join(parts)


def megatheorem_context(source):
    tokens = [word for word, _ in lean_tokens(source)]
    scopes = []
    names = {}
    attributes = {}
    for i, word in enumerate(tokens):
        if word == "namespace":
            scopes.append(next(lean_names(tokens, i + 1), ""))
        elif word == "section":
            scopes.append("")
        elif word == "end" and scopes:
            scopes.pop()
        elif word == "attribute":
            attributes[i] = ".".join(filter(None, scopes))
        elif word in DECLARATIONS:
            name = next(lean_names(tokens, i + 1), "")
            if name.startswith("_root_."):
                names[name.removeprefix("_root_.")] = word
            elif name:
                names[".".join(filter(None, [*scopes, name]))] = word
    return names, attributes


def targets_axiom(target, namespace, names):
    if target.startswith("_root_."):
        return names.get(target.removeprefix("_root_.")) == "axiom"
    while namespace:
        candidate = namespace + "." + target
        if candidate in names:
            return names[candidate] == "axiom"
        namespace = namespace.rpartition(".")[0]
    if target in names:
        return names[target] == "axiom"
    # An opened namespace can make an axiom available under a shorter name.
    return any(kind == "axiom" and name.endswith("." + target) for name, kind in names.items())


def lean_findings(source, core, attribute_scopes, names):
    lexed = list(lean_tokens(source))
    tokens = [word for word, _ in lexed]
    for i, (word, offset) in enumerate(lexed):
        issues = []
        if word in {"sorry", "admit", "unsafe", "implemented_by", "native_decide"}:
            issues.append(word)
        elif word == "axiom" and attribute_scopes is None:
            issues.append(word)
        elif word == "import" and i + 1 < len(tokens):
            module = i + 1
            if tokens[module] == "all":
                issues.append("import all")
                module += 1
            if core and module < len(tokens):
                name = next(lean_names(tokens, module), "")
                root = name.split(".")[0]
                if root in {"Papers", "Conjectures", "ComparatorChallenges", "GAC"}:
                    issues.append("core import")
                if name == "Mathlib":
                    issues.append("bare Mathlib import")
        elif word == "@[" or (word == "attribute" and tokens[i + 1:i + 2] == ["["]):
            heads, end = attribute_list(tokens, i + (1 if word == "@[" else 2))
            issues.extend(name for name, _ in heads if name in {"csimp", "extern"})
            automation = {name for name, local in heads if not local and name in AUTOMATION}
            if attribute_scopes is not None and automation:
                if word == "@[":
                    while end < len(tokens) and tokens[end] in DECL_MODIFIERS:
                        end += 1
                    on_axiom = tokens[end:end + 1] == ["axiom"]
                else:
                    on_axiom = any(targets_axiom(target, attribute_scopes[i], names)
                                   for target in lean_names(tokens, end))
                if on_axiom:
                    issues.extend(f"axiom {name}" for name in sorted(automation))
        for issue in issues:
            yield issue, source.count("\n", 0, offset) + 1


def check_modules():
    local = ROOT / "FormalChem"
    upstream = ROOT / UPSTREAM / "Chemlib"
    require(upstream.is_dir(), "missing chemlib dependency, run lake resolve-deps")
    for path in sorted(local.rglob("*.lean")):
        relative = path.relative_to(local)
        require(not (upstream / relative).exists(), f"duplicate module: {relative}")
    require(not list(lean_tokens((ROOT / "FormalChem.lean").read_text())),
            "FormalChem.lean must be an empty facade")


def check_lean_sources(git_files, proved_files, registered):
    core = ROOT / "FormalChem"
    vendor = ROOT / "vendor/openai-math-persistence/lean"
    sources = {ROOT / p for p in git_files if p.suffix == ".lean" and p.parts[0] != "roadmap"}
    for name in ("FormalChem", "Papers", "Conjectures", "ComparatorChallenges"):
        sources.update((ROOT / name).rglob("*.lean"))
    sources.update(vendor.rglob("*.lean"))
    sources.update(proved_files)
    sources.add(ROOT / "FormalChem.lean")
    mega = ROOT / UPSTREAM / "Chemlib/Megatheorems"
    sources.update(mega.rglob("*.lean"))
    axioms = dict.fromkeys(registered, "axiom")
    local_names = {}
    attribute_scopes = {}
    for path in sources:
        if path.is_relative_to(mega) and path.resolve().is_relative_to(ROOT) and path.is_file():
            declared, attribute_scopes[path] = megatheorem_context(path.read_text(encoding="utf-8"))
            axioms.update((name, kind) for name, kind in declared.items() if kind == "axiom")
            local_names[path] = declared
    good = True
    for path in sorted(sources):
        if not path.resolve().is_relative_to(ROOT) or not path.is_file():
            print(f"[lean-source] {path.relative_to(ROOT)}:1")
            good = False
            continue
        core_source = path.is_relative_to(core) or path == ROOT / "FormalChem.lean"
        proof_source = (path in proved_files or core_source or path.is_relative_to(vendor)
                        or path.is_relative_to(mega))
        for token, line in lean_findings(path.read_text(encoding="utf-8"), core_source,
                                         attribute_scopes.get(path), axioms | local_names.get(path, {})):
            if token in {"sorry", "admit"} and not proof_source:
                continue
            print(f"[{token}] {path.relative_to(ROOT)}:{line}")
            good = False
    return good


PRIVATE_NAME = re.compile(r"^(?:DECISIONS\.md|OPEN_QUESTIONS\.md|\.env|.*\.(?:pem|key)|.*git-credentials.*)$")
REDACTIONS = {
    "private-key": rb"-----BEGIN " rb"(?:[A-Z0-9]+ )*PRIVATE KEY-----",
    "token": rb"(?:gh[pousr]" rb"_[A-Za-z0-9]+|github" rb"_pat_[A-Za-z0-9_]+|sk" rb"-[A-Za-z0-9_-]{16,})",
    "local-path": rb"/(?:home|Users|mnt)/[A-Za-z0-9._-]+/",
    "thread-link": rb"(?:t3" rb"-thread://|mcp:" rb"launch:)",
}


def check_hygiene(paths):
    rules = [(name, re.compile(pattern)) for name, pattern in REDACTIONS.items()]
    good = True
    for path in paths:
        if PRIVATE_NAME.fullmatch(path.name):
            print(f"[private-filename] {path}:1")
            good = False
        file = ROOT / path
        if file.is_symlink():
            stream = io.BytesIO(os.fsencode(os.readlink(file)))
        elif file.is_file():
            stream = file.open("rb")
        else:
            print(f"[unreadable-file] {path}:1")
            good = False
            continue
        with stream as lines:
            for line_no, line in enumerate(lines, 1):
                for name, rule in rules:
                    if rule.search(line):
                        print(f"[{name}] {path}:{line_no}")
                        good = False
    return good


def verify_kernel(entries):
    commands = []
    for entry in entries.values():
        if entry["status"] == "proved":
            args = ["--profile", entry["axioms"]]
            groups = entry["verified_declarations"]
        elif entry["status"] == "statement_audited":
            args = ["--check-statement"]
            groups = entry["audited_declarations"]
        else:
            continue
        for group in groups:
            cmd = [ROOT / "scripts/verify_axioms.sh", *args, group["module"], *group["declarations"]]
            commands.append(cmd)

    def audit(cmd):
        return subprocess.run(cmd, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

    good = True
    with ThreadPoolExecutor(max_workers=min(4, os.cpu_count() or 2)) as pool:
        # Replay each group's combined output in registry order, even after a failure.
        for result in pool.map(audit, commands):
            sys.stdout.buffer.write(result.stdout)
            sys.stdout.buffer.flush()
            if result.returncode:
                good = False
    return good


def main():
    parser = argparse.ArgumentParser(description=__doc__, epilog=(
        "Run python3 -B scripts/self_test_ci.py to exercise the checks with isolated faults "
        "(--fast for static checks only)."))
    parser.add_argument("--skip-axioms", action="store_true", help="run only static checks")
    args = parser.parse_args()
    files = subprocess.check_output(["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z"],
                                    cwd=ROOT)
    paths = sorted({Path(os.fsdecode(p)) for p in files.split(b"\0") if p})
    check_modules()
    hashes_ok = check_statement_hashes()
    if not check_hygiene(paths) or not hashes_ok:
        return 1
    print("Statement hashes passed.", flush=True)
    print("Public hygiene passed.", flush=True)
    good = True
    registered = registry_entries(ROOT / REGISTRY)
    entries, proved_files = validate_entries()
    print("Registry, metadata and toolchain passed.", flush=True)
    if check_lean_sources(paths, proved_files, registered):
        print("Lean source scan passed.", flush=True)
    else:
        good = False
    for filename in ("STATEMENTS.md", "PROOFS.md"):
        try:
            check_table(ROOT / "docs" / filename, entries, filename == "PROOFS.md")
        except (OSError, ValueError) as exc:
            print(f"[sync] docs/{filename}: {exc}", flush=True)
            good = False
    if good:
        from audit import check_audit
        check_audit(ROOT, entries, kernel=not args.skip_axioms)
    if not args.skip_axioms and not verify_kernel(entries):
        good = False
    return 0 if good else 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, KeyError, yaml.YAMLError, subprocess.CalledProcessError) as error:
        sys.exit(f"[audit] {error}")
