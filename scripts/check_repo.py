#!/usr/bin/env python3
"""Check FormalChem metadata, public indices, source policy and Lean declarations."""

import argparse
from collections import Counter
import gzip
import hashlib
import io
import json
import os
import re
import subprocess
import sys
import tempfile
import time
import tomllib
import zlib
from pathlib import Path, PurePosixPath

import yaml

ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = Path(".lake/packages/chemlib")
REGISTRY = UPSTREAM / "Chemlib/Megatheorems/registry.yaml"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def registry_path(root=ROOT):
    """Locate the upstream declaration registry across the v0.34 schema move."""
    root = Path(root)
    legacy = root / REGISTRY
    if legacy.is_file():
        return legacy
    current = root / UPSTREAM / "formalization.yaml"
    if current.is_file():
        return current
    return legacy
DOMAINS = [
    "Foundations", "Structure", "QuantumChemistry", "Thermodynamics", "StatisticalMechanics",
    "Kinetics", "SurfaceAndCatalysis", "Electrochemistry", "MaterialsAndSolidState",
    "OrganicAndInorganic", "Biochemistry", "Dynamics",
    "AnalyticalChemistry", "PolymerAndSoftMatter", "ChemicalEngineering",
    "SpectroscopyAndPhotochemistry", "NuclearAndRadiochemistry",
    "ComputationalChemistry", "EnvironmentalAndGeochemistry", "Composition",
    "Meta",
]
TRACKS = {"paper", "conjecture", "comparator"}
IDENT_PART = r"[A-Za-z_][A-Za-z0-9₀-₉_'!?]*"
IDENTIFIER = re.compile(rf"{IDENT_PART}(?:\.{IDENT_PART})*")
FINGERPRINT_LOCK = Path("scripts/statement_fingerprints.json")
FINGERPRINT_FORMAT = "lean_expr_ast_v1"
DEPTHS = ("L0_mathematical_foundation", "L1_constitutive",
          "L2_reduced_derivation", "L3_first_principles")
MIN_TEXT_LEN = 15


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique_entries(pairs):
    entries = dict(pairs)
    require(len(entries) == len(pairs), "duplicate key in lock")
    return entries


def load_fingerprint_lock():
    try:
        lock = json.loads((ROOT / FINGERPRINT_LOCK).read_bytes(), object_pairs_hook=unique_entries)
        require(isinstance(lock, dict) and type(lock.get("schema_version")) is int
                and lock["schema_version"] == 1 and lock.get("format") == FINGERPRINT_FORMAT
                and isinstance(lock.get("fingerprints"), dict), "invalid fingerprint schema")
    except (OSError, ValueError) as exc:
        raise ValueError(f"[statement-fingerprint] {FINGERPRINT_LOCK}: {exc}") from exc
    return lock["fingerprints"]


def check_fingerprints(actual, update):
    path = ROOT / FINGERPRINT_LOCK
    if update:
        previous = {}
        if path.is_file():
            try:
                old = json.loads(path.read_bytes(), object_pairs_hook=unique_entries)
                if isinstance(old, dict) and isinstance(old.get("fingerprints"), dict):
                    previous = old["fingerprints"]
            except (OSError, ValueError):
                pass
        added = len(actual.keys() - previous.keys())
        removed = len(previous.keys() - actual.keys())
        changed = sum(1 for k in actual.keys() & previous.keys() if actual[k] != previous[k])
        lock = {"schema_version": 1, "format": FINGERPRINT_FORMAT, "fingerprints": actual}
        path.write_text(json.dumps(lock, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        print(f"Updated {FINGERPRINT_LOCK} ({len(actual)} fingerprints: "
              f"+{added} added, ~{changed} changed, -{removed} removed).", flush=True)
        return
    expected = load_fingerprint_lock()
    for name in sorted(actual.keys() | expected.keys()):
        require(name in actual and name in expected and actual[name] == expected[name],
                f"[statement-fingerprint] mismatch: {name}")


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


def substantive(value):
    return isinstance(value, str) and len(value.strip()) >= MIN_TEXT_LEN


def is_active_local(entry):
    return entry["status"] == "proved" and (
        entry["path"].startswith("FormalChem/")
        or entry.get("proof_path", "").startswith("FormalChem/")
        or entry["path"] == "FormalChem.lean")


def active_local(entries):
    return {key for key, entry in entries.items() if is_active_local(entry)}


def check_semantic_metadata(entries, rows, pre_audit=False):
    metadata = load_yaml(ROOT / "catalog/semantic_metadata.yaml").get("entries")
    require(isinstance(metadata, dict) and metadata.keys() == active_local(entries),
            "semantic metadata must cover exactly the active local entries")
    depths = Counter()
    for key, item in metadata.items():
        require(isinstance(item, dict) and nonempty(item.get("record_id")),
                f"invalid semantic record_id: {key}")
        if pre_audit and key not in rows and item == {"record_id": "pending"}:
            print(f"Pending semantic record: {key}")
            continue
        depth = item.get("derivation_depth")
        require(depth in DEPTHS, f"invalid derivation_depth: {key}")
        depths[depth] += 1
        require(any(item.get("primary_theorem") in group["declarations"]
                    for group in entries[key]["verified_declarations"]), f"invalid primary_theorem: {key}")
        require(substantive(item.get("rationale")), f"missing or brief rationale: {key}")
        caveats = item.get("caveats")
        require(isinstance(caveats, list) and all(substantive(c) for c in caveats), f"invalid caveats: {key}")
        if pre_audit and key not in rows:
            print(f"Pending semantic record: {key}")
            continue
        row = rows.get(key)
        require(row and item["record_id"] == row["record_id"], f"semantic record_id mismatch: {key}")
        if not pre_audit:
            require(row["verdict"] in ("verified_faithful", "verified_with_caveats"),
                    f"active entry needs revision: {key}")
        if row["verdict"] == "verified_with_caveats":
            require(caveats, f"missing caveats: {key}")
            # Every v2 caveated record has a validated list. Legacy rows have no such field.
            require("caveats" not in row or row["caveats"] == caveats, f"caveats mismatch: {key}")
        elif row["verdict"] == "verified_faithful":
            require(not caveats, f"unexpected caveats: {key}")
    print("Derivation depth: " + ", ".join(f"{d[:2]}={depths[d]}" for d in DEPTHS), flush=True)
    return metadata


def check_expert_review_queue(entries):
    queue = load_yaml(ROOT / "catalog/expert_review_queue.yaml")
    upstream_path = ROOT / UPSTREAM / "formalization.yaml"
    upstream = None
    if upstream_path.exists():
        sources = load_yaml(upstream_path).get("entries")
        require(isinstance(sources, list), "invalid upstream entries")
        upstream = {}
        for entry in sources:
            require(isinstance(entry, dict) and nonempty(entry.get("id")), "invalid upstream entry")
            require(entry["id"] not in upstream, f"duplicate upstream ID: {entry['id']}")
            upstream[entry["id"]] = entry

    seen = set()
    reviewed = 0
    for field, repo, catalog in (("formalchem_targets", "FormalChem/FormalChem", entries),
                                 ("upstream_chemlib_targets", "FormalChem/chemlib", upstream)):
        targets = queue.get(field)
        require(isinstance(targets, list) and targets, f"expected nonempty {field}")
        for target in targets:
            require(isinstance(target, dict) and nonempty(target.get("id")), f"invalid target in {field}")
            key = target["id"]
            require(key not in seen, f"duplicate expert review ID: {key}")
            seen.add(key)
            require(target.get("repo") == repo and nonempty(target.get("domain")),
                    f"invalid expert review repo or domain: {key}")
            if catalog is not None:
                require(key in catalog, f"unknown expert review ID in {repo}: {key}")
                require(catalog[key].get("status") == "proved"
                        and catalog[key].get("domain") == target["domain"],
                        f"unproved or mismatched expert review target: {key}")
            require(target.get("priority_tier") in ("P0_flagship", "P1_hub"),
                    f"invalid expert review priority: {key}")
            require(substantive(target.get("selection_rationale")), f"invalid selection_rationale: {key}")
            status = target.get("status")
            require(status in ("queued", "assigned", "reviewed"), f"invalid expert review status: {key}")
            require({"reviewer", "reviewed_commit", "verdict"} <= target.keys(),
                    f"missing expert review fields: {key}")
            reviewer, commit, verdict = target["reviewer"], target["reviewed_commit"], target["verdict"]
            require(reviewer is None if status == "queued" else nonempty(reviewer),
                    f"invalid reviewer for {status} target: {key}")
            if status == "reviewed":
                require(nonempty(commit) and re.fullmatch("[0-9a-f]{40}", commit),
                        f"invalid reviewed_commit: {key}")
                require(verdict in ("verified_faithful", "verified_with_caveats", "needs_revision"),
                        f"invalid expert review verdict: {key}")
                reviewed += 1
            else:
                require(commit is None and verdict is None, f"premature expert review result: {key}")

    print(f"Expert review queue: {reviewed}/{len(seen)} reviewed "
          f"({len(queue['formalchem_targets'])} local, {len(queue['upstream_chemlib_targets'])} upstream)")
    return queue


def check_policy():
    stale = ("待核定", "not stored in this repository", "no such records are stored",
             "没有保存此类记录", "没有保存这些审查的公共记录", "ChemPaperLib", "vendor/")
    for name in ("docs/AI-POLICY.md", "docs/zh-CN/AI-POLICY.md",
                 "docs/DEPRECATION_POLICY.md", "docs/zh-CN/DEPRECATION_POLICY.md"):
        require((ROOT / name).is_file(), f"missing policy: {name}")
        content = (ROOT / name).read_text(encoding="utf-8").strip()
        if name.endswith("DEPRECATION_POLICY.md"):
            require(len(content) >= 200, f"brief policy: {name}")
        text = " ".join(content.casefold().split())
        for phrase in stale:
            require(phrase.casefold() not in text, f"policy drift in {name}: {phrase}")


def identifier(value):
    return isinstance(value, str) and IDENTIFIER.fullmatch(value) is not None


def registry_entries(path):
    data = load_yaml(path)
    # Chemlib v0.34 folded its declaration catalog into formalization.yaml and
    # removed the retired Megatheorems registry.  There are no active
    # megatheorem axioms in that schema.
    if data.get("project") == "chemlib" and "megatheorems" not in data:
        require(isinstance(data.get("entries"), list), "expected entries list")
        return {}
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


def canonical_path(value):
    if not nonempty(value) or "\\" in value or "\0" in value:
        return False
    path = PurePosixPath(value)
    return bool(path.parts) and not path.is_absolute() and ".." not in path.parts and str(path) == value


def canonical_id_from_path(path):
    """Return the stable catalog identifier derived from a FormalChem source path."""
    value = str(path).removeprefix("FormalChem/")
    if value.endswith(".lean"):
        value = value[:-len(".lean")]
    return value.replace("/", ".")


def check_canonical_ids(entries):
    """Require canonical IDs for active entries without changing immutable IDs."""
    catalog_ids = set(entries)
    canonical_ids = set()
    active = 0
    for key, entry in entries.items():
        if not is_active_local(entry):
            continue
        active += 1
        canonical = entry.get("canonical_id")
        expected = canonical_id_from_path(entry["path"])
        require(isinstance(canonical, str) and canonical and canonical == expected,
                f"invalid canonical_id: {key}")
        require(canonical not in canonical_ids and canonical not in catalog_ids,
                f"duplicate or colliding canonical_id: {canonical}")
        canonical_ids.add(canonical)
    print(f"Canonical IDs: {len(canonical_ids)}/{active} active entries, "
          f"{len(canonical_ids)} unique, 0 collisions", flush=True)


def entry_path(value):
    require(canonical_path(value), "expected canonical relative path")
    result = ROOT / value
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
        "lean_version": pin[2], "toolchain": pin[1], "domains": DOMAINS,
    }.items():
        require(data.get(key) == expected, f"invalid {key}")
    require(isinstance(data.get("entries"), list), "expected entries list")
    entries = {}
    proved_files = set()
    proved_decls = set()
    core_paths = set()
    support_files = set()
    primary_files = set()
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
        require(entry["path"] != "FormalChem.lean", f"FormalChem.lean cannot be an entry path: {key}")
        if entry["kind"] == "core_library":
            require(entry["path"].startswith("FormalChem/") and entry["path"].endswith(".lean")
                    and "proof_path" not in entry, f"invalid core_library path: {key}")
            require(entry["path"] not in core_paths, f"duplicate core_library path: {entry['path']}")
            core_paths.add(entry["path"])
        if "proof_path" in entry:
            require(status == "proved" and path.is_file(),
                    "proof_path requires a proved statement file")
            proof_path = entry_path(entry["proof_path"])
            require(proof_path.is_file(), "expected proof_path to name a Lean file")
            primary_files.add(proof_path.resolve())
        primary_files.add(path.resolve())
        support = entry.get("support_paths", [])
        require(isinstance(support, list), f"invalid support_paths: {key}")
        if support:
            require(is_active_local(entry), f"support_paths require a local proved entry: {key}")
        for name in support:
            helper = entry_path(name)
            require(name.startswith("FormalChem/") and helper.suffix == ".lean"
                    and helper.is_file() and helper.resolve() == helper,
                    f"invalid support path: {name}")
            require(helper not in support_files, f"duplicate support path: {name}")
            support_files.add(helper)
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
                files = lean_files(proof_path)
                proved_files.update(files)
            files.update(ROOT / name for name in support)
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
            if status == "proved":
                require(proved_decls.isdisjoint(names),
                        f"duplicate verified declaration across entries: {key}")
                proved_decls.update(names)
    for helper in support_files:
        require(helper not in primary_files and primary_files.isdisjoint(helper.parents),
                f"support path overlaps entry: {helper.relative_to(ROOT)}")
    check_canonical_ids(entries)
    return entries, proved_files | support_files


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


def lean_tokens(source, *, header=False):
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
            if header and source.startswith(("/-!", "/--"), match.start()):
                yield source[match.start():match.start() + 3], match.start()
                return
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


def lean_imports(source, *, core_path=None):
    """Yield one qualified module per import, independently of physical lines."""
    tokens = iter(lean_tokens(source, header=True))
    item = next(tokens, None)
    native_module = item and item[0] == "module"
    while item:
        word, offset = item
        if word in {"module", "prelude", "public", "private", "meta"}:
            item = next(tokens, None)
            continue
        if word != "import":
            # Preserve the module doc check without imposing Mathlib's copyright template.
            if core_path and native_module:
                require(word == "/-!", f"expected module doc after imports: {core_path}")
            return
        item = next(tokens, None)
        import_all = False
        while item and item[0] in {"public", "meta", "all"}:
            import_all |= item[0] == "all"
            item = next(tokens, None)
        if not item or item[0] in COMMANDS or not NAME_PART.fullmatch(item[0]):
            return
        if item[0] == "import":
            continue
        parts = [item[0].strip("«»")]
        item = next(tokens, None)
        while item and item[0] == ".":
            item = next(tokens, None)
            require(item and NAME_PART.fullmatch(item[0]), "incomplete import")
            parts.append(item[0].strip("«»"))
            item = next(tokens, None)
        yield parts, import_all, offset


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


def lean_names(tokens, start, *, strip_quotes=True):
    """Read consecutive Lean names, including quoted and qualified components."""
    i = start
    while i < len(tokens) and NAME_PART.fullmatch(tokens[i]):
        # These keywords start or terminate commands, and cannot be bare target names.
        if tokens[i] in COMMANDS:
            break
        parts = [tokens[i].strip("«»") if strip_quotes else tokens[i]]
        i += 1
        while i + 1 < len(tokens) and tokens[i] == "." and NAME_PART.fullmatch(tokens[i + 1]):
            parts.append(tokens[i + 1].strip("«»") if strip_quotes else tokens[i + 1])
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


def lean_findings(source, core_path, attribute_scopes, names, forbid_bare_tactic):
    for parts, import_all, offset in lean_imports(source, core_path=core_path):
        line = source.count("\n", 0, offset) + 1
        if import_all:
            yield "import all", line
        if core_path and parts[0] in {"Papers", "Conjectures", "ComparatorChallenges", "GAC"}:
            yield "core import", line
        if core_path and parts == ["Mathlib"]:
            yield "bare Mathlib import", line
        if core_path and forbid_bare_tactic and parts == ["Mathlib", "Tactic"]:
            yield "bare Mathlib.Tactic import", line
    if core_path:
        for match in re.finditer(r"\b(stage[123]_[a-z0-9_]+|KT[123]\b|CAT-[A-Z]+-\d+)\b", source):
            yield "process marker", source.count("\n", 0, match.start()) + 1
    lexed = list(lean_tokens(source))
    tokens = [word for word, _ in lexed]
    plain = [word.strip("«»") for word in tokens]
    for i, (word, offset) in enumerate(lexed):
        issues = []
        if plain[i] in {"sorry", "admit", "unsafe", "implemented_by", "native_decide",
                        "sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}:
            issues.append(plain[i])
        elif (plain[i] == "Lean" and i + 2 < len(plain) and plain[i + 1] == "."
              and plain[i + 2] in {"ofReduceBool", "trustCompiler"}):
            issues.append("Lean." + plain[i + 2])
        elif plain[i] == "decide":
            j = i + 1
            while j + 1 < len(plain) and plain[j] in {"+", "-"}:
                if plain[j:j + 2] == ["+", "native"]:
                    issues.append("decide +native")
                    break
                j += 2
        elif word == "axiom" and attribute_scopes is None:
            issues.append(word)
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


def check_line_limits(limit):
    require(type(limit) is int and limit > 0, "hard_max_file_lines must be a positive integer")
    for path in sorted((ROOT / "FormalChem").rglob("*.lean")):
        name = path.relative_to(ROOT).as_posix()
        with path.open(encoding="utf-8") as source:
            count = sum(1 for _ in source)
        require(count <= limit, f"line limit: {name}: {count} > {limit}")


def check_physical_scope(*, require_five=False):
    """Require one module-docstring Physical Scope section per core file."""
    files = sorted((ROOT / "FormalChem").rglob("*.lean"))
    require(len(files) == 308, f"expected 308 FormalChem Lean files, found {len(files)}")
    sections = {}
    for path in files:
        source = path.read_text(encoding="utf-8")
        comments = re.findall(r"/-!.*?-/", source, re.S)
        physical = [heading for comment in comments
                    for heading in re.findall(r"^##\s+physical\s+scope\b.*$", comment, re.I | re.M)]
        model = [heading for comment in comments
                 for heading in re.findall(r"^##\s+model\s+assumptions\b.*$", comment, re.I | re.M)]
        require(len(physical) == 1,
                f"expected exactly one Physical Scope heading in {path.relative_to(ROOT)}")
        require(not model,
                f"forbidden Model assumptions heading in {path.relative_to(ROOT)}")
        require(physical[0] == "## Physical Scope",
                f"Physical Scope heading must be exact in {path.relative_to(ROOT)}")
        matches = [comment for comment in comments
                   if re.findall(r"^## Physical Scope\s*$", comment, re.M)]
        require(len(matches) == 1,
                f"expected one module-docstring Physical Scope section in {path.relative_to(ROOT)}")
        sections[path.relative_to(ROOT).as_posix()] = matches[0]
    if require_five:
        import docs_build
        structures = docs_build.Structures()
        require(len(structures.rows) == 102, f"premise structure count is {len(structures.rows)}, expected 102")
        require(len(structures.witnesses) == len(structures.rows),
                f"premise witness count is {len(structures.witnesses)}, expected {len(structures.rows)}/{len(structures.rows)}")
        for row in structures.rows:
            comment = sections.get(row["file"])
            require(comment is not None, f"missing Physical Scope for premise file: {row['file']}")
            tail = comment.split("## Physical Scope", 1)[1]
            bullets = re.findall(r"^\s*[-*+]\s+\S", tail, re.M)
            require(len(bullets) >= 5, f"Physical Scope needs five bullets: {row['fqn']}")


def check_readme_registry_parity(entries):
    """Keep the two front pages synchronized with registry-derived counts."""
    active = active_local(entries)
    expected = {
        "active entries": len(active),
        "theorems": sum(len(group["declarations"])
                        for key, entry in entries.items() if key in active
                        for group in entry["verified_declarations"]),
        "modules": len(list((ROOT / "FormalChem").rglob("*.lean"))),
    }
    try:
        import docs_build
    except ModuleNotFoundError:
        from scripts import docs_build
    expected["premise structures"] = len(docs_build.Structures().rows)
    patterns = {
        "README.md": {
            "active entries": r"\|\s*Active catalog entries\s*\|\s*\*\*([\d,]+)\*\*",
            "theorems": r"\|\s*Registered theorems\s*\|\s*\*\*([\d,]+)\*\*",
            "modules": r"all\s+\*\*([\d,]+)\s*/\s*[\d,]+\*\*[^\n]*(?:library modules)",
            "premise structures": r"\|\s*Witnessed premise structures\s*\|\s*\*\*([\d,]+)\*\*",
        },
        "README.zh-CN.md": {
            "active entries": r"\|\s*活跃目录条目\s*\|\s*\*\*([\d,]+)\*\*",
            "theorems": r"\|\s*登记定理\s*\|\s*\*\*([\d,]+)\*\*",
            "modules": r"全部\s+\*\*([\d,]+)\s*/\s*[\d,]+\*\*[^\n]*库模块",
            "premise structures": r"\|\s*有见证的前提结构体\s*\|[^\n]*?\*\*([\d,]+)\s*/",
        },
    }
    for name, page_patterns in patterns.items():
        path = ROOT / name
        require(path.is_file(), f"missing front page: {name}")
        text = path.read_text(encoding="utf-8")
        for label, pattern in page_patterns.items():
            matches = re.findall(pattern, text)
            require(matches and (label == "modules" or len(matches) == 1),
                    f"front-page {label} count missing or ambiguous: {name}")
            actuals = [int(value.replace(",", "")) for value in matches]
            require(all(actual == expected[label] for actual in actuals),
                    f"front-page {label} mismatch in {name}: {actuals} != {expected[label]}")
    print("README/registry parity: active entries, theorems, modules and premise structures passed",
          flush=True)


def check_docgen_pin_guard():
    """Keep the docgen lock on the same Chemlib revision as the project lock."""
    def chemlib(path):
        data = json.loads(path.read_text(encoding="utf-8"))
        rows = [row for row in data.get("packages", []) if row.get("name") == "chemlib"]
        require(len(rows) == 1, f"invalid Chemlib pin in {path}")
        return rows[0].get("rev"), rows[0].get("inputRev")
    root_manifest = ROOT / "lake-manifest.json"
    docgen_manifest = ROOT / "tools/docgen/lake-manifest.json"
    if not root_manifest.is_file() or not docgen_manifest.is_file():
        return
    root_pin = chemlib(root_manifest)
    docgen_pin = chemlib(docgen_manifest)
    require(docgen_pin == root_pin, "docgen Chemlib pin drift")

def check_modules(entries=None):
    if entries is None:
        entries, _ = validate_entries()
    local = ROOT / "FormalChem"
    upstream = ROOT / UPSTREAM / "Chemlib"
    require(upstream.is_dir(), "missing chemlib dependency, run lake resolve-deps")
    registered = {entry["path"] for entry in entries.values()}
    registered.update(entry["proof_path"] for entry in entries.values() if "proof_path" in entry)
    registered.update(name for entry in entries.values() for name in entry.get("support_paths", []))
    imports = []
    for path in sorted(local.rglob("*.lean")):
        relative = path.relative_to(local)
        require(not (upstream / relative).exists(), f"duplicate module: {relative}")
        name = path.relative_to(ROOT).as_posix()
        require(name in registered, f"unregistered module: {name}")
        module = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        imports.append(f"public import {module}")
    require((ROOT / "FormalChem.lean").read_text(encoding="utf-8").splitlines()
            == ["module", "", *sorted(imports)],
            "FormalChem.lean must contain only module and sorted public imports of all local modules")


def check_lean_sources(git_files, proved_files, registered, forbid_bare_tactic):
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
        for token, line in lean_findings(path.read_text(encoding="utf-8"),
                                         path.relative_to(ROOT) if core_source else None,
                                         attribute_scopes.get(path), axioms | local_names.get(path, {}),
                                         forbid_bare_tactic):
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


TYPE_INDEX = Path("catalog/type_index.json.gz")


def gzip_payload(path, data=None):
    try:
        if data is None:
            data = path.read_bytes()
        require(data.startswith(b"\x1f\x8b"), f"invalid gzip: {path}")
        return gzip.decompress(data)
    except (OSError, EOFError, zlib.error) as exc:
        raise ValueError(f"invalid gzip: {path}") from exc


def check_type_index(path):
    from kernel import type_index_bytes

    require(path.is_file() and not path.is_symlink(), f"[type-index] missing or linked {TYPE_INDEX}")
    payload = gzip_payload(path)
    message = f"[type-index] stale {TYPE_INDEX}, run python3 -B scripts/kernel.py --type-index"
    require(payload == type_index_bytes(), message)
    # A local regeneration must not mask a stale committed index in CI.
    if path == ROOT / TYPE_INDEX and ("CI" in os.environ or "GITHUB_ACTIONS" in os.environ):
        committed = subprocess.check_output(["git", "show", f"HEAD:{TYPE_INDEX}"], cwd=ROOT)
        require(gzip_payload(TYPE_INDEX, committed) == payload, message)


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
        elif path.suffix.lower() == ".gz" and file.is_file():
            stream = io.BytesIO(gzip_payload(file))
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


EXPR_AST = r"""
import Lean
open Lean

-- Escape strings so the node separator ';' never appears inside an atom.
private def astEsc (s : String) : String :=
  (Json.escape s).replace ";" "\\u003b"

-- A name is a sequence of typed components, including numeric components.
private def astName : Name → String
  | .anonymous => "a"
  | .str p s => astName p ++ ".\"" ++ astEsc s ++ "\""
  | .num p n => astName p ++ "." ++ toString n

private def astLevel (params : List Name) : Level → Except String String
  | .zero => pure "zero"
  | .succ u => do return s!"succ({← astLevel params u})"
  | .max u v => do return s!"max({← astLevel params u},{← astLevel params v})"
  | .imax u v => do return s!"imax({← astLevel params u},{← astLevel params v})"
  | .param n => do
    let some i := params.idxOf? n | throw "undeclared universe parameter"
    return s!"param({i})"
  | .mvar _ => throw "unresolved universe metavariable"

private def astBinder : BinderInfo → String
  | .default => "default"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instImplicit"

-- Encode a DAG in left-to-right postorder. Only normalized nodes determine IDs;
-- structural memoization accelerates traversal without exposing kernel sharing.
private structure AstState where
  memo : Std.HashMap ExprStructEq Nat := {}
  ids : Std.HashMap String Nat := {}
  nodes : Array String := #[]

private partial def astExpr (params : List Name) (e : Expr) :
    StateT AstState (Except String) Nat := do
  if let some id := (← get).memo[ExprStructEq.mk e]? then return id
  let visit := astExpr params
  let node ← match e with
    | .bvar i => pure s!"bvar {i}"
    | .sort l => do pure s!"sort {← astLevel params l}"
    | .const n ls => do
      let levels ← (ls.mapM (astLevel params) : Except String (List String))
      pure s!"const {astName n} [{String.intercalate "," levels}]"
    | .app f a => do pure s!"app {← visit f} {← visit a}"
    | .lam _ t b bi => do pure s!"lam _ {astBinder bi} {← visit t} {← visit b}"
    | .forallE _ t b bi => do pure s!"forallE _ {astBinder bi} {← visit t} {← visit b}"
    | .letE _ t v b nd => do pure s!"letE _ {nd} {← visit t} {← visit v} {← visit b}"
    | .lit (.natVal n) => pure s!"lit natVal {n}"
    | .lit (.strVal s) => pure ("lit strVal \"" ++ astEsc s ++ "\"")
    | .proj n i a => do pure s!"proj {astName n} {i} {← visit a}"
    | .fvar _ => throw "free variable in kernel type"
    | .mvar _ => throw "metavariable in kernel type"
    | .mdata _ b => return ← visit b
  let id := (← get).ids.getD node (← get).nodes.size
  modify fun s =>
    let s := { s with memo := s.memo.insert ⟨e⟩ id }
    if id < s.nodes.size then s
    else { s with ids := s.ids.insert node id, nodes := s.nodes.push node }
  return id

private def typeAst (params : List Name) (type : Expr) : Elab.Command.CommandElabM String := do
  match (astExpr params type).run {} with
  | .error msg => throwError "{msg}"
  | .ok (root, s) =>
    return s!"lean_expr_ast_v1 {params.length} {root} " ++ String.intercalate ";" s.nodes.toList
"""

KERNEL = EXPR_AST + r"""

private def owner (env : Environment) (name : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? name
  env.header.moduleNames[idx.toNat]?

-- Recognize only the ordinary real order and zero, not arbitrary local instances.
private def positiveGuard (ty : Expr) (reals : List Nat) : Bool := Id.run do
  unless ty.isAppOfArity `LT.lt 4 do return false
  let args := ty.getAppArgs
  unless args[0]!.isConstOf `Real && args[1]!.isConstOf `Real.instLT do return false
  let .bvar idx := args[3]!.consumeMData | return false
  let zero := args[2]!.consumeMData
  unless reals.contains idx && zero.isAppOfArity `OfNat.ofNat 3 do return false
  let zs := zero.getAppArgs
  return zs[1]!.rawNatLit? == some 0 && zs[2]!.isAppOfArity `Zero.toOfNat0 2 &&
    zs[2]!.appArg!.isConstOf `Real.instZero

private partial def witnesses (target : Name) (type : Expr) (reals : List Nat := []) : Bool := Id.run do
  let t := type.consumeMData
  if t.isAppOf target then return true
  if t.isAppOfArity `Nonempty 1 then return t.appArg!.consumeMData.isAppOf target
  if t.isAppOfArity `And 2 then
    return witnesses target t.appFn!.appArg! reals || witnesses target t.appArg! reals
  let shifted := reals.map (· + 1)
  if t.isAppOfArity `Exists 2 then
    if t.appFn!.appArg!.consumeMData.isAppOf target then return true
    let .lam _ _ body _ := t.appArg!.consumeMData | return false
    return witnesses target body shifted
  match t with
  | .letE _ _ value body _ => return witnesses target (body.instantiate1 value) reals
  | .forallE _ dom body _ =>
    let d := dom.consumeMData
    if d.isConstOf `Real then return witnesses target body (0 :: shifted)
    if d.isConstOf `Nat || d.isConstOf `Int || positiveGuard d reals then
      return witnesses target body shifted
    return false
  | _ => return false

private def checkProfile (env : Environment) (name : Name) (mega : Bool)
    (active : List String) : Elab.Command.CommandElabM (Array Name) := do
  let axs ← collectAxioms name
  for ax in axs do
    if [`sorryAx, `Lean.ofReduceBool, `Lean.trustCompiler].contains ax then
      throwError "{name} depends on forbidden axiom {ax}"
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      let some origin := owner env ax | throwError "missing defining module for {ax}"
      unless mega && active.contains s!"{ax}\t{origin}" do
        throwError "{name} depends on unapproved axiom {ax} from {origin}"
  return axs

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let dir := (← IO.getEnv "FORMALCHEM_AUDIT_DIR").get!
  let readLines := fun (file : String) => IO.FS.lines (System.FilePath.mk dir / file)
  let active := (← readLines "active").toList
  let expected := (← readLines "modules").map String.toName
  let mega := (← readLines "mega").map String.toName
  let suffixes ← readLines "suffixes"
  let declarations ← readLines "declarations"
  let mut registered : NameSet := {}
  for line in declarations do
    let [mode, _, decl] := line.splitOn "\t" | throwError "invalid declaration request"
    if mode != "statement" then registered := registered.insert decl.toName
  let ast ← IO.FS.Handle.mk (System.FilePath.mk dir / "ast") .write
  let api ← IO.FS.Handle.mk (System.FilePath.mk dir / "api") .write
  let mut theorems := 0
  let mut structures : NameSet := {}
  let mut checked := 0
  if !expected.isEmpty then
    let mut seen : NameSet := {}
    for (name, info) in env.constants.map₁ do
      let some origin := owner env name | continue
      unless (`FormalChem).isPrefixOf origin do continue
      seen := seen.insert origin
      if !isPrivateName name && isStructure env name then
        if let .str _ short := name then
          if suffixes.any (fun suffix => short.endsWith suffix) then
            structures := structures.insert name
      match info with
      | .axiomInfo _ => throwError "forbidden local axiom {name} in {origin}"
      | .thmInfo _ | .defnInfo _ | .opaqueInfo _ => pure ()
      | _ => continue
      if isPrivateName name then continue
      discard <| checkProfile env name (mega.contains name) active
      checked := checked + 1
      if info matches .thmInfo _ then
        theorems := theorems + 1
        if registered.contains name then
          ast.putStrLn (name.toString ++ "\t" ++ (← typeAst info.levelParams info.type))
        else if !env.isProjectionFn name then
          if let some ranges ← Lean.findDeclarationRanges? name then
            let p := ranges.selectionRange.pos
            api.putStrLn (toJson [origin.toString, name.toString, toString p.line, toString p.column]).compress
    for m in expected do
      unless seen.contains m do throwError "no owned constants in {m}"
    for m in seen do
      unless expected.contains m do throwError "unexpected owned module {m}"
    if checked == 0 then throwError "no public declarations checked"
    api.putStrLn (toString theorems)
    api.flush
    ast.flush
  let mut count := 0
  for line in declarations do
    let [mode, mod, decl] := line.splitOn "\t" | throwError "invalid declaration request"
    let name := decl.toName
    let some info := env.find? name | throwError "unknown declaration {name}"
    let some origin := owner env name | throwError "missing defining module for {name}"
    unless origin == mod.toName do throwError "{name} is defined in {origin}, expected {mod}"
    if mode == "statement" then
      IO.println s!"[statement] {name}"
    else
      unless info matches .thmInfo _ do throwError "{name} is not a theorem"
      let axs ← checkProfile env name (mode == "megatheorems") active
      if expected.isEmpty then IO.println s!"[{mode}] {name} {axs}"
    count := count + 1
  let mut bound := 0
  for line in ← readLines "witnesses" do
    let [mod, target, decl] := line.splitOn "\t" | throwError "invalid witness request"
    let name := decl.toName
    let goal := target.toName
    unless structures.contains goal do throwError "unexpected witness target {goal}"
    structures := structures.erase goal
    let some info := env.find? name | throwError "unknown witness {name}"
    unless isStructure env goal && owner env goal == some mod.toName &&
        owner env name == some mod.toName && !isPrivateName name do
      throwError "invalid witness owner or visibility: {name} for {goal} in {mod}"
    unless witnesses goal info.type do throwError "invalid witness type: {name} for {goal}"
    bound := bound + 1
  for goal in structures do
    throwError "missing public witness for {goal}"
  IO.println s!"Kernel: {expected.size} modules, {checked} constants, {count} declarations, {bound} witnesses"
"""


def read_fingerprints(stream, declarations):
    expected = {name for mode, _, name in declarations if mode != "statement"}
    actual = {}
    for line in stream:
        raw, _, ast = line.removesuffix(b"\n").partition(b"\t")
        name = raw.decode()
        require(name not in actual and ast.startswith(FINGERPRINT_FORMAT.encode() + b" "),
                f"[statement-fingerprint] invalid AST output: {name}")
        actual[name] = hashlib.sha256(ast).hexdigest()
    require(actual.keys() == expected,
            f"[statement-fingerprint] kernel declaration mismatch: {sorted(expected ^ actual.keys())}")
    return actual


def report_api(path, registered, stats):
    # Generated lemmas may inherit a parent declaration's source range. Match
    # both the selection position and the actual theorem/lemma name at that site.
    *candidates, total = path.read_bytes().splitlines()
    by_module = {}
    for line in candidates:
        module, name, row, column = json.loads(line)
        by_module.setdefault(module, []).append((name, int(row), int(column)))
    public = set()
    for module, locations in by_module.items():
        source = ROOT.joinpath(*module.split(".")).with_suffix(".lean").read_text(encoding="utf-8")
        lines = source.split("\n")
        offsets = [0]
        for line in lines:
            offsets.append(offsets[-1] + len(line) + 1)
        selected = {}
        for name, row, column in locations:
            if 1 <= row <= len(lines):
                selected.setdefault(offsets[row - 1] + column, []).append(name)
        tokens = list(lean_tokens(source))
        words = [word for word, _ in tokens]
        for i, (_, offset) in enumerate(tokens):
            if offset in selected and i and words[i - 1] in ("theorem", "lemma"):
                short = next(lean_names(words, i), "").removeprefix("_root_.")
                raw_short = next(lean_names(words, i, strip_quotes=False), "").removeprefix("_root_.")
                forms = {f for f in (short, raw_short) if f}
                for name in selected[offset]:
                    if any(name == f or name.endswith("." + f) for f in forms):
                        public.add(name)
    internal = int(total) - registered - len(public)
    require(internal >= 0, f"negative internal theorem count: {internal}")
    print(f"Public API: {registered} registered, {len(public)} unregistered explicit theorems, "
          f"{internal} generated/internal theorems", flush=True)
    if stats:
        for name in sorted(public):
            print(f"  {name}")


def kernel_probe(modules, declarations, witnesses, active, *, stats=False):
    """Share one Lean invocation between the whole-tree and single-module interfaces."""
    from docs_build import LEDGER_SUFFIXES, Structures

    started = time.monotonic()
    premise_suffixes = list(LEDGER_SUFFIXES)
    premise_suffixes.extend(row["fqn"].rsplit(".", 1)[-1] for row in Structures().rows)
    premise_suffixes = sorted(set(premise_suffixes))
    imports = sorted(set(modules) | {m for _, m, _ in declarations})
    require(imports and all(identifier(m) for m in imports), "invalid Lean module")
    source = "".join(f"import {m}\n" for m in imports) + KERNEL
    with tempfile.TemporaryDirectory() as folder:
        def write(name, rows):
            (Path(folder) / name).write_text("".join(line + "\n" for line in rows))

        write("modules", modules)
        write("mega", (name for mode, _, name in declarations if mode == "megatheorems"))
        write("suffixes", premise_suffixes)
        write("active", ("\t".join(row) for row in active.items()))
        write("declarations", ("\t".join(row) for row in declarations))
        write("witnesses", ("\t".join(row) for row in witnesses))
        env = dict(os.environ, FORMALCHEM_AUDIT_DIR=folder)
        result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, env=env,
                                input=source, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(result.stdout, end="", flush=True)
        summary = (rf"^Kernel: {len(modules)} modules, {'[1-9][0-9]*' if modules else '0'} constants, "
                   rf"{len(declarations)} declarations, {len(witnesses)} witnesses$")
        require(result.returncode == 0 and re.search(summary, result.stdout, re.M), "incomplete kernel audit")
        if modules:
            with (Path(folder) / "ast").open("rb") as stream:
                fingerprints = read_fingerprints(stream, declarations)
            if stats:
                report_api(Path(folder) / "api", len(fingerprints), stats)
            print(f"Batch probe including fingerprints: {time.monotonic() - started:.2f}s", flush=True)
            return fingerprints


def verify_kernel(entries, *, update=False, stats=False):
    import docs_build

    modules = sorted(".".join(p.relative_to(ROOT).with_suffix("").parts)
                     for p in (ROOT / "FormalChem").rglob("*.lean"))
    require(modules, "no local modules")
    declarations = []
    for entry in entries.values():
        if entry["status"] == "proved":
            mode, groups = entry["axioms"], entry["verified_declarations"]
        elif entry["status"] == "statement_audited":
            mode, groups = "statement", entry["audited_declarations"]
        else:
            continue
        for group in groups:
            module = group["module"]
            declarations.extend((mode, module, name) for name in group["declarations"])
    structures = docs_build.Structures()
    candidates = docs_build.find_witnesses(structures)
    missing = {row["fqn"] for row in structures.rows} - candidates.keys()
    require(not missing, f"missing public witnesses: {sorted(missing)}")
    witnesses = [(row["file"].removesuffix(".lean").replace("/", "."), row["fqn"], candidates[row["fqn"]])
                 for row in structures.rows]
    fingerprints = kernel_probe(modules, declarations, witnesses, registry_entries(registry_path()),
                                stats=stats)
    check_fingerprints(fingerprints, update)
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False, epilog=(
        "Run python3 -B scripts/self_test_ci.py to exercise the checks with isolated faults "
        "(--fast for static checks only)."))
    parser.add_argument("--skip-axioms", action="store_true", help="run only static checks")
    parser.add_argument("--pre-audit", action="store_true", help="list pending local audits outside CI")
    parser.add_argument("--stats", action="store_true", help="list unregistered public theorems")
    parser.add_argument("--update-fingerprints", action="store_true",
                        help="regenerate the registered theorem type lock outside CI")
    args = parser.parse_args()
    if "CI" in os.environ or "GITHUB_ACTIONS" in os.environ:
        if args.update_fingerprints:
            raise ValueError("--update-fingerprints is forbidden in CI")
        if args.pre_audit:
            raise ValueError("--pre-audit is forbidden in CI")
    require(not args.skip_axioms or not (args.update_fingerprints or args.stats),
            "--update-fingerprints and --stats require kernel checks")
    os.environ["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + os.environ["PATH"]
    files = subprocess.check_output(["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z"],
                                    cwd=ROOT)
    paths = sorted({Path(os.fsdecode(p)) for p in files.split(b"\0") if p})
    if not check_hygiene(paths):
        return 1
    print("Public hygiene passed.", flush=True)
    good = True
    registered = registry_entries(registry_path())
    entries, proved_files = validate_entries()
    check_expert_review_queue(entries)
    check_modules(entries)
    check_readme_registry_parity(entries)
    check_docgen_pin_guard()
    with (ROOT / "formalchem.toml").open("rb") as stream:
        quality = tomllib.load(stream)["quality"]
    if quality.get("require_five_point_physical_scope_for_core", False):
        check_physical_scope(require_five=True)
    elif quality.get("require_five_point_model_assumptions_for_core", False):
        # Retained for historical snapshots before the v0.12.0 gate rename.
        pass
    forbid_bare_tactic = quality["require_zero_bare_mathlib_tactic_import"]
    require(type(forbid_bare_tactic) is bool, "require_zero_bare_mathlib_tactic_import must be boolean")
    require(forbid_bare_tactic, "bare Mathlib.Tactic imports must be forbidden")
    require(quality["hard_max_file_lines"] <= 800, "hard file limit must not exceed 800")
    check_line_limits(quality["hard_max_file_lines"])
    print("Registry, metadata and toolchain passed.", flush=True)
    if check_lean_sources(paths, proved_files, registered, forbid_bare_tactic):
        print("Lean source scan passed.", flush=True)
    else:
        good = False
    for filename in ("STATEMENTS.md", "PROOFS.md"):
        try:
            check_table(ROOT / "docs" / filename, entries, filename == "PROOFS.md")
        except (OSError, ValueError) as exc:
            print(f"[sync] docs/{filename}: {exc}", flush=True)
            good = False
    if not good:
        return 1
    from audit import check_audit
    # Fingerprint regeneration is a local preflight before the separate audit
    # ledger migration commit lands in the next wave.
    audit_preflight = args.pre_audit or args.update_fingerprints
    rows = check_audit(ROOT, entries, kernel=not args.skip_axioms, pre_audit=audit_preflight)
    if not args.skip_axioms:
        verify_kernel(entries, update=args.update_fingerprints, stats=args.stats)
        check_type_index(ROOT / TYPE_INDEX)
    check_semantic_metadata(entries, rows, audit_preflight)
    check_policy()
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, KeyError, yaml.YAMLError, subprocess.CalledProcessError) as error:
        sys.exit(f"[audit] {error}")
