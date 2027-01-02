"""Forward semantic-audit engine for the compacted v0.20.0 ledger."""
import hashlib, io, json, os, re, subprocess, tomllib
from functools import lru_cache
from pathlib import Path
import yaml
from check_repo import (active_local, canonical_path, lean_imports, nonempty, substantive,
                        lean_tokens, megatheorem_context, unique_entries)

REGISTRY, MIRROR = "docs/SEMANTIC_AUDIT.md", "docs/zh-CN/SEMANTIC_AUDIT.md"
MANIFEST, URL = "lake-manifest.json", "https://github.com/FormalChem/chemlib.git"
COMPACT_BASELINE = "588c7f89163edf6151b4032ed2d89b0ca8a24887"
ARCHIVED_LEDGER_SHA256 = "02a50d915642b7eb018ae9579630d456f71a4b5e74a5908bd779681943a08d98"
BASELINE_RECORD = "SA-BASELINE-COMPACT-v1"
BASELINE_FIELDS = {"record_id", "audit_kind", "baseline_commit", "archived_ledger_sha256",
                   "carried_records_count"}
VERDICTS = ("verified_faithful", "verified_with_caveats", "needs_revision")
BLOCK = re.compile(rb"^```ya?ml[ \t]*\n(.*?)^```[ \t]*$", re.M | re.S)
RECORD_ID_LINE = re.compile(rb"^record_id:[ \t]+\S", re.M)
WATCH_CONFIG = {MANIFEST, "lean-toolchain"}
DEPS_FIELDS = {
    "record_id", "audit_kind", "migration_type", "source_commit", "migration_commit",
    "upstream_repo", "upstream_from_rev", "upstream_from_commit", "upstream_to_rev",
    "upstream_to_commit", "toolchain_before", "toolchain_after", "toolchain_before_sha256",
    "toolchain_after_sha256", "manifest_before_sha256", "manifest_after_sha256",
    "catalog_pin_before", "catalog_pin_after", "formalization_before_sha256",
    "formalization_after_sha256", "statement_fingerprints_before_sha256",
    "statement_fingerprints_after_sha256", "changed_fingerprint_declarations",
    "changed_local_files", "changed_watched_upstream_files", "upstream_audit_sha256",
    "upstream_catalog_sha256"}
AUDITOR_PREFIX = re.compile(
    r"(?:(?P<openai>g[p]t|openai|codex)|(?P<google>gem[i]ni|google)|"
    r"clau[d]e|deepseek|kimi|qwen|llama|grok|minimax)(?=$|[._ -]|\d)")
AUTHOR_FIELDS = {"author_kind", "generating_model_family", "generating_model_families"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest() if data is not None else None


ARCHIVE_BEGIN = "<!-- generated:archive:begin -->"
ARCHIVE_END = "<!-- generated:archive:end -->"


def _ledger_bytes(data, shard, actual=None):
    """Expand a semantic ledger and its SHA-256-bound archive shards."""
    text = data.decode("utf-8")
    if ARCHIVE_BEGIN not in text:
        require(ARCHIVE_END not in text, "invalid archive markers")
        return data
    require(text.count(ARCHIVE_BEGIN) == 1 and text.count(ARCHIVE_END) == 1,
            "invalid archive markers")
    before, rest = text.split(ARCHIVE_BEGIN, 1)
    manifest, after = rest.split(ARCHIVE_END, 1)
    require(not BLOCK.findall(after.encode()), "YAML fence after archive end")
    rows, listed = [], set()
    for line in manifest.splitlines():
        if not line.startswith("|") or "Shard" in line:
            continue
        cells = [cell.strip() for cell in line.strip().strip("|").split("|")]
        if len(cells) != 3 or set(cells) == {""} or all(set(c) <= {"-", ":"} for c in cells):
            continue
        rel, count, sha = cells
        require(re.fullmatch(r"[0-9a-f]{64}", sha), f"invalid archive shard digest: {rel}")
        require(re.fullmatch(r"[0-9]+", count), f"invalid archive shard count: {rel}")
        rel_path = Path(rel)
        require(not rel_path.is_absolute() and rel_path.name == rel and rel_path.suffix == ".md",
                f"invalid archive shard path: {rel}")
        shard_bytes = shard(rel)
        require(shard_bytes is not None and hashlib.sha256(shard_bytes).hexdigest() == sha,
                f"archive shard SHA-256 mismatch: {rel}")
        recorded = sum(1 for block in BLOCK.findall(shard_bytes)
                       if RECORD_ID_LINE.search(block))
        require(recorded == int(count),
                f"archive shard record count mismatch: {rel} (declared {count}, found {recorded})")
        rows.append((rel, shard_bytes.decode("utf-8")))
        require(rel not in listed, f"duplicate archive shard: {rel}")
        listed.add(rel)
    require(rows, "missing archive shard manifest")
    actual = set() if actual is None else set(actual)
    require(actual == listed, f"unlisted archive shards: {sorted(actual ^ listed)}")
    blocks = BLOCK.findall(before.encode("utf-8"))
    require(blocks and BASELINE_RECORD.encode() in blocks[0],
            "missing baseline record")
    baseline = b"```yaml\n" + blocks[0] + b"\n```\n"
    active = b"\n".join(b"```yaml\n" + block + b"\n```" for block in blocks[1:])
    archived = "\n".join(text for _, text in sorted(rows)).encode("utf-8")
    return baseline + archived + (b"\n" + active if active else b"")


def load_ledger_bytes(root):
    """Read the active ledger, expanding a strictly validated shard manifest."""
    root = Path(root)
    path = root / REGISTRY
    data = path.read_bytes()
    def read_shard(rel):
        target = root / "docs/audit_archive" / rel
        archive = (root / "docs/audit_archive").resolve()
        require(target.resolve().is_relative_to(archive), f"archive path traversal: {rel}")
        return target.read_bytes() if target.is_file() else None
    archive_dir = root / "docs/audit_archive"
    actual = {p.name for p in archive_dir.glob("*.md")} if archive_dir.is_dir() else set()
    require(not actual or ARCHIVE_BEGIN in data.decode("utf-8"), "missing archive markers")
    return _ledger_bytes(data, read_shard, actual)


def ledger_at(root, rev):
    """Read a ledger at a Git revision, preserving the current loader contract."""
    root = Path(root)
    if rev is None:
        return load_ledger_bytes(root)
    data = blob(root, rev, REGISTRY)
    text = data.decode("utf-8")
    if ARCHIVE_BEGIN not in text:
        return data
    def read_shard(rel):
        result = subprocess.run(["git", "-C", str(root), "show", f"{rev}:docs/audit_archive/{rel}"],
                                stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
        return result.stdout if result.returncode == 0 else None
    tree = tree_blobs(root, rev)
    actual = {Path(path).name for path in tree if path.startswith("docs/audit_archive/")
              and path.endswith(".md")}
    return _ledger_bytes(data, read_shard, actual)


class Loader(getattr(yaml, "CSafeLoader", yaml.SafeLoader)):
    def construct_mapping(self, node, deep=False):
        mapping = super().construct_mapping(node, deep)
        require(len(mapping) == len(node.value), "duplicate YAML key")
        return mapping


class Stale(ValueError):
    """Current catalog or watched-file drift, eligible for local pre-audit."""


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


@lru_cache(None)
def blob(repo, rev, path, missing_ok=False):
    if rev is None:
        return (Path(repo) / path).read_bytes()
    result = subprocess.run(["git", "-C", str(repo), "cat-file", "blob", f"{rev}:{path}"],
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if result.returncode:
        require(missing_ok, f"missing audit blob: {rev}:{path}")
        return None
    return result.stdout


@lru_cache(None)
def is_ancestor(repo, older, newer):
    for rev in (older, newer):
        require(isinstance(rev, str) and re.fullmatch("[0-9a-f]{40}", rev), f"invalid audit commit {rev}")
    if older == newer:
        return True
    result = subprocess.run(["git", "-C", str(repo), "merge-base", "--is-ancestor", older, newer],
                            stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
    require(result.returncode in (0, 1), result.stderr.decode().strip() or "merge-base failed")
    return result.returncode == 0


@lru_cache(None)
def changed(repo, start, end):
    if start is None or start == end:
        return set()
    raw = git(repo, "diff", "--no-renames", "--name-only", "-z", start, end)
    return {p for p in raw.decode().split("\0") if p}


@lru_cache(None)
def tree_blobs(repo, rev):
    result = {}
    for item in git(repo, "ls-tree", "-r", "-z", rev).split(b"\0"):
        if item:
            meta, _, path = item.partition(b"\t")
            _mode, kind, sha = meta.split()
            if kind == b"blob":
                result[os.fsdecode(path)] = sha.decode()
    return result


def worktree_matches(repo, rev, path):
    expected, file = tree_blobs(repo, rev).get(path), Path(repo) / path
    if expected is None or not file.is_file():
        return False
    data = file.read_bytes()
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == expected


def unchanged(repo, path, start, end, *, worktree=True):
    if path in changed(repo, start, end):
        raise Stale(f"stale watched file: {path}")
    if worktree and not worktree_matches(repo, end, path):
        raise Stale(f"stale watched file: {path}")


def inventory(data):
    entries = yaml.load(data, Loader=Loader)["entries"]
    result = {entry["id"]: entry for entry in entries}
    require(len(result) == len(entries), "duplicate catalog entry")
    return result


def upstream_package(data):
    manifest = json.loads(data)
    require(manifest.get("packagesDir") == ".lake/packages"
            and manifest.get("lakeDir") in (None, ".lake"), "invalid manifest package directory")
    packages = [p for p in manifest["packages"] if p["name"] == "chemlib"]
    require(len(packages) == 1, "invalid chemlib dependency")
    pkg, rev = packages[0], packages[0].get("rev")
    require(pkg.get("type") == "git" and pkg.get("url") == URL and pkg.get("subDir") is None
            and pkg.get("configFile") == "lakefile.toml" and pkg.get("manifestFile") == MANIFEST
            and pkg.get("inherited") is False and isinstance(rev, str)
            and re.fullmatch("[a-f0-9]{40}", rev), "invalid chemlib dependency")
    return pkg


def upstream_rev(data):
    return upstream_package(data)["rev"]


def release_commit(upstream, pin, *, offline=False):
    tag = "refs/tags/" + pin
    if subprocess.run(["git", "-C", str(upstream), "show-ref", "--verify", "--quiet",
                       tag]).returncode == 0:
        require(git(upstream, "cat-file", "-t", tag).strip() == b"tag", "expected annotated tag")
        return git(upstream, "rev-parse", tag + "^{commit}").decode().strip()
    require(not offline, f"offline audit requires local chemlib tag {pin}")
    peeled = tag + "^{}"
    remote = git(upstream, "ls-remote", "--exit-code", "--tags", URL, tag, peeled)
    refs = {name: sha for sha, name in (line.split() for line in remote.decode().splitlines())}
    require(tag in refs and peeled in refs, f"missing annotated tag {pin}")
    return refs[peeled]


def current_dependency(root, upstream, *, offline=False):
    root, upstream = Path(root), Path(upstream)
    for base, label in ((root, ""), (upstream, "upstream ")):
        require(not os.path.lexists(base / "lakefile.lean"),
                f"competing {label}lakefile.lean shadows lakefile.toml")
        require((base / "lakefile.toml").is_file(), f"missing {label}lakefile.toml")
        require(not os.path.lexists(base / ".lake/package-overrides.json"),
                "package-overrides.json is forbidden during audit")
    url_map = os.environ.get("LAKE_PKG_URL_MAP", "").strip()
    if url_map:
        try:
            parsed = json.loads(url_map)
        except ValueError as exc:
            raise ValueError("LAKE_PKG_URL_MAP override is forbidden during audit") from exc
        require(parsed == {}, "LAKE_PKG_URL_MAP override is forbidden during audit")
    config = tomllib.loads((root / "lakefile.toml").read_text())
    deps = [dep for dep in config["require"] if dep["name"] == "chemlib"]
    require(len(deps) == 1 and deps[0].get("git") == URL
            and not any(k in deps[0] for k in ("path", "dir", "subDir", "scope")),
            "invalid lakefile chemlib dependency")
    pin = deps[0].get("rev")
    package = upstream_package((root / MANIFEST).read_bytes())
    catalog_pin = yaml.load((root / "formalization.yaml").read_bytes(), Loader=Loader)["upstream_rev"]
    require(nonempty(pin) and pin == catalog_pin == package["inputRev"],
            "inconsistent chemlib pin in lakefile, catalog or manifest")
    if re.fullmatch("[a-f0-9]{40}", pin):
        resolved = pin
    else:
        git(upstream, "check-ref-format", "refs/tags/" + pin)
        resolved = release_commit(upstream, pin, offline=offline)
    require(resolved == package["rev"], "chemlib pin does not resolve to manifest revision")
    require(git(upstream, "rev-parse", "HEAD").decode().strip() == resolved,
            "chemlib checkout does not match manifest")
    require((upstream / "lakefile.toml").read_bytes() == blob(upstream, resolved, "lakefile.toml"),
            "modified upstream lakefile.toml")
    return resolved


def check_record(row):
    rid, auditors = row.get("record_id"), row.get("auditors")
    require(isinstance(auditors, dict) and len(auditors) == 2, f"expected two auditors: {rid}")
    votes = auditors.values()
    require(all(vote in VERDICTS for vote in votes), f"invalid auditor vote: {rid}")
    require(max(votes, key=VERDICTS.index) == row.get("verdict"), f"invalid joint verdict: {rid}")
    names, count = row.get("audited_declarations"), row.get("audited_declarations_count")
    require(isinstance(names, list) and all(isinstance(n, str) for n in names)
            and type(count) is int and len(set(names)) == len(names) == count,
            f"invalid audited declarations: {rid}")
    paths = row.get("watched_files")
    require(isinstance(paths, list) and paths and all(map(canonical_path, paths))
            and len(set(paths)) == len(paths), f"invalid watch set: {rid}")
    return set(names)


def internal_imports(source):
    for parts, _, _ in lean_imports(source):
        if parts[0] in {"FormalChem", "Chemlib"} and len(parts) > 1:
            require(all(re.fullmatch(r"[\w'!?]+", part) for part in parts), "invalid import")
            yield "/".join(parts) + ".lean"


def import_graph(root, upstream):
    return {path.relative_to(repo).as_posix(): set(internal_imports(path.read_text()))
            for repo, folder in ((Path(root), "FormalChem"), (Path(upstream), "Chemlib"))
            for path in (repo / folder).rglob("*.lean")}


@lru_cache(None)
def graph_at(root, upstream, root_rev):
    """Import graph at a historical root commit and its pinned upstream commit."""
    upstream_pin = upstream_rev(blob(root, root_rev, MANIFEST))
    graph = {}
    for repo, rev, folder in ((root, root_rev, "FormalChem"), (upstream, upstream_pin, "Chemlib")):
        sources = {path: oid for path, oid in tree_blobs(repo, rev).items()
                   if path.startswith(folder + "/") and path.endswith(".lean")}
        # Read one snapshot in a single Git process. Blob sizes delimit arbitrary source text.
        request = "".join(oid + "\n" for oid in sources.values()).encode()
        batch = io.BytesIO(subprocess.check_output(
            ["git", "-C", str(repo), "cat-file", "--batch"], input=request))
        for path, oid in sources.items():
            header = batch.readline().decode().split()
            require(len(header) == 3 and header[:2] == [oid, "blob"], f"missing audit blob: {path}")
            source = batch.read(int(header[2]))
            require(batch.read(1) == b"\n", f"incomplete audit blob: {path}")
            graph[path] = set(internal_imports(source.decode()))
    return graph


def closure(module, graph):
    pending, seen = [module], set()
    while pending:
        path = pending.pop()
        if path not in seen:
            require(path in graph, f"missing internal module: {path}")
            seen.add(path)
            pending.extend(graph[path])
    return seen


def required_files(entry, graph):
    required = closure(entry.get("proof_path", entry["path"]), graph) | WATCH_CONFIG
    for path in entry.get("support_paths", []):
        required.update(closure(path, graph))
    return required


def auditor_family(key):
    match = AUDITOR_PREFIX.match(key.lower()) if isinstance(key, str) else None
    require(match, f"unknown auditor family: {key}")
    return match.lastgroup or match[0]


def check_author_provenance(row):
    rid, provenance = row.get("record_id"), row.get("provenance")
    require(isinstance(provenance, dict) and len(AUTHOR_FIELDS.intersection(provenance)) == 1,
            f"expected one author source: {rid}")
    if "author_kind" in provenance:
        require(provenance["author_kind"] == "human", f"invalid author kind: {rid}")
        authors = set()
    elif "generating_model_family" in provenance:
        authors = {auditor_family(provenance["generating_model_family"])}
    else:
        values = provenance["generating_model_families"]
        require(isinstance(values, list) and values, f"invalid author families: {rid}")
        authors = {auditor_family(value) for value in values}
        require(len(authors) == len(values), f"duplicate author family: {rid}")
    auditors = row.get("auditors")
    require(isinstance(auditors, dict) and len(auditors) == 2, f"expected two auditors: {rid}")
    families = {auditor_family(name) for name in auditors}
    require(len(families) == 2, f"expected distinct auditor families: {rid}")
    require(authors.isdisjoint(families), f"author and auditor families overlap: {rid}")


def check_authors(row, required=True):
    provenance = row.get("provenance")
    if required or (isinstance(provenance, dict) and not AUTHOR_FIELDS.isdisjoint(provenance)):
        check_author_provenance(row)


def check_evidence(record):
    rid = record["record_id"]
    require("caveats" in record, f"missing caveats field: {rid}")
    caveats = record["caveats"]
    require(isinstance(caveats, list) and all(substantive(c) for c in caveats),
            f"missing or invalid caveats: {rid}")
    if record.get("audit_kind") == "promoted_entry":
        require(record.get("verdict") == "promoted" and caveats == [],
                f"invalid promoted verdict or caveats: {rid}")
        require(nonempty(record.get("promoted_to_upstream")),
                f"missing promoted_to_upstream: {rid}")
    elif record["verdict"] == "verified_with_caveats":
        require(bool(caveats), f"missing or invalid caveats: {rid}")
    elif record["verdict"] == "verified_faithful":
        require(caveats == [], f"unexpected caveats: {rid}")
    provenance, rev = record.get("provenance"), record.get("audited_commit")
    require(isinstance(provenance, dict) and provenance.get("independent_of_author") is True
            and isinstance(rev, str) and re.fullmatch("[0-9a-f]{40}", rev)
            and provenance.get("review_commit") == rev, f"invalid provenance: {rid}")


def check_entry(entry, module, names):
    actual = {n for g in entry["verified_declarations"] for n in g["declarations"]}
    if entry["status"] != "proved" or module != entry["path"] or actual != names:
        raise Stale(f"stale catalog: {entry['id']}")


def ledger_rows(blocks):
    rows, versions, seen = {}, {}, set()
    for block in blocks:
        row = yaml.load(block, Loader=Loader)
        require(isinstance(row, dict), "invalid audit record")
        if row.get("audit_kind") not in ("catalog_entry", "infrastructure_module"):
            continue
        rid = row.get("record_id")
        match = re.fullmatch(r"(SA-.+)-v([1-9]\d*)", rid) if isinstance(rid, str) else None
        require(match and rid not in seen, f"invalid or duplicate record {rid}")
        seen.add(rid)
        entry_id = row.get("entry_id")
        if entry_id:
            require(match[1] == "SA-" + entry_id, f"mismatched record identity: {rid}")
        key, version = entry_id or match[1], int(match[2])
        require(versions.get(key) != version, f"ambiguous version: {rid}")
        if key not in versions or version > versions[key]:
            rows[key], versions[key] = row, version
    return rows


def baseline_rows(root):
    archived = ledger_at(root, COMPACT_BASELINE)
    require(digest(archived) == ARCHIVED_LEDGER_SHA256, "archived ledger digest mismatch")
    return ledger_rows(BLOCK.findall(archived))


def deps_side(root, rev, row, side, rev_pin, commit_pin):
    toolchain = blob(root, rev, "lean-toolchain")
    require(row.get(f"toolchain_{side}_sha256") == digest(toolchain), f"invalid toolchain_{side}_sha256")
    text = toolchain.decode().strip()
    require(nonempty(text) and row.get(f"toolchain_{side}") == text, f"invalid toolchain_{side}")
    manifest = blob(root, rev, MANIFEST)
    require(row.get(f"manifest_{side}_sha256") == digest(manifest), f"invalid manifest_{side}_sha256")
    package = upstream_package(manifest)
    require(package["rev"] == commit_pin and package["inputRev"] == rev_pin,
            f"invalid manifest pin: {side}")
    lake = tomllib.loads(blob(root, rev, "lakefile.toml").decode())
    deps = [dep for dep in lake.get("require", []) if dep.get("name") == "chemlib"]
    require(len(deps) == 1 and deps[0].get("rev") == rev_pin, f"invalid lakefile pin: {side}")
    formalization = blob(root, rev, "formalization.yaml")
    require(row.get(f"formalization_{side}_sha256") == digest(formalization),
            f"invalid formalization_{side}_sha256")
    catalog = yaml.load(formalization, Loader=Loader)
    require(row.get(f"catalog_pin_{side}") == rev_pin and catalog.get("upstream_rev") == rev_pin,
            f"invalid catalog pin: {side}")
    fingerprints = blob(root, rev, "scripts/statement_fingerprints.json")
    require(row.get(f"statement_fingerprints_{side}_sha256") == digest(fingerprints),
            f"invalid statement_fingerprints_{side}_sha256")
    return json.loads(fingerprints, object_pairs_hook=unique_entries)["fingerprints"]


def migration_watches(root, upstream, blocks):
    # Migration records are reconciled together at each dependency upgrade.
    # Later imports must not retroactively expand that historical watch set.
    if not blocks:
        return {}
    return watches_at(root, upstream, blocks[-1]["row"].get("migration_commit"))


def watches_at(root, upstream, rev):
    """Use only the catalog, import graph and explicit ledger watches at this commit."""
    require(isinstance(rev, str) and re.fullmatch("[0-9a-f]{40}", rev), "invalid migration commits")
    entries = inventory(blob(root, rev, "formalization.yaml"))
    graph = graph_at(root, upstream, rev)
    rows = ledger_rows(BLOCK.findall(ledger_at(root, rev)))
    return {key: required_files(entries[key], graph) | set(rows.get(key, {}).get("watched_files", ()))
            for key in active_local(entries)}


TRANSPORT = "FormalChemTest/MigrationV090Transport"
V090_SOURCE = "f12b0a59bd4e51f9cb59322a1f64b27a63426310"
V090_MIGRATION = "61eb9555dc5b4ce9a765692efbff15358613cb99"
V032_UPSTREAM = "b692c1ae3a817f96f6887b23e80be03739ebcc4a"
V100_TRANSPORT = "FormalChemTest/MigrationV100Transport"
V100_SOURCE = "3c3e60299b12af005aab0eb51773dff7f870401e"
# Updated after the first migration commit is finalized.  Keeping this as a
# named pin makes the v13 range explicit in the audit ledger.
V100_MIGRATION = "496b93fac0acd60821a3ff97c3f9f16dc20f0456"
V033_UPSTREAM = "7bf6c287fbfe9ef87839f99b2bacd54941943cee"
V110_SOURCE = "1a355a93e469f271d230b3289f8fc8bc3443cdbe"
V110_MIGRATION = "7a218e6e5559164711a0e9e61f3c56b3dcff0fcc"
V034_UPSTREAM = "3e221aaab48dbf0fa8a0c2eaddc34aca2aab4f15"
V110_TRANSPORT = "FormalChemTest/MigrationV110Transport"
V120_SOURCE = "a87b61af0511edc93adf8abd148279577d28de5b"
V120_MIGRATION = "440fd08899dc7712ec5eaf297cf4a26de35b24ca"
V035_UPSTREAM = "2ffd31331d6537e9400c9fcba73ebf379c160084"
TRANSPORTS = {12: TRANSPORT, 13: V100_TRANSPORT, 14: V110_TRANSPORT}


def transport_manifest(root, migration, before, after, transport=None):
    """Bind every changed name to its two locked ASTs and a distinct Lean theorem at M."""
    names = {n for n in before.keys() & after.keys() if before[n] != after[n]}
    if transport is None:
        require(not names, "missing registered transport")
        return {}
    data = blob(root, migration, transport + ".manifest.json", missing_ok=not names)
    if data is None and not names:
        return {}
    manifest = json.loads(data, object_pairs_hook=unique_entries)
    require(isinstance(manifest, dict) and manifest.keys() == names,
            "transport manifest declaration mismatch")
    if not names:
        return {}
    lean = blob(root, migration, transport + ".lean").decode()
    require(not any(word.strip("«»") in {"sorry", "sorryAx", "admit", "axiom"}
                    for word, _ in lean_tokens(lean)), "forbidden transport proof token")
    declarations, _ = megatheorem_context(lean)
    seen = set()
    for name, item in manifest.items():
        require(isinstance(item, dict) and set(item) == {"before_sha256", "after_sha256", "proof"}
                and item["before_sha256"] == before[name] and item["after_sha256"] == after[name],
                f"invalid transport fingerprints: {name}")
        proof = item["proof"]
        require(isinstance(proof, str) and proof.startswith(transport.replace("/", ".") + ".")
                and declarations.get(proof) == "theorem" and proof not in seen,
                f"invalid transport proof: {name}")
        seen.add(proof)
    return manifest


def affected_entries(root, upstream, source, migration, names, local, upstream_delta):
    """Include former imports, new imports and explicit watches on either side."""
    affected, owned = set(), set()
    changed_paths = local | upstream_delta
    for rev in (source, migration):
        entries = inventory(blob(root, rev, "formalization.yaml"))
        watches = watches_at(root, upstream, rev)
        for key, paths in watches.items():
            targets = {n for group in entries[key]["verified_declarations"]
                       for n in group["declarations"] if n in names}
            if targets or paths & changed_paths:
                affected.add(key)
            owned.update(targets)
    require(owned == set(names), "unowned transport declaration")
    return affected


# The v0.32.0 release renamed five structures and inlined the hypotheses of
# eight Prop wrappers in previously promoted modules. Their original names
# must still exist at promotion. No other missing declaration is exempt.
RENAMED_MODELS = {
    "AnalyticalChemistry.KineticMethodsOfAnalysis": "KineticAssayModel",
    "AnalyticalChemistry.QualityControlCharts": "ControlChartModel",
    "Biochemistry.EnzymeTemperatureOptimum": "EnzymeThermalModel",
    "Biochemistry.MetabolicControlAnalysis": "SteadyPathwayProfile",
    "Biochemistry.KineticProofreading": "ProofreadingModel",
    "StatisticalMechanics.TwoLevelSystem": "TwoLevelModel",
}
RENAMED_MODELS.update({
    "ChemicalEngineering.BubbleDewPoint": "BubbleDewSystem",
    "Dynamics.Brusselator": "BrusselatorParameters",
    "Kinetics.Autocatalysis": "AutocatalysisModel",
    "Kinetics.ReversibleFirstOrder": "ReversibleFirstOrderModel",
    "PolymerAndSoftMatter.GaussianChainSpring": "GaussianChainModel",
    "PolymerAndSoftMatter.OsmoticVirial": "OsmoticVirialModel",
    "PolymerAndSoftMatter.StokesEinstein": "StokesEinsteinModel",
    "QuantumChemistry.BrillouinTheorem": "HartreeFockSystem",
    "QuantumChemistry.PerturbationSeries": "PerturbationModel",
    "SpectroscopyAndPhotochemistry.EinsteinCoefficients": "EinsteinCoefficientSystem",
    "StatisticalMechanics.BrownianLangevin": "BrownianLangevinSystem",
    "Thermodynamics.FirstLawCycle": "CyclicProcessLaw",
    "Thermodynamics.VanDerWaals": "VanDerWaalsParameters",
    "OrganicAndInorganic.WadeMingosClusterRules": "WadeMingosClusterModel",
    "StatisticalMechanics.EinsteinSolid": "EinsteinSolidModel",
    "StatisticalMechanics.IsingChain": "IsingChainModel",
    "StatisticalMechanics.MicrocanonicalEnsemble": "MicrocanonicalEnsembleModel",
    "StatisticalMechanics.DebyeModel": "DebyeCrystal",
    "Electrochemistry.LiquidJunction": "LiquidJunctionSystem",
    "Electrochemistry.NernstEquation": "NernstEquationData",
    "Electrochemistry.NernstPlanck": "NernstPlanckSystem",
    "EnvironmentalAndGeochemistry.RadiativeForcing": "RadiativeForcingModel",
    "Kinetics.RRKMRate": "RRKMRateModel",
    "Kinetics.SensitivityControl": "SensitivityControlModel",
    "MaterialsAndSolidState.SommerfeldGas": "SommerfeldGasData",
    "MaterialsAndSolidState.WulffConstruction": "WulffSurfaceEnergy",
    "NuclearAndRadiochemistry.IsotopeAndStability": "IsotopeStabilityModel",
    "PolymerAndSoftMatter.FreelyJointedChain": "FreelyJointedChainModel",
    "PolymerAndSoftMatter.RouseDynamics": "RouseDynamicsModel",
    "PolymerAndSoftMatter.FloryExponent": "FloryExponentModel",
    "SpectroscopyAndPhotochemistry.KoopmansIonization": "KoopmansSystem",
    "SpectroscopyAndPhotochemistry.VibrationalNormalModes": "VibrationalModeSystem",
    "Thermodynamics.ClausiusInequality": "ClausiusCycleModel",
    "Thermodynamics.ActivityCoefficients": "ExcessGibbsDomain",
    "Thermodynamics.MaxwellRelations": "MaxwellRelationsDomain",
    "Structure.CoulsonFormula": "CoulsonModel",

})
INLINED_MODELS = {
    "AnalyticalChemistry.WeightedCalibrationRegression",
    "EnvironmentalAndGeochemistry.MetalSpeciation",
    "EnvironmentalAndGeochemistry.SolubilityProduct",
    "MaterialsAndSolidState.SolidStateDiffusion",
    "NuclearAndRadiochemistry.ComptonScatteringKinematics",
    "NuclearAndRadiochemistry.DeuteronBoundState",
    "PolymerAndSoftMatter.StepGrowth",
    "Thermodynamics.Thermochemistry",
}


def promoted_name(name, module):
    prefix = module.removesuffix(".lean").replace("/", ".") + "."
    domain = prefix.removeprefix("Chemlib.").rstrip(".")
    if name == prefix + "modelAssumptions_nonempty" and domain in INLINED_MODELS:
        return None
    helper = {
        "Biochemistry.MetabolicControlAnalysis": "steadyPathwayProfile_bridge",
        "ChemicalEngineering.BubbleDewPoint": "bubbleDewSystem_bridge",
        "Dynamics.DetailedBalance": "reversibleMarkovChain_bridge",
        "EnvironmentalAndGeochemistry.RadiativeForcing": "radiativeForcingModel_bridge",
        "Kinetics.Autocatalysis": "autocatalysisModel_bridge",
        "MaterialsAndSolidState.SolidStateDiffusion": "solidStateDiffusion_bridge",
        "PolymerAndSoftMatter.OsmoticVirial": "osmoticVirialModel_bridge",
        "PolymerAndSoftMatter.StokesEinstein": "stokesEinsteinModel_bridge",
    }.get(domain)
    if helper and name == prefix + "modelAssumptions_bridge":
        return prefix + helper
    model = RENAMED_MODELS.get(domain)
    if model:
        camel = "rrkmRateModel" if model == "RRKMRateModel" else model[0].lower() + model[1:]
        if name.startswith(prefix + "modelAssumptions_"):
            return prefix + camel + name.removeprefix(prefix + "modelAssumptions")
        if name.startswith(prefix + "ModelAssumptions."):
            return prefix + model + "." + name.removeprefix(prefix + "ModelAssumptions.")
    return name


def validate_deps_migrations(root, upstream, head, watches, rows, row_index, blocks,
                             *, promoted_by_commit=None):
    legacy_watches = watches
    ordered, previous = [], COMPACT_BASELINE
    for expected, item in enumerate(blocks, 1):
        index, row = item["index"], item["row"]
        require(set(row) == DEPS_FIELDS, f"invalid SA-MIGRATION-DEPS-v{expected} fields")
        require(row.get("record_id") == f"SA-MIGRATION-DEPS-v{expected}"
                and row.get("audit_kind") == "migration" and row.get("migration_type") == "deps"
                and row.get("upstream_repo") == "FormalChem/chemlib",
                f"invalid dependency migration at block {index + 1}")
        source, migration = row.get("source_commit"), row.get("migration_commit")
        require(all(isinstance(rev, str) and re.fullmatch("[0-9a-f]{40}", rev)
                    for rev in (source, migration)), "invalid migration commits")
        ancestry = git(root, "rev-parse", migration + "^{commit}",
                       migration + "^@").decode().splitlines()
        require(ancestry == [migration, source], "expected single migration parent")
        require(is_ancestor(root, previous, source), "out-of-order dependency migration")
        require(is_ancestor(root, migration, head), "dependency migration outside HEAD history")
        from_commit, to_commit = row.get("upstream_from_commit"), row.get("upstream_to_commit")
        require(all(isinstance(rev, str) and re.fullmatch("[0-9a-f]{40}", rev)
                    for rev in (from_commit, to_commit)), "invalid upstream migration commits")
        require(is_ancestor(upstream, from_commit, to_commit), "invalid upstream migration range")
        if expected == 15:
            require((source, migration, to_commit) == (V120_SOURCE, V120_MIGRATION, V035_UPSTREAM),
                    "unexpected v15 migration range")
        before = deps_side(root, source, row, "before", row.get("upstream_from_rev"), from_commit)
        after = deps_side(root, migration, row, "after", row.get("upstream_to_rev"), to_commit)
        expected_removed = (promoted_by_commit or {}).get(migration, set())
        require(after.keys() - before.keys() == set()
                and before.keys() - after.keys() == expected_removed,
                "added or removed statement fingerprints")
        require(row.get("changed_fingerprint_declarations")
                == sorted(n for n in after if n in before and before[n] != after[n]),
                "invalid changed_fingerprint_declarations")
        delta = {p for p in changed(root, source, migration) if p.startswith("FormalChem/")}
        bound_local = row.get("changed_local_files")
        require(isinstance(bound_local, dict) and set(bound_local) == delta,
                "incomplete changed_local_files")
        for path in sorted(delta):
            require(canonical_path(path), f"invalid changed_local_files path: {path}")
            hashes = {f"{side}_sha256": digest(data) for side, data in zip(
                ("before", "after"),
                (blob(root, rev, path, True) for rev in (source, migration)))}
            require(bound_local[path] == hashes
                    and hashes["before_sha256"] != hashes["after_sha256"],
                    f"invalid changed_local_files hashes: {path}")
        # v1–11 were reconciled together at v11. Later graphs must never
        # rewrite that scope, or a removed import would erase historical evidence.
        watches = legacy_watches if expected < 12 else watches_at(root, upstream, migration)
        watched_upstream = {p for paths in watches.values() for p in paths if p.startswith("Chemlib/")}
        upstream_delta = changed(upstream, from_commit, to_commit)
        changed_upstream = upstream_delta & watched_upstream
        bound_upstream = row.get("changed_watched_upstream_files")
        require(isinstance(bound_upstream, dict) and set(bound_upstream) == changed_upstream,
                "changed_watched_upstream_files set mismatch")
        for path in sorted(changed_upstream):
            require(canonical_path(path) and path.startswith("Chemlib/") and path.endswith(".lean"),
                    f"invalid changed_watched_upstream_files path: {path}")
            hashes = {f"{side}_sha256": digest(data) for side, data in zip(
                ("before", "after"),
                (blob(upstream, rev, path, True) for rev in (from_commit, to_commit)))}
            require(hashes["before_sha256"] != hashes["after_sha256"]
                    and bound_upstream[path] == hashes, f"unbound changed upstream file: {path}")
        require(row.get("upstream_audit_sha256")
                == digest(blob(upstream, to_commit, REGISTRY)), "unbound upstream_audit_sha256")
        require(row.get("upstream_catalog_sha256")
                == digest(blob(upstream, to_commit, "formalization.yaml")),
                "unbound upstream_catalog_sha256")
        required = {key for key, paths in watches.items() if paths & delta}
        if expected >= 12:
            if expected == 12:
                require((source, migration, to_commit) == (V090_SOURCE, V090_MIGRATION, V032_UPSTREAM),
                        "unexpected v12 migration range")
            manifest = transport_manifest(root, migration, before, after, TRANSPORTS.get(expected))
            if expected == 13:
                require((source, migration, to_commit) == (V100_SOURCE, V100_MIGRATION, V033_UPSTREAM),
                        "unexpected v13 migration range")
            if expected == 14:
                require((source, migration, to_commit) == (V110_SOURCE, V110_MIGRATION, V034_UPSTREAM),
                        "unexpected v14 migration range")
            required |= affected_entries(root, upstream, source, migration, manifest, delta, upstream_delta)
        for key in sorted(required):
            require(key in rows and row_index.get(key, -1) > index
                    and is_ancestor(root, migration, rows[key]["audited_commit"]),
                    f"missing post-migration audit: {key}")
            if expected >= 12:
                check_author_provenance(rows[key])
                check_evidence(rows[key])
        ordered.append({"index": index, "source_commit": source, "migration_commit": migration,
                        "upstream_from_commit": from_commit, "upstream_to_commit": to_commit,
                        "changed_local_files": delta,
                        "changed_watched_upstream_files": changed_upstream})
        previous = migration
    return ordered


def check_record_watches(root, upstream, head, current, watched, start, up_start, migrations):
    cursor, up_cursor = start, up_start
    for migration in migrations:
        if not is_ancestor(root, cursor, migration["source_commit"]):
            continue
        source, commit = migration["source_commit"], migration["migration_commit"]
        for path in sorted(watched):
            if path.startswith("Chemlib/"):
                unchanged(upstream, path, up_cursor, migration["upstream_from_commit"], worktree=False)
                if path not in migration["changed_watched_upstream_files"]:
                    unchanged(upstream, path, migration["upstream_from_commit"],
                              migration["upstream_to_commit"], worktree=False)
            elif path in WATCH_CONFIG:
                unchanged(root, path, cursor, source, worktree=False)
            else:
                unchanged(root, path, cursor, source, worktree=False)
                if path not in migration["changed_local_files"]:
                    unchanged(root, path, source, commit, worktree=False)
        cursor, up_cursor = commit, migration["upstream_to_commit"]
    for path in sorted(watched):
        if path.startswith("Chemlib/"):
            unchanged(upstream, path, up_cursor, current, worktree=True)
        else:
            unchanged(root, path, cursor, head, worktree=True)


def check_mirror(root):
    path = Path(root) / MIRROR
    require(path.is_file(), f"missing Chinese audit overview: {MIRROR}")
    data = path.read_bytes()
    require(not BLOCK.findall(data), "Chinese audit overview must not contain YAML blocks")
    require(b"../SEMANTIC_AUDIT.md" in data,
            "Chinese audit overview must link to ../SEMANTIC_AUDIT.md")


def check_metadata(root, entries, rows):
    metadata = yaml.load((Path(root) / "catalog/semantic_metadata.yaml").read_bytes(),
                         Loader=Loader).get("entries")
    require(isinstance(metadata, dict) and metadata.keys() == active_local(entries),
            "semantic metadata must cover exactly the active local entries")
    for key, item in metadata.items():
        require(isinstance(item, dict) and nonempty(item.get("record_id")),
                f"invalid semantic record_id: {key}")
        if key in rows:
            require(item["record_id"] == rows[key]["record_id"],
                    f"semantic record_id mismatch: {key}")


def check_audit(root, entries, kernel=False, pre_audit=False, *, offline=False):
    root = Path(root)
    upstream = root / ".lake/packages/chemlib"
    head = git(root, "rev-parse", "HEAD").decode().strip()
    require(is_ancestor(root, COMPACT_BASELINE, head),
            "audit history does not descend from the compaction baseline")
    current = current_dependency(root, upstream, offline=offline)
    check_mirror(root)
    blocks = BLOCK.findall(load_ledger_bytes(root))
    require(blocks, "missing audit ledger")
    parsed = [yaml.load(block, Loader=Loader) for block in blocks]
    require(all(isinstance(row, dict) for row in parsed), "invalid audit record")
    base = parsed[0]
    require(set(base) == BASELINE_FIELDS, "invalid SA-BASELINE-COMPACT-v1 fields")
    require(base.get("record_id") == BASELINE_RECORD and base.get("audit_kind") == "baseline"
            and base.get("baseline_commit") == COMPACT_BASELINE,
            "invalid SA-BASELINE-COMPACT-v1 anchor")
    require(base.get("archived_ledger_sha256") == ARCHIVED_LEDGER_SHA256,
            "unbound archived_ledger_sha256")
    require(type(base.get("carried_records_count")) is int, "invalid carried_records_count")
    archived = baseline_rows(root)
    graph = import_graph(root, upstream)
    active = active_local(entries)
    base_entries = inventory(blob(root, COMPACT_BASELINE, "formalization.yaml"))
    base_active = active_local(base_entries)
    base_graph = graph_at(root, upstream, COMPACT_BASELINE)
    carried, carried_index, post, migrations, seen_post = {}, {}, {}, [], False
    for index, row in enumerate(parsed[1:], start=1):
        kind, rid = row.get("audit_kind"), row.get("record_id")
        if kind == "catalog_entry" and row.get("baseline_commit") == COMPACT_BASELINE:
            require(not seen_post, f"carried record after post-baseline block: {rid}")
            require(row.get("supersedes") is None, f"invalid carried supersedes: {rid}")
            key = row.get("entry_id")
            require(isinstance(key, str) and key and key not in carried,
                    f"invalid or duplicate carried record: {rid}")
            carried[key], carried_index[key] = row, index
            continue
        seen_post = True
        if kind == "migration":
            migrations.append({"index": index, "row": row})
            continue
        require(kind in ("catalog_entry", "promoted_entry"), f"unexpected audit record kind: {rid}")
        require("baseline_commit" not in row, f"unexpected baseline_commit: {rid}")
        key = row.get("entry_id")
        require(isinstance(key, str) and key, f"invalid audit record: {rid}")
        post.setdefault(key, []).append({"index": index, "row": row})
    require(set(carried) == base_active,
            "baseline carried records must cover exactly the baseline active entries")
    require(base["carried_records_count"] == len(carried), "carried_records_count mismatch")
    rows = {}
    for key, row in carried.items():
        expected = archived.get(key)
        require(expected is not None and row["record_id"] == expected["record_id"],
                f"unexpected carried record: {key}")
        trimmed = {k: v for k, v in row.items()
                   if k not in ("watched_files", "supersedes", "baseline_commit")}
        reference = {k: v for k, v in expected.items() if k not in ("watched_files", "supersedes")}
        require(trimmed == reference, f"carried record tampered: {key}")
        check_record(row)
        required = required_files(base_entries[key], base_graph)
        require(set(row["watched_files"]) == required,
                f"incomplete watch set: {key}: {sorted(required - set(row['watched_files']))}")
        rows[key] = row
    row_index = dict(carried_index)
    upstream_catalog = inventory(blob(upstream, current, "formalization.yaml"))
    promoted, promoted_by_commit = {}, {}
    promotion_catalogs = {}
    pending_promotions = set()
    for key, items in post.items():
        previous = carried.get(key)
        version = int(previous["record_id"].rsplit("-v", 1)[1]) if previous else 0
        previous_id = previous["record_id"] if previous else None
        previous_commit = previous["audited_commit"] if previous else None
        is_promoted = items[-1]["row"].get("audit_kind") == "promoted_entry"
        if not is_promoted and key not in active:
            # A promotion may involve an entry first audited after compaction.
            module = items[-1]["row"].get("module", "")
            target = "Chemlib/" + module.removeprefix("FormalChem/")
            require(pre_audit and module.startswith("FormalChem/") and not (root / module).exists()
                    and any(e["path"] == target and e["status"] == "proved"
                            for e in upstream_catalog.values()),
                    f"audit record for unknown entry: {key}")
            pending_promotions.add(key)
        for idx, item in enumerate(items):
            row = item["row"]
            kind = row.get("audit_kind")
            version += 1
            require(row.get("record_id") == f"SA-{key}-v{version}", f"version gap: {key}")
            require(row.get("supersedes") == previous_id, f"invalid supersedes: {key}")
            check_authors(row, required=True)
            check_evidence(row)
            rev = row.get("audited_commit")
            require(isinstance(rev, str) and re.fullmatch("[0-9a-f]{40}", rev),
                    f"invalid audited_commit: {key}")
            require(is_ancestor(root, COMPACT_BASELINE, rev),
                    f"post-baseline audit predates baseline: {key}")
            require(is_ancestor(root, rev, head), f"audit commit outside HEAD history: {key}")
            if previous_commit is not None:
                require(is_ancestor(root, previous_commit, rev),
                        f"non-monotonic audit ancestry: {key}")
            if kind == "promoted_entry":
                require(idx == len(items) - 1 and previous is not None,
                        f"invalid promoted_entry position: {key}")
                require(key not in active, f"promoted entry still active: {key}")
                auditors = row.get("auditors")
                require(isinstance(auditors, dict) and set(auditors.values()) == {"promoted"},
                        f"invalid joint verdict: {key}")
                require(row.get("audited_declarations") == []
                        and row.get("audited_declarations_count") == 0,
                        f"invalid promoted declarations: {key}")
                require(row.get("watched_files") == [], f"invalid watch set: {key}")
                module = row.get("module")
                require(isinstance(module, str) and module == previous.get("module")
                        and canonical_path(module) and module.startswith("FormalChem/"),
                        f"promoted module mismatch: {key}")
                require(not (root / module).exists()
                        and module not in tree_blobs(root, head)
                        and module not in tree_blobs(root, rev),
                        f"promoted module still exists: {key}")
                target = row["promoted_to_upstream"]
                require(target in upstream_catalog,
                        f"missing upstream promoted entry: {key} -> {target}")
                target_entry = upstream_catalog[target]
                expected_up_path = "Chemlib/" + module.removeprefix("FormalChem/")
                require(target_entry.get("status") == "proved"
                        and target_entry.get("path") == expected_up_path,
                        f"mismatched upstream promoted target: {key} -> {target}")
                target_paths = closure(expected_up_path, graph)
                target_decls = {
                    n
                    for up_entry in upstream_catalog.values()
                    if up_entry.get("status") == "proved" and up_entry.get("path") in target_paths
                    for g in up_entry["verified_declarations"]
                    for n in g["declarations"]
                }
                prev_decls = set(previous["audited_declarations"])
                for old_decl in prev_decls:
                    require(old_decl.startswith("FormalChem."),
                            f"invalid promoted declaration prefix: {key}: {old_decl}")
                    mapped = "Chemlib." + old_decl.removeprefix("FormalChem.")
                    if mapped not in target_decls and (current == V032_UPSTREAM or len(migrations) >= 12):
                        historical_pin = upstream_rev(blob(root, rev, MANIFEST))
                        if historical_pin not in promotion_catalogs:
                            promotion_catalogs[historical_pin] = inventory(
                                blob(upstream, historical_pin, "formalization.yaml"))
                        original = promotion_catalogs[historical_pin][target]
                        require(original["status"] == "proved" and original["path"] == expected_up_path
                                and any(mapped in g["declarations"] for g in original["verified_declarations"]),
                                f"missing declaration at promotion: {mapped}")
                        mapped = promoted_name(mapped, expected_up_path)
                    require(mapped is None or mapped in target_decls,
                            f"promoted declaration missing upstream: {key}: {old_decl} -> {mapped}")
                promoted[key] = row
                promoted_by_commit.setdefault(rev, set()).update(prev_decls)
                rows.pop(key, None)
                row_index.pop(key, None)
            else:
                require(kind == "catalog_entry", f"invalid audit kind: {key}")
                names = check_record(row)
                historical = inventory(blob(root, rev, "formalization.yaml"))[key]
                check_entry(historical, row["module"], names)
                require(required_files(historical, graph_at(root, upstream, rev))
                        <= set(row["watched_files"]), f"incomplete watch set: {key}")
                previous, previous_id, previous_commit = row, row["record_id"], rev
                rows[key] = previous
                row_index[key] = item["index"]
    missing_base = (base_active - (active | set(promoted))) | pending_promotions
    if not pre_audit:
        require(not missing_base, "active entry removed since compaction baseline")
        require(set(rows) <= active, f"audit record for unknown entry: {sorted(set(rows) - active)}")
    if not pre_audit and current == V032_UPSTREAM:
        require(len(migrations) >= 12, "missing v12 dependency migration")
    if not pre_audit and current == V033_UPSTREAM:
        require(len(migrations) >= 13, "missing v13 dependency migration")
    if not pre_audit and current == V034_UPSTREAM:
        require(len(migrations) >= 14, "missing v14 dependency migration")
    if not pre_audit and current == V035_UPSTREAM:
        require(len(migrations) >= 15, "missing chemlib v0.35.0 migration record")
    watches = migration_watches(root, upstream, migrations[:11])
    deps = validate_deps_migrations(root, upstream, head, watches, rows, row_index,
                                    migrations, promoted_by_commit=promoted_by_commit)
    # Historical migrations still need the last local record of a pending promotion.
    if pre_audit:
        for key in missing_base:
            rows.pop(key, None)
    post_count = sum(len(items) for items in post.values())
    pending = set(active - rows.keys()) | set(missing_base)
    for key, row in rows.items():
        start = COMPACT_BASELINE if row.get("baseline_commit") == COMPACT_BASELINE \
            else row["audited_commit"]
        up_start = upstream_rev(blob(root, start, MANIFEST))
        watched = set(required_files(entries[key], graph)) | set(row["watched_files"])
        try:
            names = check_record(row)
            check_entry(entries[key], row["module"], names)
            if not set(entries[key].get("support_paths", [])) <= set(row["watched_files"]):
                raise Stale(f"stale support watch set: {key}")
            if not pre_audit:
                require(row["verdict"] in ("verified_faithful", "verified_with_caveats"),
                        f"active local entry needs revision: {key}")
            check_record_watches(root, upstream, head, current, watched, start, up_start, deps)
        except Stale:
            if not pre_audit:
                raise
            pending.add(key)
    local_rows = {key: rows[key] for key in active if key in rows}
    if pre_audit:
        check_metadata(root, entries, local_rows)
        print(f"Pre-audit: {len(pending)} pending local entries")
        for key in sorted(pending):
            print(f"  {key}")
        return local_rows
    require(not pending, f"missing audit record: {sorted(pending)}")
    check_metadata(root, entries, local_rows)
    suffix = f", {len(promoted)} promoted" if promoted else ""
    print(f"Audit: {len(carried)} carried, {post_count} post-baseline{suffix}, 0 stale")
    return local_rows
