"""Replay v0.5 from Git snapshots, then enforce ordinary watched-file staleness."""
from collections import Counter
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import tomllib

import yaml

from check_repo import (FINGERPRINT_LOCK, active_local, canonical_path, lean_imports,
                        nonempty, substantive, unique_entries)
from migration import BASE, MAPS, QUALIFIED, Replay

REGISTRY = "docs/SEMANTIC_AUDIT.md"
MIRROR = "docs/zh-CN/SEMANTIC_AUDIT.md"
MANIFEST = "lake-manifest.json"
PDE_TOOLCHAIN = "leanprover/lean4:v4.36.0"
PDE_MATHLIB_REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
CURRENT_CONFIG = {"lean-toolchain", MANIFEST, "lakefile.toml"}
STAGING = "9fcbfeb1b2c5bc3e70f46914dc1c60ae1f35ab93"
URL = "https://github.com/FormalChem/chemlib.git"
INFRA = "SA-INFRA-Premises"
VERDICTS = ("verified_faithful", "verified_with_caveats", "needs_revision")
BLOCK = re.compile(rb"^```ya?ml[ \t]*\n(.*?)^```[ \t]*$", re.M | re.S)
V05_HISTORY_LEN = 319
# Frozen pre-split commit and its exact YAML-block count. These are hard-coded
# (symmetric with BASE / 319) so the companion-repo split cannot be moved, and the
# legitimate transferred set is always derived from the frozen catalog, never
# trusted from the appended migration block itself.
RESEARCH_BASE = "0839c4c5d7c4f2a8b8de4ff043fd7e34eef76fc5"
RESEARCH_HISTORY_LEN = 793
TRANSFERRED_ENTRY_COUNT = 31
RESEARCH_PREFIXES = ("Papers/", "Conjectures/", "ComparatorChallenges/")
V051_BASE = "94e9ea7b45c7aa2481ddd4020a1e8368aaa4a05a"
V051_HISTORY_LEN = 846
CHEMLIB_V051_BASE = "2d3799bd460563322fc3ae132eb6dec4c5aae14f"
CHEMLIB_V051_HISTORY_LEN = 877
CHEMLIB_V051_TO_REV = "v0.5.1"
CHEMLIB_V051_TO_TAG_SHA = "a9a3f678836853d66581bca3c4c57796463b78b5"
CHEMLIB_V051_TO_COMMIT = "5debd7cb6a052fe1ea330214eb09087528eaf6f2"

CHEMLIB_V060_BASE = "d7368944f816e6960d5b4783810c2f81294c4582"
CHEMLIB_V060_HISTORY_LEN = 878
CHEMLIB_V060_COMMIT = "7b7dcf990a27c21f3149fdaa98ecf0b4e43ca2f9"
CHEMLIB_V060_TO_REV = "v0.6.0"
CHEMLIB_V060_TO_TAG_SHA = "da6ddabb741c03e96023d44b2eb323c5ad462254"
CHEMLIB_V060_TO_COMMIT = "cf6637f064803613aa97284c0a5f6eecb193e7c9"

CHEMLIB_V070_BASE = "754be7d0638d19bb9f6783ce63a5b307a5926ac2"
CHEMLIB_V070_HISTORY_LEN = 904
CHEMLIB_V070_COMMIT = "12c287cc58a634ffd31b5329fe42074ba3699fed"
CHEMLIB_V070_TO_REV = "v0.7.0"
CHEMLIB_V070_TO_TAG_SHA = "fa0786bf54092810a5f248c22f598cec2b87c3b8"
CHEMLIB_V070_TO_COMMIT = "6c7681a4f189d4ee58decb3c118b008a1606d736"

CHEMLIB_V080_BASE = "65a8545fda2d5d5983f6d3131cfa7adf88ffe62f"
CHEMLIB_V080_HISTORY_LEN = 912
CHEMLIB_V080_COMMIT = "a25865fba9dae287f97545b585b1f9f30e9a251c"
CHEMLIB_V080_TO_REV = "v0.8.0"
CHEMLIB_V080_TO_TAG_SHA = "cf227cbe370e7711c5670a5c1acb07b348418271"
CHEMLIB_V080_TO_COMMIT = "bd75aacaa93c8647214971d64c22e63a3b01c59a"
CHEMLIB_V090_BASE = "28eee321db696fe512e762e9d81a77e002ce4385"
CHEMLIB_V090_HISTORY_LEN = 920
CHEMLIB_V090_COMMIT = "9608eceaf13949fdd4ab2c3b0d9b5fd38421b173"
CHEMLIB_V090_TO_REV = "v0.9.0"
CHEMLIB_V090_TO_TAG_SHA = "cc4389fd983a85f69c05eb0756a830dcdbfe9f92"
CHEMLIB_V090_TO_COMMIT = "7a75cc2b696e15d3e837b1cf373fad49d7f3a7e9"

CHEMLIB_V0100_BASE = "ddcf891e88848b51e9c69ea901c4d2840219f956"
CHEMLIB_V0100_HISTORY_LEN = 931
CHEMLIB_V0100_COMMIT = "19e851ad2dc51cadb6f48c9183530048cd18469d"
CHEMLIB_V0100_TO_REV = "v0.10.0"
CHEMLIB_V0100_TO_TAG_SHA = "2b6ba11c089c02d68ca16947a95e1daf8a4b0ee0"
CHEMLIB_V0100_TO_COMMIT = "7f8ee8e299322b518db4e7ee9d30ec3e5bf814f8"

CHEMLIB_V0110_RECORD = "SA-MIGRATION-CHEMLIB-v0110"
CHEMLIB_V0110_BASE = "fbca3651a76ac7bb8c31e5304194419186f4ea3a"
CHEMLIB_V0110_FROZEN_BLOCKS = 934
CHEMLIB_V0110_COMMIT = "51fbf53afa129ee06636a14ca5d40d80628e4437"
CHEMLIB_V0110_FROM_REV = CHEMLIB_V0100_TO_REV
CHEMLIB_V0110_FROM_COMMIT = CHEMLIB_V0100_TO_COMMIT
CHEMLIB_V0110_TO_REV = "v0.11.0"
CHEMLIB_V0110_TO_TAG_SHA = "aa67b3cadd6b4cb5be6a872b1788c5fec963ce70"
CHEMLIB_V0110_TO_COMMIT = "b9e422c8e6bd1a01514192a700555ac3857a519e"
CHEMLIB_V0120_RECORD = "SA-MIGRATION-CHEMLIB-v0120"
CHEMLIB_V0120_BASE = "7904d4e8eed5a3602b90a9d8b91f60e3f5113ffa"
CHEMLIB_V0120_FROZEN_BLOCKS = 938
CHEMLIB_V0120_COMMIT = "4585da219a7cefe9033811e30604c1cccb4ef924"
CHEMLIB_V0120_FROM_REV = CHEMLIB_V0110_TO_REV
CHEMLIB_V0120_FROM_COMMIT = CHEMLIB_V0110_TO_COMMIT
CHEMLIB_V0120_TO_REV = "v0.12.0"
CHEMLIB_V0120_TO_TAG_SHA = "002606527fb89211195e13dc43bd50466d9b1498"
CHEMLIB_V0120_TO_COMMIT = "d0590b7ad8ec72cea080d8de49362853284aa02f"
CHEMLIB_V0130_RECORD = "SA-MIGRATION-CHEMLIB-v0130"
CHEMLIB_V0130_BASE = "e26dbba1eb2d61421d9448f8933d94dac3abed9c"
CHEMLIB_V0130_FROZEN_BLOCKS = 959
CHEMLIB_V0130_COMMIT = "6197494bc4f8f7d0c61b9090180d719767f46f8c"  # Pin the single-parent lock commit before publishing the migration.
CHEMLIB_V0130_FROM_REV = CHEMLIB_V0120_TO_REV
CHEMLIB_V0130_FROM_COMMIT = CHEMLIB_V0120_TO_COMMIT
CHEMLIB_V0130_TO_REV = "v0.13.0"
CHEMLIB_V0130_TO_TAG_SHA = "3ca908ff1faf91f3558c2347216a994ceb36b2c6"
CHEMLIB_V0130_TO_COMMIT = "566ca8f0f85f693799cbf3cdaf070ed610263819"
CHEMLIB_V0130_PROMOTED = (
    "M5-W19-BrownianLangevin", "M5-W19-NernstPlanck", "M4-W5-ClausiusInequality",
    "M5-W20-BendixsonDulac", "M5-W19-LindemannFalloff",
)
CHEMLIB_V0140_RECORD = "SA-MIGRATION-CHEMLIB-v0140"
CHEMLIB_V0140_BASE = "c7f707d2d95ed03935c7478afbd53c93dc8e86df"
CHEMLIB_V0140_FROZEN_BLOCKS = 990
CHEMLIB_V0140_COMMIT = "4ce8dafb9fad8911cfc3489771ccb0750e7d786c"  # Pin the single-parent lock commit before publishing the migration.
CHEMLIB_V0140_FROM_REV = CHEMLIB_V0130_TO_REV
CHEMLIB_V0140_FROM_COMMIT = CHEMLIB_V0130_TO_COMMIT
CHEMLIB_V0140_TO_REV = "v0.14.0"
CHEMLIB_V0140_TO_TAG_SHA = "ce38a3707ffb0f074729ef1d50bbdb5ddfde08ba"
CHEMLIB_V0140_TO_COMMIT = "915b9688784b574f32c7c0569d33a59ca5f14895"
CHEMLIB_V0140_PROMOTED = (
    "M3-Equivariance", "M4-W3-HagenPoiseuille", "M4-W9-PolyaEnumeration",
    "M5-W26-LimitingCurrent", "M5-W19-GouyChapman", "M5-W22-EntropyProduction",
)
CHEMLIB_V0150_RECORD = "SA-MIGRATION-CHEMLIB-v0150"
CHEMLIB_V0150_BASE = "6f88379f4e7f995629b8ded659f96533c35c7dd4"
CHEMLIB_V0150_FROZEN_BLOCKS = 1009
CHEMLIB_V0150_COMMIT = "2daef48a034343800102bc2acd1a542f838e4ffb"  # Pin the single-parent lock commit before publishing the migration.
CHEMLIB_V0150_FROM_REV = CHEMLIB_V0140_TO_REV
CHEMLIB_V0150_FROM_COMMIT = CHEMLIB_V0140_TO_COMMIT
CHEMLIB_V0150_TO_REV = "v0.15.0"
CHEMLIB_V0150_TO_TAG_SHA = "4ee67d04fb0e0779ed913de252fbaa424dd13e55"
CHEMLIB_V0150_TO_COMMIT = "d6ba692b134a1d75637751524593e57ff482ab59"
CHEMLIB_V0150_PROMOTED = (
    "M5-W20-SignalFlowGraphs", "M5-W26-MeanFieldMagnetization", "M5-W26-RouseDynamics",
    "M4-W5-DarcyFlow", "M5-W20-ContaminantTransport",
)

CHEMLIB_V0160_CHAIN_SHA256 = "dddb44e6c57377c2f8910e1b1497d9304cc5fd630a0461a427a16178422af9d5"
CHEMLIB_V0170_CHAIN_SHA256 = "d869da4fbe39d9d59880407ddf0d1ccda3448b669eb2e9e6a330a70672279f5a"
CHEMLIB_RELEASES_HEAD = "2d4309f762a9da55e28fb100772c2d3342f4ca803a9a44e74be019e2107352f6"
AUTHOR_PROVENANCE_START_RECORD = "SA-MIGRATION-CHEMLIB-v0180"


def require(ok, message):
    if not ok:
        raise ValueError(message)


class Loader(getattr(yaml, "CSafeLoader", yaml.SafeLoader)):
    def construct_mapping(self, node, deep=False):
        mapping = super().construct_mapping(node, deep)
        require(len(mapping) == len(node.value), "duplicate YAML key")
        return mapping


def git(repo, *args):
    return subprocess.check_output(["git", "-C", repo, *args])


@lru_cache(None)
def blob(repo, rev, path):
    if rev is None:
        return (repo / path).read_bytes()
    return git(repo, "cat-file", "blob", f"{rev}:{path}")


@lru_cache(None)
def ancestor(repo, older, newer):
    for rev in (older, newer):
        require(isinstance(rev, str) and re.fullmatch("[0-9a-f]{40}", rev), f"invalid audit commit {rev}")
    git(repo, "merge-base", "--is-ancestor", older, newer)


@lru_cache(None)
def is_ancestor(repo, older, newer):
    """Boolean ancestor test; exit code 1 is false, any other non-zero is an error."""
    for rev in (older, newer):
        require(isinstance(rev, str) and re.fullmatch("[0-9a-f]{40}", rev), f"invalid audit commit {rev}")
    if older == newer:
        return True
    result = subprocess.run(["git", "-C", str(repo), "merge-base", "--is-ancestor", older, newer],
                            stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
    if result.returncode == 0:
        return True
    if result.returncode == 1:
        return False
    raise subprocess.CalledProcessError(result.returncode, result.args, stderr=result.stderr)


@lru_cache(None)
def changed(repo, start, end):
    if start is None or start == end:
        return set()
    return set(git(repo, "diff", "--no-renames", "--name-only", "-z", start, end).decode().split("\0"))


def latest(blocks):
    rows, versions, seen = {}, set(), set()
    for block in blocks:
        row = yaml.load(block, Loader=Loader)
        if has_author_source(row):
            check_author_provenance(row)
        rid = row["record_id"]
        match = re.fullmatch(r"(SA-.+)-v([1-9]\d*)", rid)
        require(match and rid not in seen, f"invalid or duplicate record {rid}")
        seen.add(rid)
        entry_id = row["entry_id"]
        # A directory record's identity must be internally consistent: its
        # record_id is `SA-<entry_id>-vN`. Infrastructure records keep an empty
        # entry_id and their own key. This stops a record for one entry from
        # masquerading as a later version of another (e.g. `SA-M1-A1-v5` claiming
        # `entry_id: M5-W20-KamkeComparison`). Every frozen historical block obeys
        # this, so the rule is enforced for all blocks alike.
        if entry_id:
            require(match[1] == "SA-" + entry_id, f"mismatched record identity: {rid}")
        key = entry_id or match[1]
        version = int(match[2])
        require((key, version) not in versions, f"ambiguous version: {rid}")
        versions.add((key, version))
        previous = rows.get(key)
        if not previous or version > previous[0]:
            rows[key] = version, row
    return {k: row for k, (_, row) in rows.items()}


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
    pkg = packages[0]
    rev = pkg.get("rev")
    require(pkg.get("type") == "git" and pkg.get("url") == URL
            and pkg.get("subDir") is None and pkg.get("configFile") == "lakefile.toml"
            and pkg.get("manifestFile") == MANIFEST and pkg.get("inherited") is False
            and isinstance(rev, str) and re.fullmatch("[a-f0-9]{40}", rev),
            "invalid chemlib dependency")
    return pkg


def upstream_rev(data):
    return upstream_package(data)["rev"]


def release_digest(entry, previous):
    fields = {k: v for k, v in entry.items() if k != "chain_sha256"}
    canonical = json.dumps(fields, sort_keys=True, separators=(",", ":"), ensure_ascii=False) + "\n"
    return hashlib.sha256(((previous or "GENESIS") + "\n" + canonical).encode("utf-8")).hexdigest()


def validate_releases(releases):
    prefix = (CHEMLIB_V0160_CHAIN_SHA256, CHEMLIB_V0170_CHAIN_SHA256)
    require(isinstance(releases, list) and len(releases) >= len(prefix), "missing chemlib release prefix")
    keys = {"tag", "tag_sha", "commit", "record_id", "base_commit", "lock_commit",
            "frozen_blocks", "promoted_entries", "chain_sha256"}
    previous, version, frozen = None, (0, 15, 0), CHEMLIB_V0150_FROZEN_BLOCKS
    records = set()
    for i, entry in enumerate(releases):
        require(isinstance(entry, dict) and entry.keys() == keys, "invalid chemlib release fields")
        tag = entry["tag"]
        require(isinstance(tag, str) and re.fullmatch(r"v(?:0|[1-9][0-9]*)(?:\.(?:0|[1-9][0-9]*)){2}", tag),
                "invalid chemlib tag")
        current = tuple(map(int, tag[1:].split(".")))
        require(current > version, f"duplicate or unordered chemlib tag: {tag}")
        version = current
        rid = entry["record_id"]
        require(rid == "SA-MIGRATION-CHEMLIB-" + tag.replace(".", "") and rid not in records,
                f"invalid chemlib record: {tag}")
        records.add(rid)
        for field in ("tag_sha", "commit", "base_commit", "lock_commit"):
            require(isinstance(entry[field], str) and re.fullmatch("[0-9a-f]{40}", entry[field]),
                    f"invalid {tag} {field}")
        require(type(entry["frozen_blocks"]) is int and entry["frozen_blocks"] > frozen,
                f"invalid {tag} frozen_blocks")
        frozen = entry["frozen_blocks"]
        promoted = entry["promoted_entries"]
        require(isinstance(promoted, list) and all(nonempty(key) for key in promoted)
                and promoted == sorted(set(promoted)), f"invalid {tag} promoted_entries")
        previous = release_digest(entry, previous)
        require(entry["chain_sha256"] == previous, f"invalid {tag} chain_sha256")
        if i < len(prefix):
            require(previous == prefix[i], f"changed chemlib release prefix: {tag}")
    require(previous == CHEMLIB_RELEASES_HEAD, "invalid chemlib releases head")
    return releases


def check_lineage(root):
    """Compare the complete parsed mirror with the replay anchors and local pins."""
    lineage = yaml.load((root / "catalog/lineage.yaml").read_bytes(), Loader=Loader)
    manifest = (root / MANIFEST).read_bytes()
    package = upstream_package(manifest)
    mathlib = [p for p in json.loads(manifest)["packages"] if p["name"] == "mathlib"]
    require(len(mathlib) == 1 and nonempty(mathlib[0].get("rev")), "invalid mathlib dependency")
    pins = {"toolchain": (root / "lean-toolchain").read_text().strip(), "mathlib_rev": mathlib[0]["rev"]}
    catalog_pin = yaml.load((root / "formalization.yaml").read_bytes(), Loader=Loader)["upstream_rev"]
    require(nonempty(catalog_pin), "invalid catalog upstream_rev")
    require(catalog_pin == package["inputRev"], "inconsistent chemlib pin in catalog and manifest")
    if catalog_pin == CHEMLIB_V0100_TO_REV:
        require(package["rev"] == CHEMLIB_V0100_TO_COMMIT, "invalid chemlib v0.10.0 lineage")
    if catalog_pin == CHEMLIB_V0110_TO_REV:
        require(package["rev"] == CHEMLIB_V0110_TO_COMMIT, "invalid chemlib v0.11.0 lineage")
    if catalog_pin == CHEMLIB_V0120_TO_REV:
        require(package["rev"] == CHEMLIB_V0120_TO_COMMIT, "invalid chemlib v0.12.0 lineage")
    if catalog_pin == CHEMLIB_V0130_TO_REV:
        require(package["rev"] == CHEMLIB_V0130_TO_COMMIT, "invalid chemlib v0.13.0 lineage")
    if catalog_pin == CHEMLIB_V0140_TO_REV:
        require(package["rev"] == CHEMLIB_V0140_TO_COMMIT, "invalid chemlib v0.14.0 lineage")
    if catalog_pin == CHEMLIB_V0150_TO_REV:
        require(package["rev"] == CHEMLIB_V0150_TO_COMMIT, "invalid chemlib v0.15.0 lineage")
    require(isinstance(lineage, dict), "invalid lineage")
    releases = validate_releases(lineage.get("chemlib_releases"))
    require((catalog_pin, package["rev"]) == (releases[-1]["tag"], releases[-1]["commit"]),
            "chemlib release head does not match catalog and manifest")
    expected = {
        "chemlib_releases": releases,
        "schema_version": 1,
        "anchors": {
            "v05_base_commit": BASE, "pre_v05_blocks": V05_HISTORY_LEN,
            "research_base_commit": RESEARCH_BASE, "pre_research_blocks": RESEARCH_HISTORY_LEN,
            "transferred_entry_count": TRANSFERRED_ENTRY_COUNT,
            "v051_base_commit": V051_BASE, "v051_frozen_blocks": V051_HISTORY_LEN,
        },
        "repositories": {
            "chemlib": {"repo": "FormalChem/chemlib", "url": URL, "core_library": "Chemlib",
                        "pinned_tag": catalog_pin, "pinned_commit": package["rev"]},
            "formalchem": {"repo": "FormalChem/FormalChem", "core_library": "FormalChem", **pins},
            "research": {"repo": "FormalChem/FormalChem-Research", "prefixes": list(RESEARCH_PREFIXES)},
            "pde": {"repo": "FormalChem/FormalChem-PDE", "standalone": True,
                    "toolchain": PDE_TOOLCHAIN, "mathlib_rev": PDE_MATHLIB_REV},
        },
    }

    def compare(actual, reference, path):
        # YAML booleans must not compare equal to integer schema versions or counts.
        require(type(actual) is type(reference), f"lineage mismatch: {path}")
        if isinstance(reference, dict):
            require(actual.keys() == reference.keys(), f"lineage keys mismatch: {path}")
            for key, value in reference.items():
                compare(actual[key], value, f"{path}.{key}")
        else:
            require(actual == reference, f"lineage mismatch: {path}")

    compare(lineage, expected, "lineage")
    return lineage


def release_commit(upstream, pin, *, offline=False, releases=None):
    release = None
    if re.fullmatch(r"v[0-9]+\.[0-9]+\.[0-9]+", pin) and tuple(map(int, pin[1:].split("."))) >= (0, 16, 0):
        if releases is None:
            lineage = Path(__file__).resolve().parents[1] / "catalog/lineage.yaml"
            releases = yaml.load(lineage.read_bytes(), Loader=Loader)["chemlib_releases"]
        release = next((entry for entry in validate_releases(releases) if entry["tag"] == pin), None)
        require(release is not None, f"unregistered chemlib release: {pin}")

    def verified(tag_sha, commit):
        if release:
            require(tag_sha == release["tag_sha"], f"changed chemlib {pin} tag object")
            require(commit == release["commit"], f"changed chemlib {pin} commit")
        return commit

    tag = "refs/tags/" + pin
    local = subprocess.run(["git", "-C", upstream, "show-ref", "--verify", "--quiet", tag])
    if local.returncode == 0:
        require(git(upstream, "cat-file", "-t", tag).strip() == b"tag", "expected annotated tag")
        if pin == CHEMLIB_V051_TO_REV:
            require(git(upstream, "rev-parse", tag).decode().strip() == CHEMLIB_V051_TO_TAG_SHA,
                    "changed chemlib v0.5.1 tag object")
        if pin == CHEMLIB_V060_TO_REV:
            require(git(upstream, "rev-parse", tag).decode().strip() == CHEMLIB_V060_TO_TAG_SHA,
                    "changed chemlib v0.6.0 tag object")
        if pin == CHEMLIB_V070_TO_REV:
            require(git(upstream, "rev-parse", tag).decode().strip() == CHEMLIB_V070_TO_TAG_SHA,
                    "changed chemlib v0.7.0 tag object")
        if pin == CHEMLIB_V080_TO_REV:
            require(git(upstream, "rev-parse", tag).decode().strip() == CHEMLIB_V080_TO_TAG_SHA,
                    "changed chemlib v0.8.0 tag object")
        if pin == CHEMLIB_V090_TO_REV:
            require(git(upstream, "rev-parse", tag).decode().strip() == CHEMLIB_V090_TO_TAG_SHA,
                    "changed chemlib v0.9.0 tag object")
        if pin == CHEMLIB_V0100_TO_REV:
            require(git(upstream, "rev-parse", tag).decode().strip() == CHEMLIB_V0100_TO_TAG_SHA,
                    "changed chemlib v0.10.0 tag object")
        if pin == CHEMLIB_V0110_TO_REV:
            require(git(upstream, "rev-parse", tag).decode().strip() == CHEMLIB_V0110_TO_TAG_SHA,
                    "changed chemlib v0.11.0 tag object")
        if pin == CHEMLIB_V0120_TO_REV:
            require(git(upstream, "rev-parse", tag).decode().strip() == CHEMLIB_V0120_TO_TAG_SHA,
                    "changed chemlib v0.12.0 tag object")
        if pin == CHEMLIB_V0130_TO_REV:
            require(git(upstream, "rev-parse", tag).decode().strip() == CHEMLIB_V0130_TO_TAG_SHA,
                    "changed chemlib v0.13.0 tag object")
        if pin == CHEMLIB_V0140_TO_REV:
            require(git(upstream, "rev-parse", tag).decode().strip() == CHEMLIB_V0140_TO_TAG_SHA,
                    "changed chemlib v0.14.0 tag object")
        if pin == CHEMLIB_V0150_TO_REV:
            require(git(upstream, "rev-parse", tag).decode().strip() == CHEMLIB_V0150_TO_TAG_SHA,
                    "changed chemlib v0.15.0 tag object")
        commit = git(upstream, "rev-parse", tag + "^{commit}").decode().strip()
        return verified(git(upstream, "rev-parse", tag).decode().strip(), commit) if release else commit
    # Lake may materialize only the locked commit, without tag refs.
    require(not offline, f"offline audit requires local chemlib tag {pin}")
    peeled = tag + "^{}"
    remote = git(upstream, "ls-remote", "--exit-code", "--tags", URL, tag, peeled)
    refs = {name: sha for sha, name in (line.split() for line in remote.decode().splitlines())}
    require(peeled in refs, f"missing annotated tag {pin}")
    if pin == CHEMLIB_V051_TO_REV:
        require(refs.get(tag) == CHEMLIB_V051_TO_TAG_SHA, "changed chemlib v0.5.1 tag object")
    if pin == CHEMLIB_V060_TO_REV:
        require(refs.get(tag) == CHEMLIB_V060_TO_TAG_SHA, "changed chemlib v0.6.0 tag object")
    if pin == CHEMLIB_V070_TO_REV:
        require(refs.get(tag) == CHEMLIB_V070_TO_TAG_SHA, "changed chemlib v0.7.0 tag object")
    if pin == CHEMLIB_V080_TO_REV:
        require(refs.get(tag) == CHEMLIB_V080_TO_TAG_SHA, "changed chemlib v0.8.0 tag object")
    if pin == CHEMLIB_V090_TO_REV:
        require(refs.get(tag) == CHEMLIB_V090_TO_TAG_SHA, "changed chemlib v0.9.0 tag object")
    if pin == CHEMLIB_V0100_TO_REV:
        require(refs.get(tag) == CHEMLIB_V0100_TO_TAG_SHA, "changed chemlib v0.10.0 tag object")
    if pin == CHEMLIB_V0110_TO_REV:
        require(refs.get(tag) == CHEMLIB_V0110_TO_TAG_SHA, "changed chemlib v0.11.0 tag object")
    if pin == CHEMLIB_V0120_TO_REV:
        require(refs.get(tag) == CHEMLIB_V0120_TO_TAG_SHA, "changed chemlib v0.12.0 tag object")
    if pin == CHEMLIB_V0130_TO_REV:
        require(refs.get(tag) == CHEMLIB_V0130_TO_TAG_SHA, "changed chemlib v0.13.0 tag object")
    if pin == CHEMLIB_V0140_TO_REV:
        require(refs.get(tag) == CHEMLIB_V0140_TO_TAG_SHA, "changed chemlib v0.14.0 tag object")
    if pin == CHEMLIB_V0150_TO_REV:
        require(refs.get(tag) == CHEMLIB_V0150_TO_TAG_SHA, "changed chemlib v0.15.0 tag object")
    return verified(refs.get(tag), refs[peeled])


def current_dependency(root, upstream, *, offline=False, releases=None):
    require(not os.path.lexists(root / "lakefile.lean"), "competing lakefile.lean shadows lakefile.toml")
    require((root / "lakefile.toml").is_file(), "missing lakefile.toml")
    require(not os.path.lexists(upstream / "lakefile.lean"),
            "competing upstream lakefile.lean shadows lakefile.toml")
    require((upstream / "lakefile.toml").is_file(), "missing upstream lakefile.toml")
    for base in (root, upstream):
        overrides = base / ".lake/package-overrides.json"
        require(not os.path.lexists(overrides),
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
        resolved = release_commit(upstream, pin, offline=offline, releases=releases)
    require(resolved == package["rev"], "chemlib pin does not resolve to manifest revision")
    require(git(upstream, "rev-parse", "HEAD").decode().strip() == resolved,
            "chemlib checkout does not match manifest")
    require((upstream / "lakefile.toml").read_bytes() == blob(upstream, resolved, "lakefile.toml"),
            "modified upstream lakefile.toml")
    return resolved


def check_manifest(before, after, rev, pin):
    # Lake puts the new direct dependency immediately after mathlib. Rebuild
    # the only legal byte delta, keeping even the formatting of the nine peers.
    old = json.loads(before)
    require(old["name"] == "FormalChem" and len(old["packages"]) == 9,
            "unexpected pre-migration manifest")
    package = {"url": URL, "type": "git", "subDir": None, "scope": "", "rev": rev,
               "name": "chemlib", "manifestFile": MANIFEST, "inputRev": pin,
               "inherited": False, "configFile": "lakefile.toml"}
    addition = json.dumps(package, separators=(",\n   ", ": ")).encode() + b",\n  "
    marker = json.dumps(old["packages"][1], separators=(",\n   ", ": ")).encode()
    expected = before.replace(b'"name": "FormalChem"', b'"name": "formalchem"')
    require(marker in expected and expected.replace(marker, addition + marker) == after,
            "stale: invalid C-2 manifest delta")


def check_chemlib_bump_manifest(before, after, from_rev, from_pin, to_rev, to_pin):
    """Only the chemlib commit and its input tag may change."""
    expected = json.loads(before, object_pairs_hook=unique_entries)
    actual = json.loads(after, object_pairs_hook=unique_entries)
    packages = [p for p in expected["packages"] if p["name"] == "chemlib"]
    require(len(packages) == 1 and packages[0].get("rev") == from_rev
            and packages[0].get("inputRev") == from_pin, "wrong chemlib upgrade source")
    packages[0].update(rev=to_rev, inputRev=to_pin)
    # JSON serialization distinguishes booleans from integers (False == 0 in Python).
    require(json.dumps(expected, sort_keys=True) == json.dumps(actual, sort_keys=True),
            "invalid chemlib upgrade manifest delta")


def check_chemlib_bump_lakefile(before, after, from_pin, to_pin):
    """Only the chemlib rev pin in lakefile.toml may change across a chemlib bump."""
    expected = tomllib.loads(before.decode("utf-8"))
    actual = tomllib.loads(after.decode("utf-8"))
    deps = [d for d in expected.get("require", []) if isinstance(d, dict) and d.get("name") == "chemlib"]
    require(len(deps) == 1 and deps[0].get("rev") == from_pin, "wrong chemlib upgrade lakefile source")
    deps[0]["rev"] = to_pin
    require(toml_exact_eq(expected, actual), "invalid chemlib upgrade lakefile delta")


def check_chemlib_upgrade(root, upstream, head, blocks, up_first, *, offline):
    base, target = CHEMLIB_V051_BASE, CHEMLIB_V051_TO_COMMIT
    index = CHEMLIB_V051_HISTORY_LEN
    frozen = BLOCK.findall(blob(root, base, REGISTRY))
    require(len(frozen) == index and blocks[:index] == frozen, "changed pre-chemlib v0.5.1 audit history")
    require(len(blocks) > index, "missing SA-MIGRATION-CHEMLIB-v051")
    record = yaml.load(blocks[index], Loader=Loader)
    require(isinstance(record, dict) and record.get("record_id") == "SA-MIGRATION-CHEMLIB-v051"
            and record.get("audit_kind") == "migration" and record.get("entry_id") is None
            and record.get("supersedes") is None and record.get("source_commit") == base,
            "invalid SA-MIGRATION-CHEMLIB-v051 at the pinned position")
    commit = record.get("migration_commit")
    require(isinstance(commit, str) and re.fullmatch("[0-9a-f]{40}", commit),
            "invalid chemlib upgrade commit")
    ancestor(root, base, commit)
    ancestor(root, commit, head)
    # Require the commit itself (not a tag) and exactly one parent, the frozen base.
    ancestry = git(root, "rev-parse", commit + "^{commit}", commit + "^@").decode().splitlines()
    require(ancestry == [commit, base], "wrong chemlib upgrade commit or parent")
    require(record.get("upstream_repo") == "FormalChem/chemlib"
            and record.get("upstream_from_rev") == "v0.5.0"
            and record.get("upstream_from_commit") == up_first
            and record.get("upstream_to_rev") == CHEMLIB_V051_TO_REV
            and record.get("upstream_to_tag_sha") == CHEMLIB_V051_TO_TAG_SHA
            and record.get("upstream_to_commit") == target, "invalid chemlib upgrade pins")
    require(release_commit(upstream, CHEMLIB_V051_TO_REV, offline=offline) == target
            and is_ancestor(upstream, up_first, target), "invalid chemlib upgrade release")

    before, after = blob(root, base, MANIFEST), blob(root, commit, MANIFEST)
    check_chemlib_bump_manifest(before, after, up_first, "v0.5.0", target, CHEMLIB_V051_TO_REV)
    fingerprints = blob(root, base, FINGERPRINT_LOCK)
    require(fingerprints == blob(root, commit, FINGERPRINT_LOCK), "changed chemlib upgrade fingerprints")
    delta = changed(root, base, commit)
    require("lean-toolchain" not in delta and not any(
        p.startswith("FormalChem/") and p.endswith(".lean") for p in delta),
        "changed Lean source or toolchain during chemlib upgrade")
    for field, data in (
        ("manifest_before_sha256", before), ("manifest_after_sha256", after),
        ("statement_fingerprints_sha256", fingerprints),
        ("upstream_audit_sha256", blob(upstream, target, REGISTRY)),
        ("upstream_catalog_sha256", blob(upstream, target, "formalization.yaml")),
    ):
        require(record.get(field) == hashlib.sha256(data).hexdigest(), f"unbound chemlib upgrade {field}")
    bound_map = record.get("changed_watched_upstream_files")
    require(isinstance(bound_map, dict) and bound_map, "missing changed_watched_upstream_files")
    bound_files = set()
    for path, digests in bound_map.items():
        require(isinstance(path, str) and canonical_path(path)
                and path.startswith("Chemlib/") and path.endswith(".lean"),
                f"invalid changed_watched_upstream_files path: {path}")
        require(isinstance(digests, dict) and digests.keys() == {"before_sha256", "after_sha256"},
                f"invalid changed_watched_upstream_files entry: {path}")
        expected_before = hashlib.sha256(blob(upstream, up_first, path)).hexdigest()
        expected_after = hashlib.sha256(blob(upstream, target, path)).hexdigest()
        require(expected_before != expected_after
                and digests["before_sha256"] == expected_before
                and digests["after_sha256"] == expected_after,
                f"unbound changed upstream file: {path}")
        bound_files.add(path)
    return commit, bound_files


def check_record(row):
    """Check intrinsic fields even if a later record supersedes this one."""
    rid = row["record_id"]
    auditors = row.get("auditors")
    require(isinstance(auditors, dict) and len(auditors) == 2,
            f"expected two auditors: {rid}")
    votes = auditors.values()
    require(all(vote in VERDICTS for vote in votes), f"invalid auditor vote: {rid}")
    require(max(votes, key=VERDICTS.index) == row.get("verdict"), f"invalid joint verdict: {rid}")
    names = row.get("audited_declarations")
    count = row.get("audited_declarations_count")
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
            for repo, folder in ((root, "FormalChem"), (upstream, "Chemlib"))
            for path in (repo / folder).rglob("*.lean")}


def closure(module, graph):
    pending, seen = [module], set()
    while pending:
        path = pending.pop()
        if path not in seen:
            require(path in graph, f"missing internal module: {path}")
            seen.add(path)
            pending.extend(graph[path])
    return seen


@lru_cache(None)
def tracked(repo, end):
    return set(git(repo, "ls-tree", "-r", "-z", "--name-only", end).decode().split("\0"))


def migration_version(row):
    rid = row.get("record_id", "")
    match = re.fullmatch(r"SA-MIGRATION-TOOLCHAIN-v([1-9]\d*)", rid)
    require(match and row.get("audit_kind") == "migration"
            and row.get("migration_type") == "toolchain"
            and "entry_id" not in row and "supersedes" not in row, f"invalid migration: {rid}")
    return int(match[1])


def toml_exact_eq(left, right):
    if type(left) is not type(right):
        return False
    if isinstance(left, dict):
        return left.keys() == right.keys() and all(
            toml_exact_eq(left[k], right[k]) for k in left
        )
    if isinstance(left, list):
        return len(left) == len(right) and all(
            toml_exact_eq(a, b) for a, b in zip(left, right)
        )
    return left == right


def config_equiv(path, left_bytes, right_bytes):
    if left_bytes == right_bytes:
        return True
    if path != "lakefile.toml":
        return False
    try:
        left = tomllib.loads(left_bytes.decode("utf-8"))
        right = tomllib.loads(right_bytes.decode("utf-8"))
    except (UnicodeDecodeError, tomllib.TOMLDecodeError):
        return False
    if not (isinstance(left.get("version"), str) and isinstance(right.get("version"), str)):
        return False
    left.pop("version")
    right.pop("version")
    return toml_exact_eq(left, right)


def mathlib_entry(config, field):
    items = config.get(field)
    require(isinstance(items, list) and all(isinstance(item, dict) for item in items),
            f"invalid {field}")
    matches = [item for item in items if item.get("name") == "mathlib"]
    require(len(matches) == 1, f"expected one mathlib in {field}")
    return matches[0]


def migration_config(repo, rev, row, side, direction):
    def read(label, path):
        data = blob(repo, rev, path)
        field = f"{label}_{side}_sha256"
        require(row.get(field) == hashlib.sha256(data).hexdigest(), f"invalid {field}")
        return data

    toolchain = read("toolchain", "lean-toolchain").decode().strip()
    require(toolchain and row.get(f"toolchain_{side}") == toolchain, f"invalid toolchain_{side}")
    tag = row.get(f"mathlib_{direction}_input_rev")
    commit = row.get(f"mathlib_{direction}_commit")
    require(isinstance(tag, str) and tag and isinstance(commit, str)
            and re.fullmatch("[0-9a-f]{40}", commit), f"invalid mathlib pin: {side}")

    lake = tomllib.loads(read("lakefile", "lakefile.toml").decode())
    require(isinstance(lake.pop("version", None), str), "invalid lakefile version")
    dependency = mathlib_entry(lake, "require")
    require(dependency.pop("rev", None) == tag, f"invalid lakefile rev: {side}")

    manifest = json.loads(read("manifest", "lake-manifest.json"), object_pairs_hook=unique_entries)
    package = mathlib_entry(manifest, "packages")
    require(package.pop("inputRev", None) == tag and package.pop("rev", None) == commit,
            f"invalid manifest pin: {side}")
    return lake, manifest, (toolchain, tag, commit)


def check_changed_files(repo, source, migration, changed):
    paths = git(repo, "diff", "--no-renames", "--name-only", "-z", source, migration, "--")
    expected = {os.fsdecode(p) for p in paths.split(b"\0") if p} - CURRENT_CONFIG
    require(isinstance(changed, dict) and set(changed) == expected, "incomplete changed_files")
    for path in expected:
        hashes = {}
        for side, rev in (("before", source), ("after", migration)):
            entry = git(repo, "ls-tree", "-z", rev, "--", f":(literal){path}")
            digest = None
            if entry and not entry.startswith(b"040000 tree "):
                digest = hashlib.sha256(blob(repo, rev, path)).hexdigest()
            hashes[f"{side}_sha256"] = digest
        require(changed[path] == hashes, f"invalid changed_files hashes: {path}")


def validate_toolchain_migrations(migrations, first, repo=".", *, head=None):
    ordered = list(migrations)
    previous = first
    for index, row in enumerate(ordered, 1):
        require(migration_version(row) == index, "migration version gap")
        source, migration = row.get("source_commit"), row.get("migration_commit")
        require(all(isinstance(rev, str) and re.fullmatch("[0-9a-f]{40}", rev)
                    for rev in (source, migration)), "invalid migration commits")
        parents = git(repo, "rev-parse", migration + "^{commit}", migration + "^@").decode().splitlines()
        require(parents == [migration, source], "expected single migration parent")
        require(is_ancestor(repo, previous, source), "out-of-order migration")
        before = migration_config(repo, source, row, "before", "from")
        after = migration_config(repo, migration, row, "after", "to")
        require(before[2] != after[2], "empty migration")
        require(toml_exact_eq(before[0], after[0]), "unauthorized lakefile change")
        # Future transitive package additions or removals require an explicit allowlist
        # extension in the upgrade PR with independent code review.
        require(toml_exact_eq(before[1], after[1]), "unauthorized manifest change")
        check_changed_files(repo, source, migration, row.get("changed_files"))
        locks = []
        for side, rev in (("before", source), ("after", migration)):
            data = blob(repo, rev, FINGERPRINT_LOCK)
            field = f"statement_fingerprints_{side}_sha256"
            require(row.get(field) == hashlib.sha256(data).hexdigest(), f"invalid {field}")
            locks.append(json.loads(data, object_pairs_hook=unique_entries)["fingerprints"])
        old, new = locks
        require(old.keys() == new.keys(), "added or removed toolchain fingerprints")
        require(row.get("changed_fingerprint_declarations") == sorted(n for n in old if old[n] != new[n]),
                "invalid changed_fingerprint_declarations")
        previous = migration
    if ordered:
        head = head or git(repo, "rev-parse", "HEAD").decode().strip()
        require(is_ancestor(repo, previous, head), "migration outside HEAD history")
    return ordered


def toolchain_blocks(root, blocks, head):
    candidates = {}
    for index in range(CHEMLIB_V080_HISTORY_LEN + 1, len(blocks)):
        row = yaml.load(blocks[index], Loader=Loader)
        require(isinstance(row, dict) and isinstance(row.get("record_id"), str),
                f"invalid audit block {index + 1}")
        if row.get("migration_type") == "toolchain" or row["record_id"].startswith("SA-MIGRATION-TOOLCHAIN"):
            candidates[index] = row
    validate_toolchain_migrations(candidates.values(), CHEMLIB_V0140_COMMIT, root, head=head)
    return candidates


def chemlib_v060_snapshot(root, upstream):
    return chemlib_bump_snapshot(
        root, upstream, base=CHEMLIB_V060_BASE, commit=CHEMLIB_V060_COMMIT,
        source=CHEMLIB_V051_TO_COMMIT, source_rev=CHEMLIB_V051_TO_REV,
        target=CHEMLIB_V060_TO_COMMIT, target_rev=CHEMLIB_V060_TO_REV,
        tag_sha=CHEMLIB_V060_TO_TAG_SHA, record_id="SA-MIGRATION-CHEMLIB-v060")


def chemlib_v070_snapshot(root, upstream):
    return chemlib_bump_snapshot(
        root, upstream, base=CHEMLIB_V070_BASE, commit=CHEMLIB_V070_COMMIT,
        source=CHEMLIB_V060_TO_COMMIT, source_rev=CHEMLIB_V060_TO_REV,
        target=CHEMLIB_V070_TO_COMMIT, target_rev=CHEMLIB_V070_TO_REV,
        tag_sha=CHEMLIB_V070_TO_TAG_SHA, record_id="SA-MIGRATION-CHEMLIB-v070")


def chemlib_v080_snapshot(root, upstream):
    return chemlib_bump_snapshot(
        root, upstream, base=CHEMLIB_V080_BASE, commit=CHEMLIB_V080_COMMIT,
        source=CHEMLIB_V070_TO_COMMIT, source_rev=CHEMLIB_V070_TO_REV,
        target=CHEMLIB_V080_TO_COMMIT, target_rev=CHEMLIB_V080_TO_REV,
        tag_sha=CHEMLIB_V080_TO_TAG_SHA, record_id="SA-MIGRATION-CHEMLIB-v080")


def chemlib_v090_snapshot(root, upstream):
    return chemlib_bump_snapshot(
        root, upstream, base=CHEMLIB_V090_BASE, commit=CHEMLIB_V090_COMMIT,
        source=CHEMLIB_V080_TO_COMMIT, source_rev=CHEMLIB_V080_TO_REV,
        target=CHEMLIB_V090_TO_COMMIT, target_rev=CHEMLIB_V090_TO_REV,
        tag_sha=CHEMLIB_V090_TO_TAG_SHA, record_id="SA-MIGRATION-CHEMLIB-v090", allow_promotions=True)


def chemlib_v0100_snapshot(root, upstream):
    return chemlib_bump_snapshot(
        root, upstream, base=CHEMLIB_V0100_BASE, commit=CHEMLIB_V0100_COMMIT,
        source=CHEMLIB_V090_TO_COMMIT, source_rev=CHEMLIB_V090_TO_REV,
        target=CHEMLIB_V0100_TO_COMMIT, target_rev=CHEMLIB_V0100_TO_REV,
        tag_sha=CHEMLIB_V0100_TO_TAG_SHA, record_id="SA-MIGRATION-CHEMLIB-v0100", bind_all_upstream=True)


def chemlib_v0110_snapshot(root, upstream):
    record, affected, new_watches, _ = chemlib_bump_snapshot(
        root, upstream, base=CHEMLIB_V0110_BASE, commit=CHEMLIB_V0110_COMMIT,
        source=CHEMLIB_V0110_FROM_COMMIT, source_rev=CHEMLIB_V0110_FROM_REV,
        target=CHEMLIB_V0110_TO_COMMIT, target_rev=CHEMLIB_V0110_TO_REV,
        tag_sha=CHEMLIB_V0110_TO_TAG_SHA, record_id=CHEMLIB_V0110_RECORD,
        allow_promotions=True, bind_all_upstream=True)
    return record, affected, new_watches


def chemlib_v0120_snapshot(root, upstream):
    require(CHEMLIB_V0120_COMMIT is not None, "missing v0.12.0 lock commit pin")
    record, affected, new_watches, _ = chemlib_bump_snapshot(
        root, upstream, base=CHEMLIB_V0120_BASE, commit=CHEMLIB_V0120_COMMIT,
        source=CHEMLIB_V0120_FROM_COMMIT, source_rev=CHEMLIB_V0120_FROM_REV,
        target=CHEMLIB_V0120_TO_COMMIT, target_rev=CHEMLIB_V0120_TO_REV,
        tag_sha=CHEMLIB_V0120_TO_TAG_SHA, record_id=CHEMLIB_V0120_RECORD,
        allow_promotions=True, bind_all_upstream=True)
    return record, affected, new_watches


def chemlib_v0130_snapshot(root, upstream):
    require(CHEMLIB_V0130_COMMIT is not None and CHEMLIB_V0130_COMMIT != "", "missing v0.13.0 lock commit pin")
    record, affected, new_watches, _ = chemlib_bump_snapshot(
        root, upstream, base=CHEMLIB_V0130_BASE, commit=CHEMLIB_V0130_COMMIT,
        source=CHEMLIB_V0130_FROM_COMMIT, source_rev=CHEMLIB_V0130_FROM_REV,
        target=CHEMLIB_V0130_TO_COMMIT, target_rev=CHEMLIB_V0130_TO_REV,
        tag_sha=CHEMLIB_V0130_TO_TAG_SHA, record_id=CHEMLIB_V0130_RECORD,
        allow_promotions=True, bind_all_upstream=True)
    require(set(record["promoted_entries"]) == set(CHEMLIB_V0130_PROMOTED), "wrong v0.13.0 promotions")
    return record, affected, new_watches


def chemlib_v0140_snapshot(root, upstream):
    require(CHEMLIB_V0140_COMMIT is not None and CHEMLIB_V0140_COMMIT != "", "missing v0.14.0 lock commit pin")
    record, affected, new_watches, _ = chemlib_bump_snapshot(
        root, upstream, base=CHEMLIB_V0140_BASE, commit=CHEMLIB_V0140_COMMIT,
        source=CHEMLIB_V0140_FROM_COMMIT, source_rev=CHEMLIB_V0140_FROM_REV,
        target=CHEMLIB_V0140_TO_COMMIT, target_rev=CHEMLIB_V0140_TO_REV,
        tag_sha=CHEMLIB_V0140_TO_TAG_SHA, record_id=CHEMLIB_V0140_RECORD,
        allow_promotions=True, bind_all_upstream=True)
    require(set(record["promoted_entries"]) == set(CHEMLIB_V0140_PROMOTED), "wrong v0.14.0 promotions")
    return record, affected, new_watches


def chemlib_v0150_snapshot(root, upstream):
    require(CHEMLIB_V0150_COMMIT is not None and CHEMLIB_V0150_COMMIT != "", "missing v0.15.0 lock commit pin")
    record, affected, new_watches, _ = chemlib_bump_snapshot(
        root, upstream, base=CHEMLIB_V0150_BASE, commit=CHEMLIB_V0150_COMMIT,
        source=CHEMLIB_V0150_FROM_COMMIT, source_rev=CHEMLIB_V0150_FROM_REV,
        target=CHEMLIB_V0150_TO_COMMIT, target_rev=CHEMLIB_V0150_TO_REV,
        tag_sha=CHEMLIB_V0150_TO_TAG_SHA, record_id=CHEMLIB_V0150_RECORD,
        allow_promotions=True, bind_all_upstream=True)
    require(set(record["promoted_entries"]) == set(CHEMLIB_V0150_PROMOTED), "wrong v0.15.0 promotions")
    return record, affected, new_watches


def release_source(releases, i):
    if i == 0:
        return CHEMLIB_V0150_TO_REV, CHEMLIB_V0150_TO_COMMIT
    return releases[i - 1]["tag"], releases[i - 1]["commit"]


def release_snapshot(root, upstream, releases, i):
    entry = releases[i]
    source_rev, source = release_source(releases, i)
    record, affected, watches, *_ = chemlib_bump_snapshot(
        root, upstream, base=entry["base_commit"], commit=entry["lock_commit"],
        source=source, source_rev=source_rev, target=entry["commit"], target_rev=entry["tag"],
        tag_sha=entry["tag_sha"], record_id=entry["record_id"],
        allow_promotions=bool(entry["promoted_entries"]), bind_all_upstream=True,
        prior_migrations=[r["frozen_blocks"] for r in releases[:i]])
    require(sorted(record.get("promoted_entries", {})) == entry["promoted_entries"],
            f"wrong {entry['tag']} promotions")
    return record, affected, watches


def chemlib_bump_snapshot(root, upstream, *, base, commit, source, source_rev,
                          target, target_rev, tag_sha, record_id, allow_promotions=False,
                          bind_all_upstream=False, prior_migrations=()):
    """Derive the record and mandatory re-audits solely from pinned Git trees."""
    before, after = blob(root, base, MANIFEST), blob(root, commit, MANIFEST)
    check_chemlib_bump_manifest(before, after, source, source_rev, target, target_rev)
    check_chemlib_bump_lakefile(blob(root, base, "lakefile.toml"), blob(root, commit, "lakefile.toml"),
                                source_rev, target_rev)
    delta = changed(root, base, commit)
    require("lean-toolchain" not in delta, f"changed {target_rev} toolchain")
    local = {p for p in delta if p.startswith("FormalChem/") and p.endswith(".lean")}
    locks = [blob(root, rev, FINGERPRINT_LOCK) for rev in (base, commit)]
    old, new = [json.loads(data, object_pairs_hook=unique_entries)["fingerprints"] for data in locks]
    entries = inventory(blob(root, base, "formalization.yaml"))
    final = inventory(blob(root, commit, "formalization.yaml"))
    promoted, removed = {}, set()
    if not allow_promotions:
        require(active_local(final) == active_local(entries), f"changed {target_rev} local entries")
    else:
        require(active_local(final) <= active_local(entries), "added local entries during bump")
        prior = inventory(blob(upstream, source, "formalization.yaml"))
        core = inventory(blob(upstream, target, "formalization.yaml"))

        def promoted_declarations(item):
            return [n for group in item["verified_declarations"] for n in group["declarations"]]

        for key in sorted(active_local(entries) - active_local(final)):
            entry = entries[key]
            path = entry["path"]
            require(path in tracked(root, base) and path not in tracked(root, commit),
                    f"invalid promotion path: {key}")
            require(key not in prior and key in core and core[key]["status"] == "proved"
                    and core[key]["domain"] == entry["domain"], f"invalid promotion target: {key}")
            left, right = promoted_declarations(entry), promoted_declarations(core[key])
            require(left and len(left) == len(set(left)) and all(n.startswith("FormalChem.") for n in left)
                    and sorted("Chemlib." + n.removeprefix("FormalChem.") for n in left) == sorted(right)
                    and set(left) <= old.keys() and removed.isdisjoint(left),
                    f"invalid promotion declarations: {key}")
            removed.update(left)
            promoted[key] = {"from_module": path, "to_module": core[key]["path"],
                             "removed_declarations": sorted(left)}
    require(old.keys() - removed == new.keys(), f"added or removed {target_rev} fingerprints")
    names = sorted(n for n in new if old[n] != new[n])

    # Include explicit historical watches (also those using pre-split paths).
    blocks = BLOCK.findall(blob(root, base, REGISTRY))
    migrations = {V05_HISTORY_LEN, RESEARCH_HISTORY_LEN, CHEMLIB_V051_HISTORY_LEN,
                  CHEMLIB_V060_HISTORY_LEN, CHEMLIB_V070_HISTORY_LEN, CHEMLIB_V080_HISTORY_LEN,
                  CHEMLIB_V090_HISTORY_LEN, CHEMLIB_V0100_HISTORY_LEN, CHEMLIB_V0110_FROZEN_BLOCKS,
                  CHEMLIB_V0120_FROZEN_BLOCKS, CHEMLIB_V0130_FROZEN_BLOCKS, CHEMLIB_V0140_FROZEN_BLOCKS,
                  CHEMLIB_V0150_FROZEN_BLOCKS, *prior_migrations}
    migrations.update(toolchain_blocks(root, blocks, base))
    rows = latest(block for index, block in enumerate(blocks) if index not in migrations)
    paths = json.loads(blob(root, base, MAPS[0]))["modules"]
    watched = {paths.get(p, {}).get("new_path", p)
               for key in active_local(entries) for p in rows[key]["watched_files"]}
    affected, covered = set(), set()
    for rev, up in ((base, source), (commit, target)):
        graph = {}
        for repo, tree, folder in ((root, rev, "FormalChem"), (upstream, up, "Chemlib")):
            files = git(repo, "ls-tree", "-r", "-z", "--name-only", tree, folder).decode().split("\0")
            for path in files:
                if path.endswith(".lean"):
                    graph[path] = set(internal_imports(blob(repo, tree, path).decode()))
        catalog = entries if rev == base else final
        for key in active_local(catalog):
            entry = catalog[key]
            deps = closure(entry.get("proof_path", entry["path"]), graph)
            watched.update(deps)
            declarations = {n for group in entry["verified_declarations"] for n in group["declarations"]}
            hits = declarations.intersection(names)
            covered.update(hits)
            if allow_promotions and rev == base:
                deps = deps | {paths.get(p, {}).get("new_path", p) for p in rows[key]["watched_files"]}
            if key not in promoted and (hits or local & deps or entry["path"] in local):
                affected.add(key)
        if rev == base:
            previous_watches = watched.copy()
    require(covered == set(names), f"unmapped {target_rev} fingerprint changes")
    # Releases from v0.10.0 bind the entire Chemlib Lean delta, including modules outside
    # the local import graph. Earlier records bind only the watched subset.
    remote = {p for p in changed(upstream, source, target)
              if p.startswith("Chemlib/") and p.endswith(".lean") and (bind_all_upstream or p in watched)}

    def digest(data):
        return hashlib.sha256(data).hexdigest()

    def bindings(repo, start, end, files):
        return {p: {"before_sha256": digest(blob(repo, start, p)) if p in tracked(repo, start) else None,
                    "after_sha256": digest(blob(repo, end, p)) if p in tracked(repo, end) else None} for p in sorted(files)}

    record = {
        "record_id": record_id, "audit_kind": "migration",
        "migration_commit": commit, "source_commit": base,
        "upstream_repo": "FormalChem/chemlib",
        "upstream_from_rev": source_rev, "upstream_from_commit": source,
        "upstream_to_rev": target_rev, "upstream_to_tag_sha": tag_sha,
        "upstream_to_commit": target,
        "manifest_before_sha256": digest(before), "manifest_after_sha256": digest(after),
        "statement_fingerprints_before_sha256": digest(locks[0]),
        "statement_fingerprints_after_sha256": digest(locks[1]),
        "changed_fingerprint_declarations": names,
        "changed_local_files": bindings(root, base, commit, local),
        "upstream_audit_sha256": digest(blob(upstream, target, REGISTRY)),
        "upstream_catalog_sha256": digest(blob(upstream, target, "formalization.yaml")),
        "changed_watched_upstream_files": bindings(upstream, source, target, remote),
    }
    if allow_promotions:
        record["promoted_entries"] = promoted
        return record, affected, watched - previous_watches, set(promoted)
    return record, affected, watched - previous_watches


def check_chemlib_v060(root, upstream, head, blocks, *, offline):
    index, base, commit = CHEMLIB_V060_HISTORY_LEN, CHEMLIB_V060_BASE, CHEMLIB_V060_COMMIT
    frozen = BLOCK.findall(blob(root, base, REGISTRY))
    require(len(frozen) == index and blocks[:index] == frozen, "changed pre-chemlib v0.6.0 audit history")
    require(len(blocks) > index, "missing SA-MIGRATION-CHEMLIB-v060")
    record = yaml.load(blocks[index], Loader=Loader)
    ancestry = git(root, "rev-parse", commit + "^{commit}", commit + "^@").decode().splitlines()
    require(ancestry == [commit, base] and is_ancestor(root, commit, head), "wrong v0.6.0 ancestry")
    require(release_commit(upstream, CHEMLIB_V060_TO_REV, offline=offline) == CHEMLIB_V060_TO_COMMIT
            and is_ancestor(upstream, CHEMLIB_V051_TO_COMMIT, CHEMLIB_V060_TO_COMMIT),
            "invalid chemlib v0.6.0 release")
    expected, affected, new_watches = chemlib_v060_snapshot(root, upstream)
    require(isinstance(record, dict) and record.keys() == expected.keys(), "invalid v0.6.0 migration fields")
    for field, value in expected.items():
        require(record[field] == value, f"unbound v0.6.0 {field}")
    return set(expected["changed_watched_upstream_files"]), affected, new_watches


def check_chemlib_v070(root, upstream, head, blocks, *, offline):
    index, base, commit = CHEMLIB_V070_HISTORY_LEN, CHEMLIB_V070_BASE, CHEMLIB_V070_COMMIT
    frozen = BLOCK.findall(blob(root, base, REGISTRY))
    require(len(frozen) == index and blocks[:index] == frozen, "changed pre-chemlib v0.7.0 audit history")
    require(len(blocks) > index, "missing SA-MIGRATION-CHEMLIB-v070")
    record = yaml.load(blocks[index], Loader=Loader)
    ancestry = git(root, "rev-parse", commit + "^{commit}", commit + "^@").decode().splitlines()
    require(ancestry == [commit, base] and is_ancestor(root, commit, head), "wrong v0.7.0 ancestry")
    require(release_commit(upstream, CHEMLIB_V070_TO_REV, offline=offline) == CHEMLIB_V070_TO_COMMIT
            and is_ancestor(upstream, CHEMLIB_V060_TO_COMMIT, CHEMLIB_V070_TO_COMMIT),
            "invalid chemlib v0.7.0 release")
    expected, affected, new_watches = chemlib_v070_snapshot(root, upstream)
    require(isinstance(record, dict) and record.keys() == expected.keys(), "invalid v0.7.0 migration fields")
    for field, value in expected.items():
        require(record[field] == value, f"unbound v0.7.0 {field}")
    return set(expected["changed_watched_upstream_files"]), affected, new_watches


def check_chemlib_v080(root, upstream, head, blocks, *, offline):
    index, base, commit = CHEMLIB_V080_HISTORY_LEN, CHEMLIB_V080_BASE, CHEMLIB_V080_COMMIT
    frozen = BLOCK.findall(blob(root, base, REGISTRY))
    require(len(frozen) == index and blocks[:index] == frozen, "changed pre-chemlib v0.8.0 audit history")
    require(len(blocks) > index, "missing SA-MIGRATION-CHEMLIB-v080")
    record = yaml.load(blocks[index], Loader=Loader)
    ancestry = git(root, "rev-parse", commit + "^{commit}", commit + "^@").decode().splitlines()
    require(ancestry == [commit, base] and is_ancestor(root, commit, head), "wrong v0.8.0 ancestry")
    require(release_commit(upstream, CHEMLIB_V080_TO_REV, offline=offline) == CHEMLIB_V080_TO_COMMIT
            and is_ancestor(upstream, CHEMLIB_V070_TO_COMMIT, CHEMLIB_V080_TO_COMMIT),
            "invalid chemlib v0.8.0 release")
    expected, affected, new_watches = chemlib_v080_snapshot(root, upstream)
    require(isinstance(record, dict) and record.keys() == expected.keys(), "invalid v0.8.0 migration fields")
    for field, value in expected.items():
        require(record[field] == value, f"unbound v0.8.0 {field}")
    return set(expected["changed_watched_upstream_files"]), affected, new_watches


def check_chemlib_v090(root, upstream, head, blocks, *, offline):
    index, base, commit = CHEMLIB_V090_HISTORY_LEN, CHEMLIB_V090_BASE, CHEMLIB_V090_COMMIT
    frozen = BLOCK.findall(blob(root, base, REGISTRY))
    require(len(frozen) == index and blocks[:index] == frozen, "changed pre-chemlib v0.9.0 audit history")
    require(len(blocks) > index, "missing SA-MIGRATION-CHEMLIB-v090")
    record = yaml.load(blocks[index], Loader=Loader)
    ancestry = git(root, "rev-parse", commit + "^{commit}", commit + "^@").decode().splitlines()
    require(ancestry == [commit, base] and is_ancestor(root, commit, head), "wrong v0.9.0 ancestry")
    require(release_commit(upstream, CHEMLIB_V090_TO_REV, offline=offline) == CHEMLIB_V090_TO_COMMIT
            and is_ancestor(upstream, CHEMLIB_V080_TO_COMMIT, CHEMLIB_V090_TO_COMMIT),
            "invalid chemlib v0.9.0 release")
    expected, affected, new_watches, promoted = chemlib_v090_snapshot(root, upstream)
    require(isinstance(record, dict) and record.keys() == expected.keys(), "invalid v0.9.0 migration fields")
    for field, value in expected.items():
        require(record[field] == value, f"unbound v0.9.0 {field}")
    return set(expected["changed_watched_upstream_files"]), affected, new_watches, promoted


def check_chemlib_v0100(root, upstream, head, blocks, *, offline):
    index, base, commit = CHEMLIB_V0100_HISTORY_LEN, CHEMLIB_V0100_BASE, CHEMLIB_V0100_COMMIT
    frozen = BLOCK.findall(blob(root, base, REGISTRY))
    require(len(frozen) == index and blocks[:index] == frozen, "changed pre-chemlib v0.10.0 audit history")
    require(len(blocks) > index, "missing SA-MIGRATION-CHEMLIB-v0100")
    record = yaml.load(blocks[index], Loader=Loader)
    ancestry = git(root, "rev-parse", commit + "^{commit}", commit + "^@").decode().splitlines()
    require(ancestry == [commit, base] and is_ancestor(root, commit, head), "wrong v0.10.0 ancestry")
    require(release_commit(upstream, CHEMLIB_V0100_TO_REV, offline=offline) == CHEMLIB_V0100_TO_COMMIT
            and is_ancestor(upstream, CHEMLIB_V090_TO_COMMIT, CHEMLIB_V0100_TO_COMMIT),
            "invalid chemlib v0.10.0 release")
    expected, affected, new_watches = chemlib_v0100_snapshot(root, upstream)
    require(isinstance(record, dict) and record.keys() == expected.keys(), "invalid v0.10.0 migration fields")
    for field, value in expected.items():
        require(record[field] == value, f"unbound v0.10.0 {field}")
    return set(expected["changed_watched_upstream_files"]), affected, new_watches


def check_chemlib_v0110(root, upstream, head, blocks, *, offline):
    index, base, commit = CHEMLIB_V0110_FROZEN_BLOCKS, CHEMLIB_V0110_BASE, CHEMLIB_V0110_COMMIT
    frozen = BLOCK.findall(blob(root, base, REGISTRY))
    require(len(frozen) == index and blocks[:index] == frozen, "changed pre-chemlib v0.11.0 audit history")
    require(len(blocks) > index, f"missing {CHEMLIB_V0110_RECORD}")
    record = yaml.load(blocks[index], Loader=Loader)
    ancestry = git(root, "rev-parse", commit + "^{commit}", commit + "^@").decode().splitlines()
    require(ancestry == [commit, base] and is_ancestor(root, commit, head), "wrong v0.11.0 ancestry")
    require(release_commit(upstream, CHEMLIB_V0110_TO_REV, offline=offline) == CHEMLIB_V0110_TO_COMMIT
            and is_ancestor(upstream, CHEMLIB_V0110_FROM_COMMIT, CHEMLIB_V0110_TO_COMMIT),
            "invalid chemlib v0.11.0 release")
    expected, affected, new_watches = chemlib_v0110_snapshot(root, upstream)
    require(isinstance(record, dict) and record.keys() == expected.keys(), "invalid v0.11.0 migration fields")
    for field, value in expected.items():
        require(record[field] == value, f"unbound v0.11.0 {field}")
    return set(expected["changed_watched_upstream_files"]), affected, new_watches, set(expected["promoted_entries"])


def check_chemlib_v0120(root, upstream, head, blocks, *, offline):
    index, base, commit = CHEMLIB_V0120_FROZEN_BLOCKS, CHEMLIB_V0120_BASE, CHEMLIB_V0120_COMMIT
    frozen = BLOCK.findall(blob(root, base, REGISTRY))
    require(len(frozen) == index and blocks[:index] == frozen, "changed pre-chemlib v0.12.0 audit history")
    require(len(blocks) > index, f"missing {CHEMLIB_V0120_RECORD}")
    require(commit is not None, "missing v0.12.0 lock commit pin")
    record = yaml.load(blocks[index], Loader=Loader)
    ancestry = git(root, "rev-parse", commit + "^{commit}", commit + "^@").decode().splitlines()
    require(ancestry == [commit, base] and is_ancestor(root, commit, head), "wrong v0.12.0 ancestry")
    require(release_commit(upstream, CHEMLIB_V0120_TO_REV, offline=offline) == CHEMLIB_V0120_TO_COMMIT
            and is_ancestor(upstream, CHEMLIB_V0120_FROM_COMMIT, CHEMLIB_V0120_TO_COMMIT),
            "invalid chemlib v0.12.0 release")
    expected, affected, new_watches = chemlib_v0120_snapshot(root, upstream)
    require(isinstance(record, dict) and record.keys() == expected.keys(), "invalid v0.12.0 migration fields")
    for field, value in expected.items():
        require(record[field] == value, f"unbound v0.12.0 {field}")
    return set(expected["changed_watched_upstream_files"]), affected, new_watches, set(expected["promoted_entries"])


def check_chemlib_v0130(root, upstream, head, blocks, *, offline):
    index, base, commit = CHEMLIB_V0130_FROZEN_BLOCKS, CHEMLIB_V0130_BASE, CHEMLIB_V0130_COMMIT
    frozen = BLOCK.findall(blob(root, base, REGISTRY))
    require(len(frozen) == index and blocks[:index] == frozen, "changed pre-chemlib v0.13.0 audit history")
    require(len(blocks) > index, f"missing {CHEMLIB_V0130_RECORD}")
    require(commit, "missing v0.13.0 lock commit pin")
    record = yaml.load(blocks[index], Loader=Loader)
    ancestry = git(root, "rev-parse", commit + "^{commit}", commit + "^@").decode().splitlines()
    require(ancestry == [commit, base] and is_ancestor(root, commit, head), "wrong v0.13.0 ancestry")
    require(release_commit(upstream, CHEMLIB_V0130_TO_REV, offline=offline) == CHEMLIB_V0130_TO_COMMIT
            and is_ancestor(upstream, CHEMLIB_V0130_FROM_COMMIT, CHEMLIB_V0130_TO_COMMIT),
            "invalid chemlib v0.13.0 release")
    expected, affected, new_watches = chemlib_v0130_snapshot(root, upstream)
    require(isinstance(record, dict) and record.keys() == expected.keys(), "invalid v0.13.0 migration fields")
    for field, value in expected.items():
        require(record[field] == value, f"unbound v0.13.0 {field}")
    return set(expected["changed_watched_upstream_files"]), affected, new_watches, set(expected["promoted_entries"])


def check_chemlib_v0140(root, upstream, head, blocks, *, offline):
    index, base, commit = CHEMLIB_V0140_FROZEN_BLOCKS, CHEMLIB_V0140_BASE, CHEMLIB_V0140_COMMIT
    frozen = BLOCK.findall(blob(root, base, REGISTRY))
    require(len(frozen) == index and blocks[:index] == frozen, "changed pre-chemlib v0.14.0 audit history")
    require(len(blocks) > index, f"missing {CHEMLIB_V0140_RECORD}")
    require(commit, "missing v0.14.0 lock commit pin")
    record = yaml.load(blocks[index], Loader=Loader)
    ancestry = git(root, "rev-parse", commit + "^{commit}", commit + "^@").decode().splitlines()
    require(ancestry == [commit, base] and is_ancestor(root, commit, head), "wrong v0.14.0 ancestry")
    require(release_commit(upstream, CHEMLIB_V0140_TO_REV, offline=offline) == CHEMLIB_V0140_TO_COMMIT
            and is_ancestor(upstream, CHEMLIB_V0140_FROM_COMMIT, CHEMLIB_V0140_TO_COMMIT),
            "invalid chemlib v0.14.0 release")
    expected, affected, new_watches = chemlib_v0140_snapshot(root, upstream)
    require(isinstance(record, dict) and record.keys() == expected.keys(), "invalid v0.14.0 migration fields")
    for field, value in expected.items():
        require(record[field] == value, f"unbound v0.14.0 {field}")
    return set(expected["changed_watched_upstream_files"]), affected, new_watches, set(expected["promoted_entries"])


def check_chemlib_v0150(root, upstream, head, blocks, *, offline):
    index, base, commit = CHEMLIB_V0150_FROZEN_BLOCKS, CHEMLIB_V0150_BASE, CHEMLIB_V0150_COMMIT
    frozen = BLOCK.findall(blob(root, base, REGISTRY))
    require(len(frozen) == index and blocks[:index] == frozen, "changed pre-chemlib v0.15.0 audit history")
    require(len(blocks) > index, f"missing {CHEMLIB_V0150_RECORD}")
    require(commit, "missing v0.15.0 lock commit pin")
    record = yaml.load(blocks[index], Loader=Loader)
    ancestry = git(root, "rev-parse", commit + "^{commit}", commit + "^@").decode().splitlines()
    require(ancestry == [commit, base] and is_ancestor(root, commit, head), "wrong v0.15.0 ancestry")
    require(release_commit(upstream, CHEMLIB_V0150_TO_REV, offline=offline) == CHEMLIB_V0150_TO_COMMIT
            and is_ancestor(upstream, CHEMLIB_V0150_FROM_COMMIT, CHEMLIB_V0150_TO_COMMIT),
            "invalid chemlib v0.15.0 release")
    expected, affected, new_watches = chemlib_v0150_snapshot(root, upstream)
    require(isinstance(record, dict) and record.keys() == expected.keys(), "invalid v0.15.0 migration fields")
    for field, value in expected.items():
        require(record[field] == value, f"unbound v0.15.0 {field}")
    return set(expected["changed_watched_upstream_files"]), affected, new_watches, set(expected["promoted_entries"])


def check_release(root, upstream, head, blocks, releases, i, *, offline):
    entry = releases[i]
    tag, index = entry["tag"], entry["frozen_blocks"]
    base, commit = entry["base_commit"], entry["lock_commit"]
    frozen = BLOCK.findall(blob(root, base, REGISTRY))
    require(len(frozen) == index and blocks[:index] == frozen, f"changed pre-chemlib {tag} audit history")
    require(len(blocks) > index, f"missing {entry['record_id']}")
    record = yaml.load(blocks[index], Loader=Loader)
    ancestry = git(root, "rev-parse", commit + "^{commit}", commit + "^@").decode().splitlines()
    require(ancestry == [commit, base] and is_ancestor(root, commit, head), f"wrong {tag} ancestry")
    _, source = release_source(releases, i)
    require(release_commit(upstream, tag, offline=offline, releases=releases) == entry["commit"]
            and is_ancestor(upstream, source, entry["commit"]), f"invalid chemlib {tag} release")
    expected, affected, watches = release_snapshot(root, upstream, releases, i)
    require(isinstance(record, dict) and record.keys() == expected.keys(), f"invalid {tag} migration fields")
    for field, value in expected.items():
        require(record[field] == value, f"unbound {tag} {field}")
    return set(expected["changed_watched_upstream_files"]), affected, watches


AUDITOR_PREFIX = re.compile(
    r"(?:(?P<openai>g[p]t|openai|codex)|(?P<google>gem[i]ni|google)|"
    r"clau[d]e|deepseek|kimi|qwen|llama|grok)(?=$|[._ -]|\d)")


def auditor_family(key):
    match = AUDITOR_PREFIX.match(key.lower()) if isinstance(key, str) else None
    require(match, f"unknown auditor family: {key}")
    return match.lastgroup or match[0]


AUTHOR_FIELDS = {"author_kind", "generating_model_family", "generating_model_families"}


def check_author_provenance(row):
    rid = row.get("record_id")
    provenance = row.get("provenance")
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


def has_author_source(row):
    provenance = row.get("provenance")
    return isinstance(provenance, dict) and not AUTHOR_FIELDS.isdisjoint(provenance)


def check_successor(record, previous, source):
    key = record["entry_id"]
    version = int(previous["record_id"].rsplit("-v", 1)[1]) + 1 if previous else 1
    require(record["record_id"] == f"SA-{key}-v{version}", f"version gap: {key}")
    require(record.get("supersedes") == (previous["record_id"] if previous else None),
            f"invalid supersedes: {key}")
    require(record.get("audit_kind") == "catalog_entry", f"invalid audit kind: {key}")
    names = check_record(record)
    families = {auditor_family(name) for name in record["auditors"]}
    require(len(families) == 2, f"expected distinct auditor families: {key}")
    required = {MANIFEST, "lean-toolchain", record["module"], *internal_imports(source)}
    missing = required - set(record["watched_files"])
    require(not missing, f"incomplete watch set: {key}: {sorted(missing)}")
    return names


class Stale(ValueError):
    """Current catalog or watched-file drift, eligible for local pre-audit."""


def check_entry(entry, module, names):
    actual = {n for g in entry["verified_declarations"] for n in g["declarations"]}
    if entry["status"] != "proved" or module != entry["path"] or actual != names:
        raise Stale(f"stale catalog: {entry['id']}")


def check_evidence(record):
    rid = record["record_id"]
    require("caveats" in record, f"missing caveats field: {rid}")
    caveats = record["caveats"]
    require(isinstance(caveats, list) and all(substantive(c) for c in caveats),
            f"missing or invalid caveats: {rid}")
    if record["verdict"] == "verified_with_caveats":
        require(bool(caveats), f"missing or invalid caveats: {rid}")
    elif record["verdict"] == "verified_faithful":
        require(caveats == [], f"unexpected caveats: {rid}")
    provenance = record.get("provenance")
    rev = record.get("audited_commit")
    require(isinstance(provenance, dict) and provenance.get("independent_of_author") is True
            and isinstance(rev, str) and re.fullmatch("[0-9a-f]{40}", rev)
            and provenance.get("review_commit") == rev, f"invalid provenance: {rid}")


def check_toolchain_watch(path, crossed):
    if path not in CURRENT_CONFIG and any(path in row["changed_files"] for row in crossed):
        raise Stale(f"stale watched file: {path}")


def check_tail(blocks, pre_rows, snapshot, *, first_block=RESEARCH_HISTORY_LEN + 2,
               toolchain_migrations=None, require_author=False):
    """Replay every appended version against its own audited snapshot."""
    predecessors = pre_rows.copy()
    for block_number, block in enumerate(blocks, start=first_block):
        record = yaml.load(block, Loader=Loader)
        if toolchain_migrations and block_number - 1 in toolchain_migrations:
            require(record == toolchain_migrations[block_number - 1], "unvalidated toolchain migration")
            continue
        require(isinstance(record, dict) and record.get("audit_kind") == "catalog_entry"
                and isinstance(record.get("entry_id"), str) and record["entry_id"],
                f"expected catalog_entry at block {block_number}")
        if block_number > V051_HISTORY_LEN:
            check_evidence(record)
        if require_author or has_author_source(record):
            check_author_provenance(record)
        key = record["entry_id"]
        entry, source = snapshot(record)
        names = check_successor(record, predecessors.get(key), source)
        check_entry(entry, record["module"], names)
        predecessors[key] = record
    return predecessors


def check_audit(root, entries, kernel, pre_audit=False, *, offline=False):
    releases = check_lineage(root)["chemlib_releases"]
    upstream = root / ".lake/packages/chemlib"
    head = git(root, "rev-parse", "HEAD").decode().strip()

    @lru_cache(None)
    def catalog(rev):
        return inventory(blob(root, rev, "formalization.yaml"))

    history = BLOCK.findall(blob(root, BASE, REGISTRY))
    blocks = BLOCK.findall((root / REGISTRY).read_bytes())
    require(len(history) == V05_HISTORY_LEN and blocks[:len(history)] == history and
            blocks == BLOCK.findall((root / MIRROR).read_bytes()), "changed bilingual audit history")
    require(is_ancestor(root, V051_BASE, head), "audit history does not descend from v0.5.1")
    frozen = BLOCK.findall(blob(root, V051_BASE, REGISTRY))
    require(len(frozen) == V051_HISTORY_LEN and blocks[:V051_HISTORY_LEN] == frozen,
            "changed v0.5.1 audit history")
    original = latest(history)
    research = None
    tail = []
    bound_v060 = None
    required_v060 = set()
    new_watches_v060 = set()
    bound_v070 = None
    required_v070 = set()
    new_watches_v070 = set()
    bound_v080 = None
    required_v080 = set()
    new_watches_v080 = set()
    chemlib_upgrade_commit = None
    bound_changed_upstream = set()
    # Only the uncommitted migration and its single source commit may lack
    # SA-MIGRATION-v05. Never infer a historical pin from a later HEAD.
    if blocks == history:
        require(head == BASE or git(root, "rev-parse", "HEAD^").decode().strip() == BASE,
                "missing SA-MIGRATION-v05")
        first = None if head == BASE else head
        up_first = STAGING
        pin = next((p["inputRev"] for p in json.loads(blob(root, first, MANIFEST))["packages"]
                    if p["name"] == "chemlib"), None)
        require(pin in {STAGING, "v0.5.0"}, "unapproved staging revision")
        migration = None
        rows = original
    else:
        migration = yaml.load(blocks[len(history)], Loader=Loader)
        require(migration["record_id"] == "SA-MIGRATION-v05" and
                migration["upstream_repo"] == "FormalChem/chemlib" and
                migration["upstream_rev"] == "v0.5.0", "invalid migration record")
        first, up_first, pin = migration["migration_commit"], migration["upstream_commit"], "v0.5.0"
        ancestor(root, BASE, first)
        ancestor(root, first, head)
        require(git(root, "rev-parse", first + "^").decode().strip() == BASE, "wrong migration base")
        require(re.fullmatch("[a-f0-9]{40}", up_first), "invalid migration upstream")
        # The research split inserts exactly one migration record at the pinned
        # index RESEARCH_HISTORY_LEN (the 794th YAML block). Its position is fixed,
        # never "last", so later legitimate entry audits can be appended after it
        # and a movable or duplicated block can never be trusted. Once HEAD is past
        # the frozen base the record is mandatory: deleting any audit block would
        # otherwise silently drop the repository back into pre-split mode.
        pre_research = None
        split_required = head != RESEARCH_BASE and is_ancestor(root, RESEARCH_BASE, head)
        require(not split_required or len(blocks) > RESEARCH_HISTORY_LEN,
                "missing SA-MIGRATION-RESEARCH-v1")
        if len(blocks) > RESEARCH_HISTORY_LEN:
            research = yaml.load(blocks[RESEARCH_HISTORY_LEN], Loader=Loader)
            require(research.get("record_id") == "SA-MIGRATION-RESEARCH-v1",
                    "expected SA-MIGRATION-RESEARCH-v1 at the pinned position")
            pre_research = BLOCK.findall(blob(root, RESEARCH_BASE, REGISTRY))
            require(len(pre_research) == RESEARCH_HISTORY_LEN,
                    "wrong pre-research audit history length")
            require(blocks[:RESEARCH_HISTORY_LEN] == pre_research,
                    "changed pre-research audit history")
            tail = blocks[RESEARCH_HISTORY_LEN + 1:CHEMLIB_V051_HISTORY_LEN]
        if len(blocks) > CHEMLIB_V051_HISTORY_LEN or (
                head != CHEMLIB_V051_BASE and is_ancestor(root, CHEMLIB_V051_BASE, head)):
            chemlib_upgrade_commit, bound_changed_upstream = check_chemlib_upgrade(
                root, upstream, head, blocks, up_first, offline=offline)
        rows = latest(history + blocks[len(history) + 1:RESEARCH_HISTORY_LEN] + tail)

    # The companion-repo split transfers a fixed set of accompanying papers,
    # frontier conjectures and comparator challenges out of the working tree while
    # retaining their full audit history above. The legitimate set is derived from
    # the frozen pre-split catalog by path; the appended migration block is only
    # ever compared against that derivation, never trusted to define it, so a core
    # `FormalChem/` entry can never be smuggled into the transfer list.
    TRANSFERRED = set()
    research_source = None
    research_up_rev = None
    if research is not None:
        require(research.get("migrated_to_repo") == "FormalChem/FormalChem-Research",
                "invalid research migration target")
        require(research.get("source_commit") == RESEARCH_BASE, "wrong research source commit")
        research_source = RESEARCH_BASE
        research_up_rev = upstream_rev(blob(root, research_source, MANIFEST))
        ancestor(root, first, research_source)
        ancestor(root, research_source, head)

        # Independently derive the legitimate transferred set from the frozen
        # pre-split catalog by path prefix.
        pre_catalog = catalog(RESEARCH_BASE)
        expected_transferred = {eid for eid, entry in pre_catalog.items()
                                if entry["path"].startswith(RESEARCH_PREFIXES)}
        require(len(expected_transferred) == TRANSFERRED_ENTRY_COUNT, "wrong transferred entry count")
        require(not any(pre_catalog[eid]["path"].startswith("FormalChem/")
                        for eid in expected_transferred),
                "transferred set contains a core entry")
        listed = research.get("transferred_entries")
        require(isinstance(listed, list) and len(set(listed)) == len(listed),
                "research transferred-entry list malformed")
        require(set(listed) == expected_transferred, "research transferred-entry set mismatch")
        require(not (expected_transferred & catalog(head).keys()),
                "transferred entry present in the head catalog")
        require(not (expected_transferred & entries.keys()),
                "transferred entry present in the working registry")

        # Independently derive the audited / unaudited partition from the frozen
        # pre-split history, not from the migration block's own claim.
        pre_rows = latest(pre_research[:len(history)] + pre_research[len(history) + 1:])
        audited = expected_transferred & pre_rows.keys()
        transferred_records = research.get("transferred_records", [])
        require(isinstance(transferred_records, list) and
                len(transferred_records) == len(audited) and
                set(transferred_records) == {pre_rows[k]["record_id"] for k in audited},
                "research transferred-record set mismatch")
        unaudited = expected_transferred - audited
        unaudited_listed = research.get("unaudited_transferred_entries", [])
        require(isinstance(unaudited_listed, list) and
                len(unaudited_listed) == len(unaudited) and
                set(unaudited_listed) == unaudited, "research unaudited set mismatch")

        require(hashlib.sha256(blob(root, RESEARCH_BASE,
                "scripts/statement_hashes.json")).hexdigest() ==
                research.get("statement_locks_before_sha256"), "research statement-lock drift")
        TRANSFERRED = expected_transferred

    before = blob(root, BASE, MANIFEST)
    after = blob(root, first, MANIFEST)
    if pin == "v0.5.0":
        tagged = release_commit(upstream, pin, offline=offline)
        if migration:
            require(tagged == up_first, "migration record does not match chemlib tag")
        else:
            up_first = tagged
    check_manifest(before, after, up_first, pin)
    current = current_dependency(root, upstream, offline=offline, releases=releases)
    require(current == up_first or chemlib_upgrade_commit is not None, "missing SA-MIGRATION-CHEMLIB-v051")
    if first:
        require(current == upstream_rev(blob(root, head, MANIFEST)), "uncommitted dependency drift")
    maps = []
    for path in MAPS:
        raw = blob(root, first, path)
        require(raw == (root / path).read_bytes() == blob(upstream, up_first, path)
                and (not first or raw == blob(root, head, path)), f"changed map: {path}")
        maps.append(raw)
    if migration:
        for field, data in zip(("module_map_sha256", "fqn_map_sha256",
                                "manifest_before_sha256", "manifest_after_sha256"), [*maps, before, after]):
            require(migration[field] == hashlib.sha256(data).hexdigest(), f"unbound {field}")

    table, fqns = map(json.loads, maps)
    require(table["schema_version"] == 2 and table["generated_from_commit"] == BASE,
            "invalid migration map")
    replay = Replay(table, fqns, lambda p: blob(root, BASE, p))
    local = catalog(first)
    core = inventory(blob(upstream, up_first, "formalization.yaml"))
    require(not local.keys() & core.keys() and len(core) == 126, "overlapping migration catalogs")
    moved = core.keys() | {INFRA}
    retained = original.keys() - moved
    require(moved <= original.keys() and Counter(original[k]["verdict"] for k in retained) ==
            dict(zip(VERDICTS, (10, 17, 7))), "wrong migration ownership")
    if migration:
        require(migration["migrated_to_repo"] == "FormalChem/chemlib" and
                set(migration["migrated_records"]) == {original[k]["record_id"] for k in moved},
                "wrong upstream audit transfer")

    bound_v090, required_v090, new_watches_v090, promoted_v090 = None, set(), set(), set()
    bound_v0100, required_v0100, new_watches_v0100 = None, set(), set()
    bound_v0110, required_v0110, new_watches_v0110, promoted_v0110 = None, set(), set(), set()
    bound_v0120, required_v0120, new_watches_v0120, promoted_v0120 = None, set(), set(), set()
    bound_v0130, required_v0130, new_watches_v0130 = None, set(), set()
    bound_v0140, required_v0140, new_watches_v0140, promoted_v0140 = None, set(), set(), set()
    bound_v0150, required_v0150, new_watches_v0150, promoted_v0150 = None, set(), set(), set()
    promotion_ends = {}
    toolchain_migrations = toolchain_blocks(root, blocks, head)

    # Records appended after the pinned migration block must never shadow an entry
    # that has left this repository: neither a transferred research entry nor an
    # upstream chemlib entry may gain a later local record. Their representative row
    # is frozen to the pre-split history and is re-checked here for exact equality.
    def snapshot(record, *, historical_base=CHEMLIB_V090_BASE):
        record_id = record.get("record_id") or ""
        entry_id = record.get("entry_id")
        match = re.fullmatch(r"(SA-.+)-v[1-9]\d*", record_id)
        key = entry_id if entry_id else (match[1] if match else record_id)
        require(key not in TRANSFERRED and key not in moved and entry_id not in TRANSFERRED,
                "appended audit record shadows a transferred or upstream entry")
        require(entry_id not in promotion_ends,
                "appended audit record shadows a promoted entry")
        require(entry_id and (entry_id in entries
                or (historical_base and entry_id in catalog(historical_base))),
                f"unknown local entry: {record_id}")
        rev = record["audited_commit"]
        ancestor(root, rev, head)
        ancestor(root, first, rev)
        return catalog(rev)[entry_id], blob(root, rev, record["module"]).decode()

    if tail:
        predecessors = check_tail(tail, pre_rows, snapshot)
    for key in TRANSFERRED:
        require(rows.get(key) == pre_rows.get(key),
                "transferred audit row drifted from frozen history")

    @lru_cache(None)
    def phase_one(rev, path):
        target = replay.paths.get(path, {})
        dest = target.get("new_path", path)
        remote = target.get("repo") == "chemlib"
        data = blob(root, rev, path)
        if path == MANIFEST:
            check_manifest(data, after, up_first, pin)
        else:
            expected = replay.rewrite(path, data)
            actual = blob(upstream, up_first, dest) if remote else blob(root, first, dest)
            require(actual == expected, f"stale migration: {path}")
        return remote, dest

    @lru_cache(None)
    def unchanged(remote, path, rev, end=None, worktree=True):
        repo, default_end = (upstream, current) if remote else (root, head if first else None)
        end = default_end if end is None else end
        stale = path in changed(repo, rev, end)
        if stale and not remote and path == "lakefile.toml" and toolchain_migrations:
            stale = not config_equiv(path, blob(root, rev, path), blob(root, end, path))
        if worktree:
            stale = (stale or not (repo / path).is_file() or
                     (end is not None and path not in tracked(repo, end)) or
                     blob(repo, end, path) != (repo / path).read_bytes())
        if stale:
            raise Stale(f"stale watched file: {path}")

    # A lock change alone must never authorize a different migration.
    # This includes the previously unaudited NH3SynthesisDeepTheory statement.
    lock = "scripts/statement_hashes.json"
    old_locks = json.loads(blob(root, BASE, lock))
    migrated_locks = json.loads(blob(root, first, lock))
    # The 19 frozen statement locks all cover transferred research statements. After
    # the split they leave the working tree, so their continued presence is bound to
    # the frozen pre-split commit (and its hash, via the research record) rather than
    # to the now-empty working-tree lock.
    frozen_locks = (json.loads(blob(root, research_source, lock)) if research_source
                    else json.loads((root / lock).read_bytes()))
    require(len(old_locks) == 19 and old_locks.keys() == migrated_locks.keys()
            and old_locks.keys() <= frozen_locks.keys(),
            "missing statement lock")
    for path in old_locks:
        phase_one(BASE, path)
        require(hashlib.sha256(blob(root, first, path)).hexdigest() == migrated_locks[path],
                f"invalid migration lock: {path}")

    # All five moved suite assets are immutable in the initial snapshot,
    # including the registry and READMEs outside active watch sets.
    for path in table["non_lean_files"]:
        phase_one(BASE, path)

    graph = import_graph(root, upstream)
    active = active_local(entries)
    require(not active & moved, "upstream entry present in local catalog")
    dependencies = {key: closure(entries[key].get("proof_path", entries[key]["path"]), graph)
                    for key in active}
    origins = {row["audited_commit"] for row in original.values()}
    if chemlib_upgrade_commit is not None:
        # Verify changed_watched_upstream_files matches the exact immutable
        # pre-upgrade watched upstream intersection at CHEMLIB_V051_BASE.
        base_blocks = BLOCK.findall(blob(root, CHEMLIB_V051_BASE, REGISTRY))
        base_rows = latest(
            base_blocks[:len(history)]
            + base_blocks[len(history) + 1:RESEARCH_HISTORY_LEN]
            + base_blocks[RESEARCH_HISTORY_LEN + 1:]
        )
        base_entries = catalog(CHEMLIB_V051_BASE)
        base_active = active_local(base_entries)
        base_graph = {}
        for p in git(root, "ls-tree", "-r", "-z", "--name-only", CHEMLIB_V051_BASE, "FormalChem").decode().split("\0"):
            if p.endswith(".lean"):
                base_graph[p] = set(internal_imports(blob(root, CHEMLIB_V051_BASE, p).decode()))
        for p in git(upstream, "ls-tree", "-r", "-z", "--name-only", CHEMLIB_V051_TO_COMMIT, "Chemlib").decode().split("\0"):
            if p.endswith(".lean"):
                base_graph[p] = set(internal_imports(blob(upstream, CHEMLIB_V051_TO_COMMIT, p).decode()))
        base_watched_up = set()
        for bkey in base_active:
            brow = base_rows[bkey]
            if brow["audited_commit"] in origins:
                for p in brow["watched_files"]:
                    target_info = replay.paths.get(p, {})
                    if target_info.get("repo") == "chemlib":
                        base_watched_up.add(target_info.get("new_path", p))
            else:
                for p in brow["watched_files"]:
                    if p.startswith("Chemlib/"):
                        base_watched_up.add(p)
            for p in closure(base_entries[bkey].get("proof_path", base_entries[bkey]["path"]), base_graph):
                if p.startswith("Chemlib/"):
                    base_watched_up.add(p)
        changed_in_upgrade = {p for p in changed(upstream, up_first, CHEMLIB_V051_TO_COMMIT) if p.startswith("Chemlib/")}
        expected_changed_watched = base_watched_up & changed_in_upgrade
        require(bound_changed_upstream == expected_changed_watched,
                "changed_watched_upstream_files set mismatch")
    else:
        changed_in_upgrade = set()
    if len(blocks) > CHEMLIB_V060_HISTORY_LEN or (
            head != CHEMLIB_V060_BASE and is_ancestor(root, CHEMLIB_V060_BASE, head)):
        bound_v060, required_v060, new_watches_v060 = check_chemlib_v060(
            root, upstream, head, blocks, offline=offline)
        post_v060 = blocks[CHEMLIB_V060_HISTORY_LEN + 1:CHEMLIB_V070_HISTORY_LEN]
        if post_v060:
            def upgraded_snapshot(record):
                require(is_ancestor(root, CHEMLIB_V060_COMMIT, record["audited_commit"]),
                        f"pre-v0.6.0 audit: {record['entry_id']}")
                return snapshot(record)

            rows = check_tail(post_v060, predecessors, upgraded_snapshot,
                              first_block=CHEMLIB_V060_HISTORY_LEN + 2)
    require(current != CHEMLIB_V060_TO_COMMIT or bound_v060 is not None, "missing SA-MIGRATION-CHEMLIB-v060")
    if len(blocks) > CHEMLIB_V070_HISTORY_LEN or (
            head != CHEMLIB_V070_BASE and is_ancestor(root, CHEMLIB_V070_BASE, head)):
        bound_v070, required_v070, new_watches_v070 = check_chemlib_v070(
            root, upstream, head, blocks, offline=offline)
        post_v070 = blocks[CHEMLIB_V070_HISTORY_LEN + 1:CHEMLIB_V080_HISTORY_LEN]
        if post_v070:
            def v070_snapshot(record):
                require(is_ancestor(root, CHEMLIB_V070_COMMIT, record["audited_commit"]),
                        f"pre-v0.7.0 audit: {record['entry_id']}")
                return snapshot(record)

            rows = check_tail(post_v070, rows, v070_snapshot,
                              first_block=CHEMLIB_V070_HISTORY_LEN + 2)
    require(current != CHEMLIB_V070_TO_COMMIT or bound_v070 is not None, "missing SA-MIGRATION-CHEMLIB-v070")
    if len(blocks) > CHEMLIB_V080_HISTORY_LEN or (
            head != CHEMLIB_V080_BASE and is_ancestor(root, CHEMLIB_V080_BASE, head)):
        bound_v080, required_v080, new_watches_v080 = check_chemlib_v080(
            root, upstream, head, blocks, offline=offline)
        post_v080 = blocks[CHEMLIB_V080_HISTORY_LEN + 1:CHEMLIB_V090_HISTORY_LEN]
        if post_v080:
            def v080_snapshot(record):
                require(is_ancestor(root, CHEMLIB_V080_COMMIT, record["audited_commit"]),
                        f"pre-v0.8.0 audit: {record['entry_id']}")
                return snapshot(record)

            rows = check_tail(post_v080, rows, v080_snapshot,
                              first_block=CHEMLIB_V080_HISTORY_LEN + 2)
    require(current != CHEMLIB_V080_TO_COMMIT or bound_v080 is not None, "missing SA-MIGRATION-CHEMLIB-v080")
    if len(blocks) > CHEMLIB_V090_HISTORY_LEN or (
            head != CHEMLIB_V090_BASE and is_ancestor(root, CHEMLIB_V090_BASE, head)):
        bound_v090, required_v090, new_watches_v090, promoted_v090 = check_chemlib_v090(
            root, upstream, head, blocks, offline=offline)
        promotion_ends.update(dict.fromkeys(promoted_v090, (CHEMLIB_V090_BASE, CHEMLIB_V080_TO_COMMIT)))
        post_v090 = blocks[CHEMLIB_V090_HISTORY_LEN + 1:CHEMLIB_V0100_HISTORY_LEN]
        if post_v090:
            def v090_snapshot(record):
                require(is_ancestor(root, CHEMLIB_V090_COMMIT, record["audited_commit"]),
                        f"pre-v0.9.0 audit: {record['entry_id']}")
                return snapshot(record, historical_base=CHEMLIB_V0110_BASE)

            rows = check_tail(post_v090, rows, v090_snapshot, first_block=CHEMLIB_V090_HISTORY_LEN + 2,
                              toolchain_migrations=toolchain_migrations)
    require(current != CHEMLIB_V090_TO_COMMIT or bound_v090 is not None, "missing SA-MIGRATION-CHEMLIB-v090")
    require(promoted_v090 <= rows.keys(), "missing promoted audit")
    if len(blocks) > CHEMLIB_V0100_HISTORY_LEN or (
            head != CHEMLIB_V0100_BASE and is_ancestor(root, CHEMLIB_V0100_BASE, head)):
        bound_v0100, required_v0100, new_watches_v0100 = check_chemlib_v0100(
            root, upstream, head, blocks, offline=offline)
        post_v0100 = blocks[CHEMLIB_V0100_HISTORY_LEN + 1:CHEMLIB_V0110_FROZEN_BLOCKS]
        if post_v0100:
            def v0100_snapshot(record):
                require(is_ancestor(root, CHEMLIB_V0100_COMMIT, record["audited_commit"]),
                        f"pre-v0.10.0 audit: {record['entry_id']}")
                return snapshot(record, historical_base=CHEMLIB_V0110_BASE)

            rows = check_tail(post_v0100, rows, v0100_snapshot, first_block=CHEMLIB_V0100_HISTORY_LEN + 2,
                              toolchain_migrations=toolchain_migrations)
    require(current != CHEMLIB_V0100_TO_COMMIT or bound_v0100 is not None, "missing SA-MIGRATION-CHEMLIB-v0100")
    if len(blocks) > CHEMLIB_V0110_FROZEN_BLOCKS or (
            head != CHEMLIB_V0110_BASE and is_ancestor(root, CHEMLIB_V0110_BASE, head)):
        bound_v0110, required_v0110, new_watches_v0110, promoted_v0110 = check_chemlib_v0110(
            root, upstream, head, blocks, offline=offline)
        require(promoted_v0110 <= rows.keys(), "missing promoted audit")
        promotion_ends.update(dict.fromkeys(promoted_v0110, (CHEMLIB_V0110_BASE, CHEMLIB_V0110_FROM_COMMIT)))
        post_v0110 = blocks[CHEMLIB_V0110_FROZEN_BLOCKS + 1:CHEMLIB_V0120_FROZEN_BLOCKS]
        if post_v0110:
            def v0110_snapshot(record):
                require(is_ancestor(root, CHEMLIB_V0110_COMMIT, record["audited_commit"]),
                        f"pre-v0.11.0 audit: {record['entry_id']}")
                return snapshot(record, historical_base=CHEMLIB_V0120_BASE)

            rows = check_tail(post_v0110, rows, v0110_snapshot, first_block=CHEMLIB_V0110_FROZEN_BLOCKS + 2,
                              toolchain_migrations=toolchain_migrations)
    require(current != CHEMLIB_V0110_TO_COMMIT or bound_v0110 is not None, f"missing {CHEMLIB_V0110_RECORD}")
    if len(blocks) > CHEMLIB_V0120_FROZEN_BLOCKS or (
            head != CHEMLIB_V0120_BASE and is_ancestor(root, CHEMLIB_V0120_BASE, head)):
        bound_v0120, required_v0120, new_watches_v0120, promoted_v0120 = check_chemlib_v0120(
            root, upstream, head, blocks, offline=offline)
        require(promoted_v0120 <= rows.keys(), "missing promoted audit")
        promotion_ends.update(dict.fromkeys(promoted_v0120, (CHEMLIB_V0120_BASE, CHEMLIB_V0120_FROM_COMMIT)))
        post_v0120 = blocks[CHEMLIB_V0120_FROZEN_BLOCKS + 1:CHEMLIB_V0130_FROZEN_BLOCKS]
        if post_v0120:
            def v0120_snapshot(record):
                require(is_ancestor(root, CHEMLIB_V0120_COMMIT, record["audited_commit"]),
                        f"pre-v0.12.0 audit: {record['entry_id']}")
                return snapshot(record, historical_base=CHEMLIB_V0130_BASE)

            rows = check_tail(post_v0120, rows, v0120_snapshot, first_block=CHEMLIB_V0120_FROZEN_BLOCKS + 2,
                              toolchain_migrations=toolchain_migrations)
    require(current != CHEMLIB_V0120_TO_COMMIT or bound_v0120 is not None, f"missing {CHEMLIB_V0120_RECORD}")
    if len(blocks) > CHEMLIB_V0130_FROZEN_BLOCKS or (
            head != CHEMLIB_V0130_BASE and is_ancestor(root, CHEMLIB_V0130_BASE, head)):
        bound_v0130, required_v0130, new_watches_v0130, promoted_v0130 = check_chemlib_v0130(
            root, upstream, head, blocks, offline=offline)
        require(promoted_v0130 <= rows.keys(), "missing promoted audit")
        promotion_ends.update(dict.fromkeys(promoted_v0130, (CHEMLIB_V0130_BASE, CHEMLIB_V0130_FROM_COMMIT)))
        post_v0130 = blocks[CHEMLIB_V0130_FROZEN_BLOCKS + 1:CHEMLIB_V0140_FROZEN_BLOCKS]
        if post_v0130:
            def v0130_snapshot(record):
                require(is_ancestor(root, CHEMLIB_V0130_COMMIT, record["audited_commit"]),
                        f"pre-v0.13.0 audit: {record['entry_id']}")
                return snapshot(record, historical_base=CHEMLIB_V0140_BASE)

            rows = check_tail(post_v0130, rows, v0130_snapshot, first_block=CHEMLIB_V0130_FROZEN_BLOCKS + 2,
                              toolchain_migrations=toolchain_migrations)
    require(current != CHEMLIB_V0130_TO_COMMIT or bound_v0130 is not None, f"missing {CHEMLIB_V0130_RECORD}")
    if len(blocks) > CHEMLIB_V0140_FROZEN_BLOCKS or (
            head != CHEMLIB_V0140_BASE and is_ancestor(root, CHEMLIB_V0140_BASE, head)):
        bound_v0140, required_v0140, new_watches_v0140, promoted_v0140 = check_chemlib_v0140(
            root, upstream, head, blocks, offline=offline)
        require(promoted_v0140 <= rows.keys(), "missing promoted audit")
        promotion_ends.update(dict.fromkeys(promoted_v0140, (CHEMLIB_V0140_BASE, CHEMLIB_V0140_FROM_COMMIT)))
        post_v0140 = blocks[CHEMLIB_V0140_FROZEN_BLOCKS + 1:CHEMLIB_V0150_FROZEN_BLOCKS]
        if post_v0140:
            def v0140_snapshot(record):
                require(is_ancestor(root, CHEMLIB_V0140_COMMIT, record["audited_commit"]),
                        f"pre-v0.14.0 audit: {record['entry_id']}")
                return snapshot(record, historical_base=CHEMLIB_V0150_BASE)

            rows = check_tail(post_v0140, rows, v0140_snapshot, first_block=CHEMLIB_V0140_FROZEN_BLOCKS + 2,
                              toolchain_migrations=toolchain_migrations)
    require(current != CHEMLIB_V0140_TO_COMMIT or bound_v0140 is not None, f"missing {CHEMLIB_V0140_RECORD}")
    if len(blocks) > CHEMLIB_V0150_FROZEN_BLOCKS or (
            head != CHEMLIB_V0150_BASE and is_ancestor(root, CHEMLIB_V0150_BASE, head)):
        bound_v0150, required_v0150, new_watches_v0150, promoted_v0150 = check_chemlib_v0150(
            root, upstream, head, blocks, offline=offline)
        require(promoted_v0150 <= rows.keys(), "missing promoted audit")
        promotion_ends.update(dict.fromkeys(promoted_v0150, (CHEMLIB_V0150_BASE, CHEMLIB_V0150_FROM_COMMIT)))
        post_v0150 = blocks[CHEMLIB_V0150_FROZEN_BLOCKS + 1:releases[0]["frozen_blocks"]]
        if post_v0150:
            def v0150_snapshot(record):
                require(is_ancestor(root, CHEMLIB_V0150_COMMIT, record["audited_commit"]),
                        f"pre-v0.15.0 audit: {record['entry_id']}")
                return snapshot(record, historical_base=releases[0]["base_commit"])

            rows = check_tail(post_v0150, rows, v0150_snapshot, first_block=CHEMLIB_V0150_FROZEN_BLOCKS + 2,
                              toolchain_migrations=toolchain_migrations)
    require(current != CHEMLIB_V0150_TO_COMMIT or bound_v0150 is not None, f"missing {CHEMLIB_V0150_RECORD}")
    snapshots = []
    promotion_index = {}
    require_author = False
    for i, release in enumerate(releases):
        index, base = release["frozen_blocks"], release["base_commit"]
        bound, required, watches = check_release(root, upstream, head, blocks, releases, i, offline=offline)
        _, source = release_source(releases, i)
        snapshots.append((release, source, bound, required, watches))
        promoted = set(release["promoted_entries"])
        require(promoted <= rows.keys() and promoted.isdisjoint(promotion_ends), "missing promoted audit")
        promotion_ends.update(dict.fromkeys(promoted, (base, source)))
        promotion_index.update(dict.fromkeys(promoted, i))
        require_author |= (release["record_id"] == AUTHOR_PROVENANCE_START_RECORD
                           or tuple(map(int, release["tag"][1:].split("."))) >= (0, 18, 0))
        following = releases[i + 1] if i + 1 < len(releases) else {}
        segment = blocks[index + 1:following.get("frozen_blocks")]

        def release_review(record, step=release, historical_base=following.get("base_commit")):
            require(is_ancestor(root, step["lock_commit"], record["audited_commit"]),
                    f"pre-{step['tag']} audit: {record['entry_id']}")
            return snapshot(record, historical_base=historical_base)

        if segment:
            rows = check_tail(segment, rows, release_review, first_block=index + 2,
                              toolchain_migrations=toolchain_migrations, require_author=require_author)
    pending = active - rows.keys()
    require(pre_audit or not pending, f"missing local audits: {sorted(pending)}")
    post = 0
    for key, row in rows.items():
        rev = row["audited_commit"]
        ancestor(root, rev, head)
        names = check_record(row)
        module = row["module"]
        paths = row["watched_files"]
        if rev in origins:
            # Branch A. The audited blobs predate the split. Phase I always
            # uses the two migration snapshots, even after dependency updates.
            require(row == original.get(key), f"unexpected pre-migration audit: {key}")
            ancestor(root, rev, BASE)
            names = {fqns[n]["new_fqn"] if n in fqns else n for n in names}
            module = replay.paths.get(module, {}).get("new_path", module)
            if key == INFRA:
                require(row["audit_kind"] == "infrastructure_module" and len(names) == 12,
                        "invalid Premises audit")
                if kernel:
                    premises(blob(root, rev, row["module"]), blob(upstream, up_first, module),
                             row["audited_declarations"], fqns, root)
            else:
                check_entry((core if key in moved else local)[key], module, names)
            watched = {phase_one(rev, path) for path in paths}
            if key in moved:
                # Ownership ended at the two migration snapshots, even for local watches.
                continue
            start, up_start = first, up_first
        else:
            # Branch B. A refreshed audit starts at its own commit and reads
            # the upstream revision from that commit, never the migration pin.
            require(first and key not in moved, f"invalid post-migration record: {key}")
            ancestor(root, first, rev)
            require(row["audit_kind"] == "catalog_entry" and any(
                p == module or p.startswith(module + "/") for p in paths),
                f"incomplete watch set: {key}")
            check_entry(catalog(rev)[key], module, names)
            up_rev = upstream_rev(blob(root, rev, MANIFEST))
            watched = {(p.startswith("Chemlib/"), p) for p in paths}
            start, up_start = rev, up_rev
            post += 1
        if key in TRANSFERRED:
            for remote, path in watched:
                unchanged(remote, path, up_start if remote else start,
                          research_up_rev if remote else research_source, worktree=False)
            check_entry(catalog(research_source)[key], module, names)
            continue

        promoted = key in promotion_ends
        local_end, remote_end = promotion_ends.get(key, (head, current))
        if promoted:
            require(key not in entries and is_ancestor(root, start, local_end),
                    f"invalid promoted entry: {key}")
            check_entry(catalog(local_end)[key], module, names)
        else:
            require(key in entries, f"missing local entry: {key}")
        if not pre_audit and key in active:
            require(row["verdict"] in ("verified_faithful", "verified_with_caveats"),
                    f"active local entry needs revision: {key}")
        watched.update((p.startswith("Chemlib/"), p) for p in dependencies.get(key, ()))
        crosses_upgrade = (chemlib_upgrade_commit is not None and up_start == up_first
                           and is_ancestor(root, start, CHEMLIB_V051_BASE))
        crosses_v060 = bound_v060 is not None and is_ancestor(root, start, CHEMLIB_V060_BASE)
        crosses_v070 = bound_v070 is not None and is_ancestor(root, start, CHEMLIB_V070_BASE)
        crosses_v080 = bound_v080 is not None and is_ancestor(root, start, CHEMLIB_V080_BASE)
        crosses_v090 = key not in promoted_v090 and bound_v090 is not None and is_ancestor(root, start, CHEMLIB_V090_BASE)
        crosses_v0100 = key not in promoted_v090 and bound_v0100 is not None and is_ancestor(root, start, CHEMLIB_V0100_BASE)
        crosses_v0110 = (key not in promoted_v090 and key not in promoted_v0110 and bound_v0110 is not None
                         and is_ancestor(root, start, CHEMLIB_V0110_BASE))
        crosses_v0120 = (key not in promoted_v090 and key not in promoted_v0110 and key not in promoted_v0120
                         and bound_v0120 is not None and is_ancestor(root, start, CHEMLIB_V0120_BASE))
        crosses_v0130 = ((not promoted or key in promoted_v0140 or key in promoted_v0150 or key in promotion_index)
                         and bound_v0130 is not None and is_ancestor(root, start, CHEMLIB_V0130_BASE))
        crosses_v0140 = ((not promoted or key in promoted_v0150 or key in promotion_index) and bound_v0140 is not None
                         and is_ancestor(root, start, CHEMLIB_V0140_BASE))
        crosses_v0150 = ((not promoted or key in promotion_index) and bound_v0150 is not None
                         and is_ancestor(root, start, CHEMLIB_V0150_BASE))
        # A promoted entry crosses only the upgrades strictly before its transfer.
        stop = promotion_index.get(key, 0 if promoted else len(snapshots))
        release_crossings = [
            i < stop and is_ancestor(root, start, step["base_commit"])
            for i, (step, *_) in enumerate(snapshots)
        ]
        crossed = [m for m in toolchain_migrations.values() if not promoted
                   and is_ancestor(root, start, m["source_commit"])]
        try:
            if key in required_v060 and not is_ancestor(root, CHEMLIB_V060_COMMIT, rev):
                raise Stale(f"missing post-v0.6.0 audit: {key}")
            if key in required_v070 and not is_ancestor(root, CHEMLIB_V070_COMMIT, rev):
                raise Stale(f"missing post-v0.7.0 audit: {key}")
            if key in required_v080 and not is_ancestor(root, CHEMLIB_V080_COMMIT, rev):
                raise Stale(f"missing post-v0.8.0 audit: {key}")
            if key in required_v090 and not is_ancestor(root, CHEMLIB_V090_COMMIT, rev):
                raise Stale(f"missing post-v0.9.0 audit: {key}")
            if key in required_v0100 and not is_ancestor(root, CHEMLIB_V0100_COMMIT, rev):
                raise Stale(f"missing post-v0.10.0 audit: {key}")
            if key in required_v0110 and not is_ancestor(root, CHEMLIB_V0110_COMMIT, rev):
                raise Stale(f"missing post-v0.11.0 audit: {key}")
            if key in required_v0120 and not is_ancestor(root, CHEMLIB_V0120_COMMIT, rev):
                raise Stale(f"missing post-v0.12.0 audit: {key}")
            if key in required_v0130 and not is_ancestor(root, CHEMLIB_V0130_COMMIT, rev):
                raise Stale(f"missing post-v0.13.0 audit: {key}")
            if key in required_v0140 and not is_ancestor(root, CHEMLIB_V0140_COMMIT, rev):
                raise Stale(f"missing post-v0.14.0 audit: {key}")
            if key in required_v0150 and not is_ancestor(root, CHEMLIB_V0150_COMMIT, rev):
                raise Stale(f"missing post-v0.15.0 audit: {key}")
            for step, _, _, required, _ in snapshots:
                if key in required and not is_ancestor(root, step["lock_commit"], rev):
                    raise Stale(f"missing post-{step['tag']} audit: {key}")
            for remote, path in sorted(watched):
                if not remote:
                    check_toolchain_watch(path, crossed)
                if not remote and path in CURRENT_CONFIG:
                    cursor = start
                    for crosses, base, commit, verified_lakefile in (
                        (crosses_upgrade, CHEMLIB_V051_BASE, chemlib_upgrade_commit, False),
                        (crosses_v060, CHEMLIB_V060_BASE, CHEMLIB_V060_COMMIT, True),
                        (crosses_v070, CHEMLIB_V070_BASE, CHEMLIB_V070_COMMIT, True),
                        (crosses_v080, CHEMLIB_V080_BASE, CHEMLIB_V080_COMMIT, True),
                        (crosses_v090, CHEMLIB_V090_BASE, CHEMLIB_V090_COMMIT, True),
                        (crosses_v0100, CHEMLIB_V0100_BASE, CHEMLIB_V0100_COMMIT, True),
                        (crosses_v0110, CHEMLIB_V0110_BASE, CHEMLIB_V0110_COMMIT, True),
                        (crosses_v0120, CHEMLIB_V0120_BASE, CHEMLIB_V0120_COMMIT, True),
                        (crosses_v0130, CHEMLIB_V0130_BASE, CHEMLIB_V0130_COMMIT, True),
                        (crosses_v0140, CHEMLIB_V0140_BASE, CHEMLIB_V0140_COMMIT, True),
                        (crosses_v0150, CHEMLIB_V0150_BASE, CHEMLIB_V0150_COMMIT, True),
                        *((cross, step["base_commit"], step["lock_commit"], True)
                          for cross, (step, *_) in zip(release_crossings, snapshots)),
                    ):
                        if crosses and (path == MANIFEST or (verified_lakefile and path == "lakefile.toml")):
                            unchanged(False, path, cursor, base, worktree=False)
                            cursor = commit
                    for migration_step in crossed:
                        unchanged(False, path, cursor, migration_step["source_commit"], worktree=False)
                        cursor = migration_step["migration_commit"]
                    unchanged(False, path, cursor, local_end, worktree=not promoted)
                elif remote and path.startswith("Chemlib/"):
                    # New dependencies enter the watch set at the source of
                    # their first upgrade. Only bound deltas may be skipped.
                    cursor = up_start
                    upgrades = (
                        (crosses_v060, new_watches_v060, bound_v060, CHEMLIB_V051_TO_COMMIT, CHEMLIB_V060_TO_COMMIT),
                        (crosses_v070, new_watches_v070, bound_v070, CHEMLIB_V060_TO_COMMIT, CHEMLIB_V070_TO_COMMIT),
                        (crosses_v080, new_watches_v080, bound_v080, CHEMLIB_V070_TO_COMMIT, CHEMLIB_V080_TO_COMMIT),
                        (crosses_v090, new_watches_v090, bound_v090, CHEMLIB_V080_TO_COMMIT, CHEMLIB_V090_TO_COMMIT),
                        (crosses_v0100, new_watches_v0100, bound_v0100, CHEMLIB_V090_TO_COMMIT, CHEMLIB_V0100_TO_COMMIT),
                        (crosses_v0110, new_watches_v0110, bound_v0110, CHEMLIB_V0100_TO_COMMIT, CHEMLIB_V0110_TO_COMMIT),
                        (crosses_v0120, new_watches_v0120, bound_v0120, CHEMLIB_V0110_TO_COMMIT, CHEMLIB_V0120_TO_COMMIT),
                        (crosses_v0130, new_watches_v0130, bound_v0130, CHEMLIB_V0130_FROM_COMMIT, CHEMLIB_V0130_TO_COMMIT),
                        (crosses_v0140, new_watches_v0140, bound_v0140, CHEMLIB_V0140_FROM_COMMIT, CHEMLIB_V0140_TO_COMMIT),
                        (crosses_v0150, new_watches_v0150, bound_v0150, CHEMLIB_V0150_FROM_COMMIT, CHEMLIB_V0150_TO_COMMIT),
                        *((cross, watches, bound, source, step["commit"])
                          for cross, (step, source, bound, _, watches) in zip(release_crossings, snapshots)),
                    )
                    for index in reversed(range(len(upgrades))):
                        crosses, new_watches, _, source, _ = upgrades[index]
                        if crosses and path in new_watches:
                            cursor = source
                            upgrades = upgrades[index:]
                            break
                    else:
                        if crosses_upgrade:
                            if path in changed_in_upgrade:
                                require(path in bound_changed_upstream, f"unbound changed upstream file: {path}")
                            cursor = CHEMLIB_V051_TO_COMMIT
                    for crosses, _, bound, source, target in upgrades:
                        if crosses:
                            unchanged(True, path, cursor, source, worktree=False)
                            if path not in bound:
                                unchanged(True, path, source, target, worktree=False)
                            cursor = target
                    unchanged(True, path, cursor, remote_end, worktree=not promoted)
                else:
                    unchanged(remote, path, up_start if remote else start,
                              remote_end if remote else local_end, worktree=not promoted)
            if promoted:
                continue
            if first:
                check_entry(catalog(head)[key], module, names)
            check_entry(entries[key], module, names)
        except Stale:
            if not pre_audit or key not in active:
                raise
            pending.add(key)
    local_rows = {key: rows[key] for key in active if key in rows}
    if pre_audit:
        print(f"Pre-audit: {len(pending)} pending local entries")
        for key in sorted(pending):
            print(f"  {key}")
        return local_rows
    research_count = len(TRANSFERRED & rows.keys())
    local_count = len(rows) - len(moved) - research_count - len(promotion_ends)
    print(f"Audit: {len(moved)} chemlib-transferred, {research_count} research-transferred, "
          f"{local_count} local, {post} post-migration, 0 stale"
          + ("" if migration else " (pre-audit staging)"))
    return local_rows


PREMISES = r"""
import Lean
open Lean Elab Command in
set_option pp.all true in
run_cmd do
  let env ← getEnv
  let decls := (← IO.getEnv "PREMISE_NAMES").get!.splitOn "\n"
  for decl in decls do
    let n := decl.toName
    let some info := env.find? n | throwError "missing {n}"
    let some i := env.getModuleIdxFor? n | throwError "missing owner {n}"
    unless env.header.moduleNames[i.toNat]! == n.getPrefix do throwError "wrong owner {n}"
    let ty ← liftTermElabM <| Meta.ppExpr info.type
    let body ← match info.value? (allowOpaque := true) with
      | some v => do
        unless info matches .thmInfo _ do throwError "unexpected value {n}"
        pure ((← liftTermElabM <| Meta.ppExpr v).pretty 1000000)
      | none => do
        unless isStructure env n do throwError "missing value {n}"
        pure ""
    IO.println (toJson [decl, ty.pretty 1000000, body]).compress
"""




def premises(old, new, names, fqn, root):
    """Compile each snapshot separately so cached oleans cannot substitute for either file."""
    raw =  subprocess.check_output(["lake", "env", "env", "-0"], cwd=root)
    env = dict(item.decode().split("=", 1) for item in raw.split(b"\0") if item)

    def inspect(folder, module, source, decls):
        path = Path(folder) / (module.replace(".", "/") + ".lean")
        path.parent.mkdir(parents=True)
        path.write_bytes(source)
        subprocess.run(["lean", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                        "--root", folder, "-o", path.with_suffix(".olean"), path],
                       env=env, check=True)
        local = dict(env, LEAN_PATH=folder + os.pathsep + env["LEAN_PATH"],
                     PREMISE_NAMES="\n".join(decls))
        result = subprocess.run(["lean", "--stdin"], input=f"import {module}\n" + PREMISES,
                                env=local, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        require(result.returncode == 0, result.stdout)
        return [json.loads(line) for line in result.stdout.splitlines()]

    with tempfile.TemporaryDirectory() as folder:
        left = inspect(folder, "ChemPaperLib.Foundations.Premises", old, names)
        right = inspect(folder, "Chemlib.Foundations.Premises", new,
                        [fqn[n]["new_fqn"] for n in names])
    require(len(left) == len(right) == len(set(names)) == 12, "incomplete Premises probe")
    require(sum(bool(row[2]) for row in left) == 6, "expected six theorem bodies")
    for before, after in zip(left, right):
        normalized = [QUALIFIED.sub(lambda m: fqn[m[0]]["new_fqn"], s) for s in before]
        require(normalized == after, f"Premises mismatch: {before[0]}")
    print("Premises pp.all: 12/12 types, 6/6 theorem values, 6/6 structures without values")
