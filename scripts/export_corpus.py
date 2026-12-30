#!/usr/bin/env python3
"""Validate the offline FormalChem statement corpus and optionally export it outside the checkout."""

import argparse
from collections import Counter, defaultdict
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import yaml

import audit
import check_repo
from check_repo import ROOT, load_yaml, nonempty, require


def benchmark_index(names):
    benchmarks = load_yaml(ROOT / "catalog/benchmarks.yaml").get("benchmarks")
    require(isinstance(benchmarks, list) and len(benchmarks) == 14, "expected 14 benchmarks")
    by_name = defaultdict(list)
    seen = set()
    for item in benchmarks:
        require(isinstance(item, dict) and all(nonempty(item.get(field)) for field in
                                              ("id", "lean_theorem", "expected_outcome")),
                "invalid benchmark")
        key, name = item["id"], item["lean_theorem"]
        require(key not in seen, f"duplicate benchmark ID: {key}")
        seen.add(key)
        require(name in names, f"unregistered benchmark theorem: {name}")
        by_name[name].append({"id": key, "expected_outcome": item["expected_outcome"]})
    return by_name


def dependency_lineage():
    manifest = json.loads((ROOT / audit.MANIFEST).read_bytes())
    package = audit.upstream_package(json.dumps(manifest).encode())
    mathlib = [p for p in manifest["packages"] if p["name"] == "mathlib"]
    require(len(mathlib) == 1 and nonempty(mathlib[0].get("rev")), "invalid mathlib dependency")
    return {
        "upstream_repo": "FormalChem/chemlib",
        "upstream_rev": package["inputRev"],
        "upstream_commit": package["rev"],
        "toolchain": (ROOT / "lean-toolchain").read_text().strip(),
        "mathlib_rev": mathlib[0]["rev"],
    }


def build_corpus():
    entries, _ = check_repo.validate_entries()
    pre_audit = os.environ.get("FORMALCHEM_PRE_AUDIT") == "1"
    rows = audit.check_audit(ROOT, entries, kernel=False, pre_audit=pre_audit, offline=True)
    metadata = check_repo.check_semantic_metadata(entries, rows)
    require(len(entries) > 0 and entries.keys() == rows.keys() == metadata.keys(),
            "expected complete audit and metadata coverage for all registered entries")
    queue = check_repo.check_expert_review_queue(entries)
    local_status = {t["id"]: t["status"] for t in queue["formalchem_targets"]}
    statuses = Counter(t["status"] for t in queue["formalchem_targets"] + queue["upstream_chemlib_targets"])

    # validate_entries already rejects duplicate declarations within and across entries.
    names = {name for entry in entries.values() for group in entry["verified_declarations"]
             for name in group["declarations"]}
    fingerprints = check_repo.load_fingerprint_lock()
    require(len(names) > 0, "expected at least one registered declaration")
    require(names == fingerprints.keys(), "declaration/fingerprint mismatch: "
            f"missing {sorted(names - fingerprints.keys())[:3]}, extra {sorted(fingerprints.keys() - names)[:3]}")
    for name, digest in fingerprints.items():
        require(isinstance(digest, str) and re.fullmatch("[0-9a-f]{64}", digest),
                f"invalid fingerprint: {name}")
    benchmarks = benchmark_index(names)

    records = []
    for key, entry in sorted(entries.items()):
        row, meta = rows[key], metadata[key]
        declarations = [
            {"fqn": name, "module": group["module"], "fingerprint_sha256": fingerprints[name],
             "benchmarks": benchmarks.get(name, [])}
            for group in entry["verified_declarations"] for name in group["declarations"]
        ]
        records.append({
            **{k: entry[k] for k in ("id", "title", "domain", "kind", "path", "status", "axioms")},
            **{k: meta[k] for k in ("derivation_depth", "primary_theorem", "rationale", "caveats")},
            "semantic_audit": {
                **{k: row[k] for k in ("record_id", "verdict", "auditors", "audited_commit")},
                "audit_schema_version": 2 if "provenance" in row else 1,
                "provenance": row.get("provenance"),
            },
            "human_review_status": local_status.get(key),
            "declarations": sorted(declarations, key=lambda d: d["fqn"]),
        })

    return {
        "schema_version": 1,
        "corpus_format": "formalchem_statement_corpus_v1",
        "lineage": dependency_lineage(),
        "summary": {
            "total_entries": len(records),
            "total_declarations": len(names),
            "derivation_depth_counts": Counter(item["derivation_depth"] for item in records),
            "audit_verdict_counts": Counter(row["verdict"] for row in rows.values()),
            "v2_provenance_entries": sum("provenance" in row for row in rows.values()),
            "benchmarks_count": sum(map(len, benchmarks.values())),
            "expert_review": {"total_targets": sum(statuses.values()), "reviewed": statuses["reviewed"],
                              "queued": statuses["queued"]},
        },
        "entries": records,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out", type=Path, help="write JSON outside the repository")
    mode.add_argument("--check-only", action="store_true", help="validate without writing")
    args = parser.parse_args()
    if args.out is not None:
        output = args.out.resolve()
        require(not output.is_relative_to(ROOT), "--out must be outside the repository")
        require(not output.exists() or output.is_file(), "--out must name a regular file")

    # Prevent implicit network fetches by Git in partial clones as well.
    os.environ["GIT_ALLOW_PROTOCOL"] = ""
    corpus = build_corpus()
    data = json.dumps(corpus, indent=2, sort_keys=True) + "\n"
    if args.out is not None:
        # Replace the destination atomically, even if it was hard-linked to a repository file.
        with tempfile.TemporaryDirectory(dir=output.parent) as directory:
            staged = Path(directory) / "corpus.json"
            staged.write_text(data, encoding="utf-8")
            staged.replace(output)
    summary = corpus["summary"]
    print(f"Corpus: {summary['total_entries']} entries / {summary['total_declarations']} declarations / "
          f"v2={summary['v2_provenance_entries']}")


if __name__ == "__main__":
    try:
        main()
    except audit.Stale as error:
        sys.exit(f"[corpus] stale semantic audit: {error}")
    except subprocess.CalledProcessError as error:
        sys.exit(f"[corpus] Git audit failed. Check local history and chemlib tags "
                 f"(shallow clones may lack frozen commits): {error}")
    except (OSError, ValueError, KeyError, yaml.YAMLError) as error:
        sys.exit(f"[corpus] {error}")
