#!/usr/bin/env python3
"""Package FormalChem build artifacts for a tagged release."""
from __future__ import annotations

import argparse
import gzip
import io
import json
from pathlib import Path
import subprocess
import tarfile

from fetch_cache import allowed, archive_name, check_paths, digest


def clean_trace(data: bytes, repo: Path) -> bytes:
    prefixes = (str(repo.absolute()) + "/", str(repo.resolve()) + "/")

    def relative(value):
        if isinstance(value, list):
            return [relative(item) for item in value]
        if isinstance(value, dict):
            return {key: relative(item) for key, item in value.items()}
        if isinstance(value, str):
            for prefix in prefixes:
                if value.startswith(prefix):
                    return value[len(prefix):]
        return value

    trace = json.loads(data)
    trace["log"] = []
    if "inputs" in trace:
        trace["inputs"] = relative(trace["inputs"])
    return json.dumps(trace, ensure_ascii=False, separators=(",", ":")).encode()


def pack(repo: Path, archive: Path) -> int:
    build = repo / ".lake/build"
    names = sorted(
        path.relative_to(build).as_posix()
        for folder in ("lib/lean", "ir")
        for path in (build / folder).rglob("*")
        if allowed(path.relative_to(build).as_posix()) and path.is_file()
    )
    if not names:
        raise ValueError("no FormalChem artifacts found")
    with archive.open("wb") as raw, gzip.GzipFile(
        filename="", mode="wb", fileobj=raw, mtime=0, compresslevel=6
    ) as gz, tarfile.open(fileobj=gz, mode="w|") as tar:
        for name in names:
            path = build / name
            if path.is_symlink():
                raise ValueError(f"unexpected symlink: {name}")
            data = path.read_bytes()
            if name.endswith(".trace"):
                data = clean_trace(data, repo)
            if name.endswith((".trace", ".c")):
                check_paths(data, repo, name)
            info = tarfile.TarInfo(name)
            info.size = len(data)
            info.mtime = info.uid = info.gid = 0
            info.uname = info.gname = ""
            tar.addfile(info, io.BytesIO(data))
    return len(names)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tag", required=True)
    parser.add_argument("--out-dir", type=Path, required=True)
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[1])
    args = parser.parse_args()
    repo, out = args.repo, args.out_dir
    toolchain = (repo / "lean-toolchain").read_text(encoding="utf-8").strip()
    name = archive_name(args.tag)
    sha = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip()
    out.mkdir(parents=True, exist_ok=True)
    count = pack(repo, out / name)
    checksum = digest(out / name)
    manifest = dict(
        tag=args.tag,
        git_sha=sha,
        toolchain=toolchain,
        archive_name=name,
        archive_sha256=checksum,
        file_count=count,
    )
    (out / f"{name}.sha256").write_text(f"{checksum}  {name}\n", encoding="utf-8")
    (out / "cache-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(f"Packed {name} ({count} files)")


if __name__ == "__main__":
    main()
