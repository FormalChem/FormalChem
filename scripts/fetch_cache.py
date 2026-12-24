#!/usr/bin/env python3
"""Verify and optionally install precompiled FormalChem release artifacts."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
from tempfile import TemporaryDirectory
from urllib.request import urlopen

MAX_MEMBER_BYTES = 64 * 1024 * 1024
# Native split oleans and per-module import tables exceed 1 GiB together.
MAX_TOTAL_BYTES = 2 * 1024**3
MAX_MEMBERS = 16384
URL_TIMEOUT_SECONDS = 30
ARCHIVE_TEMPLATE = "formalchem-{tag}-olean.tar.gz"
MANIFEST_FILE = "cache-manifest.json"


def archive_name(tag: str) -> str:
    if not re.fullmatch(r"v[0-9][\w.+-]*", tag):
        raise ValueError("invalid release tag")
    return ARCHIVE_TEMPLATE.format(tag=tag)


def digest(path: Path) -> str:
    value = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            value.update(chunk)
    return value.hexdigest()


def allowed(name: str) -> bool:
    module = r"FormalChem(?:/[\w'-]+)*"
    obj = r"(?:olean(?:\.(?:server|private))?|ilean|ir(?:\.sig)?)"
    return bool(
        re.fullmatch(rf"lib/lean/{module}\.(?:{obj}(?:\.hash)?|trace)", name)
        or re.fullmatch(rf"ir/{module}\.(?:c(?:\.hash)?|setup\.json)", name)
    )


def check_paths(data: bytes, repo: Path, name: str) -> None:
    prefixes = ["/" + part + "/" for part in ("Users", "home", "mnt", "tmp", "root")]
    prefixes.extend(str(path) + "/" for path in (repo.absolute(), repo.resolve()))
    if any(prefix.encode() in data for prefix in prefixes):
        raise ValueError(f"local path in {name}")


def scan(archive: Path, repo: Path, stage: Path | None) -> set[str]:
    seen: set[str] = set()
    total_bytes = 0
    with tarfile.open(archive, "r:gz") as tar:
        for member in tar:
            name = member.name
            if not member.isfile() or not allowed(name) or name in seen:
                raise ValueError(f"invalid or duplicate member: {name!r}")
            if member.size < 0 or member.size > MAX_MEMBER_BYTES:
                raise ValueError(f"member too large: {name!r} ({member.size} bytes)")
            total_bytes += member.size
            if total_bytes > MAX_TOTAL_BYTES:
                raise ValueError(f"archive exceeds {MAX_TOTAL_BYTES} bytes uncompressed limit")
            if len(seen) >= MAX_MEMBERS:
                raise ValueError("too many archive members")
            seen.add(name)
            with tar.extractfile(member) as stream:
                data = stream.read(MAX_MEMBER_BYTES + 1)
            if len(data) > MAX_MEMBER_BYTES:
                raise ValueError(f"member stream exceeds limit: {name!r}")
            if name.endswith((".trace", ".c", ".setup.json")):
                check_paths(data, repo, name)
            if stage:
                target = stage / name
                target.parent.mkdir(parents=True, exist_ok=True)
                with target.open("xb") as output:
                    output.write(data)
    return seen


def current_git_sha(repo: Path) -> str | None:
    if not (repo / ".git").exists():
        return None
    result = subprocess.run(
        ["git", "rev-parse", "HEAD"],
        cwd=repo,
        capture_output=True,
        text=True,
        check=False,
    )
    return result.stdout.strip() if result.returncode == 0 and result.stdout.strip() else None


def install(repo: Path, stage: Path, names: set[str]) -> None:
    root = repo.resolve()
    for name in names:
        target = root / ".lake/build" / name
        if target.resolve() != target or target.is_symlink():
            raise ValueError(f"unsafe destination: {name}")
        if target.exists() and not target.is_file():
            raise ValueError(f"invalid destination: {name}")
    for name in sorted(names):
        target = root / ".lake/build" / name
        target.parent.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(dir=target.parent) as tmp:
            pending = Path(tmp) / "artifact"
            shutil.copyfile(stage / name, pending)
            os.replace(pending, target)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tag", help="release tag (defaults to lakefile.toml version)")
    parser.add_argument("--repo", type=Path, default=Path("."))
    parser.add_argument("--from-dir", type=Path, help="read release assets from a local directory")
    parser.add_argument("--repo-slug", default="FormalChem/FormalChem")
    parser.add_argument("--verify-only", action="store_true")
    parser.add_argument("--allow-sha-mismatch", action="store_true")
    args = parser.parse_args()
    repo = args.repo
    tag = args.tag
    if tag is None:
        config = (repo / "lakefile.toml").read_text(encoding="utf-8")
        match = re.search(r'^version\s*=\s*"([^"]+)"', config, re.M)
        if not match:
            parser.error("missing package version")
        tag = "v" + match.group(1)
    toolchain = (repo / "lean-toolchain").read_text(encoding="utf-8").strip()
    name = archive_name(tag)
    checksum_name = name + ".sha256"
    base = f"https://github.com/{args.repo_slug}/releases/download/{tag}"
    with TemporaryDirectory() as tmp:
        def fetch(filename: str) -> Path:
            target = Path(tmp) / filename
            if args.from_dir:
                shutil.copyfile(args.from_dir / filename, target)
            else:
                with urlopen(f"{base}/{filename}", timeout=URL_TIMEOUT_SECONDS) as src, target.open("wb") as dst:
                    shutil.copyfileobj(src, dst)
            return target

        manifest = json.loads(fetch(MANIFEST_FILE).read_text(encoding="utf-8"))
        if (manifest["tag"], manifest["toolchain"], manifest["archive_name"]) != (tag, toolchain, name):
            raise ValueError("cache metadata mismatch")
        manifest_sha = manifest.get("git_sha")
        head_sha = current_git_sha(repo)
        if manifest_sha and head_sha and head_sha != manifest_sha and not args.allow_sha_mismatch:
            raise ValueError(
                f"git_sha mismatch: repo HEAD is {head_sha}, cache manifest is {manifest_sha} "
                "(pass --allow-sha-mismatch to override)"
            )
        expected = manifest["archive_sha256"]
        sidecar = fetch(checksum_name).read_text(encoding="utf-8").splitlines()
        if sidecar != [f"{expected}  {name}"]:
            raise ValueError("checksum metadata mismatch")
        archive = fetch(name)
        actual = digest(archive)
        if actual != expected:
            raise ValueError("archive SHA-256 mismatch")
        stage = None if args.verify_only else Path(tmp) / "files"
        names = scan(archive, repo, stage)
        if not names or len(names) != manifest["file_count"]:
            raise ValueError("invalid artifact count")
        print(f"Verified {name} ({len(names)} files)")
        if stage:
            install(repo, stage, names)
            print(f"Installed {len(names)} files")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, TypeError, EOFError, tarfile.TarError) as exc:
        raise SystemExit(f"Cache error: {exc}") from exc
