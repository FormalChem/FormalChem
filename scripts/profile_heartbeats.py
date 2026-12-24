#!/usr/bin/env python3
"""Profile built Lean sources sequentially from the repository root.

Lean 4.36 reports heartbeat counts in Elab.command traces. A command may
generate multiple declarations, so its peak is a conservative estimate for
an individual declaration. Nested commands overlap and must not be summed.
"""
import argparse
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import time

SAMPLE = ["FormalChem/NuclearAndRadiochemistry/NeutronActivationAnalysis.lean",
          "FormalChem/Electrochemistry/FaradayLaws.lean",
          "FormalChem/OrganicAndInorganic/HundsRulesTermSymbols.lean"]
# Keep explicit command traces even for tiny declarations. Suppress implicit
# traces of individual tactics, which otherwise dominate the profiler output.
FLAGS = ["-j", "1", "-DElab.async=false", "-Dprofiler=true", "-Dprofiler.threshold=100",
         "-Dtrace.Elab.command=true", "-Dtrace.profiler=true",
         "-Dtrace.profiler.useHeartbeats=true", "-Dtrace.profiler.threshold=1000000000",
         "-Dtrace.profiler.output.pp=false"]


def positive_number(value):
    return (type(value) is int and value > 0
            or type(value) is float and math.isfinite(value) and value > 0)


def budgets(path):
    data = json.loads(path.read_text(encoding="utf-8"))
    keys = {"max_wall_seconds", "warn_decl_heartbeats", "max_decl_heartbeats"}
    if (not isinstance(data, dict) or data.keys() != keys | {"module_overrides"}
            or not all(type(data[k]) is int and data[k] > 0 for k in keys)
            or data["warn_decl_heartbeats"] >= data["max_decl_heartbeats"]
            or not isinstance(data["module_overrides"], dict)):
        raise ValueError(f"invalid performance budgets in {path}")
    if path.resolve() == Path("catalog/perf_budgets.json").resolve() and data["module_overrides"]:
        raise ValueError("repository performance budgets must have no module overrides")
    root = Path("FormalChem").resolve()
    for name, override in data["module_overrides"].items():
        source = Path(name.replace(".", "/") + ".lean")
        if (not re.fullmatch(r"FormalChem(?:\.\w+)+", name)
                or not source.resolve().is_relative_to(root) or not source.is_file()
                or not isinstance(override, dict)
                or override.keys() != {"max_decl_heartbeats", "max_wall_seconds", "reason"}
                or not positive_number(override["max_decl_heartbeats"])
                or not positive_number(override["max_wall_seconds"])
                or not isinstance(override["reason"], str) or not override["reason"].strip()):
            raise ValueError(f"invalid module override: {name!r}")
    return data


def parse_profile(stdout, stderr):
    counts = []
    for line in stdout.splitlines():
        if line.startswith("[Elab.command]"):
            match = re.match(r"\[Elab.command\] \[(\d+)\.0+\] ", line)
            if not match:
                raise ValueError("invalid Elab.command heartbeat count")
            counts.append(int(match[1]))
    summary = stderr.rpartition("cumulative profiling times:")[2]
    elapsed = re.search(r"^\telaboration ([\d.]+(?:e[+-]?\d+)?)(ms|s)$", summary, re.M)
    if not counts or not elapsed:
        raise ValueError("missing Lean command traces or elaboration time")
    return max(counts) / 1000, float(elapsed[1]) / (1000 if elapsed[2] == "ms" else 1)


def measure(path):
    # A checkout without local artifacts can reuse a prepared Lake environment.
    prefix = [] if os.getenv("LEAN_PATH") else ["lake", "env"]
    start = time.perf_counter()
    result = subprocess.run([*prefix, "lean", *FLAGS, str(path.resolve())],
                            text=True, capture_output=True)
    wall = time.perf_counter() - start
    if result.returncode:
        raise ValueError(f"Lean failed for {path}\n{result.stdout[-2000:]}\n{result.stderr[-2000:]}")
    peak, elapsed = parse_profile(result.stdout, result.stderr)
    return wall, peak, elapsed


def select_files(args):
    files = args.files or []
    if args.git_diff:
        raw = subprocess.check_output(["git", "diff", "--name-only", "-z", "--diff-filter=ACMR",
                                       "--end-of-options", f"{args.git_diff}...HEAD", "--",
                                       "FormalChem/*.lean"])
        files = [os.fsdecode(name) for name in raw.split(b"\0") if name]
    barrel = Path("FormalChem.lean").resolve()
    files = [path for path in map(Path, files) if path.resolve() != barrel]
    if not files and args.sample:
        files = list(map(Path, SAMPLE))
    return list(dict.fromkeys(files))


def module_name(path):
    relative = path.resolve()
    if relative.is_relative_to(Path.cwd()):
        relative = relative.relative_to(Path.cwd())
    else:
        relative = Path(path.name)
    module = ".".join(relative.with_suffix("").parts)
    if not re.fullmatch(r"[\w.]+", module):
        raise ValueError(f"invalid module name: {module!r}")
    return module


def prioritize(paths, limits):
    # Newly raised Lean limits also need coverage before an override is approved.
    heavy, other = [], []
    for path in sorted(paths, key=module_name):
        options = re.findall(r"(?m)^\s*set_option\s+maxHeartbeats\s+(\d+)", path.read_text(encoding="utf-8"))
        if (module_name(path) in limits["module_overrides"]
                or any(int(n) == 0 or int(n) > limits["max_decl_heartbeats"] for n in options)):
            heavy.append(path)
        else:
            other.append(path)
    return heavy + other, len(heavy)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--files", nargs="+")
    source.add_argument("--git-diff", metavar="BASE")
    source.add_argument("--check-config", action="store_true")
    parser.add_argument("--sample", action="store_true", help="use sample if no files selected")
    parser.add_argument("--max-files", type=int, default=10)
    parser.add_argument("--budget-file", type=Path, default=Path("catalog/perf_budgets.json"))
    parser.add_argument("--summary-md", type=Path)
    parser.add_argument("--github-summary", action="store_true")
    parser.add_argument("--fail-on-regression", action="store_true")
    args = parser.parse_args(argv)
    limits = budgets(args.budget_file)
    if args.check_config:
        print(f"Valid performance budgets: {args.budget_file}")
        return 0
    if args.max_files < 1 or not (args.files or args.git_diff or args.sample):
        parser.error("select files, a base ref or a sample and use a positive file limit")
    if args.github_summary and not os.getenv("GITHUB_STEP_SUMMARY"):
        parser.error("GITHUB_STEP_SUMMARY is unset")
    lines = ["## Lean compilation profile", "",
             "| Module | Wall (s) | Peak command heartbeats | Budget Status | Elaboration (s) | Heartbeats left |",
             "|---|---:|---:|---|---:|---:|"]
    failed = False
    paths = select_files(args)
    count = args.max_files
    if args.git_diff and len(paths) > count:
        paths, required = prioritize(paths, limits)
        if required > count:
            print(f"Expanding --max-files from {count} to {required} to cover all heavy modules.")
            count = required
    for path in paths[:count]:
        if path.suffix != ".lean" or not path.is_file():
            raise ValueError(f"expected a Lean source: {path}")
        module = module_name(path)
        budget = limits["module_overrides"].get(module, limits)
        wall, peak, elapsed = measure(path)
        left = budget["max_decl_heartbeats"] - peak
        violations = []
        if left < 0:
            violations.append("heartbeats")
        if wall > budget["max_wall_seconds"]:
            violations.append("wall time")
        if violations:
            failed = True
            status = "FAIL (" + ", ".join(violations) + ")"
        else:
            status = "WARN" if peak >= limits["warn_decl_heartbeats"] else "OK"
        lines.append(f"| {module} | {wall:.3f} | {peak:.3f} | {status} | {elapsed:.6f} | {left:.3f} |")
    lines.extend(["", "Peak per command in Lean maxHeartbeats units, including generated declarations. "
                  f"Default limits: {limits['max_decl_heartbeats']} heartbeats and {limits['max_wall_seconds']} s."])
    if len(paths) > count:
        lines.append(f"Truncated by --max-files: profiled {count} of {len(paths)} files.")
    report = "\n".join(lines) + "\n"
    print(report, end="")
    if args.summary_md:
        args.summary_md.write_text(report, encoding="utf-8")
    if args.github_summary:
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as stream:
            stream.write(report)
    return int(failed and args.fail_on_regression)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        sys.exit(f"profiling failed: {exc}")
