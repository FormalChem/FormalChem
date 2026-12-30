"""Replay the v0.9.0 equivalences in separate source and migration environments."""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile

import audit
from audit import blob, git, require
from check_repo import EXPR_AST, FINGERPRINT_FORMAT, FINGERPRINT_LOCK, ROOT, read_fingerprints, unique_entries

# Each transport has an independent source snapshot, migration commit, and namespace map.
# The v12 map is retained verbatim for historical replay.  v13 maps the Legacy
# endpoint names to the v0.32.0 constants used by the source snapshot.
TRANSPORTS = {
    "v12": {
        "source": audit.V090_SOURCE,
        "migration": audit.V090_MIGRATION,
        "transport": "FormalChemTest/MigrationV090Transport",
        "expected": 24,
        "original": {
            "ModelAssumptions": "Chemlib.Dynamics.LaSalle.ModelAssumptions",
            "forwardSemiflow": "FormalChem.Dynamics.GlobalAttractor.forwardSemiflow",
            **{n: "FormalChem.Dynamics.PoincareBendixson." + n
               for n in ("oscillatorModel", "spiralModel", "SeparatedAt")},
        },
        "suffixes": {
            "ModelAssumptions": ["flow", "solves", "mk"],
            "forwardSemiflow": ["_proof_1", "_proof_2", "_proof_3"],
            "oscillatorModel": ["_proof_1"], "spiralModel": ["_proof_1"],
        },
    },
    "v13": {
        "source": audit.V100_SOURCE,
        "migration": audit.V100_MIGRATION,
        "transport": "FormalChemTest/MigrationV100Transport",
        "expected": 69,
        "original": {
            # Frozen legacy endpoint definitions are declared under Legacy with
            # the source namespace preserved below.  The generic namespace
            # restoration in ``restore`` handles their projections as well.
            "Chemlib.ChemicalEngineering.BubbleDewPoint.ModelAssumptions":
                "Chemlib.ChemicalEngineering.BubbleDewPoint.ModelAssumptions",
            "Chemlib.Kinetics.Autocatalysis.ModelAssumptions":
                "Chemlib.Kinetics.Autocatalysis.ModelAssumptions",
            "Chemlib.Dynamics.Brusselator.ModelAssumptions":
                "Chemlib.Dynamics.Brusselator.ModelAssumptions",
            "Chemlib.PolymerAndSoftMatter.FreelyJointedChain.ModelAssumptions":
                "Chemlib.PolymerAndSoftMatter.FreelyJointedChain.ModelAssumptions",
            "Chemlib.PolymerAndSoftMatter.OsmoticVirial.ModelAssumptions":
                "Chemlib.PolymerAndSoftMatter.OsmoticVirial.ModelAssumptions",
            "Chemlib.PolymerAndSoftMatter.StokesEinstein.ModelAssumptions":
                "Chemlib.PolymerAndSoftMatter.StokesEinstein.ModelAssumptions",
            "Chemlib.PolymerAndSoftMatter.GaussianChainSpring.ModelAssumptions":
                "Chemlib.PolymerAndSoftMatter.GaussianChainSpring.ModelAssumptions",
            "Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions":
                "Chemlib.QuantumChemistry.PerturbationSeries.ModelAssumptions",
            "Chemlib.QuantumChemistry.BrillouinTheorem.ModelAssumptions":
                "Chemlib.QuantumChemistry.BrillouinTheorem.ModelAssumptions",
            "Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.ModelAssumptions":
                "Chemlib.SpectroscopyAndPhotochemistry.EinsteinCoefficients.ModelAssumptions",
            "Chemlib.StatisticalMechanics.BrownianLangevin.ModelAssumptions":
                "Chemlib.StatisticalMechanics.BrownianLangevin.ModelAssumptions",
            "Chemlib.Thermodynamics.EquationOfStateQuantity.MolarState":
                "Chemlib.Thermodynamics.EquationOfStateQuantity.MolarState",
            "Chemlib.Thermodynamics.VanDerWaals.ModelAssumptions":
                "Chemlib.Thermodynamics.VanDerWaals.ModelAssumptions",
            "Chemlib.Thermodynamics.FirstLawCycle.ProcessData":
                "Chemlib.Thermodynamics.FirstLawCycle.ProcessData",
            "Chemlib.Thermodynamics.FirstLawCycle.ModelAssumptions":
                "Chemlib.Thermodynamics.FirstLawCycle.ModelAssumptions",
            "FormalChem.PolymerAndSoftMatter.RubberElasticity.ModelAssumptions":
                "FormalChem.PolymerAndSoftMatter.RubberElasticity.ModelAssumptions",
            "FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.ModelAssumptions":
                "FormalChem.PolymerAndSoftMatter.FloryRehnerSwelling.ModelAssumptions",
            "FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions":
                "FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions",
            "FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions":
                "FormalChem.PolymerAndSoftMatter.ZimmDynamics.ZimmModeAssumptions",
        },
        "suffixes": {},
        "aliases": {
            "Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.floryFactor._proof_1":
                "FormalChem.PolymerAndSoftMatter.ZimmDynamics.beadMobility._proof_1",
            "Legacy.Chemlib.Kinetics.Autocatalysis.radius":
                "Chemlib.Kinetics.Autocatalysis.radius",
            "Legacy.Chemlib.Kinetics.Autocatalysis.radius._proof_1":
                "Chemlib.Kinetics.Autocatalysis.radius._proof_1",
        },
    },
    "v14": {
        "source": audit.V110_SOURCE,
        "migration": audit.V110_MIGRATION,
        "transport": audit.V110_TRANSPORT,
        "expected": 72,
        "original": {},
        "suffixes": {},
        "aliases": {},
    },
}


def frozen_map(config):
    result = {}
    for name, old in config["original"].items():
        for suffix in [""] + ["." + s for s in config["suffixes"].get(name, [])]:
            result["Legacy." + name + suffix] = old + suffix
    return result


def legacy_constants(ast):
    import re
    result = set()
    for encoded in re.findall(r'a\."Legacy"(?:\."[^\"]+")+', ast):
        parts = re.findall(r'\."([^\"]+)"', encoded)
        result.add("Legacy." + ".".join(parts[1:]))
    return result


def expand_v13_config(config, used):
    """Add every endpoint Legacy constant to the frozen map via the Lean name map."""
    import re
    source = blob(ROOT, audit.V100_MIGRATION,
                  "FormalChemTest/MigrationV100Transport.lean").decode()
    pairs = [(old, new) for old, new in
             re.findall(r'\("([^"]+)",\s*"(Legacy\.[^"]+)"\)', source)]
    pairs.sort(key=lambda item: len(item[1]), reverse=True)
    out = {k: v for k, v in config["original"].items()}
    suffixes = {k: list(v) for k, v in config["suffixes"].items()}
    coverage = {}
    for name in sorted(used):
        # Prefer the explicit structure mapping.  The generated legacy-name
        # table also contains historical aliases for constructors, while the
        # source snapshot's constructor belongs to the frozen structure name.
        match = next(((out[base], "Legacy." + base) for base in out
                      if name == "Legacy." + base or
                      name.startswith("Legacy." + base + ".")), None)
        if match is None:
            match = next(((old, legacy) for old, legacy in pairs
                          if name == legacy or name.startswith(legacy + ".")), None)
        require(match is not None, f"no source mapping for Legacy constant {name}")
        old, legacy = match
        suffix = name[len(legacy):]
        coverage[name] = old + suffix
    return {**config, "original": out, "suffixes": suffixes, "coverage": coverage}

"""Lean v4.36.0 -> v4.37.1 normalization and v14 regression checks.

Normalisable declarations may use exactly the four observed Mathlib atom
renames in ``V14_ATOM_RENAMES``.  The 34 declarations in
``V14_STRUCTURAL_INSTANCE_SHIFTS`` are pinned by cryptographic ``diff_sha256``
commitments in ``scripts/v14_instance_deltas.json`` and must preserve their
complete FormalChem/Chemlib domain-constant set.
"""
def _v14_ast_tree(ast):
    head, *segments = ast.split(";")
    fields = head.split(" ")
    nodes = [" ".join(fields[3:])] + segments
    parsed = []
    for segment in nodes:
        words = segment.strip().split(" ")
        kind = words[0]
        if kind in ("sort", "const", "bvar", "fvar", "mvar", "lit"):
            parsed.append(tuple(words))
        elif kind == "app":
            parsed.append((kind, int(words[1]), int(words[2])))
        elif kind in ("lam", "forallE"):
            parsed.append((kind, words[1], words[2], int(words[3]), int(words[4])))
        elif kind == "letE":
            parsed.append((kind, words[1], words[2], int(words[3]), int(words[4]), int(words[5])))
        elif kind == "mdata":
            parsed.append((kind, words[1], int(words[2])))
        elif kind == "proj":
            parsed.append((kind, words[1], int(words[2]), int(words[3])))
        else:
            raise ValueError(f"unknown AST node {kind}")
    memo = {}
    def expand(index):
        if index in memo:
            return memo[index]
        node = parsed[index]
        kind = node[0]
        if kind == "app":
            result = (kind, expand(node[1]), expand(node[2]))
        elif kind in ("lam", "forallE"):
            result = (kind, node[1], node[2], expand(node[3]), expand(node[4]))
        elif kind == "letE":
            result = (kind, node[1], node[2], expand(node[3]), expand(node[4]), expand(node[5]))
        elif kind == "mdata":
            result = (kind, node[1], expand(node[2]))
        elif kind == "proj":
            result = (kind, node[1], node[2], expand(node[3]))
        else:
            result = node
        memo[index] = result
        return result
    return expand(int(fields[2]))


def _v14_align_trees(old, new, path=(), renames=None):
    renames = [] if renames is None else renames
    if not isinstance(old, tuple) or not isinstance(new, tuple):
        return old == new
    if old[0] == "const" and new[0] == "const":
        if old[2:] != new[2:]:
            return False
        if old[1] != new[1]:
            # Only Mathlib atoms may be normalized. Local declaration changes
            # are handled by an independent endpoint theorem and fail closed.
            if old[1].startswith(('a."FormalChem"', 'a."Chemlib"')):
                return False
            renames.append((path, old[1], new[1]))
        return True
    if old[0] != new[0] or len(old) != len(new):
        return False
    return all(_v14_align_trees(a, b, path + (i,), renames)
               for i, (a, b) in enumerate(zip(old[1:], new[1:])))


def _v14_diff(old, new, path=()):
    """Return maximal differing subtrees as ``(path, old_sub, new_sub)``."""
    if old == new:
        return []
    if (isinstance(old, tuple) and isinstance(new, tuple)
            and old[0] == new[0] and len(old) == len(new)):
        nested = []
        for index, (left, right) in enumerate(zip(old[1:], new[1:])):
            nested.extend(_v14_diff(left, right, path + (index,)))
        if nested:
            return nested
    return [(path, old, new)]


def _v14_subtree_constants(node):
    return _v14_domain_constants(node)


def _v14_apply_hunks(tree, hunks):
    """Apply a regression-pinned list of old-to-new subtree replacements."""
    def replace(node, path, old, new, at=()):
        if at == tuple(path):
            require(node == old, f"v14 delta old subtree mismatch at {path}")
            return new
        require(isinstance(node, tuple), f"v14 delta path enters atom at {path}")
        index = path[len(at)] + 1
        values = list(node)
        require(0 <= index < len(values), f"v14 delta path out of range at {path}")
        values[index] = replace(values[index], path, old, new, at + (path[len(at)],))
        return tuple(values)
    result = tree
    for item in hunks:
        require(isinstance(item, dict) and set(item) == {"path", "old", "new"},
                "invalid v14 instance delta")
        path = tuple(item["path"])
        old, new = _v14_from_json(item["old"]), _v14_from_json(item["new"])
        result = replace(result, path, old, new)
    return result


def _v14_to_json(node):
    return list(node) if isinstance(node, tuple) else node


def _v14_from_json(node):
    if not isinstance(node, list):
        return node
    return tuple(_v14_from_json(value) for value in node)


# This file is a regression pin for the v14 endpoint-shape deltas.  It is not
# independent evidence for the migration and must always be checked against the
# source and migration probes below.
V14_INSTANCE_DELTAS_PATH = ROOT / "scripts/v14_instance_deltas.json"
if V14_INSTANCE_DELTAS_PATH.is_file():
    V14_INSTANCE_DELTAS = json.loads(V14_INSTANCE_DELTAS_PATH.read_text())
else:
    V14_INSTANCE_DELTAS = {}
V14_ATOM_RENAMES = {
    'a."ChainCompletePartialOrder"."instOfCompleteLattice"':
        'a."CompleteLattice"."toCompletePartialOrder"',
    'a."ChainCompletePartialOrder"."toPartialOrder"':
        'a."CompletePartialOrder"."toPartialOrder"',
    'a."Complex"."instField"': 'a."Complex"."commRing"',
    'a."Real"."instField"': 'a."Real"."commRing"',
}


def _v14_apply_renames(tree, renames, path=()):
    if not isinstance(tree, tuple):
        return tree
    if tree[0] == "const":
        for location, old, new in renames:
            if location == path and tree[1] == old:
                return ("const", new, *tree[2:])
        return tree
    return (tree[0],) + tuple(_v14_apply_renames(value, renames, path + (i,))
                              if isinstance(value, tuple) else value
                              for i, value in enumerate(tree[1:]))


V14_STRUCTURAL_INSTANCE_SHIFTS = frozenset({
    "FormalChem.AnalyticalChemistry.BeerLambert.identifiable_tfae",
    "FormalChem.ComputationalChemistry.KohnShamDensityFunctional.kohn_sham_equations",
    "FormalChem.ComputationalChemistry.TensorNetworkDMRG.chain_cut_rank_le",
    "FormalChem.Dynamics.StableManifold.trichotomy_gap",
    "FormalChem.Dynamics.TikhonovReduction.matrix_dissipative",
    "FormalChem.Foundations.CauchyBinet.lebesgue_volume_sq_in_basis",
    "FormalChem.Foundations.CauchyBinet.parallelepiped_volume_pos_iff",
    "FormalChem.Foundations.CauchyBinet.parallelepiped_volume_sq",
    "FormalChem.Foundations.CauchyBinet.parallelepiped_volume_sq_in_basis",
    "FormalChem.Foundations.DimensionalAnalysis.exists_dimensionlessGroupBasis",
    "FormalChem.Foundations.DimensionalAnalysis.piGroupCount_eq",
    "FormalChem.Foundations.DimensionalAnalysis.piGroupCount_eq_of_fullRowRank",
    "FormalChem.Foundations.DimensionalAnalysis.rankNullity",
    "FormalChem.Foundations.DimensionalAnalysis.rank_groupMatrix_eq",
    "FormalChem.Foundations.DimensionalAnalysis.span_rows_groupMatrix_eq",
    "FormalChem.Foundations.Gershgorin.separated_col_discs_count",
    "FormalChem.Foundations.Gershgorin.separated_row_discs_count",
    "FormalChem.MaterialsAndSolidState.BlochTheorem.Bravais.fiber_one",
    "FormalChem.MaterialsAndSolidState.BlochTheorem.Bravais.periodic_one",
    "FormalChem.QuantumChemistry.CoupledCluster.additive_correlation",
    "FormalChem.QuantumChemistry.CoupledCluster.eigenstate_energy",
    "FormalChem.QuantumChemistry.CoupledCluster.eigenstate_iff_projected",
    "FormalChem.QuantumChemistry.CoupledCluster.exact_bch",
    "FormalChem.QuantumChemistry.CoupledCluster.exponential_inverse",
    "FormalChem.QuantumChemistry.CoupledCluster.finite_exponential",
    "FormalChem.QuantumChemistry.CoupledCluster.fragment_projected_solution",
    "FormalChem.QuantumChemistry.CoupledCluster.fragment_separation",
    "FormalChem.QuantumChemistry.CoupledCluster.fragment_truncation",
    "FormalChem.QuantumChemistry.CoupledCluster.nilpotent_cluster",
    "FormalChem.QuantumChemistry.CoupledCluster.pair_cluster_restriction",
    "FormalChem.QuantumChemistry.CoupledCluster.product_exponential",
    "FormalChem.QuantumChemistry.CoupledCluster.size_extensivity",
    "FormalChem.QuantumChemistry.CoupledCluster.two_body_bch",
    "FormalChem.QuantumChemistry.OperatorSymmetryBridge.oscillator_energy",
})

def _v14_domain_constants(tree):
    """Return every FormalChem/Chemlib constant occurring in an AST tree."""
    result = set()

    def visit(node):
        if not isinstance(node, tuple):
            return
        if node[0] == "const":
            encoded = node[1]
            match = re.fullmatch(r'a\."(?:FormalChem|Chemlib)"(?:\."[^"\\]+")*', encoded)
            if match:
                result.add(".".join(re.findall(r'\."([^"\\]+)"', encoded)))
        for child in node[1:]:
            visit(child)

    import re
    visit(tree)
    return frozenset(result)


def _v14_outer_binders(tree):
    """Return outer default/implicit forall binders, excluding instance implicits."""
    result = []
    while isinstance(tree, tuple) and tree[0] == "forallE":
        binder_info = tree[2]
        require(binder_info in {"default", "implicit", "instImplicit"},
                f"unknown forallE binder info: {binder_info}")
        if binder_info != "instImplicit":
            result.append(binder_info)
        tree = tree[4]
    return tuple(result)


def _v14_check_structural_invariants(name, old_tree, new_tree):
    require(_v14_domain_constants(old_tree) == _v14_domain_constants(new_tree),
            f"changed FormalChem/Chemlib constants: {name}")
    require(_v14_outer_binders(old_tree) == _v14_outer_binders(new_tree),
            f"changed outer forallE binders: {name}")


def _v14_delta_commitment(old_tree, actual_left):
    hunks = [{"path": list(path), "old": _v14_to_json(old_sub),
              "new": _v14_to_json(new_sub)}
             for path, old_sub, new_sub in _v14_diff(old_tree, actual_left)]
    require(len(hunks) > 0, "empty v14 delta")
    payload = json.dumps(hunks, sort_keys=True, separators=(",", ":"),
                         ensure_ascii=False).encode("utf-8")
    return hunks, {"hunk_count": len(hunks),
                   "diff_sha256": hashlib.sha256(payload).hexdigest()}


def _v14_verify_delta_commitment(name, old_tree, actual_left, committed):
    require(isinstance(committed, dict)
            and set(committed) == {"hunk_count", "diff_sha256"},
            f"missing or malformed v14 delta commitment: {name}")
    hunks, expected = _v14_delta_commitment(old_tree, actual_left)
    require(_v14_subtree_constants(old_tree) == _v14_subtree_constants(actual_left),
            f"changed FormalChem/Chemlib constants: {name}")
    require(len(hunks) == committed["hunk_count"],
            f"v14 delta hunk count mismatch: {name}")
    require(expected["diff_sha256"] == committed["diff_sha256"],
            f"v14 delta sha256 mismatch: {name}")
    return hunks


def _v14_check_failed_alignments(failed_alignments):
    require(failed_alignments == set(V14_STRUCTURAL_INSTANCE_SHIFTS),
            "v14 structural alignment allowlist mismatch")


def normalize_v14_source_tree(source_ast, target_ast):
    old, new = _v14_ast_tree(source_ast), _v14_ast_tree(target_ast)
    renames = []
    aligned = _v14_align_trees(old, new, renames=renames)
    if not aligned:
        return None
    for _path, old_atom, new_atom in renames:
        require(V14_ATOM_RENAMES.get(old_atom) == new_atom,
                f"unlisted v14 atom rename: {old_atom} -> {new_atom}")
    return _v14_apply_renames(old, renames)

def restore(ast, config, owner=None):
    def encode(name):
        return "a." + ".".join(json.dumps(component) for component in name.split("."))
    # Lean can reuse an auto-generated proof name across declarations in the
    # migrated environment.  The old source attached this proof to
    # ``timeFactor``, while ``lowerFold`` correctly retains the ``radius``
    # attachment.  Scope that one historical alias to its frozen owner.
    if owner == "Legacy.FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.timeFactor":
        ast = ast.replace(
            encode("Legacy.Chemlib.Kinetics.Autocatalysis.radius._proof_1"),
            encode("FormalChem.PolymerAndSoftMatter.ZimmDynamics.ModelAssumptions.timeFactor._proof_1"),
        )
    if owner and owner.endswith("FormalChem.Kinetics.OscillatoryInstability.positive_equilibrium_jacobian"):
        legacy_model = encode("Legacy.Chemlib.Dynamics.Brusselator.ModelAssumptions")
        formal_model = encode("FormalChem.Kinetics.OscillatoryInstability.ModelAssumptions")
        # Replace the standalone type head.  Its field projections remain
        # under Chemlib after the generic Legacy namespace restoration.
        ast = ast.replace(legacy_model + " []", formal_model + " []")
    for legacy, old in config.get("aliases", {}).items():
        ast = ast.replace(encode(legacy), encode(old))
    for name, old in config["original"].items():
        ast = ast.replace(encode("Legacy." + name), encode(old))
    if config["transport"].endswith("MigrationV100Transport"):
        ast = ast.replace(encode("Legacy.Chemlib"), encode("Chemlib"))
        ast = ast.replace(encode("Legacy.FormalChem"), encode("FormalChem"))
    if ast.startswith("ind "):
        for name, old in config["original"].items():
            ast = ast.replace("[Legacy." + name + ".mk]", "[" + old + ".mk]")
    return ast


PROBE = r"""
set_option maxHeartbeats 0
run_cmd do
  let dir := System.FilePath.mk (← IO.getEnv "TRANSPORT_DIR").get!
  let ast ← IO.FS.Handle.mk (dir / "ast") .write
  for name in (← IO.FS.lines (dir / "names")) do
    let .thmInfo c ← getConstInfo name.toName | throwError "missing theorem {name}"
    ast.putStrLn (name ++ "\t" ++ (← typeAst c.levelParams c.type))
  let frozen ← IO.FS.Handle.mk (dir / "frozen") .write
  for name in (← IO.FS.lines (dir / "dependencies")) do
    let c ← getConstInfo name.toName
    let ty ← typeAst c.levelParams c.type
    let val ← match c with
      | .defnInfo v => typeAst c.levelParams v.value
      | .inductInfo v => pure s!"ind {v.numParams} {v.numIndices} {v.ctors} {v.isRec}"
      | .ctorInfo v => pure s!"ctor {v.cidx} {v.numParams} {v.numFields}"
      | .thmInfo _ => pure "proof"
      | _ => throwError "unknown kind {name}"
    frozen.putStrLn (toJson [name, ty, val] |>.compress)
  let env ← getEnv
  let out ← IO.FS.Handle.mk (dir / "endpoints") .write
  let rows ← IO.FS.lines (dir / "pairs")
  let mut banned : NameSet := {}
  for row in rows do
    banned := banned.insert (row.splitOn "\t").head!.toName
  for row in rows do
    let [target, bridge] := row.splitOn "\t" | throwError "bad transport pair"
    let .thmInfo c ← getConstInfo bridge.toName | throwError "missing {bridge}"
    let t := c.type.consumeMData
    unless t.isAppOfArity `Iff 2 do throwError "expected closed Iff: {bridge}"
    let lhs ← typeAst c.levelParams t.getAppArgs[0]!
    let rhs ← typeAst c.levelParams t.getAppArgs[1]!
    let ax ← collectAxioms bridge.toName
    unless ax.all (fun a => [`propext, `Classical.choice, `Quot.sound].contains a) do
      throwError "unapproved axioms {bridge} {ax}"
    let mut seen : NameSet := {}
    -- Scan the proof term, not the statement. A statement built with `decl_type%`
    -- (and the binder types copied from it into the proof term) legitimately
    -- mentions the constants of the migrated conclusion's own type, but the proof
    -- may not use any constant that the statement does not already mention.
    let stmtConsts := c.type.getUsedConstantsAsSet
    let mut todo := c.value.getUsedConstants.filter (fun n => !stmtConsts.contains n)
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      if banned.contains n then throwError "uses conclusion {n} in {bridge}"
      let some idx := env.getModuleIdxFor? n | continue
      let m := env.header.moduleNames[idx.toNat]!
      unless (`FormalChem).isPrefixOf m || (`FormalChemTest).isPrefixOf m do continue
      let dep ← getConstInfo n
      todo := todo ++ dep.getUsedConstantsAsSet.toList.toArray
    out.putStrLn (toJson [target, lhs, rhs] |>.compress)
"""


def snapshot(folder, rev, cache, config):
    """Use Git sources at rev. Share only identical dependency pins and let Lake check build traces."""
    files = ["FormalChem", "FormalChem.lean", "FormalChemTest", "lean-toolchain",
             "lake-manifest.json", "lakefile.toml"]
    archive = git(ROOT, "archive", rev, "--", *files)
    with tarfile.open(fileobj=io.BytesIO(archive)) as tree:
        tree.extractall(folder, filter="data")
    packages = folder / ".lake/packages"
    packages.mkdir(parents=True)
    for dep in json.loads((folder / audit.MANIFEST).read_bytes())["packages"]:
        name = dep["name"]
        candidate = cache / ".lake/packages" / name
        if candidate.is_dir() and git(candidate, "rev-parse", "HEAD").decode().strip() == dep["rev"]:
            (packages / name).symlink_to(candidate, target_is_directory=True)
    if (packages / "chemlib").exists() and (cache / ".lake/build").is_dir():
        shutil.copytree(cache / ".lake/build", folder / ".lake/build")
    if not (packages / "mathlib").exists():
        subprocess.run(["lake", "exe", "cache", "get"], cwd=folder, check=True)
    if not (packages / "chemlib").exists():
        subprocess.run(["lake", "exe", "chemlib-cache", "get"], cwd=folder, check=False)
    targets = ["FormalChem"]
    if rev == config["migration"]:
        targets.append(config["transport"].replace("/", "."))
    subprocess.run(["lake", "build", *targets], cwd=folder, check=True)


def probe(rev, lock, pairs, cache, config):
    with tempfile.TemporaryDirectory() as directory:
        folder = Path(directory).resolve()
        snapshot(folder, rev, cache, config)
        frozen = frozen_map(config).keys() if pairs else frozen_map(config).values()
        modules = sorted(".".join(p.relative_to(folder).with_suffix("").parts)
                         for p in (folder / "FormalChem").rglob("*.lean"))
        modules.append("Chemlib.Dynamics.LaSalle")
        if not pairs:
            # Some protected helpers use ``@[no_expose]`` and therefore are
            # absent from the aggregate FormalChem imports.  Import the
            # concrete Chemlib module containing each frozen source constant.
            for name in frozen:
                parts = name.split(".")
                for size in range(len(parts), 1, -1):
                    rel = Path(*parts[:size]).with_suffix(".lean")
                    if (folder / rel).is_file() or (folder / ".lake/packages/chemlib" / rel).is_file():
                        modules.append(".".join(parts[:size]))
                        break
            modules = sorted(set(modules))
        if pairs:
            modules.append(config["transport"].replace("/", "."))
        code = "module\n" + "".join(f"import all {m}\n" for m in modules) + EXPR_AST + PROBE
        (folder / "dependencies").write_text("".join(n + "\n" for n in frozen))
        (folder / "names").write_text("".join(n + "\n" for n in lock))
        (folder / "pairs").write_text("".join(n + "\t" + e["proof"] + "\n" for n, e in pairs.items()))
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"], input=code,
                       text=True, cwd=folder, env=dict(os.environ, TRANSPORT_DIR=str(folder)), check=True)
        with (folder / "ast").open("rb") as stream:
            actual = read_fingerprints(stream, [("standard_only", "", n) for n in lock])
        require(actual == lock, f"kernel fingerprints differ at {rev}")
        ast = dict(line.split("\t", 1) for line in (folder / "ast").read_text().splitlines())

        def rows(file, names):
            data = list(map(json.loads, (folder / file).read_text().splitlines()))
            result = {n: (a, b) for n, a, b in data}
            require(len(result) == len(data) and result.keys() == set(names), f"incomplete {file} at {rev}")
            return result

        return ast, rows("frozen", frozen), rows("endpoints", pairs)


def lock_at(rev):
    obj = json.loads(blob(ROOT, rev, str(FINGERPRINT_LOCK)), object_pairs_hook=unique_entries)
    require(obj["schema_version"] == 1 and obj["format"] == FINGERPRINT_FORMAT, "invalid lock format")
    return obj["fingerprints"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--migration", choices=("v12", "v13", "v14", "all"), default="v14")
    parser.add_argument("--source-cache", type=Path, help="optional prebuilt source checkout")
    parser.add_argument("--emit-v14-deltas", action="store_true",
                        help="write the observed v14 structural instance-shape regression pin")
    args = parser.parse_args()
    selected = ("v12", "v13", "v14") if args.migration == "all" else (args.migration,)
    head = git(ROOT, "rev-parse", "HEAD").decode().strip()
    for key in selected:
        config = TRANSPORTS[key]
        source, migration, transport = config["source"], config["migration"], config["transport"]
        require(git(ROOT, "rev-parse", migration + "^@").decode().splitlines() == [source]
                and audit.is_ancestor(ROOT, migration, head), f"unexpected {key} migration ancestry")
        before, after = lock_at(source), lock_at(migration)
        require(len(before) == 5835 and before.keys() == after.keys(), "protected names changed")
        manifest = audit.transport_manifest(ROOT, migration, before, after, transport)
        expected = config["expected"]
        require(len(manifest) == expected, f"expected {expected} equivalences")
        next_rev = {"v12": audit.V100_SOURCE, "v13": audit.V110_SOURCE,
                    "v14": audit.V120_SOURCE}.get(key, head)
        current = lock_at(next_rev)
        require(all(current.get(n) == v for n, v in after.items()), f"unexplained post-{key} drift")
        cfg = {**config, "original": dict(config["original"]),
               "suffixes": {k: list(v) for k, v in config["suffixes"].items()}}
        fmap = frozen_map(cfg)
        if key == "v13":
            # Collect endpoint ASTs once before expanding the explicit frozen
            # map.  This avoids a source probe with an incomplete map.
            _, _, endpoints = probe(migration, after, manifest, ROOT, cfg)
            used = {name for left, _ in endpoints.values() for name in legacy_constants(left)}
            cfg = expand_v13_config(cfg, used)
            old, original, _ = probe(source, before, {}, (args.source_cache or ROOT).resolve(), cfg)
            new, frozen, endpoints = probe(migration, after, manifest, ROOT, cfg)
            fmap = frozen_map(cfg)
            require(used <= set(cfg["coverage"]),
                    f"unchecked Legacy constants in transport LHS: {sorted(used - set(cfg['coverage']))}")
        else:
            old, original, _ = probe(source, before, {}, (args.source_cache or ROOT).resolve(), cfg)
            new, frozen, endpoints = probe(migration, after, manifest, ROOT, cfg)
        for name, values in frozen.items():
            restored = tuple(map(lambda ast: restore(ast, cfg, name), values))
            expected = original[fmap[name]]
            require(restored == expected, f"changed frozen definition: {name}")
        emitted_deltas = {}
        failed_alignments = set()
        for name, (left, right) in endpoints.items():
            restored_left = restore(left, cfg, name)
            if key == "v14":
                old_tree, new_tree = _v14_ast_tree(old[name]), _v14_ast_tree(new[name])
                if name in V14_STRUCTURAL_INSTANCE_SHIFTS:
                    _v14_check_structural_invariants(name, old_tree, new_tree)
                actual_left = _v14_ast_tree(restored_left)
                actual_right = _v14_ast_tree(right)
                expected_old = normalize_v14_source_tree(old[name], new[name])
                if expected_old is None:
                    failed_alignments.add(name)
                    require(name in V14_STRUCTURAL_INSTANCE_SHIFTS,
                            f"unmapped v14 AST reshaping: {name}")
                    hunks, commitment = _v14_delta_commitment(old_tree, actual_left)
                    require(_v14_subtree_constants(old_tree)
                            == _v14_subtree_constants(actual_left),
                            f"changed FormalChem/Chemlib constants: {name}")
                    if not args.emit_v14_deltas:
                        committed = V14_INSTANCE_DELTAS.get(name)
                        hunks = _v14_verify_delta_commitment(
                            name, old_tree, actual_left, committed)
                    deltas = hunks
                    expected_old = _v14_apply_hunks(old_tree, deltas)
                    emitted_deltas[name] = commitment
                require(actual_left == expected_old and actual_right == _v14_ast_tree(new[name]),
                        f"wrong transport endpoints: {name}")
            elif restored_left != old[name] or right != new[name]:
                require(False, f"wrong transport endpoints: {name}")
        if key == "v14":
            _v14_check_failed_alignments(failed_alignments)
            if args.emit_v14_deltas:
                V14_INSTANCE_DELTAS_PATH.write_text(
                    json.dumps(emitted_deltas, sort_keys=True, separators=(",", ":")) + "\n")
        print(f"Verified {len(after)} protected declarations, {len(frozen)} frozen declarations, "
              f"{len(endpoints)} equivalences (standard_only, no proof-term dependency on a protected conclusion beyond constants named in the statement)")


if __name__ == "__main__":
    main()
