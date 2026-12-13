"""Deterministic v0.5 replay on the original source tree and Lean environment maps."""
from collections import defaultdict
from functools import lru_cache
import re

BASE = "2bba3ddb9f57c41160c17241b1bb4ba2137c9399"
MAPS = ("catalog/v05_module_map.json", "catalog/v05_fqn_map.json")
LAYERS = ("ChemPaperLib", "Papers", "Conjectures", "ComparatorChallenges")
IMPORT = re.compile(r"^import\s+([\w.]+)", re.M)
QUALIFIED = re.compile(r"\bChemPaperLib(?:\.[\w'!?]+)+")


class Replay:
    def __init__(self, table, fqns, read):
        self.paths = table["modules"] | table["non_lean_files"] | table["directories"]
        self.modules = {v["old_module"]: v["new_module"] for v in table["modules"].values()}
        self.fqns = fqns
        self.read = read
        self.namespaces = defaultdict(set)
        self.relative_heads = defaultdict(set)
        for name, row in fqns.items():
            # Generated equation lemmas can belong to their first importer.
            # They introduce no namespace in that importer's domain.
            if re.search(r"\.(?:eq_\d+|eq_def|congr_simp)$", name):
                continue
            if row["target_repo"] == "chemlib":
                self.relative_heads[row["old_module"]].add(name.split(".")[2])
            while "." in name:
                name = name.rpartition(".")[0]
                self.namespaces[name].add(row["old_module"])
        self.domains = {m.split(".")[1] for m in self.modules}

    @lru_cache(None)
    def imports(self, module):
        if module.split(".")[0] not in LAYERS:
            return set()
        text = self.read(module.replace(".", "/") + ".lean").decode()
        return {module}.union(*(self.imports(m) for m in IMPORT.findall(text)))

    def explicit(self, name):
        # A projection such as gasConstant.value can follow a mapped constant.
        prefix = name
        while "." in prefix:
            if prefix in self.fqns:
                return self.fqns[prefix]["new_fqn"] + name[len(prefix):]
            prefix = prefix.rpartition(".")[0]
        return self.modules[name]

    def rewrite(self, path, data):
        dest = self.paths.get(path, {})
        upstream = dest.get("repo") == "chemlib"
        if not path.endswith(".lean") and not upstream:
            return data
        text = data.decode()
        if upstream:
            # The closed core keeps all its relative names, including suite docs.
            def core(match):
                name = match[0]
                if name in self.fqns or name in self.modules:
                    return self.explicit(name)
                return "Chemlib" + name[len("ChemPaperLib"):]
            return re.sub(r"\bChemPaperLib(?:(?:\.[\w'!?]+)+|(?=/))", core, text).encode()

        local = dest.get("repo") == "formalchem"
        direct = set(IMPORT.findall(text))
        visible = set().union(*(self.imports(m) for m in direct))

        def opened(name):
            # Only namespaces actually provided by imported modules participate.
            owners = self.namespaces[name] & visible
            if not owners:
                raise ValueError(f"{path}: unresolved open {name}")
            roots = sorted({self.modules[m].split(".")[0] for m in owners})
            return " ".join(root + name[len("ChemPaperLib"):] for root in roots)

        if local:
            domain = path.split("/")[1]
            heads = self.domains.union(*(self.relative_heads[m] for m in visible
                                         if m.startswith(f"ChemPaperLib.{domain}.")))
            relative_name = re.compile(r"(?<![\w.])(?:" + "|".join(sorted(heads)) +
                                       r")(?:\.[\w'!?]+)*(?![\w'!?])")
        lines = []
        for line in text.splitlines(keepends=True):
            if line.startswith("import "):
                line = QUALIFIED.sub(lambda m: self.modules[m[0]], line)
            elif local and line.startswith(("namespace ", "end ")):
                line = QUALIFIED.sub(lambda m: "FormalChem" + m[0][len("ChemPaperLib"):], line)
            else:
                # Rule 5: resolve a relative domain name in the Step 0 root.
                # Qualify only visible constants owned by the other root, before
                # processing explicit names. Relative open targets use rule 3.
                def relative(match):
                    # Lean first searches the enclosing domain, then its parent.
                    for scope in (f"ChemPaperLib.{domain}.", "ChemPaperLib."):
                        name = scope + match[0]
                        if line.startswith("open ") and self.namespaces.get(name, set()) & visible:
                            target = opened(name)
                            return target if "Chemlib." in target else match[0]
                        # Resolve the longest constant before field notation
                        # (e.g. Units.gasConstant.value or mem_energyShell.mp).
                        prefix = name
                        while prefix.startswith(scope):
                            row = self.fqns.get(prefix)
                            if row and row["old_module"] in visible:
                                if row["target_repo"] == "chemlib":
                                    return row["new_fqn"] + name[len(prefix):]
                                return match[0]
                            prefix = prefix.rpartition(".")[0]
                    return match[0]

                if local:
                    line = relative_name.sub(relative, line)
                    # The sole platform field exported on a migrated receiver:
                    # Step 0 resolves N.CompatClass to this local definition.
                    if dest["old_module"] == "ChemPaperLib.Kinetics.StoichiometryBridge":
                        alias = self.fqns[dest["old_module"] + ".CompatClass"]["new_fqn"]
                        line = line.replace("N.CompatClass ", alias + " N ")

                def qualified(match):
                    name = match[0]
                    if name in self.namespaces and (line.startswith("open ") or name.count(".") == 1):
                        return opened(name)
                    return self.explicit(name)

                line = QUALIFIED.sub(qualified, line)
            lines.append(line)
        return "".join(lines).encode()
