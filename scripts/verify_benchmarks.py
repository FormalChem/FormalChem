#!/usr/bin/env python3
"""Offline read-only verifier for catalog/benchmarks.yaml.

Scope of verification:
1. Parses catalog/benchmarks.yaml with duplicate-key rejection and requires exact
   decimal or rational strings (never binary floats) for all numerical fields.
2. Verifies that every referenced `lean_theorem` FQN is registered as `proved` in
   formalization.yaml and present in scripts/statement_fingerprints.json.
   (This verifies registration binding only; it does not parse Lean syntax to
   prove semantic equivalence between YAML numbers and the Lean statement.)
3. Independently recomputes every SI interval bound, every `consistent` witness
   residual, and every strict `<` `falsified` criterion using exact Fraction and
   80-digit Decimal arithmetic. Non-triggered falsification alone is never treated
   as `consistent`; `consistent` entries must provide an explicit witness.
"""

from decimal import Decimal, localcontext
from fractions import Fraction
import json
from pathlib import Path
import sys

import yaml

ROOT = Path(__file__).resolve().parents[1]
BENCHMARKS = ROOT / "catalog/benchmarks.yaml"
CATALOG = ROOT / "formalization.yaml"
FINGERPRINTS = ROOT / "scripts/statement_fingerprints.json"

KINDS = {"codata_2019_exact", "derived_si_quantity", "synthetic_regime_benchmark"}
OUTCOMES = {"bounds_verified", "consistent", "falsified"}

# Exact 2019 SI defining constants (matching Chemlib.Foundations.Units).
NA = Fraction(602214076 * 10**15, 1)
KB = Fraction(1380649, 10**29)
QE = Fraction(1602176634, 10**28)
R_SI = NA * KB
F_SI = NA * QE


def require(condition, message):
    if not condition:
        raise ValueError(message)


class UniqueLoader(yaml.SafeLoader):
    def construct_mapping(self, node, deep=False):
        mapping = super().construct_mapping(node, deep)
        require(len(mapping) == len(node.value), "duplicate YAML key")
        return mapping


def parse_exact(value, label):
    require(isinstance(value, str) and value.strip(), f"{label}: expected exact numeric string")
    text = value.strip()
    if "/" in text:
        parts = text.split("/")
        require(len(parts) == 2, f"{label}: malformed rational {value!r}")
        num, den = Fraction(parts[0].strip()), Fraction(parts[1].strip())
        require(den != 0, f"{label}: zero denominator")
        return num / den
    return Fraction(text)


def to_dec(frac):
    return Decimal(frac.numerator) / Decimal(frac.denominator)


def dec_ln(frac):
    require(frac > 0, f"ln domain requires positive value, got {frac}")
    with localcontext() as ctx:
        ctx.prec = 80
        return to_dec(frac).ln()


def dec_exp(val):
    with localcontext() as ctx:
        ctx.prec = 80
        return val.exp()


def check_si_expression(entry):
    expr = entry["expression"]
    lo = parse_exact(entry["bounds"]["lower"], f"{entry['id']}.bounds.lower")
    hi = parse_exact(entry["bounds"]["upper"], f"{entry['id']}.bounds.upper")
    require(lo < hi, f"{entry['id']}: invalid interval")
    with localcontext() as ctx:
        ctx.prec = 80
        if expr == "gas_constant":
            val = to_dec(R_SI)
        elif expr == "faraday_constant":
            val = to_dec(F_SI)
        elif expr == "thermal_potential":
            T = parse_exact(entry["state"]["T"], f"{entry['id']}.state.T")
            require(T > 0, f"{entry['id']}: T must be positive")
            val = to_dec(R_SI * T / F_SI)
        elif expr == "nernst_decade_drop":
            T = parse_exact(entry["state"]["T"], f"{entry['id']}.state.T")
            n = parse_exact(entry["state"]["n"], f"{entry['id']}.state.n")
            require(T > 0 and n > 0, f"{entry['id']}: T, n must be positive")
            val = to_dec(R_SI * T / (n * F_SI)) * Decimal(10).ln()
        elif expr == "ideal_gas_molar_volume":
            T = parse_exact(entry["state"]["T"], f"{entry['id']}.state.T")
            P = parse_exact(entry["state"]["P"], f"{entry['id']}.state.P")
            require(T > 0 and P > 0, f"{entry['id']}: T, P must be positive")
            val = to_dec(R_SI * T / P)
        elif expr == "arrhenius_ratio":
            T1 = parse_exact(entry["state"]["T1"], f"{entry['id']}.state.T1")
            T2 = parse_exact(entry["state"]["T2"], f"{entry['id']}.state.T2")
            Ea = parse_exact(entry["state"]["Ea"], f"{entry['id']}.state.Ea")
            require(T1 > 0 and T2 > 0, f"{entry['id']}: temperatures must be positive")
            exponent = to_dec(Ea / R_SI * (Fraction(1, 1) / T1 - Fraction(1, 1) / T2))
            val = exponent.exp()
        else:
            raise ValueError(f"{entry['id']}: unknown expression {expr!r}")
        require(to_dec(lo) < val < to_dec(hi), f"{entry['id']}: value {val} outside ({lo}, {hi})")


def parse_obs(entry, count):
    obs = entry.get("observations")
    require(isinstance(obs, list) and len(obs) == count, f"{entry['id']}: expected {count} observations")
    parsed = []
    for idx, row in enumerate(obs, 1):
        x = parse_exact(row["x"], f"{entry['id']}.obs[{idx}].x")
        y = parse_exact(row["y"], f"{entry['id']}.obs[{idx}].y")
        d = parse_exact(row["delta"], f"{entry['id']}.obs[{idx}].delta")
        require(d >= 0, f"{entry['id']}.obs[{idx}].delta must be nonnegative")
        parsed.append((x, y, d))
    return parsed


def check_synthetic(entry):
    law = entry["law"]
    outcome = entry["expected_outcome"]
    require(outcome in {"consistent", "falsified"}, f"{entry['id']}: invalid synthetic outcome {outcome}")
    if outcome == "consistent":
        require(isinstance(entry.get("witness_parameters"), dict) and entry["witness_parameters"],
                f"{entry['id']}: consistent benchmark must provide explicit witness_parameters")

    with localcontext() as ctx:
        ctx.prec = 80
        if law == "nernst_two_point":
            (Q1, E1, d1), (Q2, E2, d2) = parse_obs(entry, 2)
            require(0 < Q1 < Q2, f"{entry['id']}: requires 0 < Q1 < Q2")
            fp = entry["fixed_parameters"]
            T = parse_exact(fp["T"], f"{entry['id']}.T")
            n = parse_exact(fp["n"], f"{entry['id']}.n")
            require(T > 0 and n > 0, f"{entry['id']}: T, n must be positive")
            R = R_SI if fp.get("use_si_RF") else parse_exact(fp["R"], f"{entry['id']}.R")
            F = F_SI if fp.get("use_si_RF") else parse_exact(fp["F"], f"{entry['id']}.F")
            slope = to_dec(R * T / (n * F))
            if outcome == "consistent":
                E0 = to_dec(parse_exact(entry["witness_parameters"]["E0"], f"{entry['id']}.E0"))
                for Q, E, d in ((Q1, E1, d1), (Q2, E2, d2)):
                    pred = E0 - slope * dec_ln(Q)
                    require(abs(to_dec(E) - pred) <= to_dec(d), f"{entry['id']}: witness residual exceeds delta")
            else:
                lhs = abs(to_dec(E2 - E1) + slope * dec_ln(Q2 / Q1))
                require(lhs > to_dec(d1 + d2), f"{entry['id']}: falsification inequality not strictly satisfied")

        elif law == "arrhenius_three_point_log":
            obs = parse_obs(entry, 3)
            (T1, y1, e1), (T2, y2, e2), (T3, y3, e3) = obs
            require(0 < T1 < T2 < T3 and y1 > 0 and y2 > 0 and y3 > 0,
                    f"{entry['id']}: requires 0 < T1 < T2 < T3 and y_k > 0")
            R = parse_exact(entry["fixed_parameters"]["R"], f"{entry['id']}.R")
            require(R > 0, f"{entry['id']}: R must be positive")
            if outcome == "consistent":
                A = parse_exact(entry["witness_parameters"]["A"], f"{entry['id']}.A")
                Ea = parse_exact(entry["witness_parameters"]["Ea"], f"{entry['id']}.Ea")
                require(A > 0, f"{entry['id']}: A must be positive")
                for T, y, eps in obs:
                    pred_ln = dec_ln(A) - to_dec(Ea / (R * T))
                    require(abs(dec_ln(y) - pred_ln) <= to_dec(eps),
                            f"{entry['id']}: witness log residual exceeds epsilon")
            else:
                u1, u2, u3 = (to_dec(-Fraction(1, 1) / (R * T)) for T in (T1, T2, T3))
                z1, z2, z3 = dec_ln(y1), dec_ln(y2), dec_ln(y3)
                d1, d2, d3 = to_dec(e1), to_dec(e2), to_dec(e3)
                lo12 = ((z2 - d2) - (z1 + d1)) / (u2 - u1)
                hi12 = ((z2 + d2) - (z1 - d1)) / (u2 - u1)
                lo23 = ((z3 - d3) - (z2 + d2)) / (u3 - u2)
                hi23 = ((z3 + d3) - (z2 - d2)) / (u3 - u2)
                require(hi12 < lo23 or hi23 < lo12, f"{entry['id']}: slope bands are not strictly disjoint")

        elif law == "langmuir_two_point_coverage":
            (p1, y1, d1), (p2, y2, d2) = parse_obs(entry, 2)
            require(p1 > 0 and p2 > 0, f"{entry['id']}: pressures must be positive")
            if outcome == "consistent":
                K = parse_exact(entry["witness_parameters"]["K"], f"{entry['id']}.K")
                require(K > 0, f"{entry['id']}: K must be positive")
                for p, y, d in ((p1, y1, d1), (p2, y2, d2)):
                    pred = (K * p) / (1 + K * p)
                    require(abs(y - pred) <= d, f"{entry['id']}: witness residual exceeds delta")
            else:
                require(0 < y1 - d1 and y1 + d1 < 1 and 0 < y2 - d2 and y2 + d2 < 1,
                        f"{entry['id']}: coverage error bands must lie strictly in (0, 1)")
                lo1 = (y1 - d1) / (p1 * (1 - (y1 - d1)))
                hi1 = (y1 + d1) / (p1 * (1 - (y1 + d1)))
                lo2 = (y2 - d2) / (p2 * (1 - (y2 - d2)))
                hi2 = (y2 + d2) / (p2 * (1 - (y2 + d2)))
                require(hi1 < lo2 or hi2 < lo1, f"{entry['id']}: feasible K intervals are not strictly disjoint")

        elif law == "henry_two_point":
            (x1, y1, d1), (x2, y2, d2) = parse_obs(entry, 2)
            require(x1 > 0 and x2 > 0, f"{entry['id']}: activities must be positive")
            fp = entry["fixed_parameters"]
            R = parse_exact(fp["R"], f"{entry['id']}.R")
            T = parse_exact(fp["T"], f"{entry['id']}.T")
            pRef = parse_exact(fp["pRef"], f"{entry['id']}.pRef")
            require(R > 0 and T > 0 and pRef > 0, f"{entry['id']}: R, T, pRef must be positive")
            if outcome == "consistent":
                gas = parse_exact(entry["witness_parameters"]["gas"], f"{entry['id']}.gas")
                liq = parse_exact(entry["witness_parameters"]["liq"], f"{entry['id']}.liq")
                H = to_dec(pRef) * dec_exp(to_dec((liq - gas) / (R * T)))
                for x, y, d in ((x1, y1, d1), (x2, y2, d2)):
                    require(abs(to_dec(y) - H * to_dec(x)) <= to_dec(d),
                            f"{entry['id']}: witness residual exceeds delta")
            else:
                lo1, hi1 = (y1 - d1) / x1, (y1 + d1) / x1
                lo2, hi2 = (y2 - d2) / x2, (y2 + d2) / x2
                require(hi1 < lo2 or hi2 < lo1, f"{entry['id']}: feasible H intervals are not strictly disjoint")
        else:
            raise ValueError(f"{entry['id']}: unknown synthetic law {law!r}")


def main():
    data = yaml.load(BENCHMARKS.read_text(encoding="utf-8"), Loader=UniqueLoader)
    require(isinstance(data, dict) and data.get("schema_version") == 1, "invalid benchmarks schema_version")
    items = data.get("benchmarks")
    require(isinstance(items, list) and items, "missing benchmarks list")

    catalog = yaml.load(CATALOG.read_text(encoding="utf-8"), Loader=UniqueLoader)
    proved_decls = {
        decl
        for entry in catalog["entries"]
        if entry["status"] == "proved"
        for group in entry["verified_declarations"]
        for decl in group["declarations"]
    }
    fingerprints = json.loads(FINGERPRINTS.read_text(encoding="utf-8"))["fingerprints"]

    seen = set()
    counts = {k: 0 for k in OUTCOMES}
    for entry in items:
        bid = entry["id"]
        require(isinstance(bid, str) and bid and bid not in seen, f"duplicate or invalid benchmark id: {bid}")
        seen.add(bid)
        kind = entry.get("benchmark_kind")
        outcome = entry.get("expected_outcome")
        require(kind in KINDS, f"{bid}: invalid benchmark_kind {kind!r}")
        require(outcome in OUTCOMES, f"{bid}: invalid expected_outcome {outcome!r}")
        require(isinstance(entry.get("source"), str) and len(entry["source"].strip()) >= 15,
                f"{bid}: missing source citation")
        fqn = entry.get("lean_theorem")
        require(fqn in proved_decls, f"{bid}: lean_theorem not registered as proved: {fqn}")
        require(fqn in fingerprints, f"{bid}: lean_theorem missing from statement_fingerprints.json: {fqn}")
        if kind in {"codata_2019_exact", "derived_si_quantity"}:
            require(outcome == "bounds_verified", f"{bid}: SI benchmark must expect bounds_verified")
            check_si_expression(entry)
        else:
            check_synthetic(entry)
        counts[outcome] += 1

    print(
        f"Benchmarks passed: {len(items)} total "
        f"({counts['bounds_verified']} SI bounds, {counts['consistent']} consistent, {counts['falsified']} falsified); "
        "FQN registration and independent exact/80-digit arithmetic verified."
    )


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, yaml.YAMLError) as exc:
        sys.exit(f"[benchmarks] {exc}")
