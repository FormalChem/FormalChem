#!/usr/bin/env python3
"""Offline read-only verifier for catalog/benchmarks.yaml.

Scope of verification:
1. Parses catalog/benchmarks.yaml with duplicate-key rejection, validates unit
   labels per expression/law, and requires exact decimal or rational strings
   (never binary floats) for all numerical fields.
2. Verifies that every referenced `lean_theorem` FQN is registered as `proved` in
   formalization.yaml and present in scripts/statement_fingerprints.json.
   (This verifies registration binding only; it does not parse Lean syntax to
   prove semantic equivalence between YAML numbers and the Lean statement.)
3. Independently recomputes every SI interval bound, every `consistent` witness
   residual, and every strict `<` `falsified` criterion using exact Fraction
   arithmetic combined with outward-rounded rational enclosure intervals for
   transcendental functions (`ln`, `exp`). Rounding can never create a false
   pass for either `consistent` or `falsified`.
"""

from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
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

EXPECTED_SI_UNITS = {
    "gas_constant": "J mol^-1 K^-1",
    "faraday_constant": "C mol^-1",
    "thermal_potential": "V",
    "nernst_decade_drop": "V",
    "ideal_gas_molar_volume": "m^3 mol^-1",
    "arrhenius_ratio": "dimensionless",
}

EXPECTED_SYNTHETIC_UNITS = {
    "nernst_two_point": {"Q": "dimensionless", "E": "V", "delta": "V"},
    "arrhenius_three_point_log": {"T": "K", "y": "s^-1", "epsilon": "dimensionless (ln scale)"},
    "langmuir_two_point_coverage": {"p": "Pa", "theta": "dimensionless", "delta": "dimensionless"},
    "henry_two_point": {"x": "dimensionless", "p": "Pa", "delta": "Pa"},
}

# Exact 2019 SI defining constants (matching Chemlib.Foundations.Units).
NA = Fraction(602214076 * 10**15, 1)
KB = Fraction(1380649, 10**29)
QE = Fraction(1602176634, 10**28)
R_SI = NA * KB
F_SI = NA * QE

# Precision and outward rounding margin for transcendental interval enclosures.
DEC_PREC = 100
TRANSCENDENTAL_PAD = Fraction(1, 10**85)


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


def frac_to_dec(frac, rounding):
    with localcontext() as ctx:
        ctx.prec = DEC_PREC
        ctx.rounding = rounding
        return Decimal(frac.numerator) / Decimal(frac.denominator)


def ln_interval(frac):
    """Return an exact rational interval (lo, hi) enclosing ln(frac)."""
    require(frac > 0, f"ln domain requires positive value, got {frac}")
    if frac == 1:
        return (Fraction(0), Fraction(0))
    d_lo = frac_to_dec(frac, ROUND_FLOOR)
    d_hi = frac_to_dec(frac, ROUND_CEILING)
    require(d_lo > 0, f"ln lower enclosure underflowed for {frac}")
    with localcontext() as ctx:
        ctx.prec = DEC_PREC
        v_lo = Fraction(d_lo.ln()) - TRANSCENDENTAL_PAD
        v_hi = Fraction(d_hi.ln()) + TRANSCENDENTAL_PAD
    require(v_lo <= v_hi, "malformed ln enclosure")
    return (v_lo, v_hi)


def exp_interval(frac):
    """Return an exact rational interval (lo, hi) enclosing exp(frac)."""
    if frac == 0:
        return (Fraction(1), Fraction(1))
    d_lo = frac_to_dec(frac, ROUND_FLOOR)
    d_hi = frac_to_dec(frac, ROUND_CEILING)
    with localcontext() as ctx:
        ctx.prec = DEC_PREC
        e_lo = Fraction(d_lo.exp())
        e_hi = Fraction(d_hi.exp())
        # Scale outward pad with magnitude so large exponentials stay enclosed.
        pad = max(TRANSCENDENTAL_PAD, e_hi * TRANSCENDENTAL_PAD)
        v_lo = max(Fraction(0), e_lo - pad)
        v_hi = e_hi + pad
    require(v_lo <= v_hi, "malformed exp enclosure")
    return (v_lo, v_hi)


def iv_exact(frac):
    return (frac, frac)


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_scale_pos(c, iv):
    require(c > 0, "expected positive scale factor")
    return (c * iv[0], c * iv[1])


def iv_div_pos(iv, d):
    require(d > 0, "expected positive divisor")
    return (iv[0] / d, iv[1] / d)


def iv_abs(iv):
    lo, hi = iv
    if lo >= 0:
        return (lo, hi)
    if hi <= 0:
        return (-hi, -lo)
    return (Fraction(0), max(-lo, hi))


def check_si_expression(entry):
    expr = entry["expression"]
    require(expr in EXPECTED_SI_UNITS, f"{entry['id']}: unknown expression {expr!r}")
    require(entry.get("units") == EXPECTED_SI_UNITS[expr],
            f"{entry['id']}: expected units {EXPECTED_SI_UNITS[expr]!r}, got {entry.get('units')!r}")
    lo = parse_exact(entry["bounds"]["lower"], f"{entry['id']}.bounds.lower")
    hi = parse_exact(entry["bounds"]["upper"], f"{entry['id']}.bounds.upper")
    require(lo < hi, f"{entry['id']}: invalid interval")

    if expr == "gas_constant":
        val = iv_exact(R_SI)
    elif expr == "faraday_constant":
        val = iv_exact(F_SI)
    elif expr == "thermal_potential":
        T = parse_exact(entry["state"]["T"], f"{entry['id']}.state.T")
        require(T > 0, f"{entry['id']}: T must be positive")
        val = iv_exact(R_SI * T / F_SI)
    elif expr == "nernst_decade_drop":
        T = parse_exact(entry["state"]["T"], f"{entry['id']}.state.T")
        n = parse_exact(entry["state"]["n"], f"{entry['id']}.state.n")
        require(T > 0 and n > 0, f"{entry['id']}: T, n must be positive")
        val = iv_scale_pos(R_SI * T / (n * F_SI), ln_interval(Fraction(10)))
    elif expr == "ideal_gas_molar_volume":
        T = parse_exact(entry["state"]["T"], f"{entry['id']}.state.T")
        P = parse_exact(entry["state"]["P"], f"{entry['id']}.state.P")
        require(T > 0 and P > 0, f"{entry['id']}: T, P must be positive")
        val = iv_exact(R_SI * T / P)
    elif expr == "arrhenius_ratio":
        T1 = parse_exact(entry["state"]["T1"], f"{entry['id']}.state.T1")
        T2 = parse_exact(entry["state"]["T2"], f"{entry['id']}.state.T2")
        Ea = parse_exact(entry["state"]["Ea"], f"{entry['id']}.state.Ea")
        require(T1 > 0 and T2 > 0, f"{entry['id']}: temperatures must be positive")
        exponent = Ea / R_SI * (Fraction(1, 1) / T1 - Fraction(1, 1) / T2)
        val = exp_interval(exponent)
    else:
        raise ValueError(f"{entry['id']}: unknown expression {expr!r}")

    require(lo < val[0] and val[1] < hi, f"{entry['id']}: enclosure {val} not strictly inside ({lo}, {hi})")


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
    require(law in EXPECTED_SYNTHETIC_UNITS, f"{entry['id']}: unknown synthetic law {law!r}")
    require(entry.get("units") == EXPECTED_SYNTHETIC_UNITS[law],
            f"{entry['id']}: expected units {EXPECTED_SYNTHETIC_UNITS[law]!r}, got {entry.get('units')!r}")
    outcome = entry["expected_outcome"]
    require(outcome in {"consistent", "falsified"}, f"{entry['id']}: invalid synthetic outcome {outcome}")
    if outcome == "consistent":
        require(isinstance(entry.get("witness_parameters"), dict) and entry["witness_parameters"],
                f"{entry['id']}: consistent benchmark must provide explicit witness_parameters")

    if law == "nernst_two_point":
        (Q1, E1, d1), (Q2, E2, d2) = parse_obs(entry, 2)
        require(0 < Q1 < Q2, f"{entry['id']}: requires 0 < Q1 < Q2")
        fp = entry["fixed_parameters"]
        T = parse_exact(fp["T"], f"{entry['id']}.T")
        n = parse_exact(fp["n"], f"{entry['id']}.n")
        require(T > 0 and n > 0, f"{entry['id']}: T, n must be positive")
        use_si = fp.get("use_si_RF", False)
        require(type(use_si) is bool, f"{entry['id']}: use_si_RF must be a boolean")
        if use_si:
            R, F = R_SI, F_SI
        else:
            R = parse_exact(fp["R"], f"{entry['id']}.R")
            F = parse_exact(fp["F"], f"{entry['id']}.F")
            require(R > 0 and F > 0, f"{entry['id']}: R, F must be positive")
        slope = R * T / (n * F)
        if outcome == "consistent":
            E0 = parse_exact(entry["witness_parameters"]["E0"], f"{entry['id']}.E0")
            for Q, E, d in ((Q1, E1, d1), (Q2, E2, d2)):
                pred = iv_sub(iv_exact(E0), iv_scale_pos(slope, ln_interval(Q)))
                res = iv_abs(iv_sub(iv_exact(E), pred))
                require(res[1] <= d, f"{entry['id']}: witness residual upper bound {res[1]} exceeds delta {d}")
        else:
            term = iv_add(iv_exact(E2 - E1), iv_scale_pos(slope, ln_interval(Q2 / Q1)))
            lhs = iv_abs(term)
            require(lhs[0] > d1 + d2, f"{entry['id']}: falsification inequality not strictly satisfied")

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
            lnA = ln_interval(A)
            for T, y, eps in obs:
                pred_ln = iv_sub(lnA, iv_exact(Ea / (R * T)))
                res = iv_abs(iv_sub(ln_interval(y), pred_ln))
                require(res[1] <= eps, f"{entry['id']}: witness log residual upper bound exceeds epsilon")
        else:
            u1, u2, u3 = (-Fraction(1, 1) / (R * T) for T in (T1, T2, T3))
            z1, z2, z3 = ln_interval(y1), ln_interval(y2), ln_interval(y3)
            # Outer enclosing interval for each band [ln(y_k) - eps_k, ln(y_k) + eps_k].
            b1 = (z1[0] - e1, z1[1] + e1)
            b2 = (z2[0] - e2, z2[1] + e2)
            b3 = (z3[0] - e3, z3[1] + e3)
            # Slope interval I_ij = [(L_j - H_i)/(u_j - u_i), (H_j - L_i)/(u_j - u_i)].
            # Outer enclosure: lo12 uses b2[0]-b1[1], hi12 uses b2[1]-b1[0], guaranteed to contain exact I_12.
            lo12 = (b2[0] - b1[1]) / (u2 - u1)
            hi12 = (b2[1] - b1[0]) / (u2 - u1)
            lo23 = (b3[0] - b2[1]) / (u3 - u2)
            hi23 = (b3[1] - b2[0]) / (u3 - u2)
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
            H = iv_scale_pos(pRef, exp_interval((liq - gas) / (R * T)))
            for x, y, d in ((x1, y1, d1), (x2, y2, d2)):
                pred = iv_scale_pos(x, H)
                res = iv_abs(iv_sub(iv_exact(y), pred))
                require(res[1] <= d, f"{entry['id']}: witness residual upper bound exceeds delta")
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
        "FQN registration, unit labels, and sound rational/outward-interval arithmetic verified."
    )


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, yaml.YAMLError) as exc:
        sys.exit(f"[benchmarks] {exc}")
