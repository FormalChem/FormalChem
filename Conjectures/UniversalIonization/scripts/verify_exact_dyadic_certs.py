"""
Exact ZERO-FLOAT, 100% PURE-INT (S = 2^40) fixed-point interval-arithmetic verifier & exporter
for the three Cosine-SOS certificates:
  - C1 (s=3, M=1): kappa = 91/100     (1/kappa = 100/91     < 1.0990)
  - C2 (s=3, M=6): kappa = 2297/2500  (1/kappa = 2500/2297  < 1.0884)
  - C3 (s=2, M=4): kappa = 4327/5000  (1/kappa = 5000/4327  < 1.1556)

Every arithmetic operation in `exp_fixed_int`, `cos_fixed_int`, `h_fixed_lower_bound`,
and `check_leaves` is operation-for-operation identical to the Lean pure-Int
kernel reflection engine (`IntervalArith.lean` + `SecantConcavity.lean`):
  - Scale S = 2^40 = 1099511627776 (no Rat/GCD blow-up).
  - Exact outward rounding per step using integer floor division `a // b` and ceil
    division `-((-a) // b)` for positive denominator `b > 0`.
  - exp(p/q): halve p/q -> p/(2^k q) until 4*|p| <= q; 10-step pure-Int Taylor loop
    enclosing each term [tlo, thi] and partial sum [slo, shi], plus remainder
    cdiv(2 * max(|tlo|, |thi|) * |p|, qs * 11), then k outward-rounded squarings.
  - cos(p/q): halve |p|/q -> |p|/(2^k q) <= 1/4; pure-Int magnitude enclosures
    a1..a6 for alternating degree-10 lower / degree-12 upper sums clamped to [-S, S],
    then k outward-rounded doublings c |-> 2 c^2 - 1.
"""
import json
from fractions import Fraction
from pathlib import Path

SCALE_BITS = 40
S = 1 << SCALE_BITS  # 2^40 = 1099511627776


def fdiv(a: int, b: int) -> int:
    assert b > 0
    return a // b


def cdiv(a: int, b: int) -> int:
    assert b > 0
    return -((-a) // b)


def mul_rat_int(alo: int, ahi: int, p: int, q: int) -> tuple[int, int]:
    assert q > 0
    if p >= 0:
        return fdiv(alo * p, q), cdiv(ahi * p, q)
    else:
        return fdiv(ahi * p, q), cdiv(alo * p, q)


def halve_steps(p: int, q: int) -> tuple[int, int]:
    assert q > 0
    k = 0
    qs = q
    pa = abs(p)
    while 4 * pa > qs:
        qs *= 2
        k += 1
    return k, qs


def exp_fixed_int(p: int, q: int) -> tuple[int, int]:
    k, qs = halve_steps(p, q)
    tlo, thi = S, S
    slo, shi = S, S
    for deg in range(1, 11):
        tlo, thi = mul_rat_int(tlo, thi, p, qs * deg)
        slo += tlo
        shi += thi
    tmax = max(abs(tlo), abs(thi))
    rem = cdiv(2 * tmax * abs(p), qs * 11)
    lo, hi = slo - rem, shi + rem
    assert 0 < lo <= hi
    for _ in range(k):
        lo, hi = fdiv(lo * lo, S), cdiv(hi * hi, S)
    return lo, hi


def cos_double_int(lo: int, hi: int) -> tuple[int, int]:
    if lo >= 0:
        nlo = fdiv(2 * lo * lo, S) - S
        nhi = cdiv(2 * hi * hi, S) - S
    elif hi <= 0:
        nlo = fdiv(2 * hi * hi, S) - S
        nhi = cdiv(2 * lo * lo, S) - S
    else:
        nlo = -S
        m = -lo if -lo >= hi else hi
        nhi = cdiv(2 * m * m, S) - S
    return max(-S, nlo), min(S, nhi)


def cos_fixed_int(p: int, q: int) -> tuple[int, int]:
    pa = abs(p)
    k, qs = halve_steps(pa, q)
    y2n = pa * pa
    y2d = qs * qs
    a1l, a1h = mul_rat_int(S, S, y2n, y2d * 2)
    a2l, a2h = mul_rat_int(a1l, a1h, y2n, y2d * 12)
    a3l, a3h = mul_rat_int(a2l, a2h, y2n, y2d * 30)
    a4l, a4h = mul_rat_int(a3l, a3h, y2n, y2d * 56)
    a5l, a5h = mul_rat_int(a4l, a4h, y2n, y2d * 90)
    _, a6h = mul_rat_int(a5l, a5h, y2n, y2d * 132)
    lo = max(-S, S - a1h + a2l - a3h + a4l - a5h)
    hi = min(S, S - a1l + a2h - a3l + a4h - a5l + a6h)
    assert lo <= hi
    for _ in range(k):
        lo, hi = cos_double_int(lo, hi)
    return lo, hi


def h_fixed_lower_bound(b_exp: int, kappa: Fraction, terms: list[tuple[Fraction, Fraction]], u: Fraction) -> int:
    un, ud = u.numerator, u.denominator
    ep_lo, _ = exp_fixed_int(un, ud)
    _, en_hi = exp_fixed_int(-un, ud)
    eb_lo, _ = exp_fixed_int(-b_exp * un, ud)
    kn, kd = kappa.numerator, kappa.denominator
    acc = fdiv((kd - kn) * ep_lo, 2 * kd) - cdiv(kn * en_hi, 2 * kd) + fdiv(eb_lo, 2)
    for c, w in terms:
        _, cos_hi = cos_fixed_int(w.numerator * un, w.denominator * ud)
        acc -= cdiv(c.numerator * cos_hi, c.denominator)
    return acc


def build_and_verify_cert(name: str, b_exp: int, kappa: Fraction, terms: list[tuple[Fraction, Fraction]], M2_int: int):
    # 1. Exact rational check of curvature bound M2_int on [0, 3] using e^3 < 21
    m2_rhs = Fraction(1 - kappa, 2) * 21 + Fraction(b_exp * b_exp, 2) + sum(c * w * w for c, w in terms)
    assert m2_rhs <= M2_int, f"M2 check failed: {m2_rhs} > {M2_int}"

    # 2. Exact rational check of analytic tail bound for u >= 3 using e^3 > 20
    c_sum = sum(c for c, _ in terms)
    tail_lb = Fraction(1 - kappa, 2) * 20 - Fraction(kappa, 40) - c_sum
    assert tail_lb > 0, f"Tail check failed: {tail_lb} <= 0"

    # 3. Build adaptive dyadic ordered partition of [0, 3] from unit roots [0,1], [1,2], [2,3]
    cache: dict[Fraction, int] = {}

    def get_lb(u: Fraction) -> int:
        if u not in cache:
            cache[u] = h_fixed_lower_bound(b_exp, kappa, terms, u)
        return cache[u]

    leaves: list[tuple[Fraction, Fraction, int]] = []

    def subdivide(lo: Fraction, hi: Fraction, depth: int = 0):
        num = hi.numerator * lo.denominator - lo.numerator * hi.denominator
        den = lo.denominator * hi.denominator
        pen = cdiv(S * M2_int * num * num, 8 * den * den)
        margin = min(get_lb(lo), get_lb(hi)) - pen
        if margin >= 0:
            leaves.append((lo, hi, margin))
            return
        assert depth < 12, f"Depth exceeded on [{lo}, {hi}]"
        mid = (lo + hi) / 2
        subdivide(lo, mid, depth + 1)
        subdivide(mid, hi, depth + 1)

    for root in (0, 1, 2):
        subdivide(Fraction(root), Fraction(root + 1))

    assert leaves[0][0] == Fraction(0)
    assert leaves[-1][1] == Fraction(3)
    for i in range(len(leaves) - 1):
        assert leaves[i][1] == leaves[i + 1][0]

    breakpoints = [leaves[0][0]] + [hi for _, hi, _ in leaves]
    min_margin_int = min(m for _, _, m in leaves)
    max_denom = max(u.denominator for u in breakpoints)

    print(f"=== {name} (100% PURE-INT S=2^{SCALE_BITS} IDENTICAL TO LEAN) ===")
    print(f"  kappa = {kappa}, 1/kappa = {1 / kappa}")
    print(f"  Curvature M2 check (e^3 < 21): {m2_rhs} <= {M2_int} [EXACT PASS]")
    print(f"  Tail check (u >= 3, e^3 > 20): tail_lb = {tail_lb} > 0 [EXACT PASS]")
    print(f"  Leaves = {len(leaves)}, unique nodes = {len(breakpoints)}, max_denom = {max_denom}")
    print(f"  Min integer margin = {min_margin_int} / 2^{SCALE_BITS}")

    return {
        "name": name,
        "b_exp": b_exp,
        "kappa": [kappa.numerator, kappa.denominator],
        "M2": M2_int,
        "terms": [[c.numerator, c.denominator, w.numerator, w.denominator] for c, w in terms],
        "nodes": [[u.numerator, u.denominator] for u in breakpoints],
        "n_leaves": len(leaves),
        "min_margin_scaled": min_margin_int,
    }


if __name__ == "__main__":
    certs = [
        build_and_verify_cert(
            "C1_s3_m1", 2, Fraction(91, 100),
            [(Fraction(27, 1000), Fraction(111, 20))],
            4,
        ),
        build_and_verify_cert(
            "C2_s3_m6", 2, Fraction(2297, 2500),
            [
                (Fraction(367, 10000), Fraction(131, 25)),
                (Fraction(3, 250), Fraction(193, 20)),
                (Fraction(1, 625), Fraction(269, 20)),
                (Fraction(9, 2500), Fraction(731, 50)),
                (Fraction(21, 10000), Fraction(97, 5)),
                (Fraction(1, 1000), Fraction(2373, 100)),
            ],
            8,
        ),
        build_and_verify_cert(
            "C3_s2_m4", 3, Fraction(4327, 5000),
            [
                (Fraction(127, 2500), Fraction(153, 25)),
                (Fraction(81, 5000), Fraction(278, 25)),
                (Fraction(51, 10000), Fraction(414, 25)),
                (Fraction(13, 10000), Fraction(553, 25)),
            ],
            12,
        ),
    ]
    out_path = Path(__file__).resolve().parent / "certs_fixed40.json"
    out_path.write_text(json.dumps(certs, indent=2) + "\n", encoding="utf-8")
    print(f"\nExported exact pure-Int certificates to {out_path}")
