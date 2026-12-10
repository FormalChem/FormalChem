"""Recompute the 6-by-6 finite-diffusion study. Python 3, NumPy and SciPy."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, exp, log, sqrt
from pathlib import Path
import csv
import json

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import expm_multiply
from scipy.optimize import brentq


OUT = Path(__file__).resolve().parent
DIRECTIONS = ((1, 0), (0, 1), (1, -1))
P = (1, 46, 748, 5008, 11200)  # det(sI - Q) on the cyclic subspace of the difference
NUM = (2, 74, 892, 3520)        # numerator of 9 times the scalar Laplace transform
GRID = 10**24


def bonds(side):
    edges = set()
    for i, j in product(range(side), repeat=2):
        for di, dj in DIRECTIONS:
            k = ((i + di) % side) * side + (j + dj) % side
            edges.add(tuple(sorted((i * side + j, k))))
    assert len(edges) == 3 * side**2
    return sorted(edges)


def exchange_matrix(side, particles):
    cells = list(combinations(range(side**2), particles))
    masks = [sum(1 << i for i in cell) for cell in cells]
    index = {mask: i for i, mask in enumerate(masks)}
    edges = [(1 << i, 1 << j) for i, j in bonds(side)]
    row, col, value = [], [], []
    for n, x in enumerate(masks):
        jump_count = 0
        for a, b in edges:
            if bool(x & a) != bool(x & b):
                row.append(n)
                col.append(index[x ^ a ^ b])
                value.append(1)
                jump_count += 1
        row.append(n)
        col.append(n)
        value.append(-jump_count)
    mat = csr_matrix((value, (row, col)), shape=(len(cells), len(cells)), dtype=np.int64)
    assert (mat != mat.T).nnz == 0 and np.all(mat.sum(axis=1) == 0)
    return cells, masks, mat


def shell_model():
    def orbit(i, j):
        values = set()
        for _ in range(6):
            values.update(((i, j), (j, i)))
            i, j = -j % 6, (i+j) % 6
        return tuple(sorted(values))

    positions = set(product(range(6), repeat=2)) - {(0, 0)}
    shells = sorted({orbit(*p) for p in positions})
    tag = {p: i for i, group in enumerate(shells) for p in group}
    q = np.zeros((6, 6), dtype=np.int64)
    directions = DIRECTIONS + tuple((-i, -j) for i, j in DIRECTIONS)
    for shell, group in enumerate(shells):
        rows = []
        for i, j in group:
            row = np.zeros(6, dtype=np.int64)
            for u, v in directions:
                target = ((i + u) % 6, (j + v) % 6)
                if target != (0, 0):
                    row[tag[target]] += 2
                    row[shell] -= 2
            rows.append(row)
        assert all(np.array_equal(rows[0], r) for r in rows)
        q[shell] = rows[0]
    w = np.array(list(map(len, shells)))
    assert np.array_equal(w[:, None] * q, (w[:, None] * q).T)
    return q, tag, w, [o[0] for o in shells]


def two_independent_checks(q, tag, w, times):
    cells, _, full = exchange_matrix(6, 2)
    design = np.zeros((len(cells), len(w)), dtype=np.int64)
    isolated = {6*i+j for i, j in product(range(6), repeat=2) if (i-j) % 3 == 0}
    rows = set(range(12))
    occ = np.array([[int(a in s and b in s) for s in (isolated, rows)] for a, b in cells])
    for pos, (a, b) in enumerate(cells):
        ij = ((b//6-a//6) % 6, (b%6-a%6) % 6)
        design[pos, tag[ij]] = 1
    counts = design.sum(axis=0)
    assert np.array_equal(counts, 18*w)
    assert np.array_equal(full @ design, design @ q)  # all 630 pairs, exact integers
    numerators = design.T @ occ
    profiles = [[F(int(z), int(n)) for z, n in zip(col, counts)] for col in numerators.T]
    initial = np.asarray(profiles, dtype=float).T
    args = dict(start=float(times[0]), stop=float(times[-1]), num=len(times))
    reduced = expm_multiply(q, initial, **args)
    full_trajectory = expm_multiply(full, occ, **args)
    projected = (design.T @ full_trajectory) / counts[:, None]
    error = np.max(np.abs(projected - reduced))
    assert error < 2e-13

    # Direct three-particle configuration evolution and the two-particle dual on 3×3.
    _, configs, micro = exchange_matrix(3, 3)
    _, pair_masks, two = exchange_matrix(3, 2)
    dual = np.array([[int((m & pair) == pair) for pair in pair_masks] for m in configs])
    assert np.array_equal(micro @ dual, dual @ two.toarray())
    return profiles, reduced[:, 0, :], float(error), list(micro.shape)


def poly(c, x):
    y = 0
    for a in c:
        y = y*x + a
    return y


def interval_product(a, b):
    corners = [u*v for u in a for v in b]
    return min(corners), max(corners)


def poly_interval(coefficients, interval):
    result = (F(0), F(0))
    for a in coefficients:
        low, high = interval_product(result, interval)
        result = low+a, high+a
    return result


def root_interval(a, b):
    f = lambda x: poly(P, -x)
    a, b = F(a), F(b)
    assert f(a)*f(b) < 0
    for _ in range(70):
        middle = (a+b)/2
        if f(a)*f(middle) < 0:
            b = middle
        else:
            a = middle
    return a, b


def residues(roots):
    deriv = tuple((4-i)*a for i, a in enumerate(P[:-1]))
    weights = []
    for low, high in roots:
        s = -high, -low
        n, d = poly_interval(NUM, s), poly_interval(deriv, s)
        assert d[0]*d[1] > 0
        weight = interval_product(n, (1/(9*d[1]), 1/(9*d[0])))
        assert weight[0] > 0
        weights.append(weight)
    return weights


def outward(a, b):
    return F((a*GRID).__floor__(), GRID), F((b*GRID).__ceil__(), GRID)


def exp_lower_upper(x):
    """Outward rational bounds for exp(-x), using the alternating series then squaring."""
    assert x >= 0
    halvings = 0
    while x > F(1, 2):
        x /= 2
        halvings += 1
    term = val = F(1)
    for n in range(1, 22):
        term *= -x/n
        val += term
    a, b = outward(val, val-term)  # odd and preceding even partial sums
    for _ in range(halvings):
        a, b = outward(a*a, b*b)
    return a, b


def poisson_check(q, d):
    """Bound the discrepancy directly from the stochastic matrix I + Q/12."""
    u = [[F(a,12) + int(i == j) for j,a in enumerate(row)] for i,row in enumerate(q)]
    assert all(min(row) >= 0 and sum(row) == 1 for row in u)
    cap = max(map(abs,d))
    vector, observations = d, [d[0]]
    for _ in range(96):
        vector = [sum(a*b for a,b in zip(row,vector)) for row in u]
        observations.append(vector[0])

    def enclosure(t):
        x = 12*t
        term = F(1)
        partial = observations[0]
        for n, observation in enumerate(observations[1:], 1):
            term *= x/n
            partial += term*observation
        # The tail starts at n=97. All later coefficient ratios are at most x/98.
        assert x < 98
        tail = cap * (term*x/97) / (1-x/98)
        return interval_product((partial-tail,partial+tail),exp_lower_upper(x))
    return enclosure


def exact_crossings(q, profiles):
    q = q.tolist()
    d = [b-a for a,b in zip(*profiles)]
    powers = [d]
    for _ in range(4):
        powers.append([sum(a*b for a,b in zip(row, powers[-1])) for row in q])
    # Annihilation of the entire initial difference vector, not just its first four moments.
    assert all(sum(c*power[i] for c,power in zip(reversed(P),powers)) == 0 for i in range(6))
    moments = [v[0] for v in powers]
    assert [9*sum(P[k]*moments[i-k] for k in range(i+1)) for i in range(4)] == list(NUM)
    roots = [root_interval(a,b) for a,b in [(4,5),(10,11),(13,14),(17,18)]]
    amps = residues(roots)

    def bound(t):
        lower = sum(a*exp_lower_upper(hi*t)[0] for (_,hi),(a,_) in zip(roots,amps))
        upper = sum(b*exp_lower_upper(lo*t)[1] for (lo,_),(_,b) in zip(roots,amps))
        return lower, upper

    rates = [float((a+b)/2) for a,b in roots]
    weights = [float((a+b)/2) for a,b in amps]
    independent_enclosure = poisson_check(q,d)
    result = []
    for f in (F(1,10), F(1,20), F(1,100), F(1,1000)):
        target = F(2,9)*f
        estimate = brentq(lambda t: sum(w*exp(-a*t) for a,w in zip(rates,weights))-float(target), 0, 3)
        low = F(int(estimate*10**6), 10**6)
        high = low + F(1, 10**6)
        margin_at_low = bound(low)[0] - target
        margin_at_high = target - bound(high)[1]
        assert margin_at_low > 0 and margin_at_high > 0
        assert independent_enclosure(low)[0] > target > independent_enclosure(high)[1]
        result.append(dict(initial_fraction=str(f), lower=f"{float(low):.6f}", upper=f"{float(high):.6f}",
                           left_margin_lower=float(margin_at_low), right_margin_lower=float(margin_at_high)))
    return result, rates, weights


def main():
    q, tags, w, representatives = shell_model()
    times = np.linspace(0, 2, 401)
    profiles, trajectories, error, small = two_independent_checks(q, tags, w, times)
    threshold, rates, weights = exact_crossings(q, profiles)
    eq = F(12*11, 36*35)
    assert all(sum(F(int(n))*p for n,p in zip(w, start))/35 == eq for start in profiles)
    delta = [b-a for a,b in zip(*profiles)]
    assert sum(int(weight)*x*x for weight,x in zip(w,delta)) == F(29,27)
    derivative = [sum(int(q[0,i])*p[i] for i in range(6)) for p in profiles]
    assert derivative == [F(4,3),F(-2,3)]
    with (OUT/"trajectories.csv").open("w", newline="", encoding="utf-8") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(["tau", "p_HH_isolated", "p_HH_rows", "gap", "gap_over_initial"])
        for s,(a,b) in zip(times,trajectories):
            writer.writerow([f"{s:.6f}",f"{a:.15f}",f"{b:.15f}",f"{b-a:.15f}",f"{(b-a)*4.5:.15f}"])
    summary = dict(model="unbiased symmetric nearest-neighbour exclusion; one clock per unordered bond",
              sites=36, hydrogens=12, bonds=108, configurations=comb(36,12), dual_pairs=630,
              shell_representatives=representatives, shell_sizes=w.tolist(), generator=q.tolist(),
              initial_profiles=[[str(x) for x in v] for v in profiles], initial_derivatives=list(map(str,derivative)),
              canonical=str(eq), independent=str(F(1,9)), canonical_minus_independent=str(eq-F(1,9)),
              denominator_descending=list(P), nine_times_numerator_descending=list(NUM),
              decay_rates_approx=rates, residues_approx=weights, certified_crossings=threshold,
              dual_vs_shell_max_abs_error=error, compared_grid_points=len(times),
              small_cell_micro_generator=small, small_cell_dual_intertwining="exact integer equality",
              independent_threshold_certificate="97-term Poisson uniformization and rational tail bounds",
              sufficient_tau_for_1pct_from_energy=log(sqrt(29/162)/(2/900))/4.5)
    (OUT/"results.json").write_text(json.dumps(summary,indent=2)+"\n", encoding="utf-8", newline="\n")
    print(json.dumps({k:summary[k] for k in ("certified_crossings","dual_vs_shell_max_abs_error",
         "decay_rates_approx","residues_approx","sufficient_tau_for_1pct_from_energy")},indent=2))


if __name__ == "__main__":
    main()
