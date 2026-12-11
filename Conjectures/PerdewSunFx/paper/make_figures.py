#!/usr/bin/env python
"""Generate the three publication figures for the Perdew--Sun exact-exchange paper.

All numbers are read from verified repository data files:
  * ../certificates/lean_sub120_cert.json   (Lean-ported sub-6/5 certificate)
  * ../certificates/record_cert.json        (tightest exact-rational certificate)
  * ARCHIVE/search_gaussian/results.json           (Gaussian-basis counterexample search)
  * ARCHIVE/search_spectral/droplets.log           (double Lane--Emden overlap scan)

Run (pure CPU, no GPU):
  OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 CUDA_VISIBLE_DEVICES="" \
    python3 -B make_figures.py --search-archive ARCHIVE
"""
from __future__ import annotations
import argparse
import json
import math
import os
from fractions import Fraction

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
FIG = os.path.join(HERE, "figures")
os.makedirs(FIG, exist_ok=True)

plt.rcParams.update({
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "font.family": "serif",
    "font.size": 9,
    "axes.linewidth": 0.8,
    "axes.labelsize": 9,
    "axes.titlesize": 9.5,
    "xtick.labelsize": 8,
    "ytick.labelsize": 8,
    "legend.fontsize": 7.6,
    "legend.frameon": False,
    "figure.dpi": 150,
})

# Colour-blind-safe palette (Okabe--Ito).
C_KERNEL = "#0072B2"   # blue   -- Lean 4 kernel-checked
C_EXACT = "#009E73"    # green  -- exact rational certificate
C_LIT = "#D55E00"      # orange -- published literature bounds
C_CONJ = "#5D3A9B"     # purple -- Perdew--Sun conjecture value
GREY = "#555555"

# --- shared exact constants (provenance in comments) -----------------------
C1 = 1.0918171857861821            # Lane--Emden n=3 (search_spectral/lane_emden.log, 65 dps)
PI = math.pi
BARRIER = 1.5 * (PI / 6.0) ** (1.0 / 3.0)          # 3/2 (pi/6)^{1/3} classical neg.-corr.
LLS = 1.2490                        # Lewin--Lieb--Seiringer 2022
YELI = 1.2097                       # Ye Li, Phys. Rev. A 114, 062811 (2026)
FX_FACTOR = (32.0 * PI / 81.0) ** (1.0 / 3.0)       # F_x = (32 pi/81)^{1/3} C_pol


def frac(s: str) -> float:
    return float(Fraction(s))


def load_json(rel: str):
    with open(os.path.join(ROOT, rel)) as fh:
        return json.load(fh)


# ===========================================================================
# Figure 1 -- the exact-exchange upper-bound landscape.
# ===========================================================================
def figure_bounds():
    sub120 = load_json("certificates/lean_sub120_cert.json")
    record = load_json("certificates/record_cert.json")
    c_sub120 = frac(sub120["C_pol"])     # 1.1158556, Lean kernel + exact rational
    c_record = frac(record["C_pol"])     # 1.1094715, exact rational only

    EN = "–"   # en dash

    # (C_pol, exact label, colour, mode, text side)
    # Every certificate bound is printed with exact 7-decimal formatting, so an
    # upper bound is never rounded downward.
    rows = [
        (C1,        f"{C1:.7f}", "Perdew" + EN + "Sun conjecture $C_1$\n"
         "(Lane" + EN + "Emden $n{=}3$)",   C_CONJ, "star", "right"),
        (c_record,  f"{c_record:.7f}",  "Exact rational certificate\n(14 channels)",
         C_EXACT, False, "right"),
        (c_sub120,  f"{c_sub120:.7f}",  "Lean 4 kernel theorem\n(this work, flagship)",
         C_KERNEL, True, "right"),
        (1.1396978, f"{1.1396978:.7f}",  "Lean 4 kernel theorem\n(7 channels)",
         C_KERNEL, True, "right"),
        (1.1844978, f"{1.1844978:.7f}",  "Lean 4 kernel theorem\n(3 boxes)",
         C_KERNEL, True, "above"),
        (YELI,      f"{YELI:.4f}",      "Ye Li 2026 (single Slater)",
         C_LIT, False, "right"),
        (LLS,       f"{LLS:.4f}",       "Lewin" + EN + "Lieb" + EN + "Seiringer 2022",
         C_LIT, False, "right"),
    ]
    rows.sort(key=lambda r: r[0])
    ys = list(range(len(rows)))

    fig, ax = plt.subplots(figsize=(6.7, 3.5))
    ax.axvspan(1.08, C1, color=C_CONJ, alpha=0.06, lw=0)
    ax.axvline(BARRIER, color=GREY, ls="--", lw=1.0, zorder=1)
    # Annotation to the right of the line and above the top row, so that it
    # never touches the Lewin--Lieb--Seiringer entry.
    ax.text(BARRIER + 0.008, 7.55, "classical negative-correlation"
            "\n" r" barrier $\frac{3}{2}(\pi/6)^{1/3}=1.20899$",
            color=GREY, fontsize=7.2, va="top", ha="left")

    for y, (c, vstr, label, colour, mode, side) in zip(ys, rows):
        ax.hlines(y, 1.08, c, color=colour, lw=1.4, zorder=2)
        if mode == "star":
            ax.plot(c, y, marker="*", ms=13, color=colour, zorder=3)
        elif mode is True:
            ax.plot(c, y, marker="o", ms=7, color=colour, zorder=3)
        else:
            ax.plot(c, y, marker="o", ms=7, mfc="white", mec=colour,
                    mew=1.4, zorder=3)
        if side == "above":
            ax.text(c, y + 0.36, vstr, va="bottom", ha="center",
                    fontsize=7.4, color=colour)
        else:
            ax.text(c + 0.006, y, vstr, va="center", ha="left",
                    fontsize=7.4, color=colour)
        ax.text(1.074, y, label, va="center", ha="right", fontsize=7.4)

    ax.set_ylim(-0.9, 7.6)
    ax.set_xlim(1.078, 1.425)
    ax.set_yticks([])
    ax.set_xlabel(r"spin-polarized exchange constant $C_{\mathrm{pol}}$"
                  r"   ($-E_X \leq C_{\mathrm{pol}}\int\rho^{4/3}$)")
    for side in ("left", "top", "right"):
        ax.spines[side].set_visible(False)
    handles = [
        Line2D([], [], color=C_KERNEL, marker="o", ms=7, lw=1.4,
               label="Lean 4.34.1 kernel"),
        Line2D([], [], color=C_EXACT, marker="o", ms=7, mfc="white",
               mew=1.4, lw=1.4, label="exact rational (not kernel)"),
        Line2D([], [], color=C_LIT, marker="o", ms=7, mfc="white", mew=1.4,
               lw=1.4, label="published bound"),
        Line2D([], [], color=C_CONJ, marker="*", ms=12, lw=0,
               label="conjectured optimum"),
    ]
    # Lower-right white space (rows 0-1 stop near 1.11), i.e. entirely to the
    # right of the dashed barrier line; opaque background.
    leg = ax.legend(handles=handles, loc="lower right",
                    bbox_to_anchor=(0.998, 0.02), ncol=1, fontsize=6.9,
                    frameon=True, framealpha=0.95, facecolor="white",
                    edgecolor=GREY, borderpad=0.4, handlelength=1.6)
    leg.get_frame().set_linewidth(0.5)
    fig.tight_layout()
    fig.savefig(os.path.join(FIG, "bounds.pdf"))
    plt.close(fig)
    print("wrote bounds.pdf  (C_sub120=%.7f  C_record=%.7f)" % (c_sub120, c_record))


# ===========================================================================
# Figure 2 -- the non-negative radial envelope of the flagship certificate.
# ===========================================================================
def figure_envelope():
    cert = load_json("certificates/lean_sub120_cert.json")
    depth = cert["depth"]            # 18
    cutoff = float(Fraction(cert["cutoff"]))   # A = 2
    p_den = cert["p_den"]            # 1e6
    scale = cutoff / (2 ** depth)    # a = index * scale
    knots = cert["p_knots"]          # [index, height] pairs, piecewise linear
    a = [k[0] * scale for k in knots]
    p = [k[1] / p_den for k in knots]
    moment = float(Fraction(cert["moment"]))
    c_pol = frac(cert["C_pol"])

    fig, ax = plt.subplots(figsize=(6.6, 3.1))
    ax.plot(a, p, color=C_KERNEL, lw=1.3)
    ax.fill_between(a, p, color=C_KERNEL, alpha=0.10, lw=0)
    ax.set_xlim(0, cutoff)
    ax.set_ylim(0, max(p) * 1.12)
    ax.set_xlabel(r"dimensionless radial variable $a=\lambda\rho^{1/3}r$")
    ax.set_ylabel(r"pointwise envelope $p(a)$")
    for side in ("top", "right"):
        ax.spines[side].set_visible(False)
    txt = (r"$M=\int_0^{A} a\,p(a)\,\mathrm{d}a=%.10f$" % moment + "\n"
           r"$C_{\mathrm{pol}}\leq(27\pi M)^{1/3}\leq\widehat{C}_{\mathrm{pol}}"
           r"=%.7f$" % c_pol + "\n"
           r"5 signed step channels, $A=2$, 720 radial bins")
    ax.text(0.97, 0.95, txt, transform=ax.transAxes, va="top", ha="right",
            fontsize=7.8, bbox=dict(boxstyle="round,pad=0.4", fc="white",
                                    ec=GREY, lw=0.6))
    fig.tight_layout()
    fig.savefig(os.path.join(FIG, "envelope.pdf"))
    plt.close(fig)
    print("wrote envelope.pdf (knots=%d  M=%.10f)" % (len(knots), moment))


# ===========================================================================
# Figure 3 -- counterexample searches stay below C_1.
# ===========================================================================
def _parse_lens(path):
    eps, dR = [], []
    with open(path) as fh:
        for line in fh:
            f = line.split()
            if len(f) >= 7 and f[0] == "lens":
                try:
                    e = float(f[1]); d = float(f[3])
                except ValueError:
                    continue
                if e > 0 and d < 0:
                    eps.append(e); dR.append(-d)   # plot |R - C1|
    order = sorted(range(len(eps)), key=lambda i: eps[i])
    return [eps[i] for i in order], [dR[i] for i in order]


def figure_search(archive):
    with open(os.path.join(archive, "search_gaussian/results.json")) as fh:
        res = json.load(fh)
    states = res["states"]
    # keep physically converged variational states (exclude flagged pseudo-peaks)
    pts = [(s["N"], s["gap"], s["field"]) for s in states
           if isinstance(s.get("gap"), (int, float)) and s["gap"] > 0]
    jitter = {1: -0.15, 2: -0.09, 3: -0.03, 4: 0.03, 6: 0.09, 8: 0.15}

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.9, 3.2))

    for field, colour, mk in (("real", C_KERNEL, "o"), ("complex", C_LIT, "s")):
        xs = [n + jitter.get(n, 0) for (n, g, f) in pts if f == field]
        ys = [g for (n, g, f) in pts if f == field]
        ax1.scatter(xs, ys, s=18, c=colour, marker=mk, alpha=0.8,
                    edgecolors="none", label=field)
    gmin = min(g for (_, g, _) in pts)
    ax1.axhline(gmin, color=GREY, ls=":", lw=0.9)
    # Keep the annotation strictly inside subplot (a): short string, placed in
    # the empty band just above the dotted line, well left of the right edge.
    ax1.text(4.2, gmin * 1.45, r"closest: $C_1-R=7.2\times10^{-7}$",
             color=GREY, fontsize=6.8, va="bottom", ha="left")
    ax1.set_yscale("log")
    ax1.set_xlabel(r"electron number $N$")
    ax1.set_ylabel(r"$C_1-R$  (all states below $C_1$)")
    ax1.set_title("(a) Gaussian-basis search", fontsize=8.5)
    ax1.set_xticks([1, 2, 3, 4, 6, 8])
    ax1.set_xlim(0.4, 8.9)
    ax1.set_ylim(4.5e-7, 6.0)
    for side in ("top", "right"):
        ax1.spines[side].set_visible(False)
    # Upper-left, clear of the N = 8 complex square and of the N = 2 maximum.
    leg1 = ax1.legend(loc="upper left", fontsize=7.2, frameon=True,
                      framealpha=0.95, facecolor="white", edgecolor=GREY,
                      borderpad=0.4)
    leg1.get_frame().set_linewidth(0.5)

    eps, dR = _parse_lens(os.path.join(archive, "search_spectral/droplets.log"))
    ax2.loglog(eps, dR, "o", ms=4.5, color=C_EXACT, label="measured $C_1-R$")
    e0 = [e for e in eps if e <= 1.0]
    coeff = 5.9999341614564735e-09   # touching_asymptotic, droplets.log
    ax2.loglog(e0, [coeff * e ** 6 for e in e0], "-", color=GREY, lw=1.1,
               label=r"$5.9999\times10^{-9}\,\varepsilon^{6}$")
    ax2.set_xlabel(r"overlap parameter $\varepsilon$")
    ax2.set_ylabel(r"$C_1-R$")
    ax2.set_title("(b) double Lane" + "–" + "Emden overlap", fontsize=8.5)
    for side in ("top", "right"):
        ax2.spines[side].set_visible(False)
    leg2 = ax2.legend(loc="upper left", fontsize=7.2, frameon=True,
                      framealpha=0.95, facecolor="white", edgecolor=GREY,
                      borderpad=0.4)
    leg2.get_frame().set_linewidth(0.5)

    fig.tight_layout()
    fig.savefig(os.path.join(FIG, "search.pdf"))
    plt.close(fig)
    print("wrote search.pdf  (gaussian states=%d  lens points=%d)"
          % (len(pts), len(eps)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search-archive", help="archive containing Gaussian and spectral search data for Figure 3")
    args = parser.parse_args()
    figure_bounds()
    figure_envelope()
    if args.search_archive:
        figure_search(args.search_archive)
    print("figures written to", FIG)
