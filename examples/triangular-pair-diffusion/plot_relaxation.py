"""Plot the computed pair fractions and their initial-condition difference."""
import json
from io import StringIO
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def main():
    out = Path(__file__).resolve().parent
    data = np.genfromtxt(out/"trajectories.csv", delimiter=",", names=True)
    data = data[data["tau"] <= 1.5]
    if np.any(data["gap_over_initial"] <= 0):
        raise ValueError("The relative gap must be strictly positive on the logarithmic axis.")
    results = json.loads((out/"results.json").read_text(encoding="utf-8"))
    plt.rcParams.update({"font.family":"sans-serif", "font.sans-serif":["Arial","DejaVu Sans"],
                         "font.size":8, "axes.labelsize":8.5, "axes.spines.right":False,
                         "axes.spines.top":False, "axes.linewidth":0.7, "legend.frameon":False,
                         "legend.fontsize":7, "svg.fonttype":"none",
                         "svg.hashsalt":"FormalChem-triangular-pair-diffusion"})
    fig, (ax,bx) = plt.subplots(1, 2, figsize=(7.15,3.18))
    fig.subplots_adjust(left=.105, right=.977, top=.75, bottom=.19, wspace=.37)
    t = data["tau"]
    a, b = "#126579", "#a44720"
    ax.plot(t, data["p_HH_isolated"], color=a, lw=1.7, label="One sublattice", zorder=3)
    ax.plot(t, data["p_HH_rows"], color=b, lw=1.7, label="Two adjacent rows", zorder=3)
    ax.axhline(11/105, color="#444444", lw=1.0, ls=(0,(5,2)), label="Fixed H   11/105")
    ax.axhline(1/9, color="#777777", lw=1.0, ls=(0,(1,2)), label="Independent   1/9")
    ax.set_ylim(-.004,.235)
    ax.set_ylabel("H–H fraction of nearest-neighbour bonds")
    ax.set_yticks([0,.05,.10,.15,.20])
    bx.plot(t, data["gap_over_initial"], color="#3d4650", lw=1.8, label="Exact evolution")
    bx.plot(t, np.sqrt(29/162)/(2/9)*np.exp(-4.5*t), color="#735886", lw=1.4,
            ls=(0,(5,2)), label="Energy upper bound")
    for point in results["certified_crossings"]:
        den = int(point["initial_fraction"].split("/")[1])
        x = (float(point["lower"])+float(point["upper"]))/2
        bx.plot(x,1/den, marker="o",ms=3.4, mec="#3d4650",mfc="white", mew=1.0, zorder=5)
    bx.set_yscale("log")
    bx.set_ylim(5e-4,2.6)
    bx.set_yticks([.001,.01,.1,1],["0.1%","1%","10%","100%"])
    bx.minorticks_off()
    bx.set_ylabel("Remaining fraction of the initial gap")
    for label, axes in zip("ab",(ax,bx)):
        axes.set_xlim(0,1.5)
        axes.set_xticks([0,.25,.5,.75,1,1.25,1.5])
        axes.set_xlabel("Dimensionless time, κt")
        axes.tick_params(length=3, pad=3)
        axes.text(-.14,1.18,label,transform=axes.transAxes,ha="center",va="bottom",
                  fontsize=10, fontweight="bold")
    ax.legend(loc="lower left",bbox_to_anchor=(-.02,1.035),ncol=2, columnspacing=.9,
              handlelength=2.5, borderaxespad=0, handletextpad=.6)
    bx.legend(loc="lower left",bbox_to_anchor=(-.02,1.035),ncol=1,
              handlelength=2.5, borderaxespad=0, handletextpad=.6)
    svg = StringIO()
    fig.savefig(svg, format="svg", metadata={"Date": None})
    lines = (line.rstrip() for line in svg.getvalue().splitlines())
    (out / "pair-relaxation.svg").write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    plt.close(fig)


if __name__ == "__main__":
    main()
