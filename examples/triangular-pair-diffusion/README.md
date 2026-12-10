# How long does a triangular surface remember its initial hydrogen arrangement?

A periodic $6\times6$ triangular lattice has 108 nearest-neighbour bonds. Place 12 H atoms on one colour sublattice and none of those bonds connect two H atoms. Place the same 12 atoms in two adjacent complete rows and 24 bonds connect two H atoms. Both preparations have coverage $\theta=1/3$. This example follows the expected fraction of H–H bonds, $p$, as unbiased diffusion mixes each preparation.

![Expected H–H bond fractions and decay of the gap between the two preparations](pair-relaxation.svg)

## Model and Lean results

Each site is either vacant or occupied by one H. Every undirected nearest-neighbour bond independently exchanges its two occupancies at rate $\kappa>0$. The H inventory stays fixed. A passive Tafel readout assigns forward and reverse rates $k_f$ and $k_r$ per eligible bond. Since the vacancy-pair fraction is $1-2\theta+p$, the expected net flux per bond is $J(p)=k_f p-k_r(1-2\theta+p)$. Converting the dimensionless time $\tau=\kappa t$ to seconds requires a per-bond hopping rate for the surface of interest. Tan et al. give a multi-adsorption-site Pt(111) model for physical context. [Pt(111) study and supporting information](https://doi.org/10.1021/jp405760z)

* For a finite three-colour-compatible triangular cell with $N$ sites and $H$ occupied sites, the minimum number of occupied bonds is $\max(0,3H-N,6H-3N)$. The proof constructs a minimizer for each integer $0\le H\le N$ and derives the net Tafel error from replacing $p$ by $\theta^2$. Kaburagi and Kanamori give the classical nearest-neighbour inequality in Table I, (f1). [Static proof](../../ChemPaperLib/SurfaceAndCatalysis/TriangularPairs.lean) · [Original paper](https://doi.org/10.7567/JJAPS.2S2.145)
* On the $6\times6$ cell, the two-point correlations averaged over the six symmetry classes of site displacements obey a closed linear system. Lean proves that its first coordinate equals the microscopic exchange process's expected nearest-neighbour H–H fraction for every initial Boolean configuration. This specializes the two-particle duality of symmetric exclusion. [Geometry and generator](../../ChemPaperLib/SurfaceAndCatalysis/TriangularPairDiffusion/Geometry.lean) · [Microscopic proof](../../ChemPaperLib/SurfaceAndCatalysis/TriangularPairDiffusion/Exchange.lean) · [Duality background](https://arxiv.org/abs/1907.10583)
* Write $\Delta=p_{\rm rows}-p_{\rm sublattice}$. Lean proves $|\Delta(\tau)|\le\sqrt{29/162}\exp(-9\tau/2)$ for $\tau\ge0$. The flux difference is $(k_f-k_r)\Delta$ and vanishes identically when $k_f=k_r$. From every 12-H configuration the expected H–H fraction converges to $12\cdot11/(36\cdot35)=11/105$. The independent-site value $1/9$ is higher by $2/315$. [Relaxation bound and quartic identity](../../ChemPaperLib/SurfaceAndCatalysis/TriangularPairDiffusion/Relaxation.lean) · [Fixed-inventory theorem](../../ChemPaperLib/SurfaceAndCatalysis/TriangularPairDiffusion/Exchange.lean)

## Computing the crossing times

Initially $\Delta(0)=2/9$. Each row gives a strict enclosure of the first time the gap reaches the indicated fraction of its initial value. For unequal forward and reverse rates the same fractions apply to the magnitude of the flux difference.

| Fraction remaining | Interval for $\tau=\kappa t$ |
|---:|---:|
| 10% | $(0.393809,\,0.393810)$ |
| 5% | $(0.544048,\,0.544049)$ |
| 1% | $(0.897533,\,0.897534)$ |
| 0.1% | $(1.404419,\,1.404420)$ |

Lean verifies the quartic polynomial that annihilates the initial profile difference and the first four scalar moments. The Python calculation isolates its four negative roots and verifies positive exponential weights with rational arithmetic, which gives strict monotonicity. A second calculation checks both endpoints of every interval directly from the generator using 97 terms of a Poisson expansion with a rational tail bound. These decimal enclosures are certified by the Python script. [Endpoint margins and generator](results.json) · [Calculations](relaxation.py)

## Reproduce the example

The published data and figure were generated with NumPy 2.5.4, SciPy 1.18.1 and Matplotlib 3.11.2. From the repository root, in a Python environment with these packages, run

~~~sh
python examples/triangular-pair-diffusion/relaxation.py
python examples/triangular-pair-diffusion/plot_relaxation.py
~~~

The first command regenerates the data. It also compares the six-variable solution against a separately assembled 630-pair generator at 401 times and checks an integer generator identity on all 84 three-particle configurations of a $3\times3$ cell. The second command renders the figure. [Trajectories](trajectories.csv) · [Figure source](plot_relaxation.py)

With the repository's pinned Lean toolchain and PyYAML installed, run its build and axiom audit from the root.

~~~sh
bash scripts/build_all.sh
python3 -B scripts/check_repo.py
~~~
