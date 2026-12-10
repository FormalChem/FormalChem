# Which HER parameters can a steady polarization curve distinguish?

In the single-site Volmer–Heyrovsky–Tafel model, two distinct, thermodynamically consistent parameter sets produce the same steady total current at **every** potential. At the same potential they can predict different H coverages and even opposite signs for the net Tafel flux. The example below shows the absolute coverage precision needed to distinguish the two predictions. [Lean proof](../../Papers/ElectrocatalysisHER_OER/Identifiability.lean)

## Why the curves coincide

The model fixes the activities and uses one class of adsorption sites with Langmuir mass-action rates and Butler–Volmer potential dependence. All six rate constants are positive. The transfer coefficients lie in $[0,1]$. The independent variable is the dimensionless cathodic drive $u=-F\eta/(RT)$. The current convention is reduction-positive, with the one-electron Faraday factor divided out. For hydrogen coverage $h$ the balance and measured steady current are

$$\dot h=J_{\rm V}-J_{\rm H}-2J_{\rm T}, \qquad I_{\rm ss}=J_{\rm V}+J_{\rm H}\quad\text{at }\dot h=0.$$

Exchange the complete Volmer and Heyrovsky parameter triples (forward prefactor, reverse prefactor and transfer coefficient), and interchange the two Tafel rate constants. At complementary coverage $1-h$ the flux triple becomes $(J_{\rm H},J_{\rm V},-J_{\rm T})$. Thus each steady state maps to the unique steady state of the exchanged model, with equal current. Applying the exchange twice recovers the original parameters. The exchange preserves the repository's equilibrium constraints $K_{\rm V}K_{\rm T}=K_{\rm H}$ and $K_{\rm V}K_{\rm H}=1$, where each $K$ is its zero-drive forward-to-reverse rate ratio. [Model definitions](../../Papers/ElectrocatalysisHER_OER/Defs.lean) · [Steady-state uniqueness](../../Papers/ElectrocatalysisHER_OER/HER.lean)

The two-set ambiguity was described by Gennero de Chialvo and Chialvo. Bao et al. give the exchange after Eq. (14). The formalization supplies the symmetry for the repository's model and an explicit thermodynamically consistent counterexample to global identifiability. A complete classification of parameters compatible with a curve would require a converse. [Gennero de Chialvo and Chialvo (2000)](https://doi.org/10.1149/1.1393407) · [Bao et al. (2021)](https://doi.org/10.1002/celc.202001436)

## A measurement that distinguishes the two parameter sets

Take zero-drive forward and reverse Volmer prefactors both equal to 4, both Heyrovsky prefactors equal to 1, both Tafel rates equal to 1, and both transfer coefficients equal to $1/2$. The formal witness uses the same potential scale $f=1$ for both sets. The mirror interchanges the Volmer and Heyrovsky prefactors. At $u=\log 4$ the forward electrochemical rates double and the reverse rates halve.

| Parameters | Steady H coverage (ML) | Steady current $I_{\rm ss}$ | Signed Tafel flux $J_{\rm T}$ |
|---|---:|---:|---:|
| Original | $7/11$ | $30/11$ | $+3/11$ |
| Mirror | $4/11$ | $30/11$ | $-3/11$ |

An absolute H-coverage measurement with error bounded by $\varepsilon<3/22$ ML can match at most one of these two predictions. The threshold is sharp for this pair at this drive. At $\varepsilon=3/22$ ML the reading $1/2$ ML is compatible with both. For any mirror pair the corresponding disjointness criterion at a chosen drive is $2\varepsilon<|2h-1|$. A coverage of $h=1/2$ gives identical predictions at that drive.

## Reproduce the example

From the repository root, run the following commands. The Python example uses only the standard library. It solves the steady balance with rational arithmetic and checks seven drive values. The Lean theorem `vht_mirror_steadyCurrent` proves equality for every real drive. [Exact arithmetic example](witness.py)

~~~sh
python3 examples/her-polarization-identifiability/witness.py
lake build Papers.ElectrocatalysisHER_OER.Identifiability
~~~
