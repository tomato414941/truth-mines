# Certificates for `maynard-multibody-sieve`

This certificate family discharges the two finite real-analytic inequality hypotheses in `TruthMines.MaynardMultiBodySieve` for the 53-tuple Maynard–Tao variational functional ($k = 53$, indexed as `standardMaynardConstant 52` on `standardSimplex 53`):

1. **`subsimplex-defect-53`** (`Subsimplex52PointwiseCert` in `TruthMines/MaynardMultiBodySieve/Subsimplex53Reduction.lean`):
   - Verifies that the explicit symmetric 29-term 2D rational/polynomial dual profile `subsimplex53DualG` on `standardSimplex 2` is strictly positive everywhere and satisfies the pointwise weighted Cauchy–Schwarz gap
     $$\frac{M(y)}{G(x, y)} + \frac{M(x)}{G(x, y)} \le W_{52, 1}(x, y) - \frac{1}{10000}$$
     for all $(x, y) \in R_2$, where $M$ is the exact closed-form 1D marginal fiber integral `subsimplex53DualM`.
   - Checked independently by `verify_subsimplex53.cpp` (IEEE-754 hardware outward rounding `FE_DOWNWARD`/`FE_UPWARD` with second-order Taylor-jet branch-and-bound over dyadic subtriangles/squares) and `independent_verify53.py` (pure-Python arbitrary-precision integer fixed-point interval branch-and-bound with certified rational series for $\log$).
   - Discharges `standardMaynardConstant 52 <= (53 / 52) * Real.log 53 - 1 / 10000`, strictly improving on Polymath8b Corollary 6.4 at $k = 53$ with zero finite-basis truncation gap.

2. **`multibody-lower-53`** (`MultiBody53EnergyCert` in `TruthMines/MaynardMultiBodySieve/MultiBodyLowerBounds.lean`):
   - Verifies $I_{53}(F) > 0$ and $53 J_0(F) > \frac{39968}{10000} I_{53}(F)$ for the concrete 57-term coordinate-symmetric 4-body rational power-sum trial `multiBody53Trial` ($A = 175$) embedded verbatim in Lean (`multiBody53Terms`).
   - `verify_multibody53.cpp` checks exact `__int128` polynomial equality between the centered representation and the raw `MultiBodyTerm` list, then encloses $I_{53}(F)$ and $J_0(F)$ via Laplace/Bromwich contour integration across two independent vertical contours ($\sigma = 4.6$ and $\sigma = 5.1$) with outward-rounded Taylor-Filon panels, Cauchy analytic-disk quadrature remainder bounds, and exact asymptotic tail bounds, confirming overlapping enclosures ($M_{53} > 3.9968$).
   - `independent_multibody53.py` independently verifies the exact arbitrary-precision integer polynomial expansion and runs an 80-bit pure-integer fixed-point Bromwich Cauchy-disk control at $k = 2$.
