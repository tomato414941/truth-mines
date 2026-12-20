# Morrey's $2 \times 2$ Quasiconvexity Problem (`TruthMines.MorreyTwoByTwo`)

## Problem Statement and Literature Context

Morrey ([Pacific J. Math. **2** (1952), 25–53](https://doi.org/10.2140/pjm.1952.2.25)) asked whether every finite-valued rank-one convex function $f : \mathbb{R}^{m \times n} \to \mathbb{R}$ is Morrey quasiconvex. While Šverák (1992) constructed a smooth rank-one convex non-quasiconvex integrand for $m \ge 3, n \ge 2$ (and Cassese, [`arXiv:2608.03488v3`](https://arxiv.org/abs/2608.03488), established $m = 2, n \ge 3$ and homogeneous counterexamples above $2 \times 2$, while Gammer, [`arXiv:2610.35216v1`](https://arxiv.org/abs/2610.35216), settled the $3 \times 3$ symmetric relations), the general planar $2 \times 2$ case ($m = n = 2$) remains open (partial subclasses settled include diagonal matrices via Müller 1999, upper-triangular matrices via Harris–Kirchheim–Lin 2018, Dacorogna–Marcellini quartics via Bruno–Pasqualotto [`arXiv:2608.06367`](https://arxiv.org/abs/2608.06367), and the truncated determinant / Burkholder / isotropic homogeneous class via Agazzi et al. [`arXiv:2609.28311v2`](https://arxiv.org/abs/2609.28311) and Guerra–Kristensen 2022; Pedregal's claimed proof [`arXiv:1905.06571v4`](https://arxiv.org/abs/1905.06571) contains a known non-convex cone gap).

This package builds a clean-room MIT formalization targeting the unrestricted planar $2 \times 2$ problem (`MorreyTwoByTwoConjecture` and `MorreyTwoByTwoPeriodicConjecture` in `Main.lean`).

## Verified Clean-Room Foundation (119 Theorems, `0 sorry`)

All six committed Lean modules compile cleanly with `0 sorry`, `0 native_decide`, and only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`Basic.lean`** (20 theorems):
   - Clean-room $2 \times 2$ outer products `rankOne u v`, `IsRankOne`, and `isRankOne_iff_det_eq_zero : IsRankOne M ↔ M.det = 0`.
   - Rank-one affinity of `Matrix.det`, `IsRankOneConvex` (including `isRankOneConvex_det` and `isRankOneConvex_neg_det`), closure under `ConvexOn`, pointwise `max`, nonnegative linear combinations, translations, and two-sided matrix multiplication `A ↦ f (L * A * R)`.
   - Both periodic (`IsPeriodicQuasiconvex` on `[0, 1]²`) and zero-boundary compactly supported (`IsMorreyQuasiconvex`) formulations of Morrey's 1952 quasiconvexity condition.
2. **`ConformalDisk.lean`** (28 theorems):
   - Conformal/anti-conformal decomposition `confPlus`, `confMinus` satisfying `A.det = norm2 (confPlus A) ^ 2 - norm2 (confMinus A) ^ 2` and `norm2 (confPlus A) - norm2 (confMinus A) ≤ norm2 (row0 A) ≤ norm2 (confPlus A) + norm2 (confMinus A)`.
   - Closed-form unit-disk variational minorant `diskMinorant` (Šverák 1990; Agazzi et al. [`arXiv:2609.28311v2`](https://arxiv.org/abs/2609.28311)), its $SO(2) \times SO(2)$ (and simultaneous orthogonal-conjugation $Q A Q^\top$) conformal piecewise identity `diskMinorant_eq_ite_conformal_sum`, and an elementary algebraic proof of global rank-one convexity `isRankOneConvex_diskMinorant`.
   - Translated-and-scaled unit-disk separator `c3DiskSeparator` with `c3NonCommuting_expectation_eq_neg_one_div_eighteen` (yielding `-1 / 18 < 0 = c3DiskSeparator 0` when instantiated at the $0^\circ, 120^\circ, 240^\circ$ non-commuting $C_3$ eigenframes of zero barycenter and zero determinant moment).
3. **`Covariance.lean`** (14 theorems):
   - Chain rule `jacMat2_comp_mulVec` for left linear transformations, translation and left-$GL(2)$ invariance of `IsPeriodicQuasiconvex` and `IsMorreyQuasiconvex`, and Lebesgue volume checks (`volume_unitSquare = 1`, `volume_openUnitSquare = 1`).
4. **`NullLagrangian.lean`** (43 theorems):
   - Zero-mean Jacobian theorems `integral_jacMat2_unitSquare_entry_eq_zero` and `integral_jacMat2_domain_entry_eq_zero`.
   - Jensen quasiconvexity `IsPeriodicQuasiconvex.of_convexOn`, `IsMorreyQuasiconvex.of_convexOn`, `continuous_of_convexOn_univ`, and cone closure under `.add`, `.smul`, `.sup_max`.
   - Unrestricted two-sided matrix covariance `IsMorreyQuasiconvex.comp_mul_left_right_of_isRankOneConvex` (combining right-$GL(2, \mathbb{R})$ domain change of variables with singular rank-one convexity collapse).
   - Planar determinant null-Lagrangian theorem for $C^1$ fields (`integral_det_add_jacMat2_unitSquare`, `integral_det_add_jacMat2_domain`, `isPeriodicQuasiconvex_det`, `isPeriodicQuasiconvex_neg_det`, `isMorreyQuasiconvex_det`, `isMorreyQuasiconvex_neg_det`) via $C^2$ divergence theorem + Schwarz symmetry + `ContDiffBump` mollification.
5. **`PeriodicToDomain.lean`** (11 theorems):
   - `IsRankOneConvex.continuous` (every finite-valued rank-one convex function on `Mat2` is locally Lipschitz via 4-coordinate separate convexity and nested 16-corner bounds, hence continuous; gives `continuous_diskMinorant` and `continuous_diskBoundaryConvex`).
   - `isMorreyQuasiconvex_of_isPeriodicQuasiconvex` and `morreyTwoByTwoConjecture_of_periodic : MorreyTwoByTwoPeriodicConjecture → MorreyTwoByTwoConjecture` via affine rescaling into `(1/4, 3/4)²` and smooth `ℤ²`-periodic extension.
6. **`Main.lean`** (3 theorems + target `Prop`s):
   - Target statements `MorreyTwoByTwoConjecture` and `MorreyTwoByTwoPeriodicConjecture`, plus Bochner-integral minorant comparison theorems `isPeriodicQuasiconvex_of_minorant_family` and `isMorreyQuasiconvex_of_minorant_family` (requiring minorant domination only on the compact image of $A + D\varphi$).

## Obstruction Record & Remaining Central Gap (Draft — Parked)

- **Compact-range duality resolves unbounded-below integrands (`±det`)**: Because `A + Dφ` has compact range $K_\varphi \subset \mathbb{R}^{2 \times 2}$ on `[0, 1]²` (and `±det` are proved quasiconvex in `NullLagrangian.lean`), Hahn–Banach separation on $C(K_\varphi)$ requires domination $q \le f$ only on $K_\varphi$.
- **Exact rational obstruction refuting single-component multi-stage $L^2$-projection Bellman closure**: Adversarial game-tree LP verification identified an explicit 8-atom rational diagonal measure $\mu_{4830}^*$ (denominator `4830`, zero mean, zero determinant, global continuum separate-convexity deficit `-2.0066e-2` and global 4D rank-one convex deficit `-2.9043e-2`, while non-realizable as a gradient Young measure by Müller 1999) that survives (`min = 0`) the entire 1,841-node unmerged infinite-branching multi-stage 1-row/2-row $L^2$-projection Bellman tree, the full $GL(2) \times GL(2) \ltimes \mathbb{R}^{2 \times 2}$ orbit of `diskMinorant`, oblique 2-row strip cups, and partial-hodograph compositions. Single-component $L^2$ obstacle projections enforce only $\int \langle S_i Dw^i, Du^i - Dw^i \rangle \ge 0$ and allow active catch-up intervals $\{u^1 \ne w^1\}$ to pair outer atoms with interior atoms across rank-2 Hadamard-incompatible jumps in $Du^2$.
- **Path required to unblock Ready promotion**: Closing `MorreyTwoByTwoPeriodicConjecture` (or constructing a genuine $2 \times 2$ counterexample) requires a genuinely coupled two-component nonlocal PDE / compensated-compactness mechanism (such as constructing a $\mathcal{K}_\Lambda$-valued occupation measure $\mathrm{div}^2_{\mathbb{R}^4} M = \mu_\varphi - \delta_0$ directly from 2D curl-free / Beurling–Ahlfors structure on $\mathbb{T}^2$).
