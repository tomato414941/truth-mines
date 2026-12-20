# Morrey's $2 \times 2$ Quasiconvexity Problem (`TruthMines.MorreyTwoByTwo`)

## Problem Statement and Literature Context

Morrey ([Pacific J. Math. **2** (1952), 25–53](https://doi.org/10.2140/pjm.1952.2.25)) asked whether every finite-valued rank-one convex function $f : \mathbb{R}^{m \times n} \to \mathbb{R}$ is Morrey quasiconvex. While Šverák (1992) constructed a smooth rank-one convex non-quasiconvex integrand for $m \ge 3, n \ge 2$ (and Cassese, [`arXiv:2608.03488v3`](https://arxiv.org/abs/2608.03488), established $m = 2, n \ge 3$ and $p$-growth counterexamples for $p \ne 2$, while Gammer, [`arXiv:2610.35216v1`](https://arxiv.org/abs/2610.35216), constructed $3 \times 3$ symmetric counterexamples), the planar $2 \times 2$ case ($m = n = 2$) remains open in general (only restricted subclasses such as quadratic forms, volumetric–isochoric splits, and 1-homogeneous isotropic integrands are settled; Pedregal's earlier claim [`arXiv:1905.06571v4`](https://arxiv.org/abs/1905.06571) contains a known gap).

This package develops a clean-room MIT formalization targeting the general planar $2 \times 2$ case (`MorreyTwoByTwoConjecture` and `MorreyTwoByTwoPeriodicConjecture` in `Main.lean`).

## Architecture and Verified Foundation (Work in Progress — Draft)

All currently committed Lean modules compile cleanly with `0 sorry`, `0 native_decide`, and only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`Basic.lean`**:
   - Clean-room definitions of $2 \times 2$ outer products `rankOne u v`, `IsRankOne`, and the exact characterization `isRankOne_iff_det_eq_zero : IsRankOne M ↔ M.det = 0`.
   - Rank-one affinity of `Matrix.det` (`det_add_smul_rankOne`, `det_segment_of_isRankOne`), `IsRankOneConvex`, and closure under `ConvexOn`, pointwise `max`, nonnegative linear combinations, affine translations, and two-sided matrix multiplication `A ↦ f (L * A * R)`.
   - Both periodic (`IsPeriodicQuasiconvex` on `[0, 1]²`) and zero-boundary compactly supported (`IsMorreyQuasiconvex`) formulations of Morrey's 1952 quasiconvexity condition.
2. **`ConformalDisk.lean`**:
   - Conformal/anti-conformal decomposition `confPlus`, `confMinus` satisfying `A.det = norm2 (confPlus A) ^ 2 - norm2 (confMinus A) ^ 2` and `norm2 (confPlus A) - norm2 (confMinus A) ≤ norm2 (row0 A) ≤ norm2 (confPlus A) + norm2 (confMinus A)`.
   - The closed-form unit-disk variational minorant `diskMinorant` (following Šverák and Agazzi–Guerra–Pasqualotto, [`arXiv:2609.28311v2`](https://arxiv.org/abs/2609.28311)), its $O(2)$-invariant conformal piecewise identity `diskMinorant_eq_ite_conformal_sum`, and an elementary algebraic proof of global rank-one convexity `isRankOneConvex_diskMinorant`.
   - Exact `-1 / 18` single-stage separation theorem `c3NonCommuting_expectation_eq_neg_one_div_eighteen` on the non-commuting $C_3$-symmetric four-atom zero-mean zero-determinant configuration $\mu_{C_3} = \frac{1}{2}\delta_{-I_2} + \frac{1}{6}\sum_{k=0}^2 \delta_{A_k}$ via the translated unit-disk separator `c3DiskSeparator`.
3. **`Covariance.lean`**:
   - Chain rule `jacMat2_comp_mulVec` for left linear transformations of planar vector fields, translation and left-$GL(2)$ invariance of `IsPeriodicQuasiconvex` and `IsMorreyQuasiconvex`, and Lebesgue volume / non-vacuity checks on `[0, 1]²` and `(0, 1)²`.
4. **`Main.lean`**:
   - Exact target statements `MorreyTwoByTwoConjecture` and `MorreyTwoByTwoPeriodicConjecture`, plus the unconditional Bochner-integral minorant reductions `isPeriodicQuasiconvex_of_minorant_family` and `isMorreyQuasiconvex_of_minorant_family` (handling compact-support integrability on arbitrary finite-volume open sets $\Omega \subseteq \mathbb{R}^2$).

## Remaining Steps to Ready

1. Formalize the planar $L^2$-obstacle projection variational inequality (Lemma 4 of [`arXiv:2609.28311v2`](https://arxiv.org/abs/2609.28311)) and divergence-theorem null-Lagrangian identity $\int \det(A + D\varphi)\,dx = |\Omega|\det A$, establishing `IsMorreyQuasiconvex diskMinorant` and two-sided $GL(2, \mathbb{R}) \times GL(2, \mathbb{R})$ domain/target covariance on `IsMorreyQuasiconvex`.
2. Formalize the $k$-stage two-row flat-strip and conformal-disk Bellman composition operator (needed to peel concentric multi-ring measures that pass all 1-stage envelopes) and complete the finite-dimensional Hahn–Banach extreme-face peeling contradiction argument yielding the hypothesis of `isMorreyQuasiconvex_of_minorant_family` for every `IsRankOneConvex f`.
