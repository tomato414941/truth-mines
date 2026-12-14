# Planar Payne–Pólya–Weinberger Eigenvalue Sum Conjecture (`PPWEigenvalueSumConjecture`)

## Problem Statement and Quantification Scope

Let $\Omega \subset \mathbb{R}^2$ be an arbitrary bounded open set equipped with a weak first-three
Dirichlet Laplacian spectrum `S : DirichletFirst3Spectrum Ω`
(`TruthMines.DirichletEigenvalueRatioBounds.YangInequality`), with eigenvalues counted with
multiplicity

$$0 < \lambda_1(\Omega) \le \lambda_2(\Omega) \le \lambda_3(\Omega)$$

(allowing $\lambda_1(\Omega) = \lambda_2(\Omega)$ on disconnected domains such as two disjoint
equal-radius disks, and assuming only $u_1 \ge 0$ with $\int_{\mathbb{R}^2} u_1^2 = 1$ rather than
strict positivity $u_1 > 0$ across all components of $\Omega$). Payne, Pólya, and Weinberger
(1955, 1956) proved $(\lambda_2(\Omega) + \lambda_3(\Omega)) / \lambda_1(\Omega) \le 6$ and
conjectured that the ratio is maximized by the Euclidean disk, where
$\lambda_2(B_R) / \lambda_1(B_R) = \lambda_3(B_R) / \lambda_1(B_R) = K_2 := j_{1,1}^2 / j_{0,1}^2$:

$$\frac{\lambda_2(\Omega) + \lambda_3(\Omega)}{\lambda_1(\Omega)} \le
  2 \, K_2 = 2 \, \frac{j_{1,1}^2}{j_{0,1}^2} \approx 5.0774679342.$$

In `TruthMines.DirichletEigenvalueRatioBounds.Questions`, `PlanarPaynePolyaWeinbergerDiskSumConjecture`
states this bound for every `S : DirichletFirst3Spectrum Ω` (carrying an explicit premise
`S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant`, alongside the earlier conditional bound `< 5.2549` of
`PlanarDirichletReciprocalGapSumRatioBound`). Our target theorem establishes
`(S.lam2 + S.lam3) / S.lam1 ≤ 2 * ashbaughBenguriaConstant` **without** using the premise
`S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant` (and hence immediately discharges
`PlanarPaynePolyaWeinbergerDiskSumConjecture` over the exact same `0 < λ₁ ≤ λ₂ ≤ λ₃` quantification
domain).

## Campaign Status: Proven Conditional Reductions vs. Remaining Core Inequality

To distinguish clearly between what is already kernel-verified on this branch and the remaining
analytic core of the campaign:

- **Verified so far (`RayleighRitzAndIsotropicMass.lean`)**: *Conditional variational reduction.*
  Assuming the existence of centered, isotropic-mass $C^1(\mathbb{R}^2)$ trial multipliers
  $f_1, f_2$ satisfying the energy-deficit inequality
  $\int (|\nabla f_1|^2 + |\nabla f_2|^2) u_1^2 \le ((j_{1,1}^2 - j_{0,1}^2) / j_{0,1}^2) \lambda_1 G$,
  we prove `(S.lam2 + S.lam3) / S.lam1 ≤ 2 * ashbaughBenguriaConstant`.
- **Remaining substantive core of the conjecture (in progress)**:
  1. Constructing centered, isotropic-mass trial multipliers via the **scale-normalized**
     Ashbaugh–Benguria map $y(x) = \sigma B(x - a)$ with
     $\sigma := \sqrt{\lambda_1(\Omega)} / j_{0,1}$ and $\operatorname{tr}(B^2) = 2$ (using only
     $\int_{\mathbb{R}^2} u_1^2 = 1$ and Lebesgue measure zero of 1D lines so disconnected domains
     with $\lambda_1 = \lambda_2$ require no separate case); and
  2. Proving the **anisotropic quadratic-deficit inequality** $\mathfrak{D}_B \ge 0$ across all
     anisotropy parameters $h \in [0, 1)$ (including the singular perturbation limit $h \to 0^+$
     around the disk and the degenerate 1D-slice limit $h \to 1^-$).

### Scale-Normalized Trial Map and Arbitrary-Radius Disk Equality Check

Define $\sigma := \sqrt{\lambda_1(\Omega)} / j_{0,1} > 0$ and set

$$f_i(x) := F_i\big(\sigma B(x - a)\big) \quad (i = 1, 2), \qquad
  F(y) := \psi(|y|^2) \, y, \qquad \operatorname{tr}(B^2) = 2,$$

where $\psi(t) = \frac{j_{1,1}}{2} S_1(j_{1,1}^2 t / 4) / S_0(j_{0,1}^2 t / 4)$ for $t < 1$ and
$\psi(t) = \gamma / \sqrt{t}$ for $t \ge 1$. By the chain rule,
$|\nabla_x f_1|^2 + |\nabla_x f_2|^2 = \sigma^2 \operatorname{tr}(DF(y)^\top DF(y) B^2) = (\lambda_1(\Omega) / j_{0,1}^2) \operatorname{tr}(DF(y)^\top DF(y) B^2)$,
so the factor $\lambda_1(\Omega) / j_{0,1}^2$ cancels identically from both sides of the deficit
hypothesis in `ppw_disk_sum_le_of_isotropic_contDiff_trial`, and under the change of variables
$y = \sigma B(x - a)$ the pushforward ground state
$\tilde{u}(y) = \sigma^{-1} (\det B)^{-1/2} u_1(a + \sigma^{-1} B^{-1} y)$ satisfies the normalized
anisotropic eigenvalue equation $-\operatorname{div}_y(B^2 \nabla_y \tilde{u}) = j_{0,1}^2 \tilde{u}$
regardless of the spatial scale of $\Omega$.

In particular, on a Euclidean disk $\Omega = B_R(x_0)$ of **arbitrary radius $R > 0$**, one has
$\lambda_1(B_R) = j_{0,1}^2 / R^2$, so $\sigma = 1 / R$. Taking $a = x_0$ and $B = I_2$
($\operatorname{tr}(I_2^2) = 2$) gives $y = (x - x_0) / R \in B_1(0)$,
$u_1(x) = c_R J_0(j_{0,1} |x - x_0| / R)$, and
$f_i(x) u_1(x) = c_R J_1(j_{1,1} |x - x_0| / R) \frac{(x - x_0)_i}{|x - x_0|}$ ($i = 1, 2$), which
are the exact second and third Dirichlet eigenfunctions of $B_R(x_0)$ with eigenvalue
$j_{1,1}^2 / R^2 = K_2 \lambda_1(B_R)$, attaining **exact equality** in every step of
`ppw_disk_sum_le_of_isotropic_contDiff_trial`.

## Module Plan

1. **`RayleighRitzAndIsotropicMass.lean`** *(verified)*:
   `memH1Zero_mul_contDiff`, `rayleigh_lam2`, `lam2_add_lam3_le_trace_of_isotropic_mass`,
   `jacobi_energy_contDiff`, and `ppw_disk_sum_le_of_isotropic_contDiff_trial`.
2. **`BesselQuotientCalculus.lean`** *(in progress)*:
   $C^1(\mathbb{R})$ regularity and Wronskian monotonicity of the squared-radius Ashbaugh–Benguria
   profile $\psi(t)$, $C^1(\mathbb{R}^2)$ regularity of $F(y) = \psi(|y|^2) y$, and $0 \le B_{\mathrm{rad}} \le 1$.
3. **`WeinbergerIsotropicMass.lean`** *(planned)*:
   Scale-normalized Weinberger center existence/uniqueness (without assuming $u_1 > 0$ everywhere
   on $\Omega$), 2D winding-number existence of $B_* \in \mathrm{SPD}(2)$ with
   $\operatorname{tr}(B_*^2) = 2$ and isotropic mass $M_{B_*} = \frac{G}{2} I_2$, and
   $O(2)$-diagonalization to $A_h = \operatorname{diag}(1 - h, 1 + h)$, $h \in [0, 1)$.
4. **`AnisotropicBartaReduction.lean`** *(planned)*:
   Anisotropic Schrödinger reduction under $-\operatorname{div}(A_h \nabla\tilde{u}) = j_{0,1}^2 \tilde{u}$
   and $\int B_{\mathrm{rad}}(|y|) \cos(2\theta) \tilde{u}^2\,dy = 0$, covering the isotropic point
   $h = 0$, the disk-perturbation regime $h \in (0, 1/8]$ ($h \to 0^+$), and the anisotropic regime
   $h \in [1/8, 1)$ (extending smoothly to the 1D-slice limit $h = 1$).
5. **`Main.lean` + `certificates/ppw-eigenvalue-sum-conjecture/`** *(planned)*:
   Rigorous `flint.arb` ball-arithmetic certificate (`schema_version = 1`, `lean_reduction`)
   discharging `PlanarPaynePolyaWeinbergerDiskSumConjecture`.

## Key References

- L. E. Payne, G. Pólya, and H. F. Weinberger, *On the ratio of consecutive eigenvalues*, J. Math.
  and Phys. **35** (1956), 289–298.
- M. S. Ashbaugh and R. D. Benguria, *A sharp bound for the ratio of the first two eigenvalues of
  Dirichlet Laplacians and extensions*, Ann. of Math. (2) **135** (1992), 601–628.
- M. S. Ashbaugh, *Isoperimetric and universal inequalities for eigenvalues*, London Math. Soc.
  Lecture Note Ser. **273** (1999), 95–139.
- Y. Li, Q. Tang, and H. Zhang, *The Ashbaugh–Benguria reciprocal-gap conjecture for Dirichlet
  eigenvalues*, `arXiv:2607.01135` (2026).
- L.-H. Huang, Z. Song, Y. Zhou, and W. Zou, *On the planar Payne-Pólya-Weinberger conjecture for
  ratios of consecutive Dirichlet eigenvalues*, `arXiv:2611.40467` (2026).
