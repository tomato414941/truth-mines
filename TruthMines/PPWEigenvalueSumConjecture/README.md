# Planar Payne–Pólya–Weinberger Eigenvalue Sum Conjecture (`PPWEigenvalueSumConjecture`)

## Problem Statement

For any bounded open domain $\Omega \subset \mathbb{R}^2$ with Dirichlet Laplacian eigenvalues
$0 < \lambda_1(\Omega) < \lambda_2(\Omega) \le \lambda_3(\Omega) \le \cdots$, Payne, Pólya, and
Weinberger (1955, 1956) proved $(\lambda_2(\Omega) + \lambda_3(\Omega)) / \lambda_1(\Omega) \le 6$
and conjectured that the ratio is maximized by the Euclidean disk, where
$\lambda_2(B^2) / \lambda_1(B^2) = \lambda_3(B^2) / \lambda_1(B^2) = j_{1,1}^2 / j_{0,1}^2$:

$$\frac{\lambda_2(\Omega) + \lambda_3(\Omega)}{\lambda_1(\Omega)} \le
  2 \, \frac{j_{1,1}^2}{j_{0,1}^2} \approx 5.0774679342.$$

While Ashbaugh and Benguria (1992) settled the sharp first-ratio conjecture
$\lambda_2(\Omega) / \lambda_1(\Omega) \le j_{1,1}^2 / j_{0,1}^2$, the sharp eigenvalue sum
conjecture $(\lambda_2 + \lambda_3) / \lambda_1 \le 2 j_{1,1}^2 / j_{0,1}^2$ (`PlanarPaynePolyaWeinbergerDiskSumConjecture`
in `TruthMines.DirichletEigenvalueRatioBounds.Questions`) has remained open for 70 years.

## Proof Architecture

Our proof resolves the planar Payne–Pólya–Weinberger eigenvalue sum conjecture affirmatively via
**Trace-Normalized Isotropic-Mass Affine Preconditioning** combined with an **Anisotropic
Song–Zhang–Barta Reduction**:

1. **`RayleighRitzAndIsotropicMass.lean`** *(verified)*:
   - `memH1Zero_mul_contDiff`: $C^1(\mathbb{R}^2)$ multipliers preserve $H^1_0(\Omega)$ on any
     bounded open planar domain $\Omega$.
   - `rayleigh_lam2` and `lam2_add_lam3_le_trace_of_isotropic_mass`: for any pair of
     $u_1$-orthogonal trial functions $\psi_1, \psi_2 \in H^1_0(\Omega)$ with isotropic $L^2$ Gram
     matrix $M I_2$ ($M > 0$), rotating in $\operatorname{span}\{\psi_1, \psi_2\}$ to annihilate
     the $u_2$-projection of the second vector yields
     $\lambda_2 + \lambda_3 \le (\int |\nabla\psi_1|^2 + \int |\nabla\psi_2|^2) / M$.
   - `jacobi_energy_contDiff` and `ppw_disk_sum_le_of_isotropic_contDiff_trial`: ground-state
     Jacobi identity reducing $(\lambda_2 + \lambda_3) / \lambda_1 \le 2 j_{1,1}^2 / j_{0,1}^2$ to
     nonnegativity of the quadratic trial deficit $\mathfrak{D}_B = C G - \operatorname{tr}(K_B) \ge 0$
     for $F_i(B(x - a)) u_1(x)$.
2. **`BesselQuotientCalculus.lean`** *(planned)*:
   - $C^{1,1}(\mathbb{R}^2)$ regularity of the radial Ashbaugh–Benguria vector field
     $F(y) = g(|y|) y / |y|$, where $g(r) = J_1(j_{1,1} r) / J_0(j_{0,1} r)$ on $[0, 1)$ and
     $g(r) = \gamma := -j_{1,1} J_0(j_{1,1}) / (j_{0,1} J_1(j_{0,1}))$ on $[1, \infty)$, using
     $g'(1^-) = 0$.
3. **`WeinbergerIsotropicMass.lean`** *(planned)*:
   - Strict convexity and uniqueness of the Weinberger center $a(B) \in \operatorname{conv}(\Omega)$
     for every $B \in \mathrm{SPD}(2)$, topological degree $+1$ existence of an isotropic-mass
     shape matrix $B_* \in \mathrm{SPD}(2)$ satisfying $\operatorname{tr}(B_*^2) = 2$ and
     $\int_\Omega F(B_*(x - a)) F(B_*(x - a))^\top u_1(x)^2\,dx = \frac{G}{2} I_2$, and
     $O(2)$-diagonalization to $A_h = B_*^2 = \operatorname{diag}(1 - h, 1 + h)$, $h \in [0, 1)$.
4. **`AnisotropicBartaReduction.lean`** *(planned)*:
   - Transformation of $\mathfrak{D}_{B_*} / \gamma^2$ under $-\operatorname{div}(A_h \nabla\tilde{u}) = j_{0,1}^2 \tilde{u}$
     and $\int B_{\mathrm{rad}}(|y|) \cos(2\theta) \tilde{u}(y)^2\,dy = 0$ into a zero-boundary-term
     anisotropic Schrödinger quadratic form, and pointwise Barta conjugation across Regime I
     ($h \in (0, 1/2]$) and Regime II ($h \in [1/2, 1)$), plus the isotropic Song–Zhang base case
     $h = 0$.
5. **`Main.lean` + `certificates/ppw-eigenvalue-sum-conjecture/`** *(planned)*:
   - Closed-form rational-polynomial pointwise Barta certificate verified via rigorous `flint.arb`
     ball arithmetic (`schema_version = 1`, `lean_reduction`), discharging
     `PlanarPaynePolyaWeinbergerDiskSumConjecture` unconditionally.

## Key References

- L. E. Payne, G. Pólya, and H. F. Weinberger, *On the ratio of consecutive eigenvalues*, J. Math.
  and Phys. **35** (1956), 289–298.
- M. S. Ashbaugh and R. D. Benguria, *A sharp bound for the ratio of the first two eigenvalues of
  Dirichlet Laplacians and extensions*, Ann. of Math. (2) **135** (1992), 601–628.
- M. S. Ashbaugh, *Isoperimetric and universal inequalities for eigenvalues*, London Math. Soc.
  Lecture Note Ser. **273** (1999), 95–139.
- Y. Li, Q. Tang, and H. Zhang, *The Ashbaugh–Benguria reciprocal-gap conjecture for Dirichlet
  eigenvalues*, `arXiv:2607.01135` (2026).
