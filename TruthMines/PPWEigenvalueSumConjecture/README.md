# Planar Payne–Pólya–Weinberger Eigenvalue Sum Conjecture

Formalizes the proof of the 1955/1956 planar Payne–Pólya–Weinberger (PPW) eigenvalue sum
conjecture

$$\frac{\lambda_2(\Omega) + \lambda_3(\Omega)}{\lambda_1(\Omega)} \le 2\,\frac{j_{1,1}^2}{j_{0,1}^2} \approx 5.077467934178$$

for every bounded open planar set $\Omega \subset \mathbb{R}^2$ equipped with a first-three
Dirichlet Laplacian spectrum `S : DirichletFirst3Spectrum Ω`.

## Scope, Scaling, and Quantifiers

1. **Full spectrum quantifier scope (`0 < λ₁ ≤ λ₂ ≤ λ₃`, including disconnected domains):**
   `planar_ppw_eigenvalue_sum_conjecture` quantifies over all `S : DirichletFirst3Spectrum Ω` with
   no connectedness assumption, no `λ₁ < λ₂` gap hypothesis, no global `S.u1 > 0` hypothesis (using
   only `∫ (S.u1)² = 1`), and without invoking the Ashbaugh–Benguria `λ₂ / λ₁ ≤ K` bound.
2. **Scale-invariant trial coordinates (`ppwScale S = √λ₁ / j_{0,1}`):**
   Rescaled trial coordinates `y = diagCoord (ppwScale S) T b x = (√λ₁ / j_{0,1}) T x - b` ensure
   that on a Euclidean disk of arbitrary radius $R$, $\lambda_1(D_R) = j_{0,1}^2 / R^2$ maps
   $D_R$ to the unit disk $\{|y| < 1\}$ with normalized fundamental eigenvalue $j_{0,1}^2$ and exact
   equality $(\lambda_2 + \lambda_3)/\lambda_1 = 2 j_{1,1}^2 / j_{0,1}^2$.
3. **1-to-1 certificate bridge (`PlanarPPWBartaCoverHolds`):**
   Every analytical step—variational Rayleigh–Ritz trace reduction, topological degree / Brouwer
   existence of an affine-conformal center and isotropic mass matrix across `h ∈ [0, 1)`, weak
   anisotropic Barta integration by parts on $H_0^1(\Omega)$, the $O(h^2)$-divided cancellation near
   $h = 0$ (Slab 0), disk Barta witnesses (Slabs 1–5), and elongated ellipse Barta witnesses up to
   the degenerate $h \to 1^-$ limit (Slabs 6–8)—is machine-checked in Lean 4, reducing the theorem
   1-to-1 to the 9 rational positivity obligations `PlanarPPWBartaCoverHolds` certified in
   `certificates/ppw-eigenvalue-sum-conjecture/` by both `verify.cpp` (IEEE-754 `FE_UPWARD`) and
   `verify_arb.py` (128-bit FLINT/Arb ball arithmetic).

## Modules

* `CertificateData.lean`: Exact rational witness coefficients and verifier-identical closed-form
  obligations (`Regime1SlabCert`, `DiskSlabCert`, `EllipseSlabCert`, `PlanarPPWBartaCoverHolds`).
* `RayleighRitzAndIsotropicMass.lean`: Scale-invariant Rayleigh–Ritz trace reduction
  (`ppw_disk_sum_le_of_isotropic_contDiff_trial`).
* `BesselQuotientCalculus.lean`: Power-series calculus for $J_1/J_0$ Ashbaugh–Benguria profiles.
* `WeinbergerIsotropicMass.lean`: Centering and topological degree existence of a diagonalized
  isotropic trial frame with $h \in [0, 1)$ (`exists_diagonalized_isotropic_abTrial`).
* `PiecewiseBartaCalculus.lean`: Weak $H_0^1(\Omega)$ anisotropic Barta divergence theorem
  (`anisotropic_weak_barta_nonneg`, `abTrial_energy_le_of_pointwise_barta`).
* `WitnessRegularity.lean`: Polynomial/Chebyshev derivatives, truncated ellipse cutoffs, Bessel ODE
  identities, and global Hadamard factorizations (`exists_clampedBesselPack`).
* `DiskBartaWitness.lean`: Perspective convexity and disk Barta witnesses for Slabs 1–5
  (`disk_slab_witness_of_cert`).
* `EllipseBartaWitness.lean`: Elongated ellipse Barta witnesses for Slabs 6–8
  (`ellipse_slab_witness_of_cert`).
* `AnisotropicBartaReduction.lean`: Slab-0 $O(h^2)$ Barta family (`regime1_slab_witness_of_cert`)
  and 9-slab assembly (`anisotropic_barta_energy_le_of_certificate`).
* `Main.lean`: Headline theorems `planar_ppw_eigenvalue_sum_conjecture` and
  `planarPaynePolyaWeinbergerDiskSumConjecture_of_certificate`.
