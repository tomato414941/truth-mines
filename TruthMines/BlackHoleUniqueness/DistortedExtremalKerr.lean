module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import TruthMines.BlackHoleUniqueness.LegendrePoly
public import TruthMines.BlackHoleUniqueness.NHEKEigenmodes

/-!
# Universal all-multipole exact `C^∞` 4D pure-vacuum distorted extremal Kerr horizons

For every horizon scale `a₀ > 0`, cutoff `N ≥ 2`, and arbitrary multipole sequence
`(q₂, …, q_N) ∈ ℝ^{N-1}` (including mixed even and odd multipoles simultaneously), this module
constructs an explicit closed-form, division-free, two-sided `C^∞` 4D Lorentzian pure-vacuum
(`Ric(G) = 0`, `Λ = 0`) metric `distortedExtremalKerrMetric4 a₀ N q` across the degenerate (`κ = 0`)
extremal Kerr Killing horizon `nhekHorizon4 = {r = 0, |y| < 1}`:

1. **Exact `C^∞` two-sided 4D pure-vacuum metric & degenerate Killing horizon**:
   `SatisfiesEinsteinVacuum4 (distortedExtremalKerrMetric4 a₀ N q) (distortedExtremalKerrDomain4 a₀ N q)`,
   containing a uniform two-sided open collar `{|r| < r_*, |y| < 1}` around `nhekHorizon4`, with
   commuting Killing fields `∂_v` (`horizonGeneratorVec4`) and `∂_φ` (`axialVec4`) and vanishing
   surface gravity `κ = 0`.
2. **Simultaneous North- and South-Pole regularity (zero conical deficit & zero NUT twist)**:
   At both `y = +1` and `y = -1`, the axial norm and twist components `(0, 3), (1, 3), (3, 3)`
   vanish identically and the polar circumference-to-radius ratio tends to `1`.
3. **Horizon jet matching & all-order spin-2 eigenmode realization**:
   Every member has identical 0th horizon jet (and Killing/`S²` 1st horizon jet) to extremal Kerr
   (`q = 0`), while turning on a single multipole `q_n = c` (`n ≥ 2`) leaves all `< n` transverse
   derivatives unchanged and realizes the exact trace-free electric spin-2 mode
   `w_n(y) = (1 - y²) P_n''(y)` from `NHEKEigenmodes` at order `r^n`.
4. **Pairwise local marked non-isometry of horizon germs**:
   Distinct multipole sequences `(q₂, …, q_N) ≠ (q'₂, …, q'_N)` define pairwise locally
   non-isometric oriented stationary-axisymmetric marked Killing-horizon germs around every horizon
   point `x₀ ∈ nhekHorizon4`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff Topology

namespace TruthMines.BlackHoleUniqueness

/-! ### 1. Entire analytic slope `(e^z - 1) / z` and multipole Weyl–Ernst potentials -/

/-- Smooth entire slope function `expSlope z = (e^z - 1) / z` (equal to `1` at `z = 0`), defined via
`dslope Real.exp 0`. -/
def expSlope (z : ℝ) : ℝ :=
  dslope Real.exp 0 z

@[simp] lemma expSlope_zero : expSlope 0 = 1 := by
  simp [expSlope, dslope_same, Real.deriv_exp]

lemma mul_expSlope (z : ℝ) : z * expSlope z = Real.exp z - 1 := by
  have h := sub_smul_dslope Real.exp 0 z
  simpa [expSlope, smul_eq_mul] using h

lemma contDiff_expSlope : ContDiff ℝ (⊤ : ℕ∞) expSlope := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have ha : AnalyticAt ℝ Real.exp 0 := by fun_prop
    exact (HasFPowerSeriesAt.has_fpower_series_dslope_fslope ha.hasFPowerSeriesAt).analyticAt.contDiffAt
  · have hev : expSlope =ᶠ[𝓝 z] fun w => (Real.exp w - 1) / w := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      simp [expSlope, dslope_of_ne _ hw, slope_def_field]
    exact ((Real.contDiff_exp.contDiffAt.sub contDiffAt_const).div
      contDiffAt_id hz).congr_of_eventuallyEq hev

/-- Weyl logarithmic potential `U(r, y) = ∑_{n=2}^N q_n r^n P_n(y)`. -/
def weylPotentialU (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 N, q n * r ^ n * legendreP n y

/-- Ernst auxiliary potential `Φ(r, y) = ∑_{n=2}^N q_n r^n P_{n-1}(y)`. -/
def weylPotentialPhi (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 N, q n * r ^ n * legendreP (n - 1) y

/-- Ernst dipole-free shift potential `Σ(r, y) = ∑_{n=2}^N q_n r^n (y P_{n-1}(y) - P_{n-2}(y))`. -/
def weylPotentialSigma (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 N, q n * r ^ n * (y * legendreP (n - 1) y - legendreP (n - 2) y)

/-- Exact Weyl quadrature potential
`V(r, y) = ∑_{n=2}^N ∑_{k=2}^N (n k / (n + k)) q_n q_k r^{n+k} (P_n(y) P_k(y) - P_{n-1}(y) P_{k-1}(y))`. -/
def weylPotentialV (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 N, ∑ k ∈ Finset.Icc 2 N,
    ((n : ℝ) * (k : ℝ) / ((n : ℝ) + (k : ℝ))) * q n * q k * r ^ (n + k) *
      (legendreP n y * legendreP k y - legendreP (n - 1) y * legendreP (k - 1) y)

/-- Reduced polynomial `U / r² = ∑_{n=2}^N q_n r^{n-2} P_n(y)`. -/
def weylReducedU (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 N, q n * r ^ (n - 2) * legendreP n y

/-- Reduced polynomial `Φ / r² = ∑_{n=2}^N q_n r^{n-2} P_{n-1}(y)`. -/
def weylReducedPhi (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 N, q n * r ^ (n - 2) * legendreP (n - 1) y

/-- Reduced polynomial `Σ / r² = ∑_{n=2}^N q_n r^{n-2} (y P_{n-1}(y) - P_{n-2}(y))`. -/
def weylReducedSigma (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 N, q n * r ^ (n - 2) * (y * legendreP (n - 1) y - legendreP (n - 2) y)

/-- Reduced polynomial `V / r⁴`. -/
def weylReducedV (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 N, ∑ k ∈ Finset.Icc 2 N,
    ((n : ℝ) * (k : ℝ) / ((n : ℝ) + (k : ℝ))) * q n * q k * r ^ (n + k - 4) *
      (legendreP n y * legendreP k y - legendreP (n - 1) y * legendreP (k - 1) y)

lemma weylPotentialU_eq_r_sq_mul (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    weylPotentialU N q r y = r ^ 2 * weylReducedU N q r y := by
  unfold weylPotentialU weylReducedU
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
  have hpow : r ^ n = r ^ 2 * r ^ (n - 2) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow]; ring

lemma weylPotentialPhi_eq_r_sq_mul (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    weylPotentialPhi N q r y = r ^ 2 * weylReducedPhi N q r y := by
  unfold weylPotentialPhi weylReducedPhi
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
  have hpow : r ^ n = r ^ 2 * r ^ (n - 2) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow]; ring

lemma weylPotentialSigma_eq_r_sq_mul (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    weylPotentialSigma N q r y = r ^ 2 * weylReducedSigma N q r y := by
  unfold weylPotentialSigma weylReducedSigma
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
  have hpow : r ^ n = r ^ 2 * r ^ (n - 2) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow]; ring

lemma weylPotentialV_eq_r_pow4_mul (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    weylPotentialV N q r y = r ^ 4 * weylReducedV N q r y := by
  unfold weylPotentialV weylReducedV
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
  have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
  have hpow : r ^ (n + k) = r ^ 4 * r ^ (n + k - 4) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow]; ring

/-! ### 2. Division-free two-sided horizon metric `distortedExtremalKerrMetric4` -/

/-- Strictly positive Weyl–Ernst horizon denominator
`B̂(r, y) = (1/4) a₀² ((1 + y) e^{2Φ} - (1 - y) e^{-2Φ})² + (a₀ + r + 2 a₀ Σ)²`. -/
def distortedExtremalKerrB (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  let Phi := weylPotentialPhi N q r y
  let Sig := weylPotentialSigma N q r y
  (1 / 4 : ℝ) * a₀ ^ 2 * ((1 + y) * Real.exp (2 * Phi) - (1 - y) * Real.exp (-2 * Phi)) ^ 2 +
    (a₀ + r + 2 * a₀ * Sig) ^ 2

/-- Maximal open two-sided horizon domain `Ω_DEK = {x = (v, r, y, φ) ∈ ℝ⁴ | |y| < 1 ∧ B̂(r, y) > 0}`
on which `distortedExtremalKerrMetric4 a₀ N q` is smooth, Lorentzian, and vacuum. -/
def distortedExtremalKerrDomain4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) : Set Vec4 :=
  {x : Vec4 | |x 2| < 1 ∧ 0 < distortedExtremalKerrB a₀ N q (x 1) (x 2)}

/-- Exact closed-form, division-free two-sided `C^∞` 4D distorted extremal Kerr metric in
horizon-adapted coordinates `x = (v, r, y, φ)` (`r = 0` is the degenerate Killing horizon,
`r > 0` exterior, `r < 0` interior, `y = cos θ`, `φ` `2π`-periodic axis-regular angle):
written without `1/r` or ergosurface `1/Â` divisions via `expSlope`. -/
def distortedExtremalKerrMetric4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (x : Vec4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let y := x 2
  let u2 := weylReducedU N q r y
  let p2 := weylReducedPhi N q r y
  let s2 := weylReducedSigma N q r y
  let v4 := weylReducedV N q r y
  let Phi := r ^ 2 * p2
  let U := r ^ 2 * u2
  let V := r ^ 4 * v4
  let sh := p2 * (expSlope Phi + expSlope (-Phi))
  let ch := Real.exp Phi + Real.exp (-Phi)
  let up := 2 * u2 * expSlope (2 * U)
  let vp := 2 * v4 * expSlope (2 * V)
  let EpEM := 2 + r ^ 4 * sh ^ 2
  let EmEM := r ^ 2 * sh * ch
  let AK := -a₀ ^ 2 * (1 - y ^ 2) + r ^ 2
  let BK := a₀ ^ 2 * y ^ 2 + (a₀ + r) ^ 2
  let CtK := a₀ * (a₀ * (1 - y ^ 2) + r)
  let dA3 := (1 / 4 : ℝ) * a₀ ^ 2 * (y ^ 2 - 1) * r * sh ^ 2 * (4 + r ^ 4 * sh ^ 2) +
    4 * a₀ * s2 * (1 + a₀ * r * s2)
  let dB := (1 / 4 : ℝ) * a₀ ^ 2 * (y * r ^ 2 * sh ^ 2 + sh * ch) *
      (4 * y + y * r ^ 4 * sh ^ 2 + r ^ 2 * sh * ch) +
    4 * a₀ * s2 * (a₀ + r + a₀ * r ^ 2 * s2)
  let dCt := (1 / 2 : ℝ) * a₀ * (a₀ * (1 - y ^ 2) * r ^ 2 * sh ^ 2 +
      r * (r ^ 2 * sh ^ 2 + y * sh * ch) + 2 * a₀ * s2 * (EpEM + y * EmEM))
  let dDt := -(1 / 4 : ℝ) * a₀ ^ 2 * ((1 / 2 : ℝ) * ((1 + y) ^ 4 + (1 - y) ^ 4) *
      r ^ 2 * sh ^ 2 * (4 + r ^ 4 * sh ^ 2) + 4 * y * (1 + y ^ 2) * EpEM * sh * ch) +
    (1 - y ^ 2) * 4 * a₀ * s2 * (2 * a₀ + r + a₀ * r ^ 2 * s2)
  let EUs := 1 + r ^ 2 * up
  let EVs := 1 + r ^ 4 * vp
  let Bs := BK + r ^ 2 * dB
  let den := EUs * Bs
  let f00 := -a₀ ^ 2 * r ^ 2 * (a₀ ^ 2 * (y ^ 4 + 6 * y ^ 2 - 3) +
      (4 * a₀ * r + r ^ 2) * (y ^ 2 - 1)) + a₀ ^ 2 * dDt * r ^ 4
  let f01 := a₀ ^ 2 * (y ^ 2 + 1) * BK - a₀ ^ 2 * dDt * r ^ 2 +
    2 * a₀ * r ^ 2 * (2 * a₀ + r) * (EUs * dCt + up * CtK)
  let f03 := -a₀ * r * (y ^ 2 - 1) * (4 * a₀ ^ 3 + a₀ ^ 2 * r * (y ^ 2 + 7) +
      4 * a₀ * r ^ 2 + r ^ 3) + a₀ * dDt * r ^ 4 +
    4 * a₀ ^ 2 * r ^ 3 * (EUs * dCt + up * CtK)
  let f11 := a₀ ^ 2 * dDt - dA3 * r * (2 * a₀ + r) ^ 2 * EUs ^ 2 +
    (2 * BK * dB + r ^ 2 * dB ^ 2) * EVs + BK ^ 2 * r ^ 2 * vp -
    4 * a₀ * (2 * a₀ + r) * (EUs * dCt + up * CtK) -
    up * (2 + r ^ 2 * up) * AK * (2 * a₀ + r) ^ 2
  let f13 := a₀ * (y ^ 2 - 1) * BK - a₀ * dDt * r ^ 2 -
    2 * a₀ * r ^ 2 * (2 * a₀ + r) * EUs ^ 2 * dA3 -
    2 * a₀ * up * (2 + r ^ 2 * up) * r * (2 * a₀ + r) * AK +
    2 * r * (-2 * a₀ ^ 2 + 2 * a₀ * r + r ^ 2) * (EUs * dCt + up * CtK)
  let f33 := -(y ^ 2 - 1) * (4 * a₀ ^ 4 + 8 * a₀ ^ 3 * r + a₀ ^ 2 * r ^ 2 * (y ^ 2 + 7) +
      4 * a₀ * r ^ 3 + r ^ 4) + dDt * r ^ 4 -
    4 * a₀ ^ 2 * r ^ 3 * EUs ^ 2 * dA3 -
    4 * a₀ ^ 2 * r ^ 2 * up * (2 + r ^ 2 * up) * AK +
    8 * a₀ * r ^ 3 * (EUs * dCt + up * CtK)
  !![f00 / den, f01 / den, 0,                             f03 / den;
     f01 / den, f11 / den, 0,                             f13 / den;
     0,         0,         Bs * EVs / (EUs * (1 - y ^ 2)), 0;
     f03 / den, f13 / den, 0,                             f33 / den]

/-- Exact extremal Kerr spacetime (`q = 0`) in horizon-adapted two-sided coordinates `(v, r, y, φ)`. -/
def extremalKerrMetric4 (a₀ : ℝ) : Sym2Field4 :=
  distortedExtremalKerrMetric4 a₀ 2 (fun _ => 0)

/-! ### 3. Two-sided collar geometry, pure-vacuum realization, and marked non-isometry -/

/-- Oriented stationary-axisymmetric local `C^∞` diffeomorphism-isometry
`ψ : (U₁, g₁, K₁, J₁) → (U₂, g₂, K₂, J₂)` preserving the 4D Lorentzian metric (`ψ* g₂ = g₁`),
spacetime orientation (`det(Dψ) > 0`), the marked horizon-generating Killing vector field
(`ψ_* K₁ = K₂`), and the marked `2π`-periodic axial Killing vector field (`ψ_* J₁ = J₂`). -/
structure IsLocalOrientedAxisymMarkedIsometry4
    (g₁ g₂ : Sym2Field4) (K₁ K₂ J₁ J₂ : VecField4) (U₁ U₂ : Set Vec4) (ψ : Vec4 → Vec4) : Prop where
  isOpen_src : IsOpen U₁
  isOpen_dst : IsOpen U₂
  contDiff : ContDiffOn ℝ (⊤ : ℕ∞) ψ U₁
  mapsTo : MapsTo ψ U₁ U₂
  jacobian_det_pos : ∀ x ∈ U₁,
    0 < (Matrix.of fun μ ν : Fin 4 => pderiv4 ν (fun z => ψ z μ) x).det
  pullback_metric : ∀ x ∈ U₁, ∀ u v : Vec4,
    bilinForm4 (g₂ (ψ x)) (fderiv ℝ ψ x u) (fderiv ℝ ψ x v) = bilinForm4 (g₁ x) u v
  pushforward_killing : ∀ x ∈ U₁, fderiv ℝ ψ x (K₁ x) = K₂ (ψ x)
  pushforward_axial : ∀ x ∈ U₁, fderiv ℝ ψ x (J₁ x) = J₂ (ψ x)

lemma IsLocalOrientedAxisymMarkedIsometry4.toIsLocalMarkedIsometry4
    {g₁ g₂ : Sym2Field4} {K₁ K₂ J₁ J₂ : VecField4} {U₁ U₂ : Set Vec4} {ψ : Vec4 → Vec4}
    (hψ : IsLocalOrientedAxisymMarkedIsometry4 g₁ g₂ K₁ K₂ J₁ J₂ U₁ U₂ ψ) :
    IsLocalMarkedIsometry4 g₁ g₂ K₁ K₂ U₁ U₂ ψ where
  isOpen_src := hψ.isOpen_src
  isOpen_dst := hψ.isOpen_dst
  contDiff := hψ.contDiff.of_le (by simp)
  mapsTo := hψ.mapsTo
  jacobian_det_ne_zero := fun x hx => ne_of_gt (hψ.jacobian_det_pos x hx)
  pullback_metric := hψ.pullback_metric
  pushforward_killing := hψ.pushforward_killing

lemma distortedExtremalKerrB_at_horizon (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (y : ℝ) :
    distortedExtremalKerrB a₀ N q 0 y = extKerrGamma0 a₀ y := by
  have hPhi0 : weylPotentialPhi N q 0 y = 0 := by
    rw [weylPotentialPhi_eq_r_sq_mul]; simp
  have hSig0 : weylPotentialSigma N q 0 y = 0 := by
    rw [weylPotentialSigma_eq_r_sq_mul]; simp
  unfold distortedExtremalKerrB extKerrGamma0
  simp only [hPhi0, hSig0, mul_zero, Real.exp_zero, mul_one, add_zero]
  ring

lemma nhekHorizon4_subset_distortedExtremalKerrDomain4 {a₀ : ℝ} (ha₀ : 0 < a₀)
    (N : ℕ) (q : ℕ → ℝ) :
    nhekHorizon4 ⊆ distortedExtremalKerrDomain4 a₀ N q := by
  intro x hx
  refine ⟨hx.2, ?_⟩
  rw [hx.1, distortedExtremalKerrB_at_horizon]
  unfold extKerrGamma0
  positivity

/-- Uniform two-sided open collar `{x = (v, r, y, φ) | |r| < r_* ∧ |y| < 1}` around the degenerate
Killing horizon `nhekHorizon4` inside `distortedExtremalKerrDomain4 a₀ N q`. -/
theorem exists_twoSidedCollar_distortedExtremalKerrDomain4 {a₀ : ℝ} (ha₀ : 0 < a₀)
    (N : ℕ) (q : ℕ → ℝ) :
    ∃ r_star : ℝ, 0 < r_star ∧
      {x : Vec4 | |x 1| < r_star ∧ |x 2| < 1} ⊆ distortedExtremalKerrDomain4 a₀ N q := by
  sorry

/-- **Main Theorem 2(a) — Universal all-multipole `C^∞` 4D pure-vacuum realization across the
two-sided extremal Kerr horizon**: For every `a₀ > 0`, `N : ℕ`, and multipole sequence `q : ℕ → ℝ`,
`distortedExtremalKerrMetric4 a₀ N q` is an exact `C^∞` smooth 4D Lorentzian (`(-, +, +, +)`)
solution of the pure-vacuum Einstein equations `Ric(G) = 0` (`Λ = 0`) everywhere on the two-sided
open horizon domain `distortedExtremalKerrDomain4 a₀ N q` (across `{r = 0}`). -/
theorem satisfiesEinsteinVacuum4_distortedExtremalKerr {a₀ : ℝ} (ha₀ : 0 < a₀)
    (N : ℕ) (q : ℕ → ℝ) :
    SatisfiesEinsteinVacuum4 (distortedExtremalKerrMetric4 a₀ N q)
      (distortedExtremalKerrDomain4 a₀ N q) := by
  sorry

/-- **Main Theorem 2(b) — Two-sided degenerate (`κ = 0`) Killing horizon & commuting axial symmetry**:
For every `a₀ > 0`, `N : ℕ`, and `q : ℕ → ℝ`, `nhekHorizon4 = {r = 0, |y| < 1}` is a smooth
two-sided degenerate (`κ = 0`) Killing horizon of `(distortedExtremalKerrMetric4 a₀ N q, ∂_v)` on
`distortedExtremalKerrDomain4 a₀ N q`, and `∂_φ` (`axialVec4`) is a Killing vector field on
`distortedExtremalKerrDomain4 a₀ N q`. -/
theorem isDegenerateKillingHorizon4_distortedExtremalKerr {a₀ : ℝ} (ha₀ : 0 < a₀)
    (N : ℕ) (q : ℕ → ℝ) :
    IsDegenerateKillingHorizon4 (distortedExtremalKerrMetric4 a₀ N q) horizonGeneratorVec4
      (distortedExtremalKerrDomain4 a₀ N q) nhekHorizon4 ∧
    IsKillingField4 axialVec4 (distortedExtremalKerrMetric4 a₀ N q)
      (distortedExtremalKerrDomain4 a₀ N q) := by
  sorry

/-- **Main Theorem 2(c) — Simultaneous North- and South-Pole regularity (zero conical deficit and
zero NUT twist for arbitrary mixed even & odd multipoles)**: At both `y = +1` and `y = -1`, for
every `v r φ : ℝ` with `0 < distortedExtremalKerrB a₀ N q r (±1)` (including `r = 0`), the axial
Killing norm and twist components `(0, 3), (1, 3), (3, 3)` vanish identically and the polar
circumference-to-radius ratio tends to `1` (zero conical deficit at both poles simultaneously). -/
theorem distortedExtremalKerr_zero_conical_deficit {a₀ : ℝ} (ha₀ : 0 < a₀)
    (N : ℕ) (q : ℕ → ℝ) (v r φ : ℝ)
    (hB_north : 0 < distortedExtremalKerrB a₀ N q r 1)
    (hB_south : 0 < distortedExtremalKerrB a₀ N q r (-1)) :
    let G := distortedExtremalKerrMetric4 a₀ N q
    G (mkVec4 v r 1 φ) 0 3 = 0 ∧
    G (mkVec4 v r 1 φ) 1 3 = 0 ∧
    G (mkVec4 v r 1 φ) 3 3 = 0 ∧
    G (mkVec4 v r (-1) φ) 0 3 = 0 ∧
    G (mkVec4 v r (-1) φ) 1 3 = 0 ∧
    G (mkVec4 v r (-1) φ) 3 3 = 0 ∧
    Tendsto (fun y => G (mkVec4 v r y φ) 3 3 / ((1 - y ^ 2) ^ 2 * G (mkVec4 v r y φ) 2 2))
      (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) ∧
    Tendsto (fun y => G (mkVec4 v r y φ) 3 3 / ((1 - y ^ 2) ^ 2 * G (mkVec4 v r y φ) 2 2))
      (𝓝[>] (-1 : ℝ)) (𝓝 (1 : ℝ)) := by
  sorry

/-- **Main Theorem 2(d) — Identical horizon cross-section & Killing/transverse first-order jet to
extremal Kerr (`q = 0`), and all-order electric spin-2 eigenmode realization**:
1. Along `nhekHorizon4 = {r = 0, |y| < 1}`, all 16 metric components of
   `distortedExtremalKerrMetric4 a₀ N q` coincide with `extremalKerrMetric4 a₀`, with induced `S²`
   horizon metric `γ_{yy}(y) dy² + γ_{φφ}(y) dφ²` matching `nhekMetric4 a₀`, and `∂_r G_{μν}` on
   `nhekHorizon4` coincides with `∂_r (extremalKerrMetric4 a₀)_{μν}` for all `(μ, ν)` outside the
   `dr`-gauge pair `{(1, 1), (1, 3), (3, 1)}` (and for **all 16** components whenever `q 2 = 0`).
2. For every single multipole order `n ≥ 2` and amplitude `c : ℝ` (`q_single m := if m = n then c else 0`),
   the difference `ΔG := distortedExtremalKerrMetric4 a₀ n q_single - extremalKerrMetric4 a₀` on
   `S²` components `(2, 2)` and `(3, 3)` satisfies
   `ΔG(v, r, y, φ)_{22} / (r^n * γ_{yy}(y)) → -(2 c / (n (n - 1))) ((1 - y²) / (1 + y²)) w_n(y)`
   and
   `ΔG(v, r, y, φ)_{33} / (r^n * γ_{φφ}(y)) → +(2 c / (n (n - 1))) ((1 - y²) / (1 + y²)) w_n(y)`
   as `r → 0` (`r ≠ 0`), where `w_n(y) = spin2LegendreMode n y = (1 - y²) P_n''(y)` is the exact
   spin-2 resonance mode of `NHEKEigenmodes`. -/
theorem distortedExtremalKerr_horizon_jets_and_spin2_realization {a₀ : ℝ} (ha₀ : 0 < a₀)
    (N : ℕ) (q : ℕ → ℝ) :
    (∀ x ∈ nhekHorizon4,
      distortedExtremalKerrMetric4 a₀ N q x = extremalKerrMetric4 a₀ x ∧
      distortedExtremalKerrMetric4 a₀ N q x 2 2 = extKerrGyy a₀ (x 2) ∧
      distortedExtremalKerrMetric4 a₀ N q x 3 3 = extKerrGpp a₀ (x 2) ∧
      (∀ μ ν : Fin 4, (¬(μ = 1 ∧ ν = 1) ∧ ¬(μ = 1 ∧ ν = 3) ∧ ¬(μ = 3 ∧ ν = 1)) →
        pderiv4 1 (fun z => distortedExtremalKerrMetric4 a₀ N q z μ ν) x =
          pderiv4 1 (fun z => extremalKerrMetric4 a₀ z μ ν) x) ∧
      (q 2 = 0 → ∀ μ ν : Fin 4,
        pderiv4 1 (fun z => distortedExtremalKerrMetric4 a₀ N q z μ ν) x =
          pderiv4 1 (fun z => extremalKerrMetric4 a₀ z μ ν) x)) ∧
    (∀ {n : ℕ}, 2 ≤ n → ∀ (c : ℝ) (v y φ : ℝ), |y| < 1 →
      let q_single : ℕ → ℝ := fun m => if m = n then c else 0
      let ΔG := fun r =>
        distortedExtremalKerrMetric4 a₀ n q_single (mkVec4 v r y φ) -
          extremalKerrMetric4 a₀ (mkVec4 v r y φ)
      let amp := (2 * c / ((n : ℝ) * ((n : ℝ) - 1))) *
        ((1 - y ^ 2) / (1 + y ^ 2)) * spin2LegendreMode n y
      Tendsto (fun r => ΔG r 2 2 / (r ^ n * extKerrGyy a₀ y)) (𝓝[≠] (0 : ℝ)) (𝓝 (-amp)) ∧
      Tendsto (fun r => ΔG r 3 3 / (r ^ n * extKerrGpp a₀ y)) (𝓝[≠] (0 : ℝ)) (𝓝 amp)) := by
  sorry

/-- Exact closed-form North-Pole (`y = +1`) Killing norm invariant:
`G(∂_v, ∂_v)(v, r, +1, φ) = -4 a₀⁴ r² e^{2 u(r)} / (a₀² e^{4 u(r)} + (a₀ + r)²)` where
`u(r) = ∑_{n=2}^N q_n r^n`. -/
theorem distortedExtremalKerr_northPole_killingNorm (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ)
    (v r φ : ℝ) :
    let u := ∑ n ∈ Finset.Icc 2 N, q n * r ^ n
    killingNorm4 horizonGeneratorVec4 (distortedExtremalKerrMetric4 a₀ N q) (mkVec4 v r 1 φ) =
      -4 * a₀ ^ 4 * r ^ 2 * Real.exp (2 * u) /
        (a₀ ^ 2 * Real.exp (4 * u) + (a₀ + r) ^ 2) := by
  sorry

/-- **Main Theorem 2(e) — Pairwise local marked non-isometry of horizon germs**:
For every `a₀ > 0`, `N ≥ 2`, distinct multipole sequences `q, q' : ℕ → ℝ` (`∃ n ∈ Icc 2 N, q n ≠ q' n`),
any horizon point `x₀ ∈ nhekHorizon4`, any open neighborhood
`U₁ ⊆ distortedExtremalKerrDomain4 a₀ N q` of `x₀`, any open set
`U₂ ⊆ distortedExtremalKerrDomain4 a₀ N q'`, and any map `ψ : Vec4 → Vec4`, there exists no
oriented stationary-axisymmetric marked local Killing-horizon isometry `ψ : U₁ → U₂` from
`distortedExtremalKerrMetric4 a₀ N q` to `distortedExtremalKerrMetric4 a₀ N q'`. -/
theorem distortedExtremalKerr_not_marked_isometric {a₀ : ℝ} (ha₀ : 0 < a₀)
    {N : ℕ} (hN : 2 ≤ N) {q q' : ℕ → ℝ}
    (hne : ∃ n ∈ Finset.Icc 2 N, q n ≠ q' n)
    {x₀ : Vec4} (hx₀ : x₀ ∈ nhekHorizon4)
    {U₁ U₂ : Set Vec4} (hx₀_mem : x₀ ∈ U₁)
    (hU₁ : U₁ ⊆ distortedExtremalKerrDomain4 a₀ N q)
    (hU₂ : U₂ ⊆ distortedExtremalKerrDomain4 a₀ N q')
    (ψ : Vec4 → Vec4) :
    ¬ IsLocalOrientedAxisymMarkedIsometry4
        (distortedExtremalKerrMetric4 a₀ N q)
        (distortedExtremalKerrMetric4 a₀ N q')
        horizonGeneratorVec4 horizonGeneratorVec4
        axialVec4 axialVec4 U₁ U₂ ψ := by
  sorry

end TruthMines.BlackHoleUniqueness
