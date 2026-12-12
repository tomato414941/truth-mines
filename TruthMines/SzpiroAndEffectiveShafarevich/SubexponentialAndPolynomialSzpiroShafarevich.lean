import TruthMines.SzpiroAndEffectiveShafarevich.LinearDiscriminantUniformAbc
import TruthMines.SzpiroAndEffectiveShafarevich.WeierstrassMinimalDiscriminantAndModel

/-!
# Unconditional Sub-Exponential & Polynomial Szpiro Bounds and Effective Shafarevich Theorem

This module combines the degree-independent `|discr F|^{1 + ε}` field-uniform sub-exponential `abc`
theorem (`LinearDiscriminantUniformAbc.lean`), the class-number-free Minkowski `𝓞 K`-integral short
Weierstrass model theorem, and the `2`-torsion splitting-field unramifiedness and Dedekind–Hensel
discriminant bounds (`WeierstrassMinimalDiscriminantAndModel.lean`) to prove two unconditional
elliptic-curve theorems on Mathlib's native `WeierstrassCurve`:

1. **Unconditional Sub-Exponential Szpiro, Frey–`j`-Height & `𝓞 K`-Integral Short Model Theorem
   for Split `2`-Torsion / Frey–Hellegouarch Elliptic Curves**
   (`split_twoTorsion_elliptic_subexponential_szpiro_and_model`,
   `frey_split_twoTorsion_rat_subexponential_szpiro_and_model`,
   `frey_split_twoTorsion_rat_subpower_conductor`):
   For every degree bound `d_max : ℕ` and every `ε > 0`, there exists `C > 0` (depending only on
   `d_max` and `ε`) such that every elliptic curve `W / K` (`[K : ℚ] ≤ d_max`) whose `2`-torsion
   cubic splits over `K` admits an explicit isomorphic `𝓞 K`-integral short Weierstrass model
   `W' = chg • W` (`W'.IsShortNF`, `W'.IsIntegral (𝓞 K)`) with
   `max(h_K(W.j), ellipticLogMinDiscr W, h_K(W'.a₄), h_K(W'.a₆)) ≤ |discr K|^{1 + ε} * exp (C * (R_E * log (log R_E) / log R_E))`
   (`R_E = max (ellipticLogRadConductor W) 16`). Over `ℚ` (`discr ℚ = 1`), this yields an `ε`-free
   universal constant `C₀ > 0` and sub-power bound `≤ C_ε * (∏_{v ∈ ellipticBadPlaces W} N(v))^ε`
   for every `ε > 0`, lowering the exponent on the conductor for split-`2`-torsion / Frey elliptic
   curves over `ℚ` from `1 / 3 + ε` (Stewart–Yu, *Duke Math. J.* 108, 2001; Pasten,
   `arXiv:2609.17390`, Sept 2026, p. 1) down to `o(1)`.

2. **Unconditional Class-Number-Free Polynomial Szpiro & Effective Shafarevich Theorem for General
   Elliptic Curves Over Bounded-Degree Number Fields**
   (`general_elliptic_polynomial_szpiro_and_effective_shafarevich`):
   With **zero** modularity assumption and **zero** `2`-torsion assumption, for every `d_max : ℕ`
   and `ε > 0`, there exists `C > 0` (depending only on `d_max` and `ε`, independent of class
   number `h_K`, regulator `R_K`, and `|S|`) such that for every number field `K` (`[K : ℚ] ≤ d_max`),
   every elliptic curve `W : WeierstrassCurve K` (`[W.IsElliptic]`), and every finite set of places
   `S : Finset (FinitePlace K)` with `ellipticBadPlaces W ⊆ S`, there exists an explicit isomorphic
   `𝓞 K`-integral short Weierstrass model `W' = chg • W` (`W'.IsShortNF`, `W'.IsIntegral (𝓞 K)`)
   satisfying
   `max(h_K(W.j), ellipticLogMinDiscr W, h_K(W'.a₄), h_K(W'.a₆)) ≤ C * |discr K|^{6 + ε} * (∏_{v ∈ S} N(v))^{5 + ε}`,
   improving the doubly-exponential, class-number-dependent effective Shafarevich height bounds of
   Fuchs–von Känel–Wüstholz (*Acta Arithmetica* 148, 2011) and von Känel (*J. Théor. Nombres
   Bordeaux* 26, 2014) to a class-number-free polynomial bound with universal exponents `6 + ε` and
   `5 + ε`.
-/

noncomputable section

open scoped Classical Finset BigOperators NumberField
open NumberField
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential

namespace TruthMines.SzpiroAndEffectiveShafarevich

/-! ## Section 1: Elementary Sub-Exponential Kernel Scaling Lemmas -/

private lemma two_le_log_of_sixteen_le {x : ℝ} (hx : 16 ≤ x) : 2 ≤ Real.log x := by
  have hexp2_le16 : Real.exp 2 ≤ 16 := by
    have h4 : Real.exp 2 = (Real.exp (1 / 2 : ℝ)) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two 4).trans (by norm_num)
  rw [Real.le_log_iff_exp_le (by linarith)]
  exact hexp2_le16.trans hx

private lemma half_le_log_log_of_sixteen_le {x : ℝ} (hx : 16 ≤ x) :
    1 / 2 ≤ Real.log (Real.log x) := by
  have hlog_ge2 : 2 ≤ Real.log x := two_le_log_of_sixteen_le hx
  have hlog2_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact exp_half_le_two
  exact hlog2_ge_half.trans (Real.log_le_log (by norm_num) hlog_ge2)

/-- For any `A, B ≥ 16` with `A ≤ 2 * B`,
`A * log (log A) / log A ≤ 8 * (B * log (log B) / log B)`. -/
private lemma psi_le_eight_mul_psi_of_le_two_mul {A B : ℝ}
    (hA : 16 ≤ A) (hB : 16 ≤ B) (hAB : A ≤ 2 * B) :
    A * Real.log (Real.log A) / Real.log A ≤
      8 * (B * Real.log (Real.log B) / Real.log B) := by
  have hlogA_ge2 : 2 ≤ Real.log A := two_le_log_of_sixteen_le hA
  have hlogB_ge2 : 2 ≤ Real.log B := two_le_log_of_sixteen_le hB
  have hllB_ge_half : 1 / 2 ≤ Real.log (Real.log B) := half_le_log_log_of_sixteen_le hB
  have hΨB_ge2 : 2 ≤ B * Real.log (Real.log B) / Real.log B :=
    two_le_W_mul_log_log_div_log hB
  rcases le_or_gt (A ^ 2) B with hsq | hgt
  · have hratioA_le1 : Real.log (Real.log A) / Real.log A ≤ 1 := by
      rw [div_le_one (by linarith)]
      have h := self_le_exp (Real.log (Real.log A))
      rwa [Real.exp_log (by linarith)] at h
    have hΨA_le_A : A * Real.log (Real.log A) / Real.log A ≤ A := by
      rw [mul_div_assoc]
      calc
        A * (Real.log (Real.log A) / Real.log A)
          ≤ A * 1 := mul_le_mul_of_nonneg_left hratioA_le1 (by linarith)
        _ = A := mul_one A
    have hA_le_sqrtB : A ≤ Real.sqrt B := by
      have h1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by linarith)] at h1
    have hlogB_le_sqrtB : Real.log B ≤ Real.sqrt B :=
      log_le_sqrt_of_one_le (by linarith)
    have hA_mul_logB : A * Real.log B ≤ 2 * (B * Real.log (Real.log B)) := by
      calc
        A * Real.log B
          ≤ Real.sqrt B * Real.sqrt B :=
            mul_le_mul hA_le_sqrtB hlogB_le_sqrtB (by linarith) (Real.sqrt_nonneg B)
        _ = B := Real.mul_self_sqrt (by linarith)
        _ = B * 1 := (mul_one B).symm
        _ ≤ B * (2 * Real.log (Real.log B)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = 2 * (B * Real.log (Real.log B)) := by ring
    have hA_le_2ΨB : A ≤ 2 * (B * Real.log (Real.log B) / Real.log B) := by
      rw [mul_div_assoc', le_div_iff₀ (by linarith)]
      exact hA_mul_logB
    linarith [hΨA_le_A, hA_le_2ΨB, hΨB_ge2]
  · have hlogB_le_2logA : Real.log B ≤ 2 * Real.log A := by
      have h := Real.log_le_log (by linarith) hgt.le
      rw [Real.log_pow] at h
      push_cast at h
      linarith
    have hA_le_Bsq : A ≤ B ^ 2 := by nlinarith
    have hlogA_le_2logB : Real.log A ≤ 2 * Real.log B := by
      have h := Real.log_le_log (by linarith) hA_le_Bsq
      rw [Real.log_pow] at h
      push_cast at h
      linarith
    have hllA_le : Real.log (Real.log A) ≤ 2 * Real.log (Real.log B) := by
      have h1 := Real.log_le_log (by linarith) hlogA_le_2logB
      rw [Real.log_mul (by norm_num) (by linarith)] at h1
      have hlog2_le_llB : Real.log 2 ≤ Real.log (Real.log B) :=
        Real.log_le_log (by norm_num) hlogB_ge2
      linarith
    have hnum_le : A * Real.log (Real.log A) ≤ 4 * (B * Real.log (Real.log B)) := by
      have hllA_nn : 0 ≤ Real.log (Real.log A) := by
        have := half_le_log_log_of_sixteen_le hA; linarith
      calc
        A * Real.log (Real.log A)
          ≤ (2 * B) * (2 * Real.log (Real.log B)) :=
            mul_le_mul hAB hllA_le hllA_nn (by linarith)
        _ = 4 * (B * Real.log (Real.log B)) := by ring
    rw [div_le_iff₀ (by linarith)]
    calc
      A * Real.log (Real.log A)
        ≤ 4 * (B * Real.log (Real.log B)) := hnum_le
      _ = (8 * (B * Real.log (Real.log B) / Real.log B)) * ((1 / 2) * Real.log B) := by
          field_simp [(by linarith : Real.log B ≠ 0)]; ring
      _ ≤ (8 * (B * Real.log (Real.log B) / Real.log B)) * Real.log A :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)

/-- For every `B ≥ 16`, `B ≤ exp (2 * (B * log (log B) / log B))`. -/
private lemma self_le_exp_two_mul_psi {B : ℝ} (hB : 16 ≤ B) :
    B ≤ Real.exp (2 * (B * Real.log (Real.log B) / Real.log B)) := by
  have hlogB_ge2 : 2 ≤ Real.log B := two_le_log_of_sixteen_le hB
  have hllB_ge_half : 1 / 2 ≤ Real.log (Real.log B) := half_le_log_log_of_sixteen_le hB
  have hlogB_le_sqrtB : Real.log B ≤ Real.sqrt B := log_le_sqrt_of_one_le (by linarith)
  have hsq : Real.log B * Real.log B ≤ 2 * B * Real.log (Real.log B) := by
    calc
      Real.log B * Real.log B
        ≤ Real.sqrt B * Real.sqrt B :=
          mul_le_mul hlogB_le_sqrtB hlogB_le_sqrtB (by linarith) (Real.sqrt_nonneg B)
      _ = B * 1 := by rw [Real.mul_self_sqrt (by linarith), mul_one]
      _ ≤ B * (2 * Real.log (Real.log B)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = 2 * B * Real.log (Real.log B) := by ring
  have hlog_le : Real.log B ≤ 2 * (B * Real.log (Real.log B) / Real.log B) := by
    rw [mul_div_assoc', le_div_iff₀ (by linarith)]
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rwa [Real.exp_log (by linarith)] at hexp

/-! ## Section 2: Unconditional Sub-Exponential Szpiro & Frey-Height Theorems -/

universe u

/-- **Unconditional Sub-Exponential Szpiro, Frey–`j`-Height & Class-Number-Free `𝓞 K`-Integral
Short Model Theorem for Split `2`-Torsion Elliptic Curves Over Bounded-Degree Number Fields**:
For every degree bound `d_max : ℕ` and every `ε > 0`, there exists an explicit constant `C > 0`
(depending **only on `d_max` and `ε`**, with zero dependence on class number `h_K` or regulator
`R_K`) such that for every algebraic number field `K` with `Module.finrank ℚ K ≤ d_max` and every
elliptic curve `W : WeierstrassCurve K` (`[W.IsElliptic]`) whose `2`-torsion polynomial splits
over `K` (`W.twoTorsionPolynomial.toPoly.Splits`), there exists an explicit `K`-isomorphic short
Weierstrass model `W' = chg • W` with global `𝓞 K`-integral coefficients (`W'.IsShortNF` and
`W'.IsIntegral (𝓞 K)`) satisfying
`max (max (h_K(W.j)) (ellipticLogMinDiscr W)) (max (h_K(W'.a₄)) (h_K(W'.a₆))) ≤ |discr K|^{1 + ε} * exp (C * (R_E * log (log R_E) / log R_E))`,
where `R_E = max (ellipticLogRadConductor W) 16`. -/
theorem split_twoTorsion_elliptic_subexponential_szpiro_and_model
    (d_max : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type u) [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ (W : WeierstrassCurve K) [W.IsElliptic],
          W.twoTorsionPolynomial.toPoly.Splits →
          let R_E : ℝ := max (ellipticLogRadConductor W) 16
          ∃ (chg : WeierstrassCurve.VariableChange K) (W' : WeierstrassCurve K),
            chg • W = W' ∧
            W'.IsShortNF ∧
            W'.IsIntegral (𝓞 K) ∧
            max (max (absoluteLogHeight W.j) (ellipticLogMinDiscr W))
              (max (absoluteLogHeight W'.a₄) (absoluteLogHeight W'.a₆)) ≤
                |(NumberField.discr K : ℝ)| ^ (1 + ε) *
                  Real.exp (C * (R_E * Real.log (Real.log R_E) / Real.log R_E)) := by
  have hε_half : 0 < ε / 2 := by linarith
  let κ : ℝ := linearUniformAbcConst d_max (ε / 2)
  have hκ_pos : 0 < κ := linearUniformAbcConst_pos d_max hε_half
  let C : ℝ := 8 * κ + 79 + 3 / ε
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, ?_⟩
  intro K _ _ hdeg W _ hsp
  dsimp only
  set R_E : ℝ := max (ellipticLogRadConductor W) 16
  have hRE_ge16 : 16 ≤ R_E := le_max_right _ _
  set Ψ_E : ℝ := R_E * Real.log (Real.log R_E) / Real.log R_E
  have hΨE_ge2 : 2 ≤ Ψ_E := two_le_W_mul_log_log_div_log hRE_ge16
  have hn_ge1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) :=
    Nat.one_le_cast.mpr (finrank_rat_pos K)
  have hDK_ge1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hDK_pos : 0 < |(NumberField.discr K : ℝ)| := zero_lt_one.trans_le hDK_ge1
  obtain ⟨lam, hlam0, hlam1, _, hj_le, hrad_le⟩ :=
    split_twoTorsion_crossRatio_exists W hsp
  set R_0 : ℝ := max (logarithmicRadical lam) 16
  have hR0_ge16 : 16 ≤ R_0 := le_max_right _ _
  have hlog2_le1 : Real.log (2 : ℝ) ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hR0_le_2RE : R_0 ≤ 2 * R_E := by
    have hcond_le : ellipticLogRadConductor W ≤ R_E := le_max_left _ _
    exact max_le (by linarith) (by linarith)
  have hΨ0_le :
      R_0 * Real.log (Real.log R_0) / Real.log R_0 ≤ 8 * Ψ_E :=
    psi_le_eight_mul_psi_of_le_two_mul hR0_ge16 hRE_ge16 hR0_le_2RE
  have habc := linear_discriminant_uniform_abc_bound d_max hε_half hdeg hlam0 hlam1
  dsimp only at habc
  have hlam_height :
      absoluteLogHeight lam ≤
        |(NumberField.discr K : ℝ)| ^ (1 + ε / 2) * Real.exp (8 * κ * Ψ_E) := by
    have h1 : absoluteLogHeight lam ≤ (Module.finrank ℚ K : ℝ) * absoluteLogHeight lam := by
      have hnn : 0 ≤ absoluteLogHeight lam := absoluteLogHeight_nonneg lam
      nlinarith
    have hexp_le :
        Real.exp (κ * (R_0 * Real.log (Real.log R_0) / Real.log R_0)) ≤
          Real.exp (8 * κ * Ψ_E) :=
      Real.exp_le_exp.mpr (by nlinarith [hΨ0_le, hκ_pos])
    exact h1.trans (habc.trans (mul_le_mul_of_nonneg_left hexp_le
      (Real.rpow_nonneg (abs_nonneg _) _)))
  obtain ⟨chg, W', hchg, hshort, hint, hmod⟩ := exists_integral_shortNF_model_height_le W
  have hmin := ellipticLogMinDiscr_le_j_add_conductor W
  have hlogD_nn : 0 ≤ Real.log |(NumberField.discr K : ℝ)| := Real.log_nonneg hDK_ge1
  have hdiv_logD :
      3 * Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ) ≤
        3 * Real.log |(NumberField.discr K : ℝ)| :=
    div_le_self (by positivity) hn_ge1
  have hcond_le_RE : ellipticLogRadConductor W ≤ R_E := le_max_left _ _
  have h_all_linear :
      max (max (absoluteLogHeight W.j) (ellipticLogMinDiscr W))
        (max (absoluteLogHeight W'.a₄) (absoluteLogHeight W'.a₆)) ≤
          3 * Real.log |(NumberField.discr K : ℝ)| +
            39 * absoluteLogHeight lam + 12 * R_E + 102 := by
    have hlam_nn : 0 ≤ absoluteLogHeight lam := absoluteLogHeight_nonneg lam
    have hj_nn : 0 ≤ absoluteLogHeight W.j := absoluteLogHeight_nonneg W.j
    have hmin_nn : 0 ≤ ellipticLogMinDiscr W := ellipticLogMinDiscr_nonneg W
    refine max_le (max_le ?_ ?_) ?_
    · linarith
    · linarith
    · linarith
  -- Absorb all four terms into `B₀ = |discr K|^{1 + ε} * exp ((8 * κ + 2) * Ψ_E)`
  let B₀ : ℝ := |(NumberField.discr K : ℝ)| ^ (1 + ε) * Real.exp ((8 * κ + 2) * Ψ_E)
  have hDK_pow_ge1 : 1 ≤ |(NumberField.discr K : ℝ)| ^ (1 + ε) :=
    Real.one_le_rpow hDK_ge1 (by linarith)
  have hexp_base_ge1 : 1 ≤ Real.exp ((8 * κ + 2) * Ψ_E) :=
    Real.one_le_exp (by nlinarith)
  have hB₀_ge1 : 1 ≤ B₀ := one_le_mul_of_one_le_of_one_le hDK_pow_ge1 hexp_base_ge1
  have hterm1 : 3 * Real.log |(NumberField.discr K : ℝ)| ≤ (6 / ε) * B₀ := by
    have hlog_le := log_le_inv_mul_rpow hε_half hDK_ge1
    have hrw : (1 / (ε / 2)) = 2 / ε := by field_simp [hε.ne']
    rw [hrw] at hlog_le
    have hpow_le :
        |(NumberField.discr K : ℝ)| ^ (ε / 2) ≤ |(NumberField.discr K : ℝ)| ^ (1 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hDK_ge1 (by linarith)
    calc
      3 * Real.log |(NumberField.discr K : ℝ)|
        ≤ 3 * ((2 / ε) * |(NumberField.discr K : ℝ)| ^ (ε / 2)) :=
          mul_le_mul_of_nonneg_left hlog_le (by norm_num)
      _ = (6 / ε) * (|(NumberField.discr K : ℝ)| ^ (ε / 2) * 1) := by ring
      _ ≤ (6 / ε) * B₀ :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hpow_le hexp_base_ge1 zero_le_one (Real.rpow_nonneg (abs_nonneg _) _))
            (by positivity)
  have hterm2 : 39 * absoluteLogHeight lam ≤ 39 * B₀ := by
    have hpow_le :
        |(NumberField.discr K : ℝ)| ^ (1 + ε / 2) ≤ |(NumberField.discr K : ℝ)| ^ (1 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hDK_ge1 (by linarith)
    have hexp_le : Real.exp (8 * κ * Ψ_E) ≤ Real.exp ((8 * κ + 2) * Ψ_E) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hprod_le :
        |(NumberField.discr K : ℝ)| ^ (1 + ε / 2) * Real.exp (8 * κ * Ψ_E) ≤ B₀ :=
      mul_le_mul hpow_le hexp_le (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) _)
    exact mul_le_mul_of_nonneg_left (hlam_height.trans hprod_le) (by norm_num)
  have hterm3 : 12 * R_E ≤ 12 * B₀ := by
    have hRE_exp : R_E ≤ Real.exp (2 * Ψ_E) := self_le_exp_two_mul_psi hRE_ge16
    have hexp_le : Real.exp (2 * Ψ_E) ≤ Real.exp ((8 * κ + 2) * Ψ_E) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hRE_B₀ : R_E ≤ B₀ := by
      calc
        R_E ≤ 1 * Real.exp ((8 * κ + 2) * Ψ_E) := by linarith [hRE_exp.trans hexp_le]
        _ ≤ B₀ := mul_le_mul_of_nonneg_right hDK_pow_ge1 (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_left hRE_B₀ (by norm_num)
  have hterm4 : (102 : ℝ) ≤ 102 * B₀ := by linarith
  have hfactor_exp : 153 + 6 / ε ≤ Real.exp ((77 + 3 / ε) * Ψ_E) := by
    have hlin : 153 + 6 / ε ≤ (77 + 3 / ε) * Ψ_E := by
      have hdiv_eq : 6 / ε = 2 * (3 / ε) := by ring
      have h1 : 153 + 6 / ε ≤ (77 + 3 / ε) * 2 := by linarith [hdiv_eq]
      have h2 : (77 + 3 / ε) * 2 ≤ (77 + 3 / ε) * Ψ_E :=
        mul_le_mul_of_nonneg_left hΨE_ge2 (by positivity)
      exact h1.trans h2
    exact hlin.trans (self_le_exp _)
  refine ⟨chg, W', hchg, hshort, hint, ?_⟩
  calc
    max (max (absoluteLogHeight W.j) (ellipticLogMinDiscr W))
        (max (absoluteLogHeight W'.a₄) (absoluteLogHeight W'.a₆))
      ≤ (153 + 6 / ε) * B₀ := by linarith [h_all_linear, hterm1, hterm2, hterm3, hterm4]
    _ ≤ Real.exp ((77 + 3 / ε) * Ψ_E) * B₀ :=
        mul_le_mul_of_nonneg_right hfactor_exp (zero_le_one.trans hB₀_ge1)
    _ = |(NumberField.discr K : ℝ)| ^ (1 + ε) *
          (Real.exp ((77 + 3 / ε) * Ψ_E) * Real.exp ((8 * κ + 2) * Ψ_E)) := by
        dsimp only [B₀]; ring
    _ = |(NumberField.discr K : ℝ)| ^ (1 + ε) * Real.exp (C * Ψ_E) := by
        rw [← Real.exp_add]
        congr 2
        dsimp only [C]; ring

/-- **Unconditional `ε`-Free Sub-Exponential Szpiro & Frey-Height Theorem Over `ℚ`**:
There exists an explicit universal constant `C₀ > 0` such that for every elliptic curve
`W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) whose `2`-torsion polynomial splits over `ℚ`
(`W.twoTorsionPolynomial.toPoly.Splits`, including every Frey–Hellegouarch elliptic curve over `ℚ`),
there exists an explicit `ℚ`-isomorphic `𝓞 ℚ`-integral short Weierstrass model `W' = chg • W`
(`W'.IsShortNF`, `W'.IsIntegral (𝓞 ℚ)`) satisfying
`max (max (h(W.j)) (ellipticLogMinDiscr W)) (max (h(W'.a₄)) (h(W'.a₆))) ≤ exp (C₀ * (R_E * log (log R_E) / log R_E))`,
where `R_E = max (ellipticLogRadConductor W) 16`. -/
theorem frey_split_twoTorsion_rat_subexponential_szpiro_and_model :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
        W.twoTorsionPolynomial.toPoly.Splits →
        let R_E : ℝ := max (ellipticLogRadConductor W) 16
        ∃ (chg : WeierstrassCurve.VariableChange ℚ) (W' : WeierstrassCurve ℚ),
          chg • W = W' ∧
          W'.IsShortNF ∧
          W'.IsIntegral (𝓞 ℚ) ∧
          max (max (absoluteLogHeight W.j) (ellipticLogMinDiscr W))
            (max (absoluteLogHeight W'.a₄) (absoluteLogHeight W'.a₆)) ≤
              Real.exp (C₀ * (R_E * Real.log (Real.log R_E) / Real.log R_E)) := by
  obtain ⟨C₀, hC₀_pos, hmain⟩ :=
    split_twoTorsion_elliptic_subexponential_szpiro_and_model.{0} 1 zero_lt_one
  refine ⟨C₀, hC₀_pos, ?_⟩
  intro W _ hsp
  have hdeg : Module.finrank ℚ ℚ ≤ 1 := (Module.finrank_self ℚ).le
  obtain ⟨chg, W', hchg, hshort, hint, hbound⟩ := hmain ℚ hdeg W hsp
  have hdiscr1 : |(NumberField.discr ℚ : ℝ)| ^ (1 + (1 : ℝ)) = 1 := by
    rw [NumberField.discr_rat]
    norm_num
  rw [hdiscr1, one_mul] at hbound
  exact ⟨chg, W', hchg, hshort, hint, hbound⟩

/-- **Sub-Power `(∏_{v ∈ bad} N(v))^ε` (`N_E^{o(1)}`) Szpiro & Frey-Height Bound Over `ℚ`**:
For every `ε > 0`, there exists an explicit constant `C_ε > 0` such that every elliptic curve
`W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) with `W.twoTorsionPolynomial.toPoly.Splits` admits an
isomorphic `𝓞 ℚ`-integral short Weierstrass model `W' = chg • W` (`W'.IsShortNF`,
`W'.IsIntegral (𝓞 ℚ)`) satisfying
`max (max (h(W.j)) (ellipticLogMinDiscr W)) (max (h(W'.a₄)) (h(W'.a₆))) ≤ C_ε * (∏ v ∈ ellipticBadPlaces W, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ ε`,
improving Stewart–Yu (*Duke Math. J.* 108, 2001) and Pasten (`arXiv:2609.17390`, Sept 2026, p. 1)
from exponent `1 / 3 + ε` on the conductor down to arbitrary `ε > 0` (`o(1)`). -/
theorem frey_split_twoTorsion_rat_subpower_conductor {ε : ℝ} (hε : 0 < ε) :
    ∃ C_ε : ℝ, 0 < C_ε ∧
      ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
        W.twoTorsionPolynomial.toPoly.Splits →
        ∃ (chg : WeierstrassCurve.VariableChange ℚ) (W' : WeierstrassCurve ℚ),
          chg • W = W' ∧
          W'.IsShortNF ∧
          W'.IsIntegral (𝓞 ℚ) ∧
          max (max (absoluteLogHeight W.j) (ellipticLogMinDiscr W))
            (max (absoluteLogHeight W'.a₄) (absoluteLogHeight W'.a₆)) ≤
              C_ε *
                (∏ v ∈ ellipticBadPlaces W,
                  (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ ε := by
  obtain ⟨C₀, hC₀_pos, hsubexp⟩ := frey_split_twoTorsion_rat_subexponential_szpiro_and_model
  let W_floor : ℝ := max 16 (Real.exp ((2 * C₀ / ε) ^ 2 + 1))
  have hWf_ge16 : 16 ≤ W_floor := le_max_left _ _
  let C_ε : ℝ := Real.exp (C₀ * W_floor)
  refine ⟨C_ε, Real.exp_pos _, ?_⟩
  intro W _ hsp
  obtain ⟨chg, W', hchg, hshort, hint, hbound⟩ := hsubexp W hsp
  set R_E : ℝ := max (ellipticLogRadConductor W) 16
  have hcond_eq :
      Real.exp (ellipticLogRadConductor W) =
        ∏ v ∈ ellipticBadPlaces W, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    unfold ellipticLogRadConductor siegelLogConductor
    rw [Module.finrank_self ℚ, Nat.cast_one, div_one, Real.exp_sum]
    refine Finset.prod_congr rfl fun v _ => ?_
    have hN_pos : (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast (zero_lt_one.trans
        (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal))
    exact Real.exp_log hN_pos
  have hprod_pos :
      0 < ∏ v ∈ ellipticBadPlaces W, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    rw [← hcond_eq]; exact Real.exp_pos _
  have hexp_ε_eq :
      Real.exp (ε * ellipticLogRadConductor W) =
        (∏ v ∈ ellipticBadPlaces W, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ ε := by
    rw [← hcond_eq, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
  have hcond_nn : 0 ≤ ellipticLogRadConductor W := ellipticLogRadConductor_nonneg W
  refine ⟨chg, W', hchg, hshort, hint, ?_⟩
  rcases le_or_gt (ellipticLogRadConductor W) W_floor with hsmall | hlarge
  · have hRE_le : R_E ≤ W_floor := max_le hsmall hWf_ge16
    have hlogRE_ge2 : 2 ≤ Real.log R_E := two_le_log_of_sixteen_le (le_max_right _ _)
    have hratio_le1 : Real.log (Real.log R_E) / Real.log R_E ≤ 1 := by
      rw [div_le_one (by linarith)]
      have h := self_le_exp (Real.log (Real.log R_E))
      rwa [Real.exp_log (by linarith)] at h
    have hΨ_le : R_E * Real.log (Real.log R_E) / Real.log R_E ≤ W_floor := by
      rw [mul_div_assoc]
      calc
        R_E * (Real.log (Real.log R_E) / Real.log R_E)
          ≤ R_E * 1 := mul_le_mul_of_nonneg_left hratio_le1 (by linarith [le_max_right (ellipticLogRadConductor W) 16])
        _ = R_E := mul_one R_E
        _ ≤ W_floor := hRE_le
    calc
      max (max (absoluteLogHeight W.j) (ellipticLogMinDiscr W))
          (max (absoluteLogHeight W'.a₄) (absoluteLogHeight W'.a₆))
        ≤ C_ε * 1 := by
          rw [mul_one]
          exact hbound.trans (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left hΨ_le hC₀_pos.le))
      _ ≤ C_ε * Real.exp (ε * ellipticLogRadConductor W) :=
          mul_le_mul_of_nonneg_left
            (Real.one_le_exp (mul_nonneg hε.le hcond_nn))
            (Real.exp_pos _).le
      _ = C_ε * (∏ v ∈ ellipticBadPlaces W,
            (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ ε := by rw [hexp_ε_eq]
  · have hRE_eq : R_E = ellipticLogRadConductor W :=
      max_eq_left (hWf_ge16.trans hlarge.le)
    have hexp_le_RE : Real.exp ((2 * C₀ / ε) ^ 2 + 1) ≤ R_E := by
      rw [hRE_eq]; exact (le_max_right 16 _).trans hlarge.le
    have hlogRE_ge : (2 * C₀ / ε) ^ 2 + 1 ≤ Real.log R_E := by
      have h := Real.log_le_log (Real.exp_pos _) hexp_le_RE
      rwa [Real.log_exp] at h
    have hlogRE_ge1 : 1 ≤ Real.log R_E := by
      have : 0 ≤ (2 * C₀ / ε) ^ 2 := sq_nonneg _
      linarith
    have hsqrt_ge : 2 * C₀ / ε ≤ Real.sqrt (Real.log R_E) := by
      have h1 : (2 * C₀ / ε) ^ 2 ≤ Real.log R_E := by linarith
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by positivity)] at h2
    have hsr_pos : 0 < Real.sqrt (Real.log R_E) := Real.sqrt_pos.mpr (by linarith)
    have hll_div :
        Real.log (Real.log R_E) / Real.log R_E ≤ 1 / Real.sqrt (Real.log R_E) := by
      have hsq := log_le_sqrt_of_one_le hlogRE_ge1
      rw [div_le_div_iff₀ (by linarith) hsr_pos, one_mul]
      calc
        Real.log (Real.log R_E) * Real.sqrt (Real.log R_E)
          ≤ Real.sqrt (Real.log R_E) * Real.sqrt (Real.log R_E) :=
            mul_le_mul_of_nonneg_right hsq hsr_pos.le
        _ = Real.log R_E := Real.mul_self_sqrt (by linarith)
    have hC₀_ratio : C₀ * (Real.log (Real.log R_E) / Real.log R_E) ≤ ε := by
      have h1 : 1 / Real.sqrt (Real.log R_E) ≤ ε / (2 * C₀) := by
        rw [div_le_div_iff₀ hsr_pos (by positivity), one_mul]
        have h2 := (div_le_iff₀ hε).mp hsqrt_ge
        linarith
      calc
        C₀ * (Real.log (Real.log R_E) / Real.log R_E)
          ≤ C₀ * (1 / Real.sqrt (Real.log R_E)) :=
            mul_le_mul_of_nonneg_left hll_div hC₀_pos.le
        _ ≤ C₀ * (ε / (2 * C₀)) := mul_le_mul_of_nonneg_left h1 hC₀_pos.le
        _ = ε / 2 := by field_simp [hC₀_pos.ne']
        _ ≤ ε := by linarith
    have hexp_le_ε :
        Real.exp (C₀ * (R_E * Real.log (Real.log R_E) / Real.log R_E)) ≤
          Real.exp (ε * ellipticLogRadConductor W) := by
      apply Real.exp_le_exp.mpr
      have hrw :
          C₀ * (R_E * Real.log (Real.log R_E) / Real.log R_E) =
            (C₀ * (Real.log (Real.log R_E) / Real.log R_E)) * ellipticLogRadConductor W := by
        rw [hRE_eq]; ring
      rw [hrw]
      exact mul_le_mul_of_nonneg_right hC₀_ratio hcond_nn
    have hCε_ge1 : 1 ≤ C_ε := Real.one_le_exp (mul_nonneg hC₀_pos.le (by linarith))
    calc
      max (max (absoluteLogHeight W.j) (ellipticLogMinDiscr W))
          (max (absoluteLogHeight W'.a₄) (absoluteLogHeight W'.a₆))
        ≤ 1 * Real.exp (ε * ellipticLogRadConductor W) := by
          rw [one_mul]; exact hbound.trans hexp_le_ε
      _ ≤ C_ε * Real.exp (ε * ellipticLogRadConductor W) :=
          mul_le_mul_of_nonneg_right hCε_ge1 (Real.exp_pos _).le
      _ = C_ε * (∏ v ∈ ellipticBadPlaces W,
            (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ ε := by rw [hexp_ε_eq]

/-! ## Section 3: Unconditional Class-Number-Free Polynomial Szpiro & Effective Shafarevich Theorem -/

set_option linter.style.haveILetI false in
set_option maxHeartbeats 600000 in
/-- **Unconditional Class-Number-Free Polynomial Szpiro & Effective Shafarevich Theorem for
General Elliptic Curves Over Bounded-Degree Number Fields**:
With **zero** modularity hypothesis and **zero** `2`-torsion hypothesis, for every degree bound
`d_max : ℕ` and every `ε > 0`, there exists an explicit constant `C > 0` (depending **only on
`d_max` and `ε`**, completely independent of the class number `h_K`, unit regulator `R_K`, and
cardinality `|S|`) such that for every algebraic number field `K` with `Module.finrank ℚ K ≤ d_max`,
every elliptic curve `W : WeierstrassCurve K` (`[W.IsElliptic]`), and every finite set of finite
places `S : Finset (FinitePlace K)` outside which `W` has good reduction (`ellipticBadPlaces W ⊆ S`),
there exists an explicit `K`-isomorphic short Weierstrass model `W' = chg • W` with global
`𝓞 K`-integral coefficients (`W'.IsShortNF` and `W'.IsIntegral (𝓞 K)`) satisfying
`max (max (h_K(W.j)) (ellipticLogMinDiscr W)) (max (h_K(W'.a₄)) (h_K(W'.a₆))) ≤ C * |discr K|^{6 + ε} * (∏ v ∈ S, N(v))^{5 + ε}`. -/
theorem general_elliptic_polynomial_szpiro_and_effective_shafarevich
    (d_max : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type u) [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d_max →
        ∀ (W : WeierstrassCurve K) [W.IsElliptic]
          (S : Finset (FinitePlace K)),
          ellipticBadPlaces W ⊆ S →
          ∃ (chg : WeierstrassCurve.VariableChange K) (W' : WeierstrassCurve K),
            chg • W = W' ∧
            W'.IsShortNF ∧
            W'.IsIntegral (𝓞 K) ∧
            max (max (absoluteLogHeight W.j) (ellipticLogMinDiscr W))
              (max (absoluteLogHeight W'.a₄) (absoluteLogHeight W'.a₆)) ≤
                C * |(NumberField.discr K : ℝ)| ^ (6 + ε) *
                  (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (5 + ε) := by
  have hε12 : 0 < ε / 12 := by linarith
  obtain ⟨C_abc, hC_abc_pos, habc⟩ :=
    linear_discriminant_uniform_abc_eps_subexponential (6 * d_max) hε12 hε12
  let P_pref : ℝ :=
    ((6 : ℝ) ^ (216 * d_max ^ 2)) ^ (1 + ε / 12) *
      Real.exp ((ε / 6) * (d_max : ℝ) * Real.log 2)
  have hP_pref_pos : 0 < P_pref := by
    dsimp only [P_pref]
    exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
  let C : ℝ := 78 * C_abc * P_pref + 576 * (d_max : ℝ) + 54 + 15 / ε
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, ?_⟩
  intro K _ _ hdeg W _ S hS
  let n_K : ℕ := Module.finrank ℚ K
  have hnK_ge1 : (1 : ℝ) ≤ (n_K : ℝ) := Nat.one_le_cast.mpr (finrank_rat_pos K)
  have hnK_rpos : (0 : ℝ) < (n_K : ℝ) := finrank_rat_cast_pos K
  have hnK_le_d : (n_K : ℝ) ≤ (d_max : ℝ) := by exact_mod_cast hdeg
  let D_K : ℝ := |(NumberField.discr K : ℝ)|
  have hDK_ge1 : (1 : ℝ) ≤ D_K := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    dsimp only [D_K]
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hDK_pos : 0 < D_K := zero_lt_one.trans_le hDK_ge1
  let N_S : ℝ := ∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  have hv_ge1 : ∀ v : FinitePlace K, (1 : ℝ) ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
    fun v => by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
  have hNS_ge1 : 1 ≤ N_S := by
    have hnat : 1 ≤ ∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal :=
      Finset.one_le_prod fun v _ =>
        (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
    have hcast : ((1 : ℕ) : ℝ) ≤ ((∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [N_S, Nat.cast_prod] using hcast
  have hNS_pos : 0 < N_S := zero_lt_one.trans_le hNS_ge1
  -- Compare `[K : ℚ] * ellipticLogRadConductor W` against `log N_S`
  have hn_cond_le_logNS : (n_K : ℝ) * ellipticLogRadConductor W ≤ Real.log N_S := by
    have hcond_sum :
        (n_K : ℝ) * ellipticLogRadConductor W =
          ∑ v ∈ ellipticBadPlaces W, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      unfold ellipticLogRadConductor siegelLogConductor
      exact mul_div_cancel₀ _ hnK_rpos.ne'
    have hlog_prod :
        Real.log N_S = ∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      dsimp only [N_S]
      exact Real.log_prod fun v _ => (zero_lt_one.trans_le (hv_ge1 v)).ne'
    rw [hcond_sum, hlog_prod]
    exact Finset.sum_le_sum_of_subset_of_nonneg hS fun v _ _ =>
      Real.log_nonneg (hv_ge1 v)
  have hcond_le_logNS : ellipticLogRadConductor W ≤ Real.log N_S := by
    have hnn : 0 ≤ ellipticLogRadConductor W := ellipticLogRadConductor_nonneg W
    have h1 : ellipticLogRadConductor W ≤ (n_K : ℝ) * ellipticLogRadConductor W := by
      nlinarith
    exact h1.trans hn_cond_le_logNS
  have hexp5_cond_le :
      Real.exp (5 * (n_K : ℝ) * ellipticLogRadConductor W) ≤ N_S ^ (5 : ℝ) := by
    have h1 : 5 * (n_K : ℝ) * ellipticLogRadConductor W ≤ 5 * Real.log N_S := by
      linarith [hn_cond_le_logNS]
    calc
      Real.exp (5 * (n_K : ℝ) * ellipticLogRadConductor W)
        ≤ Real.exp (5 * Real.log N_S) := Real.exp_le_exp.mpr h1
      _ = N_S ^ (5 : ℝ) := by
          rw [Real.rpow_def_of_pos hNS_pos, mul_comm]
  -- Extract the `2`-torsion splitting field `L / K` (`1 ≤ [L : K] ≤ 6`) and cross-ratio `lam ∈ L`
  obtain ⟨L, hFieldL, hNFL, hAlgKL, _, hm_le6, hmul_deg,
      lam, hlam0, hlam1, _, hjL_le, hrad_lam, hdiscr_L⟩ :=
    exists_twoTorsion_splitting_extension W
  letI : Field L := hFieldL
  letI : NumberField L := hNFL
  letI : Algebra K L := hAlgKL
  have hdegL : Module.finrank ℚ L ≤ 6 * d_max := by
    rw [hmul_deg]
    have : n_K * Module.finrank K L ≤ d_max * 6 := Nat.mul_le_mul hdeg hm_le6
    linarith
  have hnL_cast_le : (Module.finrank ℚ L : ℝ) ≤ 6 * (d_max : ℝ) := by
    exact_mod_cast hdegL
  -- Apply `linear_discriminant_uniform_abc_eps_subexponential` to `lam ∈ L \ {0, 1}`
  have habc_lam := habc L hdegL lam hlam0 hlam1
  -- Bound `|discr L|^{1 + ε / 12}`
  have hdiscrL_le_base :
      |(NumberField.discr L : ℝ)| ≤
        (6 : ℝ) ^ (216 * d_max ^ 2) * D_K ^ (6 : ℝ) * N_S ^ (5 : ℝ) := by
    have h6_pow : (6 : ℝ) ^ (216 * n_K ^ 2) ≤ (6 : ℝ) ^ (216 * d_max ^ 2) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 216 (Nat.pow_le_pow_left hdeg 2))
    have hDK_pow6 : D_K ^ (6 : ℕ) = D_K ^ (6 : ℝ) := (Real.rpow_natCast D_K 6).symm
    calc
      |(NumberField.discr L : ℝ)|
        ≤ (6 : ℝ) ^ (216 * n_K ^ 2) * D_K ^ (6 : ℕ) *
            Real.exp (5 * (n_K : ℝ) * ellipticLogRadConductor W) := hdiscr_L
      _ = (6 : ℝ) ^ (216 * n_K ^ 2) * D_K ^ (6 : ℝ) *
            Real.exp (5 * (n_K : ℝ) * ellipticLogRadConductor W) := by rw [hDK_pow6]
      _ ≤ (6 : ℝ) ^ (216 * d_max ^ 2) * D_K ^ (6 : ℝ) * N_S ^ (5 : ℝ) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right h6_pow (Real.rpow_nonneg hDK_pos.le _))
            hexp5_cond_le (Real.exp_pos _).le
            (mul_nonneg (by positivity) (Real.rpow_nonneg hDK_pos.le _))
  have hdiscrL_rpow_le :
      |(NumberField.discr L : ℝ)| ^ (1 + ε / 12) ≤
        ((6 : ℝ) ^ (216 * d_max ^ 2)) ^ (1 + ε / 12) *
          D_K ^ (6 + ε / 2) * N_S ^ (5 + ε / 2) := by
    have hrpow :=
      Real.rpow_le_rpow (abs_nonneg _) hdiscrL_le_base (by linarith : 0 ≤ 1 + ε / 12)
    have hmul1 :
        ((6 : ℝ) ^ (216 * d_max ^ 2) * D_K ^ (6 : ℝ) * N_S ^ (5 : ℝ)) ^ (1 + ε / 12) =
          ((6 : ℝ) ^ (216 * d_max ^ 2)) ^ (1 + ε / 12) *
            (D_K ^ (6 : ℝ)) ^ (1 + ε / 12) * (N_S ^ (5 : ℝ)) ^ (1 + ε / 12) := by
      rw [Real.mul_rpow (mul_nonneg (by positivity) (Real.rpow_nonneg hDK_pos.le _))
            (Real.rpow_nonneg hNS_pos.le _),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hDK_pos.le _)]
    rw [hmul1, ← Real.rpow_mul hDK_pos.le, ← Real.rpow_mul hNS_pos.le] at hrpow
    have hexp_DK : (6 : ℝ) * (1 + ε / 12) = 6 + ε / 2 := by ring
    have hexp_NS : (5 : ℝ) * (1 + ε / 12) ≤ 5 + ε / 2 := by linarith
    rw [hexp_DK] at hrpow
    exact hrpow.trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hNS_ge1 hexp_NS)
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hDK_pos.le _)))
  -- Bound `exp ((ε / 12) * logarithmicRadical lam)`
  have hexp_rad_le :
      Real.exp ((ε / 12) * logarithmicRadical lam) ≤
        Real.exp ((ε / 6) * (d_max : ℝ) * Real.log 2) * N_S ^ (ε / 2) := by
    have hlog2_nn : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    have hrad_ub :
        logarithmicRadical lam ≤ Real.log N_S + 2 * (d_max : ℝ) * Real.log 2 := by
      calc
        logarithmicRadical lam
          ≤ (n_K : ℝ) * (ellipticLogRadConductor W + 2 * Real.log 2) := hrad_lam
        _ = (n_K : ℝ) * ellipticLogRadConductor W + 2 * (n_K : ℝ) * Real.log 2 := by ring
        _ ≤ Real.log N_S + 2 * (d_max : ℝ) * Real.log 2 :=
            add_le_add hn_cond_le_logNS
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hnK_le_d (by norm_num)) hlog2_nn)
    have hmul_ε :
        (ε / 12) * logarithmicRadical lam ≤
          (ε / 6) * (d_max : ℝ) * Real.log 2 + (ε / 12) * Real.log N_S := by
      nlinarith
    calc
      Real.exp ((ε / 12) * logarithmicRadical lam)
        ≤ Real.exp ((ε / 6) * (d_max : ℝ) * Real.log 2 + (ε / 12) * Real.log N_S) :=
          Real.exp_le_exp.mpr hmul_ε
      _ = Real.exp ((ε / 6) * (d_max : ℝ) * Real.log 2) * N_S ^ (ε / 12) := by
          rw [Real.exp_add, Real.rpow_def_of_pos hNS_pos, mul_comm (Real.log N_S)]
      _ ≤ Real.exp ((ε / 6) * (d_max : ℝ) * Real.log 2) * N_S ^ (ε / 2) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hNS_ge1 (by linarith))
            (Real.exp_pos _).le
  -- Combine into `[L : ℚ] * h_L(lam) ≤ C_abc * P_pref * D_K^{6 + ε} * N_S^{5 + ε}`
  let M_main : ℝ := D_K ^ (6 + ε) * N_S ^ (5 + ε)
  have hDK_main_ge1 : 1 ≤ D_K ^ (6 + ε) := Real.one_le_rpow hDK_ge1 (by linarith)
  have hNS_main_ge1 : 1 ≤ N_S ^ (5 + ε) := Real.one_le_rpow hNS_ge1 (by linarith)
  have hM_main_ge1 : 1 ≤ M_main := one_le_mul_of_one_le_of_one_le hDK_main_ge1 hNS_main_ge1
  have hnL_hlam_le :
      (Module.finrank ℚ L : ℝ) * absoluteLogHeight lam ≤ C_abc * P_pref * M_main := by
    have hprod_le :
        |(NumberField.discr L : ℝ)| ^ (1 + ε / 12) *
            Real.exp ((ε / 12) * logarithmicRadical lam) ≤
          P_pref * M_main := by
      calc
        |(NumberField.discr L : ℝ)| ^ (1 + ε / 12) *
            Real.exp ((ε / 12) * logarithmicRadical lam)
          ≤ (((6 : ℝ) ^ (216 * d_max ^ 2)) ^ (1 + ε / 12) *
              D_K ^ (6 + ε / 2) * N_S ^ (5 + ε / 2)) *
              (Real.exp ((ε / 6) * (d_max : ℝ) * Real.log 2) * N_S ^ (ε / 2)) :=
            mul_le_mul hdiscrL_rpow_le hexp_rad_le (Real.exp_pos _).le
              (mul_nonneg
                (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hDK_pos.le _))
                (Real.rpow_nonneg hNS_pos.le _))
        _ = P_pref * (D_K ^ (6 + ε / 2) * (N_S ^ (5 + ε / 2) * N_S ^ (ε / 2))) := by
            dsimp only [P_pref]; ring
        _ = P_pref * (D_K ^ (6 + ε / 2) * N_S ^ (5 + ε)) := by
            rw [← Real.rpow_add hNS_pos]
            congr 3; ring
        _ ≤ P_pref * M_main :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le hDK_ge1 (by linarith))
                (Real.rpow_nonneg hNS_pos.le _))
              hP_pref_pos.le
    calc
      (Module.finrank ℚ L : ℝ) * absoluteLogHeight lam
        ≤ C_abc * (|(NumberField.discr L : ℝ)| ^ (1 + ε / 12) *
            Real.exp ((ε / 12) * logarithmicRadical lam)) := by
          have hrw :
              C_abc * |(NumberField.discr L : ℝ)| ^ (1 + ε / 12) *
                Real.exp ((ε / 12) * logarithmicRadical lam) =
              C_abc * (|(NumberField.discr L : ℝ)| ^ (1 + ε / 12) *
                Real.exp ((ε / 12) * logarithmicRadical lam)) := by ring
          exact habc_lam.trans_eq hrw
      _ ≤ C_abc * (P_pref * M_main) := mul_le_mul_of_nonneg_left hprod_le hC_abc_pos.le
      _ = C_abc * P_pref * M_main := by ring
  -- Descend `h_L(algebraMap K L W.j)` to `h_K(W.j)` via `absoluteLogHeight_le_baseChange`
  have hjK_le :
      absoluteLogHeight W.j ≤
        (26 * C_abc * P_pref + 192 * (d_max : ℝ)) * M_main := by
    have hdesc := absoluteLogHeight_le_baseChange (L := L) W.j
    have hnL_nn : (0 : ℝ) ≤ (Module.finrank ℚ L : ℝ) := Nat.cast_nonneg _
    have hstep1 :
        absoluteLogHeight W.j ≤
          26 * ((Module.finrank ℚ L : ℝ) * absoluteLogHeight lam) +
            32 * (Module.finrank ℚ L : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hjL_le (mul_nonneg zero_le_two hnL_nn)
      linarith [hdesc, hm]
    have hstep2 : 32 * (Module.finrank ℚ L : ℝ) ≤ 192 * (d_max : ℝ) * M_main := by
      calc
        32 * (Module.finrank ℚ L : ℝ)
          ≤ 32 * (6 * (d_max : ℝ)) := mul_le_mul_of_nonneg_left hnL_cast_le (by norm_num)
        _ = 192 * (d_max : ℝ) * 1 := by ring
        _ ≤ 192 * (d_max : ℝ) * M_main :=
            mul_le_mul_of_nonneg_left hM_main_ge1 (by positivity)
    linarith [hstep1, hnL_hlam_le, hstep2]
  -- Extract the class-number-free `𝓞 K`-integral short Weierstrass model `W' = chg • W`
  obtain ⟨chg, W', hchg, hshort, hint, hmod⟩ := exists_integral_shortNF_model_height_le W
  have hmin := ellipticLogMinDiscr_le_j_add_conductor W
  have hdiv_logD :
      3 * Real.log D_K / (n_K : ℝ) ≤ 3 * Real.log D_K :=
    div_le_self (mul_nonneg (by norm_num) (Real.log_nonneg hDK_ge1)) hnK_ge1
  have hlogDK_le : 3 * Real.log D_K ≤ (3 / ε) * M_main := by
    have h := log_le_inv_mul_rpow hε hDK_ge1
    have hpow_le : D_K ^ ε ≤ D_K ^ (6 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hDK_ge1 (by linarith)
    calc
      3 * Real.log D_K
        ≤ 3 * ((1 / ε) * D_K ^ ε) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = (3 / ε) * (D_K ^ ε * 1) := by ring
      _ ≤ (3 / ε) * M_main :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hpow_le hNS_main_ge1 zero_le_one (Real.rpow_nonneg hDK_pos.le _))
            (by positivity)
  have hlogNS_le : 12 * Real.log N_S ≤ (12 / ε) * M_main := by
    have h := log_le_inv_mul_rpow hε hNS_ge1
    have hpow_le : N_S ^ ε ≤ N_S ^ (5 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hNS_ge1 (by linarith)
    calc
      12 * Real.log N_S
        ≤ 12 * ((1 / ε) * N_S ^ ε) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = (12 / ε) * (1 * N_S ^ ε) := by ring
      _ ≤ (12 / ε) * M_main :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hDK_main_ge1 hpow_le (Real.rpow_nonneg hNS_pos.le _)
              (Real.rpow_nonneg hDK_pos.le _))
            (by positivity)
  have h54_le : (54 : ℝ) ≤ 54 * M_main := by linarith
  have h_all :
      max (max (absoluteLogHeight W.j) (ellipticLogMinDiscr W))
        (max (absoluteLogHeight W'.a₄) (absoluteLogHeight W'.a₆)) ≤
          3 * Real.log D_K + 3 * absoluteLogHeight W.j + 12 * Real.log N_S + 54 := by
    have hj_nn : 0 ≤ absoluteLogHeight W.j := absoluteLogHeight_nonneg W.j
    have hmin_nn : 0 ≤ ellipticLogMinDiscr W := ellipticLogMinDiscr_nonneg W
    have hlogDK_nn : 0 ≤ Real.log D_K := Real.log_nonneg hDK_ge1
    have hlogNS_nn : 0 ≤ Real.log N_S := Real.log_nonneg hNS_ge1
    refine max_le (max_le ?_ ?_) ?_
    · linarith
    · linarith [hmin, hcond_le_logNS]
    · linarith [hmod, hdiv_logD, hmin, hcond_le_logNS]
  refine ⟨chg, W', hchg, hshort, hint, ?_⟩
  have hC_M :
      C * M_main =
        C * |(NumberField.discr K : ℝ)| ^ (6 + ε) *
          (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (5 + ε) := by
    dsimp only [M_main, D_K, N_S]; ring
  rw [← hC_M]
  dsimp only [C]
  have hdiv15 : (3 / ε) * M_main + (12 / ε) * M_main = (15 / ε) * M_main := by ring
  linarith [h_all, hjK_le, hlogDK_le, hlogNS_le, h54_le, hdiv15]

end TruthMines.SzpiroAndEffectiveShafarevich
