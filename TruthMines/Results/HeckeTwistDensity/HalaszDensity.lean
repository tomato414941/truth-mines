module

public import TruthMines.Results.HeckeTwistDensity.FixedMarginDensity
public import TruthMines.Results.HybridDensity.PolynomialBound
public import TruthMines.Results.HybridDensity.EdgeShift
public import TruthMines.Results.HybridDensity.Disc
public import TruthMines.Results.HybridDensity.Gram
public import TruthMines.Results.HybridDensity.Spacing

/-! # Number-field log-free Halász detector at the edge -/

@[expose] public noncomputable section

namespace TruthMines.Results.HeckeTwistDensity

open Complex Finset Filter MeasureTheory NumberField
open scoped ComplexConjugate Classical Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Results.HybridDensity
open TruthMines.Results.HybridDensity.LogFree

variable {K : Type} [Field K] [NumberField K] {d k : ℕ}
variable {a D ξ T σ L A_cond A_bad δ_arch A_prime : ℝ}
variable {F : Family K d} {p : Parameters d k a D ξ}

def windowedIdeal (F : Family K d) (ha : 0 < a) (L : ℝ) (I : IdealFactor K) : ℂ :=
  bCoeff F I * window ha L (idealNorm I)

def coeffIdeal (F : Family K d) (ha : 0 < a) (L : ℝ) : IdealFactor K → ℂ :=
  idealConv (windowedIdeal F ha L) (aCoeff F)

def tailIdeal (c : IdealFactor K → ℂ) (I : IdealFactor K) : ℂ :=
  if I = 0 then 0 else c I

lemma coeffIdeal_flat (F : Family K d) (ha : 0 < a) (hL : 0 < L)
    {I : IdealFactor K} (hl : Real.log (idealNorm I) ≤ a * L) :
    coeffIdeal F ha L I = if I = 0 then 1 else 0 := by
  rw [← idealConv_bCoeff_aCoeff F I]
  unfold coeffIdeal idealConv
  refine sum_congr rfl fun P hP => ?_
  have he := Finset.mem_antidiagonal.mp hP
  have hn : idealNorm P.1 ∣ idealNorm I := ⟨idealNorm P.2, by
    rw [← idealNorm_add, he]⟩
  have hlog : Real.log (idealNorm P.1) ≤ Real.log (idealNorm I) :=
    Real.log_le_log (by exact_mod_cast idealNorm_pos P.1)
      (by exact_mod_cast Nat.le_of_dvd (idealNorm_pos I) hn)
  rw [windowedIdeal, window_flat ha hL (idealNorm_pos P.1).ne' (hlog.trans hl), mul_one]

lemma coeffIdeal_zero (F : Family K d) (ha : 0 < a) (hL : 0 < L) :
    coeffIdeal F ha L 0 = 1 := by
  rw [coeffIdeal_flat F ha hL (by simpa using (mul_pos ha hL).le)]
  simp

private lemma integral_coeff_ideal (F : Family K d) (ha : 0 < a) (hL : 0 < L)
    (I : IdealFactor K) :
    Integrable (fun t : ℝ => transform ha t * shiftedIdeal F (t/L) I) ∧
      (∫ t : ℝ, transform ha t * shiftedIdeal F (t/L) I) = coeffIdeal F ha L I := by
  let g (P : IdealFactor K × IdealFactor K) (t : ℝ) :=
    transform ha t * phase (t/L) (idealNorm P.1) * (bCoeff F P.1 * aCoeff F P.2)
  have he (t : ℝ) : transform ha t * shiftedIdeal F (t/L) I =
      ∑ P ∈ Finset.antidiagonal I, g P t := by
    rw [shiftedIdeal, idealConv, mul_sum]
    refine sum_congr rfl fun P _ => ?_
    unfold g
    ring
  have hi (P : IdealFactor K × IdealFactor K) (_ : P ∈ Finset.antidiagonal I) :
      Integrable (g P) := (integrable_phase ha L (idealNorm P.1)).mul_const _
  simp_rw [he]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi, coeffIdeal, idealConv]
  refine sum_congr rfl fun P _ => ?_
  simp only [g, integral_mul_const, windowedIdeal, ← window_fourier ha hL]
  ring

private lemma integral_linear_ideal (F : Family K d) (ha : 0 < a) (hL : 0 < L)
    (S : Finset (IdealFactor K)) (y : IdealFactor K → ℂ) :
    (∑ I ∈ S, coeffIdeal F ha L I * y I) =
      ∫ t : ℝ, transform ha t * ∑ I ∈ S, shiftedIdeal F (t/L) I * y I := by
  simp_rw [mul_sum, ← mul_assoc]
  rw [integral_finsetSum _ (fun I _ => (integral_coeff_ideal F ha hL I).1.mul_const (y I))]
  refine sum_congr rfl fun I _ => ?_
  rw [integral_mul_const, (integral_coeff_ideal F ha hL I).2]

theorem transfer_ideal (ha : 0 < a) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : Family K d) (L : ℝ), 0 < L →
      ∀ (S : Finset (IdealFactor K)) (y : IdealFactor K → ℂ) (W : ℝ), 0 ≤ W →
      (∀ t : ℝ, ‖∑ I ∈ S, shiftedIdeal F (t/L) I * y I‖^2 ≤ (1 + |t|)^m * W) →
      ‖∑ I ∈ S, coeffIdeal F ha L I * y I‖^2 ≤ C * W := by
  let g := fun t : ℝ => ‖transform ha t‖ * (1 + |t|)^m
  refine ⟨max 1 ((∫ t, g t)^2), le_max_left _ _, fun F L hL S y W hW hf => ?_⟩
  rw [integral_linear_ideal F ha hL S y]
  have hb : ‖∫ t : ℝ, transform ha t * ∑ I ∈ S, shiftedIdeal F (t/L) I * y I‖ ≤
      (∫ t, g t) * Real.sqrt W := by
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le ((integrable_transform ha m).mul_const (Real.sqrt W)) ?_
    filter_upwards with t
    dsimp only [g]
    rw [norm_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hW]
    exact (hf t).trans (mul_le_mul_of_nonneg_right (le_self_pow₀
      (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg t))) (by decide)) hW)
  refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
  rw [mul_pow, Real.sq_sqrt hW]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hW

private lemma linear_cs_nf (F : Family K d) (N : ℕ) (v : ℝ) {h : ℝ} (hh : 0 < h)
    {y : IdealFactor K → ℂ} {E : ℝ}
    (hy : ∀ I ∈ idealsUpTo K N, ‖y I‖ ≤ E / (idealNorm I : ℝ)) :
    ‖∑ I ∈ idealsUpTo K N, shiftedIdeal F v I * y I‖^2 ≤
      (∑ I ∈ idealsUpTo K N, localEnergyIdeal F h v I) *
      ((∑ I ∈ idealsUpTo K N, idealWeight h I / (idealNorm I : ℝ)) * E^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  rw [Finset.sum_mul (idealsUpTo K N) (fun I => idealWeight h I / (idealNorm I : ℝ)) (E^2)]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun I _ => localEnergyIdeal_nonneg F hh v I)
    (fun I _ => mul_nonneg (div_nonneg (idealWeight_pos hh I).le (Nat.cast_nonneg _))
      (sq_nonneg E)) (fun I hI => ?_)
  have hn : (0 : ℝ) < (idealNorm I : ℝ) := by exact_mod_cast idealNorm_pos I
  have hw := idealWeight_pos hh I
  rw [norm_mul, mul_pow]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hy I hI) 2)
    (sq_nonneg _)).trans (le_of_eq ?_)
  unfold localEnergyIdeal
  field_simp

theorem linear_bound_nf (hA : 1 ≤ A_prime) (ha : 0 < a) {B : ℝ} (hB : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : Family K d), F.PrimePowerBound A_prime →
      ∀ L : ℝ, 1 ≤ L → ∀ N : ℕ, Real.log N ≤ B * L →
      ∀ (y : IdealFactor K → ℂ) (E : ℝ), 0 ≤ E →
        (∀ I ∈ idealsUpTo K N, ‖y I‖ ≤ E / (idealNorm I : ℝ)) →
        ‖∑ I ∈ idealsUpTo K N, coeffIdeal F ha L I * y I‖ ≤ C * E := by
  obtain ⟨C,m,hC,hc⟩ := ideal_energy_polynomial (K := K) (d := d) hA hB
  obtain ⟨E,hE,he⟩ := hecke_weight_mass (K := K) B
  obtain ⟨Z,hZ,hz⟩ := transfer_ideal (K := K) (d := d) ha (m+1)
  have hc' : 0 < C := by linarith
  have he' : 0 < E := by linarith
  have hz' : 0 < Z := by linarith
  refine ⟨max 1 (Real.sqrt (Z * (C*E))), le_max_left _ _,
    fun F hF L hL N hN y R hR hy => ?_⟩
  have hL0 : 0 < L := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hR)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_assoc Z]
  refine hz F L hL0 (idealsUpTo K N) y _ (by positivity) (fun t => ?_)
  obtain ⟨hu,hh,hv,hl⟩ := shift_parameters hL0 t
  have hi := hc F hF _ _ _ _ hu hL0 hh hv hl N hN
  have hj := he _ _ _ hu hL hh hl N hN
  refine (linear_cs_nf F N (t/L) hh hy).trans ?_
  calc
    _ ≤ C * (1 + |t|)^m * (E * (1+|t|) * R^2) :=
      mul_le_mul hi (mul_le_mul_of_nonneg_right hj (sq_nonneg _))
        (mul_nonneg (sum_nonneg fun I _ => div_nonneg (idealWeight_pos hh I).le
          (by positivity)) (sq_nonneg _)) (by positivity)
    _ = _ := by rw [pow_succ]; ring

/-- The grouped Hecke Dirichlet polynomial over genuine ideals. -/
def polyIdeal (χ : CFT.Hecke K) (c : IdealFactor K → ℂ) (N : ℕ)
    (w : ℕ → ℝ) (s : ℂ) : ℂ :=
  HybridDensity.poly (dirichletGroup (fun I => c I * heckeIdeal χ I)) N w s

lemma polyIdeal_eq (χ : CFT.Hecke K) (c : IdealFactor K → ℂ) (N : ℕ)
    (w : ℕ → ℝ) (s : ℂ) :
    polyIdeal χ c N w s =
      ∑ I ∈ idealsUpTo K N, c I * heckeIdeal χ I * (idealNorm I : ℂ)^(-s) *
        (w (idealNorm I) : ℂ) := by
  exact poly_dirichletGroup _ _ _ _

def controlsNF (F : Family K d) (ha : 0 < a) (D C : ℝ) : Prop :=
  ∀ T : ℝ, 2 ≤ T → 1 ≤ Real.log T →
    ∀ (y : IdealFactor K → ℂ) (E : ℝ), 0 ≤ E →
      (∀ I ∈ idealsUpTo K (length a D T), ‖y I‖ ≤ E / (idealNorm I : ℝ)) →
      ‖∑ I ∈ idealsUpTo K (length a D T), coeffIdeal F ha (Real.log T) I * y I‖ ≤ C * E

theorem exists_control_nf (hA : 1 ≤ A_prime) (p : Parameters d k a D ξ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : Family K d), F.PrimePowerBound A_prime →
      controlsNF F p.apos D C := by
  obtain ⟨C,hC,hc⟩ := linear_bound_nf (K := K) (d := d) hA p.apos (B := D+a+1)
    (by linarith [p.apos,p.ale])
  exact ⟨C,hC,fun F hF T hT hl => hc F hF _ hl _ (log_length_le p.apos p.ale hT)⟩

private def termNF (χ : CFT.Hecke K) (s : ℂ) (k : ℕ) (Y : ℝ) (I : IdealFactor K) : ℂ :=
  heckeIdeal χ I * (idealNorm I : ℂ)^(-s) * (cutoff k Y (idealNorm I) : ℂ)

private lemma termNF_le (χ : CFT.Hecke K) (s : ℂ) (k : ℕ) {Y : ℝ} (hY : 0 ≤ Y)
    (I : IdealFactor K) :
    ‖termNF χ s k Y I‖ ≤ Real.exp (Real.log (idealNorm I) * (1-s.re)) / (idealNorm I : ℝ) := by
  have hn : (0 : ℝ) < (idealNorm I : ℝ) := by exact_mod_cast idealNorm_pos I
  rw [termNF, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (cutoff_nonneg _ _ _)]
  refine (mul_le_of_le_one_right (norm_nonneg _) (cutoff_le_one _ hY _)).trans ?_
  rw [norm_mul, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hn, neg_re]
  refine (mul_le_of_le_one_left (by positivity) (norm_heckeIdeal_le_one χ I)).trans (le_of_eq ?_)
  rw [← Real.rpow_def_of_pos hn, Real.rpow_sub hn, Real.rpow_one, Real.rpow_neg hn.le]
  field_simp

/-- The entire mollified product with bad local factors removed. -/
def productNF (F : Family K d) (ha : 0 < a) (T : ℝ) (χ : CFT.Hecke K) (s : ℂ) : ℂ :=
  F.L_bad χ s * mollNF (windowedIdeal F ha (Real.log T)) χ (T^(2*a)) s

lemma differentiable_product_nf (hf : F.UniformAdmissible A_cond A_bad δ_arch A_prime)
    (ha : 0 < a) (T : ℝ) {χ : CFT.Hecke K} (hχ : χ ∈ F.twists) :
    Differentiable ℂ (productNF F ha T χ) :=
  (differentiable_L_bad hf hχ).mul (differentiable_mollNF _ _ _)

private lemma trunc_windowed_ideal (F : Family K d) (ha : 0 < a) (hT : 2 ≤ T) :
    truncIdeal (windowedIdeal F ha (Real.log T)) (T^(2*a)) =
      windowedIdeal F ha (Real.log T) := by
  have ht : 0 < T := by linarith
  have hl := Real.log_pos (by linarith : 1 < T)
  funext I
  by_cases hn : (idealNorm I : ℝ) ≤ T^(2*a)
  · simp [truncIdeal, hn]
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos ht _) (not_le.mp hn).le
  rw [Real.log_rpow ht] at hlog
  simp [truncIdeal, windowedIdeal, hn, window_zero ha hl (idealNorm_pos I).ne' hlog]

lemma productNF_series (hf : F.UniformAdmissible A_cond A_bad δ_arch A_prime)
    (ha : 0 < a) (hT : 2 ≤ T) {χ : CFT.Hecke K} (hχ : χ ∈ F.twists)
    (s : ℂ) (hs : 1 < s.re) :
    LSeriesHasSum (dirichletGroup (fun I => coeffIdeal F ha (Real.log T) I * heckeIdeal χ I))
      s (productNF F ha T χ s) := by
  have ht : 0 < T := by linarith
  have hm := series_mollNF (windowedIdeal F ha (Real.log T)) χ
    (by positivity : 0 ≤ T^(2*a)) s
  rw [trunc_windowed_ideal F ha hT] at hm
  have hc := hm.convolution (lSeriesHasSum_L_bad hf hχ hs)
  rw [dirichletGroup_idealConv] at hc
  have hid : idealConv
      (fun I => windowedIdeal F ha (Real.log T) I * heckeIdeal χ I)
      (fun I => aCoeff F I * heckeIdeal χ I) =
      (fun I => coeffIdeal F ha (Real.log T) I * heckeIdeal χ I) := by
    funext I
    exact idealConv_mul_hom (heckeIdeal χ) (heckeIdeal_add χ) _ _ I
  rw [hid] at hc
  simpa only [productNF, mul_comm] using hc

private lemma norm_windowedIdeal_le (F : Family K d) (ha : 0 < a) (L : ℝ)
    (I : IdealFactor K) : ‖windowedIdeal F ha L I‖ ≤ ‖bCoeff F I‖ := by
  unfold windowedIdeal
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_window _ _ _)

theorem productNF_bound (hd : 1 ≤ d)
    (hAc : 1 ≤ A_cond) (hAb : 1 ≤ A_bad) (hδ : 0 < δ_arch)
    (hδ' : δ_arch ≤ 1/2) (hAp : 1 ≤ A_prime) (ha : 0 < a)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1/4) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (F : Family K d), F.UniformAdmissible A_cond A_bad δ_arch A_prime →
      ∀ T : ℝ, 2 ≤ T → ∀ χ ∈ F.twists, ∀ ρ s : ℂ,
        F.analyticScale χ ρ ≤ T → |s.im - ρ.im| ≤ 1 → s.re ≤ 1+ξ/2 →
        ∀ z : ℂ, ξ - s.re ≤ z.re → z.re ≤ 2 →
          ‖productNF F ha T χ (s+z)‖ ≤
            B * T^(power d ξ + 4*a) * (1+|z.im|)^(2*d*Module.finrank ℚ K) := by
  obtain ⟨C,hC,hg⟩ := growth_bound_L_bad (K := K) hd hAc hAb hδ hδ' hAp hξ hξ'
  obtain ⟨E,hE,he⟩ := summable_family_coeffs (K := K) (d := d) hAp (δ := 1) zero_lt_one
  let m := 2*d*Module.finrank ℚ K
  refine ⟨C * E * 2^m, one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC hE) (one_le_pow₀ (by norm_num)),
    fun F hf T hT χ hχ ρ s hscale hnear hs z hz hu => ?_⟩
  have ht : 0 < T := by linarith
  have hg' := hg F hf χ hχ ρ (s+z) (by rw [add_re]; linarith)
    (by rw [add_re]; linarith)
  have him : 1 + |(s+z).im - ρ.im| ≤ 2 * (1+|z.im|) := by
    rw [add_im, show s.im + z.im - ρ.im = s.im - ρ.im + z.im by ring]
    linarith [abs_add_le (s.im-ρ.im) z.im, abs_nonneg z.im]
  have hgr : ‖F.L_bad χ (s+z)‖ ≤
      C * T^(power d ξ) * ((2:ℝ)*(1+|z.im|))^m := by
    refine hg'.trans ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (by linarith [analyticScale_ge_one F hf.baseLevel_ge_one χ ρ]) hscale (power_nonneg d hξ))
        (by linarith))
      (pow_le_pow_left₀ (by positivity) him _) (by positivity) (by positivity)
  have hb := (he F hf.primePower).2.2.2
  let g := windowedIdeal F ha (Real.log T)
  have hgs : Summable (fun I : IdealFactor K => ‖g I‖ / (idealNorm I : ℝ)^(1+(1:ℝ))) :=
    Summable.of_nonneg_of_le (fun I => by positivity)
      (fun I => div_le_div_of_nonneg_right (norm_windowedIdeal_le F ha _ I) (by positivity)) hb.1
  have hgl : (∑' I : IdealFactor K, ‖g I‖ / (idealNorm I : ℝ)^(1+(1:ℝ))) ≤ E :=
    (hgs.tsum_le_tsum (fun I => div_le_div_of_nonneg_right
      (norm_windowedIdeal_le F ha _ I) (by positivity)) hb.1).trans hb.2
  have hm := norm_mollNF_le hgs hgl χ (by positivity : 0 ≤ T^(2*a))
    (s := s+z) (by rw [add_re]; linarith)
  rw [productNF, norm_mul]
  refine (mul_le_mul hgr hm (norm_nonneg _) (by positivity)).trans ?_
  have hm_pow : (T^(2*a))^2 = T^(4*a) := by
    rw [sq, ← Real.rpow_add ht, show 2*a+2*a = 4*a by ring]
  rw [mul_pow (2:ℝ), hm_pow, Real.rpow_add ht]
  dsimp only [m]
  ring_nf <;> exact le_rfl

def approximateNF (F : Family K d) (p : Parameters d k a D ξ) (T : ℝ) : Prop :=
  ∀ Y : ℝ, T^D ≤ Y → Y ≤ T^(D+a) →
    ∀ χ ∈ F.twists, ∀ ρ s : ℂ, F.analyticScale χ ρ ≤ T → |s.im - ρ.im| ≤ 1 →
      1-ξ/2 ≤ s.re → s.re ≤ 1+ξ/2 →
      ‖polyIdeal χ (coeffIdeal F p.apos (Real.log T)) (length a D T) (cutoff k Y) s -
        productNF F p.apos T χ s‖ ≤ 1/8

structure ReadyNF (F : Family K d) (p : Parameters d k a D ξ) (T : ℝ) : Prop where
  height : 2 ≤ T
  log_ge : 16 ≤ Real.log T
  long : 2 * (k : ℝ) ≤ T^D
  approx : approximateNF F p T

theorem eventually_ready_nf (hd : 1 ≤ d)
    (hAc : 1 ≤ A_cond) (hAb : 1 ≤ A_bad) (hδ : 0 < δ_arch)
    (hδ' : δ_arch ≤ 1/2) (hAp : 1 ≤ A_prime) (p : Parameters d k a D ξ)
    (hk : 2*d*Module.finrank ℚ K + 2 ≤ k) :
    ∀ᶠ T : ℝ in atTop, ∀ (F : Family K d),
      F.UniformAdmissible A_cond A_bad δ_arch A_prime → ReadyNF F p T := by
  obtain ⟨B,hB,hg⟩ := productNF_bound (K := K) hd hAc hAb hδ hδ' hAp p.apos p.xpos p.xsmall
  let C := intBound * 2 * B * edgeConstant k ξ
  have hEdge := edgeConstant_pos k p.xpos
  have hC : 0 ≤ C := by have := intBound_nonneg; unfold C; positivity
  have hu := tendsto_rpow_atTop (p.apos.trans_le p.ale)
  filter_upwards [eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (16:ℝ)),
    hu.eventually (eventually_ge_atTop (2*(k:ℝ))),
    eventually_power_small p.apos (by norm_num : (0:ℝ) < 1/8) C] with T hT hl hlong he
  intro F hf
  refine ⟨hT,hl,hlong,?_⟩
  intro Y hY hY' χ hχ ρ s hscale hnear hs hs'
  have ht0 : 0 < T := by linarith
  have hN := (scale_bounds p.apos p.ale hT).2.2.2
  have hy : 1 ≤ Y :=
    (Real.one_le_rpow (by linarith : 1 ≤ T) (p.apos.le.trans p.ale)).trans hY
  unfold polyIdeal
  refine (edge_smooth (differentiable_product_nf hf p.apos T hχ)
    (by simp) (productNF_series hf p.apos hT hχ) hk hy (hY'.trans hN)
    p.xpos p.xsmall hs hs' (by positivity)
    (hg F hf T hT χ hχ ρ s hscale hnear hs')).trans ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (p.error_power hT hY hs) hC).trans he)
  unfold C
  exact le_of_eq (by ring)

theorem poly_max_nf {C : ℝ} (hc : controlsNF F p.apos D C) (r : ReadyNF F p T)
    (χ : CFT.Hecke K) {s : ℂ} {v : ℝ} (hv : 0 ≤ v) (hs : 1-v ≤ s.re) :
    ‖polyIdeal χ (coeffIdeal F p.apos (Real.log T)) (length a D T) (cutoff k (T^D)) s‖ ≤
      C * Real.exp ((D+a+1) * Real.log T * v) := by
  have hT := r.height
  have ht : 0 < T := by linarith
  have hl : 1 ≤ Real.log T := by linarith [r.log_ge]
  have he := hc T hT hl (termNF χ s k (T^D)) (Real.exp ((D+a+1) * Real.log T * v))
    (by positivity) (fun I hI => by
      have hn1 : 1 ≤ (idealNorm I : ℝ) := by exact_mod_cast one_le_idealNorm I
      have hn0 : 0 < (idealNorm I : ℝ) := by linarith
      have hh := (Real.log_le_log hn0 (by exact_mod_cast mem_idealsUpTo.mp hI)).trans
        (log_length_le p.apos p.ale hT)
      refine (termNF_le _ _ _ (by positivity) I).trans ?_
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_left (by linarith : 1-s.re ≤ v) (Real.log_nonneg hn1)).trans
          (mul_le_mul_of_nonneg_right hh hv))) hn0.le)
  rw [polyIdeal_eq]
  refine le_trans (le_of_eq (congrArg norm ?_)) he
  refine sum_congr rfl fun I _ => ?_
  unfold termNF
  ring

theorem poly_center_nf {C B : ℝ} (hc : controlsNF F p.apos D C) (r : ReadyNF F p T)
    (χ : CFT.Hecke K) {s : ℂ} (hB : 1 ≤ B) (hs : s.re = 1+B/Real.log T) :
    ‖polyIdeal χ (coeffIdeal F p.apos (Real.log T)) (length a D T) (cutoff k (T^D)) s -
      (cutoff k (T^D) 1 : ℂ)‖ ≤ C * Real.exp (-(a*B)) := by
  have hT := r.height
  have ht : 0 < T := by linarith
  have hl : 1 ≤ Real.log T := by linarith [r.log_ge]
  have hL : 0 < Real.log T := by linarith
  have ha := p.apos
  let y := fun I : IdealFactor K =>
    if Real.log (idealNorm I) ≤ a * Real.log T then (0:ℂ) else termNF χ s k (T^D) I
  have hy (I : IdealFactor K) (hI : I ∈ idealsUpTo K (length a D T)) :
      ‖y I‖ ≤ Real.exp (-(a*B)) / (idealNorm I : ℝ) := by
    have hn0 : (0:ℝ) < (idealNorm I : ℝ) := by exact_mod_cast idealNorm_pos I
    unfold y
    split
    · rw [norm_zero]; positivity
    next hn' =>
      refine (termNF_le _ _ _ (by positivity) I).trans ?_
      refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hn0.le
      rw [hs,show 1 - (1+B/Real.log T) = -(B/Real.log T) by ring,
        mul_neg,neg_le_neg_iff,← mul_div_assoc,le_div_iff₀ hL]
      nlinarith [mul_le_mul_of_nonneg_right (not_le.mp hn').le (by linarith : 0 ≤ B)]
  have he := hc T hT hl y _ (Real.exp_pos _).le hy
  have hN := length_ge p.apos p.ale hT
  have h0_mem : (0 : IdealFactor K) ∈ idealsUpTo K (length a D T) := by
    rw [mem_idealsUpTo, idealNorm_zero]; exact hN
  have h1 : (cutoff k (T^D) 1 : ℂ) =
      ∑ I ∈ idealsUpTo K (length a D T), if I = 0 then (cutoff k (T^D) 1 : ℂ) else 0 := by
    simp [h0_mem]
  refine le_trans (le_of_eq (congrArg norm ?_)) he
  rw [polyIdeal_eq, h1, ← sum_sub_distrib]
  refine sum_congr rfl fun I hI => ?_
  rcases eq_or_ne I 0 with rfl | hI'
  · simp [coeffIdeal_zero F ha hL, idealNorm_zero, y, (mul_pos ha hL).le]
  by_cases h : Real.log (idealNorm I) ≤ a * Real.log T
  · simp [coeffIdeal_flat F ha hL h,hI',y,h]
  simp only [y, ite_eq_right h, ite_eq_right hI', sub_zero, termNF]
  ring

lemma inside_inner_nf {S : Finset (MarkNF K)} (h : SampleNF F S T σ) {B v : ℝ}
    (hB : 1 ≤ B) {j : MarkNF K} (hj : j ∈ S)
    (hv : |Real.log T * ordinateNF j - v| ≤ 1) :
    ‖j.2.1 - center B T v‖ ≤ 2 * radius B T σ := by
  obtain ⟨hl,hu⟩ := h.strip j hj
  unfold abscissaNF at hl hu
  have hL := Real.log_pos (show 1 < T by linarith [h.height])
  have hb : 0 < B := by linarith
  have hb' : 0 < B/Real.log T := by positivity
  have hi : |ordinateNF j - v / Real.log T| ≤ 1/Real.log T := by
    rw [show ordinateNF j - v / Real.log T = (Real.log T * ordinateNF j - v) / Real.log T
      by field_simp,abs_div,abs_of_pos hL]
    exact div_le_div_of_nonneg_right hv hL.le
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [sub_re,sub_im,center,line_re,line_im,abs_of_nonpos (by linarith : j.2.1.re -
    (1 + B / Real.log T) ≤ 0)]
  unfold ordinateNF at hi
  unfold radius
  linarith [div_le_div_of_nonneg_right hB hL.le]

lemma disc_coordinates_nf {S : Finset (MarkNF K)} (h : SampleNF F S T σ)
    (p : Parameters d k a D ξ) {B v : ℝ}
    (hB : 1 ≤ B) (hb : B / Real.log T ≤ ξ/20) (hσ : 1-ξ/20 ≤ σ)
    {j : MarkNF K} (_hj : j ∈ S)
    (hin : ‖j.2.1 - center B T v‖ ≤ 2 * radius B T σ)
    {z : ℂ} (hz : ‖z - center B T v‖ ≤ 4 * radius B T σ) :
    1-ξ/2 ≤ z.re ∧ z.re ≤ 1+ξ/2 ∧ |z.im-j.2.1.im| ≤ 1 ∧
      1 - 4 * radius B T σ ≤ z.re := by
  have hT := h.height
  have hL := Real.log_pos (show 1 < T by linarith)
  have h0 : 0 < B / Real.log T := div_pos (by linarith) hL
  have hr : radius B T σ ≤ ξ/10 := by unfold radius; linarith
  have hξ := p.xsmall
  have h1 := (abs_re_le_norm (z - center B T v)).trans hz
  rw [sub_re,center,line_re,abs_le] at h1
  refine ⟨by linarith,by linarith,?_,by linarith⟩
  rw [← sub_im]
  refine (abs_im_le_norm _).trans ?_
  refine (norm_sub_le_norm_sub_add_norm_sub z (center B T v) j.2.1).trans ?_
  rw [norm_sub_rev _ j.2.1]
  linarith

theorem disc_product_nf {S : Finset (MarkNF K)} (r : ReadyNF F p T) (h : SampleNF F S T σ)
    {B C v : ℝ} (hc : controlsNF F p.apos D C) (hC : 1 ≤ C)
    (hB : 1 ≤ B) (hb : B / Real.log T ≤ ξ/20) (hσ : 1-ξ/20 ≤ σ)
    (he : C * Real.exp (-(a*B)) ≤ 1/8)
    {j : MarkNF K} (hj : j ∈ S) {χ : CFT.Hecke K} (hx : j.1 = χ)
    (hin : ‖j.2.1 - center B T v‖ ≤ 2 * radius B T σ) :
    1 ≤ peak a D C B T σ ∧
    1/4 ≤ ‖productNF F p.apos T χ (center B T v)‖ ∧
    ∀ z : ℂ, ‖z - center B T v‖ ≤ 4 * radius B T σ →
      ‖productNF F p.apos T χ z‖ ≤ peak a D C B T σ := by
  have hr : 0 ≤ radius B T σ := by linarith [norm_nonneg (j.2.1 - center B T v)]
  have hT := h.height
  have ht : 0 < T := by linarith
  have hl : 0 < Real.log T := by linarith [r.log_ge]
  have ha := p.apos
  have hd := ha.trans_le p.ale
  let U := Real.exp ((D+a+1) * Real.log T * (4 * radius B T σ))
  have hU : 1 ≤ U := Real.one_le_exp (by positivity)
  have hY : T^D ≤ T^(D+a) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hx' : χ ∈ F.twists := hx ▸ h.member _ hj
  have hscale : F.analyticScale χ j.2.1 ≤ T := hx ▸ h.scale_le _ hj
  let P := polyIdeal χ (coeffIdeal F p.apos (Real.log T)) (length a D T) (cutoff k (T^D))
  let c := center B T v
  let G := productNF F p.apos T χ
  have happrox (z : ℂ) (hz : ‖z-c‖ ≤ 4 * radius B T σ) : ‖P z - G z‖ ≤ 1/8 := by
    obtain ⟨hl,hu,ht,_⟩ := disc_coordinates_nf h p hB hb hσ hj hin hz
    exact r.approx _ le_rfl hY χ hx' j.2.1 z hscale ht hl hu
  refine ⟨one_le_mul_of_one_le_of_one_le (by linarith) hU,?_,?_⟩
  · have hi := happrox c (by simp [hr])
    let V := cutoff k (T^D) 1
    have hV : 1/2 ≤ V := cutoff_first (Real.one_le_rpow (by linarith) hd.le) r.long
    have hu : ‖P c - (V:ℂ)‖ ≤ 1/8 :=
      (poly_center_nf hc r χ hB (show c.re = _ from line_re _ _)).trans he
    have hv : ‖(V:ℂ)‖ ≤ ‖P c - V‖ + (‖P c - G c‖ + ‖G c‖) := by
      have h1 := norm_sub_le (P c) (P c - (V:ℂ))
      have h2 := norm_add_le (P c - G c) (G c)
      rw [sub_sub_cancel] at h1
      rw [sub_add_cancel] at h2
      linarith
    rw [norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ V)] at hv
    change 1/4 ≤ ‖G c‖
    linarith
  · intro z hz
    have hi := happrox z hz
    have hl' := (disc_coordinates_nf h p hB hb hσ hj hin hz).2.2.2
    have hu : ‖P z‖ ≤ C * U := poly_max_nf hc r χ (by positivity) hl'
    have hn := norm_sub_le (P z) (P z-G z)
    rw [sub_sub_cancel] at hn
    change ‖G z‖ ≤ (C+1)*U
    linarith

private lemma product_order_nf (hf : F.UniformAdmissible A_cond A_bad δ_arch A_prime)
    {χ : CFT.Hecke K} (hχ : χ ∈ F.twists) (ha : 0 < a) {c : ℂ}
    (hne : productNF F ha T χ c ≠ 0) (z : ℂ) :
    analyticOrderNatAt (F.L_bad χ) z ≤ analyticOrderNatAt (productNF F ha T χ) z := by
  have finite {g : ℂ → ℂ} (hg : Differentiable ℂ g) (h : g c ≠ 0) :
      analyticOrderAt g z ≠ ⊤ := by
    have hh : AnalyticOnNhd ℂ g Set.univ := fun w _ => hg.analyticAt w
    refine hh.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ c) (Set.mem_univ z) ?_
    rw [(hg.analyticAt c).analyticOrderAt_eq_zero.mpr h]
    simp
  unfold productNF at hne ⊢
  have hL := differentiable_L_bad hf hχ
  have hm := differentiable_mollNF (windowedIdeal F ha (Real.log T)) χ (T^(2*a))
  change analyticOrderNatAt (F.L_bad χ) z ≤
    analyticOrderNatAt (F.L_bad χ * mollNF (windowedIdeal F ha (Real.log T)) χ (T^(2*a))) z
  rw [analyticOrderNatAt_mul (hL.analyticAt z) (hm.analyticAt z)
    (finite hL (left_ne_zero_of_mul hne)) (finite hm (right_ne_zero_of_mul hne))]
  exact Nat.le_add_right _ _

private lemma choose_center_nf (ha : 0 < a) {C : ℝ} (hC : 1 ≤ C) :
    ∃ B : ℝ, 1 ≤ B ∧ C * Real.exp (-(a*B)) ≤ 1/8 := by
  let B := max 1 (Real.log (8*C) / a)
  have hc : 0 < C := by linarith
  have hB : Real.log (8*C) ≤ a*B := by
    rw [mul_comm a B]
    exact (div_le_iff₀ ha).mp (le_max_right _ _)
  refine ⟨B,le_max_left _ _,?_⟩
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
  have he := Real.exp_le_exp.mpr hB
  rw [Real.exp_log (by positivity)] at he
  linarith

private lemma scale_peak_nf (ha : 0 < a) (haD : a ≤ D) {C B : ℝ}
    (hC : 1 ≤ C) (hB : 1 ≤ B) (hL : 0 < Real.log T) (hσ : σ ≤ 1) :
    Real.log (peak a D C B T σ * 4) / Real.log 2 ≤
      localConstant a D C B * (1 + Real.log T * (1-σ)) := by
  have hc : 0 < C := by linarith
  have hh : 0 ≤ Real.log T * (1-σ) := mul_nonneg hL.le (sub_nonneg.mpr hσ)
  have hp := Real.log_nonneg (show 1 ≤ (C+1)*4 by linarith)
  rw [peak, mul_right_comm _ _ (4:ℝ), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, localConstant, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  rw [show (D+a+1)*Real.log T*(4*radius B T σ) =
    4*(D+a+1)*(B + Real.log T*(1-σ)) by unfold radius; field_simp; ring]
  have hd : 0 < D := by linarith
  have he := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hh hB)
    (by positivity : 0 ≤ 4*(D+a+1))
  nlinarith [mul_nonneg hp hh]

theorem one_window_nf (hf : F.UniformAdmissible A_cond A_bad δ_arch A_prime)
    {S : Finset (MarkNF K)} (r : ReadyNF F p T) (h : SampleNF F S T σ)
    {C B : ℝ} (hc : controlsNF F p.apos D C) (hC : 1 ≤ C)
    (hB : 1 ≤ B) (hb : B / Real.log T ≤ ξ/20) (hσ : 1-ξ/20 ≤ σ) (hu : σ ≤ 1)
    (he : C * Real.exp (-(a*B)) ≤ 1/8) (χ : CFT.Hecke K) (v : ℝ) :
    windowMassNF S Prod.fst (fun j => Real.log T * ordinateNF j) χ v ≤
      localConstant a D C B * (1 + Real.log T * (1-σ)) := by
  let J := S.filter (fun j => j.1 = χ ∧ |Real.log T * ordinateNF j - v| ≤ 1)
  have hL : 0 < Real.log T := by linarith [r.log_ge]
  have hr : 0 < radius B T σ := add_pos_of_nonneg_of_pos (sub_nonneg.mpr hu)
    (div_pos (by linarith) hL)
  change (J.card:ℝ) ≤ _
  rcases J.eq_empty_or_nonempty with hJ|⟨i,hi⟩
  · rw [hJ,card_empty,Nat.cast_zero]
    exact mul_nonneg (localConstant_nonneg p.apos p.ale hC hB)
      (add_nonneg zero_le_one (mul_nonneg hL.le (sub_nonneg.mpr hu)))
  have hm (j : MarkNF K) (hj : j ∈ J) := mem_filter.mp hj
  have hdisc (j : MarkNF K) (hj : j ∈ J) :=
    inside_inner_nf h hB (hm j hj).1 (hm j hj).2.2
  obtain ⟨hM,hlo,hhi⟩ := disc_product_nf r h hc hC hB hb hσ he (hm i hi).1
    (hm i hi).2.1 (hdisc i hi)
  have hx : χ ∈ F.twists := (hm i hi).2.1 ▸ h.member _ (hm i hi).1
  have hn := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) hlo)
  refine le_trans ?_ (scale_peak_nf p.apos p.ale hC hB hL hu)
  refine local_jensen_nf hr hM (differentiable_product_nf hf p.apos T hx) hlo hhi hdisc
    (χ := χ) (fun j hj => (hm j hj).2.1) (fun j hj => ?_)
  have hi' := h.index j (hm j hj).1
  rw [(hm j hj).2.1] at hi'
  exact hi'.trans_le (product_order_nf hf hx p.apos hn _)

def spacingNF (S : Finset (MarkNF K)) (T : ℝ) (j : MarkNF K) : ℝ :=
  crowdNF S Prod.fst (fun l => Real.log T * ordinateNF l) j

theorem uniform_spacing_nf (hd : 1 ≤ d)
    (hAc : 1 ≤ A_cond) (hAb : 1 ≤ A_bad) (hδ : 0 < δ_arch)
    (hδ' : δ_arch ≤ 1/2) (hAp : 1 ≤ A_prime)
    (p : Parameters d k a D ξ) (hk : 2*d*Module.finrank ℚ K + 2 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ (F : Family K d),
      F.UniformAdmissible A_cond A_bad δ_arch A_prime →
      ∀ σ : ℝ, 1-ξ/20 ≤ σ → σ ≤ 1 →
      ∀ S : Finset (MarkNF K), SampleNF F S T σ → ∀ j ∈ S,
        spacingNF S T j ≤ C * (1 + Real.log T * (1-σ)) := by
  obtain ⟨C,hC,hc⟩ := exists_control_nf (K := K) hAp p
  obtain ⟨B,hB,he⟩ := choose_center_nf p.apos hC
  have hn := localConstant_nonneg p.apos p.ale hC hB
  refine ⟨rowConstant * localConstant a D C B, mul_nonneg rowConstant_nonneg hn,?_⟩
  have hξ : 0 < ξ/20 := div_pos p.xpos (by norm_num)
  filter_upwards [eventually_ready_nf (K := K) hd hAc hAb hδ hδ' hAp p hk,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (B/(ξ/20)))] with T hready ht
  intro F hf σ hσ hu S h j _
  have r := hready F hf
  have hL : 0 < Real.log T := by linarith [r.log_ge]
  have hb : B/Real.log T ≤ ξ/20 := by
    rw [div_le_iff₀ hL,mul_comm]
    exact (div_le_iff₀ hξ).mp ht
  have hm := one_window_nf hf r h (hc F hf.primePower) hC hB hb hσ hu he
  rw [mul_assoc]
  exact crowdNF_le _ _ _ (mul_nonneg hn
    (add_nonneg zero_le_one (mul_nonneg hL.le (sub_nonneg.mpr hu)))) hm j

/-- Moving-column weighted Gram estimate on the ideal monoid. -/
theorem moving_gram_nf {ι : Type*} (J : Finset ι) (x : ι → CFT.Hecke K) (s : ι → ℂ)
    (F : Family K d) {h δ : ℝ} (hh : 0 < h) (hδ : 0 ≤ δ) (v : ℝ) (N : ℕ)
    {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n ∧ w n ≤ 1) :
    (∑ j ∈ J, ‖polyIdeal (x j) (tailIdeal (shiftedIdeal F v)) N w (s j)‖)^2 ≤
      (∑ I ∈ idealsUpTo K N, localEnergyIdeal F h v I) *
      ∑ j ∈ J, ∑ l ∈ J, ‖HybridDensity.poly
        (rowsNF (x j * (x l)⁻¹) (pairRamSet F.badPlaces (x j) (x l)) h) N w
          (s j + conj (s l) - 2 * (((1+δ)/2 : ℝ) : ℂ))‖ := by
  let r : ℝ := (1+δ)/2
  let col (I : IdealFactor K) : ℂ :=
    tailIdeal (shiftedIdeal F v) I / (idealWeight h I : ℂ) * (idealNorm I : ℂ)^(-(r : ℂ))
  let row (j : ι) (I : IdealFactor K) : ℂ :=
    heckeRestr F.badPlaces (x j) I * (idealNorm I : ℂ)^((r : ℂ)-s j)
  let wI (I : IdealFactor K) := idealWeight h I * w (idealNorm I)
  have hpoly (j : ι) :
      polyIdeal (x j) (tailIdeal (shiftedIdeal F v)) N w (s j) =
      ∑ I ∈ idealsUpTo K N, col I * row j I * (wI I : ℂ) := by
    rw [polyIdeal_eq]
    refine sum_congr rfl fun I _ => ?_
    have hr : tailIdeal (shiftedIdeal F v) I * heckeIdeal (x j) I =
        tailIdeal (shiftedIdeal F v) I * heckeRestr F.badPlaces (x j) I := by
      unfold heckeRestr
      by_cases hI : Disjoint I.support F.badPlaces
      · simp [hI]
      · simp [hI, tailIdeal, shiftedIdeal_eq_zero_of_not_disjoint F v hI]
    rw [hr]
    have hn : (idealNorm I : ℂ) ≠ 0 := by exact_mod_cast (idealNorm_pos I).ne'
    have hW : (idealWeight h I : ℂ) ≠ 0 := ofReal_ne_zero.mpr (idealWeight_pos hh I).ne'
    dsimp only [col,row,wI]
    rw [ofReal_mul]
    field_simp
    rw [mul_assoc _ ((idealNorm I : ℂ)^(-(r:ℂ)))
      ((idealNorm I : ℂ)^((r:ℂ)-s j)), ← Complex.cpow_add _ _ hn,
      show -(r:ℂ) + ((r:ℂ)-s j) = -s j by ring]
    ring
  have hpair (j l : ι) :
      (∑ I ∈ idealsUpTo K N, row j I * conj (row l I) * (wI I : ℂ)) =
      HybridDensity.poly (rowsNF (x j * (x l)⁻¹) (pairRamSet F.badPlaces (x j) (x l)) h)
        N w (s j + conj (s l) - 2*(r:ℂ)) := by
    rw [← pair_poly_eq_rowsNF]
    refine sum_congr rfl fun I _ => ?_
    have hn : (idealNorm I : ℂ) ≠ 0 := by exact_mod_cast (idealNorm_pos I).ne'
    have hp (z : ℂ) : conj ((idealNorm I : ℂ)^z) = (idealNorm I : ℂ)^conj z := by
      rw [Complex.cpow_conj _ _ (by simp [Real.pi_ne_zero.symm]), map_natCast]
    dsimp only [row,wI]
    rw [map_mul, hp, map_sub, Complex.conj_ofReal, mul_mul_mul_comm,
      ← Complex.cpow_add _ _ hn,
      show (r:ℂ)-s j + ((r:ℂ)-conj (s l)) = -(s j + conj (s l) - 2*(r:ℂ)) by ring,
      ofReal_mul]
    ring
  have hcol : (∑ I ∈ idealsUpTo K N, ‖col I‖^2 * wI I) ≤
      ∑ I ∈ idealsUpTo K N, localEnergyIdeal F h v I := by
    refine sum_le_sum fun I _ => ?_
    have hn1 : 1 ≤ (idealNorm I : ℝ) := by exact_mod_cast one_le_idealNorm I
    have hn0 : 0 < (idealNorm I : ℝ) := by linarith
    have hW := idealWeight_pos hh I
    unfold wI
    rw [← mul_assoc]
    refine (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) hW.le) (hw _).2).trans ?_
    by_cases hI : I = 0
    · simp [col, tailIdeal, hI, localEnergyIdeal_nonneg F hh v 0]
    dsimp only [col, tailIdeal, ite_eq_right hI, r]
    rw [norm_mul,mul_pow,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hW,
      ← ofReal_natCast,norm_cpow_eq_rpow_re_of_pos hn0,neg_re,ofReal_re,
      ← Real.rpow_mul_natCast hn0.le,
      show -((1+δ)/2)*((2:ℕ):ℝ) = -(1+δ) by push_cast; ring]
    have hp := Real.rpow_le_rpow_of_exponent_le hn1 (show -(1+δ) ≤ -1 by linarith)
    rw [Real.rpow_neg_one] at hp
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (sq_nonneg _)) hW.le).trans
      (le_of_eq ?_)
    unfold localEnergyIdeal
    field_simp
    simp [hI]
  simp_rw [hpoly]
  have hg := gram_firstMoment (idealsUpTo K N) J col row
    (w := wI) (fun I _ => mul_nonneg (idealWeight_pos hh I).le (hw _).1)
  simp_rw [hpair] at hg
  exact hg.trans (mul_le_mul_of_nonneg_right hcol
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _))

def pairPointNF (T : ℝ) (j l : MarkNF K) : ℂ :=
  j.2.1 + conj l.2.1 - 2 * (((1+1/Real.log T)/2 : ℝ) : ℂ)

theorem pair_bound_nf (hAb : 1 ≤ A_bad) (ha : 0 < a) (ha' : a ≤ 1)
    (haD : a ≤ D) (hk : heckeStripDeg K + 4 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : Family K d),
      1 ≤ F.baseLevel → (∏ v ∈ F.badPlaces, (v.asIdeal.absNorm : ℝ)) ≤ A_bad →
      ∀ (S : Finset (MarkNF K)) (T σ : ℝ), SampleNF F S T σ →
        16 ≤ Real.log T → 31/32 ≤ σ → ∀ M U : ℝ, 1 ≤ U →
        (∀ j ∈ S, spacingNF S T j ≤ M) →
        ∑ j ∈ S, ∑ l ∈ S, ‖HybridDensity.poly (rowsNF (j.1 * l.1⁻¹)
          (pairRamSet F.badPlaces j.1 l.1) (U/Real.log T))
          (length a D T) (test k a D T) (pairPointNF T j l)‖ ≤
          S.card * (C * (S.card * T^(-(a/32)) + U * T^(2*(D+a)*(1-σ)) * M)) := by
  obtain ⟨C,hC,hc⟩ := hecke_scaled_ratio (K := K) ha ha' haD hAb hk
  refine ⟨C,hC,fun F hF hBad S T σ h hL hσ M U hU hm => ?_⟩
  have hT := h.height
  have ht0 : 0 < T := by linarith
  have hc0 : 0 < C := by linarith
  have hu0 : 0 < U := by linarith
  have hl : 1 / Real.log T ≤ 1/16 := one_div_le_one_div_of_le (by norm_num) hL
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun j hj => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (hm j hj) (by positivity))) hc0.le)
  rw [spacingNF,crowdNF,← nsmul_eq_mul,← sum_const,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun l hl' => ?_
  have h12 : conductorNorm (fun u => (j.1 u : ℂ)) *
      conductorNorm (fun u => (l.1 u : ℂ)) ≤ T^2 := by
    rw [sq]
    exact mul_le_mul (h.conductorNorm_le hF hj) (h.conductorNorm_le hF hl')
      (conductorNorm_pos_hecke _).le ht0.le
  have hq := (conductorNorm_mul_inv_le j.1 l.1).trans h12
  have hS : (∏ w ∈ pairRamSet F.badPlaces j.1 l.1, (w.asIdeal.absNorm : ℝ)) ≤ A_bad*T^2 := by
    refine (prod_pairRamSet_le F.badPlaces j.1 l.1).trans ?_
    rw [mul_assoc]
    exact mul_le_mul hBad h12
      (mul_nonneg (conductorNorm_pos_hecke _).le (conductorNorm_pos_hecke _).le)
      (by linarith)
  have hr : (pairPointNF T j l).re = abscissaNF j + abscissaNF l - (1+1/Real.log T) := by
    simp [pairPointNF,abscissaNF]; ring
  have hi : (pairPointNF T j l).im = ordinateNF j - ordinateNF l := by
    simp [pairPointNF,ordinateNF]; ring
  have hti : |(pairPointNF T j l).im| ≤ 2*T := by
    rw [hi]
    linarith [abs_sub (ordinateNF j) (ordinateNF l),h.abs_ordinate_le hj,h.abs_ordinate_le hl']
  obtain ⟨hb,hb'⟩ := h.strip j hj
  obtain ⟨hd,hd'⟩ := h.strip l hl'
  have he := hc (j.1*l.1⁻¹) (pairRamSet F.badPlaces j.1 l.1)
    T U σ hT hu0 hq hS (pairPointNF T j l)
    (by rw [hr]; linarith) (by rw [hr]; linarith) (by rw [hr]; linarith) hti
  rw [mul_inv_eq_one,hi,mul_sub (Real.log T) (ordinateNF j)] at he
  exact he

def aggregateNF (S : Finset (MarkNF K)) (N : ℕ) (w : ℕ → ℝ)
    (c : IdealFactor K → ℂ) : ℂ :=
  ∑ j ∈ S, polyIdeal j.1 (tailIdeal c) N w j.2.1

private lemma aggregate_linear_nf (S : Finset (MarkNF K)) (N : ℕ) (w : ℕ → ℝ) :
    ∃ y : IdealFactor K → ℂ, ∀ c : IdealFactor K → ℂ,
      aggregateNF S N w c = ∑ I ∈ idealsUpTo K N, c I * y I := by
  let y (I : IdealFactor K) := ∑ j ∈ S,
    if I = 0 then (0:ℂ) else heckeIdeal j.1 I * (idealNorm I : ℂ)^(-j.2.1) *
      (w (idealNorm I) : ℂ)
  refine ⟨y,fun c => ?_⟩
  unfold aggregateNF
  simp_rw [polyIdeal_eq]
  rw [sum_comm]
  refine sum_congr rfl fun I _ => ?_
  unfold y
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases hI : I = 0 <;> simp [tailIdeal,hI]
  ring

private lemma aggregate_transfer_nf (ha : 0 < a) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : Family K d) (L : ℝ), 0 < L →
      ∀ (S : Finset (MarkNF K)) (N : ℕ) (w : ℕ → ℝ) (W : ℝ), 0 ≤ W →
      (∀ t : ℝ, ‖aggregateNF S N w (shiftedIdeal F (t/L))‖^2 ≤ (1+|t|)^m*W) →
        ‖aggregateNF S N w (coeffIdeal F ha L)‖^2 ≤ C*W := by
  obtain ⟨C,hC,hc⟩ := transfer_ideal (K := K) (d := d) ha m
  refine ⟨C,hC,fun F L hL S N w W hW hf => ?_⟩
  obtain ⟨y,hy⟩ := aggregate_linear_nf S N w
  rw [hy]
  simp_rw [hy] at hf
  exact hc F L hL _ y W hW hf

theorem aggregate_bound_nf (hAp : 1 ≤ A_prime) (hAb : 1 ≤ A_bad)
    (ha : 0 < a) (ha' : a ≤ 1) (haD : a ≤ D) (hk : heckeStripDeg K + 4 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : Family K d),
      F.PrimePowerBound A_prime → 1 ≤ F.baseLevel →
      (∏ v ∈ F.badPlaces, (v.asIdeal.absNorm : ℝ)) ≤ A_bad →
      ∀ (S : Finset (MarkNF K)) (T σ : ℝ), SampleNF F S T σ →
      16 ≤ Real.log T → 31/32 ≤ σ → ∀ M : ℝ, 0 ≤ M →
      (∀ j ∈ S, spacingNF S T j ≤ M) →
      ‖aggregateNF S (length a D T) (test k a D T) (coeffIdeal F ha (Real.log T))‖^2 ≤
        C * (S.card * (S.card * T^(-(a/32)) + T^(2*(D+a)*(1-σ))*M)) := by
  obtain ⟨E,m,hE,he⟩ := ideal_energy_polynomial (K := K) (d := d) hAp
    (B := D+a+1) (by linarith)
  obtain ⟨C,hC,hc⟩ := pair_bound_nf (K := K) (d := d) hAb ha ha' haD hk
  obtain ⟨Z,hZ,hz⟩ := aggregate_transfer_nf (K := K) (d := d) ha (m+1)
  have hc' : 0 < C := by linarith
  have he' : 0 < E := by linarith
  refine ⟨Z*(E*C),one_le_mul_of_one_le_of_one_le hZ
    (one_le_mul_of_one_le_of_one_le hE hC),
    fun F hF hF1 hBad S T σ h hL hσ M hM hm => ?_⟩
  have hT := h.height
  have ht : 0 < T := by linarith
  have hl : 0 < Real.log T := by linarith
  rw [mul_assoc Z]
  refine hz F _ hl _ _ _ _ (by positivity) (fun t => ?_)
  obtain ⟨hu,hh,hv,hs⟩ := shift_parameters hl t
  have hnon : 0 ≤ 1/Real.log T := by positivity
  have hgram := moving_gram_nf S Prod.fst (fun j => j.2.1) F hh hnon (t / Real.log T)
    (length a D T) (test_bounds k ha haD hT)
  have hi := he F hF _ _ _ _ hu hl hh hv hs _ (log_length_le ha haD hT)
  have hj := hc F hF1 hBad _ _ _ h hL hσ M _ hu hm
  unfold aggregateNF
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (hgram.trans ((mul_le_mul hi hj (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
      (by positivity)).trans ?_))
  calc
    _ ≤ E * (1+|t|)^m * (S.card * (C * ((1+|t|) * (S.card * T^(-(a/32))) +
        (1+|t|) * T^(2*(D+a)*(1-σ))*M))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hc'.le
      exact add_le_add (le_mul_of_one_le_left (by positivity) hu) le_rfl
    _ = _ := by rw [pow_succ]; ring

lemma tail_identity_nf (F : Family K d) (ha : 0 < a) (hT : 2 ≤ T) (χ : CFT.Hecke K)
    {N : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) {X : ℝ} (hX : 0 < X) (hX' : X ≤ T^a)
    (Y : ℝ) (s : ℂ) :
    polyIdeal χ (coeffIdeal F ha (Real.log T)) N (cutoff k Y) s =
      (cutoff k Y 1 : ℂ) + polyIdeal χ (tailIdeal (coeffIdeal F ha (Real.log T))) N
        (band k X Y) s := by
  have ht : 0 < T := by linarith
  have hL := Real.log_pos (by linarith : 1 < T)
  have h0_mem : (0 : IdealFactor K) ∈ idealsUpTo K N := by
    rw [mem_idealsUpTo, idealNorm_zero]; exact hN
  have he : (cutoff k Y 1 : ℂ) =
      ∑ I ∈ idealsUpTo K N, if I = 0 then (cutoff k Y 1 : ℂ) else 0 := by simp [h0_mem]
  rw [polyIdeal_eq, polyIdeal_eq, he,← sum_add_distrib]
  refine sum_congr rfl fun I hI => ?_
  have hn' : (0:ℝ) < (idealNorm I : ℝ) := by exact_mod_cast idealNorm_pos I
  rcases eq_or_ne I 0 with rfl | hI0
  · simp [tailIdeal,coeffIdeal_zero F ha hL,idealNorm_zero]
  by_cases h : (idealNorm I : ℝ) ≤ X
  · have hl := Real.log_le_log hn' (h.trans hX')
    rw [Real.log_rpow ht] at hl
    simp [tailIdeal,hI0,coeffIdeal_flat F ha hL hl]
  · simp [tailIdeal,hI0,band,cutoff_vanish hk hX (not_le.mp h).le]

lemma detect_point_nf {S : Finset (MarkNF K)} (r : ReadyNF F p T) (h : SampleNF F S T σ)
    (hσ : 1-ξ/20 ≤ σ) {j : MarkNF K} (hj : j ∈ S) :
    ‖polyIdeal j.1 (tailIdeal (coeffIdeal F p.apos (Real.log T))) (length a D T)
      (test k a D T) j.2.1 + 1‖ ≤ 3/4 := by
  have hT := h.height
  have ht : 0 < T := by linarith
  have hξ := p.xpos
  let c := coeffIdeal F p.apos (Real.log T)
  let X := T^(a/2)
  let Y := T^D
  let b := width a T
  let N := length a D T
  have hx : 0 < X := Real.rpow_pos_of_pos ht _
  have hy : 0 < Y := Real.rpow_pos_of_pos ht _
  let f (v : ℝ) := polyIdeal j.1 (tailIdeal c) N (band k (dilate X b v) (dilate Y b v)) j.2.1
  let fseq := dirichletGroup (fun I => tailIdeal c I * heckeIdeal j.1 I)
  have hc : Continuous f := continuous_band_sum k N hx hy b
    (fun n => fseq n * (n:ℂ)^(-j.2.1))
  unfold polyIdeal
  rw [test,poly_averaged k N hx hy b]
  have he : (∫ v in (0:ℝ)..1, f v) + 1 = ∫ v in (0:ℝ)..1, f v + 1 := by
    rw [intervalIntegral.integral_add (hc.intervalIntegrable 0 1) intervalIntegrable_const]
    simp
  rw [show (∫ v in (0:ℝ)..1, HybridDensity.poly fseq N
    (band k (dilate X b v) (dilate Y b v)) j.2.1) = ∫ v in (0:ℝ)..1, f v by rfl, he]
  apply norm_average_le
  intro v hv
  obtain ⟨h1,h2,h3,h4⟩ := dilate_scales p.apos p.ale hT hv
  have hz : F.L_bad j.1 j.2.1 = 0 := zero_mark_nf (h.index j hj)
  obtain ⟨hl,hu⟩ := h.strip j hj
  unfold abscissaNF at hl hu
  have ha := r.approx _ h3 h4 j.1 (h.member j hj) j.2.1 j.2.1 (h.scale_le j hj)
    (by simp) (by linarith) (by linarith)
  rw [productNF,hz,zero_mul,sub_zero,
    tail_identity_nf F p.apos hT _ (length_ge p.apos p.ale hT)
      (show 1 ≤ k by have := p.large; omega) (zero_lt_one.trans_le h1) h2] at ha
  let V := cutoff k (dilate Y b v) 1
  have hy1 : 1 ≤ Y := Real.one_le_rpow (by linarith) (p.apos.le.trans p.ale)
  have hlV : 1/2 ≤ V := cutoff_first (hy1.trans h3) (r.long.trans h3)
  have huV : V ≤ 1 := cutoff_le_one _ (dilate_pos hy b v).le _
  have hv' : ‖1 - (V:ℂ)‖ ≤ 1/2 := by
    rw [← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr huV)]
    linarith
  change ‖(V:ℂ) + f v‖ ≤ 1/8 at ha
  rw [show f v + 1 = ((V:ℂ) + f v) + (1 - V) by ring]
  exact (norm_add_le _ _).trans (by linarith)

theorem detect_nf {S : Finset (MarkNF K)} (r : ReadyNF F p T) (h : SampleNF F S T σ)
    (hσ : 1-ξ/20 ≤ σ) :
    (S.card:ℝ)/4 ≤ ‖aggregateNF S (length a D T) (test k a D T)
      (coeffIdeal F p.apos (Real.log T))‖ := by
  let g (j : MarkNF K) := polyIdeal j.1 (tailIdeal (coeffIdeal F p.apos (Real.log T)))
    (length a D T) (test k a D T) j.2.1
  have hi : ‖∑ j ∈ S, (g j + 1)‖ ≤ ∑ _j ∈ S, (3/4:ℝ) :=
    norm_sum_le_of_le S (fun j hj => detect_point_nf r h hσ hj)
  rw [sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one] at hi
  have hn := norm_sub_le ((∑ j ∈ S,g j) + (S.card:ℂ)) (∑ j ∈ S,g j)
  rw [add_sub_cancel_left,Complex.norm_natCast] at hn
  change (S.card:ℝ)/4 ≤ ‖∑ j ∈ S, g j‖
  linarith

private lemma absorb_nf {C J X Y P : ℝ} (hC : 0 ≤ C) (hJ : 0 ≤ J) (hY : 0 ≤ Y)
    (hs : C * X ≤ 1/32) (hl : J/4 ≤ P)
    (hu : P^2 ≤ C * (J * (J * X + Y))) : J ≤ 32*C*Y := by
  rcases hJ.eq_or_lt with h | h
  · rw [← h]; positivity
  have hh := (pow_le_pow_left₀ (by positivity) hl 2).trans hu
  have he := mul_le_mul_of_nonneg_left hs (sq_nonneg J)
  apply le_of_mul_le_mul_left _ h
  linarith

private lemma pay_spacing_nf (ha : 0 < a) (ha' : a ≤ 1) (hT : 2 ≤ T) :
    1 + Real.log T * (1-σ) ≤ (1/a) * T^(a*(1-σ)) := by
  rw [Real.rpow_def_of_pos (by linarith : 0 < T),one_div,inv_mul_eq_div,le_div_iff₀ ha]
  linarith [Real.add_one_le_exp (Real.log T * (a*(1-σ)))]

theorem edge_sample_nf (hd : 1 ≤ d)
    (hAc : 1 ≤ A_cond) (hAb : 1 ≤ A_bad) (hδ : 0 < δ_arch)
    (hδ' : δ_arch ≤ 1/2) (hAp : 1 ≤ A_prime)
    (p : Parameters d k a D ξ) (hk : 2*d*Module.finrank ℚ K + 2 ≤ k)
    (hk' : heckeStripDeg K + 4 ≤ k) {ε : ℝ} (hc : 2*(D+a)+a ≤ (d:ℝ)+ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ (F : Family K d),
      F.UniformAdmissible A_cond A_bad δ_arch A_prime →
      ∀ σ : ℝ, 1-ξ/20 ≤ σ → σ ≤ 1 →
        ∀ S : Finset (MarkNF K), SampleNF F S T σ →
          (S.card:ℝ) ≤ C * T^(((d:ℝ)+ε)*(1-σ)) := by
  obtain ⟨M,hM,hm⟩ := uniform_spacing_nf (K := K) hd hAc hAb hδ hδ' hAp p hk
  obtain ⟨C,hC,hg⟩ := aggregate_bound_nf (K := K) (d := d) hAp hAb p.apos p.asmall p.ale hk'
  have ha := p.apos
  have hc0 : 0 < C := by linarith
  let E := 32*C*(M*(1/a))
  have hE : 0 ≤ E := by unfold E; positivity
  refine ⟨max 1 E,le_max_left _ _,?_⟩
  filter_upwards [hm,eventually_ready_nf (K := K) hd hAc hAb hδ hδ' hAp p hk,
    eventually_power_small (show 0 < a/32 by positivity) (by norm_num : (0:ℝ)<1/32) C]
    with T hs hready he
  intro F hf σ hσ hu S h
  have r := hready F hf
  have hT := h.height
  have ht : 0 < T := by linarith
  have hl : 0 < Real.log T := by linarith [r.log_ge]
  have hΔ := sub_nonneg.mpr hu
  have h1 : 31/32 ≤ σ := by linarith [p.xsmall]
  have h2 := hg F hf.primePower hf.baseLevel_ge_one hf.badNorm_le S T σ h r.log_ge h1 _
    (by positivity : 0 ≤ M*(1+Real.log T*(1-σ))) (hs F hf σ hσ hu S h)
  have h3 := detect_nf r h hσ
  refine (absorb_nf hc0.le (Nat.cast_nonneg _) (by positivity) he h3 h2).trans ?_
  calc
    _ ≤ 32*C*(T^(2*(D+a)*(1-σ)) * (M*((1/a)*T^(a*(1-σ))))) := by
      have hp := pay_spacing_nf (σ := σ) ha p.asmall hT
      gcongr
    _ = E*T^((2*(D+a)+a)*(1-σ)) := by
      unfold E
      rw [add_mul (2*(D+a)),Real.rpow_add ht]
      ring
    _ ≤ _ := mul_le_mul (le_max_right _ _)
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (mul_le_mul_of_nonneg_right hc hΔ))
      (by positivity) (by positivity)

/-- Uniform all-height conclusion after joining the near-one and fixed-margin
regimes. The constant remains independent of the family. -/
theorem numberFieldHybridLogFreeDensity_aux : Claim.numberFieldHybridLogFreeDensity := by
  intro K' _ _ d' hd A_cond' A_bad' δ_arch' A_prime' hAc hAb hδ hδ' hAp σ₀ ε h₀ hε
  obtain ⟨k₀,a',D',ξ',p₀,hcost⟩ := choose_parameters hd hε
  let k' := max k₀ (kRiesz K' d')
  have hp : Parameters d' k' a' D' ξ' :=
    ⟨p₀.apos,p₀.asmall,p₀.ale,p₀.xpos,p₀.xsmall,
      p₀.smooth.trans (le_max_left _ _),p₀.large.trans (le_max_left _ _),p₀.saving⟩
  have hk : 2*d'*Module.finrank ℚ K' + 2 ≤ k' := by
    have := smooth_le_kRiesz K' d'
    exact (by nlinarith : 2*d'*Module.finrank ℚ K' + 2 ≤ kRiesz K' d').trans
      (le_max_right _ _)
  have hk' : heckeStripDeg K' + 4 ≤ k' := by
    have := strip_le_kRiesz K' d'
    exact (by omega : heckeStripDeg K' + 4 ≤ kRiesz K' d').trans (le_max_right _ _)
  obtain ⟨C,hC,hnear⟩ := edge_sample_nf (K := K') hd hAc hAb hδ hδ' hAp hp hk hk' hcost
  have hξpos := p₀.xpos
  obtain ⟨Tfar,hTfar,hfar⟩ := fixed_margin_density_nf (K := K') hd hAc hAb hδ hδ' hAp h₀
    (by positivity : 0 < ε*(ξ'/20))
  obtain ⟨Tnear,htnear⟩ := eventually_atTop.mp hnear
  let H := max 2 (max Tnear Tfar)
  have hH : 1 ≤ H := by unfold H; linarith [le_max_left 2 (max Tnear Tfar)]
  have hC0 : 0 < C := by linarith
  refine ⟨C*H^((d':ℝ)+ε),by positivity,fun F hf T σ hT hσ hσ' Z hZ => ?_⟩
  let U := max H T
  have hU : 2 ≤ U := hT.trans (le_max_right _ _)
  have hUH : H ≤ U := le_max_left _ _
  let S := Z.biUnion (copiesNF F)
  have hs (m : MarkNF K') (hm : m ∈ S) : m.1 ∈ F.twists ∧
      F.analyticScale m.1 m.2.1 ≤ U ∧ 1+|ordinateNF m| ≤ U ∧
      (σ ≤ abscissaNF m ∧ abscissaNF m ≤ 1) ∧
      m.2.2 < analyticOrderNatAt (F.L_bad m.1) m.2.1 := by
    obtain ⟨z,hz,hc⟩ := mem_biUnion.mp hm
    obtain ⟨rfl,hi⟩ := (mem_copiesNF F z m).mp hc
    obtain ⟨hx,hscale,hheight,hlo,hhi⟩ := hZ _ hz
    refine ⟨hx,hscale.trans (le_max_right _ _),hheight.trans (le_max_right _ _),
      ⟨hlo,hhi⟩,?_⟩
    rw [multiplicity_L_bad hf hδ hx (by linarith : 1/2 < m.2.1.re)]
    exact hi
  have hsample : SampleNF F S U σ :=
    ⟨hU,fun m hm => (hs m hm).1,fun m hm => (hs m hm).2.1,
      fun m hm => (hs m hm).2.2.1,fun m hm => (hs m hm).2.2.2.1,
      fun m hm => (hs m hm).2.2.2.2⟩
  have hbound : (S.card:ℝ) ≤ C*U^(((d':ℝ)+ε)*(1-σ)) := by
    rcases le_total (1-ξ'/20) σ with hn|hn
    · exact htnear U ((le_max_left _ _).trans ((le_max_right _ _).trans hUH))
        F hf σ hn hσ' S hsample
    have hb := hfar F hf U σ ((le_max_right _ _).trans ((le_max_right _ _).trans hUH))
      hσ hσ' S hsample
    refine hb.trans ?_
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hC)
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    unfold densityExp
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : ξ'/20 ≤ 1-σ) hε.le]
  rw [count_copies_nf]
  refine hbound.trans ?_
  have hub : U ≤ H*T := max_le
    (le_mul_of_one_le_right (by positivity) (by linarith))
    (le_mul_of_one_le_left (by positivity) hH)
  have hp0 : 0 ≤ ((d':ℝ)+ε)*(1-σ) := mul_nonneg (by positivity) (sub_nonneg.mpr hσ')
  have hpu : ((d':ℝ)+ε)*(1-σ) ≤ (d':ℝ)+ε :=
    mul_le_of_le_one_right (by positivity) (by linarith)
  rw [mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC0.le
  refine (Real.rpow_le_rpow (by positivity) hub hp0).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hH hpu) (by positivity)

end TruthMines.Results.HeckeTwistDensity
