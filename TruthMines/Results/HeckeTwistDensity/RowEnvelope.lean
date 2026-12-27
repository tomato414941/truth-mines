module

public import TruthMines.Results.HeckeTwistDensity.Statement
import TruthMines.Core.NumberTheory.Arith.Prime.Summable
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Nonvanishing on the right half-plane and the parametric `c > 4` row envelope

This module establishes two foundational consequences of `Family.UniformAdmissible`:
1. Every completion `F.Λ χ` (`χ ∈ F.twists`) is nonvanishing on `Re(s) ≥ 2`
   (with `F.L χ s ≠ 0`), so `F.Λ χ` is not locally zero anywhere on `ℂ`, and
   every zero `F.Λ χ ρ = 0` contributes `1 ≤ analyticOrderNatAt (F.Λ χ) ρ`.
2. `Claim.degreeTwoRowEnvelope` follows unconditionally from
   `Claim.numberFieldHybridLogFreeDensity` for every slope `c > 4` and every
   height window `H ≥ 1`.
-/

@[expose] public section

namespace TruthMines.Results.HeckeTwistDensity

open Complex Finset NumberField
open scoped Classical Topology
open TruthMines.Core.NumberTheory.Arith

section Nonvanishing

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}
variable {A_cond A_bad δ_arch A_prime : ℝ}

/-- Finite product of convergent complex infinite products over an arbitrary index type. -/
lemma hasProd_finset_prod {ι α : Type*} {s : Finset ι} {f : ι → α → ℂ} {p : ι → ℂ}
    (hf : ∀ i ∈ s, HasProd (f i) (p i)) :
    HasProd (fun a => ∏ i ∈ s, f i a) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasProd_one]
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Local Satake or bad-Satake coefficient of `F.eulerDen χ v` at index `i`. -/
noncomputable def localCoeff (F : Family K d) (χ : CFT.Hecke K)
    (v : FinPlace K) (i : Fin d) : ℂ :=
  if v ∈ F.badPlaces then F.badSatake χ v i
  else F.satake v i * (χ.euler v : ℂ)

lemma eulerDen_eq_prod_localCoeff (F : Family K d) (χ : CFT.Hecke K)
    (v : FinPlace K) (s : ℂ) :
    F.eulerDen χ v s =
      ∏ i : Fin d, (1 - localCoeff F χ v i * (v.asIdeal.absNorm : ℂ) ^ (-s)) := by
  unfold Family.eulerDen localCoeff
  by_cases hv : v ∈ F.badPlaces <;> simp [hv]

lemma norm_hecke_euler_le_one (χ : CFT.Hecke K) (v : FinPlace K) :
    ‖(χ.euler v : ℂ)‖ ≤ 1 := by
  unfold CFT.Hecke.euler
  split_ifs <;> simp

lemma norm_localCoeff_le {F : Family K d}
    (hf : F.UniformAdmissible A_cond A_bad δ_arch A_prime)
    {χ : CFT.Hecke K} (hχ : χ ∈ F.twists) (v : FinPlace K) (i : Fin d) :
    ‖localCoeff F χ v i‖ ≤ Real.sqrt (v.asIdeal.absNorm : ℝ) := by
  unfold localCoeff
  by_cases hv : v ∈ F.badPlaces
  · simp only [ite_eq_left hv]
    exact hf.badSatake_le χ hχ v hv i
  · simp only [ite_eq_right hv, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_hecke_euler_le_one χ v)).trans
      (hf.satake_le v hv i)

lemma norm_localCoeff_term_le {F : Family K d}
    (hf : F.UniformAdmissible A_cond A_bad δ_arch A_prime)
    {χ : CFT.Hecke K} (hχ : χ ∈ F.twists) (v : FinPlace K) (i : Fin d)
    {s : ℂ} {r : ℝ} (hs : r ≤ s.re) :
    ‖localCoeff F χ v i * (v.asIdeal.absNorm : ℂ) ^ (-s)‖ ≤
      (v.asIdeal.absNorm : ℝ) ^ (-(r - 1 / 2)) := by
  have hNv_two : (2 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hNv_pos : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := by linarith
  have hNv_ge_one : (1 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by linarith
  rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNv_pos,
    Complex.neg_re]
  calc ‖localCoeff F χ v i‖ * (v.asIdeal.absNorm : ℝ) ^ (-s.re)
      ≤ Real.sqrt (v.asIdeal.absNorm : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-r) := by
        refine mul_le_mul (norm_localCoeff_le hf hχ v i) ?_ (by positivity) (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hNv_ge_one (neg_le_neg hs)
    _ = (v.asIdeal.absNorm : ℝ) ^ ((1 : ℝ) / 2) * (v.asIdeal.absNorm : ℝ) ^ (-r) := by
        rw [Real.sqrt_eq_rpow]
    _ = (v.asIdeal.absNorm : ℝ) ^ (-(r - 1 / 2)) := by
        rw [← Real.rpow_add hNv_pos]
        congr 1
        ring

/-- Every `F.eulerDen χ v s` is nonzero on `Re(s) > 1 / 2`. -/
lemma eulerDen_ne_zero_of_half_lt {F : Family K d}
    (hf : F.UniformAdmissible A_cond A_bad δ_arch A_prime)
    {χ : CFT.Hecke K} (hχ : χ ∈ F.twists) (v : FinPlace K)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    F.eulerDen χ v s ≠ 0 := by
  rw [eulerDen_eq_prod_localCoeff]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  have hNv_two : (2 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hlt : ‖localCoeff F χ v i * (v.asIdeal.absNorm : ℂ) ^ (-s)‖ < 1 := by
    refine (norm_localCoeff_term_le hf hχ v i le_rfl).trans_lt ?_
    exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  intro hzero
  have heq : localCoeff F χ v i * (v.asIdeal.absNorm : ℂ) ^ (-s) = 1 :=
    (sub_eq_zero.mp hzero).symm
  rw [heq, norm_one] at hlt
  exact lt_irrefl _ hlt

/-- For `Re(s) ≥ 2`, the Euler product `F.L χ s` is nonzero. -/
lemma family_L_ne_zero_of_two_le_re {F : Family K d}
    (hf : F.UniformAdmissible A_cond A_bad δ_arch A_prime)
    {χ : CFT.Hecke K} (hχ : χ ∈ F.twists) {s : ℂ} (hs : 2 ≤ s.re) :
    F.L χ s ≠ 0 := by
  have hsum_base : Summable (fun v : FinPlace K => (v.asIdeal.absNorm : ℝ) ^ (-(3 / 2 : ℝ))) :=
    FinPlace.summable_absNorm K (by norm_num : (1 : ℝ) < 3 / 2)
  let term (i : Fin d) (v : FinPlace K) : ℂ :=
    -(localCoeff F χ v i * (v.asIdeal.absNorm : ℂ) ^ (-s))
  have hterm_sum (i : Fin d) : Summable (fun v : FinPlace K => ‖term i v‖) := by
    refine hsum_base.of_nonneg_of_le (fun _ => norm_nonneg _) fun v => ?_
    rw [show ‖term i v‖ = ‖localCoeff F χ v i * (v.asIdeal.absNorm : ℂ) ^ (-s)‖ from norm_neg _]
    have hb := norm_localCoeff_term_le hf hχ v i hs
    rw [show -(2 - 1 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num] at hb
    exact hb
  have hterm_ne (i : Fin d) (v : FinPlace K) : 1 + term i v ≠ 0 := by
    have hNv_two : (2 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
    have hlt : ‖term i v‖ < 1 := by
      rw [show ‖term i v‖ = ‖localCoeff F χ v i * (v.asIdeal.absNorm : ℂ) ^ (-s)‖ from norm_neg _]
      refine (norm_localCoeff_term_le hf hχ v i hs).trans_lt ?_
      exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
    intro hz
    have h1 : term i v = -1 := eq_neg_of_add_eq_zero_right hz
    rw [h1, norm_neg, norm_one] at hlt
    exact lt_irrefl _ hlt
  have hprod_i (i : Fin d) :
      HasProd (fun v : FinPlace K => 1 + term i v) (∏' v : FinPlace K, (1 + term i v)) :=
    (multipliable_one_add_of_summable (hterm_sum i)).hasProd
  have hne_i (i : Fin d) : (∏' v : FinPlace K, (1 + term i v)) ≠ 0 :=
    tprod_one_add_ne_zero_of_summable (hterm_ne i) (hterm_sum i)
  have hden_prod :
      HasProd (fun v : FinPlace K => F.eulerDen χ v s)
        (∏ i : Fin d, ∏' v : FinPlace K, (1 + term i v)) := by
    have h := hasProd_finset_prod (s := Finset.univ) (fun i _ => hprod_i i)
    refine h.congr fun S => Finset.prod_congr rfl fun v _ => ?_
    dsimp only
    rw [eulerDen_eq_prod_localCoeff]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [term, sub_eq_add_neg]
  have hden_ne : (∏ i : Fin d, ∏' v : FinPlace K, (1 + term i v)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hne_i i
  have hinv_prod :
      HasProd (fun v : FinPlace K => (F.eulerDen χ v s)⁻¹)
        (∏ i : Fin d, ∏' v : FinPlace K, (1 + term i v))⁻¹ := by
    unfold HasProd
    simp_rw [Finset.prod_inv_distrib]
    exact Filter.Tendsto.inv₀ hden_prod hden_ne
  have heq := (hf.euler χ hχ s (by linarith)).unique hinv_prod
  rw [heq]
  exact inv_ne_zero hden_ne

/-- Every `F.Λ χ` (`χ ∈ F.twists`) is nonzero at `s = 2`. -/
lemma family_Λ_two_ne_zero {F : Family K d}
    (hf : F.UniformAdmissible A_cond A_bad δ_arch A_prime)
    {χ : CFT.Hecke K} (hχ : χ ∈ F.twists) :
    F.Λ χ 2 ≠ 0 := by
  have hL := family_L_ne_zero_of_two_le_re hf hχ (s := 2) (by norm_num)
  intro hzero
  apply hL
  simp [Family.L, hzero]

/-- At every zero `F.Λ χ ρ = 0` (`χ ∈ F.twists`), the analytic multiplicity
`analyticOrderNatAt (F.Λ χ) ρ` is at least `1`. -/
lemma analyticOrderNatAt_pos_of_zero {F : Family K d}
    (hf : F.UniformAdmissible A_cond A_bad δ_arch A_prime)
    {χ : CFT.Hecke K} (hχ : χ ∈ F.twists) {ρ : ℂ} (hzero : F.Λ χ ρ = 0) :
    1 ≤ analyticOrderNatAt (F.Λ χ) ρ := by
  have hdiff := hf.entire χ hχ
  have han : AnalyticOnNhd ℂ (F.Λ χ) Set.univ := fun w _ => hdiff.analyticAt w
  have hne_top : analyticOrderAt (F.Λ χ) ρ ≠ ⊤ := by
    refine han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ (2 : ℂ)) (Set.mem_univ ρ) ?_
    rw [(hdiff.analyticAt 2).analyticOrderAt_eq_zero.mpr (family_Λ_two_ne_zero hf hχ)]
    simp
  have hne_zero : analyticOrderAt (F.Λ χ) ρ ≠ 0 := by
    intro h0
    exact ((hdiff.analyticAt ρ).analyticOrderAt_eq_zero.mp h0) hzero
  unfold analyticOrderNatAt
  rcases hord : analyticOrderAt (F.Λ χ) ρ with _ | n
  · exact (hne_top hord).elim
  · have hn : n ≠ 0 := by
      intro hn0
      apply hne_zero
      rw [hord, hn0]
      rfl
    change 1 ≤ n
    exact Nat.one_le_iff_ne_zero.mpr hn

end Nonvanishing

/-! ## Deduction of `Claim.degreeTwoRowEnvelope` from `Claim.numberFieldHybridLogFreeDensity` -/

/-- `Claim.numberFieldHybridLogFreeDensity` implies the parametric `c > 4`
degree-two row envelope `Claim.degreeTwoRowEnvelope` across `a ∈ [1 / 2, 1]`
and every height window `H ≥ 1`. -/
theorem degreeTwoRowEnvelope_of_density
    (hMain : Claim.numberFieldHybridLogFreeDensity) :
    Claim.degreeTwoRowEnvelope := by
  intro K _ _ A_cond A_bad δ_arch A_prime B_row B_scale M_fiber c
    hA_cond hA_bad hδ_pos hδ_le hA_prime hB_row hB_scale hM_fiber hc
  let σ₀ : ℝ := 1 - 1 / c
  let ε : ℝ := c - 2
  have hc_pos : 0 < c := by linarith
  have hσ₀ : 3 / 4 < σ₀ := by
    unfold σ₀
    have h1 : 1 / c < 1 / 4 := one_div_lt_one_div_of_lt (by norm_num) hc
    linarith
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨C_dens, hC_dens_pos, hC_dens⟩ :=
    hMain K 2 (by decide) A_cond A_bad δ_arch A_prime
      hA_cond hA_bad hδ_pos hδ_le hA_prime σ₀ ε hσ₀ hε
  let C : ℝ := max B_row (M_fiber * C_dens * B_scale)
  have hC_pos : 0 < C := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro F hf ι _ rows τ U H a hU hH ha_lo ha_hi hrows_card hτ hfiber exc hexc_sub hexc_zero
  have hU_pos : 0 < U := by linarith
  have hU_ge_one : 1 ≤ U := by linarith
  have hnK_pos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hH_pow_ge_one : 1 ≤ H ^ (Module.finrank ℚ K) := one_le_pow₀ hH
  have hH_le_pow : H ≤ H ^ (Module.finrank ℚ K) := by
    simpa using pow_le_pow_right₀ hH (Nat.succ_le_of_lt hnK_pos)
  rcases lt_or_ge a σ₀ with ha_lt | ha_ge
  · -- Linear row-count regime `1 / 2 ≤ a < 1 - 1 / c`: `min 1 (c * (1 - a)) = 1`.
    have h1_lt : 1 < c * (1 - a) := by
      have hdiv : 1 / c < 1 - a := by unfold σ₀ at ha_lt; linarith
      have hm := mul_lt_mul_of_pos_left hdiv hc_pos
      rw [mul_one_div_cancel hc_pos.ne'] at hm
      exact hm
    have hmin : min (1 : ℝ) (c * (1 - a)) = 1 := min_eq_left h1_lt.le
    rw [hmin, Real.rpow_one]
    have hcard : (exc.card : ℝ) ≤ B_row * U :=
      (Nat.cast_le.mpr (Finset.card_le_card hexc_sub)).trans hrows_card
    calc (exc.card : ℝ)
        ≤ B_row * U := hcard
      _ ≤ C * U := mul_le_mul_of_nonneg_right (le_max_left _ _) hU_pos.le
      _ ≤ (C * H ^ (Module.finrank ℚ K)) * U :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC_pos.le hH_pow_ge_one) hU_pos.le
  · -- Log-free density regime `1 - 1 / c ≤ a ≤ 1`: `min 1 (c * (1 - a)) = c * (1 - a)`.
    have hca_nonneg : 0 ≤ c * (1 - a) :=
      mul_nonneg hc_pos.le (sub_nonneg.mpr ha_hi)
    have hca_le_one : c * (1 - a) ≤ 1 := by
      have hdiv : 1 - a ≤ 1 / c := by unfold σ₀ at ha_ge; linarith
      have hm := mul_le_mul_of_nonneg_left hdiv hc_pos.le
      rw [mul_one_div_cancel hc_pos.ne'] at hm
      exact hm
    have hmin : min (1 : ℝ) (c * (1 - a)) = c * (1 - a) := min_eq_right hca_le_one
    rw [hmin]
    let ρ_fn (i : ι) : ℂ := if h : i ∈ exc then (hexc_zero i h).choose else 0
    let pair_fn (i : ι) : CFT.Hecke K × ℂ := (τ i, ρ_fn i)
    let Z : Finset (CFT.Hecke K × ℂ) := exc.image pair_fn
    let T : ℝ := B_scale * U * H ^ (Module.finrank ℚ K)
    have hBU_ge_two : 2 ≤ B_scale * U := by nlinarith [hB_scale, hU]
    have hT_ge_two : 2 ≤ T :=
      hBU_ge_two.trans (le_mul_of_one_le_right (by positivity) hH_pow_ge_one)
    have hH_le_T : H ≤ T := by
      calc H ≤ H ^ (Module.finrank ℚ K) := hH_le_pow
        _ ≤ (B_scale * U) * H ^ (Module.finrank ℚ K) :=
            le_mul_of_one_le_left (by positivity) (by linarith)
    have hZ_spec : ∀ p ∈ Z, p.1 ∈ F.twists ∧
        F.analyticScale p.1 p.2 ≤ T ∧ 1 + |p.2.im| ≤ T ∧
        a ≤ p.2.re ∧ p.2.re ≤ 1 := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      have hspec := (hexc_zero i hi).choose_spec
      have hρ_eq : ρ_fn i = (hexc_zero i hi).choose := dite_eq_left hi
      dsimp only [pair_fn]
      rw [hρ_eq]
      exact ⟨hτ i (hexc_sub hi), hspec.2.2.1, hspec.2.1.trans hH_le_T,
        hspec.2.2.2.1, hspec.2.2.2.2⟩
    have hZ_ord_pos : ∀ p ∈ Z, (1 : ℝ) ≤ (analyticOrderNatAt (F.Λ p.1) p.2 : ℝ) := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      have hspec := (hexc_zero i hi).choose_spec
      have hρ_eq : ρ_fn i = (hexc_zero i hi).choose := dite_eq_left hi
      dsimp only [pair_fn]
      rw [hρ_eq]
      exact_mod_cast analyticOrderNatAt_pos_of_zero hf (hτ i (hexc_sub hi)) hspec.1
    have hcard_fiber : (exc.card : ℝ) ≤ M_fiber * (Z.card : ℝ) := by
      have hdecomp : exc.card = ∑ p ∈ Z, (exc.filter fun i => pair_fn i = p).card := by
        simpa using (Finset.sum_fiberwise_of_maps_to
          (s := exc) (t := Z) (g := pair_fn)
          (fun i hi => Finset.mem_image_of_mem pair_fn hi) (fun _ => (1 : ℕ))).symm
      have hcast : (exc.card : ℝ) =
          ∑ p ∈ Z, ((exc.filter fun i => pair_fn i = p).card : ℝ) := by
        exact_mod_cast hdecomp
      rw [hcast]
      calc ∑ p ∈ Z, ((exc.filter fun i => pair_fn i = p).card : ℝ)
          ≤ ∑ p ∈ Z, ((rows.filter fun i => τ i = p.1).card : ℝ) := by
            refine Finset.sum_le_sum fun p _ => Nat.cast_le.mpr (Finset.card_le_card ?_)
            intro i hi
            obtain ⟨hi_exc, hpair⟩ := Finset.mem_filter.mp hi
            exact Finset.mem_filter.mpr ⟨hexc_sub hi_exc, congrArg Prod.fst hpair⟩
        _ ≤ ∑ _p ∈ Z, M_fiber := Finset.sum_le_sum fun p _ => hfiber p.1
        _ = M_fiber * (Z.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hZ_le_sum : (Z.card : ℝ) ≤ ∑ p ∈ Z, (analyticOrderNatAt (F.Λ p.1) p.2 : ℝ) := by
      calc (Z.card : ℝ) = ∑ _p ∈ Z, (1 : ℝ) := by simp
        _ ≤ ∑ p ∈ Z, (analyticOrderNatAt (F.Λ p.1) p.2 : ℝ) :=
            Finset.sum_le_sum hZ_ord_pos
    have hdens := hC_dens F hf T a hT_ge_two ha_ge ha_hi Z hZ_spec
    have hexp_eq : ((↑(2 : ℕ) : ℝ) + ε) * (1 - a) = c * (1 - a) := by
      unfold ε
      push_cast
      ring
    rw [hexp_eq] at hdens
    have hT_pow : T ^ (c * (1 - a)) ≤
        B_scale * U ^ (c * (1 - a)) * H ^ (Module.finrank ℚ K) := by
      unfold T
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
      have hB_pow : B_scale ^ (c * (1 - a)) ≤ B_scale := by
        simpa using Real.rpow_le_rpow_of_exponent_le hB_scale hca_le_one
      have hH_pow : (H ^ (Module.finrank ℚ K)) ^ (c * (1 - a)) ≤ H ^ (Module.finrank ℚ K) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hH_pow_ge_one hca_le_one
      refine mul_le_mul ?_ hH_pow (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right hB_pow (by positivity)
    have hC_sub : M_fiber * C_dens * B_scale ≤ C := le_max_right _ _
    calc
      (exc.card : ℝ) ≤ M_fiber * (Z.card : ℝ) := hcard_fiber
      _ ≤ M_fiber * (∑ p ∈ Z, (analyticOrderNatAt (F.Λ p.1) p.2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hZ_le_sum (by linarith)
      _ ≤ M_fiber * (C_dens * T ^ (c * (1 - a))) :=
          mul_le_mul_of_nonneg_left hdens (by linarith)
      _ ≤ M_fiber * (C_dens * (B_scale * U ^ (c * (1 - a)) * H ^ (Module.finrank ℚ K))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hT_pow hC_dens_pos.le) (by linarith)
      _ = (M_fiber * C_dens * B_scale) * H ^ (Module.finrank ℚ K) * U ^ (c * (1 - a)) := by
          ring
      _ ≤ C * H ^ (Module.finrank ℚ K) * U ^ (c * (1 - a)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_sub (by positivity))
            (by positivity)

end TruthMines.Results.HeckeTwistDensity
