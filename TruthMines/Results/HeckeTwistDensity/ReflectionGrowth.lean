module

public import TruthMines.Results.HeckeTwistDensity.UnboundedArchimedean
public import TruthMines.Results.HeckeTwistDensity.RowEnvelope
public import TruthMines.Results.HeckeTwistDensity.HeckeCorrelation
public import TruthMines.Results.HybridDensity.LocalJensen
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Vertically-Anchored Reflection, Strip Growth, and Local Jensen Bounds

This module proves family-uniform analytic continuation, reflection, Phragmén–Lindelöf
strip bounds, and Jensen local zero-count bounds for the bad-place-stripped entire
function `F.L_bad χ s = F.L χ s * ∏_{v ∈ F.badPlaces} F.eulerDen χ v s`:

1. **Entirety, finite order, and multiplicity preservation**:
   `differentiable_L_bad`, `translated_finiteOrder_L_bad`, and
   `multiplicity_L_bad : analyticOrderNatAt (F.L_bad χ) s = analyticOrderNatAt (F.Λ χ) s`
   for `1 / 2 < s.re`.
2. **Vertically-anchored reflection (`reflection_L_bad`)**:
   Anchoring at any reference point `ρ : ℂ` separates the `T`-scale
   `(F.analyticScale χ ρ) ^ (d * (1/2 - s.re))` (independent of `[K : ℚ]`)
   from the vertical offset `(1 + |s.im - ρ.im|) ^ (d * [K : ℚ] * (1/2 - s.re))`,
   while bounding bad-place Euler factors uniformly via `F.badPlaces.card ≤ ⌈A_bad⌉₊`.
3. **Family-uniform strip & near-edge growth (`strip_bound_L_bad`, `growth_bound_L_bad`)**:
   Applies `HeckeGrowth.uniform_strip_on` to eliminate qualitative `finiteOrder`
   constants and obtain family-uniform upper bounds on `-1 ≤ s.re ≤ 4` and
   `-ξ ≤ s.re ≤ 4`, plus family-uniform lower bound `1 ≤ ‖F.L_bad χ s‖ * B_strip`
   on `2 ≤ s.re` via Dirichlet inverse `bCoeff F`.
4. **Marked zero samples & Jensen row crowding (`SampleNF`, `crowdNF_bound`,
   `local_jensen_nf`, `count_copies_nf`)**.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.HeckeTwistDensity

open Complex Finset Metric MeromorphicOn NumberField
open scoped ComplexConjugate Classical
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Results.HybridDensity

/-! ## Section 1: Entirety, finite order, and multiplicity of `F.L_bad` -/

section EntiretyAndMultiplicity

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}

/-- Entire ordinary factor converting `F.Λ χ` into `F.L χ`. -/
noncomputable def ordinaryFactorNF (F : Family K d) (χ : CFT.Hecke K) (s : ℂ) : ℂ :=
  (F.conductor χ : ℂ) ^ (-s / 2) *
    ∏ j : Fin (d * Module.finrank ℚ K), (Gammaℝ (s + F.shift χ j))⁻¹

lemma familyL_eq_mul_factor (F : Family K d) (χ : CFT.Hecke K) (s : ℂ) :
    F.L χ s = F.Λ χ s * ordinaryFactorNF F χ s := by
  unfold Family.L ordinaryFactorNF
  ring

lemma differentiable_ordinaryFactorNF {F : Family K d}
    {A_cond A_bad δ_arch A_prime : ℝ}
    (hf : F.UniformAdmissible A_cond A_bad δ_arch A_prime)
    {χ : CFT.Hecke K} (hχ : χ ∈ F.twists) :
    Differentiable ℂ (ordinaryFactorNF F χ) := by
  have hp := Complex.ofReal_ne_zero.mpr (hf.conductor_le χ hχ).1.ne'
  unfold ordinaryFactorNF
  refine Differentiable.mul ?_ ?_
  · exact (differentiable_id.neg.div_const 2).const_cpow (.inl hp)
  · exact Differentiable.fun_finsetProd fun j _ =>
      differentiable_Gammaℝ_inv.comp (differentiable_id.add_const (F.shift χ j))

lemma differentiable_familyL {F : Family K d}
    {A_cond A_bad δ_arch A_prime : ℝ}
    (hf : F.UniformAdmissible A_cond A_bad δ_arch A_prime)
    {χ : CFT.Hecke K} (hχ : χ ∈ F.twists) :
    Differentiable ℂ (F.L χ) := by
  have heq : F.L χ = fun s => F.Λ χ s * ordinaryFactorNF F χ s :=
    funext (familyL_eq_mul_factor F χ)
  rw [heq]
  exact (hf.entire χ hχ).mul (differentiable_ordinaryFactorNF hf hχ)

lemma differentiable_familyEulerDen (F : Family K d) (χ : CFT.Hecke K)
    (v : FinPlace K) :
    Differentiable ℂ (F.eulerDen χ v) := by
  have hne : (v.asIdeal.absNorm : ℂ) ≠ 0 := by
    have : 0 < v.asIdeal.absNorm :=
      lt_trans Nat.zero_lt_one (HeightOneSpectrum.one_lt_absNorm v)
    exact_mod_cast this.ne'
  have hpow : Differentiable ℂ (fun s : ℂ => (v.asIdeal.absNorm : ℂ) ^ (-s)) :=
    differentiable_id.neg.const_cpow (.inl hne)
  have heq : F.eulerDen χ v =
      fun s => ∏ i : Fin d, (1 - localCoeff F χ v i * (v.asIdeal.absNorm : ℂ) ^ (-s)) :=
    funext (eulerDen_eq_prod_localCoeff F χ v)
  rw [heq]
  exact Differentiable.fun_finsetProd fun i _ =>
    differentiable_const (1 : ℂ) |>.sub ((differentiable_const _).mul hpow)

/-- `F.L_bad χ` is entire on `ℂ`. -/
theorem differentiable_L_bad {F : Family K d}
    {A_cond A_bad δ_arch A_prime : ℝ}
    (hf : F.UniformAdmissible A_cond A_bad δ_arch A_prime)
    {χ : CFT.Hecke K} (hχ : χ ∈ F.twists) :
    Differentiable ℂ (F.L_bad χ) := by
  unfold Family.L_bad
  exact (differentiable_familyL hf hχ).mul
    (Differentiable.fun_finsetProd fun v _ => differentiable_familyEulerDen F χ v)

/-- `F.L_bad χ` has qualitative finite order after any translation `z ↦ z + c`. -/
theorem translated_finiteOrder_L_bad {F : Family K d}
    {A_cond A_bad δ_arch A_prime : ℝ}
    (hf : F.UniformAdmissible A_cond A_bad δ_arch A_prime)
    {χ : CFT.Hecke K} (hχ : χ ∈ F.twists) (c : ℂ) :
    ∃ (b : ℝ) (m : ℕ), 0 < b ∧
      ∀ z : ℂ, ‖F.L_bad χ (z + c)‖ ≤ Real.exp (b * (1 + ‖z‖) ^ m) := by
  obtain ⟨b₀, m₀, hb₀, hΛ⟩ := hf.finiteOrder χ hχ
  let m : ℕ := max m₀ 2
  have hm_ge1 : 1 ≤ m := by dsimp [m]; omega
  have hm_ge2 : 2 ≤ m := le_max_right _ _
  have hm_gem0 : m₀ ≤ m := le_max_left _ _
  -- Bound `(F.conductor χ : ℂ) ^ (-w / 2)`
  have hcond_pos : 0 < F.conductor χ := (hf.conductor_le χ hχ).1
  let b_cond : ℝ := |Real.log (F.conductor χ)| + 1
  have hcond_bd (w : ℂ) :
      ‖(F.conductor χ : ℂ) ^ (-w / 2)‖ ≤ Real.exp (b_cond * (1 + ‖w‖) ^ m) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hcond_pos,
      Real.rpow_def_of_pos hcond_pos, Real.exp_le_exp]
    have hre : |(-w / 2).re| ≤ ‖w‖ := by
      have h1 : |(-w / 2).re| ≤ ‖-w / 2‖ := abs_re_le_norm _
      rw [norm_div, norm_neg, Complex.norm_ofNat] at h1
      linarith [norm_nonneg w]
    have h1 : Real.log (F.conductor χ) * (-w / 2).re ≤
        |Real.log (F.conductor χ)| * |(-w / 2).re| := by
      rw [← abs_mul]; exact le_abs_self _
    have hpow : 1 + ‖w‖ ≤ (1 + ‖w‖) ^ m :=
      le_self_pow₀ (by linarith [norm_nonneg w]) (by omega)
    dsimp [b_cond]
    nlinarith [abs_nonneg (Real.log (F.conductor χ)), norm_nonneg w]
  -- Bound `∏ j, (Gammaℝ (w + F.shift χ j))⁻¹`
  choose b_arch hb_arch_pos hb_arch using
    fun j : Fin (d * Module.finrank ℚ K) => inv_realGamma_entire_order (F.shift χ j)
  let B_arch : ℝ := ∑ j : Fin (d * Module.finrank ℚ K), b_arch j
  have harch_bd (w : ℂ) :
      ‖∏ j : Fin (d * Module.finrank ℚ K), (Gammaℝ (w + F.shift χ j))⁻¹‖ ≤
        Real.exp (B_arch * (1 + ‖w‖) ^ m) := by
    rw [norm_prod]
    have hprod_exp :
        (∏ j : Fin (d * Module.finrank ℚ K), ‖(Gammaℝ (w + F.shift χ j))⁻¹‖) ≤
          ∏ j : Fin (d * Module.finrank ℚ K), Real.exp (b_arch j * (1 + ‖w‖) ^ m) := by
      classical
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
      refine (hb_arch j w).trans (Real.exp_le_exp.mpr ?_)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith [norm_nonneg w]) hm_ge2) (hb_arch_pos j).le
    refine hprod_exp.trans ?_
    rw [← Real.exp_sum, ← Finset.sum_mul]
  -- Bound `∏ v ∈ F.badPlaces, F.eulerDen χ v w`
  let b_loc (v : FinPlace K) : ℝ := (d : ℝ) * (2 + Real.log (v.asIdeal.absNorm : ℝ))
  let B_bad : ℝ := ∑ v ∈ F.badPlaces, b_loc v
  have hbad_bd (w : ℂ) :
      ‖∏ v ∈ F.badPlaces, F.eulerDen χ v w‖ ≤ Real.exp (B_bad * (1 + ‖w‖) ^ m) := by
    rw [norm_prod]
    have h1 :
        (∏ v ∈ F.badPlaces, ‖F.eulerDen χ v w‖) ≤
          ∏ v ∈ F.badPlaces, Real.exp (b_loc v * (1 + ‖w‖) ^ m) := by
      classical
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v hv => ?_
      rw [eulerDen_eq_prod_localCoeff, norm_prod]
      have hv_pos : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
        have : 1 < v.asIdeal.absNorm := HeightOneSpectrum.one_lt_absNorm v
        exact_mod_cast (lt_trans Nat.zero_lt_one this)
      have hv_ge1 : (1 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
        have : 1 < v.asIdeal.absNorm := HeightOneSpectrum.one_lt_absNorm v
        exact_mod_cast this.le
      have hfac (i : Fin d) :
          ‖1 - localCoeff F χ v i * (v.asIdeal.absNorm : ℂ) ^ (-w)‖ ≤
            Real.exp ((2 + Real.log (v.asIdeal.absNorm : ℝ)) * (1 + ‖w‖) ^ m) := by
        have htri := norm_sub_le (1 : ℂ) (localCoeff F χ v i * (v.asIdeal.absNorm : ℂ) ^ (-w))
        rw [norm_one, norm_mul, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hv_pos, Complex.neg_re] at htri
        have hlc := norm_localCoeff_le hf hχ v i
        rw [Real.sqrt_eq_rpow] at hlc
        have hexp_le : -w.re ≤ ‖w‖ := (neg_le_abs w.re).trans (abs_re_le_norm w)
        have hr1 : (v.asIdeal.absNorm : ℝ) ^ (1 / 2 : ℝ) * (v.asIdeal.absNorm : ℝ) ^ (-w.re) ≤
            (v.asIdeal.absNorm : ℝ) ^ (1 + ‖w‖) := by
          rw [← Real.rpow_add hv_pos]
          exact Real.rpow_le_rpow_of_exponent_le hv_ge1 (by linarith)
        have h1_exp : (1 : ℝ) + (v.asIdeal.absNorm : ℝ) ^ (1 + ‖w‖) ≤
            Real.exp 1 * Real.exp (Real.log (v.asIdeal.absNorm : ℝ) * (1 + ‖w‖)) := by
          rw [← Real.rpow_def_of_pos hv_pos]
          have ha : (1 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) ^ (1 + ‖w‖) :=
            Real.one_le_rpow hv_ge1 (by linarith [norm_nonneg w])
          have he1 : (2 : ℝ) ≤ Real.exp 1 := by
            linarith [Real.add_one_le_exp (1 : ℝ)]
          nlinarith
        refine (htri.trans (add_le_add_right
          ((mul_le_mul_of_nonneg_right hlc (by positivity)).trans hr1) 1)).trans
          (h1_exp.trans ?_)
        rw [← Real.exp_add, Real.exp_le_exp]
        have hpow : 1 + ‖w‖ ≤ (1 + ‖w‖) ^ m :=
          le_self_pow₀ (by linarith [norm_nonneg w]) (by omega)
        have hlog_nn : 0 ≤ Real.log (v.asIdeal.absNorm : ℝ) := Real.log_nonneg hv_ge1
        nlinarith [norm_nonneg w]
      refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hfac i).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      dsimp [b_loc]
      linarith
    refine h1.trans ?_
    rw [← Real.exp_sum, ← Finset.sum_mul]
  let B_all : ℝ := b₀ + b_cond + B_arch + B_bad
  have hB_pos : 0 < B_all := by
    have h1 : 0 ≤ b_cond := by dsimp [b_cond]; positivity
    have h2 : 0 ≤ B_arch := Finset.sum_nonneg fun j _ => (hb_arch_pos j).le
    have h3 : 0 ≤ B_bad := Finset.sum_nonneg fun v _ => by
      dsimp [b_loc]
      have : (1 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
        have : 1 < v.asIdeal.absNorm := HeightOneSpectrum.one_lt_absNorm v
        exact_mod_cast this.le
      exact mul_nonneg (Nat.cast_nonneg d) (by linarith [Real.log_nonneg this])
    dsimp [B_all]; linarith
  refine ⟨B_all * (1 + ‖c‖) ^ m, m, by positivity, fun z => ?_⟩
  let w := z + c
  have hLb : F.L_bad χ w =
      F.Λ χ w * (F.conductor χ : ℂ) ^ (-w / 2) *
        (∏ j : Fin (d * Module.finrank ℚ K), (Gammaℝ (w + F.shift χ j))⁻¹) *
        (∏ v ∈ F.badPlaces, F.eulerDen χ v w) := by
    unfold Family.L_bad Family.L; ring
  have hΛ_m : ‖F.Λ χ w‖ ≤ Real.exp (b₀ * (1 + ‖w‖) ^ m) := by
    refine (hΛ w).trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith [norm_nonneg w]) hm_gem0) hb₀.le
  rw [hLb, norm_mul, norm_mul, norm_mul]
  have hmul := mul_le_mul
    (mul_le_mul (mul_le_mul hΛ_m (hcond_bd w) (norm_nonneg _) (by positivity))
      (harch_bd w) (norm_nonneg _) (by positivity))
    (hbad_bd w) (norm_nonneg _) (by positivity)
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add] at hmul
  refine hmul.trans (Real.exp_le_exp.mpr ?_)
  have hw_le : 1 + ‖w‖ ≤ (1 + ‖c‖) * (1 + ‖z‖) := by
    dsimp [w]
    nlinarith [norm_add_le z c, mul_nonneg (norm_nonneg c) (norm_nonneg z)]
  have hpow_le : (1 + ‖w‖) ^ m ≤ (1 + ‖c‖) ^ m * (1 + ‖z‖) ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hw_le m
  calc
    b₀ * (1 + ‖w‖) ^ m + b_cond * (1 + ‖w‖) ^ m +
        B_arch * (1 + ‖w‖) ^ m + B_bad * (1 + ‖w‖) ^ m
      = B_all * (1 + ‖w‖) ^ m := by dsimp [B_all]; ring
    _ ≤ B_all * ((1 + ‖c‖) ^ m * (1 + ‖z‖) ^ m) :=
        mul_le_mul_of_nonneg_left hpow_le hB_pos.le
    _ = B_all * (1 + ‖c‖) ^ m * (1 + ‖z‖) ^ m := by ring

/-- On `1 / 2 < s.re`, `F.L_bad χ` has the exact same zero multiplicity as `F.Λ χ`. -/
theorem multiplicity_L_bad {F : Family K d}
    {A_cond A_bad δ_arch A_prime : ℝ}
    (hf : F.UniformAdmissible A_cond A_bad δ_arch A_prime) (hδ : 0 < δ_arch)
    {χ : CFT.Hecke K} (hχ : χ ∈ F.twists) {s : ℂ} (hs : 1 / 2 < s.re) :
    analyticOrderNatAt (F.L_bad χ) s = analyticOrderNatAt (F.Λ χ) s := by
  let E (w : ℂ) : ℂ := ordinaryFactorNF F χ w * ∏ v ∈ F.badPlaces, F.eulerDen χ v w
  have hE_diff : Differentiable ℂ E :=
    (differentiable_ordinaryFactorNF hf hχ).mul
      (Differentiable.fun_finsetProd fun v _ => differentiable_familyEulerDen F χ v)
  have heq : F.L_bad χ = fun w => F.Λ χ w * E w := by
    funext w
    unfold Family.L_bad
    rw [familyL_eq_mul_factor]
    dsimp [E]; ring
  have hE_ne : E s ≠ 0 := by
    dsimp [E, ordinaryFactorNF]
    have hp := Complex.ofReal_ne_zero.mpr (hf.conductor_le χ hχ).1.ne'
    refine mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hp)) ?_) ?_
    · refine Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero ?_
      refine Gammaℝ_ne_zero_of_re_pos ?_
      rw [add_re]
      linarith [hf.arch_gap χ hχ j]
    · exact Finset.prod_ne_zero_iff.mpr fun v _ => eulerDen_ne_zero_of_half_lt hf hχ v hs
  have haΛ := (hf.entire χ hχ).analyticAt s
  have haE := hE_diff.analyticAt s
  rw [heq]
  change (analyticOrderAt (fun w => F.Λ χ w * E w) s).toNat = (analyticOrderAt (F.Λ χ) s).toNat
  have hmul : (fun w => F.Λ χ w * E w) = F.Λ χ * E := rfl
  rw [hmul, analyticOrderAt_mul haΛ haE, haE.analyticOrderAt_eq_zero.mpr hE_ne, add_zero]

end EntiretyAndMultiplicity

/-! ## Section 2: Vertically-anchored family-uniform reflection and strip bounds -/

section VerticallyAnchoredReflection

variable {K : Type} [Field K] [NumberField K] {d : ℕ}

private lemma badPlaces_card_le' {S : Finset (FinPlace K)} {A_bad : ℝ}
    (_hA : 1 ≤ A_bad) (hbad : (∏ v ∈ S, (v.asIdeal.absNorm : ℝ)) ≤ A_bad) :
    S.card ≤ ⌈A_bad⌉₊ := by
  have h2_pow : (2 : ℝ) ^ S.card ≤ ∏ v ∈ S, (v.asIdeal.absNorm : ℝ) := by
    rw [← Finset.prod_const]
    classical
    refine Finset.prod_le_prod₀ (fun _ _ => zero_le_two) fun v _ => ?_
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  have hcard_le : (S.card : ℝ) ≤ (2 : ℝ) ^ S.card := by
    exact_mod_cast Nat.lt_two_pow_self.le
  have hceil : A_bad ≤ (⌈A_bad⌉₊ : ℝ) := Nat.le_ceil A_bad
  have : (S.card : ℝ) ≤ (⌈A_bad⌉₊ : ℝ) := (hcard_le.trans (h2_pow.trans hbad)).trans hceil
  exact_mod_cast this

private lemma norm_reflection_familyL {F : Family K d}
    {A_cond A_bad δ_arch A_prime : ℝ}
    (hf : F.UniformAdmissible A_cond A_bad δ_arch A_prime) (hδ : 0 < δ_arch)
    {χ : CFT.Hecke K} (hχ : χ ∈ F.twists) {s : ℂ} (hs : s.re < 1 / 2) :
    ‖F.L χ s‖ = (F.conductor χ) ^ (1 / 2 - s.re) *
      (∏ j : Fin (d * Module.finrank ℚ K),
        ‖Gammaℝ (1 - conj s + F.shift χ j) / Gammaℝ (s + F.shift χ j)‖) *
      ‖F.L χ (1 - conj s)‖ := by
  let w := 1 - conj s
  have hw : 1 / 2 < w.re := by simp [w]; linarith
  have hc_pos := (hf.conductor_le χ hχ).1
  have hnorm_L (z : ℂ) :
      ‖F.L χ z‖ = ‖F.Λ χ z‖ * (F.conductor χ) ^ (-z.re / 2) *
        (∏ j : Fin (d * Module.finrank ℚ K), ‖Gammaℝ (z + F.shift χ j)‖)⁻¹ := by
    rw [Family.L, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hc_pos,
      Finset.prod_inv_distrib, norm_inv, norm_prod]
    simp
  have hP : (∏ j : Fin (d * Module.finrank ℚ K), ‖Gammaℝ (w + F.shift χ j)‖) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ => norm_ne_zero_iff.mpr ?_
    refine Gammaℝ_ne_zero_of_re_pos ?_
    rw [add_re]; linarith [hf.arch_gap χ hχ j]
  have he : -s.re / 2 = (1 / 2 - s.re) + (-w.re / 2) := by simp [w]; ring
  rw [hnorm_L s, hf.reflection χ hχ s, norm_mul, hf.unit χ hχ, one_mul,
    norm_conj, hnorm_L w, he, Real.rpow_add hc_pos]
  simp_rw [norm_div, Finset.prod_div_distrib]
  simp only [div_eq_mul_inv]
  dsimp only [w] at hP ⊢
  field_simp [hP]

lemma analyticScale_ge_one (F : Family K d) (hF1 : 1 ≤ F.baseLevel)
    (χ : CFT.Hecke K) (s : ℂ) : 1 ≤ F.analyticScale χ s :=
  (one_le_conductorNorm_hecke χ).trans (conductorNorm_le_analyticScale F hF1 χ s)

/-- **Family-uniform vertically-anchored reflection inequality for `F.L_bad`**:
For `1 / 2 < a ≤ 3 / 4`, the constant `R_bad ≥ 1` depends only on
`(K, d, A_cond, A_bad, δ_arch, a)` (never on `F`), the conductor-shift scale
appears with exponent `d * (1/2 - s.re)` (independent of `[K : ℚ]`), and the
vertical offset from `ρ.im` appears with exponent `d * [K : ℚ] * (1/2 - s.re)`. -/
theorem reflection_L_bad (hd : 1 ≤ d)
    {A_cond A_bad δ_arch a : ℝ}
    (hAc : 1 ≤ A_cond) (hAb : 1 ≤ A_bad) (hδ : 0 < δ_arch) (hδ' : δ_arch ≤ 1 / 2)
    (ha : 1 / 2 < a) (_ha' : a ≤ 3 / 4) :
    ∃ R_bad : ℝ, 1 ≤ R_bad ∧
      ∀ {A_prime : ℝ} (F : Family K d),
        F.UniformAdmissible A_cond A_bad δ_arch A_prime →
        ∀ χ ∈ F.twists, ∀ (ρ s : ℂ), -1 ≤ s.re → s.re ≤ 1 - a →
          ‖F.L_bad χ s‖ ≤
            R_bad *
              (F.analyticScale χ ρ) ^ ((d : ℝ) * (1 / 2 - s.re)) *
              (1 + |s.im - ρ.im|) ^
                (((d * Module.finrank ℚ K : ℕ) : ℝ) * (1 / 2 - s.re)) *
              ‖F.L_bad χ (1 - conj s)‖ := by
  obtain ⟨C_arch, hC_arch, hΓ⟩ := realGamma_reflection_unbounded hδ hδ'
  let n_K : ℕ := Module.finrank ℚ K
  let ξ_a : ℝ := a - 1 / 2
  have hξ_pos : 0 < ξ_a := by dsimp [ξ_a]; linarith
  have h2_rpow_lt : (2 : ℝ) ^ (-ξ_a) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hgap_pos : 0 < 1 - (2 : ℝ) ^ (-ξ_a) := sub_pos.mpr h2_rpow_lt
  have hinv_ge1 : 1 ≤ (1 - (2 : ℝ) ^ (-ξ_a))⁻¹ := by
    rw [one_le_inv₀ hgap_pos]
    linarith [Real.rpow_pos_of_pos zero_lt_two (-ξ_a)]
  let C_bad_left : ℝ := A_bad ^ (3 * d)
  let C_bad_right : ℝ := ((1 - (2 : ℝ) ^ (-ξ_a))⁻¹) ^ (d * ⌈A_bad⌉₊)
  let R_bad : ℝ := A_cond ^ 2 * C_arch ^ (d * n_K) * C_bad_left * C_bad_right
  have hR_ge1 : 1 ≤ R_bad := by
    dsimp [R_bad, C_bad_left, C_bad_right]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hAc) (one_le_pow₀ hC_arch))
        (one_le_pow₀ hAb))
      (one_le_pow₀ hinv_ge1)
  refine ⟨R_bad, hR_ge1, fun F hf χ hχ ρ s hs hs' => ?_⟩
  have hs_lt : s.re < 1 / 2 := by linarith
  let e : ℝ := 1 / 2 - s.re
  have he_nn : 0 ≤ e := by dsimp [e]; linarith
  have he_le2 : e ≤ 2 := by dsimp [e]; linarith
  -- 1. Conductor + archimedean scale bound
  have hlev : (F.conductor χ) ^ e ≤
      A_cond ^ 2 * (F.baseLevel * conductorNorm (fun t => (χ t : ℂ))) ^ ((d : ℝ) * e) := by
    have hbc_nn : 0 ≤ F.baseLevel * conductorNorm (fun t => (χ t : ℂ)) :=
      mul_nonneg (by linarith [hf.baseLevel_ge_one]) (conductorNorm_pos_hecke χ).le
    refine (Real.rpow_le_rpow (hf.conductor_le χ hχ).1.le
      (hf.conductor_le χ hχ).2 he_nn).trans ?_
    rw [Real.mul_rpow (by linarith) (pow_nonneg hbc_nn d),
      Real.rpow_natCast_mul hbc_nn]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simpa using Real.rpow_le_rpow_of_exponent_le hAc he_le2
  have harch_prod :
      (∏ j : Fin (d * n_K),
        ‖Gammaℝ (1 - conj s + F.shift χ j) / Gammaℝ (s + F.shift χ j)‖) ≤
      C_arch ^ (d * n_K) *
        (∏ j : Fin (d * n_K),
          (1 + |ρ.im + (F.shift χ j).im| + |(F.shift χ j).re|)) ^ e *
        (1 + |s.im - ρ.im|) ^ (((d * n_K : ℕ) : ℝ) * e) := by
    have hfac (j : Fin (d * n_K)) :
        ‖Gammaℝ (1 - conj s + F.shift χ j) / Gammaℝ (s + F.shift χ j)‖ ≤
          C_arch *
            ((1 + |ρ.im + (F.shift χ j).im| + |(F.shift χ j).re|) ^ e *
              (1 + |s.im - ρ.im|) ^ e) := by
      have hg := hΓ (F.shift χ j) s (hf.arch_gap χ hχ j) hs hs_lt.le
      change _ ≤ C_arch * _ ^ e at hg
      have hsplit : 1 + |s.im + (F.shift χ j).im| + |(F.shift χ j).re| ≤
          (1 + |ρ.im + (F.shift χ j).im| + |(F.shift χ j).re|) * (1 + |s.im - ρ.im|) := by
        have htri : |s.im + (F.shift χ j).im| ≤
            |ρ.im + (F.shift χ j).im| + |s.im - ρ.im| := by
          have := abs_add_le (ρ.im + (F.shift χ j).im) (s.im - ρ.im)
          have heq : (ρ.im + (F.shift χ j).im) + (s.im - ρ.im) =
              s.im + (F.shift χ j).im := by ring
          rwa [heq] at this
        nlinarith [abs_nonneg (ρ.im + (F.shift χ j).im),
          abs_nonneg (F.shift χ j).re, abs_nonneg (s.im - ρ.im)]
      refine hg.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      exact (Real.rpow_le_rpow (by positivity) hsplit he_nn).trans
        (le_of_eq (Real.mul_rpow (by positivity) (by positivity)))
    have hp1 :
        (∏ j : Fin (d * n_K),
          ‖Gammaℝ (1 - conj s + F.shift χ j) / Gammaℝ (s + F.shift χ j)‖) ≤
        ∏ j : Fin (d * n_K),
          (C_arch * ((1 + |ρ.im + (F.shift χ j).im| + |(F.shift χ j).re|) ^ e *
            (1 + |s.im - ρ.im|) ^ e)) := by
      classical
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => hfac j
    refine hp1.trans (le_of_eq ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.finsetProd_rpow _ _ (fun _ _ => by positivity),
      ← Real.rpow_mul_natCast (by positivity),
      mul_comm e ((d * n_K : ℕ) : ℝ), ← mul_assoc]
  -- Combine conductor & archimedean product into `(F.analyticScale χ ρ) ^ (d * e)`
  have hscale_pow :
      (F.baseLevel * conductorNorm (fun t => (χ t : ℂ))) ^ ((d : ℝ) * e) *
        (∏ j : Fin (d * n_K),
          (1 + |ρ.im + (F.shift χ j).im| + |(F.shift χ j).re|)) ^ e =
      (F.analyticScale χ ρ) ^ ((d : ℝ) * e) := by
    unfold Family.analyticScale
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hbc_nn : 0 ≤ F.baseLevel * conductorNorm (fun t => (χ t : ℂ)) :=
      mul_nonneg (by linarith [hf.baseLevel_ge_one]) (conductorNorm_pos_hecke χ).le
    have hpr_nn : 0 ≤ ∏ j : Fin (d * n_K),
        (1 + |ρ.im + (F.shift χ j).im| + |(F.shift χ j).re|) :=
      Finset.prod_nonneg fun _ _ => by positivity
    rw [Real.mul_rpow hbc_nn (Real.rpow_nonneg hpr_nn _),
      ← Real.rpow_mul hpr_nn, ← mul_assoc, one_div_mul_cancel hd_pos.ne', one_mul]
  -- 2. Bad-place upper bound on the left (`-1 ≤ s.re ≤ 1 - a`)
  have hbad_left : ‖∏ v ∈ F.badPlaces, F.eulerDen χ v s‖ ≤ C_bad_left := by
    rw [norm_prod]
    have h1 : (∏ v ∈ F.badPlaces, ‖F.eulerDen χ v s‖) ≤
        ∏ v ∈ F.badPlaces, ((v.asIdeal.absNorm : ℝ) ^ (3 * d)) := by
      classical
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v hv => ?_
      rw [eulerDen_eq_prod_localCoeff, norm_prod]
      have hv_ge2 : (2 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
        exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
      have hfac (i : Fin d) :
          ‖1 - localCoeff F χ v i * (v.asIdeal.absNorm : ℂ) ^ (-s)‖ ≤
            (v.asIdeal.absNorm : ℝ) ^ 3 := by
        have htri := norm_sub_le (1 : ℂ) (localCoeff F χ v i * (v.asIdeal.absNorm : ℂ) ^ (-s))
        rw [norm_one] at htri
        have hterm := norm_localCoeff_term_le hf hχ v i hs
        have hrpow_le : (v.asIdeal.absNorm : ℝ) ^ (-((-1 : ℝ) - 1 / 2)) ≤
            (v.asIdeal.absNorm : ℝ) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have hcube : 1 + (v.asIdeal.absNorm : ℝ) ^ 2 ≤ (v.asIdeal.absNorm : ℝ) ^ 3 := by
          nlinarith [sq_nonneg ((v.asIdeal.absNorm : ℝ) - 2)]
        linarith
      refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hfac i).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    refine h1.trans ?_
    rw [Finset.prod_pow]
    exact pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => by positivity) hf.badNorm_le (3 * d)
  -- 3. Bad-place lower bound on the right (`w = 1 - conj s`, `w.re ≥ a = 1/2 + ξ_a`)
  let w := 1 - conj s
  have hw_re : a ≤ w.re := by simp [w]; linarith
  have hbad_right :
      ‖F.L χ w‖ ≤ C_bad_right * ‖F.L_bad χ w‖ := by
    unfold Family.L_bad
    rw [norm_mul, norm_prod]
    have hcard := badPlaces_card_le' hAb hf.badNorm_le
    have hprod_lo :
        ((1 - (2 : ℝ) ^ (-ξ_a)) ^ d) ^ F.badPlaces.card ≤
          ∏ v ∈ F.badPlaces, ‖F.eulerDen χ v w‖ := by
      rw [← Finset.prod_const]
      classical
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun v _ => ?_
      rw [eulerDen_eq_prod_localCoeff, norm_prod]
      have hv_ge2 : (2 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
        exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
      have hfac (i : Fin d) :
          1 - (2 : ℝ) ^ (-ξ_a) ≤
            ‖1 - localCoeff F χ v i * (v.asIdeal.absNorm : ℂ) ^ (-w)‖ := by
        have hterm := norm_localCoeff_term_le hf hχ v i hw_re
        have h2_le : (v.asIdeal.absNorm : ℝ) ^ (-ξ_a) ≤ (2 : ℝ) ^ (-ξ_a) :=
          Real.rpow_le_rpow_of_nonpos zero_lt_two hv_ge2 (by linarith)
        have htri := norm_add_le
          (1 - localCoeff F χ v i * (v.asIdeal.absNorm : ℂ) ^ (-w))
          (localCoeff F χ v i * (v.asIdeal.absNorm : ℂ) ^ (-w))
        rw [sub_add_cancel, norm_one] at htri
        linarith
      refine le_trans ?_ (Finset.prod_le_prod₀ (fun _ _ => hgap_pos.le) fun i _ => hfac i)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hprod_pos : 0 < ∏ v ∈ F.badPlaces, ‖F.eulerDen χ v w‖ :=
      lt_of_lt_of_le (by positivity) hprod_lo
    have hinv_le : (∏ v ∈ F.badPlaces, ‖F.eulerDen χ v w‖)⁻¹ ≤ C_bad_right := by
      refine (inv_anti₀ (by positivity) hprod_lo).trans ?_
      rw [← pow_mul, ← inv_pow]
      dsimp [C_bad_right]
      exact pow_le_pow_right₀ hinv_ge1 (Nat.mul_le_mul_left d hcard)
    calc
      ‖F.L χ w‖ = ‖F.L χ w‖ * (∏ v ∈ F.badPlaces, ‖F.eulerDen χ v w‖) *
          (∏ v ∈ F.badPlaces, ‖F.eulerDen χ v w‖)⁻¹ := by
        field_simp [hprod_pos.ne']
      _ ≤ ‖F.L χ w‖ * (∏ v ∈ F.badPlaces, ‖F.eulerDen χ v w‖) * C_bad_right :=
        mul_le_mul_of_nonneg_left hinv_le (mul_nonneg (norm_nonneg _) hprod_pos.le)
      _ = C_bad_right * (‖F.L χ w‖ * ∏ v ∈ F.badPlaces, ‖F.eulerDen χ v w‖) := by ring
  -- Assemble everything
  unfold Family.L_bad
  rw [norm_mul, norm_reflection_familyL hf hδ hχ hs_lt]
  have hlev_rhs_nn : 0 ≤ A_cond ^ 2 *
      (F.baseLevel * conductorNorm (fun t => (χ t : ℂ))) ^ ((d : ℝ) * e) :=
    mul_nonneg (by positivity)
      (Real.rpow_nonneg (mul_nonneg (by linarith [hf.baseLevel_ge_one])
        (conductorNorm_pos_hecke χ).le) _)
  have hca := mul_le_mul hlev harch_prod (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    hlev_rhs_nn
  have hca' : (F.conductor χ) ^ e *
      (∏ j : Fin (d * n_K),
        ‖Gammaℝ (1 - conj s + F.shift χ j) / Gammaℝ (s + F.shift χ j)‖) ≤
      A_cond ^ 2 * C_arch ^ (d * n_K) *
        (F.analyticScale χ ρ) ^ ((d : ℝ) * e) *
        (1 + |s.im - ρ.im|) ^ (((d * n_K : ℕ) : ℝ) * e) := by
    refine hca.trans (le_of_eq ?_)
    calc
      A_cond ^ 2 * (F.baseLevel * conductorNorm (fun t => (χ t : ℂ))) ^ ((d : ℝ) * e) *
          (C_arch ^ (d * n_K) *
            (∏ j : Fin (d * n_K),
              (1 + |ρ.im + (F.shift χ j).im| + |(F.shift χ j).re|)) ^ e *
            (1 + |s.im - ρ.im|) ^ (((d * n_K : ℕ) : ℝ) * e))
        = A_cond ^ 2 * C_arch ^ (d * n_K) *
            ((F.baseLevel * conductorNorm (fun t => (χ t : ℂ))) ^ ((d : ℝ) * e) *
              (∏ j : Fin (d * n_K),
                (1 + |ρ.im + (F.shift χ j).im| + |(F.shift χ j).re|)) ^ e) *
            (1 + |s.im - ρ.im|) ^ (((d * n_K : ℕ) : ℝ) * e) := by ring
      _ = A_cond ^ 2 * C_arch ^ (d * n_K) *
            (F.analyticScale χ ρ) ^ ((d : ℝ) * e) *
            (1 + |s.im - ρ.im|) ^ (((d * n_K : ℕ) : ℝ) * e) := by rw [hscale_pow]
  have hsc_nn : 0 ≤ F.analyticScale χ ρ :=
    (analyticScale_ge_one F hf.baseLevel_ge_one χ ρ).trans' zero_le_one
  have hca_rhs_nn : 0 ≤ A_cond ^ 2 * C_arch ^ (d * n_K) *
      (F.analyticScale χ ρ) ^ ((d : ℝ) * e) *
      (1 + |s.im - ρ.im|) ^ (((d * n_K : ℕ) : ℝ) * e) :=
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hsc_nn _)) (by positivity)
  have hleft_mul := mul_le_mul
    (mul_le_mul hca' hbad_right (norm_nonneg _) hca_rhs_nn)
    hbad_left (norm_nonneg _) (mul_nonneg hca_rhs_nn (mul_nonneg (by dsimp [C_bad_right]; positivity) (norm_nonneg _)))
  refine hleft_mul.trans (le_of_eq ?_)
  dsimp [R_bad, Family.L_bad, w, e]
  ring

private lemma exists_lSeriesHasSum_bCoeff {F : Family K d}
    {A_prime : ℝ} (hAp : 1 ≤ A_prime) (hFP : F.PrimePowerBound A_prime)
    (χ : CFT.Hecke K) {s : ℂ} (hs2 : 2 ≤ s.re)
    {C_sum : ℝ}
    (hdom : Summable (fun I : IdealFactor K => ‖bCoeff F I‖ / (idealNorm I : ℝ) ^ (1 + (1 : ℝ))))
    (hdom_le : (∑' I : IdealFactor K, ‖bCoeff F I‖ / (idealNorm I : ℝ) ^ (1 + (1 : ℝ))) ≤ C_sum) :
    ∃ z_b : ℂ,
      LSeriesHasSum (dirichletGroup (fun I => bCoeff F I * heckeIdeal χ I)) s z_b ∧
        ‖z_b‖ ≤ C_sum := by
  let _ := hAp; let _ := hFP
  let term_b (I : IdealFactor K) : ℂ :=
    bCoeff F I * heckeIdeal χ I * (idealNorm I : ℂ) ^ (-s)
  have hpt_b (I : IdealFactor K) :
      ‖term_b I‖ ≤ ‖bCoeff F I‖ / (idealNorm I : ℝ) ^ (1 + (1 : ℝ)) := by
    dsimp [term_b]
    rw [norm_mul, norm_mul, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast idealNorm_pos I),
      Complex.neg_re, div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg _)]
    have hI1 : (1 : ℝ) ≤ (idealNorm I : ℝ) := by exact_mod_cast idealNorm_pos I
    exact mul_le_mul
      (mul_le_of_le_one_right (norm_nonneg _) (norm_heckeIdeal_le_one χ I))
      (inv_anti₀ (by positivity)
        (Real.rpow_le_rpow_of_exponent_le hI1 (by linarith : 1 + (1 : ℝ) ≤ s.re)))
      (by positivity) (norm_nonneg _)
  have hterm_b_abs : Summable (fun I : IdealFactor K => ‖term_b I‖) :=
    hdom.of_nonneg_of_le (fun _ => norm_nonneg _) hpt_b
  have hterm_b_sum : Summable term_b := hterm_b_abs.of_norm
  refine ⟨∑' I : IdealFactor K, term_b I, ?_,
    (norm_tsum_le_tsum_norm hterm_b_abs).trans
      ((Summable.tsum_le_tsum hpt_b hterm_b_abs hdom).trans hdom_le)⟩
  unfold LSeriesHasSum
  have hl_b (n : ℕ) :
      LSeries.term (dirichletGroup (fun I => bCoeff F I * heckeIdeal χ I)) s n =
        ∑ I ∈ idealsOfNorm K n, term_b I := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [idealsOfNorm_zero]
    rw [LSeries.term_of_ne_zero hn0]
    simp only [dirichletGroup, ite_eq_right hn0, Finset.sum_div]
    refine Finset.sum_congr rfl fun I hI => ?_
    dsimp [term_b]
    rw [mem_idealsOfNorm.mp hI, Complex.cpow_neg, div_eq_mul_inv]
  rw [show LSeries.term (dirichletGroup (fun I => bCoeff F I * heckeIdeal χ I)) s =
        (fun n => ∑ I ∈ idealsOfNorm K n, term_b I) from funext hl_b]
  have hfib := (Equiv.sigmaFiberEquiv idealNorm).hasSum_iff.mpr hterm_b_sum.hasSum
  refine hfib.sigma fun n => ?_
  let e_fin : {I : IdealFactor K // idealNorm I = n} ≃ ↥(idealsOfNorm K n) :=
    Equiv.subtypeEquivRight fun I => mem_idealsOfNorm.symm
  rw [← Finset.sum_attach (idealsOfNorm K n)]
  exact e_fin.hasSum_iff.mpr (hasSum_fintype _)

/-- **Family-uniform fixed-margin strip bound and `s.re ≥ 2` lower bound for `F.L_bad`**:
`B_strip ≥ 1` depends only on `(K, d, A_cond, A_bad, δ_arch, A_prime)`. -/
theorem strip_bound_L_bad (hd : 1 ≤ d)
    {A_cond A_bad δ_arch A_prime : ℝ}
    (hAc : 1 ≤ A_cond) (hAb : 1 ≤ A_bad)
    (hδ : 0 < δ_arch) (hδ' : δ_arch ≤ 1 / 2) (hAp : 1 ≤ A_prime) :
    ∃ B_strip : ℝ, 1 ≤ B_strip ∧
      ∀ (F : Family K d), F.UniformAdmissible A_cond A_bad δ_arch A_prime →
        ∀ χ ∈ F.twists,
          (∀ (ρ s : ℂ), -1 ≤ s.re → s.re ≤ 4 →
            ‖F.L_bad χ s‖ ≤
              B_strip * (F.analyticScale χ ρ) ^ (2 * d) *
                (1 + |s.im - ρ.im|) ^ (2 * d * Module.finrank ℚ K)) ∧
          (∀ s : ℂ, 2 ≤ s.re → 1 ≤ ‖F.L_bad χ s‖ * B_strip) := by
  obtain ⟨R_bad, hR1, hrefl⟩ := reflection_L_bad (K := K) hd hAc hAb hδ hδ'
    (a := 3 / 4) (by norm_num) le_rfl
  obtain ⟨C_right, hCr1, hright⟩ := norm_L_bad_right_bound (K := K) (d := d)
    hAp (ξ := 1 / 2) (by norm_num)
  obtain ⟨C_sum, hCs1, hfam⟩ := summable_family_coeffs (K := K) (d := d)
    hAp (δ := 1) zero_lt_one
  let n_K : ℕ := Module.finrank ℚ K
  let U_top : ℝ := R_bad * C_right * 12 ^ (2 * d * n_K)
  let B_strip : ℝ := max C_sum U_top
  have hB1 : 1 ≤ B_strip := hCs1.trans (le_max_left _ _)
  refine ⟨B_strip, hB1, fun F hf χ hχ => ⟨?_, ?_⟩⟩
  · intro ρ s hs hs'
    let c : ℂ := (ρ.im : ℂ) * I
    let G : ℂ → ℂ := fun z => F.L_bad χ (z + c)
    have hG_diff : Differentiable ℂ G :=
      (differentiable_L_bad hf hχ).comp (differentiable_id.add_const c)
    obtain ⟨b_ord, l_ord, hb_ord, hord⟩ := translated_finiteOrder_L_bad hf hχ c
    have hsc1 : 1 ≤ F.analyticScale χ ρ :=
      analyticScale_ge_one F hf.baseLevel_ge_one χ ρ
    let B_loc : ℝ := R_bad * C_right * (F.analyticScale χ ρ) ^ (2 * d)
    have hB_loc_nn : 0 ≤ B_loc := by dsimp [B_loc]; positivity
    have hedge (z : ℂ) (hz : z.re = -1 ∨ z.re = 4) :
        ‖G z‖ ≤ B_loc * (1 + |z.im|) ^ (2 * d * n_K) := by
      have hre : (z + c).re = z.re := by simp [c]
      have him : (z + c).im - ρ.im = z.im := by simp [c]
      rcases hz with hl | hr
      · have href := hrefl F hf χ hχ ρ (z + c) (by linarith) (by linarith)
        rw [hre, hl, him, show (1 / 2 : ℝ) - (-1) = 3 / 2 by norm_num] at href
        have hw_re : 1 + 1 / 2 ≤ (1 - conj (z + c)).re := by
          simp [c, hl]; norm_num
        have hr_bd := hright F hf χ hχ (1 - conj (z + c)) hw_re
        have hp1 : (F.analyticScale χ ρ) ^ ((d : ℝ) * (3 / 2)) ≤
            (F.analyticScale χ ρ) ^ (2 * d) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hsc1
            (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) d])
        have hp2 : (1 + |z.im|) ^ (((d * n_K : ℕ) : ℝ) * (3 / 2)) ≤
            (1 + |z.im|) ^ (2 * d * n_K) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by simp)
            (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (d * n_K)])
        refine href.trans ?_
        calc
          R_bad * (F.analyticScale χ ρ) ^ ((d : ℝ) * (3 / 2)) *
              (1 + |z.im|) ^ (((d * n_K : ℕ) : ℝ) * (3 / 2)) *
              ‖F.L_bad χ (1 - conj (z + c))‖
            ≤ R_bad * (F.analyticScale χ ρ) ^ (2 * d) *
                (1 + |z.im|) ^ (2 * d * n_K) * C_right := by
              refine mul_le_mul
                (mul_le_mul (mul_le_mul_of_nonneg_left hp1 (by linarith))
                  hp2 (by positivity) (by positivity))
                hr_bd (norm_nonneg _) (by positivity)
          _ = B_loc * (1 + |z.im|) ^ (2 * d * n_K) := by dsimp [B_loc]; ring
      · have hr_bd := hright F hf χ hχ (z + c) (by linarith)
        have h1 : C_right ≤ B_loc := by
          dsimp [B_loc]
          calc
            C_right ≤ R_bad * C_right := le_mul_of_one_le_left (by linarith) hR1
            _ ≤ R_bad * C_right * (F.analyticScale χ ρ) ^ (2 * d) :=
                le_mul_of_one_le_right (by positivity) (one_le_pow₀ hsc1)
        exact hr_bd.trans (h1.trans
          (le_mul_of_one_le_right hB_loc_nn (one_le_pow₀ (by simp))))
    let z₀ : ℂ := (s.re : ℂ) + ((s.im - ρ.im : ℝ) : ℂ) * I
    have hz₀_add : z₀ + c = s := by
      apply Complex.ext <;> simp [z₀, c]
    have hstrip := uniform_strip_on hG_diff
      ⟨b_ord, l_ord, hb_ord, fun w _ _ => hord w⟩
      hB_loc_nn hedge (z := z₀) (by simp [z₀, hs]) (by simp [z₀, hs'])
    dsimp [G] at hstrip
    rw [hz₀_add, show z₀.im = s.im - ρ.im by simp [z₀]] at hstrip
    refine hstrip.trans ?_
    have hle_U : U_top ≤ B_strip := le_max_right _ _
    calc
      B_loc * 12 ^ (2 * d * n_K) * (1 + |s.im - ρ.im|) ^ (2 * d * n_K)
        = U_top * (F.analyticScale χ ρ) ^ (2 * d) *
            (1 + |s.im - ρ.im|) ^ (2 * d * n_K) := by dsimp [B_loc, U_top]; ring
      _ ≤ B_strip * (F.analyticScale χ ρ) ^ (2 * d) *
            (1 + |s.im - ρ.im|) ^ (2 * d * n_K) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hle_U (by positivity)) (by positivity)
  · -- Lower bound `1 ≤ ‖F.L_bad χ s‖ * B_strip` for `2 ≤ s.re` via Dirichlet inverse `b_χ`
    intro s hs2
    let a_χ := dirichletGroup (fun I => aCoeff F I * heckeIdeal χ I)
    let b_χ := dirichletGroup (fun I => bCoeff F I * heckeIdeal χ I)
    have ha_sum := lSeriesHasSum_L_bad hf hχ (by linarith : 1 < s.re)
    obtain ⟨z_b, hb_hasSum, hb_norm_le⟩ :=
      exists_lSeriesHasSum_bCoeff hAp hf.primePower χ hs2
        (hfam F hf.primePower).2.2.2.1 (hfam F hf.primePower).2.2.2.2
    have hconv_one : LSeriesHasSum (LSeries.convolution b_χ a_χ) s 1 := by
      have hid : LSeries.convolution b_χ a_χ = fun n => if n = 1 then 1 else 0 := by
        dsimp [b_χ, a_χ]
        rw [dirichletGroup_idealConv]
        funext n
        rcases eq_or_ne n 0 with rfl | hn0
        · simp
        simp only [dirichletGroup, ite_eq_right hn0]
        have hpt (I : IdealFactor K) :
            idealConv (fun J => bCoeff F J * heckeIdeal χ J)
              (fun J => aCoeff F J * heckeIdeal χ J) I =
            if I = 0 then 1 else 0 := by
          rw [idealConv_mul_hom (heckeIdeal χ) (heckeIdeal_add χ),
            idealConv_bCoeff_aCoeff F I]
          by_cases hI0 : I = 0 <;> simp [hI0, heckeIdeal]
        simp_rw [hpt]
        rcases eq_or_ne n 1 with rfl | hn1
        · simp [idealsOfNorm_one]
        · rw [ite_eq_right hn1]
          refine Finset.sum_eq_zero fun I hI => ?_
          have hne0 : I ≠ 0 := fun h0 => hn1 (by rw [← mem_idealsOfNorm.mp hI, h0, idealNorm_zero])
          exact ite_eq_right hne0
      rw [hid]
      unfold LSeriesHasSum
      refine (hasSum_ite_eq (1 : ℕ) (1 : ℂ)).congr_fun fun n => ?_
      rcases eq_or_ne n 1 with rfl | hn1
      · simp [LSeries.term]
      · rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · simp [LSeries.term_of_ne_zero hn0, hn1]
    have hprod_eq : z_b * F.L_bad χ s = 1 :=
      (hb_hasSum.convolution ha_sum).unique hconv_one
    have h1_norm : (1 : ℝ) = ‖z_b‖ * ‖F.L_bad χ s‖ := by
      simpa [norm_mul] using (congrArg norm hprod_eq).symm
    calc
      (1 : ℝ) = ‖F.L_bad χ s‖ * ‖z_b‖ := by linarith
      _ ≤ ‖F.L_bad χ s‖ * B_strip :=
          mul_le_mul_of_nonneg_left (hb_norm_le.trans (le_max_left _ _)) (norm_nonneg _)

/-- **Family-uniform near-edge growth bound on `-ξ ≤ s.re ≤ 4` (`0 < ξ ≤ 1 / 4`)**:
`C_gr ≥ 1` depends only on `(K, d, A_cond, A_bad, δ_arch, A_prime, ξ)`. -/
theorem growth_bound_L_bad (hd : 1 ≤ d)
    {A_cond A_bad δ_arch A_prime ξ : ℝ}
    (hAc : 1 ≤ A_cond) (hAb : 1 ≤ A_bad)
    (hδ : 0 < δ_arch) (hδ' : δ_arch ≤ 1 / 2) (hAp : 1 ≤ A_prime)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1 / 4) :
    ∃ C_gr : ℝ, 1 ≤ C_gr ∧
      ∀ (F : Family K d), F.UniformAdmissible A_cond A_bad δ_arch A_prime →
        ∀ χ ∈ F.twists, ∀ (ρ s : ℂ), -ξ ≤ s.re → s.re ≤ 4 →
          ‖F.L_bad χ s‖ ≤
            C_gr * (F.analyticScale χ ρ) ^ (HybridDensity.LogFree.power d ξ) *
              (1 + |s.im - ρ.im|) ^ (2 * d * Module.finrank ℚ K) := by
  obtain ⟨R_bad, hR1, hrefl⟩ := reflection_L_bad (K := K) hd hAc hAb hδ hδ'
    (a := 3 / 4) (by norm_num) le_rfl
  obtain ⟨A_rt, hA1, hright⟩ := norm_L_bad_right_bound (K := K) (d := d) hAp hξ
  let n_K : ℕ := Module.finrank ℚ K
  have hRA : 1 ≤ R_bad * A_rt := one_le_mul_of_one_le_of_one_le hR1 hA1
  have hp_nn : 0 ≤ HybridDensity.LogFree.power d ξ :=
    HybridDensity.LogFree.power_nonneg d hξ
  refine ⟨R_bad * A_rt * 12 ^ (2 * d * n_K),
    one_le_mul_of_one_le_of_one_le hRA (one_le_pow₀ (by norm_num)),
    fun F hf χ hχ ρ s hs hs' => ?_⟩
  let c : ℂ := line (1 - ξ) s.im
  have hsc1 : 1 ≤ F.analyticScale χ ρ :=
    analyticScale_ge_one F hf.baseLevel_ge_one χ ρ
  let B_loc : ℝ := R_bad * A_rt *
    (F.analyticScale χ ρ) ^ (HybridDensity.LogFree.power d ξ) *
    (1 + |s.im - ρ.im|) ^ (2 * d * n_K)
  have hB_pos : 0 < B_loc := by dsimp [B_loc]; positivity
  have hA_le_B : A_rt ≤ B_loc := by
    dsimp [B_loc]
    calc
      A_rt ≤ R_bad * A_rt := le_mul_of_one_le_left (by linarith) hR1
      _ ≤ R_bad * A_rt * (F.analyticScale χ ρ) ^ (HybridDensity.LogFree.power d ξ) :=
          le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hsc1 hp_nn)
      _ ≤ R_bad * A_rt * (F.analyticScale χ ρ) ^ (HybridDensity.LogFree.power d ξ) *
            (1 + |s.im - ρ.im|) ^ (2 * d * n_K) :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp))
  have hedge (z : ℂ) (hz : z.re = -1 ∨ z.re = 4) :
      ‖F.L_bad χ (z + c)‖ ≤ B_loc * (1 + |z.im|) ^ (2 * d * n_K) := by
    have hcr : (z + c).re = z.re + (1 - ξ) := by simp [c]
    rcases hz with hl | hu
    · have hw : (z + c).re = -ξ := by linarith
      have ht := hrefl F hf χ hχ ρ (z + c) (by linarith) (by linarith)
      rw [hw, sub_neg_eq_add] at ht
      have him_split : 1 + |(z + c).im - ρ.im| ≤
          (1 + |s.im - ρ.im|) * (1 + |z.im|) := by
        have heq : (z + c).im - ρ.im = (s.im - ρ.im) + z.im := by simp [c]; ring
        rw [heq]
        exact height_add (s.im - ρ.im) z.im
      have hexp_le : ((d * n_K : ℕ) : ℝ) * (1 / 2 + ξ) ≤ ((2 * d * n_K : ℕ) : ℝ) := by
        have hdn_nn : (0 : ℝ) ≤ ((d * n_K : ℕ) : ℝ) := Nat.cast_nonneg _
        have htwo : ((2 * d * n_K : ℕ) : ℝ) = 2 * ((d * n_K : ℕ) : ℝ) := by push_cast; ring
        rw [htwo]
        nlinarith
      have hp_im :
          (1 + |(z + c).im - ρ.im|) ^ (((d * n_K : ℕ) : ℝ) * (1 / 2 + ξ)) ≤
            (1 + |s.im - ρ.im|) ^ (2 * d * n_K) * (1 + |z.im|) ^ (2 * d * n_K) := by
        calc
          (1 + |(z + c).im - ρ.im|) ^ (((d * n_K : ℕ) : ℝ) * (1 / 2 + ξ))
            ≤ ((1 + |s.im - ρ.im|) * (1 + |z.im|)) ^ (((d * n_K : ℕ) : ℝ) * (1 / 2 + ξ)) :=
              Real.rpow_le_rpow (by positivity) him_split (by positivity)
          _ ≤ ((1 + |s.im - ρ.im|) * (1 + |z.im|)) ^ ((2 * d * n_K : ℕ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le
                (one_le_mul_of_one_le_of_one_le (by simp) (by simp)) hexp_le
          _ = (1 + |s.im - ρ.im|) ^ (2 * d * n_K) * (1 + |z.im|) ^ (2 * d * n_K) := by
              rw [Real.rpow_natCast, mul_pow]
      have hr_bd := hright F hf χ hχ (1 - conj (z + c))
        (by rw [sub_re, one_re, conj_re, hw]; linarith)
      refine ht.trans ?_
      change R_bad * (F.analyticScale χ ρ) ^ (HybridDensity.LogFree.power d ξ) * _ * _ ≤ _
      calc
        R_bad * (F.analyticScale χ ρ) ^ (HybridDensity.LogFree.power d ξ) *
            (1 + |(z + c).im - ρ.im|) ^ (((d * n_K : ℕ) : ℝ) * (1 / 2 + ξ)) *
            ‖F.L_bad χ (1 - conj (z + c))‖
          ≤ R_bad * (F.analyticScale χ ρ) ^ (HybridDensity.LogFree.power d ξ) *
              ((1 + |s.im - ρ.im|) ^ (2 * d * n_K) * (1 + |z.im|) ^ (2 * d * n_K)) *
              A_rt := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left hp_im (by positivity))
              hr_bd (norm_nonneg _) (by positivity)
        _ = B_loc * (1 + |z.im|) ^ (2 * d * n_K) := by dsimp [B_loc]; ring
    · have hr_bd := hright F hf χ hχ (z + c) (by linarith)
      exact hr_bd.trans (hA_le_B.trans
        (le_mul_of_one_le_right hB_pos.le (one_le_pow₀ (by simp))))
  obtain ⟨b_ord, l_ord, hb_ord, hord⟩ := translated_finiteOrder_L_bad hf hχ c
  let z₀ := line (s.re - (1 - ξ)) 0
  have hz₀ : z₀ + c = s := by apply Complex.ext <;> simp [z₀, c]
  have hb := uniform_strip_on (F := fun z => F.L_bad χ (z + c))
    ((differentiable_L_bad hf hχ).comp (differentiable_id.add_const c))
    ⟨b_ord, l_ord, hb_ord, fun w _ _ => hord w⟩
    hB_pos.le hedge (z := z₀)
    (by rw [show z₀.re = _ from line_re _ _]; linarith)
    (by rw [show z₀.re = _ from line_re _ _]; linarith)
  rw [hz₀, show z₀.im = 0 from line_im _ _, abs_zero, add_zero, one_pow, mul_one] at hb
  refine hb.trans (le_of_eq ?_)
  dsimp [B_loc]
  ring

end VerticallyAnchoredReflection

/-! ## Section 3: Marked zero samples, polymorphic row crowding, and Jensen bounds -/

section MarksAndCrowding

variable {K : Type} [Field K] [NumberField K] {d : ℕ}

/-- A marked zero triple `(χ, ρ, idx)` for `CFT.Hecke K` twists. -/
abbrev MarkNF (K : Type*) [Field K] [NumberField K] := CFT.Hecke K × ℂ × ℕ

def ordinateNF (p : MarkNF K) : ℝ := p.2.1.im
def abscissaNF (p : MarkNF K) : ℝ := p.2.1.re

lemma zero_mark_nf {G : CFT.Hecke K → ℂ → ℂ} {p : MarkNF K}
    (hm : p.2.2 < analyticOrderNatAt (G p.1) p.2.1) :
    G p.1 p.2.1 = 0 := by
  by_contra h
  by_cases ha : AnalyticAt ℂ (G p.1) p.2.1
  · simp [analyticOrderNatAt, ha.analyticOrderAt_eq_zero.mpr h] at hm
  · simp [analyticOrderNatAt_of_not_analyticAt ha] at hm

/-- Finite sample of marked zeros of `F.L_bad` within analytic scale and height `T`. -/
structure SampleNF (F : Family K d) (S : Finset (MarkNF K)) (T σ : ℝ) : Prop where
  height : 2 ≤ T
  member : ∀ p ∈ S, p.1 ∈ F.twists
  scale_le : ∀ p ∈ S, F.analyticScale p.1 p.2.1 ≤ T
  height_le : ∀ p ∈ S, 1 + |ordinateNF p| ≤ T
  strip : ∀ p ∈ S, σ ≤ abscissaNF p ∧ abscissaNF p ≤ 1
  index : ∀ p ∈ S, p.2.2 < analyticOrderNatAt (F.L_bad p.1) p.2.1

lemma SampleNF.conductorNorm_le {F : Family K d} {S : Finset (MarkNF K)} {T σ : ℝ}
    (h : SampleNF F S T σ) (hF1 : 1 ≤ F.baseLevel) {p : MarkNF K} (hp : p ∈ S) :
    conductorNorm (fun t => (p.1 t : ℂ)) ≤ T :=
  (conductorNorm_le_analyticScale F hF1 p.1 p.2.1).trans (h.scale_le p hp)

lemma SampleNF.abs_ordinate_le {F : Family K d} {S : Finset (MarkNF K)} {T σ : ℝ}
    (h : SampleNF F S T σ) {p : MarkNF K} (hp : p ∈ S) :
    |ordinateNF p| ≤ T :=
  (le_add_of_nonneg_left zero_le_one).trans (h.height_le p hp)

/-- Polymorphic unit-window count and row crowding along a single character fiber. -/
def windowMassNF {ι α : Type*} (J : Finset ι) (x : ι → α) (t : ι → ℝ)
    (a : α) (v : ℝ) : ℝ :=
  ((J.filter fun j => x j = a ∧ |t j - v| ≤ 1).card : ℝ)

def crowdNF {ι α : Type*} (J : Finset ι) (x : ι → α) (t : ι → ℝ) (j : ι) : ℝ :=
  ∑ l ∈ J, if x j = x l then 1 / (1 + |t j - t l|) ^ 2 else 0

theorem crowdNF_le {ι α : Type*} (J : Finset ι) (x : ι → α) (t : ι → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ a v, windowMassNF J x t a v ≤ M) (j : ι) :
    crowdNF J x t j ≤ rowConstant * M := by
  let distNat (l : ι) := ⌊|t j - t l|⌋₊
  let S_fib := J.filter fun l => x j = x l
  let W (v : ℝ) := J.filter fun l => x l = x j ∧ |t l - v| ≤ 1
  let WN (n : ℕ) := S_fib.filter fun l => distNat l = n
  let f (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ 2
  have hsum_rows : Summable f := by
    have hs := Real.summable_one_div_nat_pow.mpr (show 1 < (2 : ℕ) by decide)
    simpa [f] using (summable_nat_add_iff 1).mpr hs
  have hcard (n : ℕ) : ((WN n).card : ℝ) ≤ 2 * M := by
    have hsub : WN n ⊆ W (t j - n) ∪ W (t j + n) := by
      intro l hl
      obtain ⟨hlS, hdn⟩ := mem_filter.mp hl
      obtain ⟨hlJ, hxl⟩ := mem_filter.mp hlS
      have hu : |t j - t l| < (n : ℝ) + 1 := hdn ▸ Nat.lt_floor_add_one _
      have hv : (n : ℝ) ≤ |t j - t l| := hdn ▸ Nat.floor_le (abs_nonneg _)
      apply mem_union.mpr
      rcases le_total (t l) (t j) with ht | ht
      · rw [abs_of_nonneg (sub_nonneg.mpr ht)] at hu hv
        exact .inl (mem_filter.mpr ⟨hlJ, hxl.symm, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
      · rw [abs_of_nonpos (sub_nonpos.mpr ht)] at hu hv
        exact .inr (mem_filter.mpr ⟨hlJ, hxl.symm, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    rw [two_mul]
    exact (show ((WN n).card : ℝ) ≤ ((W (t j - n)).card : ℝ) + (W (t j + n)).card by
      exact_mod_cast hc).trans (add_le_add (h _ _) (h _ _))
  have hblock (n : ℕ) : (∑ l ∈ WN n, 1 / (1 + |t j - t l|) ^ 2) ≤ 2 * M * f n := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hcard n) (by dsimp [f]; positivity))
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun l hl => ?_
    have he := (mem_filter.mp hl).2
    have hle : (n : ℝ) ≤ |t j - t l| := he ▸ Nat.floor_le (abs_nonneg _)
    dsimp [f]
    rw [add_comm (n : ℝ)]
    gcongr
  unfold crowdNF
  rw [← sum_filter]
  change (∑ l ∈ S_fib, _) ≤ _
  rw [← sum_fiberwise_of_maps_to (t := S_fib.image distNat) (g := distNat)
    (fun l hl => mem_image_of_mem distNat hl)]
  refine (sum_le_sum fun n _ => hblock n).trans ?_
  rw [← mul_sum]
  have hle := hsum_rows.sum_le_tsum (S_fib.image distNat) (fun n _ => by dsimp [f]; positivity)
  exact (mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * M by positivity)).trans
    (le_of_eq (by unfold rowConstant; dsimp [f]; ring))

lemma card_marks_nf_le (S : Finset (MarkNF K)) (χ : CFT.Hecke K) (f : ℂ → ℂ)
    (hχ : ∀ p ∈ S, p.1 = χ)
    (hm : ∀ p ∈ S, p.2.2 < analyticOrderNatAt f p.2.1) :
    S.card ≤ ∑ z ∈ S.image (fun p => p.2.1), analyticOrderNatAt f z := by
  let g (p : MarkNF K) := p.2.1
  change S.card ≤ ∑ z ∈ S.image g, _
  have he : S.card = ∑ z ∈ S.image g, (S.filter (fun p => g p = z)).card := by
    simpa using (sum_fiberwise_of_maps_to (s := S) (t := S.image g) (g := g)
      (fun p hp => mem_image_of_mem g hp) (fun _ => (1 : ℕ))).symm
  rw [he]
  refine sum_le_sum fun z _ => ?_
  let I_f := S.filter (fun p => g p = z)
  have hi (p : MarkNF K) (hp : p ∈ I_f) : p = (χ, z, p.2.2) := by
    obtain ⟨hp', he⟩ := mem_filter.mp hp
    change p.2.1 = z at he
    exact Prod.ext (hχ p hp') (Prod.ext he rfl)
  have hj : Set.InjOn (fun p : MarkNF K => p.2.2) (↑I_f : Set (MarkNF K)) := by
    intro p hp q hq he
    exact (hi p hp).trans ((congrArg (fun m : ℕ => (χ, z, m)) he).trans (hi q hq).symm)
  have hsub : I_f.image (fun p => p.2.2) ⊆ range (analyticOrderNatAt f z) := by
    intro m hm'
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hm'
    obtain ⟨hp', he⟩ := mem_filter.mp hp
    change p.2.1 = z at he
    rw [mem_range, ← he]
    exact hm _ hp'
  simpa only [card_image_of_injOn hj, card_range] using card_le_card hsub

/-- Moving-disc local Jensen bound on `MarkNF K`. -/
theorem local_jensen_nf {S : Finset (MarkNF K)} {χ : CFT.Hecke K} {c : ℂ}
    {r M : ℝ} (hr : 0 < r) (hM : 1 ≤ M) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hlo : 1 / 4 ≤ ‖f c‖) (hhi : ∀ z : ℂ, ‖z - c‖ ≤ 4 * r → ‖f z‖ ≤ M)
    (hdisc : ∀ j ∈ S, ‖j.2.1 - c‖ ≤ 2 * r)
    (hχ : ∀ j ∈ S, j.1 = χ)
    (hm : ∀ j ∈ S, j.2.2 < analyticOrderNatAt f j.2.1) :
    (S.card : ℝ) ≤ Real.log (M * 4) / Real.log 2 := by
  have hp : 0 < ‖f c‖ := by linarith
  have hn := norm_pos_iff.mp hp
  have ha : AnalyticOnNhd ℂ f (closedBall c |4 * r|) := fun z _ => hf.analyticAt z
  have hj := ha.sum_divisor_le (r := 2 * r) (R := 4 * r)
    (by positivity)
    (by rw [abs_of_pos (by positivity : 0 < 2 * r),
          abs_of_pos (by positivity : 0 < 4 * r)]; linarith)
    hM hn (fun w hw => hhi w (by
      simpa only [mem_closedBall_iff_norm, abs_of_pos (by positivity : 0 < 4 * r)]
        using sphere_subset_closedBall hw))
  rw [abs_of_pos (by positivity : 0 < 2 * r),
    show 4 * r / (2 * r) = 2 by field_simp; norm_num] at hj
  have hd := sum_analyticOrderNat_le_disc hf c (2 * r) (S.image (fun p => p.2.1))
    (by intro z hz; obtain ⟨p, hp', rfl⟩ := mem_image.mp hz
        exact mem_closedBall_iff_norm.mpr (hdisc _ hp'))
  have hc : (S.card : ℤ) ≤ ∑ᶠ z, divisor f (closedBall c (2 * r)) z := by
    refine le_trans ?_ hd
    exact_mod_cast card_marks_nf_le S χ f hχ hm
  have hb : M / ‖f c‖ ≤ M * 4 := by
    rw [div_le_iff₀ hp, mul_assoc]
    exact le_mul_of_one_le_right (by linarith) (by linarith)
  refine le_trans (by exact_mod_cast hc) (hj.trans ?_)
  exact div_le_div_of_nonneg_right (Real.log_le_log (div_pos (by linarith) hp) hb)
    (Real.log_nonneg (by norm_num))

/-- **Family-uniform fixed-margin row crowding bound for `SampleNF`**:
Anchoring `strip_bound_L_bad` at an element `p ∈ U` of each nonempty unit window
bounds `|w.im - p.2.1.im| ≤ 3` across the Jensen disc `closedBall (dirichletZeroCenter v) (15/8)`,
yielding `crowdNF S Prod.fst ordinateNF j ≤ M_crowd * T ^ η` with `M_crowd` independent of `F`! -/
theorem crowdNF_bound {F : Family K d} {S : Finset (MarkNF K)} {T σ B_strip η : ℝ}
    (hs : SampleNF F S T σ) (hF1 : 1 ≤ F.baseLevel) (hσ_half : 1 / 2 ≤ σ) (hB : 1 ≤ B_strip) (hη : 0 < η)
    (hdiff : ∀ χ ∈ F.twists, Differentiable ℂ (F.L_bad χ))
    (hlo : ∀ χ ∈ F.twists, ∀ w : ℂ, 2 ≤ w.re → 1 ≤ ‖F.L_bad χ w‖ * B_strip)
    (hhi : ∀ χ ∈ F.twists, ∀ (ρ w : ℂ), -1 ≤ w.re → w.re ≤ 4 →
      ‖F.L_bad χ w‖ ≤
        B_strip * (F.analyticScale χ ρ) ^ (2 * d) *
          (1 + |w.im - ρ.im|) ^ (2 * d * Module.finrank ℚ K))
    (j : MarkNF K) :
    crowdNF S Prod.fst ordinateNF j ≤
      (rowConstant *
        ((Real.log (B_strip * 4 ^ (2 * d * Module.finrank ℚ K) * B_strip) +
          ((2 * d : ℕ) : ℝ) / η) / Real.log (30 / 29))) * T ^ η := by
  let n_K : ℕ := Module.finrank ℚ K
  have hT := hs.height
  -- First bound every unit window `windowMassNF S Prod.fst ordinateNF χ v`
  have hwin (χ : CFT.Hecke K) (v : ℝ) :
      windowMassNF S Prod.fst ordinateNF χ v ≤
        Real.log (B_strip * 4 ^ (2 * d * n_K) * T ^ (2 * d) * B_strip) /
          Real.log (30 / 29) := by
    let U := S.filter fun p => p.1 = χ ∧ |ordinateNF p - v| ≤ 1
    change (U.card : ℝ) ≤ _
    have hM1 : 1 ≤ B_strip * 4 ^ (2 * d * n_K) * T ^ (2 * d) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ (by norm_num)))
        (one_le_pow₀ (by linarith))
    rcases U.eq_empty_or_nonempty with he | ⟨p, hp⟩
    · rw [he, card_empty, Nat.cast_zero]
      exact div_nonneg (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hM1 hB))
        (Real.log_nonneg (by norm_num))
    obtain ⟨hpS, hpχ, hpv⟩ := mem_filter.mp hp
    have hχ_mem : χ ∈ F.twists := hpχ ▸ hs.member p hpS
    let c := dirichletZeroCenter v
    have hc_re : c.re = 2 := dirichletZeroCenter_re v
    have hlo_c : 1 ≤ ‖F.L_bad χ c‖ * B_strip := hlo χ hχ_mem c hc_re.ge
    have hne_c : F.L_bad χ c ≠ 0 := by
      intro h0; norm_num [h0] at hlo_c
    have ha : AnalyticOnNhd ℂ (F.L_bad χ) (closedBall c |(15 / 8 : ℝ)|) :=
      fun w _ => (hdiff χ hχ_mem).analyticAt w
    have hhi_sphere (w : ℂ) (hw : w ∈ sphere c |(15 / 8 : ℝ)|) :
        ‖F.L_bad χ w‖ ≤ B_strip * 4 ^ (2 * d * n_K) * T ^ (2 * d) := by
      have hw_ball : ‖w - c‖ ≤ 15 / 8 := by
        simpa only [mem_closedBall_iff_norm, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 8)]
          using sphere_subset_closedBall hw
      have hr := (Complex.abs_re_le_norm _).trans hw_ball
      have hi := (Complex.abs_im_le_norm _).trans hw_ball
      rw [sub_re, dirichletZeroCenter_re, abs_le] at hr
      rw [sub_im, dirichletZeroCenter_im] at hi
      have hdiff_im : |w.im - p.2.1.im| ≤ 3 := by
        have htri := abs_sub_le w.im v p.2.1.im
        rw [abs_sub_comm v] at htri
        change |p.2.1.im - v| ≤ 1 at hpv
        linarith
      have h1_im : 1 + |w.im - p.2.1.im| ≤ 4 := by linarith
      have hsc_le : F.analyticScale χ p.2.1 ≤ T := hpχ ▸ hs.scale_le p hpS
      refine (hhi χ hχ_mem p.2.1 w (by linarith) (by linarith)).trans ?_
      calc
        B_strip * (F.analyticScale χ p.2.1) ^ (2 * d) *
            (1 + |w.im - p.2.1.im|) ^ (2 * d * n_K)
          ≤ B_strip * T ^ (2 * d) * 4 ^ (2 * d * n_K) := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by linarith [analyticScale_ge_one F hF1 χ p.2.1]) hsc_le _)
                (by linarith))
              (pow_le_pow_left₀ (by positivity) h1_im _) (by positivity) (by positivity)
        _ = B_strip * 4 ^ (2 * d * n_K) * T ^ (2 * d) := by ring
    have hj := ha.sum_divisor_le (r := (29 / 16 : ℝ)) (R := (15 / 8 : ℝ))
      (by norm_num) (by norm_num) hM1 hne_c hhi_sphere
    rw [show |(29 / 16 : ℝ)| = 29 / 16 by norm_num,
      show (15 / 8 : ℝ) / (29 / 16) = 30 / 29 by norm_num] at hj
    have hdisc (l : MarkNF K) (hl : l ∈ U) :
        l.2.1 ∈ closedBall c (29 / 16) := by
      obtain ⟨hlS, _, hlv⟩ := mem_filter.mp hl
      exact mem_dirichlet_jensen_disk
        (hσ_half.trans (hs.strip l hlS).1) (hs.strip l hlS).2 hlv
    have hd := sum_analyticOrderNat_le_disc (hdiff χ hχ_mem) c (29 / 16)
      (U.image fun l => l.2.1)
      (by intro z hz; obtain ⟨l, hl, rfl⟩ := mem_image.mp hz; exact hdisc l hl)
    have hn_card : (U.card : ℤ) ≤ ∑ᶠ z, divisor (F.L_bad χ) (closedBall c (29 / 16)) z := by
      refine le_trans ?_ hd
      exact_mod_cast card_marks_nf_le U χ (F.L_bad χ)
        (fun l hl => (mem_filter.mp hl).2.1)
        (fun l hl => by
          obtain ⟨hlS, hlχ, _⟩ := mem_filter.mp hl
          rw [← hlχ]; exact hs.index l hlS)
    have hdiv : (B_strip * 4 ^ (2 * d * n_K) * T ^ (2 * d)) / ‖F.L_bad χ c‖ ≤
        B_strip * 4 ^ (2 * d * n_K) * T ^ (2 * d) * B_strip := by
      rw [div_le_iff₀ (norm_pos_iff.mpr hne_c)]
      nlinarith [hM1, hlo_c]
    refine le_trans (by exact_mod_cast hn_card) (hj.trans ?_)
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (div_pos (by linarith [hM1]) (norm_pos_iff.mpr hne_c)) hdiv)
      (Real.log_nonneg (by norm_num))
  have hm' : 1 ≤ B_strip * 4 ^ (2 * d * n_K) * T ^ (2 * d) * B_strip :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ (by norm_num)))
        (one_le_pow₀ (by linarith))) hB
  have hr := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 30 / 29)
  have ht1 : 1 ≤ T := by linarith
  have hpos_log : 0 ≤ Real.log (B_strip * 4 ^ (2 * d * n_K) * B_strip) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ (by norm_num))) hB)
  refine (crowdNF_le S Prod.fst ordinateNF (div_nonneg (Real.log_nonneg hm') hr) hwin j).trans ?_
  rw [mul_assoc rowConstant, div_mul_eq_mul_div]
  apply mul_le_mul_of_nonneg_left _ rowConstant_nonneg
  apply div_le_div_of_nonneg_right _ hr
  rw [show B_strip * 4 ^ (2 * d * n_K) * T ^ (2 * d) * B_strip =
        (B_strip * 4 ^ (2 * d * n_K) * B_strip) * T ^ (2 * d) by ring,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, add_mul]
  refine add_le_add (le_mul_of_one_le_right hpos_log (Real.one_le_rpow ht1 hη.le)) ?_
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (Real.log_le_rpow_div (by linarith) hη) (by positivity)

/-- Multiplicity-expanded copies of a zero pair `(χ, ρ)` for `F.Λ`. -/
noncomputable def copiesNF (F : Family K d) (p : CFT.Hecke K × ℂ) : Finset (MarkNF K) :=
  (range (analyticOrderNatAt (F.Λ p.1) p.2)).image fun i => (p.1, p.2, i)

lemma mem_copiesNF (F : Family K d) (p : CFT.Hecke K × ℂ) (m : MarkNF K) :
    m ∈ copiesNF F p ↔ (m.1, m.2.1) = p ∧ m.2.2 < analyticOrderNatAt (F.Λ p.1) p.2 := by
  rcases m with ⟨χ, z, i⟩
  rcases p with ⟨η, w⟩
  simp only [copiesNF, mem_image, mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨n, hn, rfl, rfl, rfl⟩
    exact ⟨⟨rfl, rfl⟩, hn⟩
  · rintro ⟨⟨rfl, rfl⟩, hi⟩
    exact ⟨i, hi, rfl, rfl, rfl⟩

lemma count_copies_nf (F : Family K d) (Z : Finset (CFT.Hecke K × ℂ)) :
    (∑ p ∈ Z, (analyticOrderNatAt (F.Λ p.1) p.2 : ℝ)) =
      ((Z.biUnion (copiesNF F)).card : ℝ) := by
  have hdis : (↑Z : Set (CFT.Hecke K × ℂ)).PairwiseDisjoint (copiesNF F) := by
    intro p _ q _ hpq
    refine disjoint_left.mpr fun m hp hq => hpq ?_
    exact ((mem_copiesNF F p m).mp hp).1.symm.trans ((mem_copiesNF F q m).mp hq).1
  rw [card_biUnion hdis, Nat.cast_sum]
  refine sum_congr rfl fun p _ => ?_
  have hi : Function.Injective (fun i : ℕ => (p.1, p.2, i)) :=
    fun _ _ h => congrArg (fun m : MarkNF K => m.2.2) h
  rw [copiesNF, card_image_of_injective _ hi, card_range]

end MarksAndCrowding

end TruthMines.Results.HeckeTwistDensity
