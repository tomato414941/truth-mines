module

public import TruthMines.Results.HeckeTwistDensity.HeckeCriticalLine
public import TruthMines.Results.HeckeTwistDensity.UnboundedArchimedean
import TruthMines.Results.HybridDensity.LogDisc
import TruthMines.Core.NumberTheory.Arith.Thesis.Continuation
import TruthMines.Core.NumberTheory.Arith.Thesis.CodifferentHaar
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
import TruthMines.Core.NumberTheory.Arith.Prime.Summable
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Conductor-uniform strip growth and subpower bounds for `CFT.Hecke` `L`-functions

This module establishes conductor-uniform vertical-strip polynomial growth and
ERH-backed subpower bounds on `Re(s) > 1 / 2` for finite-order Hecke
`L`-functions `ψ.L S s` over an arbitrary number field `K`:

1. `poleFreeHecke ψ S`: entire pole-cleared Hecke `L`-function equal to
   `(if ψ = 1 then s - 1 else 1) * ψ.L S s` away from `s = 1`, nonvanishing on
   `1 / 2 < s.re` (including at `s = 1`).
2. `norm_poleFreeHecke_empty_strip` & `norm_poleFreeHecke_strip`: conductor-uniform
   polynomial strip bound on `-1 ≤ s.re ≤ 4` (and `0 ≤ s.re ≤ 4` for `S ≠ ∅`)
   via Tate's adelic functional equation, local unit-filtration Fourier support,
   Hadamard three-lines, and Phragmén–Lindelöf.
3. `hecke_smallPower`, `hecke_inv_bound`, `hecke_zeta_upper`,
   `hecke_zeta_inv_bound`, and `hecke_residue_ratio_bound`: uniform subpower and
   pole-residue estimates from `LogDisc` and `hecke_L_ne_zero_of_half_lt`.
-/

@[expose] public section

namespace TruthMines.Results.HeckeTwistDensity

open Complex Filter Set MeasureTheory Metric NumberField
open scoped Classical Topology ComplexConjugate FourierTransform
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Thesis

attribute [local instance] Thesis.assemblyStepLTheory

/-! ## Section 1: Strip-local Phragmén–Lindelöf principle -/

section StripPrinciple

private lemma strip_order_majorant (m : ℕ) {b : ℝ} (hb : 0 < b)
    {z : ℂ} (hz : -1 ≤ z.re) (hz' : z.re ≤ 4) :
    b * (1 + ‖z‖) ^ m ≤ (b * 2 ^ m * (Nat.factorial m : ℝ) * Real.exp (5 / 2)) *
      Real.exp (1 / 2 * |z.im|) := by
  have hz0 : 1 + ‖z‖ ≤ 5 + |z.im| := by
    have hr : |z.re| ≤ 4 := abs_le.mpr ⟨by linarith, hz'⟩
    linarith [Complex.norm_le_abs_re_add_abs_im z]
  have hu : (5 + |z.im|) ^ m ≤
      Real.exp ((5 + |z.im|) / 2) * (2 ^ m * (Nat.factorial m : ℝ)) := by
    have h' := Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ (5 + |z.im|) / 2) m
    rw [div_pow, div_div] at h'
    exact (div_le_iff₀ (by positivity)).mp h'
  have hv := (pow_le_pow_left₀ (by positivity) hz0 m).trans hu
  rw [show (5 + |z.im|) / 2 = 5 / 2 + 1 / 2 * |z.im| by ring, Real.exp_add] at hv
  exact (mul_le_mul_of_nonneg_left hv hb.le).trans (le_of_eq (by ring))

private lemma strip_norm_add_two {z : ℂ} (hz : -1 ≤ z.re) : 1 ≤ ‖z + 2‖ := by
  have hr := Complex.re_le_norm (z + 2)
  simp only [Complex.add_re, Complex.re_ofNat] at hr
  linarith

/-- Phragmén–Lindelöf vertical-strip polynomial bound on `-1 ≤ z.re ≤ 4` requiring
finite-order exponential growth only within `-1 ≤ s.re ≤ 4`. -/
theorem uniform_strip_on {F : ℂ → ℂ} (hf : Differentiable ℂ F)
    (hfinite : ∃ (b : ℝ) (l : ℕ), 0 < b ∧
      ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 4 → ‖F s‖ ≤ Real.exp (b * (1 + ‖s‖) ^ l))
    {B : ℝ} (hB : 0 ≤ B) {m : ℕ}
    (edge : ∀ z : ℂ, z.re = -1 ∨ z.re = 4 → ‖F z‖ ≤ B * (1 + |z.im|) ^ m)
    {z : ℂ} (hz : -1 ≤ z.re) (hz' : z.re ≤ 4) :
    ‖F z‖ ≤ B * 12 ^ m * (1 + |z.im|) ^ m := by
  let f := fun w : ℂ => F w / (w + 2) ^ m
  let U := Complex.re ⁻¹' Ioo (-1) 4
  let V := Complex.re ⁻¹' Icc (-1) 4
  have huv : U ⊆ V := preimage_mono Ioo_subset_Icc_self
  have hcl : closure U ⊆ V := closure_minimal huv (isClosed_Icc.preimage Complex.continuous_re)
  have hd : DifferentiableOn ℂ f V := by
    refine hf.differentiableOn.div (by fun_prop) ?_
    exact fun w hw => pow_ne_zero _ (norm_pos_iff.mp (lt_of_lt_of_le one_pos (strip_norm_add_two hw.1)))
  have hdc : DiffContOnCl ℂ f U := ⟨hd.mono huv, hd.continuousOn.mono hcl⟩
  have he (w : ℂ) (hw : w.re = -1 ∨ w.re = 4) : ‖f w‖ ≤ B * 2 ^ m := by
    have h0 : -1 ≤ w.re := by rcases hw with h | h <;> linarith
    have h1 := strip_norm_add_two h0
    have h2 := Complex.abs_im_le_norm (w + 2)
    simp only [Complex.add_im, Complex.im_ofNat, add_zero] at h2
    have h3 : 1 + |w.im| ≤ 2 * ‖w + 2‖ := by linarith
    rw [show f w = F w / (w + 2) ^ m from rfl, norm_div, norm_pow,
      div_le_iff₀ (by positivity), mul_assoc, ← mul_pow]
    exact (edge w hw).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3 _) hB)
  obtain ⟨b, l, hb, hfinite⟩ := hfinite
  have hbound : ‖f z‖ ≤ B * 2 ^ m := by
    refine PhragmenLindelof.vertical_strip (a := -1) (b := 4) hdc ?_
      (fun w hw => he w (.inl hw)) (fun w hw => he w (.inr hw)) hz hz'
    refine ⟨1 / 2, by linarith [Real.pi_gt_three],
      b * 2 ^ l * (Nat.factorial l : ℝ) * Real.exp (5 / 2), Asymptotics.IsBigO.of_bound 1 ?_⟩
    refine eventually_inf_principal.mpr (Eventually.of_forall fun w hw => ?_)
    have hv := huv hw
    have h1 := strip_norm_add_two hv.1
    rw [one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine le_trans ?_ ((hfinite w hv.1 hv.2).trans
      (Real.exp_le_exp.mpr (strip_order_majorant l hb hv.1 hv.2)))
    rw [show f w = F w / (w + 2) ^ m from rfl, norm_div, norm_pow]
    exact div_le_self (norm_nonneg _) (one_le_pow₀ h1)
  have h1 := strip_norm_add_two hz
  have h1_pos : 0 < ‖z + 2‖ ^ m := pow_pos (lt_of_lt_of_le one_pos h1) m
  have h2 : ‖z + 2‖ ≤ 6 * (1 + |z.im|) := by
    have hr : |z.re| ≤ 4 := abs_le.mpr ⟨by linarith, hz'⟩
    have h := norm_add_le z 2
    rw [Complex.norm_ofNat] at h
    linarith [Complex.norm_le_abs_re_add_abs_im z, abs_nonneg z.im]
  rw [show f z = F z / (z + 2) ^ m from rfl, norm_div, norm_pow,
    div_le_iff₀ h1_pos] at hbound
  refine hbound.trans ?_
  calc
    _ ≤ B * 2 ^ m * (6 * (1 + |z.im|)) ^ m := by gcongr
    _ = _ := by rw [mul_pow, show (12 : ℝ) = 2 * 6 by norm_num, mul_pow]; ring

end StripPrinciple

/-! ## Section 2: Entire pole-cleared Hecke `L`-function `poleFreeHecke` -/

section PoleFreeHecke

variable {K : Type} [Field K] [NumberField K]

/-- Raw pole-cleared complete Hecke `L`-function before normal-form extension at `s = 1`. -/
noncomputable def rawPoleFreeHecke (ψ : CFT.Hecke K) (w : ℂ) : ℂ :=
  if ψ = 1 then (w - 1) * ψ.L ∅ w else ψ.L ∅ w

/-- Entire pole-cleared complete Hecke `L`-function `poleFreeHeckeEmpty ψ`. -/
noncomputable def poleFreeHeckeEmpty (ψ : CFT.Hecke K) : ℂ → ℂ :=
  toMeromorphicNFOn (rawPoleFreeHecke ψ) univ

/-- Entire pole-cleared `S`-imprimitive Hecke `L`-function `poleFreeHecke ψ S`. -/
noncomputable def poleFreeHecke (ψ : CFT.Hecke K) (S : Finset (FinPlace K)) (w : ℂ) : ℂ :=
  poleFreeHeckeEmpty ψ w * ∏ v ∈ S, ψ.eulerDen v w

@[simp]
lemma poleFreeHecke_empty (ψ : CFT.Hecke K) (w : ℂ) :
    poleFreeHecke ψ ∅ w = poleFreeHeckeEmpty ψ w := by
  simp [poleFreeHecke]

lemma poleFreeHecke_excision (ψ : CFT.Hecke K) (S : Finset (FinPlace K)) (w : ℂ) :
    poleFreeHecke ψ S w = poleFreeHecke ψ ∅ w * ∏ v ∈ S, ψ.eulerDen v w := by
  simp [poleFreeHecke]

private lemma meromorphicOn_rawPoleFreeHecke (ψ : CFT.Hecke K) :
    MeromorphicOn (rawPoleFreeHecke ψ) univ := by
  intro w _
  unfold rawPoleFreeHecke
  by_cases hψ : ψ = 1
  · simp only [ite_eq_left hψ]
    exact ((analyticAt_id.sub analyticAt_const).meromorphicAt).mul (ψ.L_meromorphicAt ∅ w)
  · simp only [ite_eq_right hψ]
    exact ψ.L_meromorphicAt ∅ w

lemma analyticAt_poleFreeHeckeEmpty (ψ : CFT.Hecke K) (w : ℂ) :
    AnalyticAt ℂ (poleFreeHeckeEmpty ψ) w := by
  have hnf := meromorphicNFOn_toMeromorphicNFOn (rawPoleFreeHecke ψ) univ (mem_univ w)
  apply hnf.meromorphicOrderAt_nonneg_iff_analyticAt.mp
  have heq := (meromorphicOn_rawPoleFreeHecke ψ).toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ w)
  rw [meromorphicOrderAt_congr heq]
  unfold rawPoleFreeHecke
  by_cases hψ : ψ = 1
  · subst hψ
    simp only [↓reduceIte]
    by_cases hw : w = 1
    · subst hw
      have hlin : AnalyticAt ℂ (fun z : ℂ => z - 1) 1 := analyticAt_id.sub analyticAt_const
      have hord_lin : meromorphicOrderAt (fun z : ℂ => z - 1) 1 = 1 := by
        rw [hlin.meromorphicOrderAt_eq,
          hlin.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp) (by simp)]
        rfl
      change meromorphicOrderAt ((fun z : ℂ => z - 1) * (1 : CFT.Hecke K).L ∅) 1 ≥ 0
      rw [meromorphicOrderAt_mul hlin.meromorphicAt ((1 : CFT.Hecke K).L_meromorphicAt ∅ 1),
        hord_lin, (1 : CFT.Hecke K).L_order_one ∅]
      simp
    · exact ((analyticAt_id.sub analyticAt_const).mul
        ((1 : CFT.Hecke K).L_analyticAt ∅ fun _ => hw)).meromorphicOrderAt_nonneg
  · simp only [ite_eq_right hψ]
    exact (ψ.L_analyticAt ∅ fun h => (hψ h).elim).meromorphicOrderAt_nonneg

lemma differentiable_poleFreeHecke (ψ : CFT.Hecke K) (S : Finset (FinPlace K)) :
    Differentiable ℂ (poleFreeHecke ψ S) := by
  have h1 : Differentiable ℂ (poleFreeHeckeEmpty ψ) :=
    fun w => (analyticAt_poleFreeHeckeEmpty ψ w).differentiableAt
  have h2 : Differentiable ℂ (fun w => ∏ v ∈ S, ψ.eulerDen v w) :=
    Differentiable.fun_finsetProd fun v _ w => (ψ.analyticAt_eulerDen v w).differentiableAt
  exact h1.mul h2

lemma poleFreeHeckeEmpty_eq (ψ : CFT.Hecke K) {w : ℂ} (hw : ψ = 1 → w ≠ 1) :
    poleFreeHeckeEmpty ψ w = (if ψ = 1 then w - 1 else 1) * ψ.L ∅ w := by
  have hnf := meromorphicNFOn_toMeromorphicNFOn (rawPoleFreeHecke ψ) univ (mem_univ w)
  have heq := (meromorphicOn_rawPoleFreeHecke ψ).toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ w)
  have hraw_an : AnalyticAt ℂ (rawPoleFreeHecke ψ) w := by
    unfold rawPoleFreeHecke
    by_cases hψ : ψ = 1
    · simp only [ite_eq_left hψ]
      exact (analyticAt_id.sub analyticAt_const).mul (ψ.L_analyticAt ∅ hw)
    · simp only [ite_eq_right hψ]
      exact ψ.L_analyticAt ∅ hw
  have heval := mero_eval hnf hraw_an.meromorphicNFAt heq
  rw [poleFreeHeckeEmpty, heval]
  unfold rawPoleFreeHecke
  by_cases hψ : ψ = 1 <;> simp [hψ]

lemma poleFreeHecke_eq (ψ : CFT.Hecke K) (S : Finset (FinPlace K)) {w : ℂ}
    (hw : ψ = 1 → w ≠ 1) :
    poleFreeHecke ψ S w = (if ψ = 1 then w - 1 else 1) * ψ.L S w := by
  rw [poleFreeHecke, poleFreeHeckeEmpty_eq ψ hw, mul_assoc, ← ψ.L_excision S w]

lemma poleFreeHecke_ne_zero (ψ : CFT.Hecke K) (S : Finset (FinPlace K)) {w : ℂ}
    (hw : 1 / 2 < w.re) :
    poleFreeHecke ψ S w ≠ 0 := by
  rw [poleFreeHecke]
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun v _ =>
    ψ.den_ne v (by linarith))
  by_cases h1 : ψ = 1 ∧ w = 1
  · obtain ⟨rfl, rfl⟩ := h1
    have hnf := meromorphicNFOn_toMeromorphicNFOn (rawPoleFreeHecke (1 : CFT.Hecke K)) univ
      (mem_univ (1 : ℂ))
    apply hnf.meromorphicOrderAt_eq_zero_iff.mp
    have heq := (meromorphicOn_rawPoleFreeHecke (1 : CFT.Hecke K)).toMeromorphicNFOn_eq_self_on_nhdsNE
      (mem_univ (1 : ℂ))
    rw [meromorphicOrderAt_congr heq]
    have hraw : rawPoleFreeHecke (1 : CFT.Hecke K) =
        ((fun z : ℂ => z - 1) * (1 : CFT.Hecke K).L ∅) := by
      funext z; simp [rawPoleFreeHecke]
    rw [hraw]
    have hlin : AnalyticAt ℂ (fun z : ℂ => z - 1) 1 := analyticAt_id.sub analyticAt_const
    have hord_lin : meromorphicOrderAt (fun z : ℂ => z - 1) 1 = 1 := by
      rw [hlin.meromorphicOrderAt_eq,
        hlin.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp) (by simp)]
      rfl
    rw [meromorphicOrderAt_mul hlin.meromorphicAt ((1 : CFT.Hecke K).L_meromorphicAt ∅ 1),
      hord_lin, (1 : CFT.Hecke K).L_order_one ∅]
    simp
  · have hw' : ψ = 1 → w ≠ 1 := fun hψ hw1 => h1 ⟨hψ, hw1⟩
    rw [poleFreeHeckeEmpty_eq ψ hw']
    refine mul_ne_zero ?_ (hecke_L_ne_zero_of_half_lt ψ ∅ hw hw')
    by_cases hψ : ψ = 1
    · rw [ite_eq_left hψ]
      exact sub_ne_zero.mpr (hw' hψ)
    · simp [hψ]

end PoleFreeHecke

/-! ## Section 3: Uniform right half-plane bounds on `ψ.L S` -/

section RightHalfPlane

variable {K : Type} [Field K] [NumberField K]

/-- Uniform upper and lower bounds on `ψ.L S s` for `3 / 2 ≤ s.re`, independent
of `ψ : CFT.Hecke K` and of the finite excluded set `S : Finset (FinPlace K)`. -/
theorem uniformHeckeL :
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ (ψ : CFT.Hecke K) (S : Finset (FinPlace K)) (s : ℂ),
        3 / 2 ≤ s.re → ‖ψ.L S s‖ ≤ B ∧ 1 ≤ ‖ψ.L S s‖ * B := by
  let f : FinPlace K → ℝ := fun v => (v.asIdeal.absNorm : ℝ) ^ (-(3 / 2 : ℝ))
  have hf_sum : Summable f := FinPlace.summable_absNorm K (by norm_num : (1 : ℝ) < 3 / 2)
  let B : ℝ := Real.exp (2 * ∑' v : FinPlace K, f v)
  have hB_ge1 : 1 ≤ B := by
    dsimp [B]
    rw [Real.one_le_exp_iff]
    exact mul_nonneg zero_le_two (tsum_nonneg fun v => by dsimp [f]; positivity)
  have hB_pos : 0 < B := zero_lt_one.trans_le hB_ge1
  refine ⟨B, hB_ge1, fun ψ S s hs => ?_⟩
  have hs1 : 1 < s.re := by linarith
  have hprod := ψ.L_hasProd S hs1
  have hne := ψ.L_ne_zero S hs1
  have hprod_inv : HasProd (fun v : FinPlace K => if v ∈ S then 1 else ψ.eulerDen v s)
      ((ψ.L S s)⁻¹) := by
    unfold HasProd at hprod ⊢
    convert Filter.Tendsto.inv₀ hprod hne using 1
    ext T
    dsimp only [Function.comp_apply]
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    by_cases hv : v ∈ S <;> simp [hv]
  have hloc (v : FinPlace K) :
      ‖if v ∈ S then (1 : ℂ) else (ψ.eulerDen v s)⁻¹‖ ≤ Real.exp (2 * f v) ∧
        ‖if v ∈ S then (1 : ℂ) else ψ.eulerDen v s‖ ≤ Real.exp (2 * f v) := by
    have hf_nn : 0 ≤ f v := by dsimp [f]; positivity
    have h1_le_exp : 1 ≤ Real.exp (2 * f v) := Real.one_le_exp (by positivity)
    by_cases hv : v ∈ S
    · simp [hv, h1_le_exp]
    simp only [ite_eq_right hv]
    have hnorm_ge2 : (2 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
    have hnorm_pos : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := by linarith
    have hu_le : ‖(ψ.euler v : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)‖ ≤ f v := by
      refine (ψ.norm_euler_term_le v s).trans ?_
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hs)
    have hf_half : f v ≤ 1 / 2 := by
      dsimp [f]
      have h1 : (v.asIdeal.absNorm : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos zero_lt_two hnorm_ge2 (by norm_num)
      have h2 : (2 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
      exact h1.trans (h2.trans (by norm_num))
    have hden_up : ‖ψ.eulerDen v s‖ ≤ Real.exp (2 * f v) := by
      rw [CFT.Hecke.eulerDen]
      calc
        ‖(1 : ℂ) - (ψ.euler v : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)‖
          ≤ ‖(1 : ℂ)‖ + ‖(ψ.euler v : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)‖ := norm_sub_le _ _
        _ ≤ 1 + 2 * f v := by rw [norm_one]; linarith
        _ ≤ Real.exp (2 * f v) := by linarith [Real.add_one_le_exp (2 * f v)]
    have hden_lo : 1 - f v ≤ ‖ψ.eulerDen v s‖ := by
      have htri := norm_add_le (ψ.eulerDen v s)
        ((ψ.euler v : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s))
      have hsum1 : ψ.eulerDen v s + (ψ.euler v : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s) = 1 := by
        simp [CFT.Hecke.eulerDen]
      rw [hsum1, norm_one] at htri
      linarith
    have hinv_up : ‖(ψ.eulerDen v s)⁻¹‖ ≤ Real.exp (2 * f v) := by
      rw [norm_inv]
      have hpos : 0 < 1 - f v := by linarith
      calc
        ‖ψ.eulerDen v s‖⁻¹ ≤ (1 - f v)⁻¹ := inv_anti₀ hpos hden_lo
        _ ≤ 1 + 2 * f v := by rw [inv_le_iff_one_le_mul₀ hpos]; nlinarith
        _ ≤ Real.exp (2 * f v) := by linarith [Real.add_one_le_exp (2 * f v)]
    exact ⟨hinv_up, hden_up⟩
  have hexp_T (T : Finset (FinPlace K)) : Real.exp (2 * ∑ v ∈ T, f v) ≤ B := by
    dsimp [B]
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left
      (hf_sum.sum_le_tsum T fun v _ => by dsimp [f]; positivity) zero_le_two
  have hup : ‖ψ.L S s‖ ≤ B := by
    refine le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hprod) ?_
    refine Eventually.of_forall fun T => ?_
    dsimp only [Function.comp_apply]
    calc
      ‖∏ v ∈ T, if v ∈ S then (1 : ℂ) else (ψ.eulerDen v s)⁻¹‖
        = ∏ v ∈ T, ‖if v ∈ S then (1 : ℂ) else (ψ.eulerDen v s)⁻¹‖ := norm_prod _ _
      _ ≤ ∏ v ∈ T, Real.exp (2 * f v) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          (fun v _ => (hloc v).1)
      _ = Real.exp (2 * ∑ v ∈ T, f v) := by rw [← Real.exp_sum, Finset.mul_sum]
      _ ≤ B := hexp_T T
  have hinv_le : ‖(ψ.L S s)⁻¹‖ ≤ B := by
    refine le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hprod_inv) ?_
    refine Eventually.of_forall fun T => ?_
    dsimp only [Function.comp_apply]
    calc
      ‖∏ v ∈ T, if v ∈ S then (1 : ℂ) else ψ.eulerDen v s‖
        = ∏ v ∈ T, ‖if v ∈ S then (1 : ℂ) else ψ.eulerDen v s‖ := norm_prod _ _
      _ ≤ ∏ v ∈ T, Real.exp (2 * f v) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          (fun v _ => (hloc v).2)
      _ = Real.exp (2 * ∑ v ∈ T, f v) := by rw [← Real.exp_sum, Finset.mul_sum]
      _ ≤ B := hexp_T T
  refine ⟨hup, ?_⟩
  rw [norm_inv] at hinv_le
  have hL_pos : 0 < ‖ψ.L S s‖ := norm_pos_iff.mpr hne
  linarith [(inv_le_iff_one_le_mul₀ hL_pos).mp hinv_le]

end RightHalfPlane

/-! ## Section 4: Local Fourier support and conductor-uniform Tate strip bound -/

section TateStrip

variable {K : Type} [Field K] [NumberField K]

private lemma norm_complex_gamma_le_real {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, Real.Gamma_eq_integral hs]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

private lemma hat_standard_complex (ψ : CFT.Hecke K) {w : InfinitePlace K} (hw : w.IsComplex) :
    Thesis.hat ψ.standard (.inf w) = ψ⁻¹.standard (.inf w) := by
  change (Place.inf w).fourier (ψ.standard (.inf w)) = ψ⁻¹.standard (.inf w)
  rw [CFT.Hecke.standard_complex _ hw, CFT.Hecke.standard_complex _ hw]
  have hfour := Place.Infinity.fourier_complex hw
    (fun z : ℂ => (Real.exp (-(2 * Real.pi) * ‖z‖ ^ 2) : ℂ))
  rw [hfour]
  funext x
  have hfg :
      (fun z : ℂ => (Real.exp (-(2 * Real.pi) * ‖z‖ ^ 2) : ℂ)) =
        fun z : ℂ => Complex.exp (-(2 * (Real.pi : ℂ)) * (‖z‖ : ℂ) ^ 2) := by
    funext z
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hfg, fourier_gaussian_innerProductSpace (b := 2 * (Real.pi : ℂ))
    (by simp [Real.pi_pos])]
  have hfinrank : (Module.finrank ℝ ℂ : ℂ) = 2 := by
    have : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
    exact_mod_cast this
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hdiv : ((Real.pi : ℂ) / (2 * (Real.pi : ℂ))) ^ ((Module.finrank ℝ ℂ : ℂ) / 2) =
      (1 / 2 : ℂ) := by
    rw [hfinrank, div_self two_ne_zero, Complex.cpow_one]
    field_simp [hpi_ne]
  rw [hdiv]
  have hnorm_conj :
      ‖conj (Place.Infinity.equivComplex hw (2 * x))‖ =
        2 * ‖Place.Infinity.equivComplex hw x‖ := by
    rw [RCLike.norm_conj, map_mul, map_ofNat, norm_mul, Complex.norm_ofNat]
  have hexp_eq :
      -((Real.pi : ℂ) ^ 2) * (‖conj (Place.Infinity.equivComplex hw (2 * x))‖ : ℂ) ^ 2 /
          (2 * (Real.pi : ℂ)) =
        ((-(2 * Real.pi) * ‖Place.Infinity.equivComplex hw x‖ ^ 2 : ℝ) : ℂ) := by
    rw [hnorm_conj]
    push_cast
    field_simp [hpi_ne]
  calc
    (2 : ℂ) * ((1 / 2 : ℂ) *
        Complex.exp (-((Real.pi : ℂ) ^ 2) *
          (‖conj (Place.Infinity.equivComplex hw (2 * x))‖ : ℂ) ^ 2 / (2 * (Real.pi : ℂ))))
      = Complex.exp (-((Real.pi : ℂ) ^ 2) *
          (‖conj (Place.Infinity.equivComplex hw (2 * x))‖ : ℂ) ^ 2 / (2 * (Real.pi : ℂ))) := by
        ring
    _ = Complex.exp ((-(2 * Real.pi) * ‖Place.Infinity.equivComplex hw x‖ ^ 2 : ℝ) : ℂ) := by
        rw [hexp_eq]
    _ = (Real.exp (-(2 * Real.pi) * ‖Place.Infinity.equivComplex hw x‖ ^ 2) : ℂ) := by
        rw [Complex.ofReal_exp]

private lemma localZeta_hat_inf_eq (ψ : CFT.Hecke K) (w : InfinitePlace K)
    {t : ℂ} (ht : 0 < t.re) :
    ψ⁻¹.localZeta (.inf w) (Thesis.hat ψ.standard (.inf w)) t =
      (if w.IsReal then (-Complex.I) ^ (ψ.parityBit w) else 1) * ψ.gammaFactor w t := by
  rcases w.isReal_or_isComplex with hw | hw
  · rw [ite_eq_left hw]
    change ψ⁻¹.localZeta (.inf w) ((Place.inf w).fourier (ψ.standard (.inf w))) t = _
    rw [CFT.Hecke.standard_real _ hw,
      Place.Infinity.fourier_wave_small hw (ψ.parityBit_small w),
      CFT.Hecke.localZeta_mul, ← CFT.Hecke.parityBit_inv ψ w, ← CFT.Hecke.standard_real ψ⁻¹ hw,
      CFT.Hecke.localZeta_standard_inf ψ⁻¹ w ht]
    simp [CFT.Hecke.gammaFactor, hw, CFT.Hecke.parityBit_inv]
  · have hnot : ¬ w.IsReal := InfinitePlace.not_isReal_iff_isComplex.mpr hw
    rw [ite_eq_right hnot, one_mul, hat_standard_complex ψ hw,
      CFT.Hecke.localZeta_standard_inf ψ⁻¹ w ht]
    simp [CFT.Hecke.gammaFactor, hnot]

private lemma norm_localZeta_hat_inf_le_one (ψ : CFT.Hecke K) (w : InfinitePlace K)
    {t : ℂ} (ht : t.re = 2) :
    ‖ψ⁻¹.localZeta (.inf w) (Thesis.hat ψ.standard (.inf w)) t‖ ≤ 1 := by
  rw [localZeta_hat_inf_eq ψ w (by linarith), norm_mul]
  have h1 : ‖if w.IsReal then (-Complex.I) ^ (ψ.parityBit w) else (1 : ℂ)‖ = 1 := by
    split_ifs <;> simp
  rw [h1, one_mul, CFT.Hecke.gammaFactor]
  split_ifs with hw
  · rw [Complex.Gammaℝ_def, norm_mul]
    have hre_pos : 0 < ((t + (ψ.parityBit w : ℂ)) / 2).re := by
      rcases ψ.parityBit_small w with hp0 | hp1
      · simp [hp0, ht]
      · simp [hp1, ht]; norm_num
    have hpi : ‖(Real.pi : ℂ) ^ (-(t + (ψ.parityBit w : ℂ)) / 2)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      have hre_neg : (-(t + (ψ.parityBit w : ℂ)) / 2).re ≤ 0 := by
        rcases ψ.parityBit_small w with hp0 | hp1
        · simp [hp0, ht]
        · simp [hp1, ht]; norm_num
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) hre_neg
    have hgam : ‖Complex.Gamma ((t + (ψ.parityBit w : ℂ)) / 2)‖ ≤ 1 := by
      refine (norm_complex_gamma_le_real hre_pos).trans ?_
      rcases ψ.parityBit_small w with hp0 | hp1
      · have hre : ((t + (ψ.parityBit w : ℂ)) / 2).re = 1 := by simp [hp0, ht]
        rw [hre, Real.Gamma_one]
      · have hre : ((t + (ψ.parityBit w : ℂ)) / 2).re = 3 / 2 := by
          simp [hp1, ht]; norm_num
        rw [hre, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
          Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
        have hsqrt : Real.sqrt Real.pi ≤ 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
        linarith
    exact (mul_le_mul hpi hgam (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · rw [Complex.Gammaℂ_def, norm_mul, norm_mul, norm_mul]
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have h2pi : ‖((2 : ℂ) * Real.pi) ^ (-t)‖ = (2 * Real.pi) ^ (-2 : ℝ) := by
      rw [show (2 : ℂ) * Real.pi = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos, Complex.neg_re, ht]
    have hgam : ‖Complex.Gamma t‖ ≤ 1 := by
      refine (norm_complex_gamma_le_real (by linarith)).trans ?_
      rw [ht, Real.Gamma_two]
    rw [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat, h2pi]
    have hval : Real.pi * (2 * (2 * Real.pi) ^ (-2 : ℝ)) ≤ 1 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h2pi_pos.le, Real.rpow_natCast]
      have : Real.pi * (2 * ((2 * Real.pi) ^ 2)⁻¹) = (2 * Real.pi)⁻¹ := by
        field_simp [Real.pi_ne_zero]
      rw [this]
      exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
    calc
      Real.pi * (2 * (2 * Real.pi) ^ (-2 : ℝ) * ‖Complex.Gamma t‖)
        = (Real.pi * (2 * (2 * Real.pi) ^ (-2 : ℝ))) * ‖Complex.Gamma t‖ := by ring
      _ ≤ 1 * 1 := mul_le_mul hval hgam (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- Pointwise Fourier-transform bound on `ψ.standard (.fin w)` across both
unramified (`f_w = 0`) and ramified (`f_w ≥ 1`) finite places. -/
private lemma norm_fourier_standard_fin_le (ψ : CFT.Hecke K) (w : FinPlace K) :
    let m_w : ℝ := (Place.fin w).dx.real (closedBall 0 1)
    let r_w : ℝ := w.radius (FractionalIdeal.dual ℤ ℚ (1 : FracIdeal K))
    let f_w : ℕ := localConductorExp (fun t => (ψ t : ℂ)) w
    ∃ c : (Place.fin w).Completionˣ,
      ‖c.val‖ = r_w * w.step ^ (f_w : ℤ) ∧
      ∀ x : (Place.fin w).Completion,
        ‖(Place.fin w).fourier (ψ.standard (.fin w)) x‖ ≤
          m_w * ‖(Place.fin w).basic (c.val⁻¹ * x)‖ := by
  intro m_w r_w f_w
  let codiff : FracIdeal K := FractionalIdeal.dual ℤ ℚ (1 : FracIdeal K)
  have hI : codiff ≠ 0 :=
    FractionalIdeal.dual_ne_zero ℤ ℚ (show (1 : FracIdeal K) ≠ 0 from one_ne_zero)
  have hr_pos : 0 < r_w := w.radius_pos hI
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : (Place.fin w).Completion, ‖a₀‖ = r_w := by
    change ∃ a₀ : (Place.fin w).Completion, ‖a₀‖ = w.radius codiff
    rw [w.radius_eq hI]
    exact w.exists_norm_eq_step_zpow _
  have ha₀_ne : a₀ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let u₀ : (Place.fin w).Completionˣ := Units.mk0 a₀ ha₀_ne
  have hu₀_norm : ‖u₀.val‖ = r_w := ha₀
  have hunif_norm : ‖w.uniformizer.val‖ = w.step⁻¹ := by
    have h := w.norm_eq w.uniformizer
    rw [w.ord_uniformizer, zpow_neg_one] at h
    exact h
  let c : (Place.fin w).Completionˣ := u₀ * (w.uniformizer⁻¹) ^ f_w
  have hc_norm : ‖c.val‖ = r_w * w.step ^ (f_w : ℤ) := by
    simp only [c, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
      norm_mul, norm_pow, norm_inv, hu₀_norm, hunif_norm, inv_inv, zpow_natCast]
  refine ⟨c, hc_norm, fun x => ?_⟩
  have hm_nn : 0 ≤ m_w := measureReal_nonneg
  -- Step 1: Global upper bound `‖fourier (ψ.standard (.fin w)) x‖ ≤ m_w`
  have hsup_le : ‖(Place.fin w).fourier (ψ.standard (.fin w)) x‖ ≤ m_w := by
    unfold Place.fourier
    have hbound : ∀ y : (Place.fin w).Completion,
        ‖ψ.standard (.fin w) y * (Place.fin w).psi (-(x * y))‖ ≤
          (closedBall (0 : (Place.fin w).Completion) 1).indicator (fun _ => (1 : ℝ)) y := by
      intro y
      rw [norm_mul, Place.norm_psi, mul_one]
      rw [CFT.Hecke.standard]
      split_ifs with hunram
      · simp only [Place.basic, indicator, mem_ofPred, mem_closedBall, dist_zero_right]
        split_ifs <;> simp
      · simp only [CFT.Char.unitTest, mem_closedBall, dist_zero_right, indicator]
        by_cases hy1 : ‖y‖ = 1
        · simp [hy1]
        · simp only [ite_eq_right hy1, norm_zero]
          split_ifs <;> norm_num
    have hint_ind : Integrable
        ((closedBall (0 : (Place.fin w).Completion) 1).indicator (fun _ => (1 : ℝ)))
        (Place.fin w).dx :=
      (integrableOn_const (hs := isCompact_closedBall 0 1 |>.measure_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    calc
      ‖∫ y, ψ.standard (.fin w) y * (Place.fin w).psi (-(x * y)) ∂(Place.fin w).dx‖
        ≤ ∫ y, ‖ψ.standard (.fin w) y * (Place.fin w).psi (-(x * y))‖ ∂(Place.fin w).dx :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y, (closedBall (0 : (Place.fin w).Completion) 1).indicator (fun _ => (1 : ℝ)) y
            ∂(Place.fin w).dx :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            hint_ind (Eventually.of_forall hbound)
      _ = m_w := by
          rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one]
  -- Step 2: Vanishing outside `‖x‖ ≤ ‖c.val‖`
  rw [Place.basic_scaled w c x]
  by_cases hx_le : ‖x‖ ≤ ‖c.val‖
  · rw [ite_eq_left hx_le, norm_one, mul_one]
    exact hsup_le
  · rw [ite_eq_right hx_le, norm_zero, mul_zero]
    suffices hzero : (Place.fin w).fourier (ψ.standard (.fin w)) x = 0 by simp [hzero]
    by_cases hunram : ψ.Unramified w
    · have hf0 : f_w = 0 := (localConductorExp_eq_zero_iff ψ w).mpr hunram
      have hc_eq : ‖c.val‖ = r_w := by simp [hc_norm, hf0]
      have hx_not_dual : x ∉ (Place.fin w).dualBall := by
        rw [dualBall_eq_codifferent_radius w, mem_closedBall, dist_zero_right]
        change ¬ ‖x‖ ≤ r_w
        rwa [← hc_eq]
      rw [CFT.Hecke.standard, ite_eq_left hunram, Place.fourier_basic_fin w,
        indicator_of_notMem hx_not_dual]
    · have hf_ne : f_w ≠ 0 := fun h0 => hunram ((localConductorExp_eq_zero_iff ψ w).mp h0)
      have hf_ge1 : 1 ≤ f_w := Nat.one_le_iff_ne_zero.mpr hf_ne
      let a : (Place.fin w).Completionˣ := w.uniformizer ^ f_w
      have ha_norm : ‖a.val‖ = w.step ^ (-(f_w : ℤ)) := by
        simp only [a, Units.val_pow_eq_pow_val, norm_pow, hunif_norm,
          zpow_neg, zpow_natCast, inv_pow]
      have ha_lt1 : ‖a.val‖ < 1 := by
        rw [ha_norm]
        exact zpow_lt_one_of_neg₀ w.one_lt_step (by omega)
      have hx_not_dual : a.val * x ∉ (Place.fin w).dualBall := by
        rw [dualBall_eq_codifferent_radius w, mem_closedBall, dist_zero_right, norm_mul, ha_norm]
        intro hle
        apply hx_le
        rw [hc_norm]
        have hpos : 0 < w.step ^ (f_w : ℤ) := zpow_pos w.step_pos _
        have hm := mul_le_mul_of_nonneg_right hle hpos.le
        rwa [mul_right_comm, zpow_neg, inv_mul_cancel₀ hpos.ne', one_mul] at hm
      -- Therefore there exists `z_unit ∈ closedBall 0 1` with `psi ((a.val * x) * z_unit) ≠ 1`
      have hex_z : ∃ z_unit : (Place.fin w).Completion,
          ‖z_unit‖ ≤ 1 ∧ (Place.fin w).psi ((a.val * x) * z_unit) ≠ 1 := by
        by_contra! hall
        apply hx_not_dual
        intro z hz
        exact hall z hz
      obtain ⟨z_unit, hz_le, hz_psi⟩ := hex_z
      let b : (Place.fin w).Completion := a.val * z_unit
      have hb_le : ‖b‖ ≤ w.step ^ (-(f_w : ℤ)) := by
        dsimp [b]
        rw [norm_mul, ha_norm]
        exact mul_le_of_le_one_right (zpow_pos w.step_pos _).le hz_le
      have hb_lt1 : ‖b‖ < 1 := hb_le.trans_lt (ha_norm ▸ ha_lt1)
      -- Translation invariance of `ψ.standard (.fin w)` by `b`
      have htrans : (fun y => ψ.standard (.fin w) (y - b)) = ψ.standard (.fin w) := by
        funext y
        rw [CFT.Hecke.standard, ite_eq_right hunram]
        let u_test := CFT.Char.unitTest (Place.fin w) ((ψ.component (Place.fin w))⁻¹)
        change u_test (y - b) = u_test y
        by_cases hy1 : ‖y‖ = 1
        · have hy_ne0 : y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
          have hlt : ‖-b‖ < ‖y‖ := by rw [norm_neg, hy1]; exact hb_lt1
          have hyb1 : ‖y - b‖ = 1 := by
            rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne',
              max_eq_left hlt.le, hy1]
          have hyb_ne0 : y - b ≠ 0 := norm_ne_zero_iff.mp (by linarith)
          let uy := unitOf y
          let uyb := unitOf (y - b)
          have huy_val : uy.val = y := val_unitOf hy_ne0
          have huyb_val : uyb.val = y - b := val_unitOf hyb_ne0
          let u_ratio : (Place.fin w).Completionˣ := uyb * uy⁻¹
          have hu_sub : u_ratio ∈ (Place.fin w).subgroup := by
            rw [Place.mem_subgroup_fin, Units.val_mul, Units.val_inv_eq_inv_val,
              norm_mul, norm_inv, huyb_val, huy_val, hyb1, hy1, inv_one, mul_one]
          have hu_close : ‖u_ratio.val - 1‖ ≤ w.step ^ (-(f_w : ℤ)) := by
            have hval : u_ratio.val - 1 = -(b * y⁻¹) := by
              rw [Units.val_mul, Units.val_inv_eq_inv_val, huyb_val, huy_val]
              field_simp [hy_ne0]
              ring
            rw [hval, norm_neg, norm_mul, norm_inv, hy1, inv_one, mul_one]
            exact hb_le
          have hin : inHigherUnitGroup w f_w u_ratio := by
            unfold inHigherUnitGroup
            rw [ite_eq_right hf_ne]
            exact ⟨hu_sub, hu_close⟩
          have htriv := localConductorExp_spec_hecke ψ w u_ratio hin
          have hcomp_one : ψ.component (Place.fin w) u_ratio = 1 := Subtype.ext htriv
          have hcomp_eq : ψ.component (Place.fin w) uyb = ψ.component (Place.fin w) uy := by
            have huyb_eq : uyb = u_ratio * uy := (inv_mul_cancel_right uyb uy).symm
            rw [huyb_eq, map_mul, hcomp_one, one_mul]
          dsimp [u_test, CFT.Char.unitTest]
          rw [ite_eq_left hyb1, ite_eq_left hy1]
          change (((ψ.component (Place.fin w))⁻¹ uyb : _) : ℂ) =
            (((ψ.component (Place.fin w))⁻¹ uy : _) : ℂ)
          simp [CFT.Char.inv_apply, hcomp_eq]
        · have hyb_ne1 : ‖y - b‖ ≠ 1 := by
            intro hyb1
            apply hy1
            have hlt : ‖b‖ < ‖y - b‖ := by rw [hyb1]; exact hb_lt1
            have heq : y = (y - b) + b := by ring
            rw [heq, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne',
              max_eq_left hlt.le, hyb1]
          dsimp [u_test, CFT.Char.unitTest]
          rw [ite_eq_right hyb_ne1, ite_eq_right hy1]
      have hfour_tr := congrFun ((Place.fin w).fourier_translate (ψ.standard (.fin w)) b) x
      rw [htrans] at hfour_tr
      by_contra hne0
      have hpsi1 : (Place.fin w).psi (-(x * b)) = 1 := (mul_eq_left₀ hne0).mp hfour_tr.symm
      have hmul_eq : x * b = (a.val * x) * z_unit := by dsimp [b]; ring
      rw [hmul_eq, AddChar.map_neg_eq_inv, inv_eq_one] at hpsi1
      exact hz_psi hpsi1

/-- Unified finite-place local Mellin bound on `hat ψ.standard (.fin w)` at `t.re = 2`. -/
private lemma norm_localZeta_hat_fin_le (ψ : CFT.Hecke K) (w : FinPlace K)
    {t : ℂ} (ht : t.re = 2) :
    let m_w : ℝ := (Place.fin w).dx.real (closedBall 0 1)
    let f_w : ℕ := localConductorExp (fun u => (ψ u : ℂ)) w
    ‖ψ⁻¹.localZeta (.fin w) (Thesis.hat ψ.standard (.fin w)) t‖ ≤
      ((m_w ^ 3)⁻¹ * (1 - (w.asIdeal.absNorm : ℝ) ^ (-(2 : ℝ)))⁻¹) *
        ((w.asIdeal.absNorm : ℝ) ^ f_w) ^ 2 := by
  intro m_w f_w
  let r_w : ℝ := w.radius (FractionalIdeal.dual ℤ ℚ (1 : FracIdeal K))
  obtain ⟨c, hc_norm, hfour_le⟩ := norm_fourier_standard_fin_le ψ w
  have hm_sq : m_w ^ 2 = r_w⁻¹ ^ w.deg := finiteSelfDualMass_square_eq_codifferent w
  have hr_pos : 0 < r_w :=
    w.radius_pos (FractionalIdeal.dual_ne_zero ℤ ℚ (show (1 : FracIdeal K) ≠ 0 from one_ne_zero))
  have hm_pos : 0 < m_w := by
    have hsq_pos : 0 < m_w ^ 2 := by rw [hm_sq]; positivity
    exact lt_of_le_of_ne measureReal_nonneg (fun h0 => by rw [← h0] at hsq_pos; norm_num at hsq_pos)
  have hmc_c : (Place.fin w).moduleCharacter c = (m_w ^ 2)⁻¹ * (w.asIdeal.absNorm : ℝ) ^ f_w := by
    rw [Place.moduleCharacter_def, Place.deg_fin, hc_norm, mul_pow, zpow_natCast,
      ← pow_mul, mul_comm f_w w.deg, pow_mul, w.step_pow_deg]
    have hr_deg : r_w ^ w.deg = (m_w ^ 2)⁻¹ := by
      rw [hm_sq, inv_pow, inv_inv]
    rw [hr_deg]
  -- Bound the local Mellin integral by translation on `(Place.fin w).dmul`
  let hfun (y : (Place.fin w).Completionˣ) : ℝ :=
    ‖(Place.fin w).basic y.val * (1 : CFT.Hecke K).localTwist (.fin w) (2 : ℂ) y‖
  let g_dom (x : (Place.fin w).Completionˣ) : ℝ :=
    m_w * ‖(Place.fin w).basic ((c⁻¹ * x).val) *
      (1 : CFT.Hecke K).localTwist (.fin w) (2 : ℂ) x‖
  have hbasic_int : Integrable hfun (Place.fin w).dmul :=
    ((1 : CFT.Hecke K).localZeta_integrable (Place.test_basic w) (s := (2 : ℂ)) (by norm_num)).norm
  have hdom_eq : g_dom = fun x =>
      (m_w * ((Place.fin w).moduleCharacter c) ^ 2) * hfun (c⁻¹ * x) := by
    funext x
    dsimp [g_dom, hfun]
    rw [norm_mul, norm_mul, CFT.Hecke.norm_localTwist, CFT.Hecke.norm_localTwist]
    simp only [Complex.re_ofNat, Real.rpow_ofNat]
    have hx_eq : x.val = c.val * (c⁻¹ * x).val := by
      rw [← Units.val_mul, mul_inv_cancel_left]
    have hmc_mul : (Place.fin w).moduleCharacter x.val =
        (Place.fin w).moduleCharacter c.val * (Place.fin w).moduleCharacter (c⁻¹ * x).val := by
      conv_lhs => rw [hx_eq]
      exact map_mul (Place.fin w).moduleCharacter _ _
    rw [hmc_mul]
    ring
  have hdom_int : Integrable g_dom (Place.fin w).dmul := by
    rw [hdom_eq]
    exact (hbasic_int.comp_mul_left c⁻¹).const_mul _
  have hpt : ∀ x : (Place.fin w).Completionˣ,
      ‖Thesis.hat ψ.standard (.fin w) x.val * ψ⁻¹.localTwist (.fin w) t x‖ ≤ g_dom x := by
    intro x
    dsimp [g_dom, Thesis.hat]
    rw [norm_mul, norm_mul, CFT.Hecke.norm_localTwist, CFT.Hecke.norm_localTwist, ht]
    simp only [Complex.re_ofNat]
    rw [Units.val_inv_eq_inv_val, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hfour_le x.val) (Real.rpow_nonneg ((Place.fin w).moduleCharacter_pos x).le _)
  calc
    ‖ψ⁻¹.localZeta (.fin w) (Thesis.hat ψ.standard (.fin w)) t‖
      ≤ ∫ x, ‖Thesis.hat ψ.standard (.fin w) x.val * ψ⁻¹.localTwist (.fin w) t x‖
          ∂(Place.fin w).dmul := norm_integral_le_integral_norm _
    _ ≤ ∫ x, g_dom x ∂(Place.fin w).dmul :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          hdom_int (Eventually.of_forall hpt)
    _ = (m_w * ((Place.fin w).moduleCharacter c) ^ 2) *
          ∫ y, hfun y ∂(Place.fin w).dmul := by
        rw [hdom_eq, integral_const_mul, integral_mul_left_eq_self hfun c⁻¹]
    _ = (m_w * ((Place.fin w).moduleCharacter c) ^ 2) *
          (1 - (w.asIdeal.absNorm : ℝ) ^ (-(2 : ℝ)))⁻¹ := by
        dsimp [hfun]
        rw [(1 : CFT.Hecke K).integral_norm_basic w (s := (2 : ℂ)) (by norm_num)]
        norm_num
    _ = ((m_w ^ 3)⁻¹ * (1 - (w.asIdeal.absNorm : ℝ) ^ (-(2 : ℝ)))⁻¹) *
          ((w.asIdeal.absNorm : ℝ) ^ f_w) ^ 2 := by
        rw [hmc_c]
        field_simp [hm_pos.ne']

/-- Fixed exponent `4 * card(InfinitePlace K) + 1` for the vertical polynomial
growth of `poleFreeHecke ψ S` over `K`. -/
noncomputable def heckeStripDeg (K : Type*) [Field K] [NumberField K] : ℕ :=
  4 * Fintype.card (InfinitePlace K) + 1

private lemma finset_one_le_prod {α : Type*} {s : Finset α} {f : α → ℝ}
    (hf : ∀ x ∈ s, 1 ≤ f x) : 1 ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

private lemma finset_prod_le_of_support {α : Type*} [DecidableEq α]
    {T S : Finset α} {f : α → ℝ}
    (h1 : ∀ x, 1 ≤ f x) (hsupp : ∀ x, x ∉ S → f x = 1) :
    (∏ x ∈ T, f x) ≤ ∏ x ∈ S, f x := by
  have hsub1 : T ⊆ T ∪ S := Finset.subset_union_left
  have hsub2 : S ⊆ T ∪ S := Finset.subset_union_right
  have hle : (∏ x ∈ T, f x) ≤ ∏ x ∈ T ∪ S, f x := by
    rw [← Finset.prod_sdiff hsub1]
    have hpos : 0 ≤ ∏ x ∈ T, f x := Finset.prod_nonneg fun x _ => zero_le_one.trans (h1 x)
    exact le_mul_of_one_le_left hpos (finset_one_le_prod fun x _ => h1 x)
  have heq : (∏ x ∈ S, f x) = ∏ x ∈ T ∪ S, f x :=
    Finset.prod_subset hsub2 fun x _ hx => hsupp x hx
  exact hle.trans_eq heq.symm

/-- Finite-place product constant `∏ᶠ w, ((m_w ^ 3)⁻¹ * (1 - (N w)^(-2))⁻¹)`
depending only on the base field `K`. -/
private lemma exists_finPlace_hat_prod_bound :
    ∃ C_fin : ℝ, 1 ≤ C_fin ∧
      ∀ (ψ : CFT.Hecke K) (T : Finset (FinPlace K)) {t : ℂ}, t.re = 2 →
        (∏ w ∈ T, ‖ψ⁻¹.localZeta (.fin w) (Thesis.hat ψ.standard (.fin w)) t‖) ≤
          C_fin * (conductorNorm (fun u => (ψ u : ℂ))) ^ 2 := by
  let m (w : FinPlace K) : ℝ := (Place.fin w).dx.real (closedBall 0 1)
  have hm_pos (w : FinPlace K) : 0 < m w := by
    have hsq := finiteSelfDualMass_square_eq_codifferent w
    have hr : 0 < w.radius (FractionalIdeal.dual ℤ ℚ (1 : FracIdeal K)) :=
      w.radius_pos (FractionalIdeal.dual_ne_zero ℤ ℚ (show (1 : FracIdeal K) ≠ 0 from one_ne_zero))
    have hsq_pos : 0 < (m w) ^ 2 := by rw [hsq]; positivity
    exact lt_of_le_of_ne measureReal_nonneg (fun h0 => by rw [← h0] at hsq_pos; norm_num at hsq_pos)
  have hm_le1 (w : FinPlace K) : m w ≤ 1 := by
    have hsub : closedBall (0 : (Place.fin w).Completion) 1 ⊆ (Place.fin w).dualBall :=
      Place.closedBall_subset_dualBall w
    have h1_mem : (1 : (Place.fin w).Completion) ∈ (Place.fin w).dualBall :=
      hsub (by simp)
    rw [dualBall_eq_codifferent_radius w, mem_closedBall, dist_zero_right, norm_one] at h1_mem
    have hsq := finiteSelfDualMass_square_eq_codifferent w
    have hr_pos : 0 < w.radius (FractionalIdeal.dual ℤ ℚ (1 : FracIdeal K)) :=
      w.radius_pos (FractionalIdeal.dual_ne_zero ℤ ℚ (show (1 : FracIdeal K) ≠ 0 from one_ne_zero))
    have hinv_le1 : (w.radius (FractionalIdeal.dual ℤ ℚ (1 : FracIdeal K)))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ h1_mem
    have hsq_le1 : (m w) ^ 2 ≤ 1 := by
      rw [hsq]
      exact pow_le_one₀ (by positivity) hinv_le1
    nlinarith [hm_pos w]
  have hm_ge1 (w : FinPlace K) : 1 ≤ (m w ^ 3)⁻¹ :=
    one_le_inv_iff₀.mpr ⟨pow_pos (hm_pos w) 3, pow_le_one₀ (hm_pos w).le (hm_le1 w)⟩
  have hm_supp : Function.HasFiniteMulSupport (fun w : FinPlace K => (m w ^ 3)⁻¹) := by
    have he : ∀ᶠ w : FinPlace K in cofinite, (Place.fin w).dx (Place.fin w).subring = 1 :=
      Place.eventually_iff_fin.mp (Place.eventually_dx_subring (K := K))
    refine eventually_cofinite.mp (he.mono fun w hv => ?_)
    have hsub : ((Place.fin w).subring : Set (Place.fin w).Completion) = closedBall 0 1 := by
      ext x
      change x ∈ (Place.fin w).subring ↔ x ∈ closedBall 0 1
      rw [Place.mem_subring_fin, mem_closedBall, dist_zero_right]
    have hm1 : m w = 1 := by
      dsimp [m]
      rw [← hsub]
      change ((Place.fin w).dx (Place.fin w).subring).toReal = 1
      rw [hv, ENNReal.toReal_one]
    simp [hm1]
  let S_m : Finset (FinPlace K) := hm_supp.toFinset
  let M_disc : ℝ := ∏ w ∈ S_m, (m w ^ 3)⁻¹
  have hM_disc_ge1 : 1 ≤ M_disc := finset_one_le_prod fun w _ => hm_ge1 w
  let f2 (w : FinPlace K) : ℝ := (w.asIdeal.absNorm : ℝ) ^ (-(2 : ℝ))
  have hf2_sum : Summable f2 := FinPlace.summable_absNorm K (by norm_num : (1 : ℝ) < 2)
  let M_zeta : ℝ := Real.exp (2 * ∑' w : FinPlace K, f2 w)
  have hM_zeta_ge1 : 1 ≤ M_zeta := by
    dsimp [M_zeta]
    rw [Real.one_le_exp_iff]
    exact mul_nonneg zero_le_two (tsum_nonneg fun w => by dsimp [f2]; positivity)
  refine ⟨M_disc * M_zeta, one_le_mul_of_one_le_of_one_le hM_disc_ge1 hM_zeta_ge1,
    fun ψ T t ht => ?_⟩
  have hstep1 :
      (∏ w ∈ T, ‖ψ⁻¹.localZeta (.fin w) (Thesis.hat ψ.standard (.fin w)) t‖) ≤
        (∏ w ∈ T, (m w ^ 3)⁻¹) *
          (∏ w ∈ T, (1 - (w.asIdeal.absNorm : ℝ) ^ (-(2 : ℝ)))⁻¹) *
          (∏ w ∈ T, ((w.asIdeal.absNorm : ℝ) ^
            localConductorExp (fun u => (ψ u : ℂ)) w) ^ 2) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun w _ => norm_localZeta_hat_fin_le ψ w ht)
  have hdisc_le : (∏ w ∈ T, (m w ^ 3)⁻¹) ≤ M_disc :=
    finset_prod_le_of_support hm_ge1 fun w hw_not => by
      by_contra hne1
      exact hw_not (hm_supp.mem_toFinset.mpr hne1)
  have hzeta_le : (∏ w ∈ T, (1 - (w.asIdeal.absNorm : ℝ) ^ (-(2 : ℝ)))⁻¹) ≤ M_zeta := by
    have hloc (w : FinPlace K) :
        (1 - (w.asIdeal.absNorm : ℝ) ^ (-(2 : ℝ)))⁻¹ ≤ Real.exp (2 * f2 w) := by
      have hge2 : (2 : ℝ) ≤ (w.asIdeal.absNorm : ℝ) := by
        exact_mod_cast HeightOneSpectrum.one_lt_absNorm w
      have hfw : f2 w ≤ 1 / 4 := by
        dsimp [f2]
        have h1 := Real.rpow_le_rpow_of_nonpos zero_lt_two hge2 (by norm_num : -(2 : ℝ) ≤ 0)
        exact h1.trans (by norm_num)
      have hfw_nn : 0 ≤ f2 w := by dsimp [f2]; positivity
      have hpos : 0 < 1 - f2 w := by linarith
      calc
        (1 - f2 w)⁻¹ ≤ 1 + 2 * f2 w := by
          rw [inv_le_iff_one_le_mul₀ hpos]
          nlinarith [sq_nonneg (f2 w)]
        _ ≤ Real.exp (2 * f2 w) := by linarith [Real.add_one_le_exp (2 * f2 w)]
    calc
      (∏ w ∈ T, (1 - (w.asIdeal.absNorm : ℝ) ^ (-(2 : ℝ)))⁻¹)
        ≤ ∏ w ∈ T, Real.exp (2 * f2 w) :=
          Finset.prod_le_prod₀ (fun w _ => by
            have hge2 : (2 : ℝ) ≤ (w.asIdeal.absNorm : ℝ) := by
              exact_mod_cast HeightOneSpectrum.one_lt_absNorm w
            have hlt : (w.asIdeal.absNorm : ℝ) ^ (-(2 : ℝ)) < 1 :=
              Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
            positivity) (fun w _ => hloc w)
      _ = Real.exp (2 * ∑ w ∈ T, f2 w) := by rw [← Real.exp_sum, Finset.mul_sum]
      _ ≤ M_zeta := by
          dsimp [M_zeta]
          rw [Real.exp_le_exp]
          exact mul_le_mul_of_nonneg_left
            (hf2_sum.sum_le_tsum T fun w _ => by dsimp [f2]; positivity) zero_le_two
  have hcond_le :
      (∏ w ∈ T, ((w.asIdeal.absNorm : ℝ) ^
        localConductorExp (fun u => (ψ u : ℂ)) w) ^ 2) ≤
        (conductorNorm (fun u => (ψ u : ℂ))) ^ 2 := by
    rw [Finset.prod_pow]
    have hsupp := hasFiniteMulSupport_conductorFactor ψ
    let S_c : Finset (FinPlace K) := hsupp.toFinset
    have hcn_eq : conductorNorm (fun u => (ψ u : ℂ)) =
        ∏ w ∈ S_c, ((w.asIdeal.absNorm : ℝ) ^ localConductorExp (fun u => (ψ u : ℂ)) w) :=
      finprod_eq_prod_of_mulSupport_subset _ fun w hw => hsupp.mem_toFinset.mpr hw
    rw [hcn_eq]
    have hbase_le :
        (∏ w ∈ T, ((w.asIdeal.absNorm : ℝ) ^ localConductorExp (fun u => (ψ u : ℂ)) w)) ≤
          ∏ w ∈ S_c, ((w.asIdeal.absNorm : ℝ) ^ localConductorExp (fun u => (ψ u : ℂ)) w) :=
      finset_prod_le_of_support (fun w => one_le_conductorFactor _ w) fun w hw_not => by
        by_contra hne1
        exact hw_not (hsupp.mem_toFinset.mpr hne1)
    exact pow_le_pow_left₀ (Finset.prod_nonneg fun w _ => by positivity) hbase_le 2
  refine hstep1.trans ?_
  calc
    (∏ w ∈ T, (m w ^ 3)⁻¹) *
        (∏ w ∈ T, (1 - (w.asIdeal.absNorm : ℝ) ^ (-(2 : ℝ)))⁻¹) *
        (∏ w ∈ T, ((w.asIdeal.absNorm : ℝ) ^ localConductorExp (fun u => (ψ u : ℂ)) w) ^ 2)
      ≤ (M_disc * M_zeta) * (conductorNorm (fun u => (ψ u : ℂ))) ^ 2 := by
        refine mul_le_mul (mul_le_mul hdisc_le hzeta_le (Finset.prod_nonneg fun w _ => ?_)
          (by linarith)) hcond_le (Finset.prod_nonneg fun _ _ => sq_nonneg _) (by positivity)
        have hge2 : (2 : ℝ) ≤ (w.asIdeal.absNorm : ℝ) := by
          exact_mod_cast HeightOneSpectrum.one_lt_absNorm w
        have hlt : (w.asIdeal.absNorm : ℝ) ^ (-(2 : ℝ)) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
        positivity

/-- Decompose a finite set `T : Finset (Place K)` containing all infinite places
into its infinite and finite parts. -/
private lemma prod_places_eq_inf_mul_fin {M : Type*} [CommMonoid M]
    (g : Place K → M) {T : Finset (Place K)}
    (hinf : (Finset.univ.image (Place.inf (K := K))) ⊆ T) :
    ∃ T_fin : Finset (FinPlace K),
      (∏ v ∈ T, g v) = (∏ w : InfinitePlace K, g (.inf w)) * (∏ w ∈ T_fin, g (.fin w)) := by
  classical
  let T_inf : Finset (Place K) := Finset.univ.image (Place.inf (K := K))
  let T_rest : Finset (Place K) := T \ T_inf
  have hunion : T = T_inf ∪ T_rest := (Finset.union_sdiff_of_subset hinf).symm
  have hdisj : Disjoint T_inf T_rest := Finset.disjoint_sdiff
  have hprod_split : (∏ v ∈ T, g v) = (∏ v ∈ T_inf, g v) * (∏ v ∈ T_rest, g v) := by
    conv_lhs => rw [hunion]
    exact Finset.prod_union hdisj
  have hinf_eq : (∏ v ∈ T_inf, g v) = ∏ w : InfinitePlace K, g (.inf w) :=
    Finset.prod_image fun _ _ _ _ h => Place.inf.inj h
  -- Every element of `T_rest` is a finite place
  let T_fin : Finset (FinPlace K) :=
    T_rest.preimage Place.fin (fun _ _ _ _ h => Place.fin.inj h)
  have hrest_eq : T_rest = T_fin.image Place.fin := by
    ext v
    simp only [T_fin, Finset.mem_image]
    constructor
    · intro hv
      cases v with
      | inf w =>
        exfalso
        exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_image_of_mem _ (Finset.mem_univ w))
      | fin w => exact ⟨w, Finset.mem_preimage.mpr hv, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact Finset.mem_preimage.mp hw
  have hfin_eq : (∏ v ∈ T_rest, g v) = ∏ w ∈ T_fin, g (.fin w) := by
    rw [hrest_eq, Finset.prod_image fun _ _ _ _ h => Place.fin.inj h]
  refine ⟨T_fin, ?_⟩
  rw [hprod_split, hinf_eq, hfin_eq]

/-- Boundary bounds on `Z ψ.standard ψ z` at `z.re = -1` and `z.re = 4`, independent
of `z.im` and uniform in `conductorNorm ψ`. -/
private lemma exists_Z_standard_boundary_bound :
    ∃ C_Z : ℝ, 1 ≤ C_Z ∧
      ∀ (ψ : CFT.Hecke K) (z : ℂ),
        (z.re = -1 →
          ‖Z ψ.standard ψ z‖ ≤ C_Z * (conductorNorm (fun u => (ψ u : ℂ))) ^ 2) ∧
        (z.re = 4 →
          ‖Z ψ.standard ψ z‖ ≤ C_Z * (conductorNorm (fun u => (ψ u : ℂ))) ^ 2) := by
  obtain ⟨C_fin, hC_fin_ge1, hC_fin⟩ := exists_finPlace_hat_prod_bound (K := K)
  obtain ⟨B_L, hB_L_ge1, hB_L⟩ := uniformHeckeL (K := K)
  let C_Z : ℝ := max C_fin ((7 : ℝ) ^ (Fintype.card (InfinitePlace K)) * B_L)
  have hC_Z_ge1 : 1 ≤ C_Z := hC_fin_ge1.trans (le_max_left _ _)
  refine ⟨C_Z, hC_Z_ge1, fun ψ z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · -- Left boundary `z.re = -1`: `(1 - z).re = 2 > 1`
    have h1z_re : (1 - z).re = 2 := by simp [hz]; norm_num
    rw [ψ.test_standard.Z_fe ψ z]
    have hprod : Tendsto (fun T : Finset (Place K) =>
        ∏ v ∈ T, ψ⁻¹.localZeta v (Thesis.hat ψ.standard v) (1 - z))
        atTop (𝓝 (Z (Thesis.hat ψ.standard) ψ⁻¹ (1 - z))) := by
      simpa [HasProd, SummationFilter.unconditional_filter] using
        ψ.test_standard.hat.Z_hasProd ψ⁻¹ (s := 1 - z) (by linarith)
    have hlim : ‖Z (Thesis.hat ψ.standard) ψ⁻¹ (1 - z)‖ ≤
        C_fin * (conductorNorm (fun u => (ψ u : ℂ))) ^ 2 := by
      refine le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hprod) ?_
      filter_upwards [Filter.eventually_atTop.mpr
        ⟨Finset.univ.image (Place.inf (K := K)), fun T hT => hT⟩] with T hT
      dsimp only [Function.comp_apply]
      obtain ⟨T_fin, hsplit⟩ := prod_places_eq_inf_mul_fin
        (fun v => ψ⁻¹.localZeta v (Thesis.hat ψ.standard v) (1 - z)) hT
      rw [hsplit, norm_mul, norm_prod, norm_prod]
      have hinf1 :
          (∏ w : InfinitePlace K,
            ‖ψ⁻¹.localZeta (.inf w) (Thesis.hat ψ.standard (.inf w)) (1 - z)‖) ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
          (fun w _ => norm_localZeta_hat_inf_le_one ψ w h1z_re)
      have hfin_le := hC_fin ψ T_fin h1z_re
      calc
        (∏ w : InfinitePlace K,
            ‖ψ⁻¹.localZeta (.inf w) (Thesis.hat ψ.standard (.inf w)) (1 - z)‖) *
          (∏ w ∈ T_fin,
            ‖ψ⁻¹.localZeta (.fin w) (Thesis.hat ψ.standard (.fin w)) (1 - z)‖)
          ≤ 1 * (C_fin * (conductorNorm (fun u => (ψ u : ℂ))) ^ 2) :=
            mul_le_mul hinf1 hfin_le (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
        _ = C_fin * (conductorNorm (fun u => (ψ u : ℂ))) ^ 2 := one_mul _
    exact hlim.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · -- Right boundary `z.re = 4`: `Z ψ.standard ψ z = (ψ.invArch z)⁻¹ * ψ.L ∅ z`
    have hinv_ne : ψ.invArch z ≠ 0 := ψ.invArch_ne (by linarith)
    have hL_eq := ψ.L_eq_arch_mul_Z hinv_ne
    have hZ_eq : Z ψ.standard ψ z = (ψ.invArch z)⁻¹ * ψ.L ∅ z := by
      rw [hL_eq, inv_mul_cancel_left₀ hinv_ne]
    rw [hZ_eq, norm_mul]
    have harch_le : ‖(ψ.invArch z)⁻¹‖ ≤ (7 : ℝ) ^ (Fintype.card (InfinitePlace K)) := by
      rw [CFT.Hecke.invArch, Finset.prod_inv_distrib, inv_inv, norm_prod]
      calc
        (∏ w : InfinitePlace K, ‖ψ.gammaFactor w z‖)
          ≤ ∏ _w : InfinitePlace K, (7 : ℝ) := by
            refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => ?_
            rw [CFT.Hecke.gammaFactor]
            split_ifs with hw
            · rw [Complex.Gammaℝ_def, norm_mul]
              have hre_pos : 0 < ((z + (ψ.parityBit w : ℂ)) / 2).re := by
                rcases ψ.parityBit_small w with hp0 | hp1
                · simp [hp0, hz]
                · simp [hp1, hz]; norm_num
              have hpi : ‖(Real.pi : ℂ) ^ (-(z + (ψ.parityBit w : ℂ)) / 2)‖ ≤ 1 := by
                rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
                have hre_neg : (-(z + (ψ.parityBit w : ℂ)) / 2).re ≤ 0 := by
                  rcases ψ.parityBit_small w with hp0 | hp1
                  · simp [hp0, hz]; norm_num
                  · simp [hp1, hz]; norm_num
                exact Real.rpow_le_one_of_one_le_of_nonpos
                  (by linarith [Real.pi_gt_three]) hre_neg
              have hgam : ‖Complex.Gamma ((z + (ψ.parityBit w : ℂ)) / 2)‖ ≤ 7 := by
                refine (norm_complex_gamma_le_real hre_pos).trans ?_
                rcases ψ.parityBit_small w with hp0 | hp1
                · have hre : ((z + (ψ.parityBit w : ℂ)) / 2).re = 2 := by simp [hp0, hz]; norm_num
                  rw [hre, Real.Gamma_two]
                  norm_num
                · have hre : ((z + (ψ.parityBit w : ℂ)) / 2).re = 5 / 2 := by
                    simp [hp1, hz]; norm_num
                  rw [hre, show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num,
                    Real.Gamma_add_one (by norm_num),
                    show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
                    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
                  have hsqrt : Real.sqrt Real.pi ≤ 2 := by
                    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
                    exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
                  linarith
              nlinarith [norm_nonneg ((Real.pi : ℂ) ^ (-(z + (ψ.parityBit w : ℂ)) / 2)),
                norm_nonneg (Complex.Gamma ((z + (ψ.parityBit w : ℂ)) / 2))]
            · rw [Complex.Gammaℂ_def, norm_mul, norm_mul, norm_mul]
              have h2pi_pos : 0 < 2 * Real.pi := by positivity
              have h2pi : ‖((2 : ℂ) * Real.pi) ^ (-z)‖ ≤ 1 := by
                rw [show (2 : ℂ) * Real.pi = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
                  Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos, Complex.neg_re, hz]
                exact Real.rpow_le_one_of_one_le_of_nonpos
                  (by linarith [Real.pi_gt_three]) (by norm_num)
              have hgam : ‖Complex.Gamma z‖ ≤ 6 := by
                refine (norm_complex_gamma_le_real (by linarith)).trans ?_
                rw [hz, show (4 : ℝ) = (3 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
                norm_num
              -- Wait: check `Real.pi * 2 * (2 * Real.pi)^(-4) * 6 ≤ 7`:
              have h2pi_exact : ‖((2 : ℂ) * Real.pi) ^ (-z)‖ = (2 * Real.pi) ^ (-4 : ℝ) := by
                rw [show (2 : ℂ) * Real.pi = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
                  Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos, Complex.neg_re, hz]
              rw [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
                Complex.norm_ofNat, h2pi_exact]
              have hfac : Real.pi * (2 * (2 * Real.pi) ^ (-4 : ℝ)) ≤ 1 := by
                have h4 : (2 * Real.pi) ^ (-4 : ℝ) ≤ (2 * Real.pi) ^ (-1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by norm_num)
                rw [Real.rpow_neg_one] at h4
                have hcancel : Real.pi * (2 * (2 * Real.pi)⁻¹) = 1 := by
                  field_simp [Real.pi_ne_zero]
                nlinarith [Real.pi_pos]
              calc
                Real.pi * (2 * (2 * Real.pi) ^ (-4 : ℝ) * ‖Complex.Gamma z‖)
                  = (Real.pi * (2 * (2 * Real.pi) ^ (-4 : ℝ))) * ‖Complex.Gamma z‖ := by ring
                _ ≤ 1 * 6 := mul_le_mul hfac hgam (norm_nonneg _) zero_le_one
                _ ≤ 7 := by norm_num
        _ = (7 : ℝ) ^ (Fintype.card (InfinitePlace K)) := by simp
    have hL_le : ‖ψ.L ∅ z‖ ≤ B_L := (hB_L ψ ∅ z (by linarith)).1
    have hcn_ge1 : 1 ≤ (conductorNorm (fun u => (ψ u : ℂ))) ^ 2 :=
      one_le_pow₀ (one_le_conductorNorm_hecke ψ)
    calc
      ‖(ψ.invArch z)⁻¹‖ * ‖ψ.L ∅ z‖
        ≤ (7 : ℝ) ^ (Fintype.card (InfinitePlace K)) * B_L :=
          mul_le_mul harch_le hL_le (norm_nonneg _) (by positivity)
      _ ≤ C_Z := le_max_right _ _
      _ ≤ C_Z * (conductorNorm (fun u => (ψ u : ℂ))) ^ 2 :=
          le_mul_of_one_le_right (by linarith) hcn_ge1

/-- Hadamard three-lines bound on `Tate.zeta (Tate.centered (thetaStar ψ.standard) a) ψ`
across `-1 ≤ s.re ≤ 4` for all `a : Idele K` with `1 < moduleCharacter a ≤ exp 3`. -/
private lemma exists_centered_zeta_strip_bound :
    ∃ C_num : ℝ, 1 ≤ C_num ∧
      ∀ (ψ : CFT.Hecke K) {a : Idele K},
        1 < Idele.moduleCharacter a → Idele.moduleCharacter a ≤ Real.exp 3 →
        ∀ {s : ℂ}, -1 ≤ s.re → s.re ≤ 4 →
          ‖Tate.zeta (Tate.centered (thetaStar ψ.standard) a) ψ s‖ ≤
            C_num * (conductorNorm (fun u => (ψ u : ℂ))) ^ 2 := by
  obtain ⟨C_Z, hC_Z_ge1, hC_Z⟩ := exists_Z_standard_boundary_bound (K := K)
  let C_den : ℝ := (1 + Real.exp 3) * (1 + (Real.exp 3) ^ 2)
  have hC_den_ge1 : 1 ≤ C_den := by
    dsimp [C_den]
    have : 1 ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
    nlinarith
  refine ⟨C_den * C_Z, one_le_mul_of_one_le_of_one_le hC_den_ge1 hC_Z_ge1,
    fun ψ a ha_gt1 ha_le s hs_lo hs_hi => ?_⟩
  let std := ψ.standard
  let zp := ψ.test_standard.zetaPair
  let num : ℂ → ℂ := Tate.zeta (Tate.centered (thetaStar std) a) ψ
  have ha_ne1 : Idele.moduleCharacter a ≠ 1 := ha_gt1.ne'
  have hnum_diff : Differentiable ℂ num := fun z => (zp.center_analytic ψ a z).differentiableAt
  have hnum_eq : ∀ z : ℂ, z.re ≠ 0 → z.re ≠ 1 →
      num z = Tate.denom ψ a z * Z std ψ z := by
    intro z hz0 hz1
    have hz_ne : ψ = 1 → z ≠ 0 ∧ z ≠ 1 := fun _ =>
      ⟨fun h => hz0 (by simp [h]), fun h => hz1 (by simp [h])⟩
    have hden_ne : Tate.denom ψ a z ≠ 0 :=
      mul_ne_zero (Tate.delta_ne ψ ha_ne1 hz0)
        (Tate.delta_ne ψ ha_ne1 (by simp; intro h; exact hz1 (by linarith)))
    have hraw_eq := zp.completed_eq_raw ψ ha_ne1 z
    have hZ_an : AnalyticAt ℂ (Z std ψ) z := ψ.test_standard.Z_analytic ψ z hz_ne
    have hraw_an : AnalyticAt ℂ (Tate.raw (thetaStar std) ψ a) z :=
      (zp.center_analytic ψ a z).div (Tate.denom_analytic ψ a z) hden_ne
    have heval : Z std ψ z = Tate.raw (thetaStar std) ψ a z :=
      mero_eval hZ_an.meromorphicNFAt hraw_an.meromorphicNFAt hraw_eq
    rw [heval, Tate.raw, Pi.div_apply]
    change num z = Tate.denom ψ a z * (num z / Tate.denom ψ a z)
    rw [mul_div_cancel₀ _ hden_ne]
  have hden_bound : ∀ z : ℂ, -1 ≤ z.re →
      ‖Tate.denom ψ a z‖ ≤ C_den := by
    intro z hz_re
    rw [Tate.denom, norm_mul]
    have hdelta : ∀ w : ℂ,
        ‖Tate.delta ψ a w‖ ≤ 1 + (Idele.moduleCharacter a) ^ (-w.re) := by
      intro w
      rw [Tate.delta]
      calc
        ‖(1 : ℂ) - ψ.zetaTwist w a⁻¹‖
          ≤ ‖(1 : ℂ)‖ + ‖ψ.zetaTwist w a⁻¹‖ := norm_sub_le _ _
        _ = 1 + (Idele.moduleCharacter a⁻¹) ^ w.re := by rw [norm_one, CFT.Hecke.norm_zetaTwist]
        _ = 1 + (Idele.moduleCharacter a) ^ (-w.re) := by
            rw [map_inv, Real.inv_rpow (Idele.moduleCharacter_pos a).le,
              Real.rpow_neg (Idele.moduleCharacter_pos a).le]
    have h1 : (Idele.moduleCharacter a) ^ (-z.re) ≤ Real.exp 3 := by
      refine (Real.rpow_le_rpow_of_exponent_le ha_gt1.le (by linarith : -z.re ≤ 1)).trans ?_
      simpa using ha_le
    have h2 : (Idele.moduleCharacter a) ^ (-(z - 1).re) ≤ (Real.exp 3) ^ 2 := by
      have hexp : -(z - 1).re ≤ 2 := by simp; linarith
      refine (Real.rpow_le_rpow_of_exponent_le ha_gt1.le hexp).trans ?_
      rw [Real.rpow_ofNat]
      exact pow_le_pow_left₀ (Idele.moduleCharacter_pos a).le ha_le 2
    exact mul_le_mul ((hdelta z).trans (by linarith)) ((hdelta (z - 1)).trans (by linarith))
      (norm_nonneg _) (by positivity)
  have hbdd :
      BddAbove ((norm ∘ num) '' Complex.HadamardThreeLines.verticalClosedStrip (-1) 4) := by
    let fc := Tate.centered (thetaStar std) a
    obtain ⟨_, _, hp⟩ := zp.pair
    have hpc := hp.centered a
    have hregL := zp.left.centered a
    have hregR := zp.right.centered a⁻¹
    have hint4 : Integrable (Tate.twist fc ψ (4 : ℂ)) (Idele.classSlice K) :=
      hpc.center_integrable ψ hregL hregR 4
    have hintm4 : Integrable (Tate.twist fc ψ (-4 : ℂ)) (Idele.classSlice K) :=
      hpc.center_integrable ψ hregL hregR (-4)
    refine ⟨∫ t, (‖Tate.twist fc ψ (4 : ℂ) t‖ + ‖Tate.twist fc ψ (-4 : ℂ) t‖)
      ∂(Idele.classSlice K), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hz1, hz2⟩ := hz
    dsimp only [Function.comp_apply, num, Tate.zeta]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (hint4.norm.add hintm4.norm) (Eventually.of_forall fun t => ?_)
    simp only [Tate.twist, norm_mul, CFT.Hecke.norm_zetaTwist, Complex.neg_re]
    change ‖fc t‖ * (Idele.moduleCharacter t) ^ z.re ≤
      ‖fc t‖ * (Idele.moduleCharacter t) ^ (4 : ℝ) +
        ‖fc t‖ * (Idele.moduleCharacter t) ^ (-(4 : ℝ))
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have ht_pos := Idele.moduleCharacter_pos t
    rcases le_total 1 (Idele.moduleCharacter t) with ht | ht
    · exact le_add_of_le_of_nonneg
        (Real.rpow_le_rpow_of_exponent_le ht (by simpa using hz2)) (by positivity)
    · exact le_add_of_nonneg_of_le (by positivity)
        (Real.rpow_le_rpow_of_exponent_ge ht_pos ht (by linarith [show -1 ≤ z.re from hz1]))
  let M : ℝ := (C_den * C_Z) * (conductorNorm (fun u => (ψ u : ℂ))) ^ 2
  have hM_pos : 0 < M := by
    dsimp [M]
    have hcn := conductorNorm_pos_hecke ψ
    positivity
  have hleft : ∀ z ∈ Complex.re ⁻¹' {(-1 : ℝ)}, ‖num z‖ ≤ M := by
    intro z hz
    change z.re = -1 at hz
    rw [hnum_eq z (by linarith) (by linarith), norm_mul]
    calc
      ‖Tate.denom ψ a z‖ * ‖Z std ψ z‖
        ≤ C_den * (C_Z * (conductorNorm (fun u => (ψ u : ℂ))) ^ 2) :=
          mul_le_mul (hden_bound z (by linarith)) ((hC_Z ψ z).1 hz) (norm_nonneg _) (by positivity)
      _ = M := by dsimp [M]; ring
  have hright : ∀ z ∈ Complex.re ⁻¹' {(4 : ℝ)}, ‖num z‖ ≤ M := by
    intro z hz
    change z.re = 4 at hz
    rw [hnum_eq z (by linarith) (by linarith), norm_mul]
    calc
      ‖Tate.denom ψ a z‖ * ‖Z std ψ z‖
        ≤ C_den * (C_Z * (conductorNorm (fun u => (ψ u : ℂ))) ^ 2) :=
          mul_le_mul (hden_bound z (by linarith)) ((hC_Z ψ z).2 hz) (norm_nonneg _) (by positivity)
      _ = M := by dsimp [M]; ring
  have hhad := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f := num) (z := s) (a := M) (b := M) (l := -1) (u := 4)
    (by norm_num) ⟨hs_lo, hs_hi⟩ hnum_diff.diffContOnCl hbdd hleft hright
  have hinterp : M ^ (1 - (s.re - -1) / (4 - -1)) * M ^ ((s.re - -1) / (4 - -1)) = M := by
    rw [← Real.rpow_add hM_pos]
    ring_nf
    exact Real.rpow_one M
  exact hhad.trans_eq hinterp

/-- `ψ.invArch s ≠ 0` whenever `s.im ≠ 0`. -/
private lemma invArch_ne_of_im_ne_zero (ψ : CFT.Hecke K) {s : ℂ} (hsim : s.im ≠ 0) :
    ψ.invArch s ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun w _ => inv_ne_zero ?_
  have hgam_ne (k : ℕ) : Complex.Gammaℝ (s + (k : ℂ)) ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h0
    have him := congrArg Complex.im hn
    simp at him
    exact hsim him
  rw [CFT.Hecke.gammaFactor]
  split_ifs
  · exact hgam_ne (ψ.parityBit w)
  · rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
    have h0 : Complex.Gammaℝ s ≠ 0 := by simpa using hgam_ne 0
    have h1 : Complex.Gammaℝ (s + 1) ≠ 0 := by simpa using hgam_ne 1
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (mul_ne_zero h0 h1)

/-- Qualitative order-2 exponential majorant on `poleFreeHeckeEmpty ψ` across `-1 ≤ s.re ≤ 4`. -/
private lemma poleFreeHeckeEmpty_finiteOrder_strip (ψ : CFT.Hecke K) :
    ∃ (b : ℝ) (l : ℕ), 0 < b ∧
      ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 4 →
        ‖poleFreeHeckeEmpty ψ s‖ ≤ Real.exp (b * (1 + ‖s‖) ^ l) := by
  obtain ⟨C_num, hC_num_ge1, hC_num⟩ := exists_centered_zeta_strip_bound (K := K)
  obtain ⟨b0, hb0_pos, hb0⟩ := inv_realGamma_entire_order (0 : ℂ)
  obtain ⟨b1, hb1_pos, hb1⟩ := inv_realGamma_entire_order (1 : ℂ)
  let b_arch : ℝ := (Fintype.card (InfinitePlace K) : ℝ) * (b0 + b1) + 1
  have hb_arch_pos : 0 < b_arch := by dsimp [b_arch]; positivity
  -- Compact box `[-1, 4] × [-2π, 2π]`
  let K_box : Set ℂ := Icc (-1 : ℝ) 4 ×ℂ Icc (-(2 * Real.pi)) (2 * Real.pi)
  have hK_compact : IsCompact K_box := isCompact_Icc.reProdIm isCompact_Icc
  have hdiff_pf : Differentiable ℂ (poleFreeHeckeEmpty ψ) :=
    fun w => (analyticAt_poleFreeHeckeEmpty ψ w).differentiableAt
  have hcont : Continuous (poleFreeHeckeEmpty ψ) := hdiff_pf.continuous
  obtain ⟨M_box, hM_box⟩ := hK_compact.exists_bound_of_continuousOn hcont.continuousOn
  let M_hi : ℝ := max 1 (max M_box (C_num * (conductorNorm (fun u => (ψ u : ℂ))) ^ 2))
  have hM_hi_ge1 : 1 ≤ M_hi := le_max_left _ _
  let b : ℝ := Real.log M_hi + b_arch + 2
  have hb_pos : 0 < b := by
    dsimp [b]
    have : 0 ≤ Real.log M_hi := Real.log_nonneg hM_hi_ge1
    linarith
  refine ⟨b, 2, hb_pos, fun s hs_lo hs_hi => ?_⟩
  have h1s_ge1 : 1 ≤ (1 + ‖s‖) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg s])
  by_cases him : |s.im| ≤ 2 * Real.pi
  · have hmem : s ∈ K_box := Complex.mem_reProdIm.mpr ⟨⟨hs_lo, hs_hi⟩, abs_le.mp him⟩
    have hle : ‖poleFreeHeckeEmpty ψ s‖ ≤ M_hi :=
      (hM_box s hmem).trans ((le_max_left _ _).trans (le_max_right _ _))
    calc
      ‖poleFreeHeckeEmpty ψ s‖ ≤ M_hi := hle
      _ = Real.exp (Real.log M_hi) := (Real.exp_log (zero_lt_one.trans_le hM_hi_ge1)).symm
      _ ≤ Real.exp (b * (1 + ‖s‖) ^ 2) := by
          rw [Real.exp_le_exp]
          have hlog_nn : 0 ≤ Real.log M_hi := Real.log_nonneg hM_hi_ge1
          dsimp [b]
          nlinarith
  · push Not at him
    have hsim_ne : s.im ≠ 0 := fun h0 => by simp [h0] at him; linarith [Real.pi_pos]
    have hs_ne1 : s ≠ 1 := fun h1 => hsim_ne (by simp [h1])
    have hs_ne0 : s ≠ 0 := fun h0 => hsim_ne (by simp [h0])
    have hinv_ne : ψ.invArch s ≠ 0 := invArch_ne_of_im_ne_zero ψ hsim_ne
    -- Choose `x ∈ [1, 3]` with `x * |s.im| = (2n + 1) * π`
    let y : ℝ := s.im
    have hy_pos : 0 < |y| := (by positivity : 0 < 2 * Real.pi).trans him
    let m : ℕ := ⌊|y| / (2 * Real.pi)⌋₊
    have hm_le : 2 * Real.pi * (m : ℝ) ≤ |y| := by
      have := Nat.floor_le (div_nonneg (abs_nonneg y) (by positivity : 0 ≤ 2 * Real.pi))
      exact (le_div_iff₀' (by positivity : 0 < 2 * Real.pi)).mp this
    have hm_gt : |y| < 2 * Real.pi * ((m : ℝ) + 1) := by
      have := Nat.lt_floor_add_one (|y| / (2 * Real.pi))
      exact (div_lt_iff₀' (by positivity : 0 < 2 * Real.pi)).mp this
    let n : ℕ := if |y| ≤ (2 * (m : ℝ) + 1) * Real.pi then m else m + 1
    let x : ℝ := (2 * (n : ℝ) + 1) * Real.pi / |y|
    have hx_bounds : 1 ≤ x ∧ x ≤ 3 := by
      dsimp [x, n]
      split_ifs with hmid
      · constructor
        · rw [le_div_iff₀ hy_pos]; linarith
        · rw [div_le_iff₀ hy_pos]
          have hm_pos : 1 ≤ m := by
            by_contra hm0
            have hm_eq0 : m = 0 := by omega
            rw [hm_eq0] at hm_gt
            simp at hm_gt
            linarith
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
          nlinarith [Real.pi_pos]
      · push Not at hmid
        push_cast
        constructor
        · rw [le_div_iff₀ hy_pos]; linarith [Real.pi_pos]
        · rw [div_le_iff₀ hy_pos]
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith [Real.pi_pos]
    have hx_mul : x * |y| = (2 * (n : ℝ) + 1) * Real.pi := div_mul_cancel₀ _ hy_pos.ne'
    obtain ⟨a, hmc, hone⟩ := Tate.exists_exp ψ x
    have ha_gt1 : 1 < Idele.moduleCharacter a := by
      rw [hmc, Real.one_lt_exp_iff]; linarith [hx_bounds.1]
    have ha_le : Idele.moduleCharacter a ≤ Real.exp 3 := by
      rw [hmc, Real.exp_le_exp]; exact hx_bounds.2
    have htwist_exp : ∀ w : ℂ, ψ.zetaTwist w a⁻¹ = Complex.exp (-(x : ℂ) * w) := by
      intro w
      rw [CFT.Hecke.zetaTwist_apply, map_inv, hone, inv_one]
      change (1 : ℂ) * (Idele.moduleCharacter a⁻¹ : ℂ) ^ w = _
      rw [one_mul, map_inv, hmc, ← Real.exp_neg,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos (-x)).ne'),
        ← Complex.ofReal_log (Real.exp_pos (-x)).le, Real.log_exp]
      push_cast
      ring
    have hdelta_ge1 : ∀ w : ℂ, w.im = y → 1 ≤ ‖(1 : ℂ) - Complex.exp (-(x : ℂ) * w)‖ := by
      intro w hw_im
      let z : ℂ := -(x : ℂ) * w
      have hz_decomp : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
      have hzim : z.im = -x * y := by dsimp [z]; simp [hw_im]
      have hexp_im : Complex.exp ((z.im : ℂ) * Complex.I) = -1 := by
        have hodd : Complex.exp (((2 * (n : ℂ) + 1) * (Real.pi : ℂ)) * Complex.I) = -1 := by
          have hsplit : ((2 * (n : ℂ) + 1) * (Real.pi : ℂ)) * Complex.I =
              (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) + (Real.pi : ℂ) * Complex.I := by ring
          rw [hsplit, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I,
            one_pow, one_mul, Complex.exp_pi_mul_I]
        rcases le_or_gt 0 y with hy_nn | hy_neg
        · have hy_abs : |y| = y := abs_of_nonneg hy_nn
          have heq : (z.im : ℂ) * Complex.I =
              -(((2 * (n : ℂ) + 1) * (Real.pi : ℂ)) * Complex.I) := by
            rw [hzim, ← hy_abs]
            have : (-x * |y| : ℝ) = -((2 * (n : ℝ) + 1) * Real.pi) := by linarith [hx_mul]
            rw [this]; push_cast; ring
          rw [heq, Complex.exp_neg, hodd, inv_neg, inv_one]
        · have hy_abs : |y| = -y := abs_of_neg hy_neg
          have heq : (z.im : ℂ) * Complex.I =
              ((2 * (n : ℂ) + 1) * (Real.pi : ℂ)) * Complex.I := by
            have : -x * y = x * |y| := by rw [hy_abs]; ring
            rw [hzim, this, hx_mul]; push_cast; ring
          rw [heq, hodd]
      have hexp_z : Complex.exp z = -(Real.exp z.re : ℂ) := by
        conv_lhs => rw [hz_decomp]
        rw [Complex.exp_add, hexp_im, Complex.ofReal_exp, mul_neg, mul_one]
      change 1 ≤ ‖(1 : ℂ) - Complex.exp z‖
      rw [hexp_z, sub_neg_eq_add, show (1 : ℂ) + (Real.exp z.re : ℂ) =
        ((1 + Real.exp z.re : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith [Real.exp_pos z.re]
    have hden_ge1 : 1 ≤ ‖Tate.denom ψ a s‖ := by
      rw [Tate.denom, Tate.delta, Tate.delta, htwist_exp s, htwist_exp (s - 1), norm_mul]
      have h1 := hdelta_ge1 s rfl
      have h2 := hdelta_ge1 (s - 1) (by simp [y])
      nlinarith
    have hden_ne : Tate.denom ψ a s ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hden_ge1)
    let zp := ψ.test_standard.zetaPair
    have hZ_an : AnalyticAt ℂ (Z ψ.standard ψ) s :=
      ψ.test_standard.Z_analytic ψ s (fun _ => ⟨hs_ne0, hs_ne1⟩)
    have hraw_an : AnalyticAt ℂ (Tate.raw (thetaStar ψ.standard) ψ a) s :=
      (zp.center_analytic ψ a s).div (Tate.denom_analytic ψ a s) hden_ne
    have hZ_eq : Z ψ.standard ψ s =
        Tate.zeta (Tate.centered (thetaStar ψ.standard) a) ψ s / Tate.denom ψ a s :=
      mero_eval hZ_an.meromorphicNFAt hraw_an.meromorphicNFAt
        (zp.completed_eq_raw ψ ha_gt1.ne' s)
    have hZ_le : ‖Z ψ.standard ψ s‖ ≤ M_hi := by
      rw [hZ_eq, norm_div]
      calc
        ‖Tate.zeta (Tate.centered (thetaStar ψ.standard) a) ψ s‖ / ‖Tate.denom ψ a s‖
          ≤ ‖Tate.zeta (Tate.centered (thetaStar ψ.standard) a) ψ s‖ / 1 :=
            div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hden_ge1
        _ ≤ C_num * (conductorNorm (fun u => (ψ u : ℂ))) ^ 2 := by
            rw [div_one]; exact hC_num ψ ha_gt1 ha_le hs_lo hs_hi
        _ ≤ M_hi := (le_max_right _ _).trans (le_max_right _ _)
    -- Bound `‖ψ.invArch s‖` via `inv_realGamma_entire_order`
    have harch_le : ‖ψ.invArch s‖ ≤ Real.exp (b_arch * (1 + ‖s‖) ^ 2) := by
      rw [CFT.Hecke.invArch, norm_prod]
      calc
        (∏ w : InfinitePlace K, ‖(ψ.gammaFactor w s)⁻¹‖)
          ≤ ∏ _w : InfinitePlace K, Real.exp ((b0 + b1) * (1 + ‖s‖) ^ 2) := by
            refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => ?_
            rw [CFT.Hecke.gammaFactor]
            split_ifs
            · rcases ψ.parityBit_small w with hp0 | hp1
              · rw [hp0, Nat.cast_zero]
                exact (hb0 s).trans (Real.exp_le_exp.mpr (by nlinarith [norm_nonneg s]))
              · rw [hp1, Nat.cast_one]
                exact (hb1 s).trans (Real.exp_le_exp.mpr (by nlinarith [norm_nonneg s]))
            · rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_inv, mul_inv, norm_mul, norm_mul]
              have hpi_inv : ‖((Real.pi : ℂ))⁻¹‖ ≤ 1 := by
                rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
                exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
              have h0' : ‖(Complex.Gammaℝ s)⁻¹‖ ≤ Real.exp (b0 * (1 + ‖s‖) ^ 2) := by
                simpa using hb0 s
              have h1' : ‖(Complex.Gammaℝ (s + 1))⁻¹‖ ≤ Real.exp (b1 * (1 + ‖s‖) ^ 2) := by
                simpa using hb1 s
              calc
                ‖((Real.pi : ℂ))⁻¹‖ * (‖(Complex.Gammaℝ s)⁻¹‖ * ‖(Complex.Gammaℝ (s + 1))⁻¹‖)
                  ≤ ‖(Complex.Gammaℝ s)⁻¹‖ * ‖(Complex.Gammaℝ (s + 1))⁻¹‖ :=
                    mul_le_of_le_one_left (by positivity) hpi_inv
                _ ≤ Real.exp (b0 * (1 + ‖s‖) ^ 2) * Real.exp (b1 * (1 + ‖s‖) ^ 2) :=
                    mul_le_mul h0' h1' (norm_nonneg _) (Real.exp_pos _).le
                _ = Real.exp ((b0 + b1) * (1 + ‖s‖) ^ 2) := by rw [← Real.exp_add]; ring_nf
        _ = Real.exp ((Fintype.card (InfinitePlace K) : ℝ) * ((b0 + b1) * (1 + ‖s‖) ^ 2)) := by
            rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
        _ ≤ Real.exp (b_arch * (1 + ‖s‖) ^ 2) := by
            rw [Real.exp_le_exp]
            dsimp [b_arch]
            nlinarith [h1s_ge1]
    have hfac_le : ‖if ψ = 1 then s - 1 else (1 : ℂ)‖ ≤ Real.exp ((1 + ‖s‖) ^ 2) := by
      have hlin : ‖if ψ = 1 then s - 1 else (1 : ℂ)‖ ≤ 1 + ‖s‖ := by
        split_ifs
        · calc ‖s - 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = 1 + ‖s‖ := by rw [norm_one]; ring
        · rw [norm_one]; linarith [norm_nonneg s]
      refine hlin.trans ?_
      have hsq : 1 + ‖s‖ ≤ (1 + ‖s‖) ^ 2 := by nlinarith [norm_nonneg s]
      exact hsq.trans (by linarith [Real.add_one_le_exp ((1 + ‖s‖) ^ 2)])
    rw [poleFreeHeckeEmpty_eq ψ (fun _ => hs_ne1), ψ.L_eq_arch_mul_Z hinv_ne,
      norm_mul, norm_mul]
    calc
      ‖if ψ = 1 then s - 1 else (1 : ℂ)‖ * (‖ψ.invArch s‖ * ‖Z ψ.standard ψ s‖)
        ≤ Real.exp ((1 + ‖s‖) ^ 2) *
            (Real.exp (b_arch * (1 + ‖s‖) ^ 2) * Real.exp (Real.log M_hi)) := by
          rw [Real.exp_log (zero_lt_one.trans_le hM_hi_ge1)]
          exact mul_le_mul hfac_le
            (mul_le_mul harch_le hZ_le (norm_nonneg _) (Real.exp_pos _).le)
            (by positivity) (Real.exp_pos _).le
      _ = Real.exp ((1 + ‖s‖) ^ 2 + b_arch * (1 + ‖s‖) ^ 2 + Real.log M_hi) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (b * (1 + ‖s‖) ^ 2) := by
          rw [Real.exp_le_exp]
          have hlog_nn : 0 ≤ Real.log M_hi := Real.log_nonneg hM_hi_ge1
          dsimp [b]
          nlinarith [h1s_ge1]

/-- **Conductor-uniform vertical-strip polynomial bound on `poleFreeHecke ψ ∅`**:
For every number field `K`, there exists `C_strip ≥ 1` such that for every
`ψ : CFT.Hecke K` and every `s : ℂ` with `-1 ≤ s.re ≤ 4`,
`‖poleFreeHecke ψ ∅ s‖ ≤ C_strip * (conductorNorm ψ)^2 * (1 + |s.im|)^(heckeStripDeg K)`. -/
theorem norm_poleFreeHecke_empty_strip :
    ∃ C_strip : ℝ, 1 ≤ C_strip ∧
      ∀ (ψ : CFT.Hecke K) (s : ℂ), -1 ≤ s.re → s.re ≤ 4 →
        ‖poleFreeHecke ψ ∅ s‖ ≤
          C_strip * (conductorNorm (fun u => (ψ u : ℂ))) ^ 2 *
            (1 + |s.im|) ^ (heckeStripDeg K) := by
  obtain ⟨C_arch, hC_arch_ge1, hC_arch⟩ :=
    realGamma_reflection_unbounded (δ_arch := 1 / 2) (by norm_num) le_rfl
  obtain ⟨C_fin, hC_fin_ge1, hC_fin⟩ := exists_finPlace_hat_prod_bound (K := K)
  obtain ⟨B_L, hB_L_ge1, hB_L⟩ := uniformHeckeL (K := K)
  let m_deg : ℕ := heckeStripDeg K
  let C_inf : ℝ := ((4 * C_arch) ^ 2) ^ (Fintype.card (InfinitePlace K))
  have hC_inf_ge1 : 1 ≤ C_inf := by
    dsimp [C_inf]
    exact one_le_pow₀ (one_le_pow₀ (by linarith))
  let C_edge : ℝ := 4 * max (C_inf * C_fin) B_L
  have hC_edge_ge1 : 1 ≤ C_edge := by
    dsimp [C_edge]
    have : 1 ≤ max (C_inf * C_fin) B_L := hB_L_ge1.trans (le_max_right _ _)
    linarith
  refine ⟨C_edge * 12 ^ m_deg,
    one_le_mul_of_one_le_of_one_le hC_edge_ge1 (one_le_pow₀ (by norm_num)),
    fun ψ s hs_lo hs_hi => ?_⟩
  rw [poleFreeHecke_empty]
  have hdiff : Differentiable ℂ (poleFreeHeckeEmpty ψ) :=
    fun w => (analyticAt_poleFreeHeckeEmpty ψ w).differentiableAt
  let B_ψ : ℝ := C_edge * (conductorNorm (fun u => (ψ u : ℂ))) ^ 2
  have hcn_ge1 : 1 ≤ (conductorNorm (fun u => (ψ u : ℂ))) ^ 2 :=
    one_le_pow₀ (one_le_conductorNorm_hecke ψ)
  have hB_ψ_nn : 0 ≤ B_ψ := by dsimp [B_ψ]; positivity
  -- Verify the edge bound at `z.re = -1` and `z.re = 4`
  have hedge : ∀ z : ℂ, z.re = -1 ∨ z.re = 4 →
      ‖poleFreeHeckeEmpty ψ z‖ ≤ B_ψ * (1 + |z.im|) ^ m_deg := by
    intro z hz_or
    rcases hz_or with hz | hz
    · -- Left edge `z.re = -1`
      have hz_ne1 : z ≠ 1 := fun h1 => by rw [h1] at hz; norm_num at hz
      have hz_ne0 : z ≠ 0 := fun h0 => by rw [h0] at hz; norm_num at hz
      rw [poleFreeHeckeEmpty_eq ψ (fun _ => hz_ne1)]
      by_cases harch0 : ψ.invArch z = 0
      · -- Trivial zero of `ψ.L ∅` at `z = -1`
        have hL0 : ψ.L ∅ z = 0 := by
          have hL_an : AnalyticAt ℂ (ψ.L ∅) z := ψ.L_analyticAt ∅ (fun _ => hz_ne1)
          have hZ_an : AnalyticAt ℂ (Z ψ.standard ψ) z :=
            ψ.test_standard.Z_analytic ψ z (fun _ => ⟨hz_ne0, hz_ne1⟩)
          have ha_an : AnalyticAt ℂ ψ.invArch z := ψ.analyticAt_invArch z
          have ha_ne0_ord : meromorphicOrderAt ψ.invArch z ≠ 0 :=
            fun h0 => (ha_an.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp h0) harch0
          have ha_ge1 : ((1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt ψ.invArch z :=
            CFT.Hecke.wtInt_step (k := 0)
              (ha_an.meromorphicOrderAt_nonneg.lt_of_ne (Ne.symm ha_ne0_ord))
          have hL_ge1 : ((1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (ψ.L ∅) z := by
            rw [ψ.L_empty_order z]
            simpa using add_le_add ha_ge1 hZ_an.meromorphicOrderAt_nonneg
          by_contra hLne
          have hL_ord0 : meromorphicOrderAt (ψ.L ∅) z = 0 :=
            hL_an.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hLne
          rw [hL_ord0] at hL_ge1
          exact absurd hL_ge1 (by decide)
        rw [hL0, mul_zero, norm_zero]
        positivity
      · -- Nonzero archimedean factor: combine local infinite ratios with `C_fin`
        rw [ψ.L_eq_arch_mul_Z harch0, ψ.test_standard.Z_fe ψ z]
        have h1z_re : (1 - z).re = 2 := by simp [hz]; norm_num
        have hprod : Tendsto (fun T : Finset (Place K) =>
            ∏ v ∈ T, ψ⁻¹.localZeta v (Thesis.hat ψ.standard v) (1 - z))
            atTop (𝓝 (Z (Thesis.hat ψ.standard) ψ⁻¹ (1 - z))) := by
          simpa [HasProd, SummationFilter.unconditional_filter] using
            ψ.test_standard.hat.Z_hasProd ψ⁻¹ (s := 1 - z) (by linarith)
        have hgam_ratio (k : ℕ) (hk : k = 0 ∨ k = 1) :
            ‖Complex.Gammaℝ (1 - z + (k : ℂ)) / Complex.Gammaℝ (z + (k : ℂ))‖ ≤
              4 * C_arch * (1 + |z.im|) ^ 2 := by
          have hconj_eq : (1 : ℂ) - z + (k : ℂ) = conj (1 - conj z + (k : ℂ)) := by
            simp
          rw [hconj_eq, norm_div, Complex.Gammaℝ_conj, RCLike.norm_conj, ← norm_div]
          have hk_re : -1 / 2 + (1 / 2 : ℝ) ≤ (k : ℂ).re := by simp; norm_num
          have href := hC_arch (k : ℂ) z hk_re (by linarith) (by linarith)
          have h12 : (1 / 2 : ℝ) - z.re = 3 / 2 := by linarith
          rw [h12] at href
          have hbase_le : 1 + |z.im + (k : ℂ).im| + |(k : ℂ).re| ≤ 2 * (1 + |z.im|) := by
            rcases hk with rfl | rfl <;> simp <;> linarith [abs_nonneg z.im]
          have hpow_le : (1 + |z.im + (k : ℂ).im| + |(k : ℂ).re|) ^ (3 / 2 : ℝ) ≤
              (2 * (1 + |z.im|)) ^ (2 : ℕ) := by
            calc
              (1 + |z.im + (k : ℂ).im| + |(k : ℂ).re|) ^ (3 / 2 : ℝ)
                ≤ (2 * (1 + |z.im|)) ^ (3 / 2 : ℝ) :=
                  Real.rpow_le_rpow (by positivity) hbase_le (by norm_num)
              _ ≤ (2 * (1 + |z.im|)) ^ (2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg z.im]) (by norm_num)
              _ = (2 * (1 + |z.im|)) ^ (2 : ℕ) := Real.rpow_ofNat _ 2
          refine href.trans ?_
          calc
            C_arch * (1 + |z.im + (k : ℂ).im| + |(k : ℂ).re|) ^ (3 / 2 : ℝ)
              ≤ C_arch * (2 * (1 + |z.im|)) ^ 2 :=
                mul_le_mul_of_nonneg_left hpow_le (by linarith)
            _ = 4 * C_arch * (1 + |z.im|) ^ 2 := by ring
        have hinf_each (w : InfinitePlace K) :
            ‖(ψ.gammaFactor w z)⁻¹ *
              ψ⁻¹.localZeta (.inf w) (Thesis.hat ψ.standard (.inf w)) (1 - z)‖ ≤
              (4 * C_arch) ^ 2 * (1 + |z.im|) ^ 4 := by
          rw [localZeta_hat_inf_eq ψ w (by linarith), ← mul_assoc,
            mul_comm (ψ.gammaFactor w z)⁻¹, mul_assoc, norm_mul]
          have hunit : ‖if w.IsReal then (-Complex.I) ^ (ψ.parityBit w) else (1 : ℂ)‖ = 1 := by
            split_ifs <;> simp
          rw [hunit, one_mul, ← div_eq_inv_mul]
          dsimp only [CFT.Hecke.gammaFactor]
          split_ifs with hw
          · have hr := hgam_ratio (ψ.parityBit w) (ψ.parityBit_small w)
            calc
              ‖Complex.Gammaℝ (1 - z + (ψ.parityBit w : ℂ)) /
                  Complex.Gammaℝ (z + (ψ.parityBit w : ℂ))‖
                ≤ 4 * C_arch * (1 + |z.im|) ^ 2 := hr
              _ ≤ (4 * C_arch) ^ 2 * (1 + |z.im|) ^ 4 := by
                  have h1 : 4 * C_arch ≤ (4 * C_arch) ^ 2 := by nlinarith
                  have h2 : (1 + |z.im|) ^ 2 ≤ (1 + |z.im|) ^ 4 :=
                    pow_le_pow_right₀ (by linarith [abs_nonneg z.im]) (by decide)
                  exact mul_le_mul h1 h2 (by positivity) (by positivity)
          · rw [mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
              ← Complex.Gammaℝ_mul_Gammaℝ_add_one, ← Complex.Gammaℝ_mul_Gammaℝ_add_one,
              mul_div_mul_comm, norm_mul]
            have hr0 := hgam_ratio 0 (Or.inl rfl)
            have hr1 := hgam_ratio 1 (Or.inr rfl)
            simp only [Nat.cast_zero, add_zero, Nat.cast_one] at hr0 hr1
            calc
              ‖Complex.Gammaℝ (1 - z) / Complex.Gammaℝ z‖ *
                  ‖Complex.Gammaℝ (1 - z + 1) / Complex.Gammaℝ (z + 1)‖
                ≤ (4 * C_arch * (1 + |z.im|) ^ 2) * (4 * C_arch * (1 + |z.im|) ^ 2) :=
                  mul_le_mul hr0 hr1 (norm_nonneg _) (by positivity)
              _ = (4 * C_arch) ^ 2 * (1 + |z.im|) ^ 4 := by ring
        have hLZ_tendsto :
            Tendsto (fun T : Finset (Place K) =>
              ‖ψ.invArch z * ∏ v ∈ T,
                ψ⁻¹.localZeta v (Thesis.hat ψ.standard v) (1 - z)‖)
              atTop (𝓝 ‖ψ.invArch z * Z (Thesis.hat ψ.standard) ψ⁻¹ (1 - z)‖) :=
          continuous_norm.continuousAt.tendsto.comp
            (tendsto_const_nhds.mul hprod)
        have hLZ_le :
            ‖ψ.invArch z * Z (Thesis.hat ψ.standard) ψ⁻¹ (1 - z)‖ ≤
              (C_inf * C_fin) * (conductorNorm (fun u => (ψ u : ℂ))) ^ 2 *
                (1 + |z.im|) ^ (4 * Fintype.card (InfinitePlace K)) := by
          refine le_of_tendsto hLZ_tendsto ?_
          filter_upwards [Filter.eventually_atTop.mpr
            ⟨Finset.univ.image (Place.inf (K := K)), fun T hT => hT⟩] with T hT
          obtain ⟨T_fin, hsplit⟩ := prod_places_eq_inf_mul_fin
            (fun v => ψ⁻¹.localZeta v (Thesis.hat ψ.standard v) (1 - z)) hT
          rw [hsplit, ← mul_assoc, CFT.Hecke.invArch, ← Finset.prod_mul_distrib,
            norm_mul, norm_prod, norm_prod]
          have hinf_prod :
              (∏ w : InfinitePlace K,
                ‖(ψ.gammaFactor w z)⁻¹ *
                  ψ⁻¹.localZeta (.inf w) (Thesis.hat ψ.standard (.inf w)) (1 - z)‖) ≤
                C_inf * (1 + |z.im|) ^ (4 * Fintype.card (InfinitePlace K)) := by
            calc
              (∏ w : InfinitePlace K,
                  ‖(ψ.gammaFactor w z)⁻¹ *
                    ψ⁻¹.localZeta (.inf w) (Thesis.hat ψ.standard (.inf w)) (1 - z)‖)
                ≤ ∏ _w : InfinitePlace K, ((4 * C_arch) ^ 2 * (1 + |z.im|) ^ 4) :=
                  Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun w _ => hinf_each w)
              _ = C_inf * (1 + |z.im|) ^ (4 * Fintype.card (InfinitePlace K)) := by
                  dsimp [C_inf]; rw [Finset.prod_const, Finset.card_univ, mul_pow, ← pow_mul, ← pow_mul]
          have hfin_prod := hC_fin ψ T_fin h1z_re
          calc
            (∏ w : InfinitePlace K,
                ‖(ψ.gammaFactor w z)⁻¹ *
                  ψ⁻¹.localZeta (.inf w) (Thesis.hat ψ.standard (.inf w)) (1 - z)‖) *
              (∏ w ∈ T_fin,
                ‖ψ⁻¹.localZeta (.fin w) (Thesis.hat ψ.standard (.fin w)) (1 - z)‖)
              ≤ (C_inf * (1 + |z.im|) ^ (4 * Fintype.card (InfinitePlace K))) *
                  (C_fin * (conductorNorm (fun u => (ψ u : ℂ))) ^ 2) :=
                mul_le_mul hinf_prod hfin_prod
                  (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
            _ = (C_inf * C_fin) * (conductorNorm (fun u => (ψ u : ℂ))) ^ 2 *
                  (1 + |z.im|) ^ (4 * Fintype.card (InfinitePlace K)) := by ring
        have hfac_le : ‖if ψ = 1 then z - 1 else (1 : ℂ)‖ ≤ 4 * (1 + |z.im|) := by
          split_ifs
          · have h1 := Complex.norm_le_abs_re_add_abs_im (z - 1)
            have hre : |(z - 1).re| = 2 := by simp [hz]; norm_num
            have him : |(z - 1).im| = |z.im| := by simp
            linarith [abs_nonneg z.im]
          · rw [norm_one]; linarith [abs_nonneg z.im]
        rw [norm_mul]
        calc
          ‖if ψ = 1 then z - 1 else (1 : ℂ)‖ *
              ‖ψ.invArch z * Z (Thesis.hat ψ.standard) ψ⁻¹ (1 - z)‖
            ≤ (4 * (1 + |z.im|)) *
                ((C_inf * C_fin) * (conductorNorm (fun u => (ψ u : ℂ))) ^ 2 *
                  (1 + |z.im|) ^ (4 * Fintype.card (InfinitePlace K))) :=
              mul_le_mul hfac_le hLZ_le (norm_nonneg _) (by positivity)
          _ = (4 * (C_inf * C_fin)) * (conductorNorm (fun u => (ψ u : ℂ))) ^ 2 *
                (1 + |z.im|) ^ m_deg := by
              dsimp [m_deg, heckeStripDeg]
              rw [pow_succ]
              ring
          _ ≤ B_ψ * (1 + |z.im|) ^ m_deg := by
              dsimp [B_ψ, C_edge]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
                (sq_nonneg _)
    · -- Right edge `z.re = 4`
      have hz_ne1 : z ≠ 1 := fun h1 => by rw [h1] at hz; norm_num at hz
      rw [poleFreeHeckeEmpty_eq ψ (fun _ => hz_ne1), norm_mul]
      have hfac_le : ‖if ψ = 1 then z - 1 else (1 : ℂ)‖ ≤ 4 * (1 + |z.im|) := by
        split_ifs
        · have h1 := Complex.norm_le_abs_re_add_abs_im (z - 1)
          have hre : |(z - 1).re| = 3 := by simp [hz]; norm_num
          have him : |(z - 1).im| = |z.im| := by simp
          linarith [abs_nonneg z.im]
        · rw [norm_one]; linarith [abs_nonneg z.im]
      have hL_le : ‖ψ.L ∅ z‖ ≤ B_L := (hB_L ψ ∅ z (by linarith)).1
      have h1_pow : 1 + |z.im| ≤ (1 + |z.im|) ^ m_deg := by
        have hm_ge1 : 1 ≤ m_deg := by dsimp [m_deg, heckeStripDeg]; omega
        simpa using pow_le_pow_right₀ (by linarith [abs_nonneg z.im]) hm_ge1
      calc
        ‖if ψ = 1 then z - 1 else (1 : ℂ)‖ * ‖ψ.L ∅ z‖
          ≤ (4 * (1 + |z.im|)) * B_L :=
            mul_le_mul hfac_le hL_le (norm_nonneg _) (by positivity)
        _ ≤ (4 * B_L) * (conductorNorm (fun u => (ψ u : ℂ))) ^ 2 *
              (1 + |z.im|) ^ m_deg := by
            calc
              (4 * (1 + |z.im|)) * B_L = (4 * B_L) * 1 * (1 + |z.im|) := by ring
              _ ≤ (4 * B_L) * (conductorNorm (fun u => (ψ u : ℂ))) ^ 2 *
                    (1 + |z.im|) ^ m_deg := by
                  refine mul_le_mul ?_ h1_pow (by positivity) (by positivity)
                  exact mul_le_mul_of_nonneg_left hcn_ge1 (by positivity)
        _ ≤ B_ψ * (1 + |z.im|) ^ m_deg := by
            dsimp [B_ψ, C_edge]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
              (sq_nonneg _)
  have hstrip := uniform_strip_on hdiff (poleFreeHeckeEmpty_finiteOrder_strip ψ)
    hB_ψ_nn hedge hs_lo hs_hi
  refine hstrip.trans (le_of_eq ?_)
  dsimp [B_ψ, m_deg]
  ring

/-- Excised strip bound on `poleFreeHecke ψ S s` across `0 ≤ s.re ≤ 4`. -/
theorem norm_poleFreeHecke_strip :
    ∃ C_strip : ℝ, 1 ≤ C_strip ∧
      ∀ (ψ : CFT.Hecke K) (S : Finset (FinPlace K)) (s : ℂ),
        0 ≤ s.re → s.re ≤ 4 →
        ‖poleFreeHecke ψ S s‖ ≤
          C_strip * (∏ v ∈ S, (v.asIdeal.absNorm : ℝ)) *
            (conductorNorm (fun u => (ψ u : ℂ))) ^ 2 *
            (1 + |s.im|) ^ (heckeStripDeg K) := by
  obtain ⟨C_strip, hC_ge1, hC⟩ := norm_poleFreeHecke_empty_strip (K := K)
  refine ⟨C_strip, hC_ge1, fun ψ S s hs0 hs4 => ?_⟩
  rw [poleFreeHecke_excision, norm_mul, norm_prod]
  have hden : (∏ v ∈ S, ‖ψ.eulerDen v s‖) ≤ ∏ v ∈ S, (v.asIdeal.absNorm : ℝ) := by
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => ?_
    have hge2 : (2 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
    rw [CFT.Hecke.eulerDen]
    calc
      ‖(1 : ℂ) - (ψ.euler v : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)‖
        ≤ ‖(1 : ℂ)‖ + ‖(ψ.euler v : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)‖ := norm_sub_le _ _
      _ ≤ 1 + (v.asIdeal.absNorm : ℝ) ^ (-s.re) := by
          rw [norm_one]; linarith [ψ.norm_euler_term_le v s]
      _ ≤ 1 + 1 := by
          have hr1 := Real.rpow_le_one_of_one_le_of_nonpos
            (by linarith : (1 : ℝ) ≤ (v.asIdeal.absNorm : ℝ))
            (by linarith : -s.re ≤ 0)
          linarith
      _ ≤ (v.asIdeal.absNorm : ℝ) := by linarith
  have hempty := hC ψ s (by linarith) hs4
  calc
    ‖poleFreeHecke ψ ∅ s‖ * (∏ v ∈ S, ‖ψ.eulerDen v s‖)
      ≤ (C_strip * (conductorNorm (fun u => (ψ u : ℂ))) ^ 2 *
          (1 + |s.im|) ^ (heckeStripDeg K)) *
          (∏ v ∈ S, (v.asIdeal.absNorm : ℝ)) :=
        mul_le_mul hempty hden (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = C_strip * (∏ v ∈ S, (v.asIdeal.absNorm : ℝ)) *
          (conductorNorm (fun u => (ψ u : ℂ))) ^ 2 *
          (1 + |s.im|) ^ (heckeStripDeg K) := by ring

end TateStrip

/-! ## Section 5: Subpower disc bounds, inverse Hecke bounds, and pole-residue scaling -/

section SubpowerBounds

variable {K : Type} [Field K] [NumberField K]

noncomputable def heckePoleScale (ψ : CFT.Hecke K) (s : ℂ) : ℝ :=
  if ψ = 1 then ‖s - 1‖ else 1

lemma norm_poleFreeHecke_eq_scale (ψ : CFT.Hecke K) (S : Finset (FinPlace K))
    {s : ℂ} (hs : s ≠ 1) :
    ‖poleFreeHecke ψ S s‖ = heckePoleScale ψ s * ‖ψ.L S s‖ := by
  rw [poleFreeHecke_eq ψ S (fun _ => hs), norm_mul]
  unfold heckePoleScale
  by_cases hψ : ψ = 1 <;> simp [hψ]

lemma innerHeckeBound :
    ∃ A : ℝ, 1 < A ∧
      ∀ (ψ : CFT.Hecke K) (S : Finset (FinPlace K)) (c : ℂ),
        c.re = 2 → ∀ w ∈ ball c (1 / 2),
          ‖poleFreeHecke ψ S w‖ ≤ ‖poleFreeHecke ψ S c‖ * A := by
  obtain ⟨B, hB, hb⟩ := uniformHeckeL (K := K)
  refine ⟨2 * B * B, by nlinarith, fun ψ S c hc w hw => ?_⟩
  rw [mem_ball_iff_norm] at hw
  have hw' := (Complex.abs_re_le_norm (w - c)).trans_lt hw
  rw [Complex.sub_re, hc, abs_lt] at hw'
  have hw1 : 3 / 2 ≤ w.re := by linarith
  have hc1 : 1 ≤ ‖c - 1‖ := by
    have ht := Complex.re_le_norm (c - 1)
    rw [Complex.sub_re, hc, Complex.one_re] at ht
    linarith
  have hwne : w ≠ 1 := by rintro rfl; norm_num at hw1
  have hcne : c ≠ 1 := by rintro rfl; norm_num at hc
  rw [norm_poleFreeHecke_eq_scale ψ S hwne, norm_poleFreeHecke_eq_scale ψ S hcne]
  have hsc : heckePoleScale ψ w ≤ 2 * heckePoleScale ψ c := by
    unfold heckePoleScale
    split_ifs
    · linarith [norm_sub_le_norm_sub_add_norm_sub w c 1]
    · norm_num
  have hcs : 0 ≤ heckePoleScale ψ c := by unfold heckePoleScale; split_ifs <;> positivity
  have hbc := (hb ψ S c (by linarith)).2
  calc
    heckePoleScale ψ w * ‖ψ.L S w‖
      ≤ (2 * heckePoleScale ψ c) * B :=
        mul_le_mul hsc (hb ψ S w hw1).1 (norm_nonneg _) (by positivity)
    _ ≤ (2 * heckePoleScale ψ c) * B * (‖ψ.L S c‖ * B) :=
        le_mul_of_one_le_right (by positivity) hbc
    _ = (heckePoleScale ψ c * ‖ψ.L S c‖) * (2 * B * B) := by ring

private lemma outerHeckeBound {A_bad : ℝ} (hA_bad : 1 ≤ A_bad) :
    ∃ (C_out : ℝ) (M_deg : ℕ), 2 ≤ C_out ∧ 1 ≤ M_deg ∧
      ∀ (ψ : CFT.Hecke K) (S : Finset (FinPlace K)) {c : ℂ}, c.re = 2 →
        ∀ {U : ℝ}, 2 ≤ U →
        conductorNorm (fun u => (ψ u : ℂ)) ≤ U ^ 2 →
        (∏ v ∈ S, (v.asIdeal.absNorm : ℝ)) ≤ A_bad * U ^ 2 →
        ‖c‖ ≤ 4 * U →
        ∀ w ∈ ball c (3 / 2),
          ‖poleFreeHecke ψ S w‖ ≤ ‖poleFreeHecke ψ S c‖ * (C_out * U) ^ M_deg := by
  obtain ⟨C_strip, hC_strip, hstrip⟩ := norm_poleFreeHecke_strip (K := K)
  obtain ⟨B, hB, hb⟩ := uniformHeckeL (K := K)
  let m : ℕ := heckeStripDeg K
  let M_deg : ℕ := m + 6
  let C_out : ℝ := max 2 (6 * B * C_strip * A_bad)
  have hC_out_ge2 : 2 ≤ C_out := le_max_left _ _
  have hM_ge1 : 1 ≤ M_deg := by dsimp [M_deg]; omega
  refine ⟨C_out, M_deg, hC_out_ge2, hM_ge1,
    fun ψ S c hc U hU hcond hS hcn w hw => ?_⟩
  rw [mem_ball_iff_norm] at hw
  have hw_re := (Complex.abs_re_le_norm (w - c)).trans_lt hw
  rw [Complex.sub_re, hc, abs_lt] at hw_re
  have hcne : c ≠ 1 := by rintro rfl; norm_num at hc
  have hc_lo : 1 ≤ ‖poleFreeHecke ψ S c‖ * B := by
    rw [norm_poleFreeHecke_eq_scale ψ S hcne]
    have hps_ge1 : 1 ≤ heckePoleScale ψ c := by
      unfold heckePoleScale
      split_ifs
      · have ht := Complex.re_le_norm (c - 1)
        rw [Complex.sub_re, hc, Complex.one_re] at ht
        linarith
      · exact le_rfl
    calc
      1 ≤ ‖ψ.L S c‖ * B := (hb ψ S c (by linarith)).2
      _ ≤ heckePoleScale ψ c * ‖ψ.L S c‖ * B :=
          mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_left (norm_nonneg _) hps_ge1) (by linarith)
  have hw_im : 1 + |w.im| ≤ 6 * U := by
    have h1 : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
    have h2 : ‖w‖ ≤ ‖c‖ + 3 / 2 := by
      linarith [norm_le_norm_add_norm_sub' w c]
    linarith
  have hw_up := hstrip ψ S w (by linarith) (by linarith)
  have hpow_im : (1 + |w.im|) ^ m ≤ (6 * U) ^ m :=
    pow_le_pow_left₀ (by positivity) hw_im m
  have hBCA_ge1 : 1 ≤ B * C_strip * A_bad :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hB hC_strip) hA_bad
  have h6_le : 6 ≤ C_out := by
    have h1 : 6 ≤ 6 * (B * C_strip * A_bad) := by linarith
    have h2 : 6 * (B * C_strip * A_bad) = 6 * B * C_strip * A_bad := by ring
    exact (h2 ▸ h1).trans (le_max_right _ _)
  have hBC_le : B * C_strip * A_bad ≤ C_out := by
    have h1 : B * C_strip * A_bad ≤ 6 * (B * C_strip * A_bad) := by linarith
    have h2 : 6 * (B * C_strip * A_bad) = 6 * B * C_strip * A_bad := by ring
    exact (h2 ▸ h1).trans (le_max_right _ _)
  have hprod_U :
      B * (C_strip * (∏ v ∈ S, (v.asIdeal.absNorm : ℝ)) *
        (conductorNorm (fun u => (ψ u : ℂ))) ^ 2 * (1 + |w.im|) ^ m) ≤
        (C_out * U) ^ M_deg := by
    calc
      B * (C_strip * (∏ v ∈ S, (v.asIdeal.absNorm : ℝ)) *
          (conductorNorm (fun u => (ψ u : ℂ))) ^ 2 * (1 + |w.im|) ^ m)
        ≤ B * (C_strip * (A_bad * U ^ 2) * (U ^ 2) ^ 2 * (6 * U) ^ m) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          refine mul_le_mul ?_ hpow_im (by positivity) (by positivity)
          refine mul_le_mul ?_ (pow_le_pow_left₀ (conductorNorm_pos_hecke ψ).le hcond 2)
            (sq_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left hS (by linarith)
      _ = (B * C_strip * A_bad) * 6 ^ m * U ^ (m + 6) := by
          rw [mul_pow]
          ring
      _ ≤ C_out * C_out ^ m * U ^ (m + 6) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul hBC_le (pow_le_pow_left₀ (by norm_num) h6_le m)
            (by positivity) (by positivity)
      _ ≤ C_out ^ (m + 6) * U ^ (m + 6) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hC_ge1 : 1 ≤ C_out := by linarith
          calc
            C_out * C_out ^ m = C_out ^ (m + 1) := by rw [pow_succ']
            _ ≤ C_out ^ (m + 6) := pow_le_pow_right₀ hC_ge1 (by omega)
      _ = (C_out * U) ^ M_deg := by dsimp [M_deg]; rw [mul_pow]
  calc
    ‖poleFreeHecke ψ S w‖
      ≤ ‖poleFreeHecke ψ S w‖ * (‖poleFreeHecke ψ S c‖ * B) :=
        le_mul_of_one_le_right (norm_nonneg _) hc_lo
    _ = ‖poleFreeHecke ψ S c‖ * (B * ‖poleFreeHecke ψ S w‖) := by ring
    _ ≤ ‖poleFreeHecke ψ S c‖ *
          (B * (C_strip * (∏ v ∈ S, (v.asIdeal.absNorm : ℝ)) *
            (conductorNorm (fun u => (ψ u : ℂ))) ^ 2 * (1 + |w.im|) ^ m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_up (by linarith))
          (norm_nonneg _)
    _ ≤ ‖poleFreeHecke ψ S c‖ * (C_out * U) ^ M_deg :=
        mul_le_mul_of_nonneg_left hprod_U (norm_nonneg _)

/-- **Conductor-uniform subpower bound for `ψ.L S s` on `[1 / 2 + δ, 1 - δ]`**:
Uniform in `ψ : CFT.Hecke K` and `S : Finset (FinPlace K)` under
`conductorNorm ψ ≤ T^2` and `∏_{v ∈ S} (N v) ≤ A_bad * T^2`. -/
theorem hecke_smallPower {δ ε A_bad : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hA_bad : 1 ≤ A_bad) :
    ∃ K_sp : ℝ, 0 < K_sp ∧
      ∀ (ψ : CFT.Hecke K) (S : Finset (FinPlace K)) (T V : ℝ),
        2 ≤ T → 1 ≤ V →
        conductorNorm (fun u => (ψ u : ℂ)) ≤ T ^ 2 →
        (∏ v ∈ S, (v.asIdeal.absNorm : ℝ)) ≤ A_bad * T ^ 2 →
        ∀ s : ℂ, 1 / 2 + δ ≤ s.re → s.re ≤ 1 - δ → |s.im| ≤ 3 * T * V →
          ‖ψ.L S s‖ ≤ K_sp * T ^ ε * V := by
  obtain ⟨A, hA, hinner⟩ := innerHeckeBound (K := K)
  obtain ⟨B, hB, hunif⟩ := uniformHeckeL (K := K)
  obtain ⟨C_out, M_deg, hC_out, hM_deg, houter⟩ := outerHeckeBound (K := K) hA_bad
  have hM_pos : (0 : ℝ) < (M_deg : ℝ) := by exact_mod_cast hM_deg
  obtain ⟨D, hD, hpow⟩ := TruthMines.Results.HybridDensity.subpower_of_disc
    (r := 3 / 2 - δ) (by linarith) (by linarith) hA
    (show 0 < ε / (M_deg : ℝ) by positivity)
  refine ⟨(1 + 2 / δ) * B * D * C_out ^ ε, by positivity,
    fun ψ S T V hT hV hcond hS s hs hs' ht => ?_⟩
  let c : ℂ := 2 + (s.im : ℂ) * Complex.I
  have hc : c.re = 2 := by simp [c]
  have hU : 2 ≤ T * V := hT.trans (le_mul_of_one_le_right (by linarith) hV)
  have hTV_ge_T : T ≤ T * V := le_mul_of_one_le_right (by linarith) hV
  have hcond_U : conductorNorm (fun u => (ψ u : ℂ)) ≤ (T * V) ^ 2 :=
    hcond.trans (pow_le_pow_left₀ (by linarith) hTV_ge_T 2)
  have hS_U : (∏ v ∈ S, (v.asIdeal.absNorm : ℝ)) ≤ A_bad * (T * V) ^ 2 :=
    hS.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hTV_ge_T 2) (by linarith))
  have hcn : ‖c‖ ≤ 4 * (T * V) := by
    have h : ‖c‖ ≤ 2 + |s.im| := (norm_add_le _ _).trans (by simp)
    linarith
  have hz : ‖s - c‖ ≤ 3 / 2 - δ := by
    have he : s - c = ((s.re - 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp [c]
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hzo : 1 < (C_out * (T * V)) ^ M_deg :=
    one_lt_pow₀ (by nlinarith) (by omega)
  have hfree (w : ℂ) (hw : w ∈ ball c (3 / 2)) : poleFreeHecke ψ S w ≠ 0 := by
    have h := (Complex.abs_re_le_norm (w - c)).trans_lt (mem_ball_iff_norm.mp hw)
    rw [Complex.sub_re, hc, abs_lt] at h
    exact poleFreeHecke_ne_zero ψ S (by linarith)
  have hg := hpow (poleFreeHecke ψ S) c _ hzo
    (differentiable_poleFreeHecke ψ S).differentiableOn hfree
    (hinner ψ S c hc) (houter ψ S hc hU hcond_U hS_U hcn) s hz
  have hcne : c ≠ 1 := by intro h; rw [h, Complex.one_re] at hc; norm_num at hc
  have hsne : s ≠ 1 := by intro h; rw [h, Complex.one_re] at hs'; linarith
  have he : ((C_out * (T * V)) ^ M_deg) ^ (ε / (M_deg : ℝ)) =
      C_out ^ ε * (T ^ ε * V ^ ε) := by
    rw [← Real.rpow_natCast_mul (by positivity),
      mul_div_cancel₀ _ hM_pos.ne',
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
  rw [norm_poleFreeHecke_eq_scale ψ S hsne, norm_poleFreeHecke_eq_scale ψ S hcne, he] at hg
  have hps_pos : 0 < heckePoleScale ψ s := by
    unfold heckePoleScale
    split_ifs
    · have ht' := Complex.abs_re_le_norm (s - 1)
      rw [Complex.sub_re, Complex.one_re, abs_le] at ht'
      linarith
    · exact one_pos
  have hps_le : heckePoleScale ψ c ≤ heckePoleScale ψ s * (1 + 2 / δ) := by
    unfold heckePoleScale
    split_ifs
    · have hmin : δ ≤ ‖s - 1‖ := by
        have ht' := Complex.abs_re_le_norm (s - 1)
        rw [Complex.sub_re, Complex.one_re, abs_le] at ht'
        linarith
      have hh : 2 ≤ ‖s - 1‖ * (2 / δ) := by
        rw [← mul_div_assoc, le_div_iff₀ hδ]; linarith
      have hcs : ‖c - s‖ ≤ 3 / 2 := by rw [norm_sub_rev]; linarith
      linarith [norm_sub_le_norm_sub_add_norm_sub c s 1]
    · simpa using (show (0 : ℝ) ≤ 2 / δ by positivity)
  have hvc : V ^ ε ≤ V := by simpa using Real.rpow_le_rpow_of_exponent_le hV hε'
  have hcl := (hunif ψ S c (by linarith)).1
  apply le_of_mul_le_mul_left _ hps_pos
  refine hg.trans ?_
  have hc0 : 0 ≤ heckePoleScale ψ c := by unfold heckePoleScale; split_ifs <;> positivity
  calc
    heckePoleScale ψ c * ‖ψ.L S c‖ * (D * (C_out ^ ε * (T ^ ε * V ^ ε)))
      ≤ (heckePoleScale ψ s * (1 + 2 / δ)) * B * (D * (C_out ^ ε * (T ^ ε * V))) := by
        refine mul_le_mul (mul_le_mul hps_le hcl (norm_nonneg _) (by positivity)) ?_
          (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hvc (by positivity)) (by positivity)) hD.le
    _ = heckePoleScale ψ s * ((1 + 2 / δ) * B * D * C_out ^ ε * T ^ ε * V) := by ring

/-- Reciprocal Hecke `L`-function holomorphic across `s = 1` (vanishing at `s = 1`
when `ψ = 1`). -/
noncomputable def invHecke (ψ : CFT.Hecke K) (S : Finset (FinPlace K)) (s : ℂ) : ℂ :=
  (if ψ = 1 then s - 1 else 1) / poleFreeHecke ψ S s

lemma invHecke_eq (ψ : CFT.Hecke K) (S : Finset (FinPlace K)) {s : ℂ} (hs : s ≠ 1) :
    invHecke ψ S s = (ψ.L S s)⁻¹ := by
  unfold invHecke
  rw [poleFreeHecke_eq ψ S (fun _ => hs)]
  by_cases hψ : ψ = 1
  · simp only [ite_eq_left hψ]
    have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    field_simp [hne]
  · simp [hψ]

lemma invHecke_diff (ψ : CFT.Hecke K) (S : Finset (FinPlace K)) {s : ℂ}
    (hs : 1 / 2 < s.re) : DifferentiableAt ℂ (invHecke ψ S) s := by
  unfold invHecke
  refine DifferentiableAt.div ?_ (differentiable_poleFreeHecke ψ S s)
    (poleFreeHecke_ne_zero ψ S hs)
  by_cases hψ : ψ = 1
  · simp only [ite_eq_left hψ]; fun_prop
  · simp only [ite_eq_right hψ]; fun_prop

/-- **Conductor-uniform subpower bound for `invHecke ψ S s` on `3 / 4 ≤ s.re`**. -/
theorem hecke_inv_bound {ε A_bad : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hA_bad : 1 ≤ A_bad) :
    ∃ K_inv : ℝ, 0 < K_inv ∧
      ∀ (ψ : CFT.Hecke K) (S : Finset (FinPlace K)) (T V : ℝ),
        2 ≤ T → 1 ≤ V →
        conductorNorm (fun u => (ψ u : ℂ)) ≤ T ^ 2 →
        (∏ v ∈ S, (v.asIdeal.absNorm : ℝ)) ≤ A_bad * T ^ 2 →
        ∀ s : ℂ, 3 / 4 ≤ s.re → |s.im| ≤ 3 * T * V →
          ‖invHecke ψ S s‖ ≤ K_inv * T ^ ε * V := by
  obtain ⟨A, hA, hinner⟩ := innerHeckeBound (K := K)
  obtain ⟨B, hB, hunif⟩ := uniformHeckeL (K := K)
  obtain ⟨C_out, M_deg, hC_out, hM_deg, houter⟩ := outerHeckeBound (K := K) hA_bad
  have hM_pos : (0 : ℝ) < (M_deg : ℝ) := by exact_mod_cast hM_deg
  obtain ⟨D, hD, hcomp_disc⟩ := TruthMines.Results.HybridDensity.subpower_comparison
    (r := 5 / 4) (by norm_num) (by norm_num) hA
    (show 0 < ε / (M_deg : ℝ) by positivity)
  have hb_pos : 0 < B := by linarith
  refine ⟨max B (3 * B * D * C_out ^ ε), lt_of_lt_of_le hb_pos (le_max_left _ _),
    fun ψ S T V hT hV hcond hS s hs ht => ?_⟩
  have hpow1 : 1 ≤ T ^ ε := Real.one_le_rpow (by linarith) hε.le
  by_cases hs32 : 3 / 2 ≤ s.re
  · have hs1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hs32; norm_num at hs32
    have hz := (hunif ψ S s hs32).2
    have hn : 0 < ‖ψ.L S s‖ := pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one hz) hb_pos.le
    rw [invHecke_eq ψ S hs1, norm_inv]
    have hi : ‖ψ.L S s‖⁻¹ ≤ B := (inv_le_iff_one_le_mul₀ hn).mpr (by linarith)
    exact ((hi.trans (le_max_left _ _)).trans
      (le_mul_of_one_le_right (le_trans hb_pos.le (le_max_left _ _)) hpow1)).trans
        (le_mul_of_one_le_right (by positivity) hV)
  · let c : ℂ := 2 + (s.im : ℂ) * Complex.I
    have hc : c.re = 2 := by simp [c]
    have hU : 2 ≤ T * V := hT.trans (le_mul_of_one_le_right (by linarith) hV)
    have hTV_ge_T : T ≤ T * V := le_mul_of_one_le_right (by linarith) hV
    have hcond_U : conductorNorm (fun u => (ψ u : ℂ)) ≤ (T * V) ^ 2 :=
      hcond.trans (pow_le_pow_left₀ (by linarith) hTV_ge_T 2)
    have hS_U : (∏ v ∈ S, (v.asIdeal.absNorm : ℝ)) ≤ A_bad * (T * V) ^ 2 :=
      hS.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hTV_ge_T 2) (by linarith))
    have hcn : ‖c‖ ≤ 4 * (T * V) := by
      have h : ‖c‖ ≤ 2 + |s.im| := (norm_add_le _ _).trans (by simp)
      linarith
    have hz : ‖s - c‖ ≤ 5 / 4 := by
      have he : s - c = ((s.re - 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp [c]
      rw [he, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hzo : 1 < (C_out * (T * V)) ^ M_deg :=
      one_lt_pow₀ (by nlinarith) (by omega)
    have hfree (w : ℂ) (hw : w ∈ ball c (3 / 2)) : poleFreeHecke ψ S w ≠ 0 := by
      have h := (Complex.abs_re_le_norm (w - c)).trans_lt (mem_ball_iff_norm.mp hw)
      rw [Complex.sub_re, hc, abs_lt] at h
      exact poleFreeHecke_ne_zero ψ S (by linarith)
    have hcomp := (hcomp_disc (poleFreeHecke ψ S) c _ hzo
      (differentiable_poleFreeHecke ψ S).differentiableOn hfree
      (hinner ψ S c hc) (houter ψ S hc hU hcond_U hS_U hcn) s hz).2
    have he : ((C_out * (T * V)) ^ M_deg) ^ (ε / (M_deg : ℝ)) =
        C_out ^ ε * (T ^ ε * V ^ ε) := by
      rw [← Real.rpow_natCast_mul (by positivity),
        mul_div_cancel₀ _ hM_pos.ne',
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
    rw [he] at hcomp
    have hcne : c ≠ 1 := by intro h; rw [h, Complex.one_re] at hc; norm_num at hc
    have hcs1 : 1 ≤ ‖c - 1‖ := by
      have ht' := Complex.re_le_norm (c - 1)
      rw [Complex.sub_re, hc, Complex.one_re] at ht'
      linarith
    have ht_scale : ‖if ψ = 1 then s - 1 else (1 : ℂ)‖ ≤ 3 * heckePoleScale ψ c := by
      unfold heckePoleScale
      split_ifs
      · linarith [norm_sub_le_norm_sub_add_norm_sub s c 1]
      · norm_num
    have hn_pos : 0 < ‖poleFreeHecke ψ S s‖ :=
      norm_pos_iff.mpr (poleFreeHecke_ne_zero ψ S (by linarith))
    have hps_nn : 0 ≤ heckePoleScale ψ c := by unfold heckePoleScale; split_ifs <;> positivity
    have hve : V ^ ε ≤ V := by simpa using Real.rpow_le_rpow_of_exponent_le hV hε'
    rw [invHecke, norm_div, div_le_iff₀ hn_pos]
    calc
      ‖if ψ = 1 then s - 1 else (1 : ℂ)‖
        ≤ 3 * (heckePoleScale ψ c * (‖ψ.L S c‖ * B)) :=
          ht_scale.trans (mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_right hps_nn (hunif ψ S c (by linarith)).2) (by norm_num))
      _ = 3 * (‖poleFreeHecke ψ S c‖ * B) := by
          rw [norm_poleFreeHecke_eq_scale ψ S hcne]; ring
      _ ≤ 3 * ((‖poleFreeHecke ψ S s‖ * (D * (C_out ^ ε * (T ^ ε * V ^ ε)))) * B) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul_of_nonneg_right hcomp hb_pos.le
      _ ≤ 3 * B * D * C_out ^ ε * T ^ ε * V * ‖poleFreeHecke ψ S s‖ := by
          have : 3 * ((‖poleFreeHecke ψ S s‖ * (D * (C_out ^ ε * (T ^ ε * V ^ ε)))) * B) =
              (3 * B * D * C_out ^ ε * T ^ ε) * V ^ ε * ‖poleFreeHecke ψ S s‖ := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hve (by positivity)) hn_pos.le
      _ ≤ max B (3 * B * D * C_out ^ ε) * T ^ ε * V * ‖poleFreeHecke ψ S s‖ := by
          refine mul_le_mul_of_nonneg_right ?_ hn_pos.le
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by linarith)

/-- Entire regularized numerator `(w - 1) * ψ.L S w` matching `BandShift.regularL`. -/
noncomputable def regularHecke (ψ : CFT.Hecke K) (S : Finset (FinPlace K)) (w : ℂ) : ℂ :=
  if ψ = 1 then poleFreeHecke ψ S w else (w - 1) * poleFreeHecke ψ S w

lemma differentiable_regularHecke (ψ : CFT.Hecke K) (S : Finset (FinPlace K)) :
    Differentiable ℂ (regularHecke ψ S) := by
  unfold regularHecke
  by_cases hψ : ψ = 1
  · simp only [ite_eq_left hψ]
    exact differentiable_poleFreeHecke ψ S
  · simp only [ite_eq_right hψ]
    exact (differentiable_id.sub_const 1).mul (differentiable_poleFreeHecke ψ S)

lemma regularHecke_eq (ψ : CFT.Hecke K) (S : Finset (FinPlace K)) {w : ℂ} (hw : w ≠ 1) :
    regularHecke ψ S w = (w - 1) * ψ.L S w := by
  unfold regularHecke
  rw [poleFreeHecke_eq ψ S (fun _ => hw)]
  by_cases hψ : ψ = 1 <;> simp [hψ]

/-- Uniform bound on `‖regularHecke ψ S 1‖` across all `ψ : CFT.Hecke K` and all
finite sets `S : Finset (FinPlace K)`. -/
lemma regularHecke_residue_bound :
    ∃ κ : ℝ, 1 ≤ κ ∧
      ∀ (ψ : CFT.Hecke K) (S : Finset (FinPlace K)),
        ‖regularHecke ψ S 1‖ ≤ if ψ = 1 then κ else 0 := by
  let κ : ℝ := max 1 ‖poleFreeHecke (1 : CFT.Hecke K) ∅ 1‖
  refine ⟨κ, le_max_left _ _, fun ψ S => ?_⟩
  by_cases hψ : ψ = 1
  · subst hψ
    simp only [regularHecke, ↓reduceIte]
    rw [poleFreeHecke_excision, norm_mul, norm_prod]
    have hprod_le1 : (∏ v ∈ S, ‖(1 : CFT.Hecke K).eulerDen v 1‖) ≤ 1 := by
      refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun v _ => ?_
      have hge1 : (1 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
        have : 1 < v.asIdeal.absNorm := HeightOneSpectrum.one_lt_absNorm v
        exact_mod_cast this.le
      rw [CFT.Hecke.eulerDen, CFT.Hecke.euler_one]
      change ‖(1 : ℂ) - 1 * (v.asIdeal.absNorm : ℂ) ^ (-(1 : ℂ))‖ ≤ 1
      rw [one_mul, Complex.cpow_neg_one, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
        ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hge1))]
      exact sub_le_self _ (by positivity)
    exact (mul_le_of_le_one_right (norm_nonneg _) hprod_le1).trans (le_max_right _ _)
  · simp [regularHecke, hψ]

/-- Uniform Dedekind-zeta pole upper bound `u * ‖(1 : CFT.Hecke K).L S (1 + u)‖ ≤ C`
on `u ∈ (0, 1]`, independent of `S`?! Wait: on `u ∈ (0, 1]`, for `S` with deleted
Euler factors `∏_{v ∈ S} (1 - (N v)^(-1-u))`, EVERY deleted factor has norm `∈ (0, 1]`!! -/
theorem hecke_zeta_upper :
    ∃ C_zu : ℝ, 1 ≤ C_zu ∧
      ∀ (S : Finset (FinPlace K)) {u : ℝ}, 0 < u → u ≤ 1 →
        u * ‖(1 : CFT.Hecke K).L S (1 + (u : ℂ))‖ ≤ C_zu := by
  have hcont : ContinuousOn (fun u : ℝ => poleFreeHecke (1 : CFT.Hecke K) ∅ (1 + (u : ℂ)))
      (Icc 0 1) :=
    ((differentiable_poleFreeHecke (1 : CFT.Hecke K) ∅).continuous.comp
      (continuous_const.add Complex.continuous_ofReal)).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max 1 M, le_max_left _ _, fun S u hu hu1 => ?_⟩
  have hne1 : (1 : ℂ) + (u : ℂ) ≠ 1 := by simpa using hu.ne'
  have heq := poleFreeHecke_eq (1 : CFT.Hecke K) S (w := 1 + (u : ℂ)) (fun _ => hne1)
  simp only [↓reduceIte, add_sub_cancel_left] at heq
  have hprod_le1 : (∏ v ∈ S, ‖(1 : CFT.Hecke K).eulerDen v (1 + (u : ℂ))‖) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun v _ => ?_
    have hge1 : (1 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
      have : 1 < v.asIdeal.absNorm := HeightOneSpectrum.one_lt_absNorm v
      exact_mod_cast this.le
    have hrpow_le1 : (v.asIdeal.absNorm : ℝ) ^ (-(1 + u)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hge1 (by linarith)
    rw [CFT.Hecke.eulerDen, CFT.Hecke.euler_one]
    change ‖(1 : ℂ) - 1 * (v.asIdeal.absNorm : ℂ) ^ (-(1 + (u : ℂ)))‖ ≤ 1
    rw [one_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_neg, ← Complex.ofReal_cpow (Nat.cast_nonneg _),
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hrpow_le1)]
    exact sub_le_self _ (by positivity)
  calc
    u * ‖(1 : CFT.Hecke K).L S (1 + (u : ℂ))‖
      = ‖poleFreeHecke (1 : CFT.Hecke K) S (1 + (u : ℂ))‖ := by
        rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
    _ = ‖poleFreeHecke (1 : CFT.Hecke K) ∅ (1 + (u : ℂ))‖ *
          (∏ v ∈ S, ‖(1 : CFT.Hecke K).eulerDen v (1 + (u : ℂ))‖) := by
        rw [poleFreeHecke_excision, norm_mul, norm_prod]
    _ ≤ ‖poleFreeHecke (1 : CFT.Hecke K) ∅ (1 + (u : ℂ))‖ :=
        mul_le_of_le_one_right (norm_nonneg _) hprod_le1
    _ ≤ M := hM u ⟨hu.le, hu1⟩
    _ ≤ max 1 M := le_max_right _ _

/-- Uniform reciprocal Dedekind-zeta bound `‖((1 : CFT.Hecke K).L ∅ (1 + u))⁻¹‖ ≤ C * u`
for all `u > 0`. -/
theorem hecke_zeta_inv_bound :
    ∃ C_zi : ℝ, 1 ≤ C_zi ∧
      ∀ u : ℝ, 0 < u → ‖((1 : CFT.Hecke K).L ∅ (1 + (u : ℂ)))⁻¹‖ ≤ C_zi * u := by
  have hcont : ContinuousOn (fun u : ℝ => (poleFreeHecke (1 : CFT.Hecke K) ∅ (1 + (u : ℂ)))⁻¹)
      (Icc 0 1) := by
    refine ContinuousOn.inv₀ ?_ fun u hu =>
      poleFreeHecke_ne_zero (1 : CFT.Hecke K) ∅ (by simp; linarith [hu.1])
    exact ((differentiable_poleFreeHecke (1 : CFT.Hecke K) ∅).continuous.comp
      (continuous_const.add Complex.continuous_ofReal)).continuousOn
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  obtain ⟨B, hB, hl⟩ := uniformHeckeL (K := K)
  refine ⟨max B D, hB.trans (le_max_left _ _), fun u hu => ?_⟩
  have hne1 : (1 : ℂ) + (u : ℂ) ≠ 1 := by simpa using hu.ne'
  rcases le_total u 1 with hub | hub
  · rw [← invHecke_eq (1 : CFT.Hecke K) ∅ hne1]
    simp only [invHecke, ↓reduceIte, add_sub_cancel_left]
    rw [div_eq_mul_inv, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hu, mul_comm u]
    exact mul_le_mul_of_nonneg_right ((hD u ⟨hu.le, hub⟩).trans (le_max_right _ _)) hu.le
  · have hz := (hl (1 : CFT.Hecke K) ∅ (1 + (u : ℂ)) (by simp; linarith)).2
    have hn : 0 < ‖(1 : CFT.Hecke K).L ∅ (1 + (u : ℂ))‖ :=
      pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one hz) (by linarith)
    rw [norm_inv]
    have hi : ‖(1 : CFT.Hecke K).L ∅ (1 + (u : ℂ))‖⁻¹ ≤ B :=
      (inv_le_iff_one_le_mul₀ hn).mpr (by linarith)
    exact (hi.trans (le_max_left B D)).trans
      (le_mul_of_one_le_right (le_trans (by linarith) (le_max_left B D)) hub)

/-- Deleted-place ratio bound `∏_{v ∈ S} |(1 - (N v)⁻¹) / (1 - (N v)^(-1-h))| ≤ 1` for `h > 0`. -/
lemma hecke_deleted_ratio_le_one (S : Finset (FinPlace K)) {h : ℝ} (hh : 0 < h) :
    (∏ v ∈ S, ‖(1 : CFT.Hecke K).eulerDen v 1‖) /
      (∏ v ∈ S, ‖(1 : CFT.Hecke K).eulerDen v (1 + (h : ℂ))‖) ≤ 1 := by
  have hden_pos : 0 < ∏ v ∈ S, ‖(1 : CFT.Hecke K).eulerDen v (1 + (h : ℂ))‖ :=
    Finset.prod_pos fun v _ => norm_pos_iff.mpr
      ((1 : CFT.Hecke K).den_ne v (by simp; linarith))
  rw [div_le_one hden_pos]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => ?_
  have hge1 : (1 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
    have : 1 < v.asIdeal.absNorm := HeightOneSpectrum.one_lt_absNorm v
    exact_mod_cast this.le
  have hpow_le : (v.asIdeal.absNorm : ℝ) ^ (-(1 + h)) ≤ (v.asIdeal.absNorm : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
  have hinv_le1 : (v.asIdeal.absNorm : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
  rw [CFT.Hecke.eulerDen, CFT.Hecke.eulerDen, CFT.Hecke.euler_one]
  change ‖(1 : ℂ) - 1 * (v.asIdeal.absNorm : ℂ) ^ (-(1 : ℂ))‖ ≤
    ‖(1 : ℂ) - 1 * (v.asIdeal.absNorm : ℂ) ^ (-(1 + (h : ℂ)))‖
  rw [one_mul, one_mul, Complex.cpow_neg_one, ← Complex.ofReal_natCast,
    ← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_add,
    ← Complex.ofReal_neg, ← Complex.ofReal_cpow (Nat.cast_nonneg _),
    ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hinv_le1),
    abs_of_nonneg (sub_nonneg.mpr (hpow_le.trans hinv_le1))]
  linarith

/-- Uniform residue-times-inverse bound `‖regularHecke ψ S 1 * invHecke ψ S (1 + h)‖ ≤ C * h`
when `ψ = 1` (and `0` otherwise), completely independent of `S : Finset (FinPlace K)`. -/
theorem hecke_residue_ratio_bound :
    ∃ C_res : ℝ, 1 ≤ C_res ∧
      ∀ (ψ : CFT.Hecke K) (S : Finset (FinPlace K)) (h : ℝ), 0 < h →
        ‖regularHecke ψ S 1 * invHecke ψ S (1 + (h : ℂ))‖ ≤
          if ψ = 1 then C_res * h else 0 := by
  obtain ⟨C_zi, hC_zi, hzi⟩ := hecke_zeta_inv_bound (K := K)
  let κ : ℝ := max 1 ‖poleFreeHecke (1 : CFT.Hecke K) ∅ 1‖
  have hκ_ge1 : 1 ≤ κ := le_max_left _ _
  refine ⟨κ * C_zi, one_le_mul_of_one_le_of_one_le hκ_ge1 hC_zi, fun ψ S h hh => ?_⟩
  by_cases hψ : ψ = 1
  · subst hψ
    have hne1 : (1 : ℂ) + (h : ℂ) ≠ 1 := by simpa using hh.ne'
    simp only [↓reduceIte, regularHecke, invHecke_eq (1 : CFT.Hecke K) S hne1]
    rw [poleFreeHecke_excision, CFT.Hecke.L_excision, mul_inv,
      norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, norm_prod, norm_prod]
    have hdel := hecke_deleted_ratio_le_one S hh
    have h1 :
        (∏ v ∈ S, ‖(1 : CFT.Hecke K).eulerDen v 1‖) *
          (∏ v ∈ S, ‖(1 : CFT.Hecke K).eulerDen v (1 + (h : ℂ))‖)⁻¹ ≤ 1 := by
      rwa [← div_eq_mul_inv]
    have hzi' : ‖(1 : CFT.Hecke K).L ∅ (1 + (h : ℂ))‖⁻¹ ≤ C_zi * h := by
      simpa [norm_inv] using hzi h hh
    calc
      ‖poleFreeHecke (1 : CFT.Hecke K) ∅ 1‖ *
          (∏ v ∈ S, ‖(1 : CFT.Hecke K).eulerDen v 1‖) *
          (‖(1 : CFT.Hecke K).L ∅ (1 + (h : ℂ))‖⁻¹ *
            (∏ v ∈ S, ‖(1 : CFT.Hecke K).eulerDen v (1 + (h : ℂ))‖)⁻¹)
        = (‖poleFreeHecke (1 : CFT.Hecke K) ∅ 1‖ *
            ‖(1 : CFT.Hecke K).L ∅ (1 + (h : ℂ))‖⁻¹) *
            ((∏ v ∈ S, ‖(1 : CFT.Hecke K).eulerDen v 1‖) *
              (∏ v ∈ S, ‖(1 : CFT.Hecke K).eulerDen v (1 + (h : ℂ))‖)⁻¹) := by ring
      _ ≤ ‖poleFreeHecke (1 : CFT.Hecke K) ∅ 1‖ *
            ‖(1 : CFT.Hecke K).L ∅ (1 + (h : ℂ))‖⁻¹ :=
          mul_le_of_le_one_right (by positivity) h1
      _ ≤ κ * (C_zi * h) :=
          mul_le_mul (le_max_right _ _) hzi' (by positivity) (by positivity)
      _ = κ * C_zi * h := by ring
  · simp [regularHecke, hψ]

end SubpowerBounds

end TruthMines.Results.HeckeTwistDensity
