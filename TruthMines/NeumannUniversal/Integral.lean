import TruthMines.NeumannUniversal.Estimate
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Integration over frequencies

Plancherel turns the mass and the coordinate budget into multiples of the number of low modes.
The radial derivative term is a divergence against a compactly supported field, so it cancels.
-/

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

noncomputable section
namespace TruthMines.NeumannUniversal

variable {n : ℕ} {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- Coordinate direction. -/
abbrev dir (a : Fin n) : Space n := EuclideanSpace.single a 1

/-- Calculus and Plancherel for the plane waves of a model. -/
structure WaveCalculus (M : WaveModel n V L) (κ : ℝ) : Prop where
  nonneg : 0 ≤ κ
  cont : ∀ g : L, Continuous fun ξ => ⟪g, M.J (M.W ξ)⟫_ℂ
  deriv : ∀ (g : L) (a : Fin n) (ξ : Space n),
    HasLineDerivAt ℝ (fun η => ⟪g, M.J (M.W η)⟫_ℂ)
      (Complex.I * ⟪g, M.x a (M.J (M.W ξ))⟫_ℂ) ξ (dir a)
  int : ∀ g h : L, Integrable fun ξ => conj ⟪g, M.J (M.W ξ)⟫_ℂ * ⟪h, M.J (M.W ξ)⟫_ℂ
  plancherel : ∀ g h : L,
    ∫ ξ, conj ⟪g, M.J (M.W ξ)⟫_ℂ * ⟪h, M.J (M.W ξ)⟫_ℂ = (κ : ℂ) * ⟪h, g⟫_ℂ

/-- A compactly supported function with continuous line derivative has zero mean derivative. -/
lemma integral_lineDeriv_zero {F F' : Space n → ℝ} (v : Space n) (hF : Continuous F)
    (hF' : Continuous F') (hs : HasCompactSupport F) (hs' : HasCompactSupport F')
    (hd : ∀ ξ, HasLineDerivAt ℝ F (F' ξ) ξ v) : ∫ ξ, F' ξ = 0 := by
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
    (f := fun _ : Space n => (1 : ℝ)) (f' := fun _ => 0) (g := F) (g' := F') (v := v)
    (B := ContinuousLinearMap.mul ℝ ℝ) (by simp)
    (by simpa using hF'.integrable_of_hasCompactSupport hs')
    (by simpa using hF.integrable_of_hasCompactSupport hs)
    (fun ξ _ => by simpa [HasLineDerivAt] using hasDerivAt_const (0 : ℝ) (1 : ℝ)) (fun ξ _ => hd ξ)
  simpa using h

lemma hasLineDerivAt_normSq (ξ : Space n) (a : Fin n) :
    HasLineDerivAt ℝ (fun η : Space n => ‖η‖ ^ 2) (2 * ξ a) ξ (dir a) := by
  have h : HasDerivAt (fun s : ℝ => ξ + s • dir a) (dir a) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (dir a)).const_add ξ
  have h2 := h.norm_sq
  simp only [zero_smul, add_zero] at h2
  have h3 : ⟪ξ, dir a⟫_ℝ = ξ a := by simp [EuclideanSpace.inner_single_right]
  rw [h3] at h2
  exact h2

lemma hasLineDerivAt_coord (ξ : Space n) (a : Fin n) :
    HasLineDerivAt ℝ (fun η : Space n => η a) 1 ξ (dir a) := by
  have h : HasDerivAt (fun s : ℝ => ξ a + s * 1) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const 1).const_add (ξ a)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp

namespace WaveModel.LowModes

variable {M : WaveModel n V L} {N : ℕ} (K : M.LowModes N) {κ : ℝ}

/-- Mass minus energy. -/
def gap (ξ : Space n) : ℝ := K.mass ξ - K.energy ξ

lemma coef_continuous (C : WaveCalculus M κ) (j : Fin N) :
    Continuous fun ξ => K.coef j (M.W ξ) := C.cont _

lemma gap_continuous (C : WaveCalculus M κ) : Continuous K.gap := by
  have h := K.coef_continuous C
  unfold gap mass energy
  fun_prop

lemma slope_continuous (C : WaveCalculus M κ) (a : Fin n) :
    Continuous fun ξ => K.slope ξ a := by
  have h := K.coef_continuous C
  have h2 : ∀ j, Continuous fun ξ => ⟪M.J (K.φ j), M.x a (M.J (M.W ξ))⟫_ℂ := fun j => by
    simp_rw [← M.x_symm]; exact C.cont _
  unfold slope
  refine continuous_const.mul (Complex.continuous_im.comp ?_)
  exact continuous_finsetSum _ fun j _ =>
    (Complex.continuous_conj.comp (h j)).mul (continuous_const.mul (h2 j))

lemma gap_deriv (C : WaveCalculus M κ) (ξ : Space n) (a : Fin n) :
    HasLineDerivAt ℝ K.gap (K.slope ξ a) ξ (dir a) := by
  have h : ∀ j, HasDerivAt (fun s : ℝ => (1 - K.μ j) * ‖K.coef j (M.W (ξ + s • dir a))‖ ^ 2)
      ((1 - K.μ j) * (-2 * (conj (K.coef j (M.W ξ)) *
        ⟪M.J (K.φ j), M.x a (M.J (M.W ξ))⟫_ℂ).im)) 0 := fun j => by
    have h1 : HasDerivAt (fun s : ℝ => K.coef j (M.W (ξ + s • dir a)))
      (Complex.I * ⟪M.J (K.φ j), M.x a (M.J (M.W ξ))⟫_ℂ) 0 := C.deriv _ a ξ
    have h2 := h1.norm_sq.const_mul (1 - K.μ j)
    refine h2.congr_deriv ?_
    simp only [zero_smul, add_zero, Complex.inner]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
      Complex.I_im]
    ring
  have hs := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => h j
  have hg : (fun s : ℝ => K.gap (ξ + s • dir a)) =
      fun s : ℝ => ∑ j, (1 - K.μ j) * ‖K.coef j (M.W (ξ + s • dir a))‖ ^ 2 :=
    funext fun s => K.mass_sub_energy _
  change HasDerivAt (fun s : ℝ => K.gap (ξ + s • dir a)) _ 0
  rw [hg]
  refine hs.congr_deriv ?_
  rw [slope, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm (conj _), Complex.im_ofReal_mul]; ring

/-- The divergence of a radial field against the gap integrates to zero. -/
lemma divergence (C : WaveCalculus M κ) {c c' : ℝ → ℝ} {R : ℝ} (hc : ∀ t, HasDerivAt c (c' t) t)
    (hc' : Continuous c') (h0 : ∀ t, R ≤ t → c t = 0) (h0' : ∀ t, R ≤ t → c' t = 0) :
    Integrable (fun ξ : Space n => c (‖ξ‖ ^ 2) * ∑ a, ξ a * K.slope ξ a +
        K.gap ξ * (n * c (‖ξ‖ ^ 2) + 2 * ‖ξ‖ ^ 2 * c' (‖ξ‖ ^ 2))) ∧
      ∫ ξ : Space n, (c (‖ξ‖ ^ 2) * ∑ a, ξ a * K.slope ξ a +
        K.gap ξ * (n * c (‖ξ‖ ^ 2) + 2 * ‖ξ‖ ^ 2 * c' (‖ξ‖ ^ 2))) = 0 := by
  have hcc : Continuous c := continuous_iff_continuousAt.mpr fun t => (hc t).continuousAt
  have hg := K.gap_continuous C
  have hsl := K.slope_continuous C
  let F' : Fin n → Space n → ℝ := fun a ξ =>
    c' (‖ξ‖ ^ 2) * (2 * ξ a) * (ξ a * K.gap ξ) +
      c (‖ξ‖ ^ 2) * (1 * K.gap ξ + ξ a * K.slope ξ a)
  have hsupp : ∀ G : Space n → ℝ, (∀ ξ, R ≤ ‖ξ‖ ^ 2 → G ξ = 0) → HasCompactSupport G := by
    intro G hG
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Space n) (|R| + 1)) fun ξ hξ => ?_
    refine hG ξ ?_
    rw [mem_closedBall_zero_iff, not_le] at hξ
    nlinarith [le_abs_self R, abs_nonneg R]
  have hF'c : ∀ a, Continuous (F' a) := fun a => by
    have := hsl a
    simp only [F']
    fun_prop
  have hF's : ∀ a, HasCompactSupport (F' a) := fun a => hsupp _ fun ξ hξ => by
    simp [F', h0 _ hξ, h0' _ hξ]
  have hz : ∀ a, ∫ ξ, F' a ξ = 0 := fun a => by
    refine integral_lineDeriv_zero (F := fun ξ => c (‖ξ‖ ^ 2) * (ξ a * K.gap ξ)) (dir a)
      (by fun_prop) (hF'c a) (hsupp _ fun ξ hξ => by simp [h0 _ hξ]) (hF's a) fun ξ => ?_
    have h1 : HasDerivAt (fun s : ℝ => c (‖ξ + s • dir a‖ ^ 2)) (c' (‖ξ‖ ^ 2) * (2 * ξ a)) 0 := by
      have h2 : HasDerivAt (fun s : ℝ => ‖ξ + s • dir a‖ ^ 2) (2 * ξ a) 0 :=
        hasLineDerivAt_normSq ξ a
      have h3 : HasDerivAt c (c' (‖ξ‖ ^ 2)) (‖ξ + (0 : ℝ) • dir a‖ ^ 2) := by simpa using hc _
      exact h3.comp (0 : ℝ) h2
    have h4 : HasDerivAt (fun s : ℝ => (ξ + s • dir a) a) 1 0 := hasLineDerivAt_coord ξ a
    have h5 : HasDerivAt (fun s : ℝ => K.gap (ξ + s • dir a)) (K.slope ξ a) 0 :=
      K.gap_deriv C ξ a
    have h6 := h1.mul (h4.mul h5)
    refine h6.congr_deriv ?_
    simp [F']
  have hsum : (fun ξ : Space n => c (‖ξ‖ ^ 2) * ∑ a, ξ a * K.slope ξ a +
        K.gap ξ * (n * c (‖ξ‖ ^ 2) + 2 * ‖ξ‖ ^ 2 * c' (‖ξ‖ ^ 2))) =
      fun ξ => ∑ a, F' a ξ := by
    funext ξ
    have h1 : ∀ a, F' a ξ = 2 * c' (‖ξ‖ ^ 2) * K.gap ξ * ξ a ^ 2 + c (‖ξ‖ ^ 2) * K.gap ξ +
        c (‖ξ‖ ^ 2) * (ξ a * K.slope ξ a) := fun a => by simp only [F']; ring
    rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum (f := fun a => ξ a * K.slope ξ a),
      ← EuclideanSpace.real_norm_sq_eq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hi : ∀ a, Integrable (F' a) := fun a =>
    (hF'c a).integrable_of_hasCompactSupport (hF's a)
  rw [hsum]
  refine ⟨integrable_finsetSum _ fun a _ => hi a, ?_⟩
  rw [integral_finsetSum _ fun a _ => hi a]
  simp [hz]

lemma mass_integral (C : WaveCalculus M κ) :
    Integrable K.mass ∧ ∫ ξ, K.mass ξ = κ * N := by
  have h : ∀ j ξ, ‖K.coef j (M.W ξ)‖ ^ 2 =
      (conj ⟪M.J (K.φ j), M.J (M.W ξ)⟫_ℂ * ⟪M.J (K.φ j), M.J (M.W ξ)⟫_ℂ).re := fun j ξ => by
    rw [Complex.conj_mul']; norm_cast
  have hi : ∀ j, Integrable fun ξ => ‖K.coef j (M.W ξ)‖ ^ 2 := fun j => by
    simp_rw [h j]; exact (C.int _ _).re
  refine ⟨integrable_finsetSum _ fun j _ => hi j, ?_⟩
  unfold mass
  rw [integral_finsetSum _ fun j _ => hi j]
  have h2 : ∀ j, ∫ ξ, ‖K.coef j (M.W ξ)‖ ^ 2 = κ := fun j => by
    simp_rw [h j]
    have h3 := integral_re (𝕜 := ℂ) (C.int (M.J (K.φ j)) (M.J (K.φ j)))
    simp only [RCLike.re_to_complex] at h3
    rw [h3, C.plancherel, K.orth, ite_eq_left rfl]
    simp
  simp [h2, mul_comm]

lemma spread_integral (C : WaveCalculus M κ) :
    Integrable K.spread ∧ ∫ ξ, K.spread ξ ≤ κ * (n * N) := by
  have hi : ∀ a i j, Integrable fun ξ => (conj (K.coef i (M.W ξ)) * K.coef j (M.W ξ) *
      M.B (K.modePos a i) (K.modePos a j)).re := fun a i j =>
    ((C.int (M.J (K.φ i)) (M.J (K.φ j))).mul_const _).re
  have hv : ∀ a i j, ∫ ξ, (conj (K.coef i (M.W ξ)) * K.coef j (M.W ξ) *
      M.B (K.modePos a i) (K.modePos a j)).re =
      if j = i then κ * (M.B (K.modePos a i) (K.modePos a j)).re else 0 := fun a i j => by
    have h3 := integral_re (𝕜 := ℂ) ((C.int (M.J (K.φ i)) (M.J (K.φ j))).mul_const
      (M.B (K.modePos a i) (K.modePos a j)))
    simp only [RCLike.re_to_complex] at h3
    refine h3.trans ?_
    rw [integral_mul_const, C.plancherel, K.orth]
    split_ifs <;> simp
  have he : K.spread = fun ξ => ∑ a, ∑ i, ∑ j, (conj (K.coef i (M.W ξ)) * K.coef j (M.W ξ) *
      M.B (K.modePos a i) (K.modePos a j)).re := funext K.spread_expand
  rw [he]
  refine ⟨integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => hi a i j, ?_⟩
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => hi a i j]
  have h1 : ∀ a, ∫ ξ, ∑ i, ∑ j, (conj (K.coef i (M.W ξ)) * K.coef j (M.W ξ) *
      M.B (K.modePos a i) (K.modePos a j)).re ≤ κ * N := fun a => by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi a i j]
    simp_rw [integral_finsetSum _ fun j _ => hi a _ j, hv]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (K.budget a) C.nonneg
  refine (Finset.sum_le_sum fun a _ => h1 a).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

include K in
/-- Any admissible dual certificate bounds the number of low modes from below. -/
theorem count_bound (C : WaveCalculus M κ) {c c' l : ℝ → ℝ} {R ν θ : ℝ}
    (hν : 0 < ν) (hθ : 0 < θ) (hc : ∀ t, HasDerivAt c (c' t) t) (hc' : Continuous c')
    (h0 : ∀ t, R ≤ t → c t = 0) (h0' : ∀ t, R ≤ t → c' t = 0)
    (hcn : ∀ t, 0 ≤ c t) (hl : ∀ t, 0 ≤ t → 0 ≤ l t)
    (hw : Integrable fun ξ : Space n => (l (‖ξ‖ ^ 2) + c (‖ξ‖ ^ 2) ^ 2 * ‖ξ‖ ^ 2 / ν) *
      (1 - ‖ξ‖ ^ 2))
    (h1 : ∀ t, 0 ≤ t → l t + c t ^ 2 * t / ν - (n * c t + 2 * t * c' t) ≤
      1 - ν * n - (2 + θ) * t * c t)
    (h2 : ∀ t, 0 ≤ t → t ≤ 1 → c t * t * (2 + 1 / θ) ≤ 1 - ν * n - (2 + θ) * t * c t)
    (h3 : ∀ t, 1 ≤ t → c t * (2 + 1 / θ) ≤ 1 - ν * n - (2 + θ) * t * c t) :
    ∫ ξ : Space n, (l (‖ξ‖ ^ 2) + c (‖ξ‖ ^ 2) ^ 2 * ‖ξ‖ ^ 2 / ν) * (1 - ‖ξ‖ ^ 2) ≤ κ * N := by
  obtain ⟨hdi, hd⟩ := K.divergence C hc hc' h0 h0'
  obtain ⟨hmi, hm⟩ := K.mass_integral C
  obtain ⟨hsi, hs⟩ := K.spread_integral C
  have hp : ∀ ξ : Space n, (l (‖ξ‖ ^ 2) + c (‖ξ‖ ^ 2) ^ 2 * ‖ξ‖ ^ 2 / ν) * (1 - ‖ξ‖ ^ 2) ≤
      (c (‖ξ‖ ^ 2) * ∑ a, ξ a * K.slope ξ a +
        K.gap ξ * (n * c (‖ξ‖ ^ 2) + 2 * ‖ξ‖ ^ 2 * c' (‖ξ‖ ^ 2))) +
      ((1 - ν * n) * K.mass ξ + ν * K.spread ξ) := fun ξ => by
    have h := K.pointwise ξ hν hθ (hcn _) (hl _ (sq_nonneg ‖ξ‖)) (h1 _ (sq_nonneg _))
      (h2 _ (sq_nonneg _)) (h3 _)
    rw [gap]; linarith
  have hr := (hmi.const_mul (1 - ν * n)).add (hsi.const_mul ν)
  have h : _ ≤ _ := (integral_mono hw (hdi.add hr) hp).trans_eq (integral_add hdi hr)
  have h5 : ∫ ξ, ((1 - ν * n) * K.mass ξ + ν * K.spread ξ) =
      (1 - ν * n) * (κ * N) + ν * ∫ ξ, K.spread ξ := by
    rw [integral_add (hmi.const_mul _) (hsi.const_mul _), integral_const_mul,
      integral_const_mul, hm]
  rw [hd] at h
  have h6 := mul_le_mul_of_nonneg_left hs hν.le
  have h7 : ∫ ξ : Space n, (l (‖ξ‖ ^ 2) + c (‖ξ‖ ^ 2) ^ 2 * ‖ξ‖ ^ 2 / ν) * (1 - ‖ξ‖ ^ 2) ≤
      0 + ∫ ξ, ((1 - ν * n) * K.mass ξ + ν * K.spread ξ) := h
  rw [h5] at h7
  linarith

end WaveModel.LowModes
end TruthMines.NeumannUniversal
