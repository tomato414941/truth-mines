import TruthMines.NeumannCount.Fourier
import TruthMines.NeumannUniversal.Integral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Plane wave pairings on a bounded set

Continuity, derivatives and Plancherel for `ξ ↦ ∫_Ω conj g · exp (i s ξ·x)` with `g ∈ L²(Ω)`.
-/

open MeasureTheory FourierTransform Set
open scoped InnerProductSpace ComplexConjugate Real

noncomputable section
namespace TruthMines.NeumannUniversal

variable {n : ℕ} {Ω : Set (Space n)}

/-- Plane wave with frequency `s ξ`. -/
def osc (s : ℝ) (ξ x : Space n) : ℂ := Complex.exp (Complex.I * ((s * ⟪ξ, x⟫_ℝ : ℝ) : ℂ))

lemma norm_osc (s : ℝ) (ξ x : Space n) : ‖osc s ξ x‖ = 1 := by
  rw [osc, mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma osc_contDiff (s : ℝ) (ξ : Space n) : ContDiff ℝ ⊤ (osc s ξ) := by
  unfold osc
  have h : ContDiff ℝ ⊤ fun x : Space n => s * ⟪ξ, x⟫_ℝ :=
    contDiff_const.mul (contDiff_const.inner ℝ contDiff_id)
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h)).cexp

lemma osc_continuous_left (s : ℝ) (x : Space n) : Continuous fun ξ => osc s ξ x := by
  unfold osc; fun_prop

/-- Pairing of an `L²` function with a plane wave. -/
def pair (Ω : Set (Space n)) (s : ℝ) (g : Space n → ℂ) (ξ : Space n) : ℂ :=
  ∫ x in Ω, conj (g x) * osc s ξ x

lemma pair_continuous {g : Space n → ℂ} (hg : IntegrableOn g Ω) (s : ℝ) :
    Continuous (pair Ω s g) := by
  refine continuous_of_dominated (bound := fun x => ‖g x‖) (fun ξ => ?_) (fun ξ => ?_) hg.norm ?_
  · exact (Complex.continuous_conj.comp_aestronglyMeasurable hg.1).mul
      (osc_contDiff s ξ).continuous.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by rw [norm_mul, norm_osc]; simp
  · exact Filter.Eventually.of_forall fun x => continuous_const.mul (osc_continuous_left s x)

lemma pair_deriv {g : Space n → ℂ} (hg : IntegrableOn g Ω) (hΩ : MeasurableSet Ω) (s : ℝ)
    {R : ℝ} (hR : ∀ x ∈ Ω, ‖x‖ ≤ R) (a : Fin n) (ξ : Space n) :
    HasLineDerivAt ℝ (pair Ω s g)
      (∫ x in Ω, conj (g x) * (Complex.I * ((s * x a : ℝ) : ℂ) * osc s ξ x)) ξ (dir a) := by
  have hm : ∀ t : ℝ, AEStronglyMeasurable (fun x => conj (g x) * osc s (ξ + t • dir a) x)
      (volume.restrict Ω) := fun t =>
    (Complex.continuous_conj.comp_aestronglyMeasurable hg.1).mul
      (osc_contDiff s _).continuous.aestronglyMeasurable
  have hdiff : ∀ (x : Space n) (t : ℝ), HasDerivAt (fun t : ℝ => conj (g x) * osc s (ξ + t • dir a) x)
      (conj (g x) * (Complex.I * ((s * x a : ℝ) : ℂ) * osc s (ξ + t • dir a) x)) t := fun x t => by
    have h1 : HasDerivAt (fun t : ℝ => s * ⟪ξ + t • dir a, x⟫_ℝ) (s * x a) t := by
      have h2 : (fun t : ℝ => s * ⟪ξ + t • dir a, x⟫_ℝ) = fun t => s * ⟪ξ, x⟫_ℝ + t * (s * x a) := by
        funext t
        simp only [inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left]
        simp; ring
      rw [h2]
      simpa using ((hasDerivAt_id t).mul_const (s * x a)).const_add (s * ⟪ξ, x⟫_ℝ)
    have h3 := ((h1.ofReal_comp.const_mul Complex.I).cexp).const_mul (conj (g x))
    refine h3.congr_deriv ?_
    rw [osc]; ring
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict Ω)
    (F := fun t x => conj (g x) * osc s (ξ + t • dir a) x)
    (F' := fun t x => conj (g x) * (Complex.I * ((s * x a : ℝ) : ℂ) * osc s (ξ + t • dir a) x))
    (x₀ := (0 : ℝ)) (s := univ) (bound := fun x => ‖g x‖ * (|s| * R)) Filter.univ_mem
    (Filter.Eventually.of_forall hm)
    ((hg.norm).mono' (hm 0) (Filter.Eventually.of_forall fun x => by
      rw [norm_mul, norm_osc]; simp))
    ?_ ?_ (hg.norm.mul_const _)
    (Filter.Eventually.of_forall fun x t _ => hdiff x t)
  · have h2 := h.2
    simp only [zero_smul, add_zero] at h2
    exact h2
  · refine (Complex.continuous_conj.comp_aestronglyMeasurable hg.1).mul ?_
    have h1 := (osc_contDiff s (ξ + (0 : ℝ) • dir a)).continuous
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · filter_upwards [ae_restrict_mem hΩ] with x hx t _
    rw [norm_mul, norm_mul, norm_mul, norm_osc, Complex.norm_I, Complex.norm_real, norm_mul,
      Real.norm_eq_abs, RCLike.norm_conj, one_mul, mul_one]
    gcongr
    exact (PiLp.norm_apply_le x a).trans (hR x hx)

lemma pair_fourier (hΩ : MeasurableSet Ω) {s : ℝ} (g : Space n → ℂ) (ξ : Space n) :
    conj (pair Ω s g ξ) = 𝓕 (Ω.indicator g) ((s / (2 * π)) • ξ) := by
  rw [pair, ← integral_conj, Real.fourier_eq', ← integral_indicator hΩ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Ω
  · simp only [indicator_of_mem hx, map_mul, Complex.conj_conj, smul_eq_mul, osc]
    rw [← Complex.exp_conj, mul_comm]
    congr 2
    rw [inner_smul_right, real_inner_comm]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    field_simp
  · simp [indicator_of_notMem hx]

theorem pair_plancherel (hΩ : MeasurableSet Ω) (hv : volume Ω ≠ ⊤) {s : ℝ} (hs : 0 < s)
    {g h : Space n → ℂ} (hg : MemLp g 2 (volume.restrict Ω))
    (hh : MemLp h 2 (volume.restrict Ω)) :
    Integrable (fun ξ => conj (pair Ω s g ξ) * pair Ω s h ξ) ∧
      ∫ ξ, conj (pair Ω s g ξ) * pair Ω s h ξ =
        (((2 * π / s) ^ n : ℝ) : ℂ) * ∫ x in Ω, conj (h x) * g x := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hv
  have hr : 0 < s / (2 * π) := by positivity
  have hG := (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr hg
  have hH := (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr hh
  have hG1 : Integrable (Ω.indicator g) :=
    (integrable_indicator_iff hΩ).mpr (hg.integrable (by norm_num))
  have hH1 : Integrable (Ω.indicator h) :=
    (integrable_indicator_iff hΩ).mpr (hh.integrable (by norm_num))
  let P : Space n → ℂ := fun η => conj (𝓕 (Ω.indicator h) η) * 𝓕 (Ω.indicator g) η
  have hP : (fun η => ⟪(𝓕 (hH.toLp _) : Lp ℂ 2 volume) η, (𝓕 (hG.toLp _) : Lp ℂ 2 volume) η⟫_ℂ)
      =ᵐ[volume] P := by
    filter_upwards [NeumannCount.fourier_agree hG1 hG, NeumannCount.fourier_agree hH1 hH]
      with η h1 h2
    rw [h1, h2, RCLike.inner_apply]
    exact mul_comm _ _
  have hPi : Integrable P := (L2.integrable_inner _ _).congr hP
  have hPv : ∫ η, P η = ∫ x in Ω, conj (h x) * g x := by
    rw [← integral_congr_ae hP, ← L2.inner_def, Lp.inner_fourier_eq, L2.inner_def,
      ← integral_indicator hΩ]
    refine integral_congr_ae ?_
    filter_upwards [hG.coeFn_toLp, hH.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply]
    by_cases hx : x ∈ Ω
    · simp only [indicator_of_mem hx]; exact mul_comm _ _
    · simp [indicator_of_notMem hx]
  have he : (fun ξ => conj (pair Ω s g ξ) * pair Ω s h ξ) = fun ξ => P ((s / (2 * π)) • ξ) := by
    funext ξ
    simp only [P]
    rw [← pair_fourier hΩ, ← pair_fourier hΩ, Complex.conj_conj, mul_comm]
  rw [he]
  refine ⟨hPi.comp_smul hr.ne', ?_⟩
  rw [Measure.integral_comp_smul, hPv, finrank_euclideanSpace, Fintype.card_fin,
    abs_of_pos (by positivity), Complex.real_smul]
  congr 2
  rw [← inv_pow, inv_div]

end TruthMines.NeumannUniversal
