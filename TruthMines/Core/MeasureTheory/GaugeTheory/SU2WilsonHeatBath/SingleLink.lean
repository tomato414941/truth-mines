module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonHeatBath.Staples
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# The native Wilson single-link conditional measure and its Creutz polar form

Gattringer–Lang, Quantum Chromodynamics on the Lattice, §4.3.1.
The conditional density uses the actual exterior staple matrix at every rank.
The SU(2) polar witnesses are chosen from the exterior data independently of the coupling.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Filter Set Finset Matrix ProbabilityTheory SU2WilsonBessel
open scoped BigOperators Matrix

/-- The actual sum of the oriented three-link staples at a link. -/
noncomputable def linkStapleMatrix {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig N L) (e : Link4D L) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ p ∈ WilsonPolymer.sourceFaces {e}, (stapleOfPlaquette U e p).1

private theorem stapleOfPlaquette_update_self {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (U : GaugeConfig N L) (e : Link4D L) (g : SUN N)
    {p : Plaquette4D L} (hp : p ∈ (WilsonPolymer.sourceFaces {e})) :
    stapleOfPlaquette (Function.update U e g) e p = stapleOfPlaquette U e p := by
  have hp_mem := (mem_sourceFaces_singleton_iff e p).mp hp
  rcases p with ⟨⟨z, α, γ⟩, hlt⟩
  have hαγ : α ≠ γ := ne_of_lt hlt
  have hsh_α : shiftSite z α ≠ z := shiftSite_ne_self_of_ge2 hge2 z α
  have hsh_γ : shiftSite z γ ≠ z := shiftSite_ne_self_of_ge2 hge2 z γ
  have h12 : ((z, α) : Link4D L) ≠ (shiftSite z α, γ) := fun h => hαγ (Prod.mk.inj h).2
  have h13 : ((z, α) : Link4D L) ≠ (shiftSite z γ, α) := fun h => hsh_γ (Prod.mk.inj h).1.symm
  have h14 : ((z, α) : Link4D L) ≠ (z, γ) := fun h => hαγ (Prod.mk.inj h).2
  have h23 : ((shiftSite z α, γ) : Link4D L) ≠ (shiftSite z γ, α) :=
    fun h => hαγ.symm (Prod.mk.inj h).2
  have h24 : ((shiftSite z α, γ) : Link4D L) ≠ (z, γ) := fun h => hsh_α (Prod.mk.inj h).1
  have h34 : ((shiftSite z γ, α) : Link4D L) ≠ (z, γ) := fun h => hαγ (Prod.mk.inj h).2
  simp only [plaquetteEdgeSet_eq_boundary, Finset.mem_insert, Finset.mem_singleton] at hp_mem
  rcases hp_mem with rfl | rfl | rfl | rfl
  · unfold stapleOfPlaquette; dsimp only; simp only [↓reduceIte]
    rw [Function.update_of_ne h12.symm, Function.update_of_ne h13.symm,
      Function.update_of_ne h14.symm]
  · unfold stapleOfPlaquette; dsimp only; simp only [h12.symm, ↓reduceIte]
    rw [Function.update_of_ne h23.symm, Function.update_of_ne h24.symm, Function.update_of_ne h12]
  · unfold stapleOfPlaquette; dsimp only; simp only [h13.symm, h23.symm, ↓reduceIte]
    rw [Function.update_of_ne h23, Function.update_of_ne h13, Function.update_of_ne h34.symm]
  · unfold stapleOfPlaquette; dsimp only; simp only [h14.symm, h24.symm, h34.symm, ↓reduceIte]
    rw [Function.update_of_ne h34, Function.update_of_ne h24, Function.update_of_ne h14]

/-- The true staple matrix depends only on the configuration off the selected link. -/
theorem linkStapleMatrix_update_eq_self {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (U : GaugeConfig N L) (e : Link4D L) (g : SUN N) :
    linkStapleMatrix (Function.update U e g) e = linkStapleMatrix U e := by
  unfold linkStapleMatrix
  exact Finset.sum_congr rfl fun p hp => by rw [stapleOfPlaquette_update_self hge2 U e g hp]

/-- The unnormalized single-link Wilson density (any exterior staple matrix). -/
noncomputable def stapleWeight {N : ℕ} (β : ℝ)
    (A : Matrix (Fin N) (Fin N) ℂ) (g : SUN N) : ℝ :=
  Real.exp (β * ((g.1 * A).trace.re / (N : ℝ)))

noncomputable def stapleNormalizer {N : ℕ} (β : ℝ)
    (A : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∫ g : SUN N, stapleWeight β A g ∂(sunHaar N)

theorem continuous_stapleWeight {N : ℕ} (β : ℝ) (A : Matrix (Fin N) (Fin N) ℂ) :
    Continuous (stapleWeight β A) := by
  unfold stapleWeight
  exact Real.continuous_exp.comp (continuous_const.mul
    ((Complex.continuous_re.comp
      ((continuous_subtype_val.mul continuous_const : Continuous fun g : SUN N => g.1 * A).matrix_trace)).div_const _))

theorem stapleNormalizer_pos {N : ℕ} (β : ℝ) (A : Matrix (Fin N) (Fin N) ℂ) :
    0 < stapleNormalizer β A := by
  have hc := continuous_stapleWeight β A
  have hi : Integrable (stapleWeight β A) (sunHaar N) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨g₀, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  have hle := integral_mono (integrable_const (stapleWeight β A g₀)) hi
    (fun g => hmin (mem_univ g))
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
    smul_eq_mul, one_mul] at hle
  exact lt_of_lt_of_le (Real.exp_pos _) hle

/-- The canonical replacement at one link separates the actual local Wilson weight
from a positive exterior factor, with the same staple matrix for every replacement. -/
theorem singleton_update_boltzmann {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (β : ℝ) (e : Link4D L) (U : GaugeConfig N L)
    (g : SUN N) :
    boltzmannWeight β (Function.update U e g) =
      Real.exp (-β * ∑ p ∈ Finset.univ.filter (fun p => p ∉ WilsonPolymer.sourceFaces {e}),
          (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) -
        β * ((WilsonPolymer.sourceFaces {e}).card : ℝ)) *
      stapleWeight β (linkStapleMatrix U e) g := by
  let S := WilsonPolymer.sourceFaces {e}
  let F : Plaquette4D L → ℝ := fun p =>
    1 - (plaquetteHolonomy (Function.update U e g) p).1.trace.re / (N : ℝ)
  have hsplit := (Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Plaquette4D L))) (p := fun p => p ∈ S) (f := F)).symm
  have hfilt : Finset.univ.filter (fun p => p ∈ S) = S := by ext p; simp
  rw [hfilt] at hsplit
  have hn : (∑ p ∈ Finset.univ.filter (fun p => p ∉ S), F p) =
      ∑ p ∈ Finset.univ.filter (fun p => p ∉ S),
        (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hn' := (Finset.mem_filter.mp hp).2
    have he : e ∉ plaquetteEdgeSet p := fun h => hn' ((mem_sourceFaces_singleton_iff e p).mpr h)
    have hh : plaquetteHolonomy (Function.update U e g) p = plaquetteHolonomy U p :=
      WilsonPolymer.plaquetteHolonomy_eq_of_edge_agreement p fun i => by
        have hi : WilsonGradient.plaquetteEdge p i ≠ e := fun h =>
          he (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
        exact Function.update_of_ne hi g U
    dsimp only [F]
    rw [hh]
  have hi : (∑ p ∈ S, (plaquetteHolonomy (Function.update U e g) p).1.trace.re /
      (N : ℝ)) = (g.1 * linkStapleMatrix U e).trace.re / (N : ℝ) := by
    rw [← Finset.sum_div]
    congr 1
    calc
      _ = ∑ p ∈ S, (g.1 * (stapleOfPlaquette U e p).1).trace.re :=
        Finset.sum_congr rfl fun p hp => trace_re_plaquetteHolonomy_update hge2 U e g hp
      _ = _ := by
        unfold linkStapleMatrix
        rw [Matrix.mul_sum]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply, Complex.re_sum]
        rw [Finset.sum_comm]
  have hi' : (∑ p ∈ S, F p) =
      (S.card : ℝ) - (g.1 * linkStapleMatrix U e).trace.re / (N : ℝ) := by
    dsimp only [F]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hi]
  unfold boltzmannWeight wilsonAction stapleWeight
  change Real.exp (-(β * ∑ p, F p)) = _
  rw [hsplit, hn, hi', ← Real.exp_add]
  congr 1
  ring

/-- At every rank the genuine heat bath acts on single-link observables by the
normalized exponential density formed with the actual staple matrix. -/
theorem singleton_blockHeatBath_eq_staple {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (β : ℝ) (e : Link4D L) (U : GaugeConfig N L)
    {φ : SUN N → ℝ} (hφ : Continuous φ) :
    blockHeatBath N β {e} (fun X => φ (X e)) U =
      (∫ g : SUN N, φ g * stapleWeight β (linkStapleMatrix U e) g ∂(sunHaar N)) /
        stapleNormalizer β (linkStapleMatrix U e) := by
  let C : ℝ := -β * ∑ p ∈ Finset.univ.filter (fun p => p ∉ WilsonPolymer.sourceFaces {e}),
    (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) -
      β * ((WilsonPolymer.sourceFaces {e}).card : ℝ)
  let w := stapleWeight β (linkStapleMatrix U e)
  have hw : Continuous w := continuous_stapleWeight _ _
  have hs (W : GaugeConfig N L) : spliceConfig {e} W U = Function.update U e (W e) := by
    funext j
    by_cases hj : j = e
    · subst j; simp [spliceConfig, Finset.piecewise]
    · simp [spliceConfig, Finset.piecewise, hj]
  have hb (g : SUN N) : boltzmannWeight β (Function.update U e g) = Real.exp C * w g :=
    singleton_update_boltzmann hge2 β e U g
  have hmp : MeasurePreserving (fun W : GaugeConfig N L => W e)
      (configHaar N L) (sunHaar N) :=
    MeasureTheory.measurePreserving_eval (fun _ : Link4D L => sunHaar N) e
  unfold blockHeatBath blockPartition
  simp_rw [hs, Function.update_self, hb]
  have hn : (fun W : GaugeConfig N L => (Real.exp C * w (W e)) * φ (W e)) =
      fun W => Real.exp C * (φ (W e) * w (W e)) := by funext W; ring
  rw [hn, integral_const_mul, integral_const_mul, mul_div_mul_left _ _ (Real.exp_pos C).ne']
  have hnum : (∫ W : GaugeConfig N L, φ (W e) * w (W e) ∂(configHaar N L)) =
      ∫ g : SUN N, φ g * w g ∂(sunHaar N) := by
    rw [← hmp.map_eq, integral_map (measurable_pi_apply e).aemeasurable
      (hφ.mul hw).aestronglyMeasurable]
  have hden : (∫ W : GaugeConfig N L, w (W e) ∂(configHaar N L)) =
      ∫ g : SUN N, w g ∂(sunHaar N) := by
    rw [← hmp.map_eq, integral_map (measurable_pi_apply e).aemeasurable hw.aestronglyMeasurable]
  rw [hnum, hden]
  rfl

/-- Exact pushforward of the existing heat-bath probability measure to the chosen
link, with the general-rank matrix staple density. -/
theorem singleton_blockHeatBathMeasure_eq_staple {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (hge2 : ∀ μ, 2 ≤ L μ) (β : ℝ)
    (e : Link4D L) (U : GaugeConfig N L) :
    Measure.map (fun X : GaugeConfig N L => X e) (blockHeatBathMeasure N β {e} U) =
      (sunHaar N).withDensity (fun g => ENNReal.ofReal
        (stapleWeight β (linkStapleMatrix U e) g / stapleNormalizer β (linkStapleMatrix U e))) := by
  let w := stapleWeight β (linkStapleMatrix U e)
  let Z := stapleNormalizer β (linkStapleMatrix U e)
  have hw : Continuous w := continuous_stapleWeight _ _
  have hZ : 0 < Z := stapleNormalizer_pos _ _
  let d : SUN N → ℝ := fun g => w g / Z
  have hd : Continuous d := hw.div_const Z
  have hdnn (g : SUN N) : 0 ≤ d g := div_nonneg (Real.exp_pos _).le hZ.le
  have hid : Integrable d (sunHaar N) :=
    hd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let : IsFiniteMeasure ((sunHaar N).withDensity (fun g => ENNReal.ofReal (d g))) :=
    isFiniteMeasure_withDensity_ofReal hid.hasFiniteIntegral
  let _ := (blockHeatBathMeasure N β {e} U).isFiniteMeasure_map
    (fun X : GaugeConfig N L => X e)
  change Measure.map (fun X : GaugeConfig N L => X e) _ =
    (sunHaar N).withDensity (fun g => ENNReal.ofReal (d g))
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let φ : SUN N → ℝ := fun g => f g
  have hφ : Continuous φ := f.continuous
  have hEval : Continuous (fun X : GaugeConfig N L => X e) := continuous_apply e
  change (∫ g, φ g ∂Measure.map (fun X : GaugeConfig N L => X e)
    (blockHeatBathMeasure N β {e} U)) =
      ∫ g, φ g ∂(sunHaar N).withDensity (fun g => ENNReal.ofReal (d g))
  rw [integral_map hEval.measurable.aemeasurable hφ.aestronglyMeasurable]
  rw [integral_blockHeatBathMeasure N β {e} U (F := fun X => φ (X e)) (hφ.comp hEval)]
  rw [singleton_blockHeatBath_eq_staple hge2 β e U hφ]
  have hdm : AEMeasurable (fun g => ENNReal.ofReal (d g)) (sunHaar N) :=
    (ENNReal.continuous_ofReal.comp hd).aemeasurable
  rw [integral_withDensity_eq_integral_toReal_smul₀ hdm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hdnn _), smul_eq_mul]
  change (∫ g, φ g * w g ∂(sunHaar N)) / Z = ∫ g, d g * φ g ∂(sunHaar N)
  rw [show (fun g => d g * φ g) = fun g => Z⁻¹ * (φ g * w g) by
    funext g; dsimp only [d]; ring, integral_const_mul]
  ring

/-- The SU(2) polar form is the actual staple sum, including the zero sum, and
the witnesses are chosen without reference to beta. -/
theorem su2_linkStapleMatrix_polar {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e : Link4D L) (U : GaugeConfig 2 L) :
    ∃ (κ : ℝ) (V : SUN 2), 0 ≤ κ ∧ κ ≤ 6 ∧
      linkStapleMatrix U e = (κ : ℂ) • (V⁻¹).1 := by
  obtain ⟨κ, V, hn, hc, hmat⟩ :=
    su2_sum_eq_norm_smul (WilsonPolymer.sourceFaces {e}) (stapleOfPlaquette U e)
  have h6 : (WilsonPolymer.sourceFaces ({e} : Finset (Link4D L))).card ≤ 6 := by
    simpa using WilsonPolymer.card_sourceFaces_le ({e} : Finset (Link4D L))
  exact ⟨κ, V⁻¹, hn, hc.trans (Nat.cast_le.mpr h6), by simpa [linkStapleMatrix] using hmat⟩

/-- In every nonnegative polar decomposition, the concentration prefactor
is the square root of the determinant of the actual staple matrix (Eq. (5)). -/
theorem su2_staple_polar_det {A : Matrix (Fin 2) (Fin 2) ℂ} {κ : ℝ} {V : SUN 2}
    (hn : 0 ≤ κ) (hA : A = (κ : ℂ) • (V⁻¹).1) :
    κ = Real.sqrt A.det.re := by
  have hV : (V⁻¹ : SUN 2).1.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp (V⁻¹).2).2
  have he : A.det = ((κ ^ 2 : ℝ) : ℂ) := by
    rw [hA, Matrix.det_smul, Fintype.card_fin, hV, mul_one]
    norm_cast
  rw [he, Complex.ofReal_re, Real.sqrt_sq hn]

theorem stapleWeight_polar {A : Matrix (Fin 2) (Fin 2) ℂ} {κ : ℝ} {V : SUN 2}
    (h : A = (κ : ℂ) • (V⁻¹).1) (β : ℝ) (g : SUN 2) :
    stapleWeight β A g = Real.exp ((β * κ) * halfTrace (g * V⁻¹)) := by
  unfold stapleWeight halfTrace
  rw [h, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  change β * (κ * ((g * V⁻¹).1.trace.re) / 2) = _
  ring

/-- The explicit SU(2) conditional law for all couplings and continuous
single-link test observables, with the actual polar staple decomposition. -/
theorem su2_singleton_blockHeatBath_eq_vmf {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (e : Link4D L) (U : GaugeConfig 2 L) :
    ∃ (κ : ℝ) (V : SUN 2), 0 ≤ κ ∧ κ ≤ 6 ∧ linkStapleMatrix U e = (κ : ℂ) • (V⁻¹).1 ∧
      ∀ (β : ℝ) {φ : SUN 2 → ℝ}, Continuous φ →
        blockHeatBath 2 β {e} (fun X => φ (X e)) U =
          (∫ g : SUN 2, φ g * Real.exp ((β * κ) * halfTrace (g * V⁻¹)) ∂(sunHaar 2)) /
            (∫ g : SUN 2, Real.exp ((β * κ) * halfTrace (g * V⁻¹)) ∂(sunHaar 2)) := by
  obtain ⟨κ, V, hn, h6, hmat⟩ := su2_linkStapleMatrix_polar e U
  refine ⟨κ, V, hn, h6, hmat, ?_⟩
  intro β φ hφ
  rw [singleton_blockHeatBath_eq_staple hge2 β e U hφ]
  unfold stapleNormalizer
  simp_rw [stapleWeight_polar hmat]

/-- The explicit Creutz measure law with the coupling-independent staple witnesses. -/
theorem su2_singleton_blockHeatBathMeasure_eq_vmf {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (e : Link4D L) (U : GaugeConfig 2 L) :
    ∃ (κ : ℝ) (V : SUN 2), 0 ≤ κ ∧ κ ≤ 6 ∧ linkStapleMatrix U e = (κ : ℂ) • (V⁻¹).1 ∧
      ∀ β : ℝ, Measure.map (fun X : GaugeConfig 2 L => X e) (blockHeatBathMeasure 2 β {e} U) =
        (sunHaar 2).withDensity (fun g => ENNReal.ofReal
          (Real.exp ((β * κ) * halfTrace (g * V⁻¹)) /
            ∫ h : SUN 2, Real.exp ((β * κ) * halfTrace (h * V⁻¹)) ∂(sunHaar 2))) := by
  obtain ⟨κ, V, hn, h6, hmat⟩ := su2_linkStapleMatrix_polar e U
  refine ⟨κ, V, hn, h6, hmat, ?_⟩
  intro β
  rw [singleton_blockHeatBathMeasure_eq_staple hge2]
  unfold stapleNormalizer
  simp_rw [stapleWeight_polar hmat]

/-- The density is the conditional probability under the actual finite-volume
Wilson law, given all exterior links, for every measurable single-link event. -/
theorem wilsonMeasure_condExp_singleton_staple {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (β : ℝ) (e : Link4D L) {A : Set (SUN N)} (hA : MeasurableSet A) :
    (wilsonMeasure N L β)[((fun X : GaugeConfig N L => X e) ⁻¹' A).indicator
      (fun _ => (1 : ℝ)) | cylinderEvents (({e} : Finset (Link4D L)) : Set (Link4D L))ᶜ] =ᵐ[wilsonMeasure N L β]
      fun U => ((sunHaar N).withDensity (fun g => ENNReal.ofReal
        (stapleWeight β (linkStapleMatrix U e) g / stapleNormalizer β (linkStapleMatrix U e)))).real A := by
  have he : Measurable (fun X : GaugeConfig N L => X e) := measurable_pi_apply e
  filter_upwards [wilsonMeasure_condExp_block N β {e} (he hA)] with U hU
  rw [hU]
  change (blockHeatBathMeasure N β {e} U).real _ = _
  rw [Measure.real, Measure.real, ← singleton_blockHeatBathMeasure_eq_staple hge2 β e U,
    Measure.map_apply he hA]

end TruthMines.Core.MeasureTheory.GaugeTheory
