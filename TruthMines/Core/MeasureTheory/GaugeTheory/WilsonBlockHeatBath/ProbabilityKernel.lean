module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockHeatBath.Kernel
public import TruthMines.Core.Probability.StatMech.Gibbs.FiniteSpins
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.OpenPos
public import TruthMines.Core.MeasureTheory.GaugeTheory.GaugeTransform

/-!
# The Wilson block heat-bath as a probability kernel

The explicit normalized Haar formula is a native Markov kernel, not only
an operator on continuous test functions. We prove its integral formula,
gauge covariance, separated composition, exterior measurability, proper
boundary property, and nested consistency. The resulting native Gibbs
specification has the finite-volume Wilson measure as a Gibbs measure.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory

/-- Positive normalized resampling density on the auxiliary full Haar configuration. -/
def blockHeatBathDensity (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) (U W : GaugeConfig N L) : ℝ≥0∞ :=
  ENNReal.ofReal (boltzmannWeight β (spliceConfig B W U) / blockPartition N β B U)

theorem continuous_blockHeatBathDensity (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) :
    Continuous (fun p : GaugeConfig N L × GaugeConfig N L =>
      blockHeatBathDensity N β B p.1 p.2) := by
  unfold blockHeatBathDensity
  exact ENNReal.continuous_ofReal.comp
    (((continuous_boltzmannWeight β).comp
      ((continuous_spliceConfig B).comp (continuous_snd.prodMk continuous_fst))).div
      ((continuous_blockPartition N β B).comp continuous_fst)
      (fun p => (blockPartition_pos N β B p.1).ne'))

/-- Resample the block using the normalized Haar density and keep the exterior fixed. -/
def blockHeatBathMeasure (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) (U : GaugeConfig N L) : Measure (GaugeConfig N L) :=
  Measure.map (fun W => spliceConfig B W U)
    ((configHaar N L).withDensity (blockHeatBathDensity N β B U))

set_option maxHeartbeats 800000 in
theorem integral_blockHeatBathMeasure (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) (U : GaugeConfig N L)
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    (∫ X, F X ∂blockHeatBathMeasure N β B U) = blockHeatBath N β B F U := by
  have hsplice : Continuous (fun W : GaugeConfig N L => spliceConfig B W U) :=
    (continuous_spliceConfig B).comp (continuous_id.prodMk continuous_const)
  have hc : Continuous (fun W : GaugeConfig N L => boltzmannWeight β (spliceConfig B W U)) :=
    (continuous_boltzmannWeight β).comp hsplice
  have hd : Continuous (blockHeatBathDensity N β B U) := by
    unfold blockHeatBathDensity
    exact ENNReal.continuous_ofReal.comp (hc.div_const (blockPartition N β B U))
  unfold blockHeatBathMeasure
  rw [integral_map hsplice.measurable.aemeasurable hF.aestronglyMeasurable]
  rw [integral_withDensity_eq_integral_toReal_smul₀ hd.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  unfold blockHeatBathDensity blockHeatBath
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (boltzmannWeight_pos β _).le
    (blockPartition_pos N β B U).le), smul_eq_mul]
  calc
    _ = ∫ W : GaugeConfig N L, (blockPartition N β B U)⁻¹ *
        (boltzmannWeight β (spliceConfig B W U) * F (spliceConfig B W U))
          ∂(configHaar N L) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun _ => by ring
    _ = _ := by rw [integral_const_mul]; ring

instance instIsProbabilityMeasureBlockHeatBathMeasure (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) (U : GaugeConfig N L) :
    IsProbabilityMeasure (blockHeatBathMeasure N β B U) := by
  constructor
  have he := integral_blockHeatBathMeasure N β B U
    (F := fun _ => (1:ℝ)) continuous_const
  rw [blockHeatBath_const] at he
  simp only [integral_const, Measure.real, smul_eq_mul, mul_one] at he
  exact (ENNReal.toReal_eq_one_iff _).mp he

theorem blockHeatBathMeasure_apply (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) (U : GaugeConfig N L)
    {A : Set (GaugeConfig N L)} (hA : MeasurableSet A) :
    blockHeatBathMeasure N β B U A =
      ∫⁻ W, (Set.preimage (fun W => spliceConfig B W U) A).indicator
        (blockHeatBathDensity N β B U) W ∂(configHaar N L) := by
  have hsplice : Measurable (fun W : GaugeConfig N L => spliceConfig B W U) :=
    ((continuous_spliceConfig B).comp (continuous_id.prodMk continuous_const)).measurable
  unfold blockHeatBathMeasure
  rw [Measure.map_apply hsplice hA, withDensity_apply _ (hA.preimage hsplice),
    lintegral_indicator (hA.preimage hsplice)]

theorem measurable_blockHeatBathMeasure (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) : Measurable (blockHeatBathMeasure N β B) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp_rw [blockHeatBathMeasure_apply N β B _ hA]
  apply Measurable.lintegral_prod_right
  let S : Set (GaugeConfig N L × GaugeConfig N L) :=
    (fun p => spliceConfig B p.2 p.1) ⁻¹' A
  have hs : MeasurableSet S := hA.preimage
    (((continuous_spliceConfig B).comp (continuous_snd.prodMk continuous_fst)).measurable)
  have hh := (continuous_blockHeatBathDensity N β B).measurable.indicator hs
  convert hh using 1
  funext p
  rfl

/-- The native probability kernel on full gauge configurations. -/
def blockHeatBathKernel (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) :
    Kernel (GaugeConfig N L) (GaugeConfig N L) :=
  ⟨blockHeatBathMeasure N β B, measurable_blockHeatBathMeasure N β B⟩

instance instIsMarkovKernelBlockHeatBathKernel (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) :
    IsMarkovKernel (blockHeatBathKernel N β B) :=
  ⟨fun U => instIsProbabilityMeasureBlockHeatBathMeasure N β B U⟩

theorem integral_blockHeatBathKernel (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) (U : GaugeConfig N L)
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    (∫ X, F X ∂blockHeatBathKernel N β B U) = blockHeatBath N β B F U :=
  integral_blockHeatBathMeasure N β B U hF

/-- The probability distribution of all exterior links is an exact Dirac measure
at the given exterior boundary, for every boundary configuration. -/
theorem map_blockHeatBathKernel_exterior (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) (U : GaugeConfig N L) :
    Measure.map (fun X : GaugeConfig N L => fun e : {e : Link4D L // e ∉ B} => X e.val)
      (blockHeatBathKernel N β B U) =
      Measure.dirac (fun e : {e : Link4D L // e ∉ B} => U e.val) := by
  let π (X : GaugeConfig N L) := fun e : {e : Link4D L // e ∉ B} => X e.val
  have hπ : Measurable π := measurable_pi_iff.mpr fun e => measurable_pi_apply e.val
  have hsplice : Measurable (fun W : GaugeConfig N L => spliceConfig B W U) :=
    ((continuous_spliceConfig B).comp (continuous_id.prodMk continuous_const)).measurable
  change Measure.map π (blockHeatBathMeasure N β B U) = Measure.dirac (π U)
  unfold blockHeatBathMeasure
  rw [Measure.map_map hπ hsplice]
  have heq : π ∘ (fun W => spliceConfig B W U) = fun _ : GaugeConfig N L => π U := by
    funext W e
    exact spliceConfig_apply_of_notMem e.prop W U
  rw [heq, Measure.map_const]
  have hprob := instIsProbabilityMeasureBlockHeatBathMeasure N β B U
  have ht : ((configHaar N L).withDensity (blockHeatBathDensity N β B U)) univ = 1 := by
    have h := hprob.measure_univ
    rwa [blockHeatBathMeasure, Measure.map_apply hsplice MeasurableSet.univ, Set.preimage_univ] at h
  rw [ht, one_smul]

/-- The Wilson law is invariant as a measure, not just against continuous tests,
under the native block update kernel. -/
theorem blockHeatBathKernel_stationary (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) :
    blockHeatBathKernel N β B ∘ₘ wilsonMeasure N L β = wilsonMeasure N L β := by
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  let μ := wilsonMeasure N L β
  let κ := blockHeatBathKernel N β B
  have hf : Integrable (fun p : GaugeConfig N L × GaugeConfig N L => F p.2) (μ ⊗ₘ κ) :=
    (F.continuous.comp continuous_snd).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ X, F X ∂(κ ∘ₘ μ)) = ∫ X, F X ∂μ
  rw [← Measure.snd_compProd, Measure.snd,
    integral_map measurable_snd.aemeasurable F.continuous.aestronglyMeasurable,
    Measure.integral_compProd hf]
  change (∫ a, ∫ b, F b ∂(blockHeatBathKernel N β B a) ∂μ) = ∫ X, F X ∂μ
  simp_rw [integral_blockHeatBathKernel N β B _ F.continuous]
  exact integral_wilsonMeasure_blockHeatBath N β B F.continuous

/-- DLR invariance in the existing measure-valued Gibbs interface. -/
theorem isGibbsMeasure_WilsonBlockHeatBath (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) :
    TruthMines.Core.Probability.StatMech.IsGibbsMeasure (blockHeatBathMeasure N β)
      (wilsonMeasure N L β) := by
  constructor
  · infer_instance
  · intro B A hA
    have h := congrArg (fun m : Measure (GaugeConfig N L) => m A)
      (blockHeatBathKernel_stationary N β B)
    change (wilsonMeasure N L β).bind (blockHeatBathMeasure N β B) A = wilsonMeasure N L β A at h
    rw [Measure.bind_apply hA (measurable_blockHeatBathMeasure N β B).aemeasurable] at h
    exact h

/-- Gauge covariance as an equality of probability measures. -/
theorem map_blockHeatBathKernel_gaugeTransform (N : ℕ) {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) (B : Finset (Link4D L))
    (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    Measure.map (gaugeTransform g) (blockHeatBathKernel N β B U) =
      blockHeatBathKernel N β B (gaugeTransform g U) := by
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_map (continuous_gaugeTransform g).measurable.aemeasurable
    F.continuous.aestronglyMeasurable]
  have hFg : Continuous (fun X : GaugeConfig N L => F (gaugeTransform g X)) :=
    F.continuous.comp (continuous_gaugeTransform g)
  rw [integral_blockHeatBathKernel N β B U hFg,
    integral_blockHeatBathKernel N β B (gaugeTransform g U) F.continuous]
  exact (blockHeatBath_gaugeTransform N β B F g U).symm

/-- Native composition, with the order of kernels opposite to their action on observables. -/
theorem blockHeatBathKernel_union_eq_comp (N : ℕ) {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) {B₁ B₂ : Finset (Link4D L)}
    (hsep : PlaquetteSeparated B₁ B₂) (U : GaugeConfig N L) :
    blockHeatBathKernel N β (B₁ ∪ B₂) U =
      (blockHeatBathKernel N β B₂ ∘ₖ blockHeatBathKernel N β B₁) U := by
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  have hf : Integrable F
      ((blockHeatBathKernel N β B₂ ∘ₖ blockHeatBathKernel N β B₁) U) :=
    F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_blockHeatBathKernel N β (B₁ ∪ B₂) U F.continuous,
    ProbabilityTheory.Kernel.integral_comp hf]
  simp_rw [integral_blockHeatBathKernel N β B₂ _ F.continuous]
  rw [integral_blockHeatBathKernel N β B₁ U (continuous_blockHeatBath N β B₂ F.continuous)]
  exact blockHeatBath_union_eq_comp N β hsep F.continuous U

theorem blockHeatBathMeasure_spliceConfig_right (N : ℕ) {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) (B : Finset (Link4D L))
    (W U : GaugeConfig N L) :
    blockHeatBathMeasure N β B (spliceConfig B W U) = blockHeatBathMeasure N β B U := by
  have hd : blockHeatBathDensity N β B (spliceConfig B W U) = blockHeatBathDensity N β B U := by
    funext V
    simp only [blockHeatBathDensity, blockPartition, spliceConfig_spliceConfig_right]
  simp only [blockHeatBathMeasure, spliceConfig_spliceConfig_right, hd]

theorem measurable_exterior_blockHeatBathMeasure (N : ℕ) {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) (B : Finset (Link4D L)) :
    Measurable[cylinderEvents (B : Set (Link4D L))ᶜ] (blockHeatBathMeasure N β B) := by
  have hf : Measurable[cylinderEvents (B : Set (Link4D L))ᶜ]
      (fun U : GaugeConfig N L => spliceConfig B (1 : GaugeConfig N L) U) := by
    rw [@measurable_pi_iff]
    intro e
    by_cases he : e ∈ B
    · simp_rw [spliceConfig_apply_of_mem he]
      exact measurable_const
    · simp_rw [spliceConfig_apply_of_notMem he]
      exact measurable_cylinderEvent_apply he
  have hm := (measurable_blockHeatBathMeasure N β B).comp hf
  simpa only [Function.comp_def, blockHeatBathMeasure_spliceConfig_right] using hm

/-- Nested resampling is consistent for every boundary configuration. The larger
block operator is an orthogonal projection onto functions fixed by that block;
its range is also fixed by every smaller-block projection. Strict positivity of
the Wilson density upgrades the resulting almost-everywhere identity to every
configuration. -/
theorem blockHeatBath_nested (N : ℕ) {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) {B C : Finset (Link4D L)} (hBC : B ⊆ C)
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) (U : GaugeConfig N L) :
    blockHeatBath N β C (blockHeatBath N β B F) U = blockHeatBath N β C F U := by
  let P := blockHeatBath N β B
  let Q := blockHeatBath N β C
  let d : GaugeConfig N L → ℝ := fun X => Q (P F) X - Q F X
  have hQPF := continuous_blockHeatBath N β C (continuous_blockHeatBath N β B hF)
  have hQF := continuous_blockHeatBath N β C hF
  have hd : Continuous d := hQPF.sub hQF
  have hCd : ∀ W X : GaugeConfig N L, d (spliceConfig C W X) = d X := by
    intro W X
    dsimp only [d, Q]
    rw [blockHeatBath_spliceConfig_right, blockHeatBath_spliceConfig_right]
  have hBd : ∀ W X : GaugeConfig N L, d (spliceConfig B W X) = d X := by
    intro W X
    have hs : spliceConfig C (spliceConfig B W X) X = spliceConfig B W X := by
      funext e
      by_cases he : e ∈ C
      · simp [spliceConfig, Finset.piecewise, he]
      · have hb : e ∉ B := fun hb => he (hBC hb)
        simp [spliceConfig, Finset.piecewise, he, hb]
    rw [← hs, hCd]
  have hQd : ∀ X, Q d X = d X := blockHeatBath_of_indep N β C hCd
  have hPd : ∀ X, P d X = d X := blockHeatBath_of_indep N β B hBd
  let μ := wilsonMeasure N L β
  have h₁ := integral_wilsonMeasure_blockHeatBath_mul N β C
    (continuous_blockHeatBath N β B hF) hd
  have h₂ := integral_wilsonMeasure_blockHeatBath_mul N β C hF hd
  have h₃ := integral_wilsonMeasure_blockHeatBath_mul N β B hF hd
  change (∫ X, Q (P F) X * d X ∂μ) = ∫ X, P F X * Q d X ∂μ at h₁
  change (∫ X, Q F X * d X ∂μ) = ∫ X, F X * Q d X ∂μ at h₂
  change (∫ X, P F X * d X ∂μ) = ∫ X, F X * P d X ∂μ at h₃
  simp_rw [hQd] at h₁ h₂
  simp_rw [hPd] at h₃
  have hint (f : GaugeConfig N L → ℝ) (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hz : (∫ X, d X ^ 2 ∂μ) = 0 := by
    have he : (fun X => d X ^ 2) = fun X => Q (P F) X * d X - Q F X * d X := by
      funext X
      dsimp only [d]
      ring
    have hi₁ : Integrable (fun X => Q (P F) X * d X) μ := hint _ (hQPF.mul hd)
    have hi₂ : Integrable (fun X => Q F X * d X) μ := hint _ (hQF.mul hd)
    rw [he, integral_sub hi₁ hi₂, h₁, h₂, h₃, sub_self]
  have ha : ∀ᵐ X ∂μ, d X ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun X => sq_nonneg (d X)) (hint _ (hd.pow 2))).mp hz
  have hden : Measurable (wilsonDensityENN N L β) :=
    (ENNReal.continuous_ofReal.comp ((continuous_boltzmannWeight β).div_const _)).measurable
  change ∀ᵐ X ∂(configHaar N L).withDensity (wilsonDensityENN N L β), d X ^ 2 = 0 at ha
  rw [ae_withDensity_iff hden] at ha
  have hzero : ∀ᵐ X ∂configHaar N L, d X = 0 := by
    filter_upwards [ha] with X hX
    have hDX := hX (by
      unfold wilsonDensityENN
      exact (ENNReal.ofReal_pos.mpr
        (div_pos (boltzmannWeight_pos β X) (partitionFunction_pos N L β))).ne')
    nlinarith
  have heq := (configHaar N L).eq_of_ae_eq hzero hd
    (continuous_const : Continuous (fun _ : GaugeConfig N L => (0 : ℝ)))
  exact sub_eq_zero.mp (congrFun heq U)

theorem blockHeatBathKernel_nested (N : ℕ) {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) {B C : Finset (Link4D L)} (hBC : B ⊆ C)
    (U : GaugeConfig N L) :
    (blockHeatBathKernel N β B ∘ₖ blockHeatBathKernel N β C) U =
      blockHeatBathKernel N β C U := by
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  have hf : Integrable F ((blockHeatBathKernel N β B ∘ₖ blockHeatBathKernel N β C) U) :=
    F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [ProbabilityTheory.Kernel.integral_comp hf]
  simp_rw [integral_blockHeatBathKernel N β B _ F.continuous]
  rw [integral_blockHeatBathKernel N β C U (continuous_blockHeatBath N β B F.continuous),
    integral_blockHeatBathKernel N β C U F.continuous]
  exact blockHeatBath_nested N β hBC F.continuous U

/-- The actual Wilson block distributions form a Gibbs specification, with all
Borel boundary events and nested finite blocks. -/
theorem isSpecification_WilsonBlockHeatBath (N : ℕ) (L : Fin 4 → ℕ)
    [∀ μ, NeZero (L μ)] (β : ℝ) :
    TruthMines.Core.Probability.StatMech.IsSpecification (blockHeatBathMeasure N β
      : Finset (Link4D L) → GaugeConfig N L → Measure (GaugeConfig N L)) := by
  constructor
  · exact fun B U => instIsProbabilityMeasureBlockHeatBathMeasure N β B U
  · intro B A hA
    exact (Measure.measurable_coe hA).comp
      (measurable_exterior_blockHeatBathMeasure N β B)
  · intro B U A D hA hD
    have hExt : ∀ W : GaugeConfig N L, spliceConfig B W U ∈ D ↔ U ∈ D := by
      intro W
      exact Iff.of_eq (TruthMines.Core.Probability.StatMech.dependsOn_of_measurableSet_cylinderEvents
        hD (fun e he => spliceConfig_apply_of_notMem he W U))
    have hDm : MeasurableSet D := cylinderEvents_le_pi _ hD
    rw [blockHeatBathMeasure_apply N β B U (hA.inter hDm)]
    by_cases hU : U ∈ D
    · have he : (fun W => spliceConfig B W U) ⁻¹' (A ∩ D) =
          (fun W => spliceConfig B W U) ⁻¹' A := by
        ext W
        simp [hExt W, hU]
      rw [he, ← blockHeatBathMeasure_apply N β B U hA, Set.indicator_of_mem hU]
    · have he : (fun W => spliceConfig B W U) ⁻¹' (A ∩ D) = ∅ := by
        ext W
        simp [hExt W, hU]
      rw [he, Set.indicator_empty, lintegral_zero, Set.indicator_of_notMem hU]
  · intro B C hBC U A hA
    have he := congrArg (fun μ : Measure (GaugeConfig N L) => μ A)
      (blockHeatBathKernel_nested N β hBC U)
    rw [ProbabilityTheory.Kernel.comp_apply' _ _ _ hA] at he
    exact he

/-- Updating no links is the identity transition. -/
theorem blockHeatBathKernel_empty (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (U : GaugeConfig N L) :
    blockHeatBathKernel N β ∅ U = Measure.dirac U := by
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_blockHeatBathKernel N β ∅ U F.continuous, integral_dirac]
  exact blockHeatBath_of_indep N β ∅ (fun W X => by
    congr 1) U

/-- Updating every link samples the full Wilson distribution independently
of the boundary configuration. -/
theorem blockHeatBathKernel_univ (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (U : GaugeConfig N L) :
    blockHeatBathKernel N β Finset.univ U = wilsonMeasure N L β := by
  have hs (W : GaugeConfig N L) : spliceConfig Finset.univ W U = W := by
    funext e
    exact spliceConfig_apply_of_mem (Finset.mem_univ e) W U
  change blockHeatBathMeasure N β Finset.univ U = wilsonMeasure N L β
  unfold blockHeatBathMeasure blockHeatBathDensity blockPartition wilsonMeasure
    wilsonDensityENN partitionFunction
  simp_rw [hs]
  exact Measure.map_id

/-- The probability kernel gives the conditional Wilson probability of every
Borel event, given the exterior links, in the existing DLR interface. -/
theorem wilsonMeasure_condExp_block (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) {A : Set (GaugeConfig N L)} (hA : MeasurableSet A) :
    (wilsonMeasure N L β)[A.indicator (fun _ => (1 : ℝ)) | cylinderEvents (B : Set (Link4D L))ᶜ]
      =ᵐ[wilsonMeasure N L β] fun U => (blockHeatBathKernel N β B U).real A :=
  (TruthMines.Core.Probability.StatMech.isGibbsMeasure_iff_condExp
    (isSpecification_WilsonBlockHeatBath N L β)).mp
    (isGibbsMeasure_WilsonBlockHeatBath N L β) B A hA

end TruthMines.Core.MeasureTheory.GaugeTheory
