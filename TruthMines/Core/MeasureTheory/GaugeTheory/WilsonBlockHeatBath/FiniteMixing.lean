module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockHeatBath.ProbabilityKernel

/-!
# Finite-volume alternating Wilson block mixing by minorization

For a disjoint two-block cover of the entire finite torus the strictly
positive Wilson density gives a Doeblin minorization of the sweep. The
result is an actual strict contraction of centered continuous observables.
Its explicit constant deteriorates with volume and coupling; it is not
a thermodynamic-limit mixing estimate.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Filter Finset Set
open scoped ENNReal ProbabilityTheory

/-- Two-family alternating block heat-bath sweep. -/
def alternatingBlockSweep (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B_even B_odd : Finset (Link4D L))
    (F : GaugeConfig N L → ℝ) : GaugeConfig N L → ℝ :=
  blockHeatBath N β B_odd (blockHeatBath N β B_even F)

/-- Alternating sweep expectations are exactly the action of the composed
native Markov kernels, with the order reversed on observables. -/
theorem integral_alternatingBlockSweep_kernel (N : ℕ) {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) (B C : Finset (Link4D L))
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) (U : GaugeConfig N L) :
    (∫ X, F X ∂(blockHeatBathKernel N β B ∘ₖ blockHeatBathKernel N β C) U) =
      alternatingBlockSweep N β B C F U := by
  have hf : Integrable F ((blockHeatBathKernel N β B ∘ₖ blockHeatBathKernel N β C) U) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [ProbabilityTheory.Kernel.integral_comp hf]
  simp_rw [integral_blockHeatBathKernel N β B _ hF]
  exact integral_blockHeatBathKernel N β C U (continuous_blockHeatBath N β B hF)

private def actionBound (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) : ℝ :=
  |β| * (2 * (Fintype.card (Plaquette4D L) : ℝ))

private def refreshRatio (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) : ℝ :=
  Real.exp (-actionBound L β) / Real.exp (actionBound L β)

private theorem refreshRatio_pos (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) :
    0 < refreshRatio L β := div_pos (Real.exp_pos _) (Real.exp_pos _)

private theorem refreshRatio_le_one (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) :
    refreshRatio L β ≤ 1 := by
  refine (div_le_one (Real.exp_pos _)).2 (Real.exp_le_exp.mpr ?_)
  have h : 0 ≤ actionBound L β := by unfold actionBound; positivity
  linarith

/-- A finite-torus minorization coefficient; strictly positive at every real coupling. -/
def wilsonSweepMinorization (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) : ℝ :=
  (Real.exp (-(|β| * (2 * (Fintype.card (Plaquette4D L) : ℝ)))) /
    Real.exp (|β| * (2 * (Fintype.card (Plaquette4D L) : ℝ)))) ^ 3

theorem wilsonSweepMinorization_pos (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) :
    0 < wilsonSweepMinorization L β := pow_pos (refreshRatio_pos L β) _

theorem wilsonSweepMinorization_le_one (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) :
    wilsonSweepMinorization L β ≤ 1 :=
  pow_le_one₀ (refreshRatio_pos L β).le (refreshRatio_le_one L β)

private theorem haar_integrable_continuous {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    Integrable F (configHaar N L) :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem blockHeatBath_ge_haar (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B : Finset (Link4D L)) {F : GaugeConfig N L → ℝ}
    (hF : Continuous F) (hF₀ : ∀ X, 0 ≤ F X) (U : GaugeConfig N L) :
    refreshRatio L β * (∫ W, F (spliceConfig B W U) ∂configHaar N L) ≤
      blockHeatBath N β B F U := by
  let m := Real.exp (-actionBound L β)
  let M := Real.exp (actionBound L β)
  let Z := blockPartition N β B U
  let f : GaugeConfig N L → ℝ := fun W => F (spliceConfig B W U)
  let w : GaugeConfig N L → ℝ := fun W => boltzmannWeight β (spliceConfig B W U)
  have hs : Continuous (fun W : GaugeConfig N L => spliceConfig B W U) :=
    (continuous_spliceConfig B).comp (continuous_id.prodMk continuous_const)
  have hf : Continuous f := hF.comp hs
  have hw : Continuous w := (continuous_boltzmannWeight β).comp hs
  have hI : 0 ≤ ∫ W, f W ∂configHaar N L := integral_nonneg fun W => hF₀ _
  have hwm (W : GaugeConfig N L) : m ≤ w W := exp_neg_le_boltzmannWeight β _
  have hwM (W : GaugeConfig N L) : w W ≤ M := boltzmannWeight_le_exp β _
  have hZ : Z ≤ M := by
    change (∫ W, w W ∂configHaar N L) ≤ M
    simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using
      (integral_mono (haar_integrable_continuous hw) (integrable_const M) hwM)
  have hn : m * (∫ W, f W ∂configHaar N L) ≤
      ∫ W, w W * f W ∂configHaar N L := by
    rw [← integral_const_mul]
    exact integral_mono (haar_integrable_continuous (continuous_const.mul hf))
      (haar_integrable_continuous (hw.mul hf))
      (fun W => mul_le_mul_of_nonneg_right (hwm W) (hF₀ _))
  have hnum : 0 ≤ ∫ W, w W * f W ∂configHaar N L :=
    (mul_nonneg (Real.exp_pos _).le hI).trans hn
  change (m / M) * (∫ W, f W ∂configHaar N L) ≤
    (∫ W, w W * f W ∂configHaar N L) / Z
  calc
    _ = (m * (∫ W, f W ∂configHaar N L)) / M := by ring
    _ ≤ (∫ W, w W * f W ∂configHaar N L) / M :=
      div_le_div_of_nonneg_right hn (Real.exp_pos _).le
    _ ≤ _ := div_le_div_of_nonneg_left hnum (blockPartition_pos N β B U) hZ

private theorem integral_wilsonMeasure_le_haar (N : ℕ) {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) {F : GaugeConfig N L → ℝ}
    (hF : Continuous F) (hF₀ : ∀ X, 0 ≤ F X) :
    (∫ U, F U ∂wilsonMeasure N L β) ≤
      (refreshRatio L β)⁻¹ * (∫ U, F U ∂configHaar N L) := by
  let m := Real.exp (-actionBound L β)
  let M := Real.exp (actionBound L β)
  have hZ : m ≤ partitionFunction N L β := by
    unfold partitionFunction
    simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using
      (integral_mono (integrable_const m)
        (haar_integrable_continuous (continuous_boltzmannWeight β))
        (exp_neg_le_boltzmannWeight (N := N) (L := L) β))
  have hn : (∫ U, F U * boltzmannWeight β U ∂configHaar N L) ≤
      (∫ U, F U ∂configHaar N L) * M := by
    rw [← integral_mul_const]
    exact integral_mono (haar_integrable_continuous (hF.mul (continuous_boltzmannWeight β)))
      (haar_integrable_continuous (hF.mul continuous_const))
      (fun U => mul_le_mul_of_nonneg_left (boltzmannWeight_le_exp β U) (hF₀ U))
  have hp : 0 ≤ ∫ U, F U * boltzmannWeight β U ∂configHaar N L :=
    integral_nonneg fun U => mul_nonneg (hF₀ U) (boltzmannWeight_pos β U).le
  rw [integral_wilsonMeasure]
  change (∫ U, F U * boltzmannWeight β U ∂configHaar N L) / partitionFunction N L β ≤
    (m / M)⁻¹ * (∫ U, F U ∂configHaar N L)
  calc
    _ ≤ (∫ U, F U * boltzmannWeight β U ∂configHaar N L) / m :=
      div_le_div_of_nonneg_left hp (Real.exp_pos _) hZ
    _ ≤ ((∫ U, F U ∂configHaar N L) * M) / m :=
      div_le_div_of_nonneg_right hn (Real.exp_pos _).le
    _ = _ := by rw [inv_div]; ring

/-- Genuine minorization against the finite-volume Wilson law for a disjoint block cover. -/
theorem alternatingBlockSweep_minorization (N : ℕ) {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) {B C : Finset (Link4D L)}
    (hdisj : Disjoint B C) (hcover : B ∪ C = Finset.univ)
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) (hF₀ : ∀ X, 0 ≤ F X)
    (U : GaugeConfig N L) :
    wilsonSweepMinorization L β * (∫ X, F X ∂wilsonMeasure N L β) ≤
      alternatingBlockSweep N β B C F U := by
  let r := refreshRatio L β
  have hr := refreshRatio_pos L β
  have h₁ := blockHeatBath_ge_haar N β C (continuous_blockHeatBath N β B hF)
    (fun X => blockHeatBath_nonneg N β B hF₀ X) U
  let K : GaugeConfig N L → ℝ := fun W =>
    ∫ V : GaugeConfig N L, F (spliceConfig B V (spliceConfig C W U)) ∂configHaar N L
  have hK : Continuous K := by
    have hc : Continuous (fun p : GaugeConfig N L × GaugeConfig N L =>
        F (spliceConfig B p.2 (spliceConfig C p.1 U))) :=
      hF.comp ((continuous_spliceConfig B).comp (continuous_snd.prodMk
        ((continuous_spliceConfig C).comp (continuous_fst.prodMk continuous_const))))
    simpa only [K, Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := configHaar N L)
        (s := Set.univ) hc isCompact_univ)
  have hh : (∫ W, r * K W ∂configHaar N L) ≤
      ∫ W, blockHeatBath N β B F (spliceConfig C W U) ∂configHaar N L := by
    refine integral_mono (haar_integrable_continuous (continuous_const.mul hK))
      (haar_integrable_continuous ((continuous_blockHeatBath N β B hF).comp
        ((continuous_spliceConfig C).comp (continuous_id.prodMk continuous_const)))) ?_
    intro W
    exact blockHeatBath_ge_haar N β B hF hF₀ (spliceConfig C W U)
  have hK_int : (∫ W, K W ∂configHaar N L) = ∫ X, F X ∂configHaar N L := by
    dsimp only [K]
    simp_rw [spliceConfig_comm_of_disjoint hdisj]
    rw [integral_configHaar_double_splice hdisj.symm hF U, Finset.union_comm, hcover]
    congr 1
    funext W
    congr 1
    funext e
    exact Finset.piecewise_eq_of_mem Finset.univ W U (Finset.mem_univ e)
  rw [integral_const_mul, hK_int] at hh
  have hμ := integral_wilsonMeasure_le_haar N β hF hF₀
  have he : r ^ 3 * r⁻¹ = r * r := by field_simp
  calc
    _ ≤ r ^ 3 * (r⁻¹ * (∫ X, F X ∂configHaar N L)) :=
      mul_le_mul_of_nonneg_left hμ (pow_nonneg hr.le _)
    _ = r * (r * (∫ X, F X ∂configHaar N L)) := by rw [← mul_assoc, he, mul_assoc]
    _ ≤ r * (∫ W, blockHeatBath N β B F (spliceConfig C W U) ∂configHaar N L) :=
      mul_le_mul_of_nonneg_left hh hr.le
    _ ≤ _ := h₁

private theorem blockHeatBath_sq_sub_const (N : ℕ) {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) (B : Finset (Link4D L))
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) (c : ℝ) (U : GaugeConfig N L) :
    blockHeatBath N β B (fun X => (F X - c)^2) U =
      blockHeatBath N β B (fun X => F X ^ 2) U - (2*c) * blockHeatBath N β B F U + c^2 := by
  have he : (fun X => (F X - c)^2) =
      fun X => (F X^2 - (2*c)*F X) + c^2 := by funext X; ring
  have hF2 : Continuous (fun X => F X^2) := hF.pow 2
  have hcF : Continuous (fun X => (2*c)*F X) := continuous_const.mul hF
  have hsub : Continuous (fun X => F X^2 - (2*c)*F X) := hF2.sub hcF
  rw [he, blockHeatBath_add N β B hsub continuous_const,
    blockHeatBath_sub N β B hF2 hcF, blockHeatBath_const_mul, blockHeatBath_const]

/-- Strict L² contraction at every finite volume and coupling, without a
gauge-invariance restriction. The constant depends explicitly on the volume. -/
theorem alternatingBlockSweep_sq_le (N : ℕ) {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) {B C : Finset (Link4D L)}
    (hdisj : Disjoint B C) (hcover : B ∪ C = Finset.univ)
    {F : GaugeConfig N L → ℝ} (hF : Continuous F)
    (hmean : ∫ X, F X ∂wilsonMeasure N L β = 0) :
    (∫ X, (alternatingBlockSweep N β B C F X)^2 ∂wilsonMeasure N L β) ≤
      (1-wilsonSweepMinorization L β) * (∫ X, F X^2 ∂wilsonMeasure N L β) := by
  let P := alternatingBlockSweep N β B C
  let μ := wilsonMeasure N L β
  let δ := wilsonSweepMinorization L β
  let v := ∫ X, F X^2 ∂μ
  have hF2 : Continuous (fun X => F X^2) := hF.pow 2
  have hP : Continuous (P F) := continuous_blockHeatBath N β C
    (continuous_blockHeatBath N β B hF)
  have hP2 : Continuous (P (fun X => F X^2)) := continuous_blockHeatBath N β C
    (continuous_blockHeatBath N β B hF2)
  have hi (f : GaugeConfig N L → ℝ) (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hd (U : GaugeConfig N L) : (P F U)^2 ≤ P (fun X => F X^2) U - δ*v := by
    let c := P F U
    let G : GaugeConfig N L → ℝ := fun X => (F X-c)^2
    have hg : Continuous G := (hF.sub continuous_const).pow 2
    have hm := alternatingBlockSweep_minorization N β hdisj hcover hg
      (fun X=>sq_nonneg (F X-c)) U
    have hI : (∫ X, G X ∂μ) = v + c^2 := by
      have hpoly : G = fun X => (F X^2 - (2*c)*F X) + c^2 := by funext X; dsimp [G]; ring
      have hcF : Continuous (fun X => (2*c)*F X) := continuous_const.mul hF
      have hsub : Integrable (fun X => F X^2 - (2*c)*F X) μ := hi _ (hF2.sub hcF)
      rw [hpoly, integral_add hsub (integrable_const _),
        integral_sub (hi _ hF2) (hi _ hcF), integral_const_mul]
      change _ = v + c^2
      rw [show (∫ X, F X ∂μ) = 0 from hmean]
      simp [v, Measure.real, measure_univ]
    have hPG : P G U = P (fun X => F X^2) U - c^2 := by
      have he : blockHeatBath N β B G = fun X =>
          blockHeatBath N β B (fun X => F X^2) X -
            (2*c)*blockHeatBath N β B F X + c^2 := by
        funext X
        exact blockHeatBath_sq_sub_const N β B hF c X
      unfold P alternatingBlockSweep
      have hb2 := continuous_blockHeatBath N β B hF2
      have hbf := continuous_blockHeatBath N β B hF
      have hcb : Continuous (fun X => (2*c)*blockHeatBath N β B F X) :=
        continuous_const.mul hbf
      have hsub : Continuous (fun X => blockHeatBath N β B (fun X => F X^2) X -
          (2*c)*blockHeatBath N β B F X) := hb2.sub hcb
      rw [he, blockHeatBath_add N β C hsub continuous_const,
        blockHeatBath_sub N β C hb2 hcb, blockHeatBath_const_mul, blockHeatBath_const]
      change P (fun X => F X^2) U - (2*c)*c + c^2 = P (fun X => F X^2) U - c^2
      ring
    change δ * (∫ X, G X ∂μ) ≤ P G U at hm
    rw [hI, hPG] at hm
    have hn : 0 ≤ δ*c^2 := mul_nonneg (wilsonSweepMinorization_pos L β).le (sq_nonneg _)
    linarith
  have hiL : Integrable (fun X => (P F X)^2) μ := hi _ (hP.pow 2)
  have hiR : Integrable (fun X => P (fun X => F X^2) X - δ*v) μ :=
    hi _ (hP2.sub continuous_const)
  have hInt := integral_mono hiL hiR hd
  change (∫ X, (P F X)^2 ∂μ) ≤
    ∫ X, P (fun X => F X^2) X - δ*v ∂μ at hInt
  rw [integral_sub (hi _ hP2) (integrable_const (δ*v))] at hInt
  have hstation : (∫ X, P (fun X => F X^2) X ∂μ) = v := by
    unfold P alternatingBlockSweep
    rw [integral_wilsonMeasure_blockHeatBath N β C (continuous_blockHeatBath N β B hF2),
      integral_wilsonMeasure_blockHeatBath N β B hF2]
  rw [hstation] at hInt
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hInt
  change _ ≤ (1-δ)*v
  linarith

/-- The actual finite-volume contraction constant of a disjoint covering sweep. -/
def wilsonSweepTheta (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) : ℝ :=
  Real.sqrt (1-wilsonSweepMinorization L β)

theorem wilsonSweepTheta_nonneg (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) :
    0 ≤ wilsonSweepTheta L β := Real.sqrt_nonneg _

theorem wilsonSweepTheta_lt_one (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) :
    wilsonSweepTheta L β < 1 := by
  unfold wilsonSweepTheta
  exact (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)).2 (by
    nlinarith [wilsonSweepMinorization_pos L β])

theorem wilsonSweepTheta_sq (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) :
    (wilsonSweepTheta L β)^2 = 1-wilsonSweepMinorization L β :=
  Real.sq_sqrt (sub_nonneg.mpr (wilsonSweepMinorization_le_one L β))

end TruthMines.Core.MeasureTheory.GaugeTheory
