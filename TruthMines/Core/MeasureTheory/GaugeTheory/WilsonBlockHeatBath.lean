module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockHeatBath.FiniteMixing
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Alternating Wilson block sweeps and covariance contraction

The actual gauge-covariant finite-volume Gibbs resampling operators are
constructed in `WilsonBlockHeatBath.Kernel` and identified with the native
Markov kernel and Gibbs specification in `WilsonBlockHeatBath.ProbabilityKernel`.
Here we prove that support
separation through prescribed alternating sweeps transfers a given
mean-zero gauge-invariant continuous-observable L² contraction into a
covariance bound. For a disjoint cover of the finite torus the strict contraction
is proved by the explicit minorization in `WilsonBlockHeatBath.FiniteMixing`.
The block dynamics setting is discussed in Martinelli, *Lectures on Glauber
dynamics for discrete spin models* (1999), Section 3.6. The contraction coefficient can be chosen strictly below one at fixed volume,
but it depends on the coupling and volume. No thermodynamic-limit mixing rate,
physical spectral gap, or continuum limit is proved.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Filter Finset Set
open scoped BigOperators ENNReal

/-! ## Alternating-block covariance estimate -/

/-- Elementary `L²(μ)` Cauchy–Schwarz inequality for integrable functions on any measure space. -/
private theorem abs_integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f g : α → ℝ}
    (hf2 : Integrable (fun x => (f x) ^ 2) μ)
    (hg2 : Integrable (fun x => (g x) ^ 2) μ) :
    |∫ x, f x * g x ∂μ| ≤
      Real.sqrt (∫ x, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x, (g x) ^ 2 ∂μ) := by
  have hfmeas : AEStronglyMeasurable (fun x => |f x|) μ := by
    simpa only [Function.comp_apply, Real.sqrt_sq_eq_abs] using
      Real.continuous_sqrt.comp_aestronglyMeasurable hf2.aestronglyMeasurable
  have hgmeas : AEStronglyMeasurable (fun x => |g x|) μ := by
    simpa only [Function.comp_apply, Real.sqrt_sq_eq_abs] using
      Real.continuous_sqrt.comp_aestronglyMeasurable hg2.aestronglyMeasurable
  have hfL : MemLp (fun x => |f x|) 2 μ :=
    (memLp_two_iff_integrable_sq hfmeas).2 (by simpa only [sq_abs] using hf2)
  have hgL : MemLp (fun x => |g x|) 2 μ :=
    (memLp_two_iff_integrable_sq hgmeas).2 (by simpa only [sq_abs] using hg2)
  have hfL' : MemLp (fun x => |f x|) (ENNReal.ofReal (2:ℝ)) μ := by simpa using hfL
  have hgL' : MemLp (fun x => |g x|) (ENNReal.ofReal (2:ℝ)) μ := by simpa using hgL
  have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hfL' hgL'
  simp only [Real.norm_eq_abs, abs_abs, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at hh
  exact (abs_integral_le_integral_abs (μ := μ) (f := fun x => f x * g x)).trans
    (by simpa only [abs_mul] using hh)

/-- Witness that both half-steps split into plaquette-separated left, right,
and inactive collections of blocks. The inactive collection is disjoint
from both currently propagated supports. It must be allowed even for a
sweep covering the entire torus; forcing every active link into one of
the two support labels would be too restrictive. -/
structure SeparatedSweepStep {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (B_even B_odd S T S_next T_next : Finset (Link4D L)) where
  evenL : Finset (Link4D L)
  evenR : Finset (Link4D L)
  evenI : Finset (Link4D L)
  oddL : Finset (Link4D L)
  oddR : Finset (Link4D L)
  oddI : Finset (Link4D L)
  h_even_union : B_even = (evenL ∪ evenR) ∪ evenI
  h_even_sep : PlaquetteSeparated evenL evenR
  h_even_sepI : PlaquetteSeparated (evenL ∪ evenR) evenI
  h_disj_evenR : Disjoint S evenR
  h_disj_evenL : Disjoint T evenL
  h_disj_evenI_S : Disjoint S evenI
  h_disj_evenI_T : Disjoint T evenI
  h_odd_union : B_odd = (oddL ∪ oddR) ∪ oddI
  h_odd_sep : PlaquetteSeparated oddL oddR
  h_odd_sepI : PlaquetteSeparated (oddL ∪ oddR) oddI
  h_disj_oddR : Disjoint ((S \ evenL) ∪ collarLinks evenL) oddR
  h_disj_oddL : Disjoint ((T \ evenR) ∪ collarLinks evenR) oddL
  h_disj_oddI_S : Disjoint ((S \ evenL) ∪ collarLinks evenL) oddI
  h_disj_oddI_T : Disjoint ((T \ evenR) ∪ collarLinks evenR) oddI
  h_S_next : S_next = (((S \ evenL) ∪ collarLinks evenL) \ oddL) ∪ collarLinks oddL
  h_T_next : T_next = (((T \ evenR) ∪ collarLinks evenR) \ oddR) ∪ collarLinks oddR

private theorem indep_of_dependsOn_disjoint {N : ℕ} {L : Fin 4 → ℕ}
    {Φ : GaugeConfig N L → ℝ} {S B : Finset (Link4D L)}
    (hS : DependsOn Φ (S : Set (Link4D L))) (hd : Disjoint S B) :
    ∀ W X : GaugeConfig N L, Φ (spliceConfig B W X) = Φ X := by
  intro W X
  refine hS fun e he => ?_
  exact spliceConfig_apply_of_notMem (Finset.disjoint_left.mp hd (Finset.mem_coe.mp he)) W X

private theorem separatedHalfStep (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {A B I S T : Finset (Link4D L)}
    (hAB : PlaquetteSeparated A B) (hI : PlaquetteSeparated (A ∪ B) I)
    {Φ Ψ : GaugeConfig N L → ℝ} (hΦ : Continuous Φ) (hΨ : Continuous Ψ)
    (hS : DependsOn Φ (S : Set (Link4D L))) (hT : DependsOn Ψ (T : Set (Link4D L)))
    (hSB : Disjoint S B) (hTA : Disjoint T A)
    (hSI : Disjoint S I) (hTI : Disjoint T I) :
    blockHeatBath N β ((A ∪ B) ∪ I) (fun X => Φ X * Ψ X) =
      (fun X => blockHeatBath N β ((A ∪ B) ∪ I) Φ X *
        blockHeatBath N β ((A ∪ B) ∪ I) Ψ X) ∧
    blockHeatBath N β ((A ∪ B) ∪ I) Φ = blockHeatBath N β A Φ ∧
    blockHeatBath N β ((A ∪ B) ∪ I) Ψ = blockHeatBath N β B Ψ := by
  have hΦI := indep_of_dependsOn_disjoint hS hSI
  have hΨI := indep_of_dependsOn_disjoint hT hTI
  have hΦe : blockHeatBath N β ((A ∪ B) ∪ I) Φ = blockHeatBath N β (A ∪ B) Φ :=
    funext (blockHeatBath_union_of_indep_right N β hI hΦ hΦI)
  have hΨe : blockHeatBath N β ((A ∪ B) ∪ I) Ψ = blockHeatBath N β (A ∪ B) Ψ :=
    funext (blockHeatBath_union_of_indep_right N β hI hΨ hΨI)
  have hm : blockHeatBath N β ((A ∪ B) ∪ I) (fun X => Φ X * Ψ X) =
      blockHeatBath N β (A ∪ B) (fun X => Φ X * Ψ X) := by
    funext U
    exact blockHeatBath_union_of_indep_right N β hI (hΦ.mul hΨ)
      (fun W X => by change Φ (spliceConfig I W X) * Ψ (spliceConfig I W X) = Φ X * Ψ X; rw [hΦI W X, hΨI W X]) U
  have hΦB := indep_of_dependsOn_disjoint hS hSB
  have hΨA := indep_of_dependsOn_disjoint hT hTA
  refine ⟨?_, hΦe.trans (funext (blockHeatBath_union_of_indep_right N β hAB hΦ hΦB)),
    hΨe.trans (funext (blockHeatBath_union_of_indep_left N β hAB hΨ hΨA))⟩
  rw [hm, hΦe, hΨe]
  exact funext (blockHeatBath_union_mul_of_plaquetteSeparated N β hAB hΦ hΨ hΦB hΨA)

/-- Support propagation and product factorization through one full sweep,
including the inactive components in each covering half-step. -/
theorem alternatingBlockSweep_mul_of_step (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {B_even B_odd S T S_next T_next : Finset (Link4D L)}
    (hstep : SeparatedSweepStep B_even B_odd S T S_next T_next)
    {Φ Ψ : GaugeConfig N L → ℝ} (hΦ_cont : Continuous Φ) (hΨ_cont : Continuous Ψ)
    (hΦ_dep : DependsOn Φ (S : Set (Link4D L)))
    (hΨ_dep : DependsOn Ψ (T : Set (Link4D L))) :
    alternatingBlockSweep N β B_even B_odd (fun X => Φ X * Ψ X) =
        (fun X => alternatingBlockSweep N β B_even B_odd Φ X *
          alternatingBlockSweep N β B_even B_odd Ψ X) ∧
      DependsOn (alternatingBlockSweep N β B_even B_odd Φ) (S_next : Set (Link4D L)) ∧
      DependsOn (alternatingBlockSweep N β B_even B_odd Ψ) (T_next : Set (Link4D L)) := by
  rcases hstep with
    ⟨evenL, evenR, evenI, oddL, oddR, oddI, rfl, heven, hevenI, heSR, heTL, heSI, heTI,
      rfl, hodd, hoddI, hoSR, hoTL, hoSI, hoTI, rfl, rfl⟩
  obtain ⟨heven_mul, heven_Φ_eq, heven_Ψ_eq⟩ :=
    separatedHalfStep N β heven hevenI hΦ_cont hΨ_cont hΦ_dep hΨ_dep heSR heTL heSI heTI
  have hΦ'_dep : DependsOn (blockHeatBath N β ((evenL ∪ evenR) ∪ evenI) Φ)
      ((((S \ evenL) ∪ collarLinks evenL : Finset (Link4D L)) : Set (Link4D L))) := by
    rw [heven_Φ_eq]; exact dependsOn_blockHeatBath N β evenL hΦ_dep
  have hΨ'_dep : DependsOn (blockHeatBath N β ((evenL ∪ evenR) ∪ evenI) Ψ)
      ((((T \ evenR) ∪ collarLinks evenR : Finset (Link4D L)) : Set (Link4D L))) := by
    rw [heven_Ψ_eq]; exact dependsOn_blockHeatBath N β evenR hΨ_dep
  have hΦ'_cont := continuous_blockHeatBath N β ((evenL ∪ evenR) ∪ evenI) hΦ_cont
  have hΨ'_cont := continuous_blockHeatBath N β ((evenL ∪ evenR) ∪ evenI) hΨ_cont
  obtain ⟨hodd_mul, hodd_Φ_eq, hodd_Ψ_eq⟩ :=
    separatedHalfStep N β hodd hoddI hΦ'_cont hΨ'_cont hΦ'_dep hΨ'_dep hoSR hoTL hoSI hoTI
  refine ⟨?_, ?_, ?_⟩
  · unfold alternatingBlockSweep
    rw [heven_mul]
    exact hodd_mul
  · unfold alternatingBlockSweep
    rw [hodd_Φ_eq]
    exact dependsOn_blockHeatBath N β oddL hΦ'_dep
  · unfold alternatingBlockSweep
    rw [hodd_Ψ_eq]
    exact dependsOn_blockHeatBath N β oddR hΨ'_dep

/-- Conditional finite-box alternating block-mixing covariance estimate.
Suppose the alternating two-family block heat-bath sweep `P = Π_{B_odd} ∘ Π_{B_even}` contracts the
`L²(wilsonMeasure N L β)` norm of every mean-zero `SU(N)`-gauge-invariant continuous observable by
`θ ≥ 0`. Then for any two gauge-invariant continuous observables `F, G` whose supports remain
separated through `n` alternating sweep steps (`∀ k < n, SeparatedSweepStep ...`), their connected
Gibbs covariance satisfies the bound without an additional volume prefactor;
exponential decay in the number of admissible steps requires a contraction factor below one:
`|Cov_μ(F, G)| ≤ θ ^ (2 * n) * √(Var_μ(F)) * √(Var_μ(G))`. -/
theorem abs_covariance_wilsonMeasure_le_of_alternating_block_contraction
    (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B_even B_odd : Finset (Link4D L))
    {θ : ℝ} (hθ : 0 ≤ θ)
    (hcontract : ∀ h : GaugeConfig N L → ℝ, Continuous h → IsGaugeInvariant h →
      ∫ U, h U ∂(wilsonMeasure N L β) = 0 →
      ∫ U, (alternatingBlockSweep N β B_even B_odd h U) ^ 2 ∂(wilsonMeasure N L β) ≤
        θ ^ 2 * ∫ U, (h U) ^ 2 ∂(wilsonMeasure N L β))
    {n : ℕ} (S T : ℕ → Finset (Link4D L))
    (hsteps : ∀ k < n, SeparatedSweepStep B_even B_odd (S k) (T k) (S (k + 1)) (T (k + 1)))
    {F G : GaugeConfig N L → ℝ} (hF_cont : Continuous F) (hG_cont : Continuous G)
    (hF_gi : IsGaugeInvariant F) (hG_gi : IsGaugeInvariant G)
    (hF_dep : DependsOn F ((S 0) : Set (Link4D L)))
    (hG_dep : DependsOn G ((T 0) : Set (Link4D L))) :
    let μ := wilsonMeasure N L β
    let mF := ∫ U, F U ∂μ
    let mG := ∫ U, G U ∂μ
    |∫ U, (F U - mF) * (G U - mG) ∂μ| ≤
      θ ^ (2 * n) *
        Real.sqrt (∫ U, (F U - mF) ^ 2 ∂μ) *
        Real.sqrt (∫ U, (G U - mG) ^ 2 ∂μ) := by
  intro μ mF mG
  let P := alternatingBlockSweep N β B_even B_odd
  let f₀ : GaugeConfig N L → ℝ := fun U => F U - mF
  let g₀ : GaugeConfig N L → ℝ := fun U => G U - mG
  have hP_cont : ∀ {h : GaugeConfig N L → ℝ}, Continuous h → Continuous (P h) := fun hh =>
    continuous_blockHeatBath N β B_odd (continuous_blockHeatBath N β B_even hh)
  have hP_gi : ∀ {h : GaugeConfig N L → ℝ}, IsGaugeInvariant h → IsGaugeInvariant (P h) :=
    fun hh => (hh.blockHeatBath β B_even).blockHeatBath β B_odd
  have hP_int : ∀ {h : GaugeConfig N L → ℝ}, Continuous h → ∫ U, P h U ∂μ = ∫ U, h U ∂μ := by
    intro h hh
    unfold P alternatingBlockSweep μ
    rw [integral_wilsonMeasure_blockHeatBath N β B_odd (continuous_blockHeatBath N β B_even hh),
      integral_wilsonMeasure_blockHeatBath N β B_even hh]
  have hf₀_cont : Continuous f₀ := hF_cont.sub continuous_const
  have hg₀_cont : Continuous g₀ := hG_cont.sub continuous_const
  have hf₀_gi : IsGaugeInvariant f₀ := fun g U => by simp [f₀, hF_gi g U]
  have hg₀_gi : IsGaugeInvariant g₀ := fun g U => by simp [g₀, hG_gi g U]
  have hf₀_dep : DependsOn f₀ ((S 0) : Set (Link4D L)) := fun U₁ U₂ hU => by
    simp only [f₀, hF_dep hU]
  have hg₀_dep : DependsOn g₀ ((T 0) : Set (Link4D L)) := fun U₁ U₂ hU => by
    simp only [g₀, hG_dep hU]
  have hf₀_mean : ∫ U, f₀ U ∂μ = 0 := by
    have hiF : Integrable F μ :=
      hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp only [f₀]
    rw [integral_sub hiF (integrable_const mF)]
    simp [mF, μ, Measure.real, measure_univ]
  have hg₀_mean : ∫ U, g₀ U ∂μ = 0 := by
    have hiG : Integrable G μ :=
      hG_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp only [g₀]
    rw [integral_sub hiG (integrable_const mG)]
    simp [mG, μ, Measure.real, measure_univ]
  have hiter_state : ∀ k ≤ n,
      Continuous (P^[k] f₀) ∧ Continuous (P^[k] g₀) ∧
      IsGaugeInvariant (P^[k] f₀) ∧ IsGaugeInvariant (P^[k] g₀) ∧
      (∫ U, (P^[k] f₀) U ∂μ = 0) ∧ (∫ U, (P^[k] g₀) U ∂μ = 0) ∧
      DependsOn (P^[k] f₀) ((S k) : Set (Link4D L)) ∧
      DependsOn (P^[k] g₀) ((T k) : Set (Link4D L)) ∧
      (∫ U, (f₀ U * g₀ U) ∂μ = ∫ U, (P^[k] f₀ U * P^[k] g₀ U) ∂μ) ∧
      (∫ U, (P^[k] f₀ U) ^ 2 ∂μ ≤ (θ ^ 2) ^ k * ∫ U, (f₀ U) ^ 2 ∂μ) ∧
      (∫ U, (P^[k] g₀ U) ^ 2 ∂μ ≤ (θ ^ 2) ^ k * ∫ U, (g₀ U) ^ 2 ∂μ) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨hf₀_cont, hg₀_cont, hf₀_gi, hg₀_gi, hf₀_mean, hg₀_mean, hf₀_dep, hg₀_dep,
        rfl, ?_, ?_⟩ <;> simp
    | succ k ih =>
      obtain ⟨hfc, hgc, hfgi, hggi, hfm, hgm, hfd, hgd, hprod, hfnorm, hgnorm⟩ :=
        ih (Nat.le_of_succ_le hk)
      have hstep := alternatingBlockSweep_mul_of_step N β (hsteps k (Nat.lt_of_succ_le hk))
        hfc hgc hfd hgd
      simp only [Function.iterate_succ_apply']
      refine ⟨hP_cont hfc, hP_cont hgc, hP_gi hfgi, hP_gi hggi,
        (hP_int hfc).trans hfm, (hP_int hgc).trans hgm,
        hstep.2.1, hstep.2.2, ?_, ?_, ?_⟩
      · have hfg_c : Continuous (fun U : GaugeConfig N L => P^[k] f₀ U * P^[k] g₀ U) :=
          hfc.mul hgc
        rw [hprod, ← hP_int hfg_c]
        exact congrArg (fun h => ∫ U, h U ∂μ) hstep.1
      · calc
          ∫ U, (P (P^[k] f₀) U) ^ 2 ∂μ
              ≤ θ ^ 2 * ∫ U, (P^[k] f₀ U) ^ 2 ∂μ := hcontract _ hfc hfgi hfm
          _ ≤ θ ^ 2 * ((θ ^ 2) ^ k * ∫ U, (f₀ U) ^ 2 ∂μ) :=
              mul_le_mul_of_nonneg_left hfnorm (sq_nonneg θ)
          _ = (θ ^ 2) ^ (k + 1) * ∫ U, (f₀ U) ^ 2 ∂μ := by rw [pow_succ']; ring
      · calc
          ∫ U, (P (P^[k] g₀) U) ^ 2 ∂μ
              ≤ θ ^ 2 * ∫ U, (P^[k] g₀ U) ^ 2 ∂μ := hcontract _ hgc hggi hgm
          _ ≤ θ ^ 2 * ((θ ^ 2) ^ k * ∫ U, (g₀ U) ^ 2 ∂μ) :=
              mul_le_mul_of_nonneg_left hgnorm (sq_nonneg θ)
          _ = (θ ^ 2) ^ (k + 1) * ∫ U, (g₀ U) ^ 2 ∂μ := by rw [pow_succ']; ring
  obtain ⟨hfc, hgc, -, -, -, -, -, -, hprod, hfnorm, hgnorm⟩ := hiter_state n le_rfl
  rw [hprod]
  have hfc2 : Continuous (fun U : GaugeConfig N L => (P^[n] f₀ U) ^ 2) := hfc.pow 2
  have hgc2 : Continuous (fun U : GaugeConfig N L => (P^[n] g₀ U) ^ 2) := hgc.pow 2
  have hi_f2 : Integrable (fun U => (P^[n] f₀ U) ^ 2) μ :=
    hfc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_g2 : Integrable (fun U => (P^[n] g₀ U) ^ 2) μ :=
    hgc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcs := abs_integral_mul_le_sqrt_mul_sqrt μ hi_f2 hi_g2
  have hθn : 0 ≤ θ ^ n := pow_nonneg hθ n
  have hsf : Real.sqrt (∫ U, (P^[n] f₀ U) ^ 2 ∂μ) ≤
      θ ^ n * Real.sqrt (∫ U, (f₀ U) ^ 2 ∂μ) := by
    calc
      Real.sqrt (∫ U, (P^[n] f₀ U) ^ 2 ∂μ)
          ≤ Real.sqrt ((θ ^ 2) ^ n * ∫ U, (f₀ U) ^ 2 ∂μ) := Real.sqrt_le_sqrt hfnorm
      _ = Real.sqrt ((θ ^ n) ^ 2) * Real.sqrt (∫ U, (f₀ U) ^ 2 ∂μ) := by
            rw [Real.sqrt_mul (pow_nonneg (sq_nonneg θ) n), ← pow_mul, mul_comm 2 n, pow_mul]
      _ = θ ^ n * Real.sqrt (∫ U, (f₀ U) ^ 2 ∂μ) := by rw [Real.sqrt_sq hθn]
  have hsg : Real.sqrt (∫ U, (P^[n] g₀ U) ^ 2 ∂μ) ≤
      θ ^ n * Real.sqrt (∫ U, (g₀ U) ^ 2 ∂μ) := by
    calc
      Real.sqrt (∫ U, (P^[n] g₀ U) ^ 2 ∂μ)
          ≤ Real.sqrt ((θ ^ 2) ^ n * ∫ U, (g₀ U) ^ 2 ∂μ) := Real.sqrt_le_sqrt hgnorm
      _ = Real.sqrt ((θ ^ n) ^ 2) * Real.sqrt (∫ U, (g₀ U) ^ 2 ∂μ) := by
            rw [Real.sqrt_mul (pow_nonneg (sq_nonneg θ) n), ← pow_mul, mul_comm 2 n, pow_mul]
      _ = θ ^ n * Real.sqrt (∫ U, (g₀ U) ^ 2 ∂μ) := by rw [Real.sqrt_sq hθn]
  calc
    |∫ U, P^[n] f₀ U * P^[n] g₀ U ∂μ|
        ≤ Real.sqrt (∫ U, (P^[n] f₀ U) ^ 2 ∂μ) *
            Real.sqrt (∫ U, (P^[n] g₀ U) ^ 2 ∂μ) := hcs
    _ ≤ (θ ^ n * Real.sqrt (∫ U, (f₀ U) ^ 2 ∂μ)) *
          (θ ^ n * Real.sqrt (∫ U, (g₀ U) ^ 2 ∂μ)) :=
        mul_le_mul hsf hsg (Real.sqrt_nonneg _) (mul_nonneg hθn (Real.sqrt_nonneg _))
    _ = θ ^ (2 * n) * Real.sqrt (∫ U, (f₀ U) ^ 2 ∂μ) *
          Real.sqrt (∫ U, (g₀ U) ^ 2 ∂μ) := by
        rw [two_mul, pow_add]; ring

/-- For disjoint covering sweeps the covariance estimate has an actual strict
finite-volume contraction parameter, with no extra volume prefactor. The
support witness remains necessary, and the parameter is not uniform in L. -/
theorem abs_covariance_wilsonMeasure_le_of_covering_sweep
    (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B_even B_odd : Finset (Link4D L))
    (hdisj : Disjoint B_even B_odd)
    (hcover : B_even ∪ B_odd = Finset.univ)
    {n : ℕ} (S T : ℕ → Finset (Link4D L))
    (hsteps : ∀ k < n, SeparatedSweepStep B_even B_odd (S k) (T k) (S (k + 1)) (T (k + 1)))
    {F G : GaugeConfig N L → ℝ} (hF_cont : Continuous F) (hG_cont : Continuous G)
    (hF_gi : IsGaugeInvariant F) (hG_gi : IsGaugeInvariant G)
    (hF_dep : DependsOn F ((S 0) : Set (Link4D L)))
    (hG_dep : DependsOn G ((T 0) : Set (Link4D L))) :
    let μ := wilsonMeasure N L β
    let mF := ∫ U, F U ∂μ
    let mG := ∫ U, G U ∂μ
    |∫ U, (F U - mF) * (G U - mG) ∂μ| ≤
      (wilsonSweepTheta L β) ^ (2 * n) *
        Real.sqrt (∫ U, (F U - mF) ^ 2 ∂μ) *
        Real.sqrt (∫ U, (G U - mG) ^ 2 ∂μ) := by
  apply abs_covariance_wilsonMeasure_le_of_alternating_block_contraction
    N β B_even B_odd (wilsonSweepTheta_nonneg L β) ?_ S T hsteps
    hF_cont hG_cont hF_gi hG_gi hF_dep hG_dep
  intro h hh _ hmean
  rw [wilsonSweepTheta_sq]
  exact alternatingBlockSweep_sq_le N β hdisj hcover hh hmean

end TruthMines.Core.MeasureTheory.GaugeTheory
