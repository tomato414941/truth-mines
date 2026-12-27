module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockHeatBath.ProbabilityKernel
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Alternating Wilson block sweeps and covariance contraction

The actual gauge-covariant finite-volume Gibbs resampling operators are
constructed in `WilsonBlockHeatBath.Kernel` and identified with the native
Markov kernel and Gibbs specification in `WilsonBlockHeatBath.ProbabilityKernel`.
Here we prove that support
separation through prescribed alternating sweeps transfers a given
mean-zero gauge-invariant continuous-observable L² contraction into a
covariance bound, together with a good-collar Cauchy–Schwarz decomposition.
The block dynamics setting is discussed in Martinelli, *Lectures on Glauber
dynamics for discrete spin models* (1999), Section 3.6. The required
contraction coefficient and separated support steps are hypotheses; no
unconditional Wilson mixing rate, spectral gap, or continuum limit is proved.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Filter Finset Set
open scoped BigOperators ENNReal

/-! ## Section 4: Alternating-Block `L²` Contraction Bridge & Equilibrium Good-Collar Bound -/

/-- Elementary `L²(μ)` Cauchy–Schwarz inequality for integrable functions on any measure space. -/
theorem abs_integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f g : α → ℝ}
    (hf2 : Integrable (fun x => (f x) ^ 2) μ)
    (hg2 : Integrable (fun x => (g x) ^ 2) μ)
    (_hfg : Integrable (fun x => f x * g x) μ) :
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

/-- Two-family alternating block heat-bath sweep `P = Π_{B_odd} ∘ Π_{B_even}`. -/
def alternatingBlockSweep (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (B_even B_odd : Finset (Link4D L))
    (F : GaugeConfig N L → ℝ) : GaugeConfig N L → ℝ :=
  blockHeatBath N β B_odd (blockHeatBath N β B_even F)

/-- Witness that one alternating sweep `(B_even, B_odd)` splits into plaquette-separated active
sub-blocks keeping the supports `(S, T)` separated through both half-steps. -/
structure SeparatedSweepStep {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (B_even B_odd S T S_next T_next : Finset (Link4D L)) where
  evenL : Finset (Link4D L)
  evenR : Finset (Link4D L)
  oddL : Finset (Link4D L)
  oddR : Finset (Link4D L)
  h_even_union : B_even = evenL ∪ evenR
  h_even_sep : PlaquetteSeparated evenL evenR
  h_disj_evenR : Disjoint S evenR
  h_disj_evenL : Disjoint T evenL
  h_odd_union : B_odd = oddL ∪ oddR
  h_odd_sep : PlaquetteSeparated oddL oddR
  h_disj_oddR : Disjoint ((S \ evenL) ∪ collarLinks evenL) oddR
  h_disj_oddL : Disjoint ((T \ evenR) ∪ collarLinks evenR) oddL
  h_S_next : S_next = (((S \ evenL) ∪ collarLinks evenL) \ oddL) ∪ collarLinks oddL
  h_T_next : T_next = (((T \ evenR) ∪ collarLinks evenR) \ oddR) ∪ collarLinks oddR

private theorem indep_of_dependsOn_disjoint {N : ℕ} {L : Fin 4 → ℕ}
    {Φ : GaugeConfig N L → ℝ} {S B : Finset (Link4D L)}
    (hS : DependsOn Φ (S : Set (Link4D L))) (hd : Disjoint S B) :
    ∀ W X : GaugeConfig N L, Φ (spliceConfig B W X) = Φ X := by
  intro W X
  refine hS fun e he => ?_
  have heB : e ∉ B := Finset.disjoint_left.mp hd (Finset.mem_coe.mp he)
  simp [spliceConfig, heB]

/-- Single-step support propagation and product factorization for `alternatingBlockSweep`. -/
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
    ⟨evenL, evenR, oddL, oddR, rfl, h_even_sep, h_disj_evenR, h_disj_evenL,
      rfl, h_odd_sep, h_disj_oddR, h_disj_oddL, rfl, rfl⟩
  have heven_mul : blockHeatBath N β (evenL ∪ evenR) (fun X => Φ X * Ψ X) =
      fun X => blockHeatBath N β (evenL ∪ evenR) Φ X *
        blockHeatBath N β (evenL ∪ evenR) Ψ X := by
    funext U
    exact blockHeatBath_union_mul_of_plaquetteSeparated N β h_even_sep hΦ_cont hΨ_cont
      (indep_of_dependsOn_disjoint hΦ_dep h_disj_evenR)
      (indep_of_dependsOn_disjoint hΨ_dep h_disj_evenL) U
  have heven_Φ_eq : blockHeatBath N β (evenL ∪ evenR) Φ = blockHeatBath N β evenL Φ := by
    funext U
    exact blockHeatBath_union_of_indep_right N β h_even_sep hΦ_cont
      (indep_of_dependsOn_disjoint hΦ_dep h_disj_evenR) U
  have heven_Ψ_eq : blockHeatBath N β (evenL ∪ evenR) Ψ = blockHeatBath N β evenR Ψ := by
    funext U
    exact blockHeatBath_union_of_indep_left N β h_even_sep hΨ_cont
      (indep_of_dependsOn_disjoint hΨ_dep h_disj_evenL) U
  have hΦ'_dep : DependsOn (blockHeatBath N β (evenL ∪ evenR) Φ)
      ((((S \ evenL) ∪ collarLinks evenL : Finset (Link4D L)) : Set (Link4D L))) := by
    rw [heven_Φ_eq]; exact dependsOn_blockHeatBath N β evenL hΦ_dep
  have hΨ'_dep : DependsOn (blockHeatBath N β (evenL ∪ evenR) Ψ)
      ((((T \ evenR) ∪ collarLinks evenR : Finset (Link4D L)) : Set (Link4D L))) := by
    rw [heven_Ψ_eq]; exact dependsOn_blockHeatBath N β evenR hΨ_dep
  have hΦ'_cont : Continuous (blockHeatBath N β (evenL ∪ evenR) Φ) :=
    continuous_blockHeatBath N β (evenL ∪ evenR) hΦ_cont
  have hΨ'_cont : Continuous (blockHeatBath N β (evenL ∪ evenR) Ψ) :=
    continuous_blockHeatBath N β (evenL ∪ evenR) hΨ_cont
  refine ⟨?_, ?_, ?_⟩
  · unfold alternatingBlockSweep
    rw [heven_mul]
    funext U
    exact blockHeatBath_union_mul_of_plaquetteSeparated N β h_odd_sep hΦ'_cont hΨ'_cont
      (indep_of_dependsOn_disjoint hΦ'_dep h_disj_oddR)
      (indep_of_dependsOn_disjoint hΨ'_dep h_disj_oddL) U
  · unfold alternatingBlockSweep
    have hodd_Φ_eq : blockHeatBath N β (oddL ∪ oddR) (blockHeatBath N β (evenL ∪ evenR) Φ) =
        blockHeatBath N β oddL (blockHeatBath N β (evenL ∪ evenR) Φ) := by
      funext U
      exact blockHeatBath_union_of_indep_right N β h_odd_sep hΦ'_cont
        (indep_of_dependsOn_disjoint hΦ'_dep h_disj_oddR) U
    rw [hodd_Φ_eq]
    exact dependsOn_blockHeatBath N β oddL hΦ'_dep
  · unfold alternatingBlockSweep
    have hodd_Ψ_eq : blockHeatBath N β (oddL ∪ oddR) (blockHeatBath N β (evenL ∪ evenR) Ψ) =
        blockHeatBath N β oddR (blockHeatBath N β (evenL ∪ evenR) Ψ) := by
      funext U
      exact blockHeatBath_union_of_indep_left N β h_odd_sep hΨ'_cont
        (indep_of_dependsOn_disjoint hΨ'_dep h_disj_oddL) U
    rw [hodd_Ψ_eq]
    exact dependsOn_blockHeatBath N β oddR hΨ'_dep

/-- **Main Finite-Box Alternating Block-Mixing Covariance Decay Theorem (Zegarlinski /
Martinelli–Olivieri Bridge)**:
Suppose the alternating two-family block heat-bath sweep `P = Π_{B_odd} ∘ Π_{B_even}` contracts the
`L²(wilsonMeasure N L β)` norm of every mean-zero `SU(N)`-gauge-invariant continuous observable by
`θ ≥ 0`. Then for any two gauge-invariant continuous observables `F, G` whose supports remain
separated through `n` alternating sweep steps (`∀ k < n, SeparatedSweepStep ...`), their connected
Gibbs covariance satisfies the volume-independent exponential decay bound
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
  have hfcg : Continuous (fun U : GaugeConfig N L => P^[n] f₀ U * P^[n] g₀ U) := hfc.mul hgc
  have hi_f2 : Integrable (fun U => (P^[n] f₀ U) ^ 2) μ :=
    hfc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_g2 : Integrable (fun U => (P^[n] g₀ U) ^ 2) μ :=
    hgc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_fg : Integrable (fun U => P^[n] f₀ U * P^[n] g₀ U) μ :=
    hfcg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcs := abs_integral_mul_le_sqrt_mul_sqrt μ hi_f2 hi_g2 hi_fg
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

/-- **Equilibrium Good-Collar vs Bad-Collar `L²` Contraction Decomposition**:
When worst-case frustrated collar configurations `E_bad` fail to contract (as above the 3D surface
ordering threshold `β_wall^* ≈ 2.45`), decomposing `L²(wilsonMeasure N L β)` into `E_badᶜ`
(contracting at rate `θ_good`) and `E_bad` bounds the total `L²` norm via `√(μ(E_bad))` times the
fourth-moment scale `√(∫ g^4 ∂μ)`. -/
theorem integral_sq_le_of_goodCollar_contraction
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {E_bad : Set (GaugeConfig N L)} (hE : MeasurableSet E_bad)
    {f g : GaugeConfig N L → ℝ} (hg : Continuous g) {θ_good : ℝ}
    (hgood : ∫ U in E_badᶜ, (g U) ^ 2 ∂(wilsonMeasure N L β) ≤
      θ_good ^ 2 * ∫ U, (f U) ^ 2 ∂(wilsonMeasure N L β)) :
    ∫ U, (g U) ^ 2 ∂(wilsonMeasure N L β) ≤
      θ_good ^ 2 * ∫ U, (f U) ^ 2 ∂(wilsonMeasure N L β) +
        Real.sqrt ((wilsonMeasure N L β).real E_bad) *
          Real.sqrt (∫ U, (g U) ^ 4 ∂(wilsonMeasure N L β)) := by
  set μ := wilsonMeasure N L β
  have hgc2 : Continuous (fun U : GaugeConfig N L => (g U) ^ 2) := hg.pow 2
  have hgc4 : Continuous (fun U : GaugeConfig N L => (g U) ^ 4) := hg.pow 4
  have hg2_int : Integrable (fun U => (g U) ^ 2) μ :=
    hgc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg4_int : Integrable (fun U => (g U) ^ 4) μ :=
    hgc4.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_add_compl hE hg2_int, add_comm]
  refine add_le_add hgood ?_
  have h1_int : Integrable (fun _ : GaugeConfig N L => ((1 : ℝ)) ^ 2) (μ.restrict E_bad) :=
    integrable_const _
  have h2_int : Integrable (fun U : GaugeConfig N L => ((g U) ^ 2) ^ 2) (μ.restrict E_bad) := by
    have hpow : (fun U : GaugeConfig N L => ((g U) ^ 2) ^ 2) = fun U => (g U) ^ 4 := by
      funext U; ring
    rw [hpow]; exact hg4_int.restrict
  have h12_int : Integrable (fun U : GaugeConfig N L => (1 : ℝ) * (g U) ^ 2) (μ.restrict E_bad) := by
    simpa only [one_mul] using hg2_int.restrict
  have hcs := abs_integral_mul_le_sqrt_mul_sqrt (μ.restrict E_bad) h1_int h2_int h12_int
  simp only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one] at hcs
  have hreal : (μ.restrict E_bad).real Set.univ = μ.real E_bad := by
    simp [Measure.real]
  rw [hreal] at hcs
  have hnonneg : 0 ≤ ∫ U in E_bad, (g U) ^ 2 ∂μ := integral_nonneg fun U => sq_nonneg (g U)
  rw [abs_of_nonneg hnonneg] at hcs
  have hpow4 : (∫ U in E_bad, ((g U) ^ 2) ^ 2 ∂μ) ≤ ∫ U, (g U) ^ 4 ∂μ := by
    have heq : (fun U : GaugeConfig N L => ((g U) ^ 2) ^ 2) = fun U => (g U) ^ 4 := by
      funext U; ring
    rw [heq]
    exact setIntegral_le_integral hg4_int (Eventually.of_forall fun U => by positivity)
  exact hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpow4) (Real.sqrt_nonneg _))

end TruthMines.Core.MeasureTheory.GaugeTheory
