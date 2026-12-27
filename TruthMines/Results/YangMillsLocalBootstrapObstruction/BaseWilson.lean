/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMillsLocalBootstrapObstruction.PerturbationLimit
public import TruthMines.Results.YangMillsLocalBootstrapObstruction.MarkTransforms
public import TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.Positivity
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteWilsonTranslation
import Mathlib.Tactic

@[expose] public section
namespace TruthMines.Results.YangMillsLocalBootstrapObstruction

open MeasureTheory Finset Filter Set
open scoped ENNReal Topology Matrix
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.YangMills4DPlaquetteCorrelationLength
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

set_option maxRecDepth 4096
noncomputable section

theorem periodicWilsonLaw_eq (R n : ℕ) (β : ℝ) :
    periodicWilsonLaw R n β=wilsonPeriodicProbMeasure 2 (TorusSize R n) β := rfl

theorem torusSide_tendsto (R : ℕ) : Tendsto (torusSide R) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  refine ⟨b,fun n hn=>?_⟩
  unfold torusSide
  have hp : 1≤2*(2*(R+5))*(2*(R+5)+1) := Nat.succ_le_of_lt (by positivity)
  exact (show b≤n+1 by omega).trans (by simpa using Nat.mul_le_mul_right (n+1) hp)

def halfSide (R n : ℕ) : ℕ := (2*(R+5))*(2*(R+5)+1)*(n+1)

theorem exists_cubicWilsonLimit (R : ℕ) (β : ℝ) :
    ∃ μ : ProbabilityMeasure Config,∃ φ : ℕ→ℕ,StrictMono φ ∧
      Tendsto (fun n=>periodicWilsonLaw R (φ n) β) atTop (𝓝 μ) ∧
      MapClusterPt μ atTop (fun n=>periodicWilsonLaw R n β) ∧
      IsEvenTimePeriodicLimit 2 β μ := by
  -- Choose the explicit cubic torus exhaustion.
  obtain ⟨μ,φ,hφ,hlim,hμ⟩ := exists_evenTimePeriodicLimit_of_torusSeq 2 β
    (fun n=>TorusSize R n) (halfSide R) (torusSizeNeZero R)
    (fun n=>by unfold TorusSize torusSide halfSide; ring)
    (fun _=>torusSide_tendsto R)
  have hh : Tendsto (fun n=>periodicWilsonLaw R (φ n) β) atTop (𝓝 μ) := hlim
  refine ⟨μ,φ,hφ,hh,?_,hμ⟩
  exact MapClusterPt.of_comp hφ.tendsto_atTop hh.mapClusterPt

def permuteSite (σ : Equiv.Perm (Fin 4)) (x : SiteZ4) : SiteZ4 := fun i=>x (σ.symm i)

def permuteConfig (σ : Equiv.Perm (Fin 4)) (U : Config) : Config :=
  fun e=>U (permuteSite σ e.1,σ e.2)

theorem continuous_permuteConfig (σ : Equiv.Perm (Fin 4)) :
    Continuous (permuteConfig σ) := continuous_pi fun _=>continuous_apply _

theorem permuteConfig_symm (σ : Equiv.Perm (Fin 4)) (U : Config) :
    permuteConfig σ.symm (permuteConfig σ U)=U := by
  funext e
  rcases e with ⟨x,i⟩
  simp only [permuteConfig,Equiv.apply_symm_apply]
  congr 2
  funext j
  simp [permuteSite]

theorem permuteConfig_swap (j : Fin 4) :
    Function.Involutive (permuteConfig (Equiv.swap 0 j)) := by
  intro U
  rw [← Equiv.symm_swap]
  exact permuteConfig_symm _ U

theorem permuteConfig_lift (R n : ℕ) (σ : Equiv.Perm (Fin 4)) (U : GaugeConfig 2 (TorusSize R n)) :
    permuteConfig σ (periodicExtension R n U)=
      periodicExtension R n (pullSpacetimePerm 2 σ (TorusSize R n) U) := by
  funext e
  unfold permuteConfig periodicExtension
  rw [pullSpacetimePerm_apply]
  rfl

theorem cubicLimit_perm_preserving {R : ℕ} {β : ℝ} {μ : ProbabilityMeasure Config}
    {φ : ℕ→ℕ} (hlim : Tendsto (fun n=>periodicWilsonLaw R (φ n) β) atTop (𝓝 μ))
    (σ : Equiv.Perm (Fin 4)) :
    MeasurePreserving (permuteConfig σ) μ.toMeasure μ.toMeasure := by
  refine ⟨(continuous_permuteConfig σ).measurable,ext_of_forall_integral_eq_of_IsFiniteMeasure (fun F=>?_ )⟩
  rw [integral_map (continuous_permuteConfig σ).aemeasurable F.continuous.aestronglyMeasurable]
  let G : C(Config,ℝ) := ⟨F ∘ permuteConfig σ,F.continuous.comp (continuous_permuteConfig σ)⟩
  let Fc : C(Config,ℝ) := ⟨F,F.continuous⟩
  have hg := (ProbabilityMeasure.continuous_integral_continuousMap G).continuousAt.tendsto.comp hlim
  have hf := (ProbabilityMeasure.continuous_integral_continuousMap Fc).continuousAt.tendsto.comp hlim
  have he (n : ℕ) : (∫ U,G U ∂(periodicWilsonLaw R (φ n) β).toMeasure)=
      ∫ U,Fc U ∂(periodicWilsonLaw R (φ n) β).toMeasure := by
    rw [periodicWilsonLaw_eq,integral_wilsonPeriodicProbMeasure β G.continuous,
      integral_wilsonPeriodicProbMeasure β Fc.continuous]
    change wilsonExpectation 2 (TorusSize R (φ n)) β (fun U=>F (permuteConfig σ (periodicExtension R (φ n) U)))=_
    simp_rw [permuteConfig_lift]
    exact wilsonExpectation_pullSpacetimePerm 2 σ (TorusSize R (φ n)) β (fun U=>F (periodicExtension R (φ n) U))
  exact tendsto_nhds_unique (hg.congr' (Eventually.of_forall he)) hf

theorem blockReflection_zero_axis (U : Config) :
    blockReflection 0 0 U=reflection (translate (-1) U) := by
  funext e
  rcases e with ⟨x,i⟩
  by_cases h : i=0
  · subst i
    simp [blockReflection,reflection,translate,timeSite,reflectSite]
    congr 2
    ring
  · simp [blockReflection,reflection,translate,h,timeSite,reflectSite]
    rw [show (-1:ℤ)-x 0=-x 0+-1 by ring]

theorem blockReflection_translate (k : ℤ) (U : Config) :
    blockReflection 0 k U=translate (-k) (blockReflection 0 0 (translate k U)) := by
  funext e
  rcases e with ⟨x,i⟩
  by_cases h : i=0
  · subst i
    simp [blockReflection,translate,timeSite]
    congr 2
    ring
  · simp [blockReflection,translate,timeSite,h]
    congr 2
    ring

theorem blockReflection_permute (σ : Equiv.Perm (Fin 4)) (j : Fin 4) (k : ℤ) (U : Config) :
    permuteConfig σ (blockReflection (σ j) k U)=blockReflection j k (permuteConfig σ U) := by
  funext e
  rcases e with ⟨x,i⟩
  have hx : permuteSite σ (Function.update x j (2*k-1-x j-(if i=j then 1 else 0)))=
    Function.update (permuteSite σ x) (σ j)
      (2*k-1-permuteSite σ x (σ j)-(if σ i=σ j then 1 else 0)) := by
    funext d
    simp only [permuteSite,Equiv.symm_apply_apply,EmbeddingLike.apply_eq_iff_eq,Function.update_apply]
    by_cases h : d=σ j
    · subst d; simp
    · have h' : σ.symm d≠j := fun he=>h ((Equiv.symm_apply_eq σ).mp he)
      simp [h,h']
  simp only [permuteConfig,blockReflection,Prod.fst,Prod.snd,EmbeddingLike.apply_eq_iff_eq]
  rw [hx]
  simp only [EmbeddingLike.apply_eq_iff_eq]

theorem cubicLimit_blockReflection_preserving {R : ℕ} {β : ℝ} {μ : ProbabilityMeasure Config}
    {φ : ℕ→ℕ} (hlim : Tendsto (fun n=>periodicWilsonLaw R (φ n) β) atTop (𝓝 μ))
    (hμ : IsEvenTimePeriodicLimit 2 β μ) (j : Fin 4) (k : ℤ) :
    MeasurePreserving (blockReflection j k) μ.toMeasure μ.toMeasure := by
  have h0 : MeasurePreserving (blockReflection 0 0) μ.toMeasure μ.toMeasure := by
    have h := (limit_preserves_reflection hμ).comp (limit_preserves_translate hμ (-1))
    convert h using 1
    funext U
    exact blockReflection_zero_axis U
  have h1 : MeasurePreserving (blockReflection 0 k) μ.toMeasure μ.toMeasure := by
    have h := (limit_preserves_translate hμ (-k)).comp (h0.comp (limit_preserves_translate hμ k))
    convert h using 1
    funext U
    exact blockReflection_translate k U
  let σ := Equiv.swap 0 j
  have hs : σ 0=j := Equiv.swap_apply_left _ _
  have hperm := cubicLimit_perm_preserving hlim σ
  have h := hperm.comp (h1.comp hperm)
  convert h using 1
  funext U
  have he := blockReflection_permute σ 0 k U
  rw [hs] at he
  change blockReflection j k U=permuteConfig σ (blockReflection 0 k (permuteConfig σ U))
  rw [← he,permuteConfig_swap j]

end
end TruthMines.Results.YangMillsLocalBootstrapObstruction
