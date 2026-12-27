/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMillsLocalBootstrapObstruction.Perturbation
public import TruthMines.Core.MeasureTheory.GaugeTheory.LocalObservables
import Mathlib.Tactic

@[expose] public section
namespace TruthMines.Results.YangMillsLocalBootstrapObstruction

open MeasureTheory Finset Filter Set
open scoped ENNReal Topology
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
set_option maxRecDepth 4096
noncomputable section

theorem real_local_approx (F : C(Config,ℝ)) {ε : ℝ} (hε : 0<ε) :
    ∃ S : Finset LinkZ4, ∃ G : C(Config,ℝ), DependsOn G S ∧ ∀ U, |F U-G U|≤ε := by
  classical
  let Fc : C(Config,ℂ) := ⟨fun U=>(F U:ℂ),Complex.continuous_ofReal.comp F.continuous⟩
  obtain ⟨S,hS⟩ := LocalWilson.finite_control Fc hε
  let f : Config→Config := fun U=>S.piecewise U (fun _=>1)
  have hfc : Continuous f := by
    apply continuous_pi
    intro e
    by_cases he : e∈S
    · simpa [f,he,Finset.piecewise_eq_of_mem] using (continuous_apply e : Continuous fun U : Config=>U e)
    · simpa [f,he,Finset.piecewise_eq_of_notMem] using (continuous_const : Continuous fun _ : Config=>(1:SUN 2))
  refine ⟨S,⟨F ∘ f,F.continuous.comp hfc⟩,?_,?_⟩
  · intro U V hUV
    change F (f U)=F (f V)
    congr 1
    funext e
    by_cases he : e∈S
    · simpa [f,he,Finset.piecewise_eq_of_mem] using hUV e he
    · simp [f,he,Finset.piecewise_eq_of_notMem]
  · intro U
    have h := hS U (f U) (fun e he=>by simp [f,he,Finset.piecewise_eq_of_mem])
    simpa [Fc,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using h.le

theorem integral_approx_le (μ : ProbabilityMeasure Config) (F G : C(Config,ℝ))
    (ε : ℝ) (h : ∀ U, |F U-G U|≤ε) :
    |(∫ U,F U ∂μ.toMeasure)-(∫ U,G U ∂μ.toMeasure)|≤ε := by
  have hF := F.continuous.integrable_of_hasCompactSupport (μ:=μ.toMeasure) (HasCompactSupport.of_compactSpace _)
  have hG := G.continuous.integrable_of_hasCompactSupport (μ:=μ.toMeasure) (HasCompactSupport.of_compactSpace _)
  rw [← integral_sub hF hG,← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const (μ:=μ.toMeasure)
    (f:=fun U=>F U-G U) (C:=ε)
    (Eventually.of_forall fun U=>by simpa [Real.norm_eq_abs] using h U)

theorem probability_ext_local (μ ν : ProbabilityMeasure Config)
    (h : ∀ (S : Finset LinkZ4) (F : C(Config,ℝ)),DependsOn F S →
      (∫ U,F U ∂μ.toMeasure)=∫ U,F U ∂ν.toMeasure) : μ=ν := by
  apply Subtype.ext
  change μ.toMeasure=ν.toMeasure
  letI : IsFiniteMeasure μ.toMeasure := inferInstance
  letI : IsFiniteMeasure ν.toMeasure := inferInstance
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  have hh (ε : ℝ) (hε : 0<ε) :
      |(∫ U,F U ∂μ.toMeasure)-(∫ U,F U ∂ν.toMeasure)|≤ε := by
    obtain ⟨S,G,hG,he⟩ := real_local_approx ⟨F,F.continuous⟩ (half_pos hε)
    have hμ := abs_le.mp (integral_approx_le μ ⟨F,F.continuous⟩ G (ε/2) he)
    have hν := abs_le.mp (integral_approx_le ν ⟨F,F.continuous⟩ G (ε/2) he)
    change -(ε/2) ≤ (∫ U,F U ∂μ.toMeasure)-(∫ U,G U ∂μ.toMeasure) ∧
      (∫ U,F U ∂μ.toMeasure)-(∫ U,G U ∂μ.toMeasure)≤ε/2 at hμ
    change -(ε/2) ≤ (∫ U,F U ∂ν.toMeasure)-(∫ U,G U ∂ν.toMeasure) ∧
      (∫ U,F U ∂ν.toMeasure)-(∫ U,G U ∂ν.toMeasure)≤ε/2 at hν
    have hEq := h S G hG
    exact abs_le.mpr ⟨by linarith [hμ.1,hν.2],by linarith [hμ.2,hν.1]⟩
  by_contra hn
  have hp : 0 < |(∫ U,F U ∂μ.toMeasure)-(∫ U,F U ∂ν.toMeasure)| :=
    abs_pos.mpr (sub_ne_zero.mpr hn)
  have hbad := hh _ (half_pos hp)
  linarith

section Input
variable {Ω : Type*} [MeasurableSpace Ω]
variable (P : Measure Ω) [IsProbabilityMeasure P] (ξ : Ω→SiteZ4→ℝ)
variable (hξ : ∀ z,Measurable (fun a=>ξ a z)) (hb : ∀ a z,|ξ a z|≤1)
variable (R : ℕ) {β : ℝ} (hβ : 0≤β) (μ : ProbabilityMeasure Config)
variable (hμ : IsSingleSiteGibbs (sunHaar 2) (linkEnergy β) μ.toMeasure)

def LocalFormula (ν : ProbabilityMeasure Config) : Prop :=
  ∀ (S : Finset LinkZ4) (F : C(Config,ℝ)),DependsOn F S →
    (∫ U,F U ∂ν.toMeasure)=
      ∑ A∈(touchedMarks R S).powerset, (1/2:ℝ)^A.card*hiddenMoment P ξ A*
        (∫ U,F U*markProduct R β A U ∂μ.toMeasure)

theorem clusterPoint_localFormula (ν : ProbabilityMeasure Config)
    (hν : MapClusterPt ν (atTop : Filter (Finset SiteZ4))
      (perturbedFiniteLaw P ξ hξ hb R hβ μ hμ)) :
    LocalFormula P ξ R (β:=β) μ ν := by
  intro S F hF
  let I : ProbabilityMeasure Config→ℝ := fun ν=>∫ U,F U ∂ν.toMeasure
  let c := ∑ A∈(touchedMarks R S).powerset,(1/2:ℝ)^A.card*hiddenMoment P ξ A*
    (∫ U,F U*markProduct R β A U ∂μ.toMeasure)
  have hI : Continuous I := ProbabilityMeasure.continuous_integral_continuousMap F
  have ht : Tendsto (I ∘ perturbedFiniteLaw P ξ hξ hb R hβ μ hμ) atTop (𝓝 c) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (touchedMarks R S)] with T hT
      exact (stabilized_local_formula P ξ hξ hb R hβ μ hμ hT F hF).symm)
  have hc := MapClusterPt.continuousAt_comp hI.continuousAt hν
  let g := 𝓝 (I ν) ⊓ Filter.map (I ∘ perturbedFiniteLaw P ξ hξ hb R hβ μ hμ) atTop
  have : g.NeBot := hc.clusterPt
  exact tendsto_nhds_unique (f:=id) (l:=g) inf_le_left (inf_le_right.trans ht)

theorem exists_perturbedLimit :
    ∃ ν : ProbabilityMeasure Config,
      Tendsto (perturbedFiniteLaw P ξ hξ hb R hβ μ hμ) atTop (𝓝 ν) ∧
      LocalFormula P ξ R (β:=β) μ ν := by
  have hcompact : IsCompact (Set.univ : Set (ProbabilityMeasure Config)) := isCompact_univ
  obtain ⟨ν,_,hν⟩ := hcompact.exists_mapClusterPt
    (f:=(atTop : Filter (Finset SiteZ4))) (u:=perturbedFiniteLaw P ξ hξ hb R hβ μ hμ) (by simp)
  have hf := clusterPoint_localFormula P ξ hξ hb R hβ μ hμ ν hν
  refine ⟨ν,hcompact.tendsto_nhds_of_unique_mapClusterPt (by simp) (fun ν' _ hn=>?_ ),hf⟩
  have hf' := clusterPoint_localFormula P ξ hξ hb R hβ μ hμ ν' hn
  exact probability_ext_local _ _ (fun S F hF=>(hf' S F hF).trans (hf S F hF).symm)

theorem touchedMarks_box_card_le_one (S : Finset LinkZ4) (x : SiteZ4)
    (hx : ∀ e∈S,∀ j,x j≤e.1 j ∧ e.1 j≤x j+(R:ℤ)) :
    (touchedMarks R S).card≤1 := by
  apply Finset.card_le_one.mpr
  intro z hz w hw
  exact box_mark_unique R z w x (hx _ ((mem_touchedMarks R S z).mp hz))
    (hx _ ((mem_touchedMarks R S w).mp hw))

theorem localFormula_real_same (ν : ProbabilityMeasure Config) (hν : LocalFormula P ξ R (β:=β) μ ν)
    (hmean : ∀ z,∫ a,ξ a z ∂P=0)
    (S : Finset LinkZ4) (x : SiteZ4)
    (hx : ∀ e∈S,∀ j,x j≤e.1 j ∧ e.1 j≤x j+(R:ℤ))
    (F : C(Config,ℝ)) (hF : DependsOn F S) :
    (∫ U,F U ∂ν.toMeasure)=∫ U,F U ∂μ.toMeasure := by
  rw [hν S F hF]
  have hc := touchedMarks_box_card_le_one R S x hx
  rw [Finset.sum_eq_single ∅]
  · simp [markProduct]
  · intro A hA hne
    have hn : 0<A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have hp : A.card≤1 := (Finset.card_le_card (mem_powerset.mp hA)).trans hc
    obtain ⟨z,rfl⟩ := Finset.card_eq_one.mp (by omega : A.card=1)
    rw [hiddenMoment_singleton,hmean,mul_zero,zero_mul]
  · simp

end Input

end
end TruthMines.Results.YangMillsLocalBootstrapObstruction
