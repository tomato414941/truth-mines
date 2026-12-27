/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.YangMillsLocalBootstrapObstruction.HiddenMixing
public import TruthMines.Results.YangMillsLocalBootstrapObstruction.PerturbationLimit
public import TruthMines.Results.YangMillsLocalBootstrapObstruction.MarkTransforms
import Mathlib.Tactic

@[expose] public section
namespace TruthMines.Results.YangMillsLocalBootstrapObstruction
open MeasureTheory Finset Set Filter
open scoped Topology BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
open Hidden
set_option maxRecDepth 4096
noncomputable section

theorem sum_powerset_disjoint {ι : Type*} [DecidableEq ι] {S T : Finset ι}
    (h : Disjoint S T) (f : Finset ι→ℝ) :
    (∑ C∈(S∪T).powerset,f C)=∑ A∈S.powerset,∑ B∈T.powerset,f (A∪B) := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | insert a S ha ih =>
    have ht : a∉T := fun ht=>Finset.disjoint_left.mp h (mem_insert_self _ _) ht
    have hs : Disjoint S T := h.mono_left (Finset.subset_insert _ _)
    rw [Finset.insert_union,Finset.sum_powerset_insert (by simp [ha,ht]),
      Finset.sum_powerset_insert ha,ih hs,ih hs]
    simp [Finset.insert_union]

theorem touchedMarks_time (R : ℕ) (d : ℤ) (S : Finset LinkZ4) :
    touchedMarks R (S.image (timeLink (d*period R 0)))=(touchedMarks R S).image (timeSite d) := by
  classical
  ext z
  rw [mem_touchedMarks,Finset.mem_image,Finset.mem_image]
  constructor
  · rintro ⟨e,he,h⟩
    let w := timeSite (-d) z
    have hw : timeSite d w=z := by simp [w,timeSite_add,timeSite_zero]
    refine ⟨w,(mem_touchedMarks R S w).mpr ?_,hw⟩
    have h' : timeLink (d*period R 0) (mark R w)=timeLink (d*period R 0) e := by
      rw [timeLink_mark,hw,h]
    rwa [timeLink_injective _ h']
  · rintro ⟨w,hw,rfl⟩
    exact ⟨mark R w,(mem_touchedMarks R S w).mp hw,timeLink_mark R d w⟩

theorem markProduct_translate (R : ℕ) (β : ℝ) (d : ℤ) (A : Finset SiteZ4) (U : Config) :
    markProduct R β A (translate (d*period R 0) U)=markProduct R β (A.image (timeSite d)) U := by
  unfold markProduct
  rw [Finset.prod_image (timeSite_injective d).injOn]
  exact Finset.prod_congr rfl fun z _=>markedTilt_translate R β d z U

theorem translated_local_dep {F : C(Config,ℝ)} {S : Finset LinkZ4} (hF : DependsOn F S) (d : ℤ) :
    DependsOn (fun U=>F (translate d U)) (S.image (timeLink d)) := by
  intro U V hUV
  apply hF
  intro e he
  exact hUV (timeLink d e) (mem_image.mpr ⟨e,he,rfl⟩)

theorem local_mean_translate (R : ℕ) {β : ℝ} (hβ : 0≤β) {μ ν : ProbabilityMeasure Config}
    (hν : LocalFormula hiddenLaw field R (β:=β) μ ν)
    (hμ : ∀ d,MeasurePreserving (translate d) μ.toMeasure μ.toMeasure)
    (d : ℤ) {S : Finset LinkZ4} (F : C(Config,ℝ)) (hF : DependsOn F S) :
    (∫ U,F (translate (d*period R 0) U) ∂ν.toMeasure)=∫ U,F U ∂ν.toMeasure := by
  let D := d*period R 0
  let G : C(Config,ℝ) := ⟨F ∘ translate D,F.continuous.comp (continuous_translate D)⟩
  change (∫ U,G U ∂ν.toMeasure)=_
  rw [hν _ G (translated_local_dep hF D),hν S F hF,touchedMarks_time,Finset.powerset_image,
    Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro A _
    rw [Finset.card_image_of_injective _ (timeSite_injective d),fieldMoment_shift,← markProduct_translate]
    congr 1
    let Q := fun U=>F U*markProduct R β A U
    have hQ : Continuous Q := F.continuous.mul (continuous_markProduct R hβ A)
    change (∫ U,Q (translate D U) ∂μ.toMeasure)=∫ U,Q U ∂μ.toMeasure
    rw [← integral_map (hμ D).measurable.aemeasurable hQ.aestronglyMeasurable,(hμ D).map_eq]
  · exact (Finset.image_injective.mpr (timeSite_injective d)).injOn

theorem local_join_formula (R : ℕ) {β : ℝ} (hβ : 0≤β) {μ ν : ProbabilityMeasure Config}
    (hν : LocalFormula hiddenLaw field R (β:=β) μ ν)
    {S T : Finset LinkZ4} (F G : C(Config,ℝ)) (hF : DependsOn F S) (hG : DependsOn G T)
    (d : ℤ) (hd : Disjoint (touchedMarks R S) ((touchedMarks R T).image (timeSite d))) :
    (∫ U,F U*G (translate (d*period R 0) U) ∂ν.toMeasure)=
      ∑ A∈(touchedMarks R S).powerset,∑ B∈(touchedMarks R T).powerset,
        ((1/2:ℝ)^A.card*(1/2:ℝ)^B.card)*
          hiddenMoment hiddenLaw field (A∪B.image (timeSite d))*
          ∫ U,(F U*markProduct R β A U)*
            ((G (translate (d*period R 0) U))*markProduct R β B (translate (d*period R 0) U)) ∂μ.toMeasure := by
  classical
  let D := d*period R 0
  let G' : C(Config,ℝ) := ⟨G ∘ translate D,G.continuous.comp (continuous_translate _)⟩
  have hdep : DependsOn (F*G') (S∪T.image (timeLink D) : Finset LinkZ4) := by
    intro U V he
    simp only [ContinuousMap.mul_apply]
    rw [hF (fun e h=>he e (mem_union_left _ h)),
      translated_local_dep hG D (fun e h=>he e (mem_union_right _ h))]
  change (∫ U,(F*G') U ∂ν.toMeasure)=_
  rw [hν _ _ hdep,touchedMarks_union,touchedMarks_time,sum_powerset_disjoint hd]
  apply Finset.sum_congr rfl
  intro A hA
  rw [Finset.powerset_image,Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro B hB
    have hAB : Disjoint A (B.image (timeSite d)) := hd.mono
      (mem_powerset.mp hA) (Finset.image_mono (mem_powerset.mp hB))
    rw [card_union_of_disjoint hAB,card_image_of_injective _ (timeSite_injective d),pow_add]
    congr 1
    apply integral_congr_ae
    filter_upwards with U
    rw [show markProduct R β (A∪B.image (timeSite d)) U=
      markProduct R β A U*markProduct R β (B.image (timeSite d)) U by
      exact Finset.prod_union hAB,← markProduct_translate]
    change (F U*G (translate D U))*(markProduct R β A U*markProduct R β B (translate D U))=_
    ring
  · exact (Finset.image_injective.mpr (timeSite_injective d)).injOn

theorem local_temporalClustering (R : ℕ) {β : ℝ} (hβ : 0≤β) {μ ν : ProbabilityMeasure Config}
    (hν : LocalFormula hiddenLaw field R (β:=β) μ ν)
    (hμ : ∀ d,MeasurePreserving (translate d) μ.toMeasure μ.toMeasure)
    (hcl : TimeClustering μ (period R 0))
    {S T : Finset LinkZ4} (F G : C(Config,ℝ)) (hF : DependsOn F S) (hG : DependsOn G T) :
    Tendsto (fun n : ℕ=>connected ν F (fun U=>G (translate ((n:ℤ)*period R 0) U))) atTop (𝓝 0) := by
  let A0 := touchedMarks R S
  let B0 := touchedMarks R T
  let FA (A : Finset SiteZ4) : C(Config,ℝ) := F*⟨markProduct R β A,continuous_markProduct R hβ A⟩
  let GB (B : Finset SiteZ4) : C(Config,ℝ) := G*⟨markProduct R β B,continuous_markProduct R hβ B⟩
  have hterm (A B : Finset SiteZ4) :
      Tendsto (fun n : ℕ=>∫ U,FA A U*GB B (translate ((n:ℤ)*period R 0) U) ∂μ.toMeasure)
        atTop (𝓝 ((∫ U,FA A U ∂μ.toMeasure)*(∫ U,GB B U ∂μ.toMeasure))) := by
    have h := hcl (FA A) (GB B)
    unfold connected at h
    have he (n : ℕ) : (∫ U,GB B (translate ((n:ℤ)*period R 0) U) ∂μ.toMeasure)=
        ∫ U,GB B U ∂μ.toMeasure := by
      rw [← integral_map (hμ _).measurable.aemeasurable (GB B).continuous.aestronglyMeasurable,(hμ _).map_eq]
    simp_rw [he] at h
    have h' := h.add_const ((∫ U,FA A U ∂μ.toMeasure)*(∫ U,GB B U ∂μ.toMeasure))
    simpa only [sub_add_cancel,zero_add] using h'
  have hlim : Tendsto (fun n : ℕ=>∑ A∈A0.powerset,∑ B∈B0.powerset,
    ((1/2:ℝ)^A.card*(1/2:ℝ)^B.card)*
      hiddenMoment hiddenLaw field (A∪B.image (timeSite n))*
      ∫ U,FA A U*GB B (translate ((n:ℤ)*period R 0) U) ∂μ.toMeasure) atTop
    (𝓝 (∑ A∈A0.powerset,∑ B∈B0.powerset,
      ((1/2:ℝ)^A.card*(1/2:ℝ)^B.card)*
        (hiddenMoment hiddenLaw field A*hiddenMoment hiddenLaw field B)*
        ((∫ U,FA A U ∂μ.toMeasure)*(∫ U,GB B U ∂μ.toMeasure)))) :=
    tendsto_finset_sum _ (fun A _=>tendsto_finset_sum _ (fun B _=>
      (tendsto_const_nhds.mul (fieldMoment_join_tendsto A B)).mul (hterm A B)))
  have htarget : (∑ A∈A0.powerset,∑ B∈B0.powerset,
      ((1/2:ℝ)^A.card*(1/2:ℝ)^B.card)*(hiddenMoment hiddenLaw field A*hiddenMoment hiddenLaw field B)*
        ((∫ U,FA A U ∂μ.toMeasure)*(∫ U,GB B U ∂μ.toMeasure)))=
      (∫ U,F U ∂ν.toMeasure)*(∫ U,G U ∂ν.toMeasure) := by
    rw [hν S F hF,hν T G hG,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro A _
    apply Finset.sum_congr rfl
    intro B _
    simp only [FA,GB,ContinuousMap.mul_apply,ContinuousMap.coe_mk]
    ring
  rw [htarget] at hlim
  have hprod : Tendsto (fun n : ℕ=>∫ U,F U*G (translate ((n:ℤ)*period R 0) U) ∂ν.toMeasure)
      atTop (𝓝 ((∫ U,F U ∂ν.toMeasure)*(∫ U,G U ∂ν.toMeasure))) := by
    apply hlim.congr'
    filter_upwards [eventually_disjoint_time A0 B0] with n hn
    exact (local_join_formula R hβ hν F G hF hG n hn).symm
  unfold connected
  simp_rw [local_mean_translate R hβ hν hμ _ G hG]
  simpa using hprod.sub_const ((∫ U,F U ∂ν.toMeasure)*(∫ U,G U ∂ν.toMeasure))

end
end TruthMines.Results.YangMillsLocalBootstrapObstruction
