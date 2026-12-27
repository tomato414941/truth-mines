/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMillsLocalBootstrapObstruction.InfiniteMarks
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Tactic

@[expose] public section
namespace TruthMines.Results.YangMillsLocalBootstrapObstruction

open MeasureTheory Set Finset Filter
open scoped ENNReal Topology BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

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

def markProduct (R : ℕ) (β : ℝ) (T : Finset SiteZ4) (U : Config) : ℝ :=
  ∏ z ∈ T,markedTilt R β z U

def markSupport (R : ℕ) (T : Finset SiteZ4) : Finset LinkZ4 :=
  T.biUnion (fun z=>nearLinks (mark R z))

theorem continuous_markProduct (R : ℕ) {β : ℝ} (hβ : 0≤β) (T : Finset SiteZ4) :
    Continuous (markProduct R β T) :=
  continuous_finsetProd _ (fun z _ => continuous_markedTilt R hβ z)

theorem markProduct_dependsOn (R : ℕ) {β : ℝ} (hβ : 0≤β) (T : Finset SiteZ4) :
    DependsOn (markProduct R β T) (markSupport R T) := by
  intro U V hUV
  unfold markProduct
  apply Finset.prod_congr rfl
  intro z hz
  exact markedTilt_dependsOn R hβ z (fun e he=>hUV e (mem_biUnion.mpr ⟨z,hz,he⟩))

theorem markProduct_update_outside (R : ℕ) {β : ℝ} (hβ : 0≤β)
    (T : Finset SiteZ4) {z : SiteZ4} (hz : z∉T) (U : Config) (a : SUN 2) :
    markProduct R β T (Function.update U (mark R z) a)=markProduct R β T U := by
  unfold markProduct
  exact Finset.prod_congr rfl fun w hw=>markedTilt_update_other R hβ w z
    (fun h=>hz (h ▸ hw)) U a

theorem markProduct_erase_mul {R : ℕ} {β : ℝ} {T : Finset SiteZ4}
    {z : SiteZ4} (hz : z∈T) (U : Config) :
    markProduct R β T U=markedTilt R β z U*markProduct R β (T.erase z) U := by
  unfold markProduct
  exact (Finset.mul_prod_erase _ _ hz).symm

theorem integral_unused_mark (R : ℕ) {β : ℝ} (hβ : 0≤β)
    (μ : ProbabilityMeasure Config)
    (hμ : IsSingleSiteGibbs (sunHaar 2) (linkEnergy β) μ.toMeasure)
    (F : C(Config,ℝ)) {S : Finset LinkZ4} (hF : DependsOn F S)
    {T : Finset SiteZ4} {z : SiteZ4} (hz : z∈T) (hS : mark R z∉S) :
    ∫ U,F U*markProduct R β T U ∂μ.toMeasure=0 := by
  have hmul : Continuous (fun U=>F U*markProduct R β T U) :=
    F.continuous.mul (continuous_markProduct R hβ T)
  have hdep : DependsOn (fun U=>F U*markProduct R β T U) (S∪markSupport R T : Finset LinkZ4) := by
    intro U V hUV
    change F U*markProduct R β T U=F V*markProduct R β T V
    rw [hF (fun e he=>hUV e (Finset.mem_union_left _ he)),
      markProduct_dependsOn R hβ T (fun e he=>hUV e (Finset.mem_union_right _ he))]
  have hEq := hμ (mark R z) _ hmul ⟨_,hdep⟩
  change (∫ U,siteAverage (sunHaar 2) (linkEnergy β) (mark R z) (fun U=>F U*markProduct R β T U) U ∂μ.toMeasure) = (∫ U,F U*markProduct R β T U ∂μ.toMeasure) at hEq
  rw [← hEq]
  have he : (fun U=>F U*markProduct R β T U)=
      fun U=>markedTilt R β z U*(F U*markProduct R β (T.erase z) U) := by
    funext U
    rw [markProduct_erase_mul hz]
    ring
  rw [he]
  have hfac (U : Config) (a : SUN 2) :
      F (Function.update U (mark R z) a)*markProduct R β (T.erase z)
          (Function.update U (mark R z) a)=
      F U*markProduct R β (T.erase z) U := by
    have hF' : F (Function.update U (mark R z) a)=F U := by
      apply hF
      intro e he
      have hne : e≠mark R z := fun h=>hS (h ▸ (Finset.mem_coe.mp he))
      exact Function.update_of_ne hne _ _
    rw [hF',markProduct_update_outside R hβ _ (Finset.notMem_erase z T)]
  simp_rw [siteAverage_mul_of_update_eq (sunHaar 2) (linkEnergy β) (mark R z) (markedTilt R β z) (G:=fun U=>F U*markProduct R β (T.erase z) U) hfac,markedTilt_centered R hβ,zero_mul,integral_zero]

section HiddenInput

variable {Ω : Type*} [MeasurableSpace Ω]
variable (P : Measure Ω) [IsProbabilityMeasure P]
variable (ξ : Ω → SiteZ4 → ℝ)
variable (hξ : ∀ z, Measurable (fun a => ξ a z))
variable (hbound : ∀ a z, |ξ a z|≤1)

def hiddenMoment (T : Finset SiteZ4) : ℝ := ∫ a,∏ z∈T,ξ a z ∂P

include hξ hbound in
theorem integrable_hiddenProduct (T : Finset SiteZ4) :
    Integrable (fun a=>∏ z∈T,ξ a z) P := by
  apply Integrable.of_bound (Finset.measurable_prod _ (fun z _=>hξ z)).aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  intro a
  rw [Real.norm_eq_abs,Finset.abs_prod]
  calc
    _≤∏ _z∈T,(1:ℝ) := Finset.prod_le_prod₀ (fun _ _=>abs_nonneg _) (fun z _=>hbound a z)
    _=1 := by simp

@[simp] theorem hiddenMoment_empty : hiddenMoment P ξ ∅=1 := by
  simp [hiddenMoment]

theorem hiddenMoment_singleton (z : SiteZ4) :
    hiddenMoment P ξ {z}=∫ a,ξ a z ∂P := by simp [hiddenMoment]

def density (R : ℕ) (β : ℝ) (T : Finset SiteZ4) (U : Config) : ℝ :=
  ∑ A∈T.powerset, (1/2:ℝ)^A.card*hiddenMoment P ξ A*markProduct R β A U

theorem continuous_density (R : ℕ) {β : ℝ} (hβ : 0≤β) (T : Finset SiteZ4) :
    Continuous (density P ξ R β T) :=
  continuous_finsetSum _ fun A _=>continuous_const.mul (continuous_markProduct R hβ A)

include hξ hbound in
theorem density_integral_product (R : ℕ) (β : ℝ) (T : Finset SiteZ4) (U : Config) :
    density P ξ R β T U=∫ a,∏ z∈T,(1+(1/2:ℝ)*ξ a z*markedTilt R β z U) ∂P := by
  classical
  have he (a : Ω) :
      (∏ z∈T,(1+(1/2:ℝ)*ξ a z*markedTilt R β z U))=
        ∑ A∈T.powerset, ((1/2:ℝ)^A.card*markProduct R β A U)*(∏ z∈A,ξ a z) := by
    rw [Finset.prod_one_add]
    apply Finset.sum_congr rfl
    intro A _
    unfold markProduct
    rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const]
    ring
  simp_rw [he]
  rw [integral_finset_sum _ (fun A _=> (integrable_hiddenProduct P ξ hξ hbound A).const_mul _)]
  simp_rw [integral_const_mul]
  unfold density hiddenMoment
  apply Finset.sum_congr rfl
  intro A _
  ring

include hξ hbound in
theorem density_nonneg (R : ℕ) {β : ℝ} (hβ : 0≤β) (T : Finset SiteZ4) (U : Config) :
    0≤density P ξ R β T U := by
  rw [density_integral_product P ξ hξ hbound]
  apply integral_nonneg
  intro a
  apply Finset.prod_nonneg
  intro z _
  have h := mul_le_mul (hbound a z) (abs_markedTilt_le_one R hβ z U) (abs_nonneg _) (by norm_num)
  have h' : |ξ a z*markedTilt R β z U|≤1 := by simpa [abs_mul] using h
  nlinarith [(abs_le.mp h').1]

theorem integral_density_mul (R : ℕ) {β : ℝ} (hβ : 0≤β)
    (μ : ProbabilityMeasure Config) (T : Finset SiteZ4) (F : C(Config,ℝ)) :
    ∫ U,density P ξ R β T U*F U ∂μ.toMeasure=
      ∑ A∈T.powerset, (1/2:ℝ)^A.card*hiddenMoment P ξ A*
        (∫ U,F U*markProduct R β A U ∂μ.toMeasure) := by
  unfold density
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (f:=fun A U=> (1/2:ℝ)^A.card*hiddenMoment P ξ A*markProduct R β A U*F U)
    (fun A _ => ((continuous_const.mul
    (continuous_markProduct R hβ A)).mul F.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  apply Finset.sum_congr rfl
  intro A _
  rw [show (fun U=> (1/2:ℝ)^A.card*hiddenMoment P ξ A*markProduct R β A U*F U)=
      (fun U=>((1/2:ℝ)^A.card*hiddenMoment P ξ A)*(F U*markProduct R β A U)) by
        funext U; ring,integral_const_mul]

theorem integral_density_one (R : ℕ) {β : ℝ} (hβ : 0≤β)
    (μ : ProbabilityMeasure Config)
    (hμ : IsSingleSiteGibbs (sunHaar 2) (linkEnergy β) μ.toMeasure)
    (T : Finset SiteZ4) : ∫ U,density P ξ R β T U ∂μ.toMeasure=1 := by
  let F : C(Config,ℝ) := 1
  have hF : DependsOn F (∅ : Finset LinkZ4) := fun _ _ _=>rfl
  have h := integral_density_mul P ξ R hβ μ T F
  simp only [F,ContinuousMap.one_apply,mul_one,one_mul] at h
  rw [h,Finset.sum_eq_single ∅]
  · simp [markProduct]
  · intro A _ hA
    obtain ⟨z,hz⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    have hz' : mark R z∉(∅:Finset LinkZ4) := by simp
    have he := integral_unused_mark R hβ μ hμ F hF hz hz'
    simp only [F,ContinuousMap.one_apply,one_mul] at he
    rw [he,mul_zero]
  · simp

include hξ hbound in
def perturbedFiniteLaw (R : ℕ) {β : ℝ} (hβ : 0≤β)
    (μ : ProbabilityMeasure Config)
    (hμ : IsSingleSiteGibbs (sunHaar 2) (linkEnergy β) μ.toMeasure)
    (T : Finset SiteZ4) : ProbabilityMeasure Config :=
  ⟨μ.toMeasure.withDensity (fun U=>ENNReal.ofReal (density P ξ R β T U)),
    by
      have hi := (continuous_density P ξ R hβ T).integrable_of_hasCompactSupport
        (μ:=μ.toMeasure) (HasCompactSupport.of_compactSpace _)
      have hp := density_nonneg P ξ hξ hbound R hβ T
      rw [isProbabilityMeasure_iff_real,Measure.real,withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ,← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hp),
        ENNReal.toReal_ofReal (integral_nonneg hp),integral_density_one P ξ R hβ μ hμ T]⟩

theorem integral_perturbedFiniteLaw (R : ℕ) {β : ℝ} (hβ : 0≤β)
    (μ : ProbabilityMeasure Config)
    (hμ : IsSingleSiteGibbs (sunHaar 2) (linkEnergy β) μ.toMeasure)
    (T : Finset SiteZ4) (F : C(Config,ℝ)) :
    ∫ U,F U ∂(perturbedFiniteLaw P ξ hξ hbound R hβ μ hμ T).toMeasure=
      ∑ A∈T.powerset, (1/2:ℝ)^A.card*hiddenMoment P ξ A*
        (∫ U,F U*markProduct R β A U ∂μ.toMeasure) := by
  change ∫ U,F U ∂μ.toMeasure.withDensity (ENNReal.ofReal ∘ density P ξ R β T)=_
  rw [integral_withDensity_eq_integral_toReal_smul
    (ENNReal.measurable_ofReal.comp (continuous_density P ξ R hβ T).measurable)
    (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
  simp only [Function.comp_def,ENNReal.toReal_ofReal,density_nonneg P ξ hξ hbound R hβ T,smul_eq_mul]
  exact integral_density_mul P ξ R hβ μ T F

def touchedMarks (R : ℕ) (S : Finset LinkZ4) : Finset SiteZ4 :=
  S.preimage (mark R) (mark_injective R).injOn

@[simp] theorem mem_touchedMarks (R : ℕ) (S : Finset LinkZ4) (z : SiteZ4) :
    z∈touchedMarks R S ↔ mark R z∈S := Finset.mem_preimage

theorem touchedMarks_union (R : ℕ) (S T : Finset LinkZ4) :
    touchedMarks R (S∪T)=touchedMarks R S∪touchedMarks R T := by ext z; simp

theorem stabilized_local_formula (R : ℕ) {β : ℝ} (hβ : 0≤β)
    (μ : ProbabilityMeasure Config)
    (hμ : IsSingleSiteGibbs (sunHaar 2) (linkEnergy β) μ.toMeasure)
    {S : Finset LinkZ4} {T : Finset SiteZ4} (hT : touchedMarks R S⊆T)
    (F : C(Config,ℝ)) (hF : DependsOn F S) :
    ∫ U,F U ∂(perturbedFiniteLaw P ξ hξ hbound R hβ μ hμ T).toMeasure=
      ∑ A∈(touchedMarks R S).powerset, (1/2:ℝ)^A.card*hiddenMoment P ξ A*
        (∫ U,F U*markProduct R β A U ∂μ.toMeasure) := by
  rw [integral_perturbedFiniteLaw P ξ hξ hbound]
  symm
  apply Finset.sum_subset (Finset.powerset_mono.mpr hT)
  intro A _ hA
  have hsub : ¬ A⊆touchedMarks R S := fun h=>hA (mem_powerset.mpr h)
  obtain ⟨z,hz,hn⟩ := Finset.not_subset.mp hsub
  rw [mem_touchedMarks] at hn
  rw [integral_unused_mark R hβ μ hμ F hF hz hn,mul_zero]

end HiddenInput

end
end TruthMines.Results.YangMillsLocalBootstrapObstruction
