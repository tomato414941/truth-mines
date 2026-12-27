/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMillsLocalBootstrapObstruction.FieldReflection
public import TruthMines.Results.YangMillsLocalBootstrapObstruction.Halfspace
import Mathlib.Tactic

@[expose] public section
namespace TruthMines.Results.YangMillsLocalBootstrapObstruction

open MeasureTheory Finset Filter Set Matrix
open scoped ENNReal Topology BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
open Hidden
set_option maxRecDepth 4096
noncomputable section

def RealGaugeInvariant (F : Config→ℝ) : Prop := ∀ g U,F (gaugeTransformZ4 g U)=F U

def RealPositive (j : Fin 4) (k : ℤ) (F : C(Config,ℝ)) : Prop :=
  RealGaugeInvariant F ∧ ∃ S : Finset LinkZ4,(∀ e∈S,k≤e.1 j) ∧ DependsOn F S

def realForm (ν : ProbabilityMeasure Config) (j : Fin 4) (k : ℤ) (F G : C(Config,ℝ)) : ℝ :=
  ∫ U,F (blockReflection j k U)*G U ∂ν.toMeasure

theorem realForm_nonneg_of_complex (ν : ProbabilityMeasure Config) (j : Fin 4) (k : ℤ)
    (h : ∀ F : C(Config,ℂ),GaugeInvariant F→FinitePositiveSupport j k F→
      0≤(reflectedForm ν j k F).re) (F : C(Config,ℝ)) (hF : RealPositive j k F) :
    0≤realForm ν j k F F := by
  let Fc : C(Config,ℂ) := ⟨fun U=>(F U:ℂ),Complex.continuous_ofReal.comp F.continuous⟩
  have hg : GaugeInvariant Fc := fun g U=>congrArg Complex.ofReal (hF.1 g U)
  obtain ⟨S,hs,hd⟩ := hF.2
  have hs' : FinitePositiveSupport j k Fc := ⟨S,hs,fun U V huv=>congrArg Complex.ofReal (hd huv)⟩
  have hp := h Fc hg hs'
  simp only [reflectedForm,Fc,ContinuousMap.coe_mk,Complex.star_def,Complex.conj_ofReal,
    ← Complex.ofReal_mul,integral_complex_ofReal,Complex.ofReal_re] at hp
  exact hp

theorem realPositive_finsetSum {α : Type*} (A : Finset α) (j : Fin 4) (k : ℤ)
    (F : α→C(Config,ℝ)) (hF : ∀ a∈A,RealPositive j k (F a)) (c : α→ℝ) :
    RealPositive j k (∑ a∈A,c a • F a) := by
  classical
  choose S hs hd using fun a : A=> (hF a a.property).2
  let U := Finset.univ.biUnion S
  refine ⟨?_,U,?_,?_⟩
  · intro g V
    simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,hF]
    exact Finset.sum_congr rfl fun a ha=>by rw [(hF a ha).1 g V]
  · intro e he
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp he
    exact hs a e ha
  · intro V W hvw
    simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply]
    apply Finset.sum_congr rfl
    intro a ha
    rw [hd ⟨a,ha⟩ (fun e he=>hvw e (Finset.mem_biUnion.mpr ⟨⟨a,ha⟩,Finset.mem_univ _,he⟩))]

theorem realForm_gram {α : Type*} [Fintype α]
    (ν : ProbabilityMeasure Config) (j : Fin 4) (k : ℤ)
    (hν : MeasurePreserving (blockReflection j k) ν.toMeasure ν.toMeasure)
    (h : ∀ F : C(Config,ℝ),RealPositive j k F→0≤realForm ν j k F F)
    (F : α→C(Config,ℝ)) (hF : ∀ a,RealPositive j k (F a)) :
    Matrix.PosSemidef (fun a b=>realForm ν j k (F a) (F b) : Matrix α α ℝ) := by
  classical
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨?_,?_⟩
  · ext a b
    change star (realForm ν j k (F b) (F a))=realForm ν j k (F a) (F b)
    simp only [star_trivial,realForm]
    let Q := fun U=>F b (blockReflection j k U)*F a U
    have hc : Continuous Q := ((F b).continuous.comp (continuous_blockReflection j k)).mul (F a).continuous
    calc
      _ = ∫ U,Q (blockReflection j k U) ∂ν.toMeasure := by
        calc
          _ = ∫ U,Q U ∂ν.toMeasure.map (blockReflection j k) := by rw [hν.map_eq]
          _ = _ := integral_map hν.measurable.aemeasurable hc.aestronglyMeasurable
      _ = _ := integral_congr_ae (Eventually.of_forall fun U=>by
        change F b (blockReflection j k (blockReflection j k U))*F a (blockReflection j k U)=_
        rw [blockReflection_involutive j k U,mul_comm])
  · intro x
    have hp := h (∑ a,x a • F a) (realPositive_finsetSum _ j k F (fun a _=>hF a) x)
    unfold realForm at hp
    simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum] at hp
    have hI (a b : α) : Integrable (fun U=>(x a*F a (blockReflection j k U))*(x b*F b U)) ν.toMeasure :=
      ((continuous_const.mul ((F a).continuous.comp (continuous_blockReflection j k))).mul
        (continuous_const.mul (F b).continuous)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [show (fun U=>∑ b : α,∑ a : α,(x a*F a (blockReflection j k U))*(x b*F b U))=
      (fun U=>∑ a : α,∑ b : α,(x a*F a (blockReflection j k U))*(x b*F b U)) by
      funext U; exact Finset.sum_comm,
      integral_finsetSum _ (fun a _=>integrable_finsetSum _ (fun b _=>hI a b))] at hp
    simp_rw [integral_finsetSum _ (fun b _=>hI _ b)] at hp
    have he (a b : α) : (∫ U,(x a*F a (blockReflection j k U))*(x b*F b U) ∂ν.toMeasure)=
      x a*(realForm ν j k (F a) (F b))*x b := by
      rw [show (fun U=>(x a*F a (blockReflection j k U))*(x b*F b U))=
        (fun U=>(x a*x b)*(F a (blockReflection j k U)*F b U)) by funext U;ring,
        integral_const_mul,realForm]
      ring
    simp_rw [he] at hp
    simp only [dotProduct,mulVec,star_trivial,Finset.mul_sum,mul_assoc]
    simpa [mul_assoc] using hp

def symmetricMarks (j : Fin 4) (k : ℤ) (T : Finset SiteZ4) : Finset SiteZ4 :=
  T∪T.image (reflectBlock j k)

theorem symmetricMarks_survives (j : Fin 4) (k : ℤ) (T : Finset SiteZ4) :
    (symmetricMarks j k T).image (reflectBlock j k)=symmetricMarks j k T := by
  simp [symmetricMarks,Finset.image_union,Finset.image_image,Function.comp_def,
    reflectBlock_involutive j k,Finset.union_comm]

theorem symmetricMarks_cofinal (j : Fin 4) (k : ℤ) :
    Tendsto (symmetricMarks j k) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun S=>⟨S,fun T hT=>?_⟩
  exact hT.trans Finset.subset_union_left

theorem symmetricMarks_split (j : Fin 4) (k : ℤ) (T : Finset SiteZ4)
    (hT : T.image (reflectBlock j k)=T) :
    let S := T.filter (fun z=>k≤z j)
    T=S.image (reflectBlock j k)∪S := by
  classical
  let S := T.filter (fun z=>k≤z j)
  change T=S.image (reflectBlock j k)∪S
  ext z
  constructor
  · intro hz
    by_cases h : k≤z j
    · exact Finset.mem_union_right _ (mem_filter.mpr ⟨hz,h⟩)
    · apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨reflectBlock j k z,mem_filter.mpr ⟨?_,?_⟩,reflectBlock_involutive j k z⟩
      · rw [← hT]; exact mem_image.mpr ⟨z,hz,rfl⟩
      · simp [reflectBlock]; omega
  · intro hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
      rw [← hT]
      exact Finset.mem_image.mpr ⟨w,(mem_filter.mp hw).1,rfl⟩
    · exact (mem_filter.mp hz).1

theorem markProduct_reflect (R : ℕ) (β : ℝ) (j : Fin 4) (k : ℤ) (S : Finset SiteZ4) (U : Config) :
    markProduct R β S (blockReflection j ((period R j:ℤ)*k) U)=
      markProduct R β (S.image (reflectBlock j k)) U := by
  unfold markProduct
  rw [Finset.prod_image (reflectBlock_involutive j k).injective.injOn]
  exact Finset.prod_congr rfl fun z _=>markedTilt_reflect R β j k z U

theorem density_reflect (R : ℕ) (β : ℝ) (j : Fin 4) (k : ℤ) (T : Finset SiteZ4) (U : Config) :
    density hiddenLaw field R β T (blockReflection j ((period R j:ℤ)*k) U)=
      density hiddenLaw field R β (T.image (reflectBlock j k)) U := by
  classical
  unfold density
  rw [Finset.powerset_image,Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro A _
    rw [Finset.card_image_of_injective _ (reflectBlock_involutive j k).injective,
      field_reflectMoment,markProduct_reflect]
  · intro A _ B _ he
    exact (Finset.image_injective (reflectBlock_involutive j k).injective) he

theorem density_gauge (R : ℕ) (β : ℝ) (T : Finset SiteZ4) (g : SiteZ4→SUN 2) (U : Config) :
    density hiddenLaw field R β T (gaugeTransformZ4 g U)=density hiddenLaw field R β T U := by
  unfold density markProduct
  simp_rw [gauge_markedTilt]

theorem perturbation_preserving (R : ℕ) {β : ℝ} (hβ : 0≤β) (μ : ProbabilityMeasure Config)
    (hμ : IsSingleSiteGibbs (sunHaar 2) (linkEnergy β) μ.toMeasure) (T : Finset SiteZ4)
    (θ : Config→Config) (ht : Continuous θ) (hθ : MeasurePreserving θ μ.toMeasure μ.toMeasure)
    (hd : ∀ U,density hiddenLaw field R β T (θ U)=density hiddenLaw field R β T U) :
    MeasurePreserving θ (perturbedFiniteLaw hiddenLaw field field_measurable field_bound R hβ μ hμ T).toMeasure
      (perturbedFiniteLaw hiddenLaw field field_measurable field_bound R hβ μ hμ T).toMeasure := by
  let ν := perturbedFiniteLaw hiddenLaw field field_measurable field_bound R hβ μ hμ T
  refine ⟨ht.measurable,ext_of_forall_integral_eq_of_IsFiniteMeasure (fun F=>?_ )⟩
  rw [integral_map ht.aemeasurable F.continuous.aestronglyMeasurable]
  let D := density hiddenLaw field R β T
  change (∫ U,F (θ U) ∂μ.toMeasure.withDensity (ENNReal.ofReal ∘ D))=
      ∫ U,F U ∂μ.toMeasure.withDensity (ENNReal.ofReal ∘ D)
  have hD := continuous_density hiddenLaw field R hβ T
  rw [integral_withDensity_eq_integral_toReal_smul
    (ENNReal.measurable_ofReal.comp hD.measurable) (ae_of_all _ fun _=>ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul
    (ENNReal.measurable_ofReal.comp hD.measurable) (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  simp only [D,Function.comp_def,ENNReal.toReal_ofReal,density_nonneg hiddenLaw field field_measurable field_bound R hβ T,smul_eq_mul]
  let Q := fun U=>density hiddenLaw field R β T U*F U
  have hQ : Continuous Q := hD.mul F.continuous
  change (∫ U,density hiddenLaw field R β T U*F (θ U) ∂μ.toMeasure)=∫ U,Q U ∂μ.toMeasure
  calc
    _ = ∫ U,Q (θ U) ∂μ.toMeasure := integral_congr_ae (Eventually.of_forall fun U=>by simp [Q,hd U])
    _ = _ := by rw [← integral_map ht.aemeasurable hQ.aestronglyMeasurable,hθ.map_eq]

theorem density_symmetric_expansion (R : ℕ) (β : ℝ) (j : Fin 4) (k : ℤ)
    (S : Finset SiteZ4) (hS : ∀ z∈S,k≤z j) (U : Config) :
    density hiddenLaw field R β (S.image (reflectBlock j k)∪S) U=
      ∑ A∈S.powerset,∑ B∈S.powerset,
        hiddenMoment hiddenLaw field (A.image (reflectBlock j k)∪B)*
        (((1/2:ℝ)^A.card*markProduct R β A (blockReflection j ((period R j:ℤ)*k) U))*
          ((1/2:ℝ)^B.card*markProduct R β B U)) := by
  classical
  unfold density
  rw [sum_powerset_disjoint (reflected_half_disjoint j k hS hS),Finset.powerset_image,Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro A hA
    apply Finset.sum_congr rfl
    intro B hB
    have hd := reflected_half_disjoint j k
      (fun z hz=>hS z (mem_powerset.mp hA hz)) (fun z hz=>hS z (mem_powerset.mp hB hz))
    rw [Finset.card_union_of_disjoint hd,Finset.card_image_of_injective _ (reflectBlock_involutive j k).injective,
      pow_add,show markProduct R β (A.image (reflectBlock j k)∪B) U=
      markProduct R β (A.image (reflectBlock j k)) U*markProduct R β B U from Finset.prod_union hd,
      ← markProduct_reflect]
    ring
  · exact (Finset.image_injective (reflectBlock_involutive j k).injective).injOn

theorem markProduct_realPositive (R : ℕ) {β : ℝ} (hβ : 0≤β) (j : Fin 4) (k : ℤ)
    (A : Finset SiteZ4) (hA : ∀ z∈A,k≤z j) :
    RealPositive j ((period R j:ℤ)*k) ⟨markProduct R β A,continuous_markProduct R hβ A⟩ := by
  refine ⟨?_,markSupport R A,?_,markProduct_dependsOn R hβ A⟩
  · intro g U
    change markProduct R β A (gaugeTransformZ4 g U)=_
    simp [markProduct,gauge_markedTilt]
  · intro e he
    obtain ⟨z,hz,he⟩ := Finset.mem_biUnion.mp he
    exact nearLinks_positive R j k z (hA z hz) he

theorem RealPositive.mul {j : Fin 4} {k : ℤ} {F G : C(Config,ℝ)}
    (hF : RealPositive j k F) (hG : RealPositive j k G) : RealPositive j k (F*G) := by
  obtain ⟨S,hs,hd⟩ := hF.2
  obtain ⟨T,ht,he⟩ := hG.2
  refine ⟨fun g U=>by simp [hF.1 g U,hG.1 g U],S∪T,?_,?_⟩
  · intro e he'
    rcases mem_union.mp he' with h | h
    · exact hs e h
    · exact ht e h
  · intro U V hUV
    simp only [ContinuousMap.mul_apply]
    rw [hd (fun e h=>hUV e (mem_union_left _ h)),he (fun e h=>hUV e (mem_union_right _ h))]

theorem RealPositive.smul {j : Fin 4} {k : ℤ} {F : C(Config,ℝ)} (hF : RealPositive j k F)
    (c : ℝ) : RealPositive j k (c • F) := by
  obtain ⟨S,hs,hd⟩ := hF.2
  exact ⟨fun g U=>by simp [hF.1 g U],S,hs,fun U V hUV=>by simp [hd hUV]⟩

theorem perturbed_real_nonneg (R : ℕ) {β : ℝ} (hβ : 0≤β) (μ : ProbabilityMeasure Config)
    (hμ : IsSingleSiteGibbs (sunHaar 2) (linkEnergy β) μ.toMeasure)
    (j : Fin 4) (k : ℤ) (S : Finset SiteZ4) (hS : ∀ z∈S,k≤z j)
    (hθ : MeasurePreserving (blockReflection j ((period R j:ℤ)*k)) μ.toMeasure μ.toMeasure)
    (hbase : ∀ F : C(Config,ℝ),RealPositive j ((period R j:ℤ)*k) F→
      0≤realForm μ j ((period R j:ℤ)*k) F F)
    (F : C(Config,ℝ)) (hF : RealPositive j ((period R j:ℤ)*k) F) :
    0≤realForm (perturbedFiniteLaw hiddenLaw field field_measurable field_bound R hβ μ hμ
        (S.image (reflectBlock j k)∪S)) j ((period R j:ℤ)*k) F F := by
  classical
  let I := S.powerset
  let q := (period R j:ℤ)*k
  let G (A : I) : C(Config,ℝ) :=
    ((1/2:ℝ)^A.val.card) • (F*⟨markProduct R β A,continuous_markProduct R hβ A⟩)
  have hG (A : I) : RealPositive j q (G A) :=
    (hF.mul (markProduct_realPositive R hβ j k A (fun z hz=>hS z (mem_powerset.mp A.property hz)))).smul _
  let M : Matrix I I ℝ := fun a b=>realForm μ j q (G a) (G b)
  let N : Matrix I I ℝ := fun a b=>hiddenMoment hiddenLaw field ((a.val.image (reflectBlock j k))∪b.val)
  have hM : M.PosSemidef := realForm_gram μ j q hθ hbase G hG
  have hN : N.PosSemidef :=
    field_reflect_posSemidef j k (fun a : I=>a.val)
      (fun a z hz=>hS z (mem_powerset.mp a.property hz))
  have hMN := (hN.hadamard hM).dotProduct_mulVec_nonneg (fun _=>(1:ℝ))
  simp only [dotProduct,mulVec,star_trivial,one_mul,mul_one,hadamard_apply,N,M] at hMN
  change 0≤∫ U,F (blockReflection j q U)*F U ∂μ.toMeasure.withDensity
    (ENNReal.ofReal ∘ density hiddenLaw field R β (S.image (reflectBlock j k)∪S))
  rw [integral_withDensity_eq_integral_toReal_smul
    (ENNReal.measurable_ofReal.comp (continuous_density hiddenLaw field R hβ _).measurable)
    (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  simp only [Function.comp_def,ENNReal.toReal_ofReal,
    density_nonneg hiddenLaw field field_measurable field_bound R hβ _,smul_eq_mul]
  simp_rw [density_symmetric_expansion R β j k S hS,Finset.sum_mul]
  have hI (A B : Finset SiteZ4) : Integrable (fun U=>
      hiddenMoment hiddenLaw field (A.image (reflectBlock j k)∪B)*
        (((1/2:ℝ)^A.card*markProduct R β A (blockReflection j q U))*
          ((1/2:ℝ)^B.card*markProduct R β B U))*(F (blockReflection j q U)*F U)) μ.toMeasure :=
    ((continuous_const.mul ((continuous_const.mul ((continuous_markProduct R hβ A).comp
      (continuous_blockReflection j q))).mul (continuous_const.mul (continuous_markProduct R hβ B)))).mul
      ((F.continuous.comp (continuous_blockReflection j q)).mul F.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ (fun A _=>integrable_finsetSum _ (fun B _=>hI A B))]
  simp_rw [integral_finsetSum _ (fun B _=>hI _ B)]
  let K (A B : Finset SiteZ4) := hiddenMoment hiddenLaw field (A.image (reflectBlock j k)∪B)*
    ∫ U,((1/2:ℝ)^A.card*(F (blockReflection j q U)*markProduct R β A (blockReflection j q U)))*
      ((1/2:ℝ)^B.card*(F U*markProduct R β B U)) ∂μ.toMeasure
  change 0≤∑ a : I,∑ b : I,K a b at hMN
  have he : (∑ a : I,∑ b : I,K a b)=∑ A∈I,∑ B∈I,K A B := by
    calc
      _ = ∑ a : I,∑ B∈I,K a B := Finset.sum_congr rfl fun a _=>Finset.sum_coe_sort I (K a)
      _ = _ := Finset.sum_coe_sort I (fun A=>∑ B∈I,K A B)
  rw [he] at hMN
  convert hMN using 1
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro B _
  unfold K
  rw [show (fun U=> hiddenMoment hiddenLaw field (A.image (reflectBlock j k)∪B)*
        (((1/2:ℝ)^A.card*markProduct R β A (blockReflection j q U))*
          ((1/2:ℝ)^B.card*markProduct R β B U))*(F (blockReflection j q U)*F U))=
      (fun U=>hiddenMoment hiddenLaw field (A.image (reflectBlock j k)∪B)*
        (((1/2:ℝ)^A.card*(F (blockReflection j q U)*markProduct R β A (blockReflection j q U)))*
          ((1/2:ℝ)^B.card*(F U*markProduct R β B U)))) by funext U;ring,integral_const_mul]

theorem reflectedForm_re_split (ν : ProbabilityMeasure Config) (j : Fin 4) (k : ℤ) (F : C(Config,ℂ)) :
    (reflectedForm ν j k F).re=
      realForm ν j k ⟨fun U=>(F U).re,Complex.continuous_re.comp F.continuous⟩
        ⟨fun U=>(F U).re,Complex.continuous_re.comp F.continuous⟩+
      realForm ν j k ⟨fun U=>(F U).im,Complex.continuous_im.comp F.continuous⟩
        ⟨fun U=>(F U).im,Complex.continuous_im.comp F.continuous⟩ := by
  unfold reflectedForm realForm
  have hi : Integrable (fun U=>star (F (blockReflection j k U))*F U) ν.toMeasure :=
    (((F.continuous.comp (continuous_blockReflection j k)).star.mul F.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hr : (∫ U,(star (F (blockReflection j k U))*F U).re ∂ν.toMeasure)=
      (∫ U,star (F (blockReflection j k U))*F U ∂ν.toMeasure).re := integral_re hi
  rw [← hr]
  simp only [Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,
    neg_mul,sub_neg_eq_add,ContinuousMap.coe_mk]
  exact integral_add
    (((Complex.continuous_re.comp F.continuous).comp (continuous_blockReflection j k)).mul
      (Complex.continuous_re.comp F.continuous) |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (((Complex.continuous_im.comp F.continuous).comp (continuous_blockReflection j k)).mul
      (Complex.continuous_im.comp F.continuous) |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem perturbed_complex_nonneg (R : ℕ) {β : ℝ} (hβ : 0≤β) (μ : ProbabilityMeasure Config)
    (hμ : IsSingleSiteGibbs (sunHaar 2) (linkEnergy β) μ.toMeasure)
    (j : Fin 4) (k : ℤ) (S : Finset SiteZ4) (hS : ∀ z∈S,k≤z j)
    (hθ : MeasurePreserving (blockReflection j ((period R j:ℤ)*k)) μ.toMeasure μ.toMeasure)
    (hbase : ∀ F : C(Config,ℂ),GaugeInvariant F→FinitePositiveSupport j ((period R j:ℤ)*k) F→
      0≤(reflectedForm μ j ((period R j:ℤ)*k) F).re)
    (F : C(Config,ℂ)) (hFg : GaugeInvariant F) (hFs : FinitePositiveSupport j ((period R j:ℤ)*k) F) :
    0≤(reflectedForm (perturbedFiniteLaw hiddenLaw field field_measurable field_bound R hβ μ hμ
      (S.image (reflectBlock j k)∪S)) j ((period R j:ℤ)*k) F).re := by
  obtain ⟨T,hT,hd⟩ := hFs
  rw [reflectedForm_re_split]
  apply add_nonneg
  · exact perturbed_real_nonneg R hβ μ hμ j k S hS hθ
      (realForm_nonneg_of_complex μ _ _ hbase) _
      ⟨fun g U=>congrArg Complex.re (hFg g U),T,hT,fun U V hUV=>congrArg Complex.re (hd hUV)⟩
  · exact perturbed_real_nonneg R hβ μ hμ j k S hS hθ
      (realForm_nonneg_of_complex μ _ _ hbase) _
      ⟨fun g U=>congrArg Complex.im (hFg g U),T,hT,fun U V hUV=>congrArg Complex.im (hd hUV)⟩

end
end TruthMines.Results.YangMillsLocalBootstrapObstruction
