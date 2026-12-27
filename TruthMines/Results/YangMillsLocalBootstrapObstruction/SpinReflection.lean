/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMillsLocalBootstrapObstruction.HiddenField
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

@[expose] public section
namespace TruthMines.Results.YangMillsLocalBootstrapObstruction.Hidden

open MeasureTheory Finset Filter Matrix
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory
set_option maxRecDepth 4096
noncomputable section

def spinMoment (S : Finset SpinIndex) : ℝ := ∫ p,∏ a∈S,spinAt p a ∂hiddenLaw

theorem spinMoment_factor (S : Finset SpinIndex) (I : Finset LayerIndex) (hI : activeLayers S⊆I) :
    spinMoment S=∏ i∈I,monomialMean (layerRate i.2) (spinTimes S i) :=
  integral_spin_product S I hI

def reflectIndex (j : Fin 4) (k : ℤ) (a : SpinIndex) : SpinIndex :=
  (reflectBlock j k a.1,a.2)

def shiftIndex (d : ℤ) (a : SpinIndex) : SpinIndex := (timeSite d a.1,a.2)

theorem reflectIndex_injective (j : Fin 4) (k : ℤ) : Function.Injective (reflectIndex j k) := by
  apply Function.Involutive.injective
  intro a
  exact Prod.ext (reflectBlock_involutive j k a.1) rfl

def reflectLayer (j : Fin 4) (k : ℤ) (i : LayerIndex) : LayerIndex :=
  (fun d=>if d.succ=j then 2*k-1-i.1 d else i.1 d,i.2)

theorem reflectLayer_involutive (j : Fin 4) (k : ℤ) :
    Function.Involutive (reflectLayer j k) := by
  intro i
  apply Prod.ext
  · funext d
    by_cases h : d.succ=j <;> simp [reflectLayer,h] <;> omega
  · rfl

theorem reflectLayer_index (j : Fin 4) (k : ℤ) (a : SpinIndex) :
    layerIndex (reflectIndex j k a)=reflectLayer j k (layerIndex a) := by
  apply Prod.ext
  · funext d
    simp only [layerIndex,column,reflectIndex,reflectLayer,reflectBlock,Prod.fst,Function.update_apply]
    by_cases h : d.succ=j
    · simp [h]
    · simp [h]
  · rfl

theorem reflectIndex_time (j : Fin 4) (k : ℤ) (a : SpinIndex) :
    (reflectIndex j k a).1 0=if j=0 then timeReverse k (a.1 0) else a.1 0 := by
  by_cases h : j=0
  · subst j; simp [reflectIndex,reflectBlock,timeReverse]
  · simp [reflectIndex,reflectBlock,Function.update_of_ne (Ne.symm h),h]

theorem reflectLayer_zero (k : ℤ) (i : LayerIndex) : reflectLayer 0 k i=i := by
  apply Prod.ext
  · funext d
    simp [reflectLayer,Fin.succ_ne_zero]
  · rfl

theorem activeLayers_reflect (j : Fin 4) (k : ℤ) (S : Finset SpinIndex) :
    activeLayers (S.image (reflectIndex j k))=(activeLayers S).image (reflectLayer j k) := by
  simp only [activeLayers,Finset.image_image,Function.comp_def,reflectLayer_index]

theorem spinTimes_image_generic (S : Finset SpinIndex) (f : SpinIndex→SpinIndex)
    (g : LayerIndex→LayerIndex) (τ : ℤ→ℤ) (hg : Function.Injective g)
    (hidx : ∀ a,layerIndex (f a)=g (layerIndex a))
    (ht : ∀ a,(f a).1 0=τ (a.1 0)) (i : LayerIndex) :
    spinTimes (S.image f) (g i)=(spinTimes S i).image τ := by
  classical
  ext t
  simp only [spinTimes,Finset.image_image,Function.comp_def,mem_image,mem_filter]
  constructor
  · rintro ⟨a,⟨⟨b,hb,rfl⟩,hi⟩,rfl⟩
    exact ⟨b,⟨hb,hg (by simpa only [hidx] using hi)⟩,(ht b).symm⟩
  · rintro ⟨a,⟨ha,hi⟩,rfl⟩
    exact ⟨f a,⟨⟨a,ha,rfl⟩,by rw [hidx,hi]⟩,ht a⟩

theorem spinTimes_reflect (j : Fin 4) (k : ℤ) (S : Finset SpinIndex) (i : LayerIndex) :
    spinTimes (S.image (reflectIndex j k)) (reflectLayer j k i)=
      (spinTimes S i).image (if j=0 then timeReverse k else id) := by
  apply spinTimes_image_generic _ _ _ _ (reflectLayer_involutive j k).injective
    (reflectLayer_index j k)
  intro a
  rw [reflectIndex_time]
  split_ifs <;> rfl

theorem spinTimes_union (S T : Finset SpinIndex) (i : LayerIndex) :
    spinTimes (S∪T) i=spinTimes S i∪spinTimes T i := by simp [spinTimes,filter_union,Finset.image_union]

theorem spinMoment_reflect (j : Fin 4) (k : ℤ) (S : Finset SpinIndex) :
    spinMoment (S.image (reflectIndex j k))=spinMoment S := by
  rw [spinMoment_factor _ _ (Subset.rfl),spinMoment_factor S _ Subset.rfl,
    activeLayers_reflect,Finset.prod_image]
  · apply Finset.prod_congr rfl
    intro i _
    rw [spinTimes_reflect]
    by_cases h : j=0
    · rw [if_pos h]
      exact monomialMean_reverse _ (layerRate_nonneg _) (layerRate_lt_one _).le _ _
    · simp [h,reflectLayer]
  · exact (reflectLayer_involutive j k).injective.injOn

theorem spinTimes_nonnegside {k : ℤ} {S : Finset SpinIndex}
    (hS : ∀ a∈S,k≤a.1 0) (i : LayerIndex) :
    ∀ t∈spinTimes S i,k≤t := by
  intro t ht
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
  exact hS a (mem_filter.mp ha).1

theorem spinMoment_reflect_time (k : ℤ) (S T : Finset SpinIndex) (I : Finset LayerIndex)
    (hS : ∀ a∈S,k≤a.1 0) (hT : ∀ a∈T,k≤a.1 0)
    (hI : activeLayers S∪activeLayers T⊆I) :
    spinMoment (S.image (reflectIndex 0 k)∪T)=
      ∏ i∈I,(boundaryEvenFeature (layerRate i.2) k (spinTimes S i)*
          boundaryEvenFeature (layerRate i.2) k (spinTimes T i)+
        boundaryOddFeature (layerRate i.2) k (spinTimes S i)*
          boundaryOddFeature (layerRate i.2) k (spinTimes T i)) := by
  have hI' : activeLayers (S.image (reflectIndex 0 k)∪T)⊆I := by
    simpa [activeLayers,Finset.image_union,Finset.image_image,Function.comp_def,
      reflectLayer_index,reflectLayer_zero] using hI
  rw [spinMoment_factor _ I hI']
  apply Finset.prod_congr rfl
  intro i _
  rw [spinTimes_union,← reflectLayer_zero k i,spinTimes_reflect,reflectLayer_zero]
  simp only [if_true]
  exact chain_reflection_features _ (layerRate_nonneg _) (layerRate_lt_one _).le _ _ _
    (spinTimes_nonnegside hS _) (spinTimes_nonnegside hT _)

theorem spinMoment_mul_disjoint_layers (S T : Finset SpinIndex)
    (hd : Disjoint (activeLayers S) (activeLayers T)) :
    spinMoment (S∪T)=spinMoment S*spinMoment T := by
  rw [spinMoment_factor _ (activeLayers S∪activeLayers T) (by simp [activeLayers,Finset.image_union]),
    spinMoment_factor S _ Subset.rfl,spinMoment_factor T _ Subset.rfl,Finset.prod_union hd]
  rw [show (∏ i∈activeLayers S,monomialMean (layerRate i.2) (spinTimes (S∪T) i))=
      ∏ i∈activeLayers S,monomialMean (layerRate i.2) (spinTimes S i) by
      apply Finset.prod_congr rfl
      intro i hi
      rw [spinTimes_union,spinTimes_empty_of_notMem (fun h=>Finset.disjoint_left.mp hd hi h),Finset.union_empty]]
  rw [show (∏ i∈activeLayers T,monomialMean (layerRate i.2) (spinTimes (S∪T) i))=
      ∏ i∈activeLayers T,monomialMean (layerRate i.2) (spinTimes T i) by
      apply Finset.prod_congr rfl
      intro i hi
      rw [spinTimes_union,spinTimes_empty_of_notMem (fun h=>Finset.disjoint_left.mp hd h hi),Finset.empty_union]]

theorem spinMoment_reflect_spatial {j : Fin 4} (hj : j≠0) (k : ℤ)
    (S T : Finset SpinIndex) (hS : ∀ a∈S,k≤a.1 j) (hT : ∀ a∈T,k≤a.1 j) :
    spinMoment (S.image (reflectIndex j k)∪T)=spinMoment S*spinMoment T := by
  have hd : Disjoint (activeLayers (S.image (reflectIndex j k))) (activeLayers T) := by
    apply Finset.disjoint_left.mpr
    intro i hi ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨c,hc,he⟩ := Finset.mem_image.mp ht
    have hbc := congrFun (congrArg Prod.fst he) (j.pred hj)
    change c.1 (j.pred hj).succ=(reflectBlock j k b.1) (j.pred hj).succ at hbc
    rw [Fin.succ_pred] at hbc
    simp [reflectBlock] at hbc
    have :=hS b hb
    have :=hT c hc
    omega
  rw [spinMoment_mul_disjoint_layers _ _ hd,spinMoment_reflect]

private theorem posSemidef_outer {α : Type*} [Fintype α] (v : α→ℝ) :
    Matrix.PosSemidef (fun a b=>v a*v b : Matrix α α ℝ) := by
  have h : (fun a b=>v a*v b : Matrix α α ℝ)=Matrix.vecMulVec v (star v) := by
    ext a b
    simp [Matrix.vecMulVec]
  rw [h]
  exact Matrix.posSemidef_vecMulVec_self_star v

theorem posSemidef_entryProd {α ι : Type*} [Fintype α] (I : Finset ι) (M : ι→Matrix α α ℝ)
    (hM : ∀ i∈I,(M i).PosSemidef) :
    Matrix.PosSemidef (fun a b=>∏ i∈I,M i a b : Matrix α α ℝ) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa using posSemidef_outer (fun _ : α=>(1:ℝ))
  | insert i I hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hM i (mem_insert_self _ _)).hadamard
      (ih (fun j hj=>hM j (mem_insert_of_mem hj)))

theorem spinMoment_reflect_posSemidef {α : Type*} [Fintype α] (j : Fin 4) (k : ℤ)
    (S : α→Finset SpinIndex) (hS : ∀ a b,b∈S a→k≤b.1 j) :
    Matrix.PosSemidef (fun a b=>spinMoment ((S a).image (reflectIndex j k)∪S b) : Matrix α α ℝ) := by
  classical
  by_cases hj : j=0
  · subst j
    let I : Finset LayerIndex := Finset.univ.biUnion (fun a=>activeLayers (S a))
    have hI (a b : α) : activeLayers (S a)∪activeLayers (S b)⊆I := by
      intro i hi
      rcases Finset.mem_union.mp hi with ha | hb
      · exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,ha⟩
      · exact Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,hb⟩
    let M (i : LayerIndex) : Matrix α α ℝ := fun a b=>
      boundaryEvenFeature (layerRate i.2) k (spinTimes (S a) i)*
          boundaryEvenFeature (layerRate i.2) k (spinTimes (S b) i)+
        boundaryOddFeature (layerRate i.2) k (spinTimes (S a) i)*
          boundaryOddFeature (layerRate i.2) k (spinTimes (S b) i)
    have he : (fun a b=>spinMoment ((S a).image (reflectIndex 0 k)∪S b) : Matrix α α ℝ)=
        (fun a b=>∏ i∈I,M i a b) := by
      ext a b
      exact spinMoment_reflect_time k (S a) (S b) I (hS a) (hS b) (hI a b)
    rw [he]
    apply posSemidef_entryProd
    intro i _
    exact (posSemidef_outer (fun a=>boundaryEvenFeature (layerRate i.2) k (spinTimes (S a) i))).add
      (posSemidef_outer (fun a=>boundaryOddFeature (layerRate i.2) k (spinTimes (S a) i)))
  · have he : (fun a b=>spinMoment ((S a).image (reflectIndex j k)∪S b) : Matrix α α ℝ)=
        (fun a b=>spinMoment (S a)*spinMoment (S b)) := by
      ext a b
      exact spinMoment_reflect_spatial hj k _ _ (hS a) (hS b)
    rw [he]
    exact posSemidef_outer (fun a=>spinMoment (S a))

end
end TruthMines.Results.YangMillsLocalBootstrapObstruction.Hidden
