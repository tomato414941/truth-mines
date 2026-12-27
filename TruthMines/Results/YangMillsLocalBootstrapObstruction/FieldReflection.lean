/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMillsLocalBootstrapObstruction.SpinReflection
public import TruthMines.Results.YangMillsLocalBootstrapObstruction.HiddenDecay
import Mathlib.Tactic

@[expose] public section
namespace TruthMines.Results.YangMillsLocalBootstrapObstruction.Hidden

open MeasureTheory Finset Filter Matrix
open scoped BigOperators Topology
open TruthMines.Core.MeasureTheory.GaugeTheory
set_option maxRecDepth 4096
noncomputable section

abbrev LayerAssignment (n : ℕ) (S : Finset SiteZ4) := S→Fin n

def assignedSpins {n : ℕ} {S : Finset SiteZ4} (f : LayerAssignment n S) : Finset SpinIndex :=
  Finset.univ.image (fun z : S=>(z.val,(f z).val))

def assignmentWeight {n : ℕ} {S : Finset SiteZ4} (f : LayerAssignment n S) : ℝ :=
  ∏ z : S,dyadicWeight (f z).val

theorem assignedSpins_pos {n : ℕ} {S : Finset SiteZ4} (f : LayerAssignment n S)
    (j : Fin 4) (k : ℤ) (hS : ∀ z∈S,k≤z j) :
    ∀ a∈assignedSpins f,k≤a.1 j := by
  intro a ha
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp ha
  exact hS z z.property

theorem spin_product_integrable (S : Finset SpinIndex) :
    Integrable (fun p=>∏ a∈S,spinAt p a) hiddenLaw := by
  apply Integrable.of_bound (Finset.measurable_prod _ (fun a _=>measurable_spinAt a)).aestronglyMeasurable 1
  apply Eventually.of_forall
  intro p
  simp [Real.norm_eq_abs,Finset.abs_prod]

theorem fieldApprox_expand (n : ℕ) (S : Finset SiteZ4) (p : Seed)
    (t : SiteZ4→SiteZ4) (ht : Function.Injective t) :
    (∏ z∈S,fieldApprox n p (t z))=
      ∑ f : LayerAssignment n S,assignmentWeight f*
        ∏ a∈(assignedSpins f).image (fun a : SpinIndex=>(t a.1,a.2)),spinAt p a := by
  classical
  rw [← Finset.prod_coe_sort S (fun z=>fieldApprox n p (t z))]
  have hf (z : S) : fieldApprox n p (t z)=∑ k : Fin n,dyadicWeight k.val*spinAt p (t z,k.val) := by
    unfold fieldApprox hiddenTerm
    exact (Fin.sum_univ_eq_sum_range (fun k=>dyadicWeight k*spinAt p (t z,k)) n).symm
  simp_rw [hf]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro f _
  unfold assignmentWeight assignedSpins
  rw [Finset.prod_mul_distrib,Finset.image_image,Finset.prod_image]
  · rfl
  · intro a _ b _ he
    exact Subtype.ext (ht (congrArg Prod.fst he))

theorem fieldApprox_reflectMoment (n : ℕ) (j : Fin 4) (k : ℤ) (S : Finset SiteZ4) :
    hiddenMoment hiddenLaw (fieldApprox n) (S.image (reflectBlock j k))=
      hiddenMoment hiddenLaw (fieldApprox n) S := by
  classical
  unfold hiddenMoment
  simp_rw [Finset.prod_image (f:=fun z=>fieldApprox n _ z) (reflectBlock_involutive j k).injective.injOn]
  simp_rw [fieldApprox_expand _ _ _ _ (reflectBlock_involutive j k).injective]
  -- The identity transformation gives the same expansion on the other side.
  have hRight (p : Seed) : (∏ z∈S,fieldApprox n p z)=
      ∑ f : LayerAssignment n S,assignmentWeight f*∏ a∈assignedSpins f,spinAt p a := by
    simpa using fieldApprox_expand n S p id Function.injective_id
  simp_rw [hRight]
  change (∫ p, ∑ f : LayerAssignment n S,assignmentWeight f*
      ∏ a∈(assignedSpins f).image (reflectIndex j k),spinAt p a ∂hiddenLaw)=_
  rw [integral_finsetSum _ (fun f _=>(spin_product_integrable ((assignedSpins f).image (reflectIndex j k))).const_mul _),
    integral_finsetSum _ (fun f _=>(spin_product_integrable (assignedSpins f)).const_mul _)]
  apply Finset.sum_congr rfl
  intro f _
  rw [integral_const_mul,integral_const_mul]
  change assignmentWeight f * spinMoment ((assignedSpins f).image (reflectIndex j k)) =
    assignmentWeight f * spinMoment (assignedSpins f)
  rw [spinMoment_reflect]

theorem field_reflectMoment (j : Fin 4) (k : ℤ) (S : Finset SiteZ4) :
    hiddenMoment hiddenLaw field (S.image (reflectBlock j k))=hiddenMoment hiddenLaw field S := by
  have h := fieldMoment_approx_tendsto (S.image (reflectBlock j k))
  simp_rw [fieldApprox_reflectMoment _ j k S] at h
  exact tendsto_nhds_unique h (fieldMoment_approx_tendsto S)

theorem reflected_half_disjoint (j : Fin 4) (k : ℤ) {S T : Finset SiteZ4}
    (hS : ∀ z∈S,k≤z j) (hT : ∀ z∈T,k≤z j) :
    Disjoint (S.image (reflectBlock j k)) T := by
  apply Finset.disjoint_left.mpr
  intro z hz ht
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
  have hs := hS w hw
  have ht' := hT _ ht
  simp [reflectBlock] at ht'
  omega

theorem reflected_spin_half_disjoint (j : Fin 4) (k : ℤ) {S T : Finset SpinIndex}
    (hS : ∀ z∈S,k≤z.1 j) (hT : ∀ z∈T,k≤z.1 j) :
    Disjoint (S.image (reflectIndex j k)) T := by
  apply Finset.disjoint_left.mpr
  intro z hz ht
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
  have hs := hS w hw
  have ht' := hT _ ht
  simp [reflectIndex,reflectBlock] at ht'
  omega

theorem fieldApprox_reflected_pair (n : ℕ) (j : Fin 4) (k : ℤ) (S T : Finset SiteZ4)
    (hS : ∀ z∈S,k≤z j) (hT : ∀ z∈T,k≤z j) :
    hiddenMoment hiddenLaw (fieldApprox n) (S.image (reflectBlock j k)∪T)=
      ∑ f : LayerAssignment n S,∑ g : LayerAssignment n T,assignmentWeight f*assignmentWeight g*
        spinMoment ((assignedSpins f).image (reflectIndex j k)∪assignedSpins g) := by
  classical
  unfold hiddenMoment
  simp_rw [Finset.prod_union (reflected_half_disjoint j k hS hT)]
  simp_rw [Finset.prod_image (f:=fun z=>fieldApprox n _ z) (reflectBlock_involutive j k).injective.injOn]
  simp_rw [fieldApprox_expand _ _ _ _ (reflectBlock_involutive j k).injective]
  have hRight (p : Seed) : (∏ z∈T,fieldApprox n p z)=
      ∑ f : LayerAssignment n T,assignmentWeight f*∏ a∈assignedSpins f,spinAt p a := by
    simpa using fieldApprox_expand n T p id Function.injective_id
  simp_rw [hRight,Finset.sum_mul,Finset.mul_sum]
  have he (p : Seed) (f : LayerAssignment n S) (g : LayerAssignment n T) :
      assignmentWeight f*(∏ a∈(assignedSpins f).image (reflectIndex j k),spinAt p a)*
        (assignmentWeight g*(∏ a∈assignedSpins g,spinAt p a))=
      (assignmentWeight f*assignmentWeight g)*
        ∏ a∈((assignedSpins f).image (reflectIndex j k)∪assignedSpins g),spinAt p a := by
    rw [Finset.prod_union (reflected_spin_half_disjoint j k
      (assignedSpins_pos f j k hS) (assignedSpins_pos g j k hT))]
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun f _=>integrable_finsetSum _ (fun g _=>
    (spin_product_integrable ((assignedSpins f).image (reflectIndex j k)∪assignedSpins g)).const_mul _))]
  apply Finset.sum_congr rfl
  intro f _
  rw [integral_finsetSum _ (fun g _=>
    (spin_product_integrable ((assignedSpins f).image (reflectIndex j k)∪assignedSpins g)).const_mul _)]
  apply Finset.sum_congr rfl
  intro g _
  rw [integral_const_mul]
  rfl

set_option maxHeartbeats 1000000 in
theorem fieldApprox_reflect_posSemidef {α : Type*} [Fintype α] (n : ℕ) (j : Fin 4) (k : ℤ)
    (S : α→Finset SiteZ4) (hS : ∀ a z,z∈S a→k≤z j) :
    Matrix.PosSemidef (fun a b=>hiddenMoment hiddenLaw (fieldApprox n) ((S a).image (reflectBlock j k)∪S b) :
      Matrix α α ℝ) := by
  classical
  let J := Σ a : α,LayerAssignment n (S a)
  let M : Matrix J J ℝ := fun a b=>spinMoment
    ((assignedSpins a.2).image (reflectIndex j k)∪assignedSpins b.2)
  have hM : M.PosSemidef := spinMoment_reflect_posSemidef j k
    (fun a : J=>assignedSpins a.2) (fun a=>assignedSpins_pos a.2 j k (hS a.1))
  let B : Matrix J α ℝ := fun a b=>if a.1=b then assignmentWeight a.2 else 0
  have hB : (Bᴴ*M*B).PosSemidef := hM.conjTranspose_mul_mul_same B
  have he : (fun a b=>hiddenMoment hiddenLaw (fieldApprox n) ((S a).image (reflectBlock j k)∪S b) :
      Matrix α α ℝ)=Bᴴ*M*B := by
    ext a b
    change hiddenMoment hiddenLaw (fieldApprox n) ((S a).image (reflectBlock j k)∪S b)=_
    rw [fieldApprox_reflected_pair n j k _ _ (hS a) (hS b),mul_assoc Bᴴ M B,Matrix.mul_apply,Fintype.sum_sigma]
    have hb (p : J) : (M*B) p b=∑ g : LayerAssignment n (S b), M p ⟨b,g⟩*assignmentWeight g := by
      rw [Matrix.mul_apply,Fintype.sum_sigma]
      calc
        _ = ∑ i : α, if i=b then (∑ g : LayerAssignment n (S i),M p ⟨i,g⟩*assignmentWeight g) else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : i=b <;> simp [B,hi]
        _ = _ := by simp
    calc
      _ = ∑ f : LayerAssignment n (S a),assignmentWeight f*(M*B) ⟨a,f⟩ b := by
        apply Finset.sum_congr rfl
        intro f _
        rw [hb,Finset.mul_sum]
        exact Finset.sum_congr rfl (fun g _=>by dsimp [M]; ring)
      _ = _ := by
        symm
        calc
          _ = ∑ i : α, if i=a then (∑ f : LayerAssignment n (S i),assignmentWeight f*(M*B) ⟨i,f⟩ b) else 0 := by
            apply Finset.sum_congr rfl
            intro i _
            by_cases hi : i=a <;> simp [Matrix.conjTranspose_apply,B,hi]
          _ = _ := by simp
  rwa [he]

theorem field_reflect_posSemidef {α : Type*} [Fintype α] (j : Fin 4) (k : ℤ)
    (S : α→Finset SiteZ4) (hS : ∀ a z,z∈S a→k≤z j) :
    Matrix.PosSemidef (fun a b=>hiddenMoment hiddenLaw field ((S a).image (reflectBlock j k)∪S b) :
      Matrix α α ℝ) := by
  classical
  let M (n : ℕ) : Matrix α α ℝ := fun a b=>
    hiddenMoment hiddenLaw (fieldApprox n) ((S a).image (reflectBlock j k)∪S b)
  let N : Matrix α α ℝ := fun a b=>hiddenMoment hiddenLaw field ((S a).image (reflectBlock j k)∪S b)
  have hM (n : ℕ) : (M n).PosSemidef := fieldApprox_reflect_posSemidef n j k S hS
  have hlim (a b : α) : Tendsto (fun n=>M n a b) atTop (𝓝 (N a b)) := fieldMoment_approx_tendsto _
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨?_,?_⟩
  · ext a b
    change star (N b a)=N a b
    simp only [star_trivial]
    exact tendsto_nhds_unique (hlim b a) ((hlim a b).congr fun n=>
      by simpa using (congrArg (fun A : Matrix α α ℝ=>A a b) (hM n).isHermitian).symm)
  · intro x
    have h := (fun n=> (hM n).dotProduct_mulVec_nonneg x)
    have hlim' : Tendsto (fun n=>star x ⬝ᵥ (M n *ᵥ x)) atTop (𝓝 (star x ⬝ᵥ (N *ᵥ x))) := by
      simp only [dotProduct,Matrix.mulVec]
      exact tendsto_finset_sum _ (fun a _=>tendsto_const_nhds.mul
        (tendsto_finset_sum _ fun b _=>(hlim a b).mul_const _))
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim' (Eventually.of_forall h)

end
end TruthMines.Results.YangMillsLocalBootstrapObstruction.Hidden
