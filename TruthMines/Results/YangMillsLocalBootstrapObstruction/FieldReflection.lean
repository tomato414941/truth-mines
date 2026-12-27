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

theorem fieldApprox_moment_image (n : ℕ) (S : Finset SiteZ4) (t : SiteZ4→SiteZ4)
    (ht : Function.Injective t) :
    hiddenMoment hiddenLaw (fieldApprox n) (S.image t)=
      ∑ f : LayerAssignment n S,assignmentWeight f*
        spinMoment ((assignedSpins f).image (fun a : SpinIndex=>(t a.1,a.2))) := by
  classical
  unfold hiddenMoment
  rw [show (fun p : Seed=>∏ z∈S.image t,fieldApprox n p z)=
      (fun p=>∑ f : LayerAssignment n S,assignmentWeight f*
        ∏ a∈(assignedSpins f).image (fun a : SpinIndex=>(t a.1,a.2)),spinAt p a) by
    funext p
    rw [Finset.prod_image ht.injOn]
    exact fieldApprox_expand n S p t ht]
  rw [integral_finsetSum _ (fun f _=>(spin_product_integrable
    ((assignedSpins f).image (fun a : SpinIndex=>(t a.1,a.2)))).const_mul _)]
  exact Finset.sum_congr rfl (fun f _=>by rw [integral_const_mul]; rfl)

theorem fieldApprox_moment (n : ℕ) (S : Finset SiteZ4) :
    hiddenMoment hiddenLaw (fieldApprox n) S=
      ∑ f : LayerAssignment n S,assignmentWeight f*spinMoment (assignedSpins f) := by
  simpa using fieldApprox_moment_image n S id Function.injective_id

theorem fieldApprox_reflectMoment (n : ℕ) (j : Fin 4) (k : ℤ) (S : Finset SiteZ4) :
    hiddenMoment hiddenLaw (fieldApprox n) (S.image (reflectBlock j k))=
      hiddenMoment hiddenLaw (fieldApprox n) S := by
  rw [fieldApprox_moment_image n S _ (reflectBlock_involutive j k).injective,fieldApprox_moment]
  exact Finset.sum_congr rfl (fun f _=>by
    change assignmentWeight f*spinMoment ((assignedSpins f).image (reflectIndex j k))=_
    rw [spinMoment_reflect])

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

theorem fieldApprox_pair_image (n : ℕ) (S T : Finset SiteZ4)
    (t u : SiteZ4→SiteZ4) (ht : Function.Injective t) (hu : Function.Injective u)
    (hd : Disjoint (S.image t) (T.image u)) :
    hiddenMoment hiddenLaw (fieldApprox n) (S.image t∪T.image u)=
      ∑ f : LayerAssignment n S,∑ g : LayerAssignment n T,assignmentWeight f*assignmentWeight g*
        spinMoment ((assignedSpins f).image (fun a : SpinIndex=>(t a.1,a.2))∪
          (assignedSpins g).image (fun a : SpinIndex=>(u a.1,a.2))) := by
  classical
  let A (f : LayerAssignment n S) := (assignedSpins f).image (fun a : SpinIndex=>(t a.1,a.2))
  let B (g : LayerAssignment n T) := (assignedSpins g).image (fun a : SpinIndex=>(u a.1,a.2))
  have hAB (f : LayerAssignment n S) (g : LayerAssignment n T) : Disjoint (A f) (B g) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    obtain ⟨z,_,rfl⟩ := mem_image.mp hv
    obtain ⟨w,hw,he⟩ := mem_image.mp hb
    obtain ⟨y,_,rfl⟩ := mem_image.mp hw
    exact Finset.disjoint_left.mp hd (mem_image.mpr ⟨z,z.property,rfl⟩)
      (mem_image.mpr ⟨y,y.property,congrArg Prod.fst he⟩)
  unfold hiddenMoment
  have he (p : Seed) : (∏ z∈S.image t∪T.image u,fieldApprox n p z)=
      ∑ f : LayerAssignment n S,∑ g : LayerAssignment n T,(assignmentWeight f*assignmentWeight g)*
        ∏ a∈A f∪B g,spinAt p a := by
    rw [Finset.prod_union hd,Finset.prod_image ht.injOn,Finset.prod_image hu.injOn,
      fieldApprox_expand n S p t ht,fieldApprox_expand n T p u hu,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    apply Finset.sum_congr rfl
    intro g _
    rw [Finset.prod_union (hAB f g)]
    dsimp only [A,B]
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun f _=>integrable_finsetSum _ (fun g _=>
    (spin_product_integrable (A f∪B g)).const_mul _))]
  apply Finset.sum_congr rfl
  intro f _
  rw [integral_finsetSum _ (fun g _=>(spin_product_integrable (A f∪B g)).const_mul _)]
  exact Finset.sum_congr rfl (fun g _=>by rw [integral_const_mul]; rfl)

theorem fieldApprox_reflected_pair (n : ℕ) (j : Fin 4) (k : ℤ) (S T : Finset SiteZ4)
    (hS : ∀ z∈S,k≤z j) (hT : ∀ z∈T,k≤z j) :
    hiddenMoment hiddenLaw (fieldApprox n) (S.image (reflectBlock j k)∪T)=
      ∑ f : LayerAssignment n S,∑ g : LayerAssignment n T,assignmentWeight f*assignmentWeight g*
        spinMoment ((assignedSpins f).image (reflectIndex j k)∪assignedSpins g) := by
  have h := fieldApprox_pair_image n S T (reflectBlock j k) id
    (reflectBlock_involutive j k).injective Function.injective_id (by simpa using reflected_half_disjoint j k hS hT)
  simp only [id, Prod.mk.eta] at h
  rw [show (fun a : SpinIndex=>a)=id from rfl,Finset.image_id] at h
  rw [show reflectIndex j k=(fun a : SpinIndex=>(reflectBlock j k a.1,a.2)) from rfl]
  simpa only [Finset.image_id] using h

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
    rw [fieldApprox_reflected_pair n j k _ _ (hS a) (hS b),Matrix.mul_assoc Bᴴ M B,Matrix.mul_apply,Fintype.sum_sigma]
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
            change (∑ f : LayerAssignment n (S i), star (B ⟨i,f⟩ a)*(M*B) ⟨i,f⟩ b)=_
            by_cases hi : i=a <;> simp [B,hi]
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
