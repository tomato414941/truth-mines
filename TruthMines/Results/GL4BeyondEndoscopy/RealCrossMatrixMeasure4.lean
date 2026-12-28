-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.RealTwoBlockUnipotent4
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Two-by-two determinant-one cross-entry changes of measure -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory
open scoped Classical Matrix
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ
local notation "V2" => Fin 2→ℝ
local notation "V4" => Fin 4→ℝ

def matrixFlat2Chart4 : M2 ≃ᵐ V4 :=
  ((MeasurableEquiv.finTwoArrow (α:=V2)).trans
    ((MeasurableEquiv.finTwoArrow (α:=ℝ)).prodCongr
      (MeasurableEquiv.finTwoArrow (α:=ℝ)))).trans realPairChart4.symm

theorem matrixFlat2Chart4_preserving : MeasurePreserving matrixFlat2Chart4 volume volume :=
  (measurePreserving_realPairChart4.symm).comp
    (((volume_preserving_finTwoArrow ℝ).prod (volume_preserving_finTwoArrow ℝ)).comp
      (volume_preserving_finTwoArrow V2))

theorem matrixFlat2Chart4_apply (A : M2) :
    matrixFlat2Chart4 A=![A 0 0,A 0 1,A 1 0,A 1 1] := rfl

theorem transpose2_measurePreserving4 :
    MeasurePreserving (Matrix.transpose : M2→M2) volume volume := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin 4=>ℝ) (Equiv.swap (1:Fin 4) 2)
  have hE : MeasurePreserving e volume volume := volume_measurePreserving_piCongrLeft _ _
  have he : Matrix.transpose=(matrixFlat2Chart4.symm : V4→M2) ∘ e ∘ matrixFlat2Chart4 := by
    funext A
    apply matrixFlat2Chart4.injective
    ext i
    fin_cases i <;> rfl
  rw [he]
  exact matrixFlat2Chart4_preserving.symm.comp (hE.comp matrixFlat2Chart4_preserving)

/-- Right multiplication by an actual orthogonal two-by-two matrix is a
measure-preserving change in the four free real cross entries. -/
theorem rightOrthogonalCross_preserving4 (k : orthInGL 2) :
    MeasurePreserving (fun X : M2=>X*k.val.val) volume volume := by
  let Q := k.val.val
  let T := Matrix.toLin' Qᵀ
  have hm : Measurable T := by fun_prop
  have hd : Qᵀ.det≠0 := by rw [Matrix.det_transpose]; exact k.val.det_ne_zero
  have hmap : Measure.map T (volume : Measure V2)=volume := by
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hd,Matrix.det_transpose,abs_inv,realBlockDetAbs4 k,
      inv_one,ENNReal.ofReal_one,one_smul]
  haveI : SigmaFinite ((volume : Measure V2).map T) := by rw [hmap]; infer_instance
  have he (X : M2) (i : Fin 2) : (X*Q) i=T (X i) := by
    funext j
    simp [T,Matrix.toLin'_apply,Matrix.mulVec,Matrix.dotProduct,Matrix.mul_apply,mul_comm]
  refine ⟨?_,?_⟩
  · exact measurable_pi_lambda _ (fun i=>by simp_rw [he]; exact hm.comp (measurable_pi_apply i))
  · change (Measure.pi fun _ : Fin 2=>(volume : Measure V2)).map (fun X=>X*Q)=_
    simp_rw [show (fun X : M2=>X*Q)=fun X i=>T (X i) from funext fun X=>funext (he X)]
    rw [Measure.pi_map_pi (fun _=>hm.aemeasurable)]
    simp only [hmap]
    rfl

theorem leftOrthogonalCross_preserving4 (k : orthInGL 2) :
    MeasurePreserving (fun X : M2=>k.val.val*X) volume volume := by
  have hk : k.val⁻¹∈orthInGL 2 := (orthInGL 2).inv_mem k.property
  let k' : orthInGL 2 := ⟨k.val⁻¹,hk⟩
  have ht : k'.val.val=k.val.valᵀ := by
    apply Matrix.inv_eq_left_inv
    exact (Matrix.mem_orthogonalGroup_iff _ _).mp ((orthInGL_iff _ _).mp k.property)
  have he : (fun X : M2=>k.val.val*X)=Matrix.transpose ∘ (fun X : M2=>X*k'.val.val) ∘ Matrix.transpose := by
    funext X
    simp [Function.comp_def,ht,Matrix.transpose_mul]
  rw [he]
  exact transpose2_measurePreserving4.comp ((rightOrthogonalCross_preserving4 k').comp transpose2_measurePreserving4)

theorem blockOrthogonalCross_preserving4 (k l : orthInGL 2) :
    MeasurePreserving (fun X : M2=>k.val.val*X*(l.val⁻¹).val) volume volume :=
  (rightOrthogonalCross_preserving4 ⟨l.val⁻¹,(orthInGL 2).inv_mem l.property⟩).comp
    (leftOrthogonalCross_preserving4 k)

end TruthMines.Results.GL4BeyondEndoscopy
