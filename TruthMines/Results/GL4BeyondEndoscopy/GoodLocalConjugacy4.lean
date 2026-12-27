-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.SeparableCyclicVector4
public import TruthMines.Core.NumberTheory.Automorphic.LocalIntegralDeterminant

/-! # Integral cyclic bases at good finite places

Lift an actual cyclic residue vector to the valuation ring. Its cyclic
matrix determinant is a unit, so the characteristic polynomial determines
the integral conjugacy class. This uses the true residue field and actual
integral general linear group. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Polynomial MeasureTheory
open scoped Classical Matrix BigOperators Polynomial
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Results.HigherRankBeyondEndoscopy

namespace TruthMines.Results.GL4BeyondEndoscopy

section Local

variable (F : Type*) [NormedField F] [IsUltrametricDist F]

local notation "O" => integers F
local notation "k" => res F
local notation "M" => Matrix (Fin 4) (Fin 4)
local notation "ι" => Subring.subtype (ValuationSubring.toSubring (integers F))
local notation "red" => IsLocalRing.residue (integers F)

/-- Integral matrices lifted entry by entry to the actual valuation ring. -/
def localMatrixLift4 (A : M F) (hA : ∀ i j, ‖A i j‖ ≤ 1) : M O :=
  fun i j => ⟨A i j, hA i j⟩

@[simp] theorem localMatrixLift4_map (A : M F) (hA : ∀ i j, ‖A i j‖ ≤ 1) :
    (localMatrixLift4 F A hA).map ι = A := rfl

/-- Lifting the cyclic residue vector produces an actual unit frame. -/
theorem exists_integralCyclicFrame4 (A : M O) (ha : (A.map red).charpoly.Separable) :
    ∃ v : Fin 4 → O, IsUnit (vectorKrylovFrame4 A v) := by
  obtain ⟨w,hw⟩ := exists_vectorKrylovFrame4_det_ne_zero (A.map red) ha
  choose v hv using fun i => IsLocalRing.residue_surjective (R := O) (w i)
  let P := vectorKrylovFrame4 A v
  have he : P.map red = vectorKrylovFrame4 (A.map red) w := by
    rw [show P = vectorKrylovFrame4 A v from rfl,vectorKrylovFrame4_map]
    congr 1
    exact funext hv
  have hred : red P.det ≠ 0 := by
    rw [RingHom.map_det]
    change (P.map red).det ≠ 0
    rwa [he]
  have hunit : IsUnit P.det := Local.isUnit_iff_norm.mpr (le_antisymm (norm_le_one _) (by
    by_contra! h
    exact hred (residue_eq_zero_iff_norm.mpr h)))
  exact ⟨v,(Matrix.isUnit_iff_isUnit_det P).mpr hunit⟩

/-- Integral conjugacy of all matrices with equal characteristic polynomial
and separable reduction. -/
theorem exists_integralConj_of_charpoly_eq4 (A B : M O)
    (hAB : A.charpoly = B.charpoly) (ha : (A.map red).charpoly.Separable) :
    ∃ g : Matrix.GeneralLinearGroup (Fin 4) O, g.val*A = B*g.val := by
  have hb : (B.map red).charpoly.Separable := by rwa [Matrix.charpoly_map,← hAB,← Matrix.charpoly_map]
  obtain ⟨u,hu⟩ := exists_integralCyclicFrame4 F A ha
  obtain ⟨v,hv⟩ := exists_integralCyclicFrame4 F B hb
  obtain ⟨P,hP⟩ := hu
  obtain ⟨Q,hQ⟩ := hv
  let C := companionMatrix4 (quarticCompanionCoeff4 (matrixQuarticCoeff4 A) A.det)
  have heA : (companionMatrix4 (quarticCompanionCoeff4 (matrixQuarticCoeff4 A) A.det)).map ι =
      companionMatrix4 (quarticCompanionCoeff4 (matrixQuarticCoeff4 (A.map ι)) (A.map ι).det) := by
    have hcoeff : (fun i => ι (matrixQuarticCoeff4 A i)) = matrixQuarticCoeff4 (A.map ι) := by
      funext i
      fin_cases i <;> simp [matrixQuarticCoeff4,Matrix.charpoly_map]
    rw [← RingHom.map_det]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [companionMatrix4,quarticCompanionCoeff4,← hcoeff]
  have heB : (companionMatrix4 (quarticCompanionCoeff4 (matrixQuarticCoeff4 B) B.det)).map ι = C.map ι := by
    have hd : A.det = B.det := by
      rw [Matrix.det_eq_sign_charpoly_coeff,Matrix.det_eq_sign_charpoly_coeff,hAB]
    have hc : matrixQuarticCoeff4 A = matrixQuarticCoeff4 B := by simp [matrixQuarticCoeff4,hAB]
    rw [← hc,← hd]
  have hPA : A*P.val = P.val*C := by
    apply Matrix.map_injective ι.injective
    simp only [Matrix.map_mul,hP,vectorKrylovFrame4_map]
    rw [heA]
    exact mul_vectorKrylovFrame4_companion (A.map ι) (fun i => ι (u i))
  have hQB : B*Q.val = Q.val*C := by
    apply Matrix.map_injective ι.injective
    simp only [Matrix.map_mul,hQ,vectorKrylovFrame4_map]
    rw [← heB]
    -- the same universal characteristic polynomial comparison
    have hm : (companionMatrix4 (quarticCompanionCoeff4 (matrixQuarticCoeff4 B) B.det)).map ι =
        companionMatrix4 (quarticCompanionCoeff4 (matrixQuarticCoeff4 (B.map ι)) (B.map ι).det) := by
      have hcoeff : (fun i => ι (matrixQuarticCoeff4 B i)) = matrixQuarticCoeff4 (B.map ι) := by
        funext i
        fin_cases i <;> simp [matrixQuarticCoeff4,Matrix.charpoly_map]
      rw [← RingHom.map_det]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [companionMatrix4,quarticCompanionCoeff4,← hcoeff]
    rw [hm]
    exact mul_vectorKrylovFrame4_companion (B.map ι) (fun i => ι (v i))
  let g : Matrix.GeneralLinearGroup (Fin 4) O := Q*P⁻¹
  refine ⟨g,?_⟩
  have h : P.inv*A = C*P.inv := by
    calc
      _ = P.inv*(A*P.val)*P.inv := by rw [Matrix.mul_assoc,Matrix.mul_assoc A,P.val_inv,Matrix.mul_one]
      _ = P.inv*(P.val*C)*P.inv := by rw [hPA]
      _ = _ := by rw [← Matrix.mul_assoc,P.inv_val,Matrix.one_mul]
  change (Q.val*P.inv)*A = B*(Q.val*P.inv)
  rw [Matrix.mul_assoc,h,← Matrix.mul_assoc,← hQB,Matrix.mul_assoc]

end Local

end TruthMines.Results.GL4BeyondEndoscopy
