module

public import TruthMines.RegulatorFields.SimultaneousAction
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Reading columns through a rational frame

Changing a rational basis of the column index preserves compatibility
and membership of all entries in the space of logarithms. A matrix
specializing to the frame becomes the identity in this basis.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

open Matrix

variable {K I G : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I]

def columns (T : G → Matrix I I ℚ) (f : G → K →ₗ[ℚ] K) (L : Submodule ℚ K) :
    Submodule ℚ (I → K) where
  carrier := {v | compatible T f v ∧ ∀ i, v i ∈ L}
  zero_mem' := ⟨fun g => by funext; simp, fun _ => L.zero_mem⟩
  add_mem' := by
    rintro v w ⟨hv,mv⟩ ⟨hw,mw⟩
    refine ⟨fun g => ?_, fun i => L.add_mem (mv i) (mw i)⟩
    rw [mulVec_add, hv, hw]
    funext
    simp
  smul_mem' := by
    rintro t v ⟨hv,mv⟩
    refine ⟨fun g => ?_, fun i => L.smul_mem t (mv i)⟩
    rw [mulVec_smul, hv]
    funext
    simp

lemma rational_column (A : Matrix I I K) (Q : Matrix I I ℚ) (j : I) :
    (A * (algebraMap ℚ K).mapMatrix Q).col j = ∑ i, Q i j • A.col i := by
  funext k
  simp only [Matrix.col, Matrix.transpose_apply, Matrix.mul_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    eq_ratCast, Finset.sum_apply, Pi.smul_apply, Rat.smul_def, mul_comm]

lemma read_columns {A : Matrix I I K} {Q : Matrix I I ℚ} (hq : Q.det ≠ 0)
    {ν : K →ₗ[ℚ] ℚ} {S : Submodule ℚ (I → K)}
    (hm : ∀ j, (A * (algebraMap ℚ K).mapMatrix Q).col j ∈ S)
    (hc : (A * (algebraMap ℚ K).mapMatrix Q).map ν = Q) :
    (∀ j, A.col j ∈ S) ∧ A.map ν = 1 := by
  let B := A * (algebraMap ℚ K).mapMatrix Q
  have he : B * (algebraMap ℚ K).mapMatrix Q⁻¹ = A := by
    unfold B
    rw [Matrix.mul_assoc, ← map_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hq), map_one,
      Matrix.mul_one]
  rw [← he]
  constructor
  · intro j
    rw [rational_column]
    exact S.sum_mem fun i _ => S.smul_mem _ (hm i)
  · refine Eq.trans ?_ (mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hq))
    refine Matrix.ext fun i j => ?_
    change ν ((B * (algebraMap ℚ K).mapMatrix Q⁻¹).col j i) = _
    rw [rational_column, Finset.sum_apply, map_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h : ν (B i k) = Q i k := congrArg (fun M => M i k) hc
    rw [Pi.smul_apply, map_rat_smul, smul_eq_mul, mul_comm]
    exact congrArg (· * Q⁻¹ k j) h

lemma corrected_columns {A M : Matrix I I K} {U : Type} (b : U → I → K)
    {ν : K →ₗ[ℚ] ℚ} (hq : (M.map ν).det ≠ 0)
    {S : Submodule ℚ (I → K)} (hu : ∀ u i, ν (b u i) = 0)
    (hb : ∀ u, b u ∈ S) (hm : ∀ j, M.col j ∈ S)
    (he : ∀ j, ∃ (t : ℚ) (u : U), ∀ i,
      (M - A * (algebraMap ℚ K).mapMatrix (M.map ν)) i j = (t : K) * b u i) :
    (∀ j, A.col j ∈ S) ∧ A.map ν = 1 := by
  choose t u h using he
  let B := A * (algebraMap ℚ K).mapMatrix (M.map ν)
  have hc (j) : B.col j = M.col j - t j • b (u j) := by
    funext i
    have hh : M i j - B i j = (t j : K) * b (u j) i := h j i
    exact (sub_sub_cancel (M i j) (B i j)).symm.trans
      (congrArg (M i j - ·) (hh.trans (Rat.smul_def _ _).symm))
  refine read_columns hq ?_ ?_
  · intro j
    change B.col j ∈ S
    rw [hc]
    exact S.sub_mem (hm j) (S.smul_mem _ (hb _))
  · refine Matrix.ext fun i j => ?_
    change ν (B.col j i) = ν (M.col j i)
    rw [hc, Pi.sub_apply, Pi.smul_apply, map_sub, map_rat_smul, hu, smul_zero, sub_zero]

end TruthMines.RegulatorFields
