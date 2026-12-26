module

public import TruthMines.Results.ProjectiveChordalCompression.AntipodalEnsembles
public import TruthMines.Results.ProjectiveChordalCompression.SubspacePurity
import Mathlib.Tactic

/-! Discard exactly the zero columns, normalize the surviving weights and pass
from equality of unnormalized moments to equality of probability barycentres. -/

@[expose] public section
namespace TruthMines.Results.ProjectiveChordalCompression

open scoped BigOperators InnerProductSpace Classical MatrixOrder CStarAlgebra

abbrev ActiveColumn {k : ℕ} (A : Square k) := { j : Fin k // column A j ≠ 0 }

private theorem matrix_zero_of_no_columns {k : ℕ} {A : Square k} (h : ∀ j, column A j = 0) :
    A = 0 := by
  ext i j
  exact congrArg (fun v : Coord k => v i) (h j)

theorem columnMass_pos {k : ℕ} (A : Square k) (h : A ≠ 0) : 0 < columnMass A := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, column A j ≠ 0 := not_forall.mp (mt matrix_zero_of_no_columns h)
  exact Finset.sum_pos' (fun i _ => sq_nonneg (‖column A i‖))
    ⟨j,Finset.mem_univ _,sq_pos_of_pos (norm_pos_iff.mpr hj)⟩

theorem nonempty_activeColumn {k : ℕ} (A : Square k) (h : A ≠ 0) : Nonempty (ActiveColumn A) := by
  obtain ⟨j,hj⟩ : ∃ j, column A j ≠ 0 := not_forall.mp (mt matrix_zero_of_no_columns h)
  exact ⟨j,hj⟩

noncomputable def columnUnit {k : ℕ} (A : Square k) (i : ActiveColumn A) : UnitVector k :=
  normalizedUnit (column A i) i.property

noncomputable def columnWeight {k : ℕ} (A : Square k) (i : ActiveColumn A) : ℝ :=
  ‖column A i‖^2 / columnMass A

theorem columnWeight_pos {k : ℕ} (A : Square k) (h : A ≠ 0) (i : ActiveColumn A) :
    0 < columnWeight A i := div_pos (sq_pos_of_pos (norm_pos_iff.mpr i.property)) (columnMass_pos A h)

private theorem sum_active {k : ℕ} {E : Type*} [AddCommMonoid E] (A : Square k)
    (f : Fin k → E) (hf : ∀ j, column A j = 0 → f j = 0) :
    (∑ j : ActiveColumn A, f j) = ∑ j, f j := by
  classical
  have h := Fintype.sum_subtype_add_sum_subtype (fun j => column A j ≠ 0) f
  have h0 (j : {j // ¬ column A j ≠ 0}) : f j = 0 := hf j (not_not.mp j.property)
  simpa only [h0,Finset.sum_const_zero,add_zero] using h

theorem columnWeight_sum {k : ℕ} (A : Square k) (h : A ≠ 0) :
    ∑ j, columnWeight A j = 1 := by
  simp only [columnWeight,← Finset.sum_div]
  rw [sum_active A (fun j : Fin k => ‖column A j‖^2) (fun j hj => by simp [hj])]
  exact div_self (columnMass_pos A h).ne'

theorem columnWeight_mean {k m : ℕ} (A : Square k) (g : UnitVector k → Coord m) :
    Moments.mean (columnWeight A) (fun j => g (columnUnit A j)) =
      (columnMass A)⁻¹ • columnImage g A := by
  rw [Moments.mean,columnImage,← sum_active A (fun j => homogeneousImage g (column A j))
    (fun j hj => by simp [hj,homogeneousImage]),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [homogeneousImage,dite_eq_right j.property,smul_smul]
  simp [columnWeight,columnUnit,div_eq_inv_mul]

theorem mass_collision_nonzero {k : ℕ} {A : Square k} (hA : A ≠ 0) (hs : IsSelfAdjoint A)
    (h : columnMass A⁺ = columnMass A⁻) : A⁺ ≠ 0 ∧ A⁻ ≠ 0 := by
  have hcol (j : Fin k) : column (0 : Square k) j = 0 := by ext i; rfl
  have hz : columnMass (0 : Square k) = 0 := by simp [columnMass,hcol]
  have hboth : ¬(A⁺ = 0 ∧ A⁻ = 0) := by
    rintro ⟨hp,hn⟩
    apply hA
    rw [← CFC.posPart_sub_negPart A hs,hp,hn,sub_self]
  constructor
  · intro hp
    have hneg : A⁻ ≠ 0 := fun hn => hboth ⟨hp,hn⟩
    have := columnMass_pos _ hneg
    rw [hp,hz] at h
    linarith
  · intro hn
    have hpos : A⁺ ≠ 0 := fun hp => hboth ⟨hp,hn⟩
    have := columnMass_pos _ hpos
    rw [hn,hz] at h
    linarith

end TruthMines.Results.ProjectiveChordalCompression
