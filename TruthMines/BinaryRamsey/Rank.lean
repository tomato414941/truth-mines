module

public import TruthMines.BinaryRamsey.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rank and elimination for ordered binary matrices
-/

@[expose] public section

namespace TruthMines.BinaryRamsey

open Finset


open Submodule Module

variable {ι : Type*} [Fintype ι] {M : Matrix ι ι (ZMod 2)} {S : Finset ι} {d : ℕ}

theorem bit_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  exact h b

theorem one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

theorem rank_sum_le (A B : Matrix ι ι (ZMod 2)) : (A+B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols,
    Matrix.rank_eq_finrank_span_cols]
  let P := span (ZMod 2) (Set.range A.col)
  let Q := span (ZMod 2) (Set.range B.col)
  have h : span (ZMod 2) (Set.range (A + B).col) ≤ P ⊔ Q := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact Submodule.mem_sup.mpr ⟨A.col j, subset_span (Set.mem_range_self j),
      B.col j, subset_span (Set.mem_range_self j), rfl⟩
  exact (Submodule.finrank_mono h).trans (P.finrank_add_le_finrank_add_finrank Q)

/-- Toggle the two values, at a cost of at most one in rank. -/
def toggle (A : Matrix ι ι (ZMod 2)) : Matrix ι ι (ZMod 2) :=
  A + Matrix.vecMulVec (fun _ => 1) (fun _ => 1)

omit [Fintype ι] in
theorem toggle_apply (A : Matrix ι ι (ZMod 2)) (i j : ι) : toggle A i j = A i j + 1 := by
  simp [toggle, Matrix.vecMulVec]

theorem toggle_rank (A : Matrix ι ι (ZMod 2)) : (toggle A).rank ≤ A.rank + 1 :=
  (rank_sum_le _ _).trans (Nat.add_le_add_left (Matrix.rank_vecMulVec_le _ _) _)

/-- Eliminate a nonzero pivot by column operations. Columns on which the pivot row
vanishes are unchanged, so all entries used by a continuation are retained. -/
theorem eliminate {x y : ι} (hp : M x y ≠ 0) :
    ∃ N : Matrix ι ι (ZMod 2), N.rank < M.rank ∧ ∀ j, M x j = 0 → ∀ i, N i j = M i j := by
  let N : Matrix ι ι (ZMod 2) := Matrix.of fun i j => M i j - M x j * M i y
  have h1 := (bit_cases (M x y)).resolve_left hp
  refine ⟨N, ?_, fun j hj i => by simp [N, hj]⟩
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  let P := span (ZMod 2) (Set.range M.col)
  let Q := span (ZMod 2) (Set.range N.col)
  have hle : Q ≤ P := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    have e : N.col j = M.col j - M x j • M.col y := rfl
    rw [e]
    have hm (l : ι) : M.col l ∈ P := subset_span (Set.mem_range_self l)
    exact P.sub_mem (hm j) (P.smul_mem (M x j) (hm y))
  have hne : ¬ P ≤ Q := by
    intro h
    have hk : span (ZMod 2) (Set.range N.col) ≤
        LinearMap.ker (LinearMap.proj x : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      change M x j - M x j * M x y = 0
      rw [h1, mul_one, sub_self]
    have hy : M.col y ∈ P := subset_span (Set.mem_range_self y)
    exact hp (hk (h hy))
  exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hle hne)

theorem col_types (A : Matrix ι ι (ZMod 2)) (S : Finset ι) :
    (S.image A.col).card ≤ 2 ^ A.rank := by
  classical
  let C := span (ZMod 2) (Set.range A.col)
  have h : S.image A.col ⊆ (C : Set (ι → ZMod 2)).toFinset := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    exact Set.mem_toFinset.mpr (subset_span (Set.mem_range_self i))
  refine (card_le_card h).trans ?_
  rw [Set.toFinset_card]
  change Fintype.card C ≤ 2 ^ A.rank
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, Matrix.rank_eq_finrank_span_cols]

variable [LinearOrder ι]

theorem no_large_one (hr : M.rank ≤ d) (hz : ∀ i ∈ S, M i i = 0)
    (ht : ConstantAbove M 1 S) : S.card ≤ d + 1 := by
  let A := (toggle M).submatrix (fun i : S => (i : ι)) (fun j : S => (j : ι))
  have htri : A.IsLowerTriangular := by
    intro i j hij
    change toggle M i.val j.val = 0
    rw [toggle_apply, ht i.val i.property j.val j.property hij, one_add_one]
  have hd : A.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular A htri]
    refine prod_eq_one ?_
    intro i _
    change toggle M i.val i.val = 1
    rw [toggle_apply, hz i.val i.property, zero_add]
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (hd.symm ▸ isUnit_one)
  have ha : A.rank ≤ (toggle M).rank := Matrix.rank_submatrix_le _ _ _
  rw [A.rank_of_isUnit hu, Fintype.card_coe] at ha
  exact ha.trans ((toggle_rank M).trans (Nat.add_le_add_right hr 1))

end TruthMines.BinaryRamsey
