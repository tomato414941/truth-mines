module

public import TruthMines.CompoundBilinearConvexity.Questions
public import Mathlib.LinearAlgebra.Matrix.Block

/-! # Squared-modulus minors of a transition enlarged by an identity block -/

@[expose] public section

namespace TruthMines.CompoundBilinearConvexity

open Matrix Finset

variable {α β D : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

private theorem normSq_reindex {α D : Type*} [Fintype α] [DecidableEq α]
    [Fintype D] [DecidableEq D] (r c : D ≃ α) (A : Matrix α α ℂ) :
    Complex.normSq ((A.submatrix r c).det) = Complex.normSq A.det := by
  have he : c = r.trans (r.symm.trans c) := by ext; simp
  rw [he]
  change Complex.normSq (((A.submatrix id (r.symm.trans c)).submatrix r r).det) = _
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign (r.symm.trans c)) with h | h <;> simp [h]

omit [Fintype α] in
/-- Either enumeration of the row and column subsets computes the actual compound entry. -/
theorem compoundEntry_of_enumerations [Fintype D] [DecidableEq D]
    (U : Matrix α α ℂ) (I J : Finset α) (r : D ≃ ↥I) (c : D ≃ ↥J) :
    compoundEntry U I J =
      Complex.normSq ((U.submatrix (fun i : D => ((r i : I) : α))
        (fun i : D => ((c i : J) : α))).det) := by
  have h : I.card = J.card := by simpa using Fintype.card_congr (r.symm.trans c)
  let e : ↥I ≃ ↥J := Fintype.equivOfCardEq (by simpa using h)
  let A : Matrix ↥I ↥I ℂ := U.submatrix (fun i : I => (i : α)) (fun i : I => ((e i : J) : α))
  have ha : U.submatrix (fun i : D => ((r i : I) : α)) (fun i : D => ((c i : J) : α)) =
      A.submatrix r (c.trans e.symm) := by ext i j; simp [A, Matrix.submatrix_apply]
  rw [ha, normSq_reindex]
  simp [compoundEntry, h, A, e]

private theorem compoundEntry_zero_row (U : Matrix α α ℂ) (I J : Finset α)
    (a : α) (ha : a ∈ I) (hz : ∀ j ∈ J, U a j = 0) : compoundEntry U I J = 0 := by
  classical
  by_cases h : I.card = J.card
  · let e : ↥I ≃ ↥J := Fintype.equivOfCardEq (by simpa using h)
    rw [compoundEntry_of_enumerations U I J (Equiv.refl _) e]
    rw [Matrix.det_eq_zero_of_row_eq_zero (⟨a, ha⟩ : ↥I) (fun j => hz _ (e j).property)]
    simp
  · simp [compoundEntry, h]

private theorem compoundEntry_zero_col (U : Matrix α α ℂ) (I J : Finset α)
    (b : α) (hb : b ∈ J) (hz : ∀ i ∈ I, U i b = 0) : compoundEntry U I J = 0 := by
  classical
  by_cases h : I.card = J.card
  · let e : ↥J ≃ ↥I := Fintype.equivOfCardEq (by simpa using h.symm)
    rw [compoundEntry_of_enumerations U I J e (Equiv.refl _)]
    rw [Matrix.det_eq_zero_of_column_eq_zero (⟨b, hb⟩ : ↥J) (fun i => hz _ (e i).property)]
    simp
  · simp [compoundEntry, h]

/-- Split the labels inside a disjoint union of two specified subsets. -/
private def elements (I : Finset α) (S : Finset β) : ↥I ⊕ ↥S ≃ ↥(I.disjSum S) where
  toFun
    | .inl a => ⟨Sum.inl a.val, Finset.inl_mem_disjSum.mpr a.property⟩
    | .inr b => ⟨Sum.inr b.val, Finset.inr_mem_disjSum.mpr b.property⟩
  invFun
    | ⟨.inl a, ha⟩ => .inl ⟨a, Finset.inl_mem_disjSum.mp ha⟩
    | ⟨.inr b, hb⟩ => .inr ⟨b, Finset.inr_mem_disjSum.mp hb⟩
  left_inv z := by cases z <;> rfl
  right_inv z := by rcases z with ⟨a | b, h⟩ <;> rfl

private theorem equal_spectator (U : Matrix α α ℂ) (I J : Finset α) (S : Finset β) :
    compoundEntry (Matrix.fromBlocks U 0 0 (1 : Matrix β β ℂ)) (I.disjSum S) (J.disjSum S) =
      compoundEntry U I J := by
  classical
  by_cases h : I.card = J.card
  · let e : ↥I ≃ ↥J := Fintype.equivOfCardEq (by simpa using h)
    let A := U.submatrix (fun i : I => (i : α)) (fun i : I => ((e i : J) : α))
    let r := elements I S
    let c := (Equiv.sumCongr e (Equiv.refl ↥S)).trans (elements J S)
    rw [compoundEntry_of_enumerations _ _ _ r c, compoundEntry_of_enumerations U I J (Equiv.refl _) e]
    have hb : (Matrix.fromBlocks U 0 0 (1 : Matrix β β ℂ)).submatrix
        (fun i => ((r i : I.disjSum S) : α ⊕ β)) (fun i => ((c i : J.disjSum S) : α ⊕ β)) =
        Matrix.fromBlocks A 0 0 (1 : Matrix ↥S ↥S ℂ) := by
      ext i j
      rcases i with a | b <;> rcases j with d | f
      · rfl
      · rfl
      · rfl
      · change (1 : Matrix β β ℂ) (b : β) (f : β) = (1 : Matrix ↥S ↥S ℂ) b f
        by_cases hbf : b = f
        · subst f; simp
        · have hv : b.val ≠ f.val := fun hh => hbf (Subtype.ext hh)
          simp [Matrix.one_apply, hbf, hv]
    rw [hb, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    rfl
  · simp [compoundEntry, Finset.card_disjSum, h]

/-- A mismatched spectator label kills a whole row or column, even when the total
cardinalities of the enlarged subsets happen to agree. -/
theorem compoundEntry_identity (U : Matrix α α ℂ) (I J : Finset α) (S T : Finset β) :
    compoundEntry (Matrix.fromBlocks U 0 0 (1 : Matrix β β ℂ)) (I.disjSum S) (J.disjSum T) =
      if S = T then compoundEntry U I J else 0 := by
  classical
  by_cases h : S = T
  · subst T; simpa using equal_spectator U I J S
  · rw [ite_eq_right h]
    by_cases hs : S ⊆ T
    · have hn : ¬ T ⊆ S := fun ht => h (Finset.Subset.antisymm hs ht)
      obtain ⟨t, ht, hts⟩ := Finset.not_subset.mp hn
      apply compoundEntry_zero_col _ _ _ (.inr t) (Finset.inr_mem_disjSum.mpr ht)
      rintro (a | b) hb
      · rfl
      · have hb' : b ≠ t := fun e => hts (e ▸ Finset.inr_mem_disjSum.mp hb)
        simp [Matrix.fromBlocks, hb']
    · obtain ⟨s, hs', hst⟩ := Finset.not_subset.mp hs
      apply compoundEntry_zero_row _ _ _ (.inr s) (Finset.inr_mem_disjSum.mpr hs')
      rintro (a | b) hb
      · rfl
      · have hb' : s ≠ b := fun e => hst (e ▸ Finset.inr_mem_disjSum.mp hb)
        simp [Matrix.fromBlocks, hb']

end TruthMines.CompoundBilinearConvexity
