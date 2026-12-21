module

public import TruthMines.CompoundBilinearConvexity.PermutationFace
public import TruthMines.CompoundBilinearConvexity.SubsetSlices

/-! # Exact real support after adjoining identity coordinates -/

@[expose] public section

namespace TruthMines.CompoundBilinearConvexity

open Matrix Finset Stabilization

variable {α : Type*} [Fintype α] [DecidableEq α]

private def singleEnum (a : α) : Fin 1 ≃ ↥({a} : Finset α) where
  toFun _ := ⟨a, by simp⟩
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv v := Subtype.ext (Finset.mem_singleton.mp v.property).symm

private theorem entry_singleton (U : Matrix α α ℂ) (a b : α) :
    compoundEntry U {a} {b} = Complex.normSq (U a b) := by
  rw [compoundEntry_of_enumerations U {a} {b} (singleEnum a) (singleEnum b), Matrix.det_fin_one]
  rfl

private abbrev augmented (r : ℕ) (U : Matrix α α ℂ) : Matrix (α ⊕ Fin r) (α ⊕ Fin r) ℂ :=
  Matrix.fromBlocks U 0 0 1

private def tag (r : ℕ) : Fin r ↪ Finset (α ⊕ Fin r) :=
  ⟨fun j => {Sum.inr j}, by intro a b h; simpa using h⟩

@[simp] private theorem tag_apply (r : ℕ) (j : Fin r) :
    (tag (α := α) r) j = {Sum.inr j} := rfl

private theorem tag_row (r : ℕ) (U : Matrix α α ℂ) (j : Fin r) (I : Finset (α ⊕ Fin r)) :
    compoundEntry (augmented r U) (tag r j) I = if I = tag r j then 1 else 0 := by
  classical
  by_cases hc : I.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
    change compoundEntry _ {Sum.inr j} {i} = _
    rw [entry_singleton]
    cases i with
    | inl a => simp [augmented, Matrix.fromBlocks]
    | inr b => by_cases h : j = b <;> simp_all [augmented, Matrix.fromBlocks, eq_comm]
  · have hn : I ≠ tag r j := fun h => hc (by simp [h])
    rw [ite_eq_right hn]
    simp [compoundEntry, Ne.symm hc]

private theorem tag_col (r : ℕ) (U : Matrix α α ℂ) (j : Fin r) (I : Finset (α ⊕ Fin r)) :
    compoundEntry (augmented r U) I (tag r j) = if I = tag r j then 1 else 0 := by
  classical
  by_cases hc : I.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
    change compoundEntry _ {i} {Sum.inr j} = _
    rw [entry_singleton]
    cases i with
    | inl a => simp [augmented, Matrix.fromBlocks]
    | inr b => by_cases h : j = b <;> simp_all [augmented, Matrix.fromBlocks, eq_comm]
  · have hn : I ≠ tag r j := fun h => hc (by simp [h])
    rw [ite_eq_right hn]
    simp [compoundEntry, hc]

private theorem supports_fixing_tags (r : ℕ) (U : Matrix α α ℂ) :
    RealBilinearSupport (augmented r U) ↔
      ∀ x y : Finset (α ⊕ Fin r) → ℝ, ∃ p : Equiv.Perm (α ⊕ Fin r),
        (∀ j : Fin r, p (.inr j) = .inr j) ∧
          compoundPair (augmented r U) x y ≤ permutationPair p x y := by
  classical
  let K : Matrix (Finset (α ⊕ Fin r)) (Finset (α ⊕ Fin r)) ℝ := compoundEntry (augmented r U)
  let B := Matrix.toBilin' K
  let act := fun (p : Equiv.Perm (α ⊕ Fin r)) => p.finsetCongr
  let w := fun j : Fin r => (j.val : ℝ) + 1
  have hwi : Function.Injective w := by
    intro i j h
    apply Fin.ext
    exact_mod_cast add_right_cancel (show (i.val : ℝ)+1 = (j.val : ℝ)+1 from h)
  have hw0 : ∀ j, w j ≠ 0 := by intro j; dsimp [w]; positivity
  have hl (j : Fin r) (x : Finset (α ⊕ Fin r) → ℝ) : B (Pi.single (tag r j) 1) x = x (tag r j) := by
    change Matrix.toBilin' K _ _ = _
    rw [Matrix.toBilin'_apply', single_dotProduct, one_mul]
    change (∑ i, compoundEntry (augmented r U) (tag r j) i * x i) = _
    simp_rw [tag_row]
    rw [Finset.sum_eq_single (tag r j)]
    · simp
    · intro b _ hb; rw [ite_eq_right hb, zero_mul]
    · simp
  have hr (j : Fin r) (x : Finset (α ⊕ Fin r) → ℝ) : B x (Pi.single (tag r j) 1) = x (tag r j) := by
    change Matrix.toBilin' K _ _ = _
    rw [Matrix.toBilin'_apply', Matrix.mulVec_single_one]
    change (∑ i, x i * compoundEntry (augmented r U) i (tag r j)) = _
    simp_rw [tag_col]
    rw [Finset.sum_eq_single (tag r j)]
    · simp
    · intro b _ hb; rw [ite_eq_right hb, mul_zero]
    · simp
  have h := support_iff_fixing_points B act (tag r) w hwi hw0 hl hr
  have hb (x y) : B x y = compoundPair (augmented r U) x y := Matrix.toBilin'_apply K x y
  have hg (p : Equiv.Perm (α ⊕ Fin r)) (x y) : permForm (act p) x y = permutationPair p x y :=
    permForm_apply _ _ _
  have ht (p : Equiv.Perm (α ⊕ Fin r)) (j : Fin r) :
      act p (tag r j) = tag r j ↔ p (.inr j) = .inr j := by
    change ({Sum.inr j} : Finset (α ⊕ Fin r)).map p.toEmbedding = {Sum.inr j} ↔ _
    simp
  simpa only [RealBilinearSupport, BilinearSupport, hb, hg, ht] using h

/-- Adjoining r identity coordinates exactly replaces one real bilinear support
test by a sum of 2^r old tests with a single shared maximizing permutation.
In fact no unitarity hypothesis is needed for this equivalence. -/
theorem rank_budget_all_matrices (r : ℕ) (U : Matrix α α ℂ) :
    RealBilinearSupport (Matrix.fromBlocks U 0 0 (1 : Matrix (Fin r) (Fin r) ℂ)) ↔
      RankBudgetSupport r U := by
  rw [supports_fixing_tags]
  constructor
  · intro h x y
    let X := fun K : Finset (α ⊕ Fin r) => x K.toRight K.toLeft
    let Y := fun K : Finset (α ⊕ Fin r) => y K.toRight K.toLeft
    obtain ⟨p, hp, hv⟩ := h X Y
    obtain ⟨q, rfl⟩ := fixing_is_lift p hp
    refine ⟨q, ?_⟩
    simpa only [augmented, compoundPair_slices, permutationPair_slices, X, Y,
      Finset.toLeft_disjSum, Finset.toRight_disjSum] using hv
  · intro h x y
    obtain ⟨p, hp⟩ := h (fun S I => x (I.disjSum S)) (fun S J => y (J.disjSum S))
    refine ⟨Equiv.sumCongr p (Equiv.refl _), fun _ => rfl, ?_⟩
    simpa only [augmented, compoundPair_slices, permutationPair_slices] using hp

theorem real_stabilization_rank_budget : RealStabilizationRankBudget := by
  intro n r U _ _
  exact rank_budget_all_matrices r U

end TruthMines.CompoundBilinearConvexity
