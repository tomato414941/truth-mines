module

public import TruthMines.BinaryRamsey.Rank
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Binary character cancellation on a rectangle
-/

@[expose] public section

namespace TruthMines.BinaryRamsey

open Finset


/-- The real character of a bit. -/
def signBit (z : ZMod 2) : ℝ := if z = 0 then 1 else -1

theorem sign_add (x y : ZMod 2) : signBit (x + y) = signBit x * signBit y := by
  rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl <;>
    simp only [zero_add, add_zero, one_add_one] <;> norm_num [signBit]

theorem sign_distinct {x y : ZMod 2} (h : x ≠ y) : signBit x * signBit y = -1 := by
  rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl <;>
    first | contradiction | norm_num [signBit]

variable {ι : Type*} [Fintype ι]

open Submodule Module

omit [Fintype ι] in
noncomputable def rows (M : Matrix ι ι (ZMod 2)) : Submodule (ZMod 2) (ι → ZMod 2) :=
  span (ZMod 2) (Set.range M.row)

omit [Fintype ι] in
theorem row_mem (M : Matrix ι ι (ZMod 2)) (i : ι) : M.row i ∈ rows M :=
  subset_span (Set.mem_range_self i)

variable {M : Matrix ι ι (ZMod 2)} {X Y : Finset ι}

open scoped Classical in
theorem rows_card (M : Matrix ι ι (ZMod 2)) : Fintype.card (rows M) = 2 ^ M.rank := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, Matrix.rank_eq_finrank_span_row]
  rfl

open scoped Classical in
theorem cancel_pair {j k : ι} (h : M.col j ≠ M.col k) :
    ∑ r : rows M, signBit (r.val j) * signBit (r.val k) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, M i j ≠ M i k := by
    by_contra! he
    exact h (funext he)
  let w : rows M := ⟨M.row i, row_mem M i⟩
  let f : rows M → ℝ := fun r => signBit (r.val j) * signBit (r.val k)
  have he (r : rows M) : f (r + w) = -f r := by
    change signBit (r.val j + M i j) * signBit (r.val k + M i k) = - (signBit (r.val j) * signBit (r.val k))
    rw [sign_add, sign_add, mul_mul_mul_comm, sign_distinct hi, mul_neg_one]
  have e : (∑ r, f (r+w)) = ∑ r, f r := Equiv.sum_comp (Equiv.addRight w) f
  simp_rw [he, sum_neg_distrib] at e
  change (∑ r, f r) = 0
  linarith

/-- Maximum number of repetitions of a label in a set. -/
def Thin {β : Type*} [DecidableEq β] (g : ι → β) (X : Finset ι) (u : ℝ) : Prop :=
  ∀ x ∈ X, ((X.filter fun y => g y = g x).card : ℝ) ≤ u

open scoped Classical in
theorem sum_squares (M : Matrix ι ι (ZMod 2)) (Y : Finset ι) {u : ℝ}
    (h : Thin M.col Y u) :
    ∑ r : rows M, (∑ j ∈ Y, signBit (r.val j)) ^ 2 ≤
      (Y.card : ℝ) * u * 2 ^ M.rank := by
  let f : rows M → ι → ℝ := fun r j => signBit (r.val j)
  have e (j k : ι) :
      ∑ r : rows M, f r j * f r k ≤
        (if M.col k = M.col j then 1 else 0 : ℝ) * 2 ^ M.rank := by
    split
    · have hcard : (Fintype.card (rows M) : ℝ) = 2 ^ M.rank := by exact_mod_cast rows_card M
      rw [one_mul, ← hcard]
      refine (sum_le_sum (g := fun _ => (1 : ℝ)) ?_).trans ?_
      · intro r _
        unfold f signBit
        split_ifs <;> norm_num
      · simp
    · next hn =>
        unfold f
        rw [cancel_pair (Ne.symm hn), zero_mul]
  change (∑ r : rows M, (∑ j ∈ Y, f r j) ^ 2) ≤ _
  simp_rw [pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _j ∈ Y, u * 2 ^ M.rank := by
      apply sum_le_sum
      intro j hj
      rw [sum_comm]
      refine (sum_le_sum fun k _ => e j k).trans ?_
      rw [← sum_mul, sum_boole]
      exact mul_le_mul_of_nonneg_right (h j hj) (by positivity)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_assoc]

open scoped Classical in
theorem thin_sum_squares (M : Matrix ι ι (ZMod 2)) (X : Finset ι)
    {u : ℝ} (hu : 0 ≤ u) (h : Thin M.row X u) (f : rows M → ℝ) :
    (∑ i ∈ X, f ⟨M.row i, row_mem M i⟩ ^ 2) ≤ u * ∑ r, f r ^ 2 := by
  let g : ι → rows M := fun i => ⟨M.row i, row_mem M i⟩
  change (∑ i ∈ X, f (g i) ^ 2) ≤ _
  rw [← sum_fiberwise X g (fun i => f (g i) ^ 2), mul_sum]
  apply sum_le_sum
  intro r _
  have hm : ((X.filter fun i => g i = r).card : ℝ) ≤ u := by
    by_cases hne : (X.filter fun i => g i = r).Nonempty
    · obtain ⟨i,hi⟩ := hne
      obtain ⟨hiX,e⟩ := mem_filter.mp hi
      refine le_trans ?_ (h i hiX)
      apply Nat.cast_le.mpr
      apply card_le_card
      intro j hj
      obtain ⟨hjX,ej⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hjX, congrArg Subtype.val (ej.trans e.symm)⟩
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]
      exact hu
  calc
    _ = ∑ _i ∈ X.filter (fun i => g i = r), f r ^ 2 := by
      apply sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)

/-- The discrepancy includes repeated rows and repeated columns on both sides.
The two multiplicity bounds refer just to the specified rectangle. -/
theorem rectangle (M : Matrix ι ι (ZMod 2)) (X Y : Finset ι) {u : ℝ}
    (hu : 0 ≤ u) (hr : Thin M.row X u) (hc : Thin M.col Y u) :
    (∑ i ∈ X, ∑ j ∈ Y, signBit (M i j)) ^ 2 ≤
      (X.card : ℝ) * (u * (Y.card * u * 2 ^ M.rank)) := by
  classical
  let f : rows M → ℝ := fun r => ∑ j ∈ Y, signBit (r.val j)
  have hs := sum_mul_sq_le_sq_mul_sq X (fun _ => (1 : ℝ))
    (fun i => f ⟨M.row i, row_mem M i⟩)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hs
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (thin_sum_squares M X hu hr f).trans
    (mul_le_mul_of_nonneg_left (sum_squares M Y hc) hu)

end TruthMines.BinaryRamsey
