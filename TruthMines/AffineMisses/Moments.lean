module

public import TruthMines.AffineMisses.Middle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted moments on the affine group
-/

@[expose] public section

namespace AffineMisses

open Finset Polynomial
noncomputable section

variable {p : ℕ} [Fact p.Prime]


/-- All invertible affine maps a ↦ v - u*a with image of A disjoint from B. -/
def misses (A B : Finset (ZMod p)) : Finset (ZMod p × ZMod p) :=
  univ.filter fun z => z.1 ≠ 0 ∧ ∀ a ∈ A, z.2 - z.1 * a ∉ B

abbrev Pair (p : ℕ) := ZMod p × ZMod p

def lines (S : Finset (Pair p)) (z : Pair p) : ZMod p :=
  ∏ t ∈ S, (z.2 - z.1 * t.1 - t.2)

private def top (S : Finset (Pair p)) : (ZMod p)[X] :=
  ∏ t ∈ S, (X - C t.1)

private lemma power_sum : ∑ x : ZMod p, x ^ (p-1) = -1 := by
  have hp := (Fact.out : p.Prime).one_lt
  rw [← sum_erase_add _ _ (mem_univ 0), zero_pow (by omega : p-1 ≠ 0), add_zero]
  rw [sum_congr rfl (g := fun _ => (1 : ZMod p))
    (fun x hx => ZMod.pow_card_sub_one_eq_one (mem_erase.mp hx).1)]
  simp [card_erase_of_mem, ZMod.card, Nat.cast_sub hp.le]

private lemma low {i : ℕ} (hi : i < p-1) : ∑ x : ZMod p, x ^ i = 0 :=
  FiniteField.sum_pow_lt_card_sub_one _ i (by rwa [ZMod.card])

private lemma grid (S : Finset (Pair p)) (i j : ℕ)
    (hd : S.card + i + j ≤ 2*(p-1)) :
    ∑ z : Pair p, z.1 ^ i * z.2 ^ j * lines S z =
      if S.card + i + j = 2*(p-1) then (top S * X ^ j).coeff (p-1) else 0 := by
  induction S using Finset.induction_on generalizing i j with
  | empty =>
    simp only [card_empty,zero_add] at hd ⊢
    rw [← univ_product_univ,sum_product]
    simp only [lines,top,prod_empty,mul_one,one_mul,← mul_sum,← sum_mul,coeff_X_pow]
    by_cases hj : j = p-1
    · subst j
      rw [power_sum]
      by_cases hi : i = p-1
      · rw [hi,power_sum,ite_eq_left (by omega : p-1+(p-1)=2*(p-1))]
        simp
      · rw [low (by omega : i < p-1), zero_mul, ite_eq_right (by omega)]
    · rw [ite_eq_right (Ne.symm hj),ite_self]
      rcases (by omega : i < p-1 ∨ j < p-1) with hi|hj'
      · rw [low hi,zero_mul]
      · rw [low hj',mul_zero]
  | @insert t S ht ih =>
    rw [card_insert_of_notMem ht] at hd ⊢
    have e : ∑ z : Pair p, z.1 ^ i * z.2 ^ j * lines (insert t S) z =
        (∑ z : Pair p, z.1 ^ i * z.2 ^ (j+1) * lines S z) -
        t.1 * (∑ z : Pair p, z.1 ^ (i+1) * z.2 ^ j * lines S z) -
        t.2 * (∑ z : Pair p, z.1 ^ i * z.2 ^ j * lines S z) := by
      rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
      refine sum_congr rfl fun z _ => ?_
      simp only [lines, prod_insert ht, pow_succ]
      ring
    rw [e, ih i (j+1) (by omega), ih (i+1) j (by omega), ih i j (by omega),
      ite_eq_right (by omega : S.card + i + j ≠ 2*(p-1)), mul_zero, sub_zero,
      show S.card + i + (j+1) = S.card + 1 + i + j by omega,
      show S.card + (i+1) + j = S.card + 1 + i + j by omega]
    split
    · rw [show top (insert t S) = (X-C t.1) * top S from prod_insert ht,
        show (X-C t.1) * top S * X^j = top S * X^(j+1) - C t.1 * (top S * X^j) by ring,
        coeff_sub,coeff_C_mul]
    · ring

def weight (A B : Finset (ZMod p)) (z : Pair p) : ZMod p :=
  z.1 * lines (A ×ˢ B) z

lemma on_misses (A B : Finset (ZMod p)) (z : Pair p) :
    z ∈ misses A B ↔ weight A B z ≠ 0 := by
  simp only [misses,mem_filter,mem_univ,true_and,weight,lines,mul_ne_zero_iff,
    prod_ne_zero_iff,mem_product,sub_ne_zero]
  constructor
  · rintro ⟨hz,h⟩
    refine ⟨hz, ?_⟩
    rintro ⟨a,b⟩ ⟨ha,hb⟩ he
    change z.2 - z.1 * a = b at he
    exact h a ha (he.symm ▸ hb)
  · rintro ⟨hz,h⟩
    exact ⟨hz,fun a ha hb => h (a,_) ⟨ha,hb⟩ rfl⟩

lemma moment (A B : Finset (ZMod p)) (i j : ℕ)
    (hd : A.card * B.card + 1 + i + j ≤ 2*(p-1)) :
    ∑ z ∈ misses A B, weight A B z * (z.1^i * z.2^j) =
      if A.card * B.card + 1 + i + j = 2*(p-1)
      then (rootsPoly A ^ B.card * X ^ j).coeff (p-1) else 0 := by
  have ht : top (A ×ˢ B) = rootsPoly A ^ B.card := by
    rw [top, prod_product, rootsPoly, ← prod_pow]
    simp
  rw [sum_subset (subset_univ (misses A B)) (fun z _ hz => by
    rw [on_misses,not_ne_iff] at hz
    rw [hz,zero_mul])]
  have hg := grid (A ×ˢ B) (1+i) j (by rw [card_product]; omega)
  rw [card_product,ht, ← add_assoc (A.card * B.card)] at hg
  apply Eq.trans _ hg
  refine sum_congr rfl fun z _ => ?_
  unfold weight
  ring

end

end AffineMisses
