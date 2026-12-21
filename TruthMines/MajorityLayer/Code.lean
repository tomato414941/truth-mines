module

public import TruthMines.MajorityLayer.Fourier
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Positivity

/-!
# Linear controls with separated swap patterns

A counting argument suffices. At each nonzero message the average of
the factor which is 4 on zero and 2 on one is exactly 3.
-/

@[expose] public section

namespace TruthMines.MajorityLayer

open Fintype Module

lemma card_bits (n : ℕ) : card (Bits n) = 2 ^ n := by
  rw [card_fun, ZMod.card, card_fin]

variable {r k : ℕ}

abbrev Code (r k : ℕ) := Fin k → Dual Bit (Bits r)

def agree (c : Code r k) (t u : Bits r) : Finset (Fin k) :=
  Finset.univ.filter fun i => c i t = c i u

def Separated (c : Code r k) : Prop :=
  ∀ t u, t ≠ u → (agree c t u).card ≤ 48 * r

private def factor (v : Bits r) (l : Dual Bit (Bits r)) : ℕ :=
  2 * if l v = 0 then 2 else 1

private lemma sum_factor [Fintype (Dual Bit (Bits r))] (v : Bits r) (hv : v ≠ 0) :
    (∑ l : Dual Bit (Bits r), factor v l) = 3 * card (Dual Bit (Bits r)) := by
  have hne : ¬ ∀ i, v i = 0 := fun h => hv (funext h)
  obtain ⟨i,hi⟩ := not_forall.mp hne
  let d : Dual Bit (Bits r) := LinearMap.proj i
  have hd : d v = 1 := (bit_cases (v i)).resolve_left hi
  have hp (l : Dual Bit (Bits r)) : factor v (d + l) + factor v l = 6 := by
    rcases bit_cases (l v) with h | h <;> simp [factor, hd, h, CharTwo.add_self_eq_zero]
  have he := Equiv.sum_comp (Equiv.addLeft d) (factor v)
  have hs : (∑ l : Dual Bit (Bits r), factor v (d+l)) + (∑ l, factor v l) =
      card (Dual Bit (Bits r)) * 6 := by
    rw [← Finset.sum_add_distrib]
    simp only [hp, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  simp only [Equiv.coe_addLeft] at he
  rw [he] at hs
  omega

private def score (v : Bits r) (c : Code r k) : ℕ :=
  ∏ i, factor v (c i)

private lemma sum_score [Fintype (Dual Bit (Bits r))] (v : Bits r) (hv : v ≠ 0) :
    (∑ c : Code r k, score v c) = 3 ^ k * card (Code r k) := by
  let f (_ : Fin k) (l : Dual Bit (Bits r)) := factor v l
  rw [show (∑ c : Code r k, score v c) = ∏ i, ∑ l, f i l from
    (Fintype.prod_sum f).symm]
  simp only [f, sum_factor v hv, Finset.prod_const, Finset.card_univ, card_fin, card_fun, mul_pow]

private lemma score_eq (t u : Bits r) (c : Code r k) :
    score (t-u) c = 2 ^ (k + (agree c t u).card) := by
  unfold score factor
  simp only [map_sub, sub_eq_zero]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_fin, pow_add]
  exact congrArg (2 ^ k * ·) ((Finset.prod_filter (fun i => c i t = c i u)
    (fun _ => (2 : ℕ))).symm.trans (Finset.prod_const _))

private lemma alphabet_estimate (r : ℕ) :
    2 ^ r * 3 ^ (64 * r) < 2 ^ (112 * r + 1) := by
  rw [pow_mul, ← mul_pow, pow_succ 2 (112 * r), pow_mul 2 112 r]
  have h := Nat.pow_le_pow_left (show 2 * 3 ^ 64 ≤ 2 ^ 112 by decide) r
  have hp : 0 < (2 ^ 112 : ℕ) ^ r := by positivity
  omega

theorem separated_exists (r : ℕ) : ∃ c : Code r (64 * r), Separated c := by
  classical
  let := dualFin (Bits r)
  let S := Finset.univ.erase (0 : Bits r)
  have hs : S.card ≤ 2 ^ r := by
    rw [← card_bits]
    exact Finset.card_le_univ S
  have hn : ∀ v ∈ S, v ≠ 0 := fun v hv => (Finset.mem_erase.mp hv).1
  have e : (∑ c : Code r (64*r), ∑ v ∈ S, score v c) <
      ∑ _ : Code r (64*r), 2 ^ (112 * r + 1) := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ _ ∈ S, 3 ^ (64*r) * card (Code r (64*r)) :=
        Finset.sum_congr rfl (fun v hv => sum_score v (hn v hv))
      _ < _ := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, smul_eq_mul, smul_eq_mul,
          ← mul_assoc, mul_comm (card _)]
        exact (Nat.mul_lt_mul_right Fintype.card_pos).mpr
          ((Nat.mul_le_mul_right _ hs).trans_lt (alphabet_estimate r))
  obtain ⟨c,_,hc⟩ := Finset.exists_lt_of_sum_lt e
  refine ⟨c,fun t u htu => ?_⟩
  have hv : t - u ∈ S := Finset.mem_erase.mpr ⟨sub_ne_zero.mpr htu, Finset.mem_univ _⟩
  have hh : score (t-u) c < 2 ^ (112 * r + 1) :=
    lt_of_le_of_lt (Finset.single_le_sum (f := fun v => score v c) (by intros; omega) hv) hc
  rw [score_eq] at hh
  by_contra h
  exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))) hh

end TruthMines.MajorityLayer
