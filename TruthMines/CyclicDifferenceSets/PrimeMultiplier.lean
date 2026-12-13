import TruthMines.Core.GroupRingFrobenius
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Prime-order multiplier

For a difference set of prime order `n = k - l`, with `l < n`, the classical multiplier
argument is particularly short. Compute the mixed difference counts in the group
algebra of characteristic `n` (`TruthMines.Core.AbelianGroupRing G (ZMod n)`), then use their
average to detect a translate.
-/

namespace TruthMines.CyclicDifferenceSets

open Finset TruthMines.Core
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {D : Finset G} {k l n : ℕ}

/-- The number of ordered pairs `(x,y)` of elements of `D` with `f x - y = t`.
For each first entry there is just one possible second entry, `f x - t`. -/
def mixed (D : Finset G) (f : G → G) (t : G) : ℕ :=
  (D.filter fun x => f x - t ∈ D).card

/-- A `k`-set with every nonzero difference occurring exactly `l` times. -/
structure IsDifferenceSet (D : Finset G) (k l : ℕ) : Prop where
  card : D.card = k
  diff : ∀ t : G, t ≠ 0 → mixed D id t = l

theorem IsDifferenceSet.count (hd : IsDifferenceSet D k l) (t : G) :
    mixed D id t = if t = 0 then k else l := by
  by_cases ht : t = 0
  · simp [ht, mixed, hd.card]
  · simp [ht, hd.diff t ht]

private lemma total [Fintype G] (D : Finset G) (f : G → G) :
    ∑ t, mixed D f t = D.card ^ 2 := by
  simp only [mixed, card_filter]
  rw [sum_comm]
  have h (x : G) : (∑ t : G, if f x - t ∈ D then 1 else 0 : ℕ) = D.card := by
    refine ((Equiv.subLeft (f x)).sum_comp (fun y => if y ∈ D then 1 else 0)).trans ?_
    simp
  simp only [h, sum_const, smul_eq_mul, sq]

private lemma mixed_mod [Fintype G] [Fact n.Prime] (hd : IsDifferenceSet D k l)
    (hk : k = n + l) (t : G) :
    (mixed D (fun x => n • x) t : ZMod n) = (l : ZMod n) := by
  let A : AbelianGroupRing G (ZMod n) := ∑ x ∈ D, AbelianGroupRing.single x (1 : ZMod n)
  let B : AbelianGroupRing G (ZMod n) := ∑ y ∈ D, AbelianGroupRing.single (-y) (1 : ZMod n)
  have hc (j : ℕ) (u : G) : (A ^ (j + 1) * B).fn u = (l : ZMod n) ^ (j + 1) := by
    induction j generalizing u with
    | zero =>
      rw [pow_one, pow_one]
      have hmul := AbelianGroupRing.sum_single_mul_sum_single_neg_fn (R := ZMod n) D id u
      change (A * B).fn u = _
      dsimp only [A, B]
      change ((∑ x ∈ D, AbelianGroupRing.single (id x) (1 : ZMod n)) *
        (∑ y ∈ D, AbelianGroupRing.single (-y) (1 : ZMod n))).fn u = _
      rw [hmul]
      change (mixed D id u : ZMod n) = _
      rw [hd.count u]
      split <;> simp [hk]
    | succ j ih =>
      rw [pow_succ' A, mul_assoc]
      have step (X : AbelianGroupRing G (ZMod n)) :
          (A * X).fn u = ∑ x ∈ D, X.fn (u - x) := by
        dsimp only [A]
        rw [Finset.sum_mul, AbelianGroupRing.sum_fn]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [AbelianGroupRing.mul_fn, TruthMines.Core.groupConv,
          AbelianGroupRing.single_fn, ite_mul, one_mul, zero_mul]
        simp
      simp only [step, ih, sum_const, nsmul_eq_mul, hd.card, hk, Nat.cast_add, ZMod.natCast_self,
        zero_add]
      rw [pow_succ' _ (j + 1)]
  have hn : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.Prime.pos Fact.out)
  have he := hc (n - 1) t
  rw [hn, ZMod.pow_card] at he
  dsimp only [A, B] at he
  rw [AbelianGroupRing.sum_single_pow_charP (R := ZMod n) D,
    AbelianGroupRing.sum_single_mul_sum_single_neg_fn] at he
  exact he

/-- The first multiplier argument for prime order, in any finite abelian group. -/
theorem IsDifferenceSet.prime_multiplier [Fintype G] (hd : IsDifferenceSet D k l)
    [Fact n.Prime] (hk : k = n + l) (hl : l < n) :
    ∃ t : G, ∀ x ∈ D, n • x - t ∈ D := by
  have h : ∃ t : G, l < mixed D (fun x => n • x) t := by
    by_contra! h
    have le : ∑ t, mixed D (fun x => n • x) t < ∑ t, mixed D id t := by
      apply sum_lt_sum
      · intro t _
        rw [hd.count]
        split <;> specialize h t <;> omega
      · refine ⟨0, mem_univ _, ?_⟩
        simp only [hd.count, ↓reduceIte]
        specialize h 0
        omega
    rw [total, total] at le
    exact (lt_irrefl _ le)
  obtain ⟨t, ht⟩ := h
  have hc := (ZMod.natCast_eq_natCast_iff _ _ _).mp (mixed_mod hd hk t)
  change mixed D (fun x => n • x) t % n = l % n at hc
  rw [Nat.mod_eq_of_lt hl] at hc
  have hn : n ≤ mixed D (fun x => n • x) t := by
    by_contra! hh
    rw [Nat.mod_eq_of_lt hh] at hc
    omega
  have hm := Nat.mod_add_div (mixed D (fun x => n • x) t) n
  have hpos := Nat.div_pos hn (Nat.Prime.pos (Fact.out : n.Prime))
  have hb := Nat.le_mul_of_pos_right n hpos
  refine ⟨t, card_filter_eq_iff.mp (le_antisymm (card_filter_le _ _) ?_)⟩
  change D.card ≤ mixed D (fun x => n • x) t
  rw [hd.card]
  omega

end TruthMines.CyclicDifferenceSets
