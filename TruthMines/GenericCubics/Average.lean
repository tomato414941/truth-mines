module

public import TruthMines.GenericCubics.ArchScore
public import TruthMines.GenericCubics.Contents

/-! Average over shifts at the two scales dictated by the denominator. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

variable {L X M q r s U H C : ℕ} {k : ZMod L} {Q : Form}

def aggregate (Q : Form) (k : ZMod L) (X T H : ℕ) :=
  ∑ h ∈ cube (α := I) H, score k (Q.mixed h) X T

def modBudget (C : ℕ) := (3:ℝ)^9 + factor * modCost C * 3^11

def archBudget (Q : Form) (C : ℕ) := (3:ℝ)^19 + 3^10 * (factor * archCost Q C)

lemma modBudget_nn (C : ℕ) : 0 ≤ modBudget C := by
  have := factor_nn
  unfold modBudget modCost
  positivity

lemma archBudget_nn (Q : Form) (C : ℕ) : 0 ≤ archBudget Q C := by
  have := factor_nn
  have := archCost_nn Q C
  unfold archBudget
  positivity

lemma Full.mod_aggregate [NeZero L] (hQ : Full Q C) (a : Approx k M X (s^10) q r)
    (p : Period X (M*X^2) L) (hs : 0 < s) (hu : s^10 ≤ X)
    (hB : (8*Q.op+1)*s^9*(s^10)^2 ≤ X^2) (hq : s^11 ≤ q) :
    aggregate Q k X (M*X^2) (s^9) ≤ modBudget C := by
  let t := cube (α := I) (s^9)
  calc
    _ ≤ ∑ h ∈ t, ((if h = 0 then (3:ℝ)^9 else 0) +
        factor * price C (s^10) (content h) q) := by
      apply sum_le_sum
      intro h hh
      split
      · exact (score_trivial p.x).trans
          (le_add_of_nonneg_right (mul_nonneg factor_nn (price_nn _ _ _ _)))
      next hn =>
        rw [zero_add]
        exact hQ.mod_score a p (pow_pos hs _) hu hB hn (mem_cube.mp hh)
    _ ≤ _ := by
      rw [sum_add_distrib,modBudget]
      apply add_le_add
      · rw [sum_ite_eq']
        split <;> norm_num
      simp only [price,← mul_sum]
      rw [mul_assoc]
      have h := factor_nn
      have hm : 0 ≤ modCost C := by unfold modCost; positivity
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (content_average hs hq) hm) h

lemma short_card (hs : 0 < s) (hu : s^9 ≤ X) :
    (#(cube (α := I) (X/s^9)):ℝ) * (s:ℝ)^90 ≤ 3^10 * (X:ℝ)^10 := by
  have hv := pow_pos hs 9
  have hh := shift_card (Nat.div_pos hu hv)
  have he : #(cube (α := I) (X/s^9)) * s^90 ≤ 3^10 * X^10 := by
    apply (Nat.mul_le_mul_right _ hh).trans
    rw [show 90=9*10 by decide,pow_mul,mul_assoc,← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) _)
  exact_mod_cast he

lemma Full.arch_aggregate [NeZero L] (hQ : Full Q C) (a : Approx k M X (s^10) q r)
    (p : Period X (M*X^2) L) (hs : 0 < s) (hu : s^10 ≤ X)
    (hq : q ≤ s^11) (hd : 8*M*s^30 ≤ (residual k q r).natAbs)
    (hB : (8*Q.op+1)*X*(s^10)^2 ≤ X^2) :
    aggregate Q k X (M*X^2) X * (s:ℝ)^90 ≤ archBudget Q C * (X:ℝ)^10 := by
  let t := cube (α := I) X
  let a' := cube (α := I) (X/s^9)
  let d := factor * (archCost Q C / (↑(s^10):ℝ)^9)
  have hd' : 0 ≤ d := mul_nonneg factor_nn (div_nonneg (archCost_nn _ _) (by positivity))
  have hh : aggregate Q k X (M*X^2) X ≤ ∑ h ∈ t, ((if h ∈ a' then (3:ℝ)^9 else 0) + d) := by
    apply sum_le_sum
    intro h hm
    split
    · exact (score_trivial p.x).trans (le_add_of_nonneg_right hd')
    next hn =>
      rw [zero_add]
      apply hQ.arch_score a p hs hu hq hd hB _ (mem_cube.mp hm)
      by_contra! hlt
      exact hn (mem_cube.mpr ((Nat.le_div_iff_mul_le (pow_pos hs 9)).mpr
        (by rw [mul_comm]; exact hlt.le)))
  apply (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (s:ℝ)^90)).trans
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    add_mul,archBudget,add_mul]
  apply add_le_add
  · have hs' := (Nat.pow_le_pow_right hs (show 9 ≤ 10 by decide)).trans hu
    have hc : (#(t.filter (· ∈ a')):ℝ) ≤ #a' := by
      exact_mod_cast card_le_card (show t.filter (· ∈ a') ⊆ a' from fun _ h ↦ (mem_filter.mp h).2)
    calc
      _ = 3^9 * ((#(t.filter (· ∈ a')):ℝ) * s^90) := by ring
      _ ≤ 3^9 * (3^10 * (X:ℝ)^10) := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hc (by positivity)).trans (short_card hs hs')) (by positivity)
      _ = _ := by ring
  · have hc : (#t:ℝ) ≤ 3^10 * (X:ℝ)^10 := by exact_mod_cast shift_card p.x
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hd') (by positivity)).trans
    unfold d
    rw [Nat.cast_pow,← pow_mul]
    exact le_of_eq (by field_simp)

end TruthMines.GenericCubics
