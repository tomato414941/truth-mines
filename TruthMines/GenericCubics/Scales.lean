module

public import TruthMines.GenericCubics.Average

/-! Select a shift length away from the exceptional samples at scale s. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

variable {L X M q r s U H C B : ℕ} {k : ZMod L} {Q : Form}

def Known (k : ZMod L) (R D : ℕ) :=
  ∃ q r : ℕ, 0 < q ∧ q ≤ R ∧ r ≤ q ∧ (residual k q r).natAbs ≤ D

def Exceptional (B X s : ℕ) (k : ZMod L) :=
  X^2 < B*s^29 ∨ Known k (s^11) (B*s^30)

def cutoff (Q : Form) (M : ℕ) := 8192*M*(8*Q.op+1)

lemma cutoff_ge (Q : Form) (hm : 0 < M) :
    8*Q.op+1 ≤ cutoff Q M ∧ 8*M ≤ cutoff Q M := by
  unfold cutoff
  exact ⟨Nat.le_mul_of_pos_left _ (by positivity),
    (Nat.mul_le_mul_right M (show 8 ≤ 8192 by decide)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))⟩

lemma Full.minor [NeZero L] (hQ : Full Q C) (p : Period X (M*X^2) L) (hs : 0 < s)
    (he : ¬Exceptional (cutoff Q M) X s k) :
    ∃ H, 0 < H ∧ H ≤ X ∧ aggregate Q k X (M*X^2) H * (s:ℝ)^90 ≤
      (modBudget C + archBudget Q C) * (H:ℝ)^10 := by
  have hc := cutoff_ge Q p.mpos
  have hB := le_of_not_gt (fun h ↦ he (Or.inl h))
  have hl := (Nat.mul_le_mul_right _ hc.1).trans hB
  have hu : s^10 ≤ X := by
    have hh : (s^10)^2 ≤ X^2 := by
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right hs (by decide : 10*2 ≤ 29)).trans
        ((Nat.le_mul_of_pos_left _ (by positivity)).trans hl)
    by_contra! hx
    exact hh.not_gt (Nat.pow_lt_pow_left hx (by decide))
  obtain ⟨q,r,a⟩ := approximate p (pow_pos hs _) hu k
  rcases le_total (s^11) q with hq|hq
  · have hb : (8*Q.op+1)*s^9*(s^10)^2 ≤ X^2 := by
      rw [mul_assoc,← pow_mul,← pow_add]; exact hl
    have hh := hQ.mod_aggregate a p hs hu hb hq
    refine ⟨s^9,pow_pos hs _,(Nat.pow_le_pow_right hs (by decide)).trans hu,?_⟩
    rw [Nat.cast_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_right (hh.trans
      (le_add_of_nonneg_right (archBudget_nn Q C))) (by positivity)
  have hd : cutoff Q M * s^30 < (residual k q r).natAbs :=
    lt_of_not_ge fun h ↦ he (Or.inr ⟨q,r,a.pos,hq,a.num,h⟩)
  have hX : (8*Q.op+1)*s^20 ≤ X := by
    by_contra! h
    apply hd.not_ge
    apply a.close.trans
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h.le)).trans
      (le_of_eq (by unfold cutoff; ring))
  have hb : (8*Q.op+1)*X*(s^10)^2 ≤ X^2 := by
    rw [mul_right_comm,← pow_mul,sq X]
    exact Nat.mul_le_mul_right X hX
  have hh := hQ.arch_aggregate a p hs hu hq
    ((Nat.mul_le_mul_right _ hc.2).trans hd.le) hb
  exact ⟨X,p.x,le_rfl,hh.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (modBudget_nn C)) (by positivity))⟩

end TruthMines.GenericCubics
