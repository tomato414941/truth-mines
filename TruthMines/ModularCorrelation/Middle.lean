module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Elementary binomial estimates around a square central index
-/

@[expose] public section

noncomputable section

namespace TruthMines.ModularCorrelation

open Finset

private lemma central_squared (n : ℕ) (hn : 1 ≤ n) :
    (4^n)^2 ≤ 4*n*(Nat.centralBinom n)^2 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
    calc
      (n+1) * (4^(n+1))^2 = (n+1)*16*(4^n)^2 := by ring
      _ ≤ (n+1)*16*(4*n*(Nat.centralBinom n)^2) := Nat.mul_le_mul_left _ ih
      _ ≤ 4 * (2*(2*n+1)*Nat.centralBinom n)^2 := by
        nlinarith [Nat.zero_le ((Nat.centralBinom n)^2)]
      _ = _ := by rw [← Nat.succ_mul_centralBinom_succ,Nat.succ_eq_add_one]; ring

private lemma central_square (v : ℕ) (hv : 1 ≤ v) :
    2^(2*(v^2)) ≤ 2*v*Nat.centralBinom (v^2) := by
  have h := central_squared (v^2) (by exact Nat.one_le_pow _ _ hv)
  have heq : (2*v*Nat.centralBinom (v^2))^2 = 4*v^2*(Nat.centralBinom (v^2))^2 := by
    ring
  rw [← heq] at h
  rw [pow_mul,show (2:ℕ)^2 = 4 by rfl]
  exact le_of_not_gt fun hl => (not_le.mpr (Nat.pow_lt_pow_left hl (by decide : 2 ≠ 0))) h

private lemma step_gap (n k r : ℕ) (hk : k < n) (hr : n ≤ k+r) :
    n*(2*n).choose (k+1) ≤ n*(2*n).choose k + 2*r*Nat.centralBinom n := by
  have h := Nat.choose_succ_right_eq (2*n) k
  have h1 := Nat.choose_le_middle k (2*n)
  have h2 := Nat.choose_le_middle (k+1) (2*n)
  rw [show 2*n/2=n by omega] at h1 h2
  rw [Nat.centralBinom_eq_two_mul_choose]
  calc
    _ = (2*n).choose (k+1)*(k+1) + (2*n).choose (k+1)*(n-(k+1)) := by
      rw [← Nat.mul_add,Nat.add_sub_of_le hk, Nat.mul_comm]
    _ ≤ (2*n).choose k*(n+r) + (2*n).choose n*r := by
      rw [h]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul h2 (by omega))
    _ ≤ _ := by nlinarith [Nat.mul_le_mul_right r h1]

private lemma many_steps (n k r t : ℕ) (hr : n ≤ k+r) (ht : k+t ≤ n) :
    n*(2*n).choose (k+t) ≤ n*(2*n).choose k + t*(2*r*Nat.centralBinom n) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc, Nat.succ_mul t, ← Nat.add_assoc]
    exact (step_gap n (k+t) r (by omega) (by omega)).trans
      (Nat.add_le_add_right (ih (by omega)) _)

lemma near_middle {v k r : ℕ} (hv : 1 ≤ v) (hk : k ≤ v^2)
    (hr : v^2 ≤ k+r) (hclose : 4*r^2 ≤ v^2) :
    2^(2*(v^2)) ≤ 4*v*(2*(v^2)).choose k := by
  let n := v^2
  have hn : 0 < n := by unfold n; positivity
  have hk' : k ≤ n := hk
  have he := many_steps n k r (n-k) hr (by omega)
  rw [Nat.add_sub_of_le hk',← Nat.centralBinom_eq_two_mul_choose] at he
  have hkr : (n-k)* (2*r*Nat.centralBinom n) ≤ r*(2*r*Nat.centralBinom n) :=
    Nat.mul_le_mul_right _ (by unfold n; omega)
  have hh : 4*r^2 ≤ n := hclose
  have hl : Nat.centralBinom n ≤ 2*(2*n).choose k := by
    apply Nat.le_of_mul_le_mul_left _ hn
    nlinarith [Nat.mul_le_mul_right (Nat.centralBinom n) hh]
  calc
    _ ≤ 2*v*Nat.centralBinom n := central_square v hv
    _ ≤ 2*v*(2*(2*n).choose k) := Nat.mul_le_mul_left _ hl
    _ = 4*v*(2*n).choose k := by ring

end TruthMines.ModularCorrelation
