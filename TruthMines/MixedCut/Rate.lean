module

public import TruthMines.MixedCut.Averages
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Order.Ring.Pow

/-!
# The rates before and after binary differencing
-/

@[expose] public section

noncomputable section

namespace TruthMines.MixedCut

open Finset

open scoped BigOperators

variable {d n r b : ℕ}

def rate (r d : ℕ) : ℝ := 1 - 1 / (block r d : ℝ)

theorem block_one (r : ℕ) (hd : 1 ≤ d) : 1 ≤ (block r d : ℝ) := by
  exact_mod_cast show 1 ≤ block r d by unfold block; exact Nat.succ_le_of_lt (by positivity)

theorem rate_nonneg (r : ℕ) (hd : 1 ≤ d) : 0 ≤ rate r d := by
  have h := block_one r hd
  unfold rate
  exact sub_nonneg.mpr ((div_le_iff₀ (by linarith : (0:ℝ) < block r d)).mpr (by linarith))

theorem rate_le (r d : ℕ) : rate r d ≤ 1 := by
  unfold rate
  exact sub_le_self _ (by positivity)

theorem next_rate (r d : ℕ) : (rate r d + 1)/2 ≤ rate (r+1) d ^ 2 := by
  have h : block (r+1) d = 4 * block r d := by unfold block; rw [pow_succ]; ring
  unfold rate
  rw [h, Nat.cast_mul, Nat.cast_ofNat, mul_comm (4:ℝ), div_mul_eq_div_div]
  nlinarith [sq_nonneg (1 / (block r d : ℝ))]

theorem block_floor (hL : 1 ≤ d) (n : ℕ) :
    (31/32:ℝ)^(n / (2*(16*5*(2*d))^2)) ≤ 2 * rate 0 d ^ n := by
  let L := 2*(16*5*(2*d))^2
  have hl : 0 < L := by unfold L; positivity
  have hl' : (0:ℝ) < L := by positivity
  have hb : block 0 d = 32 * L := by unfold block L; ring
  have hh := rate_nonneg 0 hL
  have ha : -(2:ℝ) ≤ -(1/(block 0 d:ℝ)) := by unfold rate at hh; linarith
  have hp : (31/32:ℝ) ≤ rate 0 d ^ L := by
    unfold rate
    rw [sub_eq_add_neg]
    apply le_trans _ (one_add_mul_le_pow ha L)
    have hev : (block 0 d:ℝ) = 32*(L:ℝ) := by exact_mod_cast hb
    rw [hev]
    field_simp
    linarith
  have hn : n ≤ L * (n/L+1) := by
    rw [mul_add, mul_one]
    have h1 := Nat.div_add_mod n L
    have h2 := Nat.mod_lt n hl
    omega
  have hq := (pow_le_pow_left₀ (by norm_num) hp (n/L+1)).trans
    ((pow_mul _ _ _).symm.le.trans (pow_le_pow_of_le_one hh (rate_le _ _) hn))
  change (31/32:ℝ)^(n/L) ≤ _
  rw [pow_succ] at hq
  linarith [show (0:ℝ) ≤ (31/32:ℝ)^(n/L) by positivity]

theorem size_mean (n : ℕ) (z : ℝ) :
    (𝔼 y : Point n, z^y.card) = ((z+1)/2)^n := by
  have h := sum_pow_mul_eq_add_pow z 1 (univ : Point n)
  simp only [powerset_univ, one_pow, mul_one, card_univ, Fintype.card_fin] at h
  rw [Fintype.expect_eq_sum_div_card, h, card_point, Nat.cast_pow, Nat.cast_ofNat, div_pow]


end TruthMines.MixedCut
