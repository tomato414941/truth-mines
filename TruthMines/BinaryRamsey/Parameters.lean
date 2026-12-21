module

public import TruthMines.BinaryRamsey.Scale
public import TruthMines.BinaryRamsey.Short
public import Mathlib.Data.Nat.Log

/-!
# Dyadic estimates for the two alternatives
-/

@[expose] public section

namespace TruthMines.BinaryRamsey

open Finset


/-- A dyadic upper bound for the rank, with room for the logarithmic prefix. -/
structure Large (d m : ℕ) : Prop where
  log_min : 24 ≤ m
  room : 4096 * m * m ≤ d
  upper : d + 1 ≤ 2^m

theorem dyadic_room {l : ℕ} (hl : 24 ≤ l) : 4096 * (l+1) * (l+1) ≤ 2^l := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ l hl ih =>
    rw [pow_succ]
    nlinarith [Nat.mul_self_le_mul_self hl]

theorem exists_large {d : ℕ} (hd : 2^24 ≤ d) : ∃ m, Large d m := by
  have hl : 24 ≤ Nat.log 2 d := Nat.le_log_of_pow_le (by decide) hd
  refine ⟨Nat.log 2 d + 1, by omega,
    (dyadic_room hl).trans (Nat.pow_log_le_self _ (by omega)), ?_⟩
  exact Nat.lt_pow_succ_log_self (by decide) _

def prefixSize (m : ℕ) := 64*m

def prefixCost (m : ℕ) := (m+3)*prefixSize m + (12*m+2)

def copyCost (d m : ℕ) := (d+1)/2 + 12*m

noncomputable def slack (m : ℕ) : ℝ := 1 / 2^(4*m)

noncomputable def threshold (d m : ℕ) (n : ℝ) : ℝ := n / 2^copyCost d m

theorem slack_pos (m : ℕ) : 0 < slack m := by unfold slack; positivity

theorem slack_cube (m : ℕ) : slack m ^ 3 = 1 / (2 : ℝ)^(12*m) := by
  unfold slack
  rw [div_pow, one_pow, ← pow_mul, show 4*m*3 = 12*m by omega]

namespace Large

variable {d m : ℕ} (h : Large d m)

include h

theorem room_linear : 4096 * m ≤ d := by
  have hm := h.log_min
  exact le_trans (show 4096 * m ≤ 4096 * m * m by nlinarith) h.room

theorem prefix_range : 0 < prefixSize m ∧ prefixSize m ≤ d := by
  unfold prefixSize
  have := h.room_linear
  have := h.log_min
  omega

theorem prefix_price : 4 * prefixCost m ≤ d := by
  refine le_trans ?_ h.room
  unfold prefixCost prefixSize
  have := h.log_min
  nlinarith

theorem copy_price : 2 * (copyCost d m + 2) ≤ d + 25*m := by
  unfold copyCost
  have := h.log_min
  omega

theorem copy_le : copyCost d m + 2 ≤ d := by
  have := h.room_linear
  have := h.copy_price
  omega

theorem cost_le {a l : ℕ} (e : prefixSize m + l = d + a) :
    prefixCost m * prefixSize m + (copyCost d m + 2)*l ≤ fee d a := by
  have hp := Nat.mul_le_mul_right (prefixSize m) h.prefix_price
  have hc := Nat.mul_le_mul_right l h.copy_price
  have hm := h.log_min
  have hd := h.room_linear
  have he := congrArg (fun t => (d + 25*m)*t) e
  change (d+25*m)*(prefixSize m+l) = (d+25*m)*(d+a) at he
  unfold prefixSize at hp he ⊢
  have ha := Nat.mul_le_mul_right a (show 25*m ≤ d by omega)
  have hb := Nat.mul_le_mul_left d (show 1 ≤ m by omega)
  nlinarith only [hp,hc,he,ha,hb,fee_twice d a, Nat.zero_le (m*m)]

theorem branch_le : branch d ≤ (2 : ℝ) ^ (m+3) := by
  have hu : (d : ℝ) + 1 ≤ 2^m := by exact_mod_cast h.upper
  rw [pow_add]
  unfold branch
  nlinarith [(Nat.cast_nonneg (α := ℝ) d)]

theorem prefix_budget {n : ℝ} (hn : 0 ≤ n) :
    4 * (n / 2 ^ prefixCost m * branch d ^ prefixSize m) ≤ slack m ^ 3 * n := by
  have hb : 0 ≤ branch d := by unfold branch; positivity
  calc
    _ ≤ 4 * (n / 2 ^ prefixCost m * ((2 : ℝ) ^ (m+3)) ^ prefixSize m) := by
      gcongr
      exact h.branch_le
    _ = _ := by
      rw [slack_cube, ← pow_mul, prefixCost, pow_add (2 : ℝ) ((m+3)*prefixSize m),
        pow_add (2 : ℝ) (12*m)]
      field_simp
      ring

theorem prefix_fits {a : ℕ} {n : ℝ} (hn : reserve d a ≤ n) :
    1 ≤ n / 2 ^ prefixCost m := by
  have hd := h.prefix_price
  have hk : 1 ≤ d+a := by have := h.log_min; have := h.room_linear; omega
  rw [le_div_iff₀ (by positivity), one_mul]
  refine le_trans ?_ ((reserve_le (d := d) (a := a)).trans hn)
  exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (show prefixCost m ≤ d by omega)).trans
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hk))

theorem threshold_large {a : ℕ} {n : ℝ} (hn : reserve d a ≤ n) :
    4 * ((d+a : ℕ) : ℝ) ≤ threshold d m n := by
  unfold threshold
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ ((reserve_le (d := d) (a := a)).trans hn)
  rw [mul_comm 4, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ = (2 : ℝ) ^ (copyCost d m + 2) := by rw [pow_add]; ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) h.copy_le

theorem slack_small : 4 * ((d : ℝ)+1)^3 * slack m ≤ 1 := by
  have hu : (d : ℝ) + 1 ≤ 2^m := by exact_mod_cast h.upper
  have hm : 4 ≤ (2 : ℝ)^m := by
    have : 2 ≤ m := by have := h.log_min; omega
    exact le_trans (by norm_num : (4 : ℝ) ≤ 2^2) (pow_le_pow_right₀ (by norm_num) this)
  unfold slack
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul, mul_comm 4 m, pow_mul]
  calc
    _ ≤ (2:ℝ)^m * (2^m)^3 := by gcongr
    _ = _ := by ring

theorem slack_quarter : 4 * slack m ≤ 1 := by
  have he : 1 ≤ ((d : ℝ)+1)^3 := one_le_pow₀ (by simp)
  have hh := mul_le_mul_of_nonneg_right he (slack_pos m).le
  linarith [h.slack_small]

theorem enough {a : ℕ} {n : ℝ} (hn : reserve d a ≤ n) :
    1 ≤ slack m * n := by
  have hd := h.room_linear
  have hk : 1 ≤ d+a := by have := h.log_min; omega
  unfold slack
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
  refine le_trans ?_ ((reserve_le (d := d) (a := a)).trans hn)
  exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 4*m ≤ d by omega)).trans
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hk))

end Large

theorem threshold_cap {d m r : ℕ} {n : ℝ} (hn : 0 ≤ n) (hr : r ≤ d) :
    threshold d m n ≤ slack m ^ 3 * n ∧
    threshold d m n ^ 2 * 2^r ≤ (slack m ^ 3 * n)^2 := by
  rw [slack_cube, one_div, inv_mul_eq_div]
  unfold threshold copyCost
  constructor
  · exact div_le_div_of_nonneg_left hn (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  · rw [div_pow, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity),
      mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by omega)

end TruthMines.BinaryRamsey
