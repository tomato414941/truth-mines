module

public import TruthMines.MixedCut.Rate

/-!
# Converting a binomially averaged bound to powers of two
-/

@[expose] public section

noncomputable section

namespace TruthMines.MixedCut

open Finset

variable {n r d b : ℕ}

theorem half_block {u : ℕ} (h : (1:ℝ) ≤ u) :
    2 * (1 - 1/(u:ℝ))^u ≤ 1 := by
  have hp : (0:ℝ) < u := by linarith
  have hi : (0:ℝ) ≤ 1-1/(u:ℝ) := sub_nonneg.mpr
    ((div_le_iff₀ hp).mpr (by linarith))
  have ha : (2:ℝ) ≤ (1+1/(u:ℝ))^u := by
    apply le_trans _ (one_add_mul_le_pow (a := 1/(u:ℝ)) (by
      linarith [show (0:ℝ) ≤ 1/(u:ℝ) by positivity]) u)
    rw [mul_one_div, div_self hp.ne']
    norm_num
  apply le_trans (mul_le_mul_of_nonneg_right ha (pow_nonneg hi _))
  rw [← mul_pow]
  exact pow_le_one₀ (by positivity) (by nlinarith [sq_nonneg (1/(u:ℝ))])

theorem half_rate :
    ((rate r d + 1)/2) = 1 - 1 / ((2 * block r d : ℕ):ℝ) := by
  rw [rate, Nat.cast_mul, Nat.cast_ofNat, mul_comm (2:ℝ), div_mul_eq_div_div]
  ring

theorem averaged_decay (hp : Regime n r d b) :
    16 * ((rate r d + 1)/2)^n ≤ 1 / 2^(2*b+1) := by
  let u := 2*block r d
  have h : (1:ℝ) ≤ u := by
    unfold u
    push_cast
    linarith [block_one r hp.hd]
  have hr : 0 ≤ (rate r d+1)/2 := by
    have := rate_nonneg r hp.hd
    positivity
  have hb : ((rate r d+1)/2)^u ≤ 1/2 := by
    rw [half_rate]
    linarith [half_block h]
  have hv : (rate r d+1)/2 ≤ 1 := by linarith [rate_le r d]
  have ha := pow_le_pow_of_le_one hr hv hp.room
  rw [Nat.mul_comm (2*b+5), pow_mul] at ha
  apply le_trans (mul_le_mul_of_nonneg_left
    (ha.trans (pow_le_pow_left₀ (pow_nonneg hr _) hb _)) (by positivity : (0:ℝ) ≤ 16))
  rw [show 2*b+5 = 2*b+1+4 by omega, pow_add, div_pow, one_pow]
  exact le_of_eq (by ring)


end TruthMines.MixedCut
