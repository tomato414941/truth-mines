module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Polynomial growth and exponential decay -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.Analysis

open Real Filter

theorem eventually_pow_add_one_mul_exp_neg_le (k : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)^k * exp (-(n:ℝ)*a) ≤ b := by
  have hh : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) a ha).comp hh).mul_const (exp a)
  rw [zero_mul] at h
  filter_upwards [h.eventually (gt_mem_nhds hb)] with n hn
  simp only [Function.comp_apply, rpow_natCast, mul_assoc, ← exp_add] at hn
  rw [show -(n:ℝ) * a = -a * ((n:ℝ)+1) + a by ring]
  exact le_of_lt hn

/-- A polynomially bounded natural-valued sequence cannot double at every fixed step. -/
theorem slow_growth (r : ℕ → ℕ) {C d : ℕ}
    (hp : 0 < r 0) (hr : ∀ m, r m ≤ C * (m + 1) ^ d) (N : ℕ) :
    ∃ m, r (m + N) ≤ 2 * r m := by
  by_contra! h
  have he (j : ℕ) : 2 ^ j ≤ r (j * N) := by
    induction j with
    | zero => rw [pow_zero, zero_mul]; exact hp
    | succ j ih =>
      rw [Nat.succ_mul j, pow_succ']
      exact (Nat.mul_le_mul_left 2 ih).trans (h _).le
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)).const_mul
    ((C * (N + 1) ^ d : ℕ) : ℝ)
  rw [mul_zero] at ht
  obtain ⟨j, hj, hj'⟩ := ((ht.eventually (gt_mem_nhds zero_lt_one)).and
    (eventually_gt_atTop 0)).exists
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hj
  have hh : C * (N + 1) ^ d * j ^ d < 2 ^ j := by exact_mod_cast hj
  apply hh.not_ge
  apply (he j).trans ((hr _).trans _)
  rw [mul_assoc, ← mul_pow, add_mul, one_mul, mul_comm N]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

end TruthMines.Core.Analysis
