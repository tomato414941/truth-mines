module

public import TruthMines.Green25.Transfer
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameters for the ball coloring

Set L = t^r and d = t L². The box has 2^(t^(3r+1)) points and
the palette, including translation indices, has logarithm O(d).
-/

@[expose] public section

open Real Filter

namespace TruthMines.Green25

private theorem color_cost {L d : ℕ} (hd : 0 < d) (hl : L ≤ d) :
    L*d * 2^(9*d) ≤ (d+1)^(12*d) := by
  calc
    _ ≤ (d+1)^2 * (d+1)^(9*d) := by
      exact Nat.mul_le_mul (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega))
        (Nat.pow_le_pow_left (by omega) _)
    _ = (d+1)^(2+9*d) := by rw [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

private theorem small_exception {L d t A : ℕ} {D : Finset (Box L d)}
    (hb : exp ((t:ℝ)/16) * D.card ≤ 6 * L * (↑(2^L : ℕ) : ℝ)^d)
    (ht : 12 * (2 + 2*(A:ℝ)*(L*d)) * L < exp ((t:ℝ) / 16)) :
    2 * ((2 + 2*A*(L*d)) * D.card) < (2^L)^d := by
  have he : 2 * ((2 + 2*(A:ℝ)*(L*d)) * D.card) < (↑(2^L : ℕ) : ℝ)^d := by
    apply lt_of_mul_lt_mul_left _ (exp_pos ((t:ℝ)/16)).le
    linarith only [mul_lt_mul_of_pos_right ht (show 0 < (↑(2^L : ℕ) : ℝ)^d by positivity),
      mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * (2 + 2*(A:ℝ)*(L*d)) by positivity)]
  exact_mod_cast he

private theorem large_exponential (r A : ℕ) :
    ∀ᶠ t : ℕ in atTop,
      12 * (2 + 2*(A:ℝ)*(↑(t^r : ℕ) * ↑(t^(2*r+1) : ℕ))) * ↑(t^r : ℕ) < exp ((t:ℝ) / 16) := by
  have ha := (tendsto_exp_mul_div_rpow_atTop (↑(r+(r+(2*r+1)) : ℕ)) (1/16) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ha.eventually_gt_atTop (24 + 24 * (A:ℝ)), eventually_ge_atTop 1] with t ht hu
  have h1 : (1:ℝ) ≤ (t:ℝ) := by exact_mod_cast hu
  simp only [Function.comp_apply, Real.rpow_natCast] at ht
  rw [lt_div_iff₀ (by positivity), one_div, inv_mul_eq_div, pow_add, pow_add] at ht
  push_cast
  have hp : (1:ℝ) ≤ (t:ℝ)^r * (t:ℝ)^(2*r+1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_pow₀ h1)
  linarith [mul_le_mul_of_nonneg_left hp (pow_nonneg (Nat.cast_nonneg (α := ℝ) t) r)]

private theorem dimension_bound (b : ℕ) :
    ∀ᶠ t : ℕ in atTop, t^b ≤ 2^t := by
  have ha := (tendsto_exp_mul_div_rpow_atTop (b:ℝ) (log 2) (by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ha.eventually_gt_atTop 1, eventually_gt_atTop 0] with t ht ht0
  simp only [Function.comp_apply, Real.rpow_natCast] at ht
  rw [lt_div_iff₀ (by positivity), one_mul, mul_comm, exp_nat_mul,
    exp_log (by norm_num : (0:ℝ) < 2)] at ht
  exact_mod_cast ht.le

/-- The box volume only enters in the upper restriction on N. -/
theorem parameter_bound (r A : ℕ) (hr : 0 < r) :
    ∀ᶠ t : ℕ in atTop, ∀ N : ℕ, 0 < N → 2*N ≤ 2^(t^(3*r+1)) →
      ∃ k : ℕ, k ≤ (t^(2*r+1)+1)^(12*t^(2*r+1)) ∧ ∃ c : ℕ → Fin k, A * (sums N c).card < N := by
  filter_upwards [large_exponential r A, dimension_bound (2*r+1), eventually_gt_atTop 0]
    with t ht hu ht0
  intro N hN hn
  let L := t^r
  let d := t^(2*r+1)
  have hL : 0 < L := pow_pos ht0 _
  have hd : 0 < d := pow_pos ht0 _
  have hv : L*d = t^(3*r+1) := by unfold L d; rw [← pow_add]; ring
  have he : d = t * L^2 := by unfold d L; rw [← pow_mul]; ring
  have hb : 2*N ≤ (2^L)^d := by rw [← pow_mul, hv]; exact hn
  have hu' : d ≤ 2^L := hu.trans (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow hr.ne' _))
  obtain ⟨D,p,hD,hp⟩ := box_coloring hL he hu'
  obtain ⟨c,hc⟩ := transfer hN (Nat.mul_pos hL hd) hb he D p hp (small_exception hD ht)
  exact ⟨_, color_cost hd (Nat.pow_le_pow_right ht0 (show r ≤ 2*r+1 by omega)), c, hc⟩

end TruthMines.Green25
