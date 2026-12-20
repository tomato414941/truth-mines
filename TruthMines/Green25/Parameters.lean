module

public import TruthMines.Green25.Transfer
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parameters for the multiscale construction

Set L = t^r and d = t L^4. Thus the volume is 2^(t^(5r+1)), while
the concentration exponent is t/4. The number of colors has logarithm
O_r(t^(4r+1) log t), including the cost of translating.
-/

@[expose] public section

open Real Filter

namespace TruthMines.Green25

private theorem color_cost {L d h : ℕ} (hd : 0 < d) (hl : L ≤ d) (hh : h*L = 8*d) :
    L*d * (2^d * ((d+1)^h + 1)^L) ≤ (d+1)^(12*d) := by
  have hp : (d+1)^h + 1 ≤ (d+1)^(h+1) := by
    rw [pow_succ, Nat.mul_add, mul_one]
    have hx : 0 < (d+1)^h * d := by positivity
    omega
  calc
    _ ≤ (d+1)^2 * ((d+1)^d * ((d+1)^(h+1))^L) := by
      exact Nat.mul_le_mul (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega))
        (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left hp L))
    _ = (d+1)^(2+(d+(h+1)*L)) := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by rw [Nat.add_mul, one_mul]; omega)

private theorem small_exception {L d t A : ℕ} (hL : 0 < L) (hd : d = t * L^4)
    (ht : 8 * (2 + 2*(A:ℝ)*(L*d)) * L < exp ((t:ℝ) / 4)) :
    2 * ((2 + 2*A*(L*d)) * (exceptional L d).card) < (2^L)^d := by
  have he : -(d:ℝ) * (tol L)^2 / 4 = -((t:ℝ) / 4) := by
    rw [hd]
    unfold tol
    push_cast
    field_simp
  have hu := exceptional_card (d := d) hL
  rw [he, exp_neg] at hu
  have hx := mul_lt_mul_of_pos_right ht (show 0 < (↑(2^L : ℕ) : ℝ)^d *
      (exp ((t:ℝ) / 4))⁻¹ by positivity)
  have hy : 2 * ((2 + 2*(A:ℝ)*(L*d)) * (exceptional L d).card) < (↑(2^L : ℕ) : ℝ)^d := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2 + 2*(A:ℝ)*(L*d)))
      (by norm_num : (0:ℝ) ≤ 2))
    rw [mul_left_comm (exp _) _ _, mul_inv_cancel₀ (exp_pos _).ne', mul_one] at hx
    linarith
  exact_mod_cast hy

private theorem large_exponential (r A : ℕ) :
    ∀ᶠ t : ℕ in atTop,
      8 * (2 + 2*(A:ℝ)*(↑(t^r : ℕ) * ↑(t^(4*r+1) : ℕ))) * ↑(t^r : ℕ) < exp ((t:ℝ) / 4) := by
  have ha := (tendsto_exp_mul_div_rpow_atTop (↑(r+(r+(4*r+1)) : ℕ)) (1/4) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ha.eventually_gt_atTop (16 + 16 * (A:ℝ)), eventually_ge_atTop 1] with t ht hu
  have h1 : (1:ℝ) ≤ (t:ℝ) := by exact_mod_cast hu
  simp only [Function.comp_apply, Real.rpow_natCast] at ht
  rw [lt_div_iff₀ (by positivity), one_div, inv_mul_eq_div, pow_add, pow_add] at ht
  push_cast
  have hp : (1:ℝ) ≤ (t:ℝ)^r * (t:ℝ)^(4*r+1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_pow₀ h1)
  linarith [mul_le_mul_of_nonneg_left hp (pow_nonneg (Nat.cast_nonneg (α := ℝ) t) r)]

/-- The box volume only enters in the upper restriction on N. -/
theorem parameter_bound (r A : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ N : ℕ, 0 < N → 2*N ≤ 2^(t^(5*r+1)) →
      ∃ k : ℕ, k ≤ (t^(4*r+1)+1)^(12*t^(4*r+1)) ∧ ∃ c : ℕ → Fin k, A * (sums N c).card < N := by
  filter_upwards [large_exponential r A, eventually_gt_atTop 0] with t ht ht0
  intro N hN hn
  let L := t^r
  let d := t^(4*r+1)
  let h := 8*t^(3*r+1)
  have hL : 0 < L := pow_pos ht0 _
  have hd : 0 < d := pow_pos ht0 _
  have hv : L*d = t^(5*r+1) := by unfold L d; rw [← pow_add]; ring
  have hh : h*L = 8*d := by unfold h L d; rw [mul_assoc, ← pow_add]; ring
  have he : d = t * L^4 := by unfold d L; rw [← pow_mul]; ring
  have hb : 2*N ≤ (2^L)^d := by rw [← pow_mul, hv]; exact hn
  obtain ⟨c, hc⟩ := transfer hN (Nat.mul_pos hL hd) hb hh.ge (small_exception hL he ht)
  exact ⟨_, color_cost hd (Nat.pow_le_pow_right ht0 (show r ≤ 4*r+1 by omega)) hh, c, hc⟩

end TruthMines.Green25
