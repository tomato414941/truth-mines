module

public import TruthMines.Green25.Parameters
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A stretched exponential upper bound for Green's Problem 25

The question concerns the union of the restricted sumsets of the classes
in a partition of [1,N]. We use the equivalent formulation by colorings
and count ordinary integer sums, allowing no diagonal pairs.
-/

@[expose] public section

open Filter Real

namespace TruthMines.Green25

/-- Absorb the logarithm in the cost into an arbitrarily small extra power. -/
private theorem absorb {a b : ℕ} {p C : ℝ} (hc : 0 < C) (hp : (b:ℝ) < a*p) :
    ∀ᶠ t : ℕ in atTop,
      (↑((t^b+1)^(12*t^b) : ℕ) : ℝ) ≤ exp ((C * (t:ℝ)^a) ^ p) := by
  let c := C^p / (12 * (b+1:ℝ))
  have hc' : 0 < c := by unfold c; positivity
  have ho := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_atTop (sub_pos.mpr hp)).bound hc')
  filter_upwards [ho, eventually_ge_atTop 2] with t ht ht2
  have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht2
  have ht1 : (1:ℝ) ≤ t := by linarith
  have ht0 : (0:ℝ) < t := by linarith
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht1),
    abs_of_nonneg (Real.rpow_nonneg ht0.le _)] at ht
  have hu : (t:ℝ)^b + 1 ≤ (t:ℝ)^(b+1) := by
    rw [pow_succ]
    linarith [one_le_pow₀ (n := b) ht1, mul_le_mul_of_nonneg_left ht' (pow_nonneg ht0.le b)]
  have hl := log_le_log (by positivity) hu
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hl
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Nat.cast_pow, Real.log_pow]
  push_cast
  calc
    _ ≤ 12 * (t:ℝ)^b * ((b+1:ℝ) * (c * (t:ℝ)^(a*p-b))) := by
      exact mul_le_mul_of_nonneg_left
        (hl.trans (mul_le_mul_of_nonneg_left ht (by positivity))) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_natCast_mul ht0.le,
        Real.rpow_sub ht0, Real.rpow_natCast]
      unfold c
      field_simp

private theorem scale (a : ℕ) (ha : 0 < a) (t₀ : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ t : ℕ, t₀ ≤ t ∧ 2*N ≤ 2^(t^a) ∧
      log 2 / (2 * 2^a) * (t:ℝ)^a ≤ log (N:ℝ) := by
  filter_upwards [eventually_gt_atTop (2^(t₀^a)), eventually_ge_atTop 2] with N hN hn
  have he : ∃ t : ℕ, 2*N ≤ 2^(t^a) :=
    ⟨2*N, Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow ha.ne' _))⟩
  let t := Nat.find he
  have ht : 2*N ≤ 2^(t^a) := Nat.find_spec he
  have hlo : t₀ < t := by
    by_contra! h
    have hu := ht.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pow_le_pow_left h a))
    omega
  refine ⟨t, hlo.le, ht, ?_⟩
  let q := t-1
  have hq : 2^(q^a) < 2*N := Nat.lt_of_not_ge (Nat.find_min he (show q < t by unfold q; omega))
  have hnp : (0:ℝ) < N := by positivity
  have h2 : (2:ℝ) ≤ N := by exact_mod_cast hn
  have htp : 2 ≤ t := by
    by_contra! h
    have hv := ht.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.pow_le_pow_left (show t ≤ 1 by omega) a))
    simp only [one_pow, pow_one] at hv
    omega
  have hqt : (t:ℝ) ≤ 2 * q := by exact_mod_cast (show t ≤ 2 * q by unfold q; omega)
  have he' := Real.log_le_log (by positivity) (show (2:ℝ)^(q^a) ≤ 2 * N by exact_mod_cast hq.le)
  rw [log_mul (by norm_num) hnp.ne', Real.log_pow, Nat.cast_pow] at he'
  have hm := Real.log_le_log (by norm_num) h2
  have hi := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hqt a)
    (show 0 ≤ log 2 / (2 * 2^a) by positivity)
  refine hi.trans ?_
  rw [mul_pow]
  calc
    _ = (q:ℝ)^a * log 2 / 2 := by field_simp
    _ ≤ _ := by linarith

/-- For every positive ε the number of colors needed to push the restricted
sum union below any fixed positive fraction of N is eventually at most
exp((log N)^(2/3 + ε)). Take A = 10 for Green's threshold. -/
theorem green25_ball_coloring (ε : ℝ) (hε : 0 < ε) (A : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ k : ℕ, (k : ℝ) ≤ exp ((log (N : ℝ)) ^ (2 / 3 + ε)) ∧
      ∃ c : ℕ → Fin k, A * (sums N c).card < N := by
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / ε)
  have hr' := (div_lt_iff₀ hε).mp hr
  have hp : (↑(2*r+1 : ℕ) : ℝ) < ↑(3*r+1 : ℕ) * (2/3 + ε) := by
    push_cast
    linarith
  have hc : 0 < log 2 / (2 * 2^(3*r+1)) := by positivity
  have hr0 : 0 < r := by exact_mod_cast (show (0:ℝ) < r from (by positivity : 0 < 1 / ε).trans hr)
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp ((parameter_bound r A hr0).and (absorb hc hp))
  filter_upwards [scale (3*r+1) (by omega) t₀, eventually_gt_atTop 0] with N hN hn
  obtain ⟨t, ht, hb, hl⟩ := hN
  obtain ⟨hk, hu⟩ := ht₀ t ht
  obtain ⟨k, hkc, hcol⟩ := hk N hn hb
  refine ⟨k, (Nat.cast_le.mpr hkc).trans (hu.trans ?_), hcol⟩
  exact exp_le_exp.mpr (Real.rpow_le_rpow (by positivity) hl (by positivity))

end TruthMines.Green25
