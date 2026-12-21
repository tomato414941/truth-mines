module

public import TruthMines.BinaryRamsey.Scale

/-!
# The loss per pivot and the reserve for the induction
-/

@[expose] public section

namespace TruthMines.BinaryRamsey

open Finset


/-- Removing p positions costs at most the linear term at the original size. -/
theorem power_loss {x y p : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hp : 0 ≤ p) (h : x ≤ y + p)
    (k : ℕ) : x ^ (k+1) ≤ y ^ (k+1) + (k+1 : ℝ)*p*x^k := by
  have hx := hy.trans hyx
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have h1 := mul_le_mul_of_nonneg_right ih hx
    have h2 := mul_le_mul_of_nonneg_left h (pow_nonneg hy (k+1))
    have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hyx (k+1)) hp
    push_cast
    rw [pow_succ x (k+1), pow_succ y (k+1)]
    simp only [pow_succ] at h1 h2 h3 ⊢
    linarith

theorem usable_loss {n z p : ℝ} (hp : 0 ≤ p) (h : n = p + z) (d a k : ℕ) :
    usable n d a ^ (k+1) ≤ usable z d a ^ (k+1) + (k+1 : ℝ)*p*usable n d a ^ k := by
  refine power_loss (usable_nonneg _ _ _) ?_ hp ?_ k
  · exact max_le_max le_rfl (by linarith)
  · have hh : z - reserve d a ≤ usable z d a := le_max_right _ _
    exact max_le (add_nonneg (usable_nonneg _ _ _) hp) (by linarith)

variable {δ c n z : ℝ} {d a : ℕ}

theorem slack_linear (hδ : 0 ≤ δ)
    (hs : 4 * (((d+1 : ℕ) : ℝ)+1)^3 * δ ≤ 1) :
    4*δ*((d:ℝ)+2) ≤ 1 := by
  push_cast at hs
  rw [show (d : ℝ)+1+1 = d+2 by ring] at hs
  have hh : (d : ℝ) + 2 ≤ ((d : ℝ) + 2)^3 :=
    le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by decide)
  linarith [mul_le_mul_of_nonneg_right hh hδ]

theorem usable_step (hδ : 0 ≤ δ)
    (hs : 4 * (((d+1 : ℕ) : ℝ)+1)^3 * δ ≤ 1)
    (h : (1 - 4*δ) * n ≤ 2*z) :
    (1 - 4*δ) * usable n (d+1) a ≤ 2 * usable z d a := by
  have hres : 2 * reserve d a ≤ (1-4*δ) * reserve (d+1) a := by
    have hc : (d:ℝ)+1 ≤ (1-4*δ)*((d:ℝ)+2) := by linarith [slack_linear hδ hs]
    unfold reserve
    push_cast
    rw [pow_succ]
    have hh := mul_le_mul_of_nonneg_right hc
      (show 0 ≤ ((a:ℝ)+1)*2^d by positivity)
    linarith
  rcases le_total (n - reserve (d+1) a) 0 with he | he
  · rw [usable, max_eq_left he, mul_zero]
    exact mul_nonneg (by norm_num) (usable_nonneg _ _ _)
  · rw [usable, max_eq_right he]
    have hy : z - reserve d a ≤ usable z d a := le_max_right _ _
    linarith

theorem coeff_step (hc : 0 < c) (hδ : 0 ≤ δ)
    (hs : 4 * (((d+1 : ℕ) : ℝ)+1)^3 * δ ≤ 1) :
    coeff c (d+1) ≤ coeff c d * (1-4*δ)^(d+1) := by
  have hu := slack_linear hδ hs
  have hh : -2 ≤ -(4*δ) := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hbern := one_add_mul_le_pow hh (d+1)
  rw [← sub_eq_add_neg] at hbern
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hbern (coeff_pos hc d).le)
  push_cast at hs
  rw [show (d : ℝ)+1+1 = d+2 by ring] at hs
  have he : 4 * δ * ((d:ℝ)+1) * ((d:ℝ)+2)^2 ≤ 1 := by
    have hx := mul_le_mul_of_nonneg_right (show (d:ℝ)+1 ≤ d+2 by linarith)
      (show 0 ≤ 4*δ*((d:ℝ)+2)^2 by positivity)
    linarith
  unfold coeff
  push_cast
  field_simp
  linarith [mul_le_mul_of_nonneg_left he hc.le]

theorem coeff_payment (hc : 0 < c) (hδ : 0 ≤ δ) (hδ' : 4*δ ≤ 1)
    (hs : 4 * (((d+1 : ℕ) : ℝ)+1)^3 * δ ≤ 1) (a : ℕ) :
    coeff c (d+1) ^ (a+1) ≤ (1-3*δ) * coeff c d ^ (a+1) * (1-4*δ)^(d+a) := by
  have h0 : 0 ≤ 1 - 4*δ := by linarith
  calc
    _ ≤ (coeff c d * (1-4*δ)^(d+1)) ^ (a+1) :=
      pow_le_pow_left₀ (coeff_pos hc _).le (coeff_step hc hδ hs) _
    _ = coeff c d ^ (a+1) * (1-4*δ)^((d+1)*(a+1)) := by rw [mul_pow, pow_mul]
    _ ≤ coeff c d ^ (a+1) * (1-4*δ)^(d+a+1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0 (by linarith)
        (by nlinarith)) (pow_nonneg (coeff_pos hc _).le _)
    _ = (1-4*δ) * coeff c d ^ (a+1) * (1-4*δ)^(d+a) := by rw [pow_succ]; ring
    _ ≤ _ := by
      have := coeff_pos hc d
      gcongr
      linarith

end TruthMines.BinaryRamsey
