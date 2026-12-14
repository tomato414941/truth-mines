module

public import TruthMines.DiagonalRamsey.Enclosure

/-!
# The finite-power response of a row

The compact comparison is uniform for large powers. Outside the box one
of the four perturbations dominates a quartic in the larger coordinate.
-/

@[expose] public section

noncomputable section
namespace TruthMines.DiagonalRamsey.Twin

open Finset Real Filter Topology


/-- Multiplicative change in a row's contribution after tilting one column measure. -/
def response (H : ℕ) (x : ℝ) : ℝ := max (1 + x / H) 0 ^ H

theorem response_nn (H : ℕ) (x : ℝ) : 0 ≤ response H x :=
  pow_nonneg (le_max_right ..) _

@[simp] theorem response_zero (H : ℕ) : response H 0 = 1 := by
  simp [response]

theorem response_mono (H : ℕ) : Monotone (response H) := by
  intro x y h
  unfold response
  gcongr

theorem response_tangent {H : ℕ} (h : 0 < (H : ℝ)) (x : ℝ) :
    1 + x ≤ response H x := by
  let t := max (1 + x / H) 0
  have ht : 0 ≤ t := le_max_right _ _
  have hn : 1 ≤ (H : ℝ) := by exact_mod_cast (show 1 ≤ H by exact_mod_cast h)
  calc
    _ = 1 + (H : ℝ) * ((1 + x / H) - 1) := by field_simp; ring
    _ ≤ 1 + (H : ℝ) * (t - 1) := by gcongr; exact le_max_left ..
    _ ≤ (1 + (t - 1)) ^ (H : ℝ) :=
      one_add_mul_self_le_rpow_one_add (by linarith) hn
    _ = _ := by rw [Real.rpow_natCast, add_sub_cancel]; rfl

theorem response_sq {H : ℕ} (h : 2 ≤ (H : ℝ)) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x / 2) ^ 2 ≤ response H x := by
  have hp : (0 : ℝ) < H := by linarith
  calc
    _ = (1 + ((H : ℝ) / 2) * (x / H)) ^ 2 := by field_simp
    _ ≤ ((1 + x / H) ^ ((H : ℝ) / 2)) ^ 2 := by
      exact pow_le_pow_left₀ (by positivity)
        (one_add_mul_self_le_rpow_one_add (by linarith [div_nonneg hx hp.le]) (by linarith)) _
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by positivity), show (H : ℝ) / 2 * ↑(2 : ℕ) = H by
        push_cast; ring, Real.rpow_natCast]
      simp only [response, max_eq_left (show 0 ≤ 1 + x / H by positivity)]

private lemma response_compact {H : ℕ} (h : 1e36 ≤ (H : ℝ))
    {x : ℝ} (hx : |x| ≤ 129) : 0.999999 * exp x ≤ response H x := by
  have hp : (0 : ℝ) < H := by linarith
  obtain ⟨hl, hr⟩ := abs_le.mp hx
  have hx' : 0 < (H : ℝ) + x := by linarith
  have hb : exp (x / (H + x)) ≤ 1 + x / H := by
    rw [← inv_inv (exp _), ← exp_neg]
    have hi : 0 < 1 + x / H := by rw [← div_self hp.ne', ← add_div]; positivity
    rw [inv_le_comm₀ (exp_pos _) hi]
    refine le_trans ?_ (add_one_le_exp _)
    rw [← div_self hp.ne', ← add_div, inv_div]
    exact le_of_eq (by field_simp; ring)
  calc
    _ ≤ exp (-0.000001) * exp x := by
      gcongr
      linarith only [add_one_le_exp (-0.000001)]
    _ ≤ exp ((H : ℝ) * (x / (H + x))) := by
      rw [← exp_add, exp_le_exp, ← mul_div_assoc, le_div_iff₀ hx']
      nlinarith
    _ ≤ _ := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le (hb.trans (le_max_left ..)) _

private lemma response_large {H : ℕ} (h : 1e36 ≤ (H : ℝ))
    {m : ℝ} (hm : 128 ≤ m) : 1000000 * m ^ 4 ≤ response H (0.37 * m) := by
  have hp : (0 : ℝ) < H := by linarith
  have hq : 0 < (H : ℝ) + 47.36 := by positivity
  let t := (0.37 * m - 47.36) / (H + 47.36)
  have ht : 0 ≤ t := div_nonneg (by linarith) hq.le
  have hr : m / 128 ≤ (1 + t) ^ ((H : ℝ) / 4) := by
    refine le_trans ?_ (one_add_mul_self_le_rpow_one_add (by linarith) (by linarith))
    unfold t
    rw [← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ hq]
    nlinarith
  have hc : 1000000 * (128 : ℝ) ^ 4 ≤ response H 47.36 := by
    have hc := Cert.plus_sound (n := 1000000000000000) (d := 1) (x := 4736000000000)
      (by decide +kernel) (by decide)
    norm_num [Cert.val, Cert.scale] at hc
    refine le_trans ?_ (response_compact h (by norm_num))
    norm_num
    linarith
  have hm' : 0 ≤ m := by linarith
  calc
    _ = (1000000 * (128 : ℝ) ^ 4) * (m / 128) ^ 4 := by ring
    _ ≤ response H 47.36 * ((1 + t) ^ ((H : ℝ) / 4)) ^ 4 :=
      mul_le_mul hc (pow_le_pow_left₀ (by positivity) hr _) (by positivity) (response_nn ..)
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by positivity), show (H : ℝ) / 4 * ↑(4 : ℕ) = H by
        push_cast; ring, Real.rpow_natCast]
      unfold response
      rw [max_eq_left (by positivity), max_eq_left (by positivity), ← mul_pow]
      congr 1
      unfold t
      field_simp
      ring

private lemma poly_tail {x y m : ℝ} (hm : 128 ≤ m) (hx : |x| ≤ m) (hy : |y| ≤ m) :
    0.89065 + poly x y ≤ m ^ 4 := by
  have hc : 0 ≤ m := by linarith
  have hav {a b k : ℝ} (ha : |a| ≤ k) (hb : |b| ≤ m) : a * b ≤ k * m := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg a).trans ha)
  have hs {z : ℝ} (hz : |z| ≤ m) : |z ^ 2| ≤ m ^ 2 := by rw [abs_pow]; gcongr
  have ht {z : ℝ} (hz : |z| ≤ m) : |z ^ 3| ≤ m ^ 3 := by rw [abs_pow]; gcongr
  have h₁ := hav (hs hx) hy
  have h₂ := hav (hs hy) hx
  unfold poly
  linarith only [h₁, h₂, hav (ht hx) hy, hav (ht hy) hx, hav hx hy, (abs_le.mp hx).2, (abs_le.mp hy).2, hm,
    mul_le_mul_of_nonneg_right hm hc, mul_le_mul_of_nonneg_right hm (sq_nonneg m),
    mul_le_mul_of_nonneg_right hm (pow_nonneg hc 3)]

/-- Product of the responses from the two sets of columns. -/
def both (H : ℕ) (x y : ℝ) := response H x * response H y

theorem both_nn (H : ℕ) (x y : ℝ) : 0 ≤ both H x y :=
  mul_nonneg (response_nn ..) (response_nn ..)

private lemma both_large {H : ℕ} (h : 1e36 ≤ (H : ℝ))
    {x y m : ℝ} (hm : 128 ≤ m) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm' : 0.37 * m ≤ max x y) : 1000000 * m ^ 4 ≤ both H x y := by
  refine (response_large h hm).trans ?_
  rcases le_max_iff.mp hm' with hl | hr
  · have hs : 1 ≤ response H y := by simpa using response_mono H hy
    exact (response_mono H hl).trans (le_mul_of_one_le_right (response_nn ..) hs)
  have hs : 1 ≤ response H x := by simpa using response_mono H hx
  exact (response_mono H hr).trans (le_mul_of_one_le_left (response_nn ..) hs)

private lemma response_tail {H : ℕ} (h : 1e36 ≤ (H : ℝ)) {x y t u : ℝ}
    (hx : |t - x| ≤ 1e-9 * |x|) (hy : |u - y| ≤ 1e-9 * |y|)
    (hm : 128 ≤ max |x| |y|) :
    0.89065 + poly x y ≤ combine (both H) t u := by
  let m := max |x| |y|
  refine (poly_tail hm (le_max_left ..) (le_max_right ..)).trans ?_
  have step {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0.37 * |x| ≤ a)
      (hb' : 0.37 * |y| ≤ b) : 1000000 * m ^ 4 ≤ both H a b := by
    apply both_large h hm ha hb
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 0.37)]
    exact max_le_max ha' hb'
  have ht : 0.37 * |x| ≤ 0.38 * |t| := by
    linarith only [abs_abs_sub_abs_le_abs_sub t x, neg_le_abs (|t| - |x|), hx, abs_nonneg x]
  have hu : 0.37 * |y| ≤ 0.38 * |u| := by
    linarith only [abs_abs_sub_abs_le_abs_sub u y, neg_le_abs (|u| - |y|), hy, abs_nonneg y]
  unfold combine
  have h₀ := both_nn H t (0.38 * u)
  have h₁ := both_nn H t (-0.75 * u)
  have h₂ := both_nn H (-0.75 * t) u
  have h₃ := both_nn H (-0.75 * t) (-0.75 * u)
  rcases le_total 0 t with ht' | ht' <;> rcases le_total 0 u with hu' | hu'
  · rw [abs_of_nonneg ht'] at ht
    rw [abs_of_nonneg hu'] at hu
    have z := step ht' (b := 0.38 * u) (by linarith) (by linarith) hu
    linarith only [z, h₀, h₁, h₂, h₃]
  · rw [abs_of_nonneg ht'] at ht
    rw [abs_of_nonpos hu'] at hu
    have z := step ht' (b := -0.75 * u) (by linarith) (by linarith) (by linarith)
    linarith only [z, h₀, h₁, h₂, h₃]
  · rw [abs_of_nonpos ht'] at ht
    rw [abs_of_nonneg hu'] at hu
    have z := step (a := -0.75 * t) (by linarith) hu' (by linarith) (by linarith)
    linarith only [z, h₀, h₁, h₂, h₃]
  rw [abs_of_nonpos ht'] at ht
  rw [abs_of_nonpos hu'] at hu
  have z := step (a := -0.75 * t) (b := -0.75 * u) (by linarith) (by linarith)
    (by linarith) (by linarith)
  linarith only [z, h₀, h₁, h₂, h₃]

private lemma compact_near {H : ℕ} (h : 1e36 ≤ (H : ℝ)) {x t : ℝ}
    (hx : |t - x| ≤ 1e-9 * |x|) (hu : |x| ≤ 128) {a : ℝ} (ha : |a| ≤ 1) :
    0.999996 * exp (a * x) ≤ response H (a * t) := by
  have ht : |t| ≤ 129 := by linarith only [hx, hu, abs_sub_abs_le_abs_sub t x]
  have he : |a * t| ≤ 129 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans ht
  have hg : |a * t - a * x| ≤ 0.000001 := by
    rw [← mul_sub, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ha).trans ?_
    linarith
  refine le_trans ?_ (response_compact h he)
  calc
    _ ≤ 0.999999 * (exp (-0.000001) * exp (a * x)) := by
      linarith only [mul_le_mul_of_nonneg_right (add_one_le_exp (-0.000001)) (exp_pos (a * x)).le,
        exp_pos (a * x)]
    _ ≤ _ := by
      rw [← exp_add]
      gcongr
      linarith only [(abs_le.mp hg).1]

/-- Comparison on the whole plane. The polynomial uses the common
reference scales and the response uses the true scales in each row. -/
theorem response_bound {H : ℕ} (h : 1e36 ≤ (H : ℝ)) {x y t u : ℝ}
    (hx : |t - x| ≤ 1e-9 * |x|) (hy : |u - y| ≤ 1e-9 * |y|) :
    0.89065 + poly x y ≤ combine (both H) t u := by
  rcases le_total 128 (max |x| |y|) with hm | hm
  · exact response_tail h hx hy hm
  obtain ⟨hl, hr⟩ := max_le_iff.mp hm
  refine (compact_envelope hl hr).trans ?_
  have hh {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
      0.99999 * exp (a * x + b * y) ≤ both H (a * t) (b * u) := by
    rw [exp_add]
    refine le_trans ?_ (mul_le_mul (compact_near h hx hl ha) (compact_near h hy hr hb)
      (by positivity) (response_nn ..))
    linarith only [mul_nonneg (exp_pos (a * x)).le (exp_pos (b * y)).le]
  have h₁ := hh (a := 1) (b := 0.38) (by norm_num) (by norm_num)
  have h₂ := hh (a := 1) (b := -0.75) (by norm_num) (by norm_num)
  have h₃ := hh (a := -0.75) (b := 1) (by norm_num) (by norm_num)
  have h₄ := hh (a := -0.75) (b := -0.75) (by norm_num) (by norm_num)
  simp only [one_mul] at h₁ h₂ h₃
  unfold envelope combine
  linarith only [h₁, h₂, h₃, h₄]

end TruthMines.DiagonalRamsey.Twin
