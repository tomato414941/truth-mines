module

public import TruthMines.DiagonalRamsey.Enclosure

/-!
# The finite-power response of a row

The compact comparison is uniform for large powers. Outside the box one
of the four perturbations dominates a cubic in the larger coordinate.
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

private lemma response_compact {H : ℕ} (h : 11000000 ≤ (H : ℝ))
    {x : ℝ} (hx : |x| ≤ 64) : 0.9996 * exp x ≤ response H x := by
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
    _ ≤ exp (-0.0004) * exp x := by
      gcongr
      linarith only [add_one_le_exp (-0.0004)]
    _ ≤ exp ((H : ℝ) * (x / (H + x))) := by
      rw [← exp_add, exp_le_exp, ← mul_div_assoc, le_div_iff₀ hx']
      nlinarith
    _ ≤ _ := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le (hb.trans (le_max_left ..)) _

private lemma response_large {H : ℕ} (h : 11000000 ≤ (H : ℝ))
    {m : ℝ} (hm : 64 ≤ m) : 2000 * m ^ 3 ≤ response H (0.4 * m) := by
  have hp : (0 : ℝ) < H := by linarith
  have hq : 0 < (H : ℝ) + 25.6 := by positivity
  let t := (0.4 * m - 25.6) / (H + 25.6)
  have ht : 0 ≤ t := div_nonneg (by linarith) hq.le
  have hr : m / 64 ≤ (1 + t) ^ ((H : ℝ) / 3) := by
    refine le_trans ?_ (one_add_mul_self_le_rpow_one_add (by linarith) (by linarith))
    unfold t
    rw [← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ hq]
    nlinarith
  have hc : 2000 * (64 : ℝ) ^ 3 ≤ response H 25.6 := by
    have hc := Cert.plus_sound (n := 1000000000) (d := 1) (x := 2560000000000)
      (by decide +kernel) (by decide)
    norm_num [Cert.val, Cert.scale] at hc
    refine le_trans ?_ (response_compact h (by norm_num))
    norm_num
    linarith
  have hm' : 0 ≤ m := by linarith
  calc
    _ = (2000 * (64 : ℝ) ^ 3) * (m / 64) ^ 3 := by ring
    _ ≤ response H 25.6 * ((1 + t) ^ ((H : ℝ) / 3)) ^ 3 :=
      mul_le_mul hc (pow_le_pow_left₀ (by positivity) hr _) (by positivity) (response_nn ..)
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by positivity), show (H : ℝ) / 3 * ↑(3 : ℕ) = H by
        push_cast; ring, Real.rpow_natCast]
      unfold response
      rw [max_eq_left (by positivity), max_eq_left (by positivity), ← mul_pow]
      congr 1
      unfold t
      field_simp
      ring

private lemma sqTest_bound {x c m : ℝ} (hm : 64 ≤ m) (hx : |x| ≤ m)
    (hc : 0 ≤ c) (hc' : c ≤ 2) (y : ℝ) : |sqTest c x y| ≤ m ^ 2 := by
  unfold sqTest
  split
  · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs x]
    gcongr
  rw [abs_le]
  constructor <;> nlinarith [abs_nonneg x]

private lemma poly_tail {x y m : ℝ} (hm : 64 ≤ m) (hx : |x| ≤ m) (hy : |y| ≤ m) :
    0.886 + poly x y ≤ m ^ 3 := by
  have hc : 0 ≤ m := by linarith
  have hav {a b k : ℝ} (ha : |a| ≤ k) (hb : |b| ≤ m) : a * b ≤ k * m := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg a).trans ha)
  have h₁ := hav (sqTest_bound hm hx (c := 1.5) (by norm_num) (by norm_num) y) hy
  have h₂ := hav (sqTest_bound hm hy (c := 0.5) (by norm_num) (by norm_num) x) hx
  unfold poly
  linarith only [h₁, h₂, hav hx hy, (abs_le.mp hx).2, (abs_le.mp hy).2, hm,
    mul_le_mul_of_nonneg_right hm hc, mul_le_mul_of_nonneg_right hm (sq_nonneg m)]

/-- Product of the responses from the two sets of columns. -/
def both (H : ℕ) (x y : ℝ) := response H x * response H y

theorem both_nn (H : ℕ) (x y : ℝ) : 0 ≤ both H x y :=
  mul_nonneg (response_nn ..) (response_nn ..)

private lemma both_large {H : ℕ} (h : 11000000 ≤ (H : ℝ))
    {x y m : ℝ} (hm : 64 ≤ m) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm' : 0.4 * m ≤ max x y) : 2000 * m ^ 3 ≤ both H x y := by
  refine (response_large h hm).trans ?_
  rcases le_max_iff.mp hm' with hl | hr
  · have hs : 1 ≤ response H y := by simpa using response_mono H hy
    exact (response_mono H hl).trans (le_mul_of_one_le_right (response_nn ..) hs)
  have hs : 1 ≤ response H x := by simpa using response_mono H hx
  exact (response_mono H hr).trans (le_mul_of_one_le_left (response_nn ..) hs)

private lemma response_tail {H : ℕ} (h : 11000000 ≤ (H : ℝ))
    {x y : ℝ} (hm : 64 ≤ max |x| |y|) :
    0.886 + poly x y ≤ combine (both H) x y := by
  let m := max |x| |y|
  refine (poly_tail hm (le_max_left ..) (le_max_right ..)).trans ?_
  have step {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0.4 * |x| ≤ a)
      (hb' : 0.4 * |y| ≤ b) : 2000 * m ^ 3 ≤ both H a b := by
    apply both_large h hm ha hb
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 0.4)]
    exact max_le_max ha' hb'
  unfold combine
  have h₀ := both_nn H x (0.4 * y)
  have h₁ := both_nn H x (-0.75 * y)
  have h₂ := both_nn H (-0.75 * x) y
  have h₃ := both_nn H (-0.75 * x) (-0.75 * y)
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · have z := step hx (b := 0.4 * y) (by linarith) (by rw [abs_of_nonneg hx]; linarith)
      (by rw [abs_of_nonneg hy])
    linarith only [z, h₀, h₁, h₂, h₃]
  · have z := step hx (b := -0.75 * y) (by linarith) (by rw [abs_of_nonneg hx]; linarith)
      (by rw [abs_of_nonpos hy]; linarith)
    linarith only [z, h₀, h₁, h₂, h₃]
  · have z := step (a := -0.75 * x) (by linarith) hy (by rw [abs_of_nonpos hx]; linarith)
      (by rw [abs_of_nonneg hy]; linarith)
    linarith only [z, h₀, h₁, h₂, h₃]
  have z := step (a := -0.75 * x) (b := -0.75 * y) (by linarith) (by linarith)
    (by rw [abs_of_nonpos hx]; linarith) (by rw [abs_of_nonpos hy]; linarith)
  linarith only [z, h₀, h₁, h₂, h₃]

private lemma both_compact {H : ℕ} (h : 11000000 ≤ (H : ℝ))
    {x y : ℝ} (hx : |x| ≤ 64) (hy : |y| ≤ 64) :
    0.999 * exp (x + y) ≤ both H x y := by
  rw [exp_add]
  refine le_trans ?_ (mul_le_mul (response_compact h hx) (response_compact h hy)
    (by positivity) (response_nn ..))
  linarith only [mul_nonneg (exp_pos x).le (exp_pos y).le]

/-- Comparison on the whole plane, with the same exponent for every graph. -/
theorem response_bound {H : ℕ} (h : 11000000 ≤ (H : ℝ)) (x y : ℝ) :
    0.886 + poly x y ≤ combine (both H) x y := by
  rcases le_total 64 (max |x| |y|) with hm | hm
  · exact response_tail h hm
  obtain ⟨hx, hy⟩ := max_le_iff.mp hm
  refine (compact_envelope hx hy).trans ?_
  have h₁ : |0.4 * y| ≤ 64 := by rw [abs_mul]; norm_num; linarith
  have h₂ : |-0.75 * y| ≤ 64 := by rw [abs_mul]; norm_num; linarith
  have h₃ : |-0.75 * x| ≤ 64 := by rw [abs_mul]; norm_num; linarith
  unfold envelope combine
  linarith only [both_compact h hx h₁, both_compact h hx h₂, both_compact h h₃ hy,
    both_compact h h₃ h₂]

end TruthMines.DiagonalRamsey.Twin
