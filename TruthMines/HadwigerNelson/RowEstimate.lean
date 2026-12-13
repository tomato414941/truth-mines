import TruthMines.HadwigerNelson.CircularEstimate
import TruthMines.HadwigerNelson.Placement

/-!
# Saving angular mass across a row

At each height choose a cut `r` and count the first choice to its left,
the second to its right. We keep the saving from using the joint test.
-/

noncomputable section

open MeasureTheory Set Real Function

namespace TruthMines.HadwigerNelson

def saved (S : Finset ℝ) (w t r : ℝ) : ℝ :=
  ∫ x in w - 1..r, saving S w t x

theorem ii_saving (S : Finset ℝ) (w t a b : ℝ) :
    IntervalIntegrable (saving S w t) volume a b :=
  ((Continuous.intervalIntegrable (continuous_price w t) a b).const_mul
    (S.card : ℝ)).sub (ii_cost S w t a b)

theorem ii_slice (S : Finset ℝ) (w t r a b : ℝ) :
    IntervalIntegrable (fun u => saving S w t (r - u)) volume a b := by
  simpa only [sub_sub_cancel] using (ii_saving S w t (r - a) (r - b)).comp_sub_left r

theorem saved_eq (S : Finset ℝ) (w t r : ℝ) :
    saved S w t r = S.card * (∫ x in w - 1..r, price w t x) -
      ∫ x in w - 1..r, cost S w t x := by
  unfold saved saving
  rw [intervalIntegral.integral_sub
    (((continuous_price w t).intervalIntegrable _ _).const_mul _) (ii_cost S w t _ _),
    intervalIntegral.integral_const_mul]

theorem row_estimate (S : Finset ℝ) {w t r : ℝ} (ht : 1 / 4 ≤ t) (ht' : t ≤ 3 / 8)
    (hc : Cut w r) :
    row S w t + saved S w t r + saved S w (3 / 4 - t) (w - r) ≤ S.card * baseline w t r := by
  have he := intervalIntegral.integral_comp_sub_left (a := w - 1) (b := w - r) (cost S w t) w
  rw [sub_sub_cancel, sub_sub_cancel] at he
  have hs (x : ℝ) : cost S w t (w - x) = cost S w (3 / 4 - t) x := by
    rw [← cost_symm S w t (w - x), sub_sub_cancel w x]
  simp_rw [hs] at he
  unfold row
  rw [saved_eq, saved_eq, he, ← intervalIntegral.integral_add_adjacent_intervals
    (ii_cost S w t _ r) (ii_cost S w t _ _)]
  linarith [mul_le_mul_of_nonneg_left (integral_prices ht ht' hc) (Nat.cast_nonneg (α := ℝ) S.card)]

theorem saved_slice (S : Finset ℝ) {w t r b : ℝ} (ht : 1 / 4 ≤ t) (ht' : t ≤ 1 / 2)
    (hc : 867 / 1000 ≤ w - r) (hb : 0 ≤ b) (hr : w - 1 ≤ r - b) :
    (∫ u in (0 : ℝ)..b, saving S w t (r - u)) ≤ saved S w t r := by
  rw [intervalIntegral.integral_comp_sub_left, sub_zero]
  unfold saved
  refine intervalIntegral.integral_mono_interval hr (by linarith) le_rfl ?_ (ii_saving S w t _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact saving_nonneg S ht ht' (by linarith [hx.2] : 867 / 1000 ≤ w - x)

end TruthMines.HadwigerNelson
