module

public import TruthMines.DiagonalRamsey.Symmetry
public import TruthMines.DiagonalRamsey.Fixed

/-!
# Checking the endpoint inequalities

The log bounds all use the same integer power tests as the one-layer estimates.
-/

@[expose] public section

noncomputable section
namespace TruthMines.DiagonalRamsey.Twin

open Real

open Cert

private theorem estimates {p q J K u v l f c d r s x y : ℝ}
    (hp : -log p ≤ l ∧ charge p 0.38 ≤ c) (hq : -log q ≤ f ∧ charge q 0.38 ≤ d)
    (hr : -log r ≤ x) (hs : -log s ≤ y)
    (hj : 0 ≤ J) (hk : 0 ≤ K) (hr' : 0 < r) (hs' : 0 < s) (hm : r + s ≤ 0.89055)
    (h₁ : -u + J * l + K * d + 0.000003 ≤ -x) (h₂ : -v + K * f + J * c + 0.000003 ≤ -y)
    (h₃ : J * l + K * 0.559616 + 0.000002 ≤ 2.302585)
    (h₄ : K * f + J * 0.559616 + 0.000002 ≤ 2.302585)
    (h₅ : (J + K) * 0.559616 + 0.000002 ≤ 2.079441) :
    Prices p q J K u v := by
  have ht := (log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < (↑(7 : ℕ) / ↑(4 : ℕ)))).mpr
    (plus_sound (x := 55961600000) (by decide +kernel) (by decide))
  have h₁₀ := diagonal_log (n := 10) (d := 1) (x := 230258500000)
    (by decide +kernel) (by decide) (by decide)
  have h₈ := diagonal_log (n := 8) (d := 1) (x := 207944100000)
    (by decide +kernel) (by decide) (by decide)
  norm_num [val, scale] at ht h₁₀ h₈
  have hJ := mul_le_mul_of_nonneg_left hp.1 hj
  have hK := mul_le_mul_of_nonneg_left hq.1 hk
  constructor
  · refine (add_le_add ((le_log_iff_exp_le hr').mp ?_) ((le_log_iff_exp_le hs').mp ?_)).trans hm
    · unfold full partialCost
      linarith only [h₁, hr, hJ, mul_le_mul_of_nonneg_left hq.2 hk]
    · unfold full partialCost
      linarith only [h₂, hs, hK, mul_le_mul_of_nonneg_left hp.2 hj]
  all_goals
    apply (le_log_iff_exp_le (by norm_num)).mp
    norm_num [full] at *
    linarith only [hJ, hK, h₁₀, h₈, h₃, h₄, h₅,
      mul_le_mul_of_nonneg_left ht.le hj, mul_le_mul_of_nonneg_left ht.le hk]

private theorem at499995 : -log 0.499995 ≤ 0.6931572 ∧ charge 0.499995 0.38 ≤ 0.074049 := by
  have hp := inv_log (n := 49999500000) (x := 69315720000) (by decide +kernel) (by decide)
  have ha := boost_log (p := 49999500000) (z := 38000000000) (x := 32208910000)
    (by decide +kernel) (by decide) (by decide) (by decide)
  have hc := log_complement (n := 38000000000) (x := 47803580000) (by decide +kernel) (by decide)
  norm_num [val, scale, charge, boost] at *
  constructor <;> linarith

private theorem at516000 : -log 0.516 ≤ 0.6616486 ∧ charge 0.516 0.38 ≤ 0.06993 := by
  have hp := inv_log (n := 51600000000) (x := 66164860000) (by decide +kernel) (by decide)
  have ha := boost_log (p := 51600000000) (z := 38000000000) (x := 30485930000)
    (by decide +kernel) (by decide) (by decide) (by decide)
  have hc := log_complement (n := 38000000000) (x := 47803580000) (by decide +kernel) (by decide)
  norm_num [val, scale, charge, boost] at *
  constructor <;> linarith

private theorem at483990 : -log 0.48399 ≤ 0.7256911 ∧ charge 0.48399 0.38 ≤ 0.078384 := by
  have hp := inv_log (n := 48399000000) (x := 72569110000) (by decide +kernel) (by decide)
  have ha := boost_log (p := 48399000000) (z := 38000000000) (x := 34013710000)
    (by decide +kernel) (by decide) (by decide) (by decide)
  have hc := log_complement (n := 38000000000) (x := 47803580000) (by decide +kernel) (by decide)
  norm_num [val, scale, charge, boost] at *
  constructor <;> linarith

private theorem at563000 : -log 0.563 ≤ 0.5744757 ∧ charge 0.563 0.38 ≤ 0.058927 := by
  have hp := inv_log (n := 56300000000) (x := 57447570000) (by decide +kernel) (by decide)
  have ha := boost_log (p := 56300000000) (z := 38000000000) (x := 25847650000)
    (by decide +kernel) (by decide) (by decide) (by decide)
  have hc := log_complement (n := 38000000000) (x := 47803580000) (by decide +kernel) (by decide)
  norm_num [val, scale, charge, boost] at *
  constructor <;> linarith

private theorem at436990 : -log 0.43699 ≤ 0.827845 ∧ charge 0.43699 0.38 ≤ 0.092531 := by
  have hp := inv_log (n := 43699000000) (x := 82784500000) (by decide +kernel) (by decide)
  have ha := boost_log (p := 43699000000) (z := 38000000000) (x := 39849770000)
    (by decide +kernel) (by decide) (by decide) (by decide)
  have hc := log_complement (n := 38000000000) (x := 47803580000) (by decide +kernel) (by decide)
  norm_num [val, scale, charge, boost] at *
  constructor <;> linarith

theorem innerLeft : Prices 0.499995 0.499995 (1.63 + 0.000001) (1.54 + 0.000001)
    (1.63 * 1.2555) (1.54 * 1.3015) := by
  have hr := inv_log (n := 44817300000) (x := 80257600000) (by decide +kernel) (by decide)
  have hs := inv_log (n := 44213500000) (x := 81614010000) (by decide +kernel) (by decide)
  norm_num [val, scale] at hr hs
  apply estimates at499995 at499995 hr.le hs.le <;> norm_num

theorem innerRight : Prices 0.516 0.48399 (1.63 + 0.000001) (1.54 + 0.000001)
    (1.63 * 1.2555) (1.54 * 1.3015) := by
  have hr := inv_log (n := 42858800000) (x := 84725920000) (by decide +kernel) (by decide)
  have hs := inv_log (n := 46174000000) (x := 77275340000) (by decide +kernel) (by decide)
  norm_num [val, scale] at hr hs
  apply estimates at516000 at483990 hr.le hs.le <;> norm_num

theorem outerLeft : Prices 0.516 0.48399 (1.84 + 0.000001) (1.38 + 0.000001)
    (1.84 * 1.1665) (1.38 * 1.3985) := by
  have hr := inv_log (n := 44010100000) (x := 82075110000) (by decide +kernel) (by decide)
  have hs := inv_log (n := 44941900000) (x := 79979970000) (by decide +kernel) (by decide)
  norm_num [val, scale] at hr hs
  apply estimates at516000 at483990 hr.le hs.le <;> norm_num

theorem outerRight : Prices 0.563 0.43699 (1.84 + 0.000001) (1.38 + 0.000001)
    (1.84 * 1.1665) (1.38 * 1.3985) := by
  have hr := inv_log (n := 38227200000) (x := 96162290000) (by decide +kernel) (by decide)
  have hs := inv_log (n := 50708800000) (x := 67907080000) (by decide +kernel) (by decide)
  norm_num [val, scale] at hr hs
  apply estimates at563000 at436990 hr.le hs.le <;> norm_num

end TruthMines.DiagonalRamsey.Twin
