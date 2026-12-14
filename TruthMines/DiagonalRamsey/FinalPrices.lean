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

theorem middle : Prices 0.499995 0.499995 (1.5 + 0.000001) (1.2 + 0.000001)
    (1.5 * 1.28) (1.2 * 1.4835) := by
  have hp := inv_log (n := 49999500000) (x := 69315800000) (by decide +kernel) (by decide)
  have hq := inv_log (n := 49999500000) (x := 69315800000) (by decide +kernel) (by decide)
  have ha := boost_log (p := 49999500000) (z := 40000000000) (x := 33647800000)
    (by decide +kernel) (by decide) (by decide) (by decide)
  have hb := boost_log (p := 49999500000) (z := 40000000000) (x := 33647800000)
    (by decide +kernel) (by decide) (by decide) (by decide)
  have hc := log_complement (n := 40000000000) (x := 51082500000) (by decide +kernel) (by decide)
  have ht := (log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < (↑(7 : ℕ) / ↑(4 : ℕ)))).mpr
    (plus_sound (x := 55961600000) (by decide +kernel) (by decide))
  have hr := inv_log (n := 45800000000) (x := 78088700000) (by decide +kernel) (by decide)
  have hs := inv_log (n := 43900000000) (x := 82325600000) (by decide +kernel) (by decide)
  have h₇ := diagonal_log (n := 7) (d := 1) (x := 194591000000)
    (by decide +kernel) (by decide) (by decide)
  have h₆ := diagonal_log (n := 6) (d := 1) (x := 179175900000)
    (by decide +kernel) (by decide) (by decide)
  norm_num [val, scale, boost] at *
  constructor
  · refine (add_le_add (b := (0.458 : ℝ)) (d := 0.439) ?_ ?_).trans (by norm_num)
    · apply (le_log_iff_exp_le (by norm_num)).mp
      norm_num [full, partialCost, charge, boost]
      linarith only [hp, hb, hc, hr]
    · apply (le_log_iff_exp_le (by norm_num)).mp
      norm_num [full, partialCost, charge, boost]
      linarith only [hq, ha, hc, hs]
  all_goals
    apply (le_log_iff_exp_le (by norm_num)).mp
    norm_num [full]
    linarith only [hp, hq, ht, h₆, h₇]

theorem outer : Prices 0.56 0.43999 (1.5 + 0.000001) (1.2 + 0.000001)
    (1.5 * 1.28) (1.2 * 1.4835) := by
  have hp := inv_log (n := 56000000000) (x := 57981900000) (by decide +kernel) (by decide)
  have hq := inv_log (n := 43999000000) (x := 82100400000) (by decide +kernel) (by decide)
  have ha := boost_log (p := 56000000000) (z := 40000000000) (x := 27329400000)
    (by decide +kernel) (by decide) (by decide) (by decide)
  have hb := boost_log (p := 43999000000) (z := 40000000000) (x := 41152200000)
    (by decide +kernel) (by decide) (by decide) (by decide)
  have hc := log_complement (n := 40000000000) (x := 51082500000) (by decide +kernel) (by decide)
  have ht := (log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < (↑(7 : ℕ) / ↑(4 : ℕ)))).mpr
    (plus_sound (x := 55961600000) (by decide +kernel) (by decide))
  have hr := inv_log (n := 39600000000) (x := 92634200000) (by decide +kernel) (by decide)
  have hs := inv_log (n := 50000000000) (x := 69314800000) (by decide +kernel) (by decide)
  have h₇ := diagonal_log (n := 7) (d := 1) (x := 194591000000)
    (by decide +kernel) (by decide) (by decide)
  have h₆ := diagonal_log (n := 6) (d := 1) (x := 179175900000)
    (by decide +kernel) (by decide) (by decide)
  norm_num [val, scale, boost] at *
  constructor
  · refine (add_le_add (b := (0.396 : ℝ)) (d := 0.5) ?_ ?_).trans (by norm_num)
    · apply (le_log_iff_exp_le (by norm_num)).mp
      norm_num [full, partialCost, charge, boost]
      linarith only [hp, hb, hc, hr]
    · apply (le_log_iff_exp_le (by norm_num)).mp
      norm_num [full, partialCost, charge, boost]
      linarith only [hq, ha, hc, hs]
  all_goals
    apply (le_log_iff_exp_le (by norm_num)).mp
    norm_num [full]
    linarith only [hp, hq, ht, h₆, h₇]

end TruthMines.DiagonalRamsey.Twin
