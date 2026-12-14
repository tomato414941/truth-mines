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

theorem prices : Prices 0.444 0.55599 (1.25 + 0.000001) (1.25 + 0.000001)
    (1.25 * 1.4482) (1.25 * 1.4482) := by
  have hp := inv_log (n := 44400000000) (x := 81193100000) (by decide +kernel) (by decide)
  have hq := inv_log (n := 55599000000) (x := 58700500000) (by decide +kernel) (by decide)
  have ha := boost_log (p := 44400000000) (z := 40000000000) (x := 40606600000)
    (by decide +kernel) (by decide) (by decide) (by decide)
  have hb := boost_log (p := 55599000000) (z := 40000000000) (x := 27720600000)
    (by decide +kernel) (by decide) (by decide) (by decide)
  have hc := log_complement (n := 40000000000) (x := 51082500000) (by decide +kernel) (by decide)
  have ht := (log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < (↑(7 : ℕ) / ↑(4 : ℕ)))).mpr
    (plus_sound (x := 55961600000) (by decide +kernel) (by decide))
  have hr := inv_log (n := 49110000000) (x := 71110800000) (by decide +kernel) (by decide)
  have hs := inv_log (n := 38630000000) (x := 95114200000) (by decide +kernel) (by decide)
  have h₃ := diagonal_log (n := 3) (d := 1) (x := 109861200000)
    (by decide +kernel) (by decide) (by decide)
  have h₅ := diagonal_log (n := 582) (d := 100) (x := 176130000000)
    (by decide +kernel) (by decide) (by decide)
  have h₄ := diagonal_log (n := 406) (d := 100) (x := 140118200000)
    (by decide +kernel) (by decide) (by decide)
  norm_num [val, scale, boost] at *
  constructor
  · refine (add_le_add (b := (0.4911 : ℝ)) (d := 0.3863) ?_ ?_).trans (by norm_num)
    · apply (le_log_iff_exp_le (by norm_num)).mp
      norm_num [full, partialCost, charge, boost]
      linarith only [hp, hb, hc, hr]
    · apply (le_log_iff_exp_le (by norm_num)).mp
      norm_num [full, partialCost, charge, boost]
      linarith only [hq, ha, hc, hs]
  all_goals
    apply (le_log_iff_exp_le (by norm_num)).mp
    norm_num [full]
    linarith only [hp, hq, ht, h₃, h₄, h₅]

end TruthMines.DiagonalRamsey.Twin
