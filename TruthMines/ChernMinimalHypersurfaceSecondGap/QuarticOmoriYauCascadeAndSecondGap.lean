import TruthMines.ChernMinimalHypersurfaceSecondGap.QuarticOmoriYauCascadeEngine
import TruthMines.ChernMinimalHypersurfaceSecondGap.LowAndMediumDimensionPinchingCertificates
import TruthMines.ChernMinimalHypersurfaceSecondGap.HighAndAsymptoticDimensionPinchingCertificates

/-!
# Improved Second Pinching Theorems for CSC Minimal Hypersurface Models (`S > (21 / 13) n`)

Combines the pure-kernel coupled `(s, x, ũ)` cascade soundness theorem (`checkCascade_sound`) with
the rational dimension-band certificates covering `4 ≤ n ≤ 8` at `t_* = 2 / 5` and all dimensions
`n ≥ 9` (including the infinite ray `n ≥ 1501`) at `t_* = 8 / 21`.

Note on formalization boundary: all theorems below are proved over the principal-frame 4-jet and
maximum-principle model structures `CompleteCSCMinimalHypersurfaceModel` and
`CompactCSCMinimalHypersurfaceModel` (verified non-vacuous at `S = 0`, `S = n`, and `S = 2 n` for
`n = 3`), as Riemannian submanifold immersions into `𝕊^{n+1}(1)` and the PDE Omori–Yau maximum
principle lie outside current Mathlib scope.

## Main Results

* `second_gap_gt_5_div_3_of_le_8` & `compact_second_gap_gt_5_div_3_of_le_8`:
  for `4 ≤ n ≤ 8`, `S > n` implies `S > (5 / 3) n`.
* `second_gap_gt_21_div_13` & `compact_second_gap_gt_21_div_13`:
  for every dimension `n ≥ 4`, `S > n` implies `S > (21 / 13) n`, strictly improving the
  `S > (8 / 5) n` all-dimension bound of Li–Xu–Xu–Zhao (`arXiv:2611.40480v1`, November 30, 2026)
  and the `S > (3 / 2) n` bound of Cheng–Li–Wei–Yin (`arXiv:2610.05276v2`, October 2026).
* `csc_minimal_hypersurface_pinching_dichotomy` &
  `csc_minimal_hypersurface_low_dim_pinching_dichotomy`:
  full first-and-second-gap pinching dichotomies `S = 0 ∨ S = n ∨ (21 / 13) n < S` (all `n ≥ 4`)
  and `S = 0 ∨ S = n ∨ (5 / 3) n < S` (`4 ≤ n ≤ 8`).
-/

set_option autoImplicit false

namespace TruthMines.ChernMinimalHypersurfaceSecondGap

/-- **Low-Dimension Improved Second Pinching Bound (`S > (5 / 3) n` for `4 ≤ n ≤ 8`)**:
every complete CSC minimal hypersurface model `M : CompleteCSCMinimalHypersurfaceModel n S` of
dimension `4 ≤ n ≤ 8` with `S > n` satisfies `(5 / 3) n < S`. -/
theorem second_gap_gt_5_div_3_of_le_8 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn8 : n ≤ 8)
    (M : CompleteCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (5 / 3 : ℝ) * (n : ℝ) < S := by
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hS : 0 < S := by linarith only [hn4_r, hnS]
  apply gt_5_div_3_of_t_gt hS
  interval_cases n
  · exact checkCascade_sound M (bandValid_interval 4 4 4 (by decide) (by decide) (by decide))
      hnS steps25N4_valid
  · exact checkCascade_sound M (bandValid_interval 5 5 5 (by decide) (by decide) (by decide))
      hnS steps25N5_valid
  · exact checkCascade_sound M (bandValid_interval 6 6 6 (by decide) (by decide) (by decide))
      hnS steps25N6_valid
  · exact checkCascade_sound M (bandValid_interval 7 7 7 (by decide) (by decide) (by decide))
      hnS steps25N7_valid
  · exact checkCascade_sound M (bandValid_interval 8 8 8 (by decide) (by decide) (by decide))
      hnS steps25N8_valid

/-- **Closed Low-Dimension Improved Second Pinching Bound (`S > (5 / 3) n` for `4 ≤ n ≤ 8`)**:
every closed CSC minimal hypersurface model `M : CompactCSCMinimalHypersurfaceModel n S` of
dimension `4 ≤ n ≤ 8` with `S > n` satisfies `(5 / 3) n < S`. -/
theorem compact_second_gap_gt_5_div_3_of_le_8 {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn8 : n ≤ 8)
    (M : CompactCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (5 / 3 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_5_div_3_of_le_8 hn4 hn8 M.toCompleteModel hnS

/-- **All-Dimensions Improved Second Pinching Bound (`S > (21 / 13) n` for all `n ≥ 4`)**:
every complete CSC minimal hypersurface model `M : CompleteCSCMinimalHypersurfaceModel n S` of
dimension `n ≥ 4` with `S > n` satisfies `(21 / 13) n < S`, strictly surpassing the
`S > (8 / 5) n` bound of Li–Xu–Xu–Zhao (`arXiv:2611.40480v1`). -/
theorem second_gap_gt_21_div_13 {n : ℕ} {S : ℝ}
    (hn : 4 ≤ n)
    (M : CompleteCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (21 / 13 : ℝ) * (n : ℝ) < S := by
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hS : 0 < S := by linarith only [hn4_r, hnS]
  by_cases h8 : n ≤ 8
  · have hlow := second_gap_gt_5_div_3_of_le_8 hn h8 M hnS
    linarith only [hn4_r, hlow]
  · apply gt_21_div_13_of_t_gt hS
    by_cases h11 : n ≤ 11
    · exact checkCascade_sound M (bandValid_interval 9 11 n (by decide) (by omega) h11)
        hnS steps821N9To11_valid
    · by_cases h16 : n ≤ 16
      · exact checkCascade_sound M (bandValid_interval 12 16 n (by decide) (by omega) h16)
          hnS steps821N12To16_valid
      · by_cases h25 : n ≤ 25
        · exact checkCascade_sound M (bandValid_interval 17 25 n (by decide) (by omega) h25)
            hnS steps821N17To25_valid
        · by_cases h42 : n ≤ 42
          · exact checkCascade_sound M (bandValid_interval 26 42 n (by decide) (by omega) h42)
              hnS steps821N26To42_valid
          · by_cases h80 : n ≤ 80
            · exact checkCascade_sound M (bandValid_interval 43 80 n (by decide) (by omega) h80)
                hnS steps821N43To80_valid
            · by_cases h200 : n ≤ 200
              · exact checkCascade_sound M (bandValid_interval 81 200 n (by decide) (by omega) h200)
                  hnS steps821N81To200_valid
              · by_cases h600 : n ≤ 600
                · exact checkCascade_sound M
                    (bandValid_interval 201 600 n (by decide) (by omega) h600)
                    hnS steps821N201To600_valid
                · by_cases h1500 : n ≤ 1500
                  · exact checkCascade_sound M
                      (bandValid_interval 601 1500 n (by decide) (by omega) h1500)
                      hnS steps821N601To1500_valid
                  · exact checkCascade_sound M
                      (bandValid_ray 1501 n (by decide) (by omega))
                      hnS steps821N1501Inf_valid

/-- **Closed CSC Minimal Hypersurface All-Dimensions Pinching Bound (`S > (21 / 13) n`, `n ≥ 4`)**:
every closed CSC minimal hypersurface model `M : CompactCSCMinimalHypersurfaceModel n S` of
dimension `n ≥ 4` with `S > n` satisfies `(21 / 13) n < S`. -/
theorem compact_second_gap_gt_21_div_13 {n : ℕ} {S : ℝ}
    (hn : 4 ≤ n)
    (M : CompactCSCMinimalHypersurfaceModel n S) (hnS : (n : ℝ) < S) :
    (21 / 13 : ℝ) * (n : ℝ) < S :=
  second_gap_gt_21_div_13 hn M.toCompleteModel hnS

/-- **Complete CSC Minimal Hypersurface First-and-Second-Gap Pinching Dichotomy (`n ≥ 4`)**:
every complete CSC minimal hypersurface model `M : CompleteCSCMinimalHypersurfaceModel n S` of
dimension `n ≥ 4` satisfies `S = 0 ∨ S = n ∨ (21 / 13) n < S`. -/
theorem csc_minimal_hypersurface_pinching_dichotomy {n : ℕ} {S : ℝ}
    (hn : 4 ≤ n) (M : CompleteCSCMinimalHypersurfaceModel n S) :
    S = 0 ∨ S = (n : ℝ) ∨ (21 / 13 : ℝ) * (n : ℝ) < S := by
  by_cases hle : S ≤ (n : ℝ)
  · rcases simons_first_gap_complete M hle with h0 | hn0
    · exact Or.inl h0
    · exact Or.inr (Or.inl hn0)
  · push Not at hle
    exact Or.inr (Or.inr (second_gap_gt_21_div_13 hn M hle))

/-- **Complete Low-Dimension First-and-Second-Gap Pinching Dichotomy (`4 ≤ n ≤ 8`)**:
every complete CSC minimal hypersurface model `M : CompleteCSCMinimalHypersurfaceModel n S` of
dimension `4 ≤ n ≤ 8` satisfies `S = 0 ∨ S = n ∨ (5 / 3) n < S`. -/
theorem csc_minimal_hypersurface_low_dim_pinching_dichotomy {n : ℕ} {S : ℝ}
    (hn4 : 4 ≤ n) (hn8 : n ≤ 8) (M : CompleteCSCMinimalHypersurfaceModel n S) :
    S = 0 ∨ S = (n : ℝ) ∨ (5 / 3 : ℝ) * (n : ℝ) < S := by
  by_cases hle : S ≤ (n : ℝ)
  · rcases simons_first_gap_complete M hle with h0 | hn0
    · exact Or.inl h0
    · exact Or.inr (Or.inl hn0)
  · push Not at hle
    exact Or.inr (Or.inr (second_gap_gt_5_div_3_of_le_8 hn4 hn8 M hle))

end TruthMines.ChernMinimalHypersurfaceSecondGap
