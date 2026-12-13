import TruthMines.LonelyRunnerSpectralGap.Defs

set_option autoImplicit false

/-!
# Mixed Loneliness Parameter Spaces and Shifted Mixed Thresholds

Core definitions for the Mixed Lonely Runner Conjecture (`MLRC(d)`), the `k`-dimensional mixed
loneliness parameter space (`MLPS_k`), its coordinatewise upper boundary, and the shifted mixed
loneliness parameter space (`SMLPS_k`), following Alathea Jensen, *Mixed thresholds in the Lonely
Runner Conjecture*, `arXiv:2605.27941v1` (May 2026), Section 2.1 and Section 5.
-/

namespace TruthMines.LonelyRunnerMixedThresholds

open TruthMines.LonelyRunnerSpectralGap

/-- A threshold vector `d : Fin k → ℝ` lies in `(0, 1 / 2]^k` (strictly off all coordinate
hyperplanes `d i = 0`, matching Jensen, `arXiv:2605.27941v1`, Definitions 1–2). -/
def IsValidThresholdVec {k : ℕ} (d : Fin k → ℝ) : Prop :=
  ∀ i : Fin k, 0 < d i ∧ d i ≤ 1 / 2

/-- A `k`-tuple of distinct positive integer speeds `(s_0, …, s_{k - 1})`. -/
def IsDistinctPosSpeeds {k : ℕ} (s : Fin k → ℕ) : Prop :=
  (∀ i : Fin k, 0 < s i) ∧ Function.Injective s

/-- **Mixed Lonely Runner Conjecture predicate (`MLRC(d)`)**: for every `k`-tuple of distinct
positive integer speeds `s`, there exists a real time `t` such that `‖s_i t‖ ≥ d_i` for every `i`
(Jensen, `arXiv:2605.27941v1`, Section 2.1, Definition 1). -/
def HoldsMixedLRC {k : ℕ} (d : Fin k → ℝ) : Prop :=
  ∀ s : Fin k → ℕ, IsDistinctPosSpeeds s →
    ∃ t : ℝ, ∀ i : Fin k, d i ≤ distInt ((s i : ℝ) * t)

/-- **`k`-dimensional mixed loneliness parameter space (`MLPS_k`)**:
`{d ∈ (0, 1 / 2]^k : MLRC(d) holds}` (Jensen, `arXiv:2605.27941v1`, Section 2.1, Definition 2). -/
def mixedLonelinessParamSpace (k : ℕ) : Set (Fin k → ℝ) :=
  {d | IsValidThresholdVec d ∧ HoldsMixedLRC d}

/-- **Coordinatewise upper boundary of `MLPS_k`**: `d ∈ MLPS_k` and increasing any single
coordinate `d i` by any `ε > 0` leaves `MLPS_k` (Jensen, `arXiv:2605.27941v1`, Section 5, p. 15:
*"it is impossible to increase any of its coordinates without leaving the space"*). -/
def IsCoordUpperBoundary {k : ℕ} (d : Fin k → ℝ) : Prop :=
  d ∈ mixedLonelinessParamSpace k ∧
    ∀ (i : Fin k) (ε : ℝ), 0 < ε →
      Function.update d i (d i + ε) ∉ mixedLonelinessParamSpace k

/-- **Shifted Mixed Lonely Runner predicate (`SMLRC(d)`)**: for every `k`-tuple of distinct
positive integer speeds `s` and every `k`-tuple of real starting positions `α`, there exists a real
time `t` such that `‖s_i t + α_i‖ ≥ d_i` for every `i` (Jensen, `arXiv:2605.27941v1`, Section 5,
Question 5). -/
def HoldsShiftedMixedLRC {k : ℕ} (d : Fin k → ℝ) : Prop :=
  ∀ s : Fin k → ℕ, IsDistinctPosSpeeds s →
    ∀ α : Fin k → ℝ, ∃ t : ℝ, ∀ i : Fin k, d i ≤ distInt ((s i : ℝ) * t + α i)

/-- **`k`-dimensional shifted mixed loneliness parameter space (`SMLPS_k`)**:
`{d ∈ (0, 1 / 2]^k : SMLRC(d) holds}`. -/
def shiftedMixedLonelinessParamSpace (k : ℕ) : Set (Fin k → ℝ) :=
  {d | IsValidThresholdVec d ∧ HoldsShiftedMixedLRC d}

end TruthMines.LonelyRunnerMixedThresholds
