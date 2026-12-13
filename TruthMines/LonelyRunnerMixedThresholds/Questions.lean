import TruthMines.Frontier
import TruthMines.LonelyRunnerMixedThresholds.NonFiniteDetermination
import TruthMines.LonelyRunnerMixedThresholds.BoundaryConvexHull
import TruthMines.LonelyRunnerMixedThresholds.StaircaseAndShiftedSpaces

set_option autoImplicit false

/-!
# Mixed Loneliness Parameter Spaces: Settled Questions and Open Frontier

Kernel-checked resolutions of Questions 2, 3 (`k = 3`), 4, and 5 (`k = 2` and `k ≥ 3` separation)
from Alathea Jensen, *Mixed thresholds in the Lonely Runner Conjecture*, `arXiv:2605.27941v1`
(May 27, 2026), Section 5, pp. 14–15, together with remaining open frontier questions on
mixed loneliness parameter spaces.
-/

namespace TruthMines.LonelyRunnerMixedThresholds

open MeasureTheory Set

/-- **Settled (Jensen `arXiv:2605.27941v1`, Section 5, Question 2)** —
For every `k ≥ 3`, `mixedLonelinessParamSpace k` is non-convex and is not equal to any finite union
of convex subsets of `ℝ^k`. -/
@[open_question, search_keys "Lonely Runner Conjecture" "mixed thresholds"
  "mixed loneliness parameter space" "non-convexity" "finite union of convex sets"]
def MixedLonelinessNonConvexAndNoFiniteConvexUnion : Prop :=
  (∀ k : ℕ, 3 ≤ k → ¬ Convex ℝ (mixedLonelinessParamSpace k)) ∧
  (∀ k : ℕ, 3 ≤ k → ∀ F : Finset (Set (Fin k → ℝ)),
    (∀ C ∈ F, Convex ℝ C) → mixedLonelinessParamSpace k ≠ ⋃ C ∈ F, C)

theorem mixedLonelinessNonConvexAndNoFiniteConvexUnion_proved :
    MixedLonelinessNonConvexAndNoFiniteConvexUnion :=
  ⟨fun _ hk ↦ mlps_not_convex hk,
   fun _ hk F hconv ↦ mlps_not_finite_union_of_convex hk F hconv⟩

/-- **Settled (Jensen `arXiv:2605.27941v1`, Section 5, Question 3 at `k = 3`)** —
In dimension `k = 3`, the classical Lonely Runner threshold vector `c₃ = (1/4, 1/4, 1/4)` lies in
the convex hull of three pairwise distinct boundary points `b₁, b₂, b₃ ∈ MLPS_3 \ {c₃}` (lying on
both `IsCoordUpperBoundary` and `frontier (mixedLonelinessParamSpace 3)`), whereas in dimension
`k = 2`, `c₂ = (1/3, 1/3) ∉ convexHull ℝ (MLPS_2 \ {c₂})`. -/
@[open_question, search_keys "Lonely Runner Conjecture" "mixed thresholds"
  "classical LRC boundary convex hull" "MLPS_3" "coordinate upper boundary"]
def ClassicalLrcThreeInConvexHullOfOtherBoundary : Prop :=
  let c3 : Fin 3 → ℝ := fun _ => 1 / 4
  let c2 : Fin 2 → ℝ := fun _ => 1 / 3
  (∃ b1 b2 b3 : Fin 3 → ℝ,
    b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
    b1 ≠ c3 ∧ b2 ≠ c3 ∧ b3 ≠ c3 ∧
    IsCoordUpperBoundary b1 ∧ IsCoordUpperBoundary b2 ∧ IsCoordUpperBoundary b3 ∧
    b1 ∈ frontier (mixedLonelinessParamSpace 3) ∧
    b2 ∈ frontier (mixedLonelinessParamSpace 3) ∧
    b3 ∈ frontier (mixedLonelinessParamSpace 3) ∧
    (1 / 3 : ℝ) • b1 + (1 / 3 : ℝ) • b2 + (1 / 3 : ℝ) • b3 = c3 ∧
    c3 ∈ convexHull ℝ ({b1, b2, b3} : Set (Fin 3 → ℝ))) ∧
  c2 ∉ convexHull ℝ (mixedLonelinessParamSpace 2 \ {c2})

theorem classicalLrcThreeInConvexHullOfOtherBoundary_proved :
    ClassicalLrcThreeInConvexHullOfOtherBoundary :=
  classical_lrc_three_in_convexHull_other_boundary

/-- **Settled (Jensen `arXiv:2605.27941v1`, Section 5, Question 4)** —
For every `k ≥ 3` and every finite collection `F` of `k`-tuples of speeds, `MLPS_k` is not cut out
by `F`: there exists `d ∈ (0, 1/2]^k \ MLPS_k` satisfying mixed loneliness on every distinct-speed
tuple `s ∈ F`. -/
@[open_question, search_keys "Lonely Runner Conjecture" "mixed thresholds"
  "finitely determined" "finite speed test set" "MLPS_k"]
def MixedLonelinessNotFinitelyDetermined : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ F : Finset (Fin k → ℕ),
    ∃ d : Fin k → ℝ, IsValidThresholdVec d ∧
      (∀ s ∈ F, IsDistinctPosSpeeds s →
        ∃ t : ℝ, ∀ i : Fin k, d i ≤ TruthMines.LonelyRunnerSpectralGap.distInt ((s i : ℝ) * t)) ∧
      d ∉ mixedLonelinessParamSpace k

theorem mixedLonelinessNotFinitelyDetermined_proved :
    MixedLonelinessNotFinitelyDetermined :=
  fun _ hk F ↦ mlps_not_finitely_determined hk F

/-- **Settled (Jensen `arXiv:2605.27941v1`, Section 5, Question 5 — `k = 2` Exact Equality & `k ≥ 3` Strict Separation)** —
`shiftedMixedLonelinessParamSpace 2 = mixedLonelinessParamSpace 2 = {d ∈ (0, 1/2]^2 | 2 d_0 + d_1 ≤ 1 ∧ d_0 + 2 d_1 ≤ 1}`,
whereas `shiftedMixedLonelinessParamSpace k ⊂ mixedLonelinessParamSpace k` strictly for all `k ≥ 3`. -/
@[open_question, search_keys "Lonely Runner Conjecture" "shifted Lonely Runner"
  "shifted mixed thresholds" "SMLPS" "phase shifts"]
def ShiftedMixedLonelinessTwoEqAndHigherStrictSubset : Prop :=
  (shiftedMixedLonelinessParamSpace 2 = mixedLonelinessParamSpace 2 ∧
    mixedLonelinessParamSpace 2 =
      {d : Fin 2 → ℝ | IsValidThresholdVec d ∧ 2 * d 0 + d 1 ≤ 1 ∧ d 0 + 2 * d 1 ≤ 1}) ∧
  (∀ k : ℕ, 3 ≤ k → shiftedMixedLonelinessParamSpace k ⊂ mixedLonelinessParamSpace k)

theorem shiftedMixedLonelinessTwoEqAndHigherStrictSubset_proved :
    ShiftedMixedLonelinessTwoEqAndHigherStrictSubset :=
  ⟨smlps_two_eq_mlps_two, fun _ hk ↦ smlps_strict_ssubset_mlps hk⟩

/-! ### Open Frontier Questions -/

/-- **Open Frontier (Jensen `arXiv:2605.27941v1`, Section 5, Question 3 for `k ≥ 4`)** —
Does the classical Lonely Runner point `(1 / (k + 1), …, 1 / (k + 1))` lie in both
`mixedLonelinessParamSpace k` and the convex hull of pairwise distinct boundary points of
`mixedLonelinessParamSpace k \ {(1 / (k + 1), …, 1 / (k + 1))}` for every `k ≥ 4`? -/
@[open_question, search_keys "Lonely Runner Conjecture" "mixed thresholds"
  "classical LRC boundary convex hull" "higher dimensions k >= 4"]
def ClassicalLrcHigherDimInConvexHullOfOtherBoundary : Prop :=
  ∀ k : ℕ, 4 ≤ k →
    let ck : Fin k → ℝ := fun _ => 1 / ((k + 1 : ℕ) : ℝ)
    ck ∈ mixedLonelinessParamSpace k ∧
      ck ∈ convexHull ℝ ({b : Fin k → ℝ | IsCoordUpperBoundary b ∧ b ≠ ck})

/-- **Open Frontier (Jensen `arXiv:2605.27941v1`, Section 5, Question 5 — Convexity / Polyhedrality of `SMLPS_3`)** —
Whereas `MLPS_3` is neither convex nor a finite union of convex sets and fails finite speed
determination, is the shifted mixed loneliness parameter space `shiftedMixedLonelinessParamSpace 3`
finitely determined by explicit linear inequalities (and hence convex inside `(0, 1/2]^3`)? -/
@[open_question, search_keys "shifted Lonely Runner Conjecture" "shifted mixed thresholds"
  "SMLPS_3" "convexity of shifted parameter space"]
def ShiftedMixedLonelinessThreeConvex : Prop :=
  Convex ℝ (shiftedMixedLonelinessParamSpace 3)

end TruthMines.LonelyRunnerMixedThresholds
