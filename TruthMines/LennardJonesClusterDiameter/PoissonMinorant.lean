module

public import TruthMines.LennardJonesClusterDiameter.Defs
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TruthMines.Core.Geometry.SphericalBesselProfiles

/-!
# Positive-Definite Rational Poisson Minorant and Weighted 3D Stability Bound

Constructs a closed-form 7-term zero-mean 3D Poisson radial minorant
`V₂(r) = ∑_{m, n} g_m g_n · 2 (b_m + b_n) / (r² + (b_m + b_n)²)²` and proves:

1. **Pointwise minorization (`poissonMinorantSq_le_ljPairPotential`)**: for every `r > 0`,
   `V₂(r) ≤ V_LJ(r) = r⁻¹² - 2 r⁻⁶`, certified by an exact four-square Markov–Lukács
   sum-of-squares polynomial identity in `s = r² > 0` with strictly positive rational slack.
2. **Weighted 3D Bochner positivity (`weighted_lj_lower_bound`)**: integrating
   `κ² (∑_m g_m e^{-b_m κ})² ≥ 0` against `sphericalOmega_matrix_posSemidef` (`d = 3`) on `[0, T]`
   via an explicit elementary antiderivative and sending `T → ∞` yields, for every collision-free
   configuration `X : Fin N → ℝ³` and arbitrary nonnegative particle weights `w : Fin N → ℝ`,
   `-(2969 / 250) * ∑_i w_i² ≤ ∑_{i < j} w_i w_j V_LJ(dist(X_i, X_j))`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.LennardJonesClusterDiameter

open Filter Topology MeasureTheory
open TruthMines.Core.SphericalRotationalAverage
open TruthMines.Core.SphericalBesselProfiles

/-- Scale parameters `b_0, ..., b_6 ∈ {1/4, 2/4, 3/4, 4/4, 5/4, 7/4, 9/4}` of the 7-term
3D Poisson spectral factor. -/
noncomputable def poissonScale : Fin 7 → ℝ
  | 0 => 1 / 4
  | 1 => 2 / 4
  | 2 => 3 / 4
  | 3 => 4 / 4
  | 4 => 5 / 4
  | 5 => 7 / 4
  | 6 => 9 / 4

theorem poissonScale_pos (i : Fin 7) : 0 < poissonScale i := by
  fin_cases i <;> norm_num [poissonScale]

/-- Zero-sum rational weights `g_0, ..., g_6` (`∑_m g_m = 0`) of the 7-term 3D Poisson spectral
factor. -/
noncomputable def poissonWeight : Fin 7 → ℝ
  | 0 => -228019 / 100000
  | 1 => 3431751 / 100000
  | 2 => -10975400 / 100000
  | 3 => 15707608 / 100000
  | 4 => -9887121 / 100000
  | 5 => 2441603 / 100000
  | 6 => -490422 / 100000

/-- Rational radial minorant `V₂(√s)` evaluated at squared distance `s = r²`. -/
noncomputable def poissonMinorantSq (s : ℝ) : ℝ :=
  ∑ i : Fin 7, ∑ j : Fin 7,
    poissonWeight i * poissonWeight j *
      (2 * (poissonScale i + poissonScale j)) /
        (s + (poissonScale i + poissonScale j) ^ 2) ^ 2

theorem poissonMinorantSq_zero_le :
    poissonMinorantSq 0 ≤ 2 * (2969 / 250 : ℝ) := by
  unfold poissonMinorantSq
  simp only [Fin.sum_univ_seven, poissonWeight, poissonScale]
  norm_num

private noncomputable def groupedMinorant (s : ℝ) : ℝ :=
  (51992664361 / 10000000000 : ℝ) / (s + (1 / 4 : ℝ)) ^ 2 +
  (-2347513293807 / 10000000000 : ℝ) / (s + (9 / 16 : ℝ)) ^ 2 +
  (16782114391201 / 5000000000 : ℝ) / (s + (1 : ℝ)) ^ 2 +
  (-1288952281061 / 62500000 : ℝ) / (s + (25 / 16 : ℝ)) ^ 2 +
  (349166260454721 / 5000000000 : ℝ) / (s + (9 / 4 : ℝ)) ^ 2 +
  (-1444291927554497 / 10000000000 : ℝ) / (s + (49 / 16 : ℝ)) ^ 2 +
  (9252914019591 / 50000000 : ℝ) / (s + (4 : ℝ)) ^ 2 +
  (-264463285283487 / 2000000000 : ℝ) / (s + (81 / 16 : ℝ)) ^ 2 +
  (44383673604277 / 2000000000 : ℝ) / (s + (25 / 4 : ℝ)) ^ 2 +
  (201678051446861 / 5000000000 : ℝ) / (s + (121 / 16 : ℝ)) ^ 2 +
  (-56273540028489 / 2500000000 : ℝ) / (s + (9 : ℝ)) ^ 2 +
  (-6258977181093 / 625000000 : ℝ) / (s + (169 / 16 : ℝ)) ^ 2 +
  (109614039638131 / 10000000000 : ℝ) / (s + (49 / 4 : ℝ)) ^ 2 +
  (-598707913233 / 312500000 : ℝ) / (s + (16 : ℝ)) ^ 2 +
  (541155910689 / 2500000000 : ℝ) / (s + (81 / 4 : ℝ)) ^ 2

private theorem poissonMinorantSq_eq_grouped (s : ℝ) :
    poissonMinorantSq s = groupedMinorant s := by
  unfold poissonMinorantSq groupedMinorant
  simp only [Fin.sum_univ_seven, poissonWeight, poissonScale]
  norm_num only
  ring

private noncomputable def denFull (s : ℝ) : ℝ :=
  (s + (1 / 4 : ℝ)) ^ 2 *
    (s + (9 / 16 : ℝ)) ^ 2 *
    (s + (1 : ℝ)) ^ 2 *
    (s + (25 / 16 : ℝ)) ^ 2 *
    (s + (9 / 4 : ℝ)) ^ 2 *
    (s + (49 / 16 : ℝ)) ^ 2 *
    (s + (4 : ℝ)) ^ 2 *
    (s + (81 / 16 : ℝ)) ^ 2 *
    (s + (25 / 4 : ℝ)) ^ 2 *
    (s + (121 / 16 : ℝ)) ^ 2 *
    (s + (9 : ℝ)) ^ 2 *
    (s + (169 / 16 : ℝ)) ^ 2 *
    (s + (49 / 4 : ℝ)) ^ 2 *
    (s + (16 : ℝ)) ^ 2 *
    (s + (81 / 4 : ℝ)) ^ 2

private noncomputable def denHat0 (s : ℝ) : ℝ :=
  (s + (9 / 16 : ℝ)) ^ 2 *
    (s + (1 : ℝ)) ^ 2 *
    (s + (25 / 16 : ℝ)) ^ 2 *
    (s + (9 / 4 : ℝ)) ^ 2 *
    (s + (49 / 16 : ℝ)) ^ 2 *
    (s + (4 : ℝ)) ^ 2 *
    (s + (81 / 16 : ℝ)) ^ 2 *
    (s + (25 / 4 : ℝ)) ^ 2 *
    (s + (121 / 16 : ℝ)) ^ 2 *
    (s + (9 : ℝ)) ^ 2 *
    (s + (169 / 16 : ℝ)) ^ 2 *
    (s + (49 / 4 : ℝ)) ^ 2 *
    (s + (16 : ℝ)) ^ 2 *
    (s + (81 / 4 : ℝ)) ^ 2
private noncomputable def denHat1 (s : ℝ) : ℝ :=
  (s + (1 / 4 : ℝ)) ^ 2 *
    (s + (1 : ℝ)) ^ 2 *
    (s + (25 / 16 : ℝ)) ^ 2 *
    (s + (9 / 4 : ℝ)) ^ 2 *
    (s + (49 / 16 : ℝ)) ^ 2 *
    (s + (4 : ℝ)) ^ 2 *
    (s + (81 / 16 : ℝ)) ^ 2 *
    (s + (25 / 4 : ℝ)) ^ 2 *
    (s + (121 / 16 : ℝ)) ^ 2 *
    (s + (9 : ℝ)) ^ 2 *
    (s + (169 / 16 : ℝ)) ^ 2 *
    (s + (49 / 4 : ℝ)) ^ 2 *
    (s + (16 : ℝ)) ^ 2 *
    (s + (81 / 4 : ℝ)) ^ 2
private noncomputable def denHat2 (s : ℝ) : ℝ :=
  (s + (1 / 4 : ℝ)) ^ 2 *
    (s + (9 / 16 : ℝ)) ^ 2 *
    (s + (25 / 16 : ℝ)) ^ 2 *
    (s + (9 / 4 : ℝ)) ^ 2 *
    (s + (49 / 16 : ℝ)) ^ 2 *
    (s + (4 : ℝ)) ^ 2 *
    (s + (81 / 16 : ℝ)) ^ 2 *
    (s + (25 / 4 : ℝ)) ^ 2 *
    (s + (121 / 16 : ℝ)) ^ 2 *
    (s + (9 : ℝ)) ^ 2 *
    (s + (169 / 16 : ℝ)) ^ 2 *
    (s + (49 / 4 : ℝ)) ^ 2 *
    (s + (16 : ℝ)) ^ 2 *
    (s + (81 / 4 : ℝ)) ^ 2
private noncomputable def denHat3 (s : ℝ) : ℝ :=
  (s + (1 / 4 : ℝ)) ^ 2 *
    (s + (9 / 16 : ℝ)) ^ 2 *
    (s + (1 : ℝ)) ^ 2 *
    (s + (9 / 4 : ℝ)) ^ 2 *
    (s + (49 / 16 : ℝ)) ^ 2 *
    (s + (4 : ℝ)) ^ 2 *
    (s + (81 / 16 : ℝ)) ^ 2 *
    (s + (25 / 4 : ℝ)) ^ 2 *
    (s + (121 / 16 : ℝ)) ^ 2 *
    (s + (9 : ℝ)) ^ 2 *
    (s + (169 / 16 : ℝ)) ^ 2 *
    (s + (49 / 4 : ℝ)) ^ 2 *
    (s + (16 : ℝ)) ^ 2 *
    (s + (81 / 4 : ℝ)) ^ 2
private noncomputable def denHat4 (s : ℝ) : ℝ :=
  (s + (1 / 4 : ℝ)) ^ 2 *
    (s + (9 / 16 : ℝ)) ^ 2 *
    (s + (1 : ℝ)) ^ 2 *
    (s + (25 / 16 : ℝ)) ^ 2 *
    (s + (49 / 16 : ℝ)) ^ 2 *
    (s + (4 : ℝ)) ^ 2 *
    (s + (81 / 16 : ℝ)) ^ 2 *
    (s + (25 / 4 : ℝ)) ^ 2 *
    (s + (121 / 16 : ℝ)) ^ 2 *
    (s + (9 : ℝ)) ^ 2 *
    (s + (169 / 16 : ℝ)) ^ 2 *
    (s + (49 / 4 : ℝ)) ^ 2 *
    (s + (16 : ℝ)) ^ 2 *
    (s + (81 / 4 : ℝ)) ^ 2
private noncomputable def denHat5 (s : ℝ) : ℝ :=
  (s + (1 / 4 : ℝ)) ^ 2 *
    (s + (9 / 16 : ℝ)) ^ 2 *
    (s + (1 : ℝ)) ^ 2 *
    (s + (25 / 16 : ℝ)) ^ 2 *
    (s + (9 / 4 : ℝ)) ^ 2 *
    (s + (4 : ℝ)) ^ 2 *
    (s + (81 / 16 : ℝ)) ^ 2 *
    (s + (25 / 4 : ℝ)) ^ 2 *
    (s + (121 / 16 : ℝ)) ^ 2 *
    (s + (9 : ℝ)) ^ 2 *
    (s + (169 / 16 : ℝ)) ^ 2 *
    (s + (49 / 4 : ℝ)) ^ 2 *
    (s + (16 : ℝ)) ^ 2 *
    (s + (81 / 4 : ℝ)) ^ 2
private noncomputable def denHat6 (s : ℝ) : ℝ :=
  (s + (1 / 4 : ℝ)) ^ 2 *
    (s + (9 / 16 : ℝ)) ^ 2 *
    (s + (1 : ℝ)) ^ 2 *
    (s + (25 / 16 : ℝ)) ^ 2 *
    (s + (9 / 4 : ℝ)) ^ 2 *
    (s + (49 / 16 : ℝ)) ^ 2 *
    (s + (81 / 16 : ℝ)) ^ 2 *
    (s + (25 / 4 : ℝ)) ^ 2 *
    (s + (121 / 16 : ℝ)) ^ 2 *
    (s + (9 : ℝ)) ^ 2 *
    (s + (169 / 16 : ℝ)) ^ 2 *
    (s + (49 / 4 : ℝ)) ^ 2 *
    (s + (16 : ℝ)) ^ 2 *
    (s + (81 / 4 : ℝ)) ^ 2
private noncomputable def denHat7 (s : ℝ) : ℝ :=
  (s + (1 / 4 : ℝ)) ^ 2 *
    (s + (9 / 16 : ℝ)) ^ 2 *
    (s + (1 : ℝ)) ^ 2 *
    (s + (25 / 16 : ℝ)) ^ 2 *
    (s + (9 / 4 : ℝ)) ^ 2 *
    (s + (49 / 16 : ℝ)) ^ 2 *
    (s + (4 : ℝ)) ^ 2 *
    (s + (25 / 4 : ℝ)) ^ 2 *
    (s + (121 / 16 : ℝ)) ^ 2 *
    (s + (9 : ℝ)) ^ 2 *
    (s + (169 / 16 : ℝ)) ^ 2 *
    (s + (49 / 4 : ℝ)) ^ 2 *
    (s + (16 : ℝ)) ^ 2 *
    (s + (81 / 4 : ℝ)) ^ 2
private noncomputable def denHat8 (s : ℝ) : ℝ :=
  (s + (1 / 4 : ℝ)) ^ 2 *
    (s + (9 / 16 : ℝ)) ^ 2 *
    (s + (1 : ℝ)) ^ 2 *
    (s + (25 / 16 : ℝ)) ^ 2 *
    (s + (9 / 4 : ℝ)) ^ 2 *
    (s + (49 / 16 : ℝ)) ^ 2 *
    (s + (4 : ℝ)) ^ 2 *
    (s + (81 / 16 : ℝ)) ^ 2 *
    (s + (121 / 16 : ℝ)) ^ 2 *
    (s + (9 : ℝ)) ^ 2 *
    (s + (169 / 16 : ℝ)) ^ 2 *
    (s + (49 / 4 : ℝ)) ^ 2 *
    (s + (16 : ℝ)) ^ 2 *
    (s + (81 / 4 : ℝ)) ^ 2
private noncomputable def denHat9 (s : ℝ) : ℝ :=
  (s + (1 / 4 : ℝ)) ^ 2 *
    (s + (9 / 16 : ℝ)) ^ 2 *
    (s + (1 : ℝ)) ^ 2 *
    (s + (25 / 16 : ℝ)) ^ 2 *
    (s + (9 / 4 : ℝ)) ^ 2 *
    (s + (49 / 16 : ℝ)) ^ 2 *
    (s + (4 : ℝ)) ^ 2 *
    (s + (81 / 16 : ℝ)) ^ 2 *
    (s + (25 / 4 : ℝ)) ^ 2 *
    (s + (9 : ℝ)) ^ 2 *
    (s + (169 / 16 : ℝ)) ^ 2 *
    (s + (49 / 4 : ℝ)) ^ 2 *
    (s + (16 : ℝ)) ^ 2 *
    (s + (81 / 4 : ℝ)) ^ 2
private noncomputable def denHat10 (s : ℝ) : ℝ :=
  (s + (1 / 4 : ℝ)) ^ 2 *
    (s + (9 / 16 : ℝ)) ^ 2 *
    (s + (1 : ℝ)) ^ 2 *
    (s + (25 / 16 : ℝ)) ^ 2 *
    (s + (9 / 4 : ℝ)) ^ 2 *
    (s + (49 / 16 : ℝ)) ^ 2 *
    (s + (4 : ℝ)) ^ 2 *
    (s + (81 / 16 : ℝ)) ^ 2 *
    (s + (25 / 4 : ℝ)) ^ 2 *
    (s + (121 / 16 : ℝ)) ^ 2 *
    (s + (169 / 16 : ℝ)) ^ 2 *
    (s + (49 / 4 : ℝ)) ^ 2 *
    (s + (16 : ℝ)) ^ 2 *
    (s + (81 / 4 : ℝ)) ^ 2
private noncomputable def denHat11 (s : ℝ) : ℝ :=
  (s + (1 / 4 : ℝ)) ^ 2 *
    (s + (9 / 16 : ℝ)) ^ 2 *
    (s + (1 : ℝ)) ^ 2 *
    (s + (25 / 16 : ℝ)) ^ 2 *
    (s + (9 / 4 : ℝ)) ^ 2 *
    (s + (49 / 16 : ℝ)) ^ 2 *
    (s + (4 : ℝ)) ^ 2 *
    (s + (81 / 16 : ℝ)) ^ 2 *
    (s + (25 / 4 : ℝ)) ^ 2 *
    (s + (121 / 16 : ℝ)) ^ 2 *
    (s + (9 : ℝ)) ^ 2 *
    (s + (49 / 4 : ℝ)) ^ 2 *
    (s + (16 : ℝ)) ^ 2 *
    (s + (81 / 4 : ℝ)) ^ 2
private noncomputable def denHat12 (s : ℝ) : ℝ :=
  (s + (1 / 4 : ℝ)) ^ 2 *
    (s + (9 / 16 : ℝ)) ^ 2 *
    (s + (1 : ℝ)) ^ 2 *
    (s + (25 / 16 : ℝ)) ^ 2 *
    (s + (9 / 4 : ℝ)) ^ 2 *
    (s + (49 / 16 : ℝ)) ^ 2 *
    (s + (4 : ℝ)) ^ 2 *
    (s + (81 / 16 : ℝ)) ^ 2 *
    (s + (25 / 4 : ℝ)) ^ 2 *
    (s + (121 / 16 : ℝ)) ^ 2 *
    (s + (9 : ℝ)) ^ 2 *
    (s + (169 / 16 : ℝ)) ^ 2 *
    (s + (16 : ℝ)) ^ 2 *
    (s + (81 / 4 : ℝ)) ^ 2
private noncomputable def denHat13 (s : ℝ) : ℝ :=
  (s + (1 / 4 : ℝ)) ^ 2 *
    (s + (9 / 16 : ℝ)) ^ 2 *
    (s + (1 : ℝ)) ^ 2 *
    (s + (25 / 16 : ℝ)) ^ 2 *
    (s + (9 / 4 : ℝ)) ^ 2 *
    (s + (49 / 16 : ℝ)) ^ 2 *
    (s + (4 : ℝ)) ^ 2 *
    (s + (81 / 16 : ℝ)) ^ 2 *
    (s + (25 / 4 : ℝ)) ^ 2 *
    (s + (121 / 16 : ℝ)) ^ 2 *
    (s + (9 : ℝ)) ^ 2 *
    (s + (169 / 16 : ℝ)) ^ 2 *
    (s + (49 / 4 : ℝ)) ^ 2 *
    (s + (81 / 4 : ℝ)) ^ 2
private noncomputable def denHat14 (s : ℝ) : ℝ :=
  (s + (1 / 4 : ℝ)) ^ 2 *
    (s + (9 / 16 : ℝ)) ^ 2 *
    (s + (1 : ℝ)) ^ 2 *
    (s + (25 / 16 : ℝ)) ^ 2 *
    (s + (9 / 4 : ℝ)) ^ 2 *
    (s + (49 / 16 : ℝ)) ^ 2 *
    (s + (4 : ℝ)) ^ 2 *
    (s + (81 / 16 : ℝ)) ^ 2 *
    (s + (25 / 4 : ℝ)) ^ 2 *
    (s + (121 / 16 : ℝ)) ^ 2 *
    (s + (9 : ℝ)) ^ 2 *
    (s + (169 / 16 : ℝ)) ^ 2 *
    (s + (49 / 4 : ℝ)) ^ 2 *
    (s + (16 : ℝ)) ^ 2

private noncomputable def sosP1 (s : ℝ) : ℝ :=
  (-30555994938262007 / 67108864 : ℝ) +
    (21608824201776550137 / 1073741824 : ℝ) * s +
    (-87992116386190660969 / 1073741824 : ℝ) * s ^ 2 +
    (-266464987851561106741 / 1073741824 : ℝ) * s ^ 3 +
    (94880596225265146089 / 67108864 : ℝ) * s ^ 4 +
    (-946475006363872941365 / 1073741824 : ℝ) * s ^ 5 +
    (-808771306401697308025 / 536870912 : ℝ) * s ^ 6 +
    (1869415624185031894015 / 1073741824 : ℝ) * s ^ 7 +
    (-245112818012217591853 / 536870912 : ℝ) * s ^ 8 +
    (-1012240216939260969 / 67108864 : ℝ) * s ^ 9 +
    (17308446464443640907 / 1073741824 : ℝ) * s ^ 10 +
    (-473076396686060239 / 536870912 : ℝ) * s ^ 11 +
    (-3467603866771673 / 33554432 : ℝ) * s ^ 12 +
    (5020622743556917 / 536870912 : ℝ) * s ^ 13 +
    (-14403440456123 / 134217728 : ℝ) * s ^ 14 +
    (-347398071455 / 67108864 : ℝ) * s ^ 15 +
    (81349495191 / 1073741824 : ℝ) * s ^ 16

private noncomputable def sosP2 (s : ℝ) : ℝ :=
  (162493400442584397 / 536870912 : ℝ) +
    (-5341629069728669515 / 536870912 : ℝ) * s +
    (-47873347386257605235 / 536870912 : ℝ) * s ^ 2 +
    (65048284817834753431 / 134217728 : ℝ) * s ^ 3 +
    (271370394608353034403 / 1073741824 : ℝ) * s ^ 4 +
    (-2549744567624854621491 / 1073741824 : ℝ) * s ^ 5 +
    (705274974610277484557 / 268435456 : ℝ) * s ^ 6 +
    (-961453851204794212045 / 1073741824 : ℝ) * s ^ 7 +
    (-35102407941177917087 / 536870912 : ℝ) * s ^ 8 +
    (38407323001963496487 / 536870912 : ℝ) * s ^ 9 +
    (-4627988597808480343 / 1073741824 : ℝ) * s ^ 10 +
    (-347007686297015245 / 268435456 : ℝ) * s ^ 11 +
    (97039559169762365 / 1073741824 : ℝ) * s ^ 12 +
    (82682483561735 / 16777216 : ℝ) * s ^ 13 +
    (-435182632833551 / 1073741824 : ℝ) * s ^ 14 +
    (5070360570037 / 1073741824 : ℝ) * s ^ 15

private noncomputable def sosQ1 (s : ℝ) : ℝ :=
  (-4891696259077164359 / 1073741824 : ℝ) +
    (56121904264504265481 / 1073741824 : ℝ) * s +
    (-8140844741157876597 / 268435456 : ℝ) * s ^ 2 +
    (-876070221540100788603 / 1073741824 : ℝ) * s ^ 3 +
    (412647789004519020547 / 268435456 : ℝ) * s ^ 4 +
    (183090863103994605955 / 536870912 : ℝ) * s ^ 5 +
    (-16894002504913969821 / 8388608 : ℝ) * s ^ 6 +
    (1146763762340505188079 / 1073741824 : ℝ) * s ^ 7 +
    (-3661493004079250475 / 33554432 : ℝ) * s ^ 8 +
    (-32123756553429779431 / 1073741824 : ℝ) * s ^ 9 +
    (5537444817792929741 / 1073741824 : ℝ) * s ^ 10 +
    (71159338485754987 / 1073741824 : ℝ) * s ^ 11 +
    (-10587060450447373 / 268435456 : ℝ) * s ^ 12 +
    (1542126274156421 / 1073741824 : ℝ) * s ^ 13 +
    (6058789041001 / 536870912 : ℝ) * s ^ 14 +
    (-462247916117 / 536870912 : ℝ) * s ^ 15 +
    (379801525 / 134217728 : ℝ) * s ^ 16

private noncomputable def sosQ2 (s : ℝ) : ℝ :=
  (3251687437586875289 / 1073741824 : ℝ) +
    (-238281600483383323 / 536870912 : ℝ) * s +
    (-316298650946413078021 / 1073741824 : ℝ) * s ^ 2 +
    (401962309059932494919 / 1073741824 : ℝ) * s ^ 3 +
    (705582428915593245857 / 536870912 : ℝ) * s ^ 4 +
    (-3103924181758522154053 / 1073741824 : ℝ) * s ^ 5 +
    (972384607053977310267 / 536870912 : ℝ) * s ^ 6 +
    (-63434889792127812439 / 268435456 : ℝ) * s ^ 7 +
    (-124545565348072277545 / 1073741824 : ℝ) * s ^ 8 +
    (28156300088144297915 / 1073741824 : ℝ) * s ^ 9 +
    (754699397056775873 / 536870912 : ℝ) * s ^ 10 +
    (-63013949173498017 / 134217728 : ℝ) * s ^ 11 +
    (1963242233183977 / 1073741824 : ℝ) * s ^ 12 +
    (500793577528469 / 268435456 : ℝ) * s ^ 13 +
    (-15234132094545 / 268435456 : ℝ) * s ^ 14 +
    (189378500483 / 1073741824 : ℝ) * s ^ 15

private noncomputable def sosRem (s : ℝ) : ℝ :=
  (8616752684677193189021509953755 / 288230376151711744 : ℝ) +
    (20093871191755715957159620124693 / 36028797018963968 : ℝ) * s +
    (84354914816368340492228166235934721 / 18446744073709551616 : ℝ) * s ^ 2 +
    (813670096149054556569942858515074925 / 36893488147419103232 : ℝ) * s ^ 3 +
    (20942729386574417807899631629827449169 / 295147905179352825856 : ℝ) * s ^ 4 +
    (12142414323847614900055292464536986827 / 73786976294838206464 : ℝ) * s ^ 5 +
    (107865195804566613003446277030013457648153 / 368934881474191032320000 : ℝ) * s ^ 6 +
    (19413553533555500163853036750683641417354711 / 46116860184273879040000000 : ℝ) * s ^ 7 +
    (1526207282420600101092521901116878934130731901 / 2951479051793528258560000000 : ℝ) * s ^ 8 +
    (828314994657269811373132515232292549896864979 / 1475739525896764129280000000 : ℝ) * s ^ 9 +
    (32042270310077119258114806558832147363606849481 / 59029581035870565171200000000 : ℝ) * s ^ 10 +
    (340375863632532129767870373310236295261982245161 / 737869762948382064640000000000 : ℝ) * s ^ 11 +
    (498287714612748067837548217644395064269637181141 / 1475739525896764129280000000000 : ℝ) * s ^ 12 +
    (38682232113540410504503093603150598329037273569 / 184467440737095516160000000000 : ℝ) * s ^ 13 +
    (4044996770518563822313245850585219680066309803 / 36893488147419103232000000000 : ℝ) * s ^ 14 +
    (55506186671698869918213246866056529994568723 / 1152921504606846976000000000 : ℝ) * s ^ 15 +
    (255989890744504716997927700857091986362877 / 14411518807585587200000000 : ℝ) * s ^ 16 +
    (49680343931778154112748541225000673825933 / 9007199254740992000000000 : ℝ) * s ^ 17 +
    (104050204568860568260496898003488209730957 / 72057594037927936000000000 : ℝ) * s ^ 18 +
    (287473281909995958171394337634443335201 / 900719925474099200000000 : ℝ) * s ^ 19 +
    (268377518689757438955901040888836996263 / 4503599627370496000000000 : ℝ) * s ^ 20 +
    (105786170145021897015622715452976799443 / 11258999068426240000000000 : ℝ) * s ^ 21 +
    (3515569192179604751101132102629548721 / 2814749767106560000000000 : ℝ) * s ^ 22 +
    (1571393283281978131807554317265999543 / 11258999068426240000000000 : ℝ) * s ^ 23 +
    (29386221697831027449169941135499953 / 2251799813685248000000000 : ℝ) * s ^ 24 +
    (2283895434755086829421940480669921 / 2251799813685248000000000 : ℝ) * s ^ 25 +
    (1461724451724480505946552257847 / 22517998136852480000000 : ℝ) * s ^ 26 +
    (7605211611751723399167861075393 / 2251799813685248000000000 : ℝ) * s ^ 27 +
    (315936332123453515610854216329 / 2251799813685248000000000 : ℝ) * s ^ 28 +
    (1021288793176975278020263361 / 225179981368524800000000 : ℝ) * s ^ 29 +
    (247173472910535502204961411 / 2251799813685248000000000 : ℝ) * s ^ 30 +
    (21037927830050773638619131 / 11258999068426240000000000 : ℝ) * s ^ 31 +
    (224336001749673947789463 / 11258999068426240000000000 : ℝ) * s ^ 32 +
    (17592167290938035919 / 175921860444160000000000 : ℝ) * s ^ 33

private theorem sosRem_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ sosRem s := by
  unfold sosRem
  positivity

private theorem cleared_minorant_eq_sos (s : ℝ) :
    denFull s * (1 - 2 * s ^ 3) - s ^ 6 * ((51992664361 / 10000000000 : ℝ) * denHat0 s +
      (-2347513293807 / 10000000000 : ℝ) * denHat1 s +
      (16782114391201 / 5000000000 : ℝ) * denHat2 s +
      (-1288952281061 / 62500000 : ℝ) * denHat3 s +
      (349166260454721 / 5000000000 : ℝ) * denHat4 s +
      (-1444291927554497 / 10000000000 : ℝ) * denHat5 s +
      (9252914019591 / 50000000 : ℝ) * denHat6 s +
      (-264463285283487 / 2000000000 : ℝ) * denHat7 s +
      (44383673604277 / 2000000000 : ℝ) * denHat8 s +
      (201678051446861 / 5000000000 : ℝ) * denHat9 s +
      (-56273540028489 / 2500000000 : ℝ) * denHat10 s +
      (-6258977181093 / 625000000 : ℝ) * denHat11 s +
      (109614039638131 / 10000000000 : ℝ) * denHat12 s +
      (-598707913233 / 312500000 : ℝ) * denHat13 s +
      (541155910689 / 2500000000 : ℝ) * denHat14 s) =
      sosP1 s ^ 2 + sosP2 s ^ 2 + s * (sosQ1 s ^ 2 + sosQ2 s ^ 2) + sosRem s := by
  unfold denFull denHat0 denHat1 denHat2 denHat3 denHat4 denHat5 denHat6 denHat7 denHat8 denHat9 denHat10 denHat11 denHat12 denHat13 denHat14 sosP1 sosP2 sosQ1 sosQ2 sosRem
  ring

private theorem cancel_den (c a b : ℝ) (ha : a ≠ 0) : (c / a) * (a * b) = c * b := by
  field_simp [ha]

/-- **Pointwise Minorization**: for every positive interparticle distance `r > 0`,
`poissonMinorantSq (r ^ 2) ≤ ljPairPotential r`. -/
theorem poissonMinorantSq_le_ljPairPotential {r : ℝ} (hr : 0 < r) :
    poissonMinorantSq (r ^ 2) ≤ ljPairPotential r := by
  let s : ℝ := r ^ 2
  have hs : 0 < s := sq_pos_of_pos hr
  have hlj : ljPairPotential r = (s ^ 6)⁻¹ - 2 * (s ^ 3)⁻¹ := by
    rw [ljPairPotential_eq_inv_pow]
    dsimp only [s]
    have h12 : r ^ 12 = (r ^ 2) ^ 6 := by ring
    have h6 : r ^ 6 = (r ^ 2) ^ 3 := by ring
    rw [h12, h6]
  rw [hlj, poissonMinorantSq_eq_grouped]
  have hden_pos : 0 < s ^ 6 * denFull s := by
    unfold denFull
    positivity
  suffices hmul : 0 ≤ ((s ^ 6)⁻¹ - 2 * (s ^ 3)⁻¹ - groupedMinorant s) * (s ^ 6 * denFull s) by
    have h1 : 0 ≤ (s ^ 6)⁻¹ - 2 * (s ^ 3)⁻¹ - groupedMinorant s :=
      nonneg_of_mul_nonneg_left hmul hden_pos
    linarith
  have hs6_nz : s ^ 6 ≠ 0 := by positivity
  have hs3_nz : s ^ 3 ≠ 0 := by positivity
  have hmain1 : ((s ^ 6)⁻¹ - 2 * (s ^ 3)⁻¹) * (s ^ 6 * denFull s) =
      denFull s * (1 - 2 * s ^ 3) := by
    have hsplit : ((s ^ 6)⁻¹ - 2 * (s ^ 3)⁻¹) * s ^ 6 = 1 - 2 * s ^ 3 := by
      have h3 : (s ^ 3)⁻¹ * s ^ 6 = s ^ 3 := by
        have hp : s ^ 6 = s ^ 3 * s ^ 3 := by ring
        rw [hp, ← mul_assoc, inv_mul_cancel₀ hs3_nz, one_mul]
      calc ((s ^ 6)⁻¹ - 2 * (s ^ 3)⁻¹) * s ^ 6
        _ = (s ^ 6)⁻¹ * s ^ 6 - 2 * ((s ^ 3)⁻¹ * s ^ 6) := by ring
        _ = 1 - 2 * s ^ 3 := by rw [inv_mul_cancel₀ hs6_nz, h3]
    calc ((s ^ 6)⁻¹ - 2 * (s ^ 3)⁻¹) * (s ^ 6 * denFull s)
      _ = (((s ^ 6)⁻¹ - 2 * (s ^ 3)⁻¹) * s ^ 6) * denFull s := by ring
      _ = denFull s * (1 - 2 * s ^ 3) := by rw [hsplit]; ring
  have hden0 : ((51992664361 / 10000000000 : ℝ) / (s + (1 / 4 : ℝ)) ^ 2) * denFull s = (51992664361 / 10000000000 : ℝ) * denHat0 s := by
    have hfac : denFull s = (s + (1 / 4 : ℝ)) ^ 2 * denHat0 s := by
      unfold denFull denHat0; ring
    rw [hfac]
    exact cancel_den _ _ _ (by positivity)
  have hden1 : ((-2347513293807 / 10000000000 : ℝ) / (s + (9 / 16 : ℝ)) ^ 2) * denFull s = (-2347513293807 / 10000000000 : ℝ) * denHat1 s := by
    have hfac : denFull s = (s + (9 / 16 : ℝ)) ^ 2 * denHat1 s := by
      unfold denFull denHat1; ring
    rw [hfac]
    exact cancel_den _ _ _ (by positivity)
  have hden2 : ((16782114391201 / 5000000000 : ℝ) / (s + (1 : ℝ)) ^ 2) * denFull s = (16782114391201 / 5000000000 : ℝ) * denHat2 s := by
    have hfac : denFull s = (s + (1 : ℝ)) ^ 2 * denHat2 s := by
      unfold denFull denHat2; ring
    rw [hfac]
    exact cancel_den _ _ _ (by positivity)
  have hden3 : ((-1288952281061 / 62500000 : ℝ) / (s + (25 / 16 : ℝ)) ^ 2) * denFull s = (-1288952281061 / 62500000 : ℝ) * denHat3 s := by
    have hfac : denFull s = (s + (25 / 16 : ℝ)) ^ 2 * denHat3 s := by
      unfold denFull denHat3; ring
    rw [hfac]
    exact cancel_den _ _ _ (by positivity)
  have hden4 : ((349166260454721 / 5000000000 : ℝ) / (s + (9 / 4 : ℝ)) ^ 2) * denFull s = (349166260454721 / 5000000000 : ℝ) * denHat4 s := by
    have hfac : denFull s = (s + (9 / 4 : ℝ)) ^ 2 * denHat4 s := by
      unfold denFull denHat4; ring
    rw [hfac]
    exact cancel_den _ _ _ (by positivity)
  have hden5 : ((-1444291927554497 / 10000000000 : ℝ) / (s + (49 / 16 : ℝ)) ^ 2) * denFull s = (-1444291927554497 / 10000000000 : ℝ) * denHat5 s := by
    have hfac : denFull s = (s + (49 / 16 : ℝ)) ^ 2 * denHat5 s := by
      unfold denFull denHat5; ring
    rw [hfac]
    exact cancel_den _ _ _ (by positivity)
  have hden6 : ((9252914019591 / 50000000 : ℝ) / (s + (4 : ℝ)) ^ 2) * denFull s = (9252914019591 / 50000000 : ℝ) * denHat6 s := by
    have hfac : denFull s = (s + (4 : ℝ)) ^ 2 * denHat6 s := by
      unfold denFull denHat6; ring
    rw [hfac]
    exact cancel_den _ _ _ (by positivity)
  have hden7 : ((-264463285283487 / 2000000000 : ℝ) / (s + (81 / 16 : ℝ)) ^ 2) * denFull s = (-264463285283487 / 2000000000 : ℝ) * denHat7 s := by
    have hfac : denFull s = (s + (81 / 16 : ℝ)) ^ 2 * denHat7 s := by
      unfold denFull denHat7; ring
    rw [hfac]
    exact cancel_den _ _ _ (by positivity)
  have hden8 : ((44383673604277 / 2000000000 : ℝ) / (s + (25 / 4 : ℝ)) ^ 2) * denFull s = (44383673604277 / 2000000000 : ℝ) * denHat8 s := by
    have hfac : denFull s = (s + (25 / 4 : ℝ)) ^ 2 * denHat8 s := by
      unfold denFull denHat8; ring
    rw [hfac]
    exact cancel_den _ _ _ (by positivity)
  have hden9 : ((201678051446861 / 5000000000 : ℝ) / (s + (121 / 16 : ℝ)) ^ 2) * denFull s = (201678051446861 / 5000000000 : ℝ) * denHat9 s := by
    have hfac : denFull s = (s + (121 / 16 : ℝ)) ^ 2 * denHat9 s := by
      unfold denFull denHat9; ring
    rw [hfac]
    exact cancel_den _ _ _ (by positivity)
  have hden10 : ((-56273540028489 / 2500000000 : ℝ) / (s + (9 : ℝ)) ^ 2) * denFull s = (-56273540028489 / 2500000000 : ℝ) * denHat10 s := by
    have hfac : denFull s = (s + (9 : ℝ)) ^ 2 * denHat10 s := by
      unfold denFull denHat10; ring
    rw [hfac]
    exact cancel_den _ _ _ (by positivity)
  have hden11 : ((-6258977181093 / 625000000 : ℝ) / (s + (169 / 16 : ℝ)) ^ 2) * denFull s = (-6258977181093 / 625000000 : ℝ) * denHat11 s := by
    have hfac : denFull s = (s + (169 / 16 : ℝ)) ^ 2 * denHat11 s := by
      unfold denFull denHat11; ring
    rw [hfac]
    exact cancel_den _ _ _ (by positivity)
  have hden12 : ((109614039638131 / 10000000000 : ℝ) / (s + (49 / 4 : ℝ)) ^ 2) * denFull s = (109614039638131 / 10000000000 : ℝ) * denHat12 s := by
    have hfac : denFull s = (s + (49 / 4 : ℝ)) ^ 2 * denHat12 s := by
      unfold denFull denHat12; ring
    rw [hfac]
    exact cancel_den _ _ _ (by positivity)
  have hden13 : ((-598707913233 / 312500000 : ℝ) / (s + (16 : ℝ)) ^ 2) * denFull s = (-598707913233 / 312500000 : ℝ) * denHat13 s := by
    have hfac : denFull s = (s + (16 : ℝ)) ^ 2 * denHat13 s := by
      unfold denFull denHat13; ring
    rw [hfac]
    exact cancel_den _ _ _ (by positivity)
  have hden14 : ((541155910689 / 2500000000 : ℝ) / (s + (81 / 4 : ℝ)) ^ 2) * denFull s = (541155910689 / 2500000000 : ℝ) * denHat14 s := by
    have hfac : denFull s = (s + (81 / 4 : ℝ)) ^ 2 * denHat14 s := by
      unfold denFull denHat14; ring
    rw [hfac]
    exact cancel_den _ _ _ (by positivity)
  have hmain2 : groupedMinorant s * (s ^ 6 * denFull s) =
      s ^ 6 * ((51992664361 / 10000000000 : ℝ) * denHat0 s +
        (-2347513293807 / 10000000000 : ℝ) * denHat1 s +
        (16782114391201 / 5000000000 : ℝ) * denHat2 s +
        (-1288952281061 / 62500000 : ℝ) * denHat3 s +
        (349166260454721 / 5000000000 : ℝ) * denHat4 s +
        (-1444291927554497 / 10000000000 : ℝ) * denHat5 s +
        (9252914019591 / 50000000 : ℝ) * denHat6 s +
        (-264463285283487 / 2000000000 : ℝ) * denHat7 s +
        (44383673604277 / 2000000000 : ℝ) * denHat8 s +
        (201678051446861 / 5000000000 : ℝ) * denHat9 s +
        (-56273540028489 / 2500000000 : ℝ) * denHat10 s +
        (-6258977181093 / 625000000 : ℝ) * denHat11 s +
        (109614039638131 / 10000000000 : ℝ) * denHat12 s +
        (-598707913233 / 312500000 : ℝ) * denHat13 s +
        (541155910689 / 2500000000 : ℝ) * denHat14 s) := by
    unfold groupedMinorant
    calc ((51992664361 / 10000000000 : ℝ) / (s + (1 / 4 : ℝ)) ^ 2 + (-2347513293807 / 10000000000 : ℝ) / (s + (9 / 16 : ℝ)) ^ 2 + (16782114391201 / 5000000000 : ℝ) / (s + (1 : ℝ)) ^ 2 + (-1288952281061 / 62500000 : ℝ) / (s + (25 / 16 : ℝ)) ^ 2 + (349166260454721 / 5000000000 : ℝ) / (s + (9 / 4 : ℝ)) ^ 2 + (-1444291927554497 / 10000000000 : ℝ) / (s + (49 / 16 : ℝ)) ^ 2 + (9252914019591 / 50000000 : ℝ) / (s + (4 : ℝ)) ^ 2 + (-264463285283487 / 2000000000 : ℝ) / (s + (81 / 16 : ℝ)) ^ 2 + (44383673604277 / 2000000000 : ℝ) / (s + (25 / 4 : ℝ)) ^ 2 + (201678051446861 / 5000000000 : ℝ) / (s + (121 / 16 : ℝ)) ^ 2 + (-56273540028489 / 2500000000 : ℝ) / (s + (9 : ℝ)) ^ 2 + (-6258977181093 / 625000000 : ℝ) / (s + (169 / 16 : ℝ)) ^ 2 + (109614039638131 / 10000000000 : ℝ) / (s + (49 / 4 : ℝ)) ^ 2 + (-598707913233 / 312500000 : ℝ) / (s + (16 : ℝ)) ^ 2 + (541155910689 / 2500000000 : ℝ) / (s + (81 / 4 : ℝ)) ^ 2) * (s ^ 6 * denFull s)
      _ = s ^ 6 * (((51992664361 / 10000000000 : ℝ) / (s + (1 / 4 : ℝ)) ^ 2) * denFull s + ((-2347513293807 / 10000000000 : ℝ) / (s + (9 / 16 : ℝ)) ^ 2) * denFull s + ((16782114391201 / 5000000000 : ℝ) / (s + (1 : ℝ)) ^ 2) * denFull s + ((-1288952281061 / 62500000 : ℝ) / (s + (25 / 16 : ℝ)) ^ 2) * denFull s + ((349166260454721 / 5000000000 : ℝ) / (s + (9 / 4 : ℝ)) ^ 2) * denFull s + ((-1444291927554497 / 10000000000 : ℝ) / (s + (49 / 16 : ℝ)) ^ 2) * denFull s + ((9252914019591 / 50000000 : ℝ) / (s + (4 : ℝ)) ^ 2) * denFull s + ((-264463285283487 / 2000000000 : ℝ) / (s + (81 / 16 : ℝ)) ^ 2) * denFull s + ((44383673604277 / 2000000000 : ℝ) / (s + (25 / 4 : ℝ)) ^ 2) * denFull s + ((201678051446861 / 5000000000 : ℝ) / (s + (121 / 16 : ℝ)) ^ 2) * denFull s + ((-56273540028489 / 2500000000 : ℝ) / (s + (9 : ℝ)) ^ 2) * denFull s + ((-6258977181093 / 625000000 : ℝ) / (s + (169 / 16 : ℝ)) ^ 2) * denFull s + ((109614039638131 / 10000000000 : ℝ) / (s + (49 / 4 : ℝ)) ^ 2) * denFull s + ((-598707913233 / 312500000 : ℝ) / (s + (16 : ℝ)) ^ 2) * denFull s + ((541155910689 / 2500000000 : ℝ) / (s + (81 / 4 : ℝ)) ^ 2) * denFull s) := by ring
      _ = s ^ 6 * ((51992664361 / 10000000000 : ℝ) * denHat0 s + (-2347513293807 / 10000000000 : ℝ) * denHat1 s + (16782114391201 / 5000000000 : ℝ) * denHat2 s + (-1288952281061 / 62500000 : ℝ) * denHat3 s + (349166260454721 / 5000000000 : ℝ) * denHat4 s + (-1444291927554497 / 10000000000 : ℝ) * denHat5 s + (9252914019591 / 50000000 : ℝ) * denHat6 s + (-264463285283487 / 2000000000 : ℝ) * denHat7 s + (44383673604277 / 2000000000 : ℝ) * denHat8 s + (201678051446861 / 5000000000 : ℝ) * denHat9 s + (-56273540028489 / 2500000000 : ℝ) * denHat10 s + (-6258977181093 / 625000000 : ℝ) * denHat11 s + (109614039638131 / 10000000000 : ℝ) * denHat12 s + (-598707913233 / 312500000 : ℝ) * denHat13 s + (541155910689 / 2500000000 : ℝ) * denHat14 s) := by
          rw [hden0, hden1, hden2, hden3, hden4, hden5, hden6, hden7, hden8, hden9, hden10, hden11, hden12, hden13, hden14]
  have hdiff : ((s ^ 6)⁻¹ - 2 * (s ^ 3)⁻¹ - groupedMinorant s) * (s ^ 6 * denFull s) =
      sosP1 s ^ 2 + sosP2 s ^ 2 + s * (sosQ1 s ^ 2 + sosQ2 s ^ 2) + sosRem s := by
    rw [sub_mul, hmain1, hmain2, cleared_minorant_eq_sos]
  rw [hdiff]
  have hrem : 0 ≤ sosRem s := sosRem_nonneg hs.le
  positivity

/-! ## Section 2: Radial Laplace Integral & Weighted 3D Bochner Positivity -/

private noncomputable def laplaceIntegrand (B r κ : ℝ) : ℝ :=
  κ ^ 2 * Real.exp (-B * κ) * sphericalOmega 3 (κ * r)

private noncomputable def laplacePrim (B r κ : ℝ) : ℝ :=
  if r = 0 then
    -(κ ^ 2 / B + 2 * κ / B ^ 2 + 2 / B ^ 3) * Real.exp (-B * κ)
  else
    -(Real.exp (-B * κ) / (r * (r ^ 2 + B ^ 2) ^ 2)) *
      ((B * (r ^ 2 + B ^ 2) * κ + B ^ 2 - r ^ 2) * Real.sin (κ * r) +
        (r * (r ^ 2 + B ^ 2) * κ + 2 * B * r) * Real.cos (κ * r))

private theorem laplacePrim_zero {B : ℝ} (hB : 0 < B) (r : ℝ) :
    laplacePrim B r 0 = -2 * B / (r ^ 2 + B ^ 2) ^ 2 := by
  unfold laplacePrim
  split_ifs with hr
  · subst hr
    have hBn : B ≠ 0 := hB.ne'
    norm_num [Real.exp_zero]
    field_simp [hBn]
  · simp only [mul_zero, zero_mul, Real.exp_zero, Real.sin_zero, Real.cos_zero, mul_one]
    have hD : r ^ 2 + B ^ 2 ≠ 0 := by positivity
    field_simp [hr, hD]
    ring

private theorem hasDerivAt_laplacePrim {B : ℝ} (hB : 0 < B) (r κ : ℝ) :
    HasDerivAt (laplacePrim B r) (laplaceIntegrand B r κ) κ := by
  unfold laplacePrim laplaceIntegrand
  by_cases hr : r = 0
  · subst hr
    simp only [↓reduceIte, mul_zero, sphericalOmega_3_eq_sinc, Real.sinc_zero, mul_one]
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 / B + 2 * x / B ^ 2 + 2 / B ^ 3))
        (-(2 * κ / B + 2 / B ^ 2)) κ := by
      have hp2 : HasDerivAt (fun x : ℝ => x ^ 2 / B) (2 * κ / B) κ := by
        simpa [mul_comm] using (hasDerivAt_pow 2 κ).div_const B
      have hp1 : HasDerivAt (fun x : ℝ => 2 * x / B ^ 2) (2 / B ^ 2) κ := by
        have h := ((hasDerivAt_id' κ).const_mul 2).div_const (B ^ 2)
        convert h using 1; ring
      have hp0 : HasDerivAt (fun _ : ℝ => 2 / B ^ 3) 0 κ := hasDerivAt_const κ _
      have hsum := ((hp2.add hp1).add hp0).neg
      convert hsum using 1; ring
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-B * x)) (-B * Real.exp (-B * κ)) κ := by
      have hlin : HasDerivAt (fun x : ℝ => -B * x) (-B) κ := by
        simpa using (hasDerivAt_id' κ).const_mul (-B)
      have h := hlin.exp
      convert h using 1; ring
    refine (h1.mul hexp).congr_deriv ?_
    have hBn : B ≠ 0 := hB.ne'
    field_simp [hBn]
    ring
  · simp only [hr, ↓reduceIte]
    have hint_eq : κ ^ 2 * Real.exp (-B * κ) * sphericalOmega 3 (κ * r) =
        (1 / r) * (κ * Real.exp (-B * κ) * Real.sin (κ * r)) := by
      by_cases hκ : κ = 0
      · subst hκ; simp
      · rw [sphericalOmega_3_eq_sinc, Real.sinc_of_ne_zero (mul_ne_zero hκ hr)]
        field_simp [hκ, hr]
    rw [hint_eq]
    let D : ℝ := r ^ 2 + B ^ 2
    have hD : D ≠ 0 := by dsimp [D]; positivity
    have hexp : HasDerivAt (fun x : ℝ => -(Real.exp (-B * x) / (r * D ^ 2)))
        (B * Real.exp (-B * κ) / (r * D ^ 2)) κ := by
      have hlin : HasDerivAt (fun x : ℝ => -B * x) (-B) κ := by
        simpa using (hasDerivAt_id' κ).const_mul (-B)
      have h := (hlin.exp.div_const (r * D ^ 2)).neg
      convert h using 1; ring
    have hsin : HasDerivAt (fun x : ℝ => Real.sin (x * r)) (r * Real.cos (κ * r)) κ := by
      have hlin : HasDerivAt (fun x : ℝ => x * r) r κ := by
        simpa using (hasDerivAt_id' κ).mul_const r
      have h := hlin.sin
      convert h using 1; ring
    have hcos : HasDerivAt (fun x : ℝ => Real.cos (x * r)) (-r * Real.sin (κ * r)) κ := by
      have hlin : HasDerivAt (fun x : ℝ => x * r) r κ := by
        simpa using (hasDerivAt_id' κ).mul_const r
      have h := hlin.cos
      convert h using 1; ring
    have hP : HasDerivAt (fun x : ℝ => B * D * x + B ^ 2 - r ^ 2) (B * D) κ := by
      have h := (((hasDerivAt_id' κ).const_mul (B * D)).add (hasDerivAt_const κ (B ^ 2))).sub
        (hasDerivAt_const κ (r ^ 2))
      convert h using 1; ring
    have hQ : HasDerivAt (fun x : ℝ => r * D * x + 2 * B * r) (r * D) κ := by
      have h := ((hasDerivAt_id' κ).const_mul (r * D)).add (hasDerivAt_const κ (2 * B * r))
      convert h using 1; ring
    have htrig := (hP.mul hsin).add (hQ.mul hcos)
    have hprod := hexp.mul htrig
    change HasDerivAt (fun x : ℝ => -(Real.exp (-B * x) / (r * D ^ 2)) *
      ((B * D * x + B ^ 2 - r ^ 2) * Real.sin (x * r) + (r * D * x + 2 * B * r) * Real.cos (x * r)))
      _ κ
    refine hprod.congr_deriv ?_
    dsimp only [Pi.add_apply, Pi.mul_apply]
    have hD_def : D = r ^ 2 + B ^ 2 := rfl
    field_simp [hr, hD]
    rw [hD_def]
    ring

private theorem continuous_laplaceIntegrand {B : ℝ} (_hB : 0 < B) (r : ℝ) :
    Continuous (laplaceIntegrand B r) := by
  unfold laplaceIntegrand
  have h1 : Continuous (fun κ : ℝ => κ ^ 2 * Real.exp (-B * κ)) := by fun_prop
  have h2 : Continuous (fun κ : ℝ => sphericalOmega 3 (κ * r)) := by
    have hs : sphericalOmega 3 = Real.sinc := funext sphericalOmega_3_eq_sinc
    rw [hs]
    exact Real.continuous_sinc.comp (continuous_id.mul continuous_const)
  exact h1.mul h2

private theorem exp_neg_le_inv_cube {B κ : ℝ} (hB : 0 < B) (hκ : 0 < κ) :
    Real.exp (-B * κ) ≤ 27 / (B ^ 3 * κ ^ 3) := by
  let u : ℝ := B * κ / 3
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hexp_u : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hcube : u ^ 3 ≤ Real.exp (B * κ) := by
    calc u ^ 3 ≤ (Real.exp u) ^ 3 := pow_le_pow_left₀ hu_pos.le hexp_u 3
      _ = Real.exp (3 * u) := (Real.exp_nat_mul u 3).symm
      _ = Real.exp (B * κ) := by dsimp [u]; ring_nf
  have hneg : -B * κ = -(B * κ) := by ring
  rw [hneg, Real.exp_neg]
  have hu3_pos : 0 < u ^ 3 := by positivity
  have hinv : (Real.exp (B * κ))⁻¹ ≤ (u ^ 3)⁻¹ := inv_anti₀ hu3_pos hcube
  have hu3_eq : (u ^ 3)⁻¹ = 27 / (B ^ 3 * κ ^ 3) := by
    dsimp [u]; field_simp [hB.ne', hκ.ne']; ring
  rwa [← hu3_eq]

private theorem tendsto_pow_mul_exp_neg_zero {B : ℝ} (hB : 0 < B) (d : ℕ) (hd : d ≤ 2) :
    Tendsto (fun κ : ℝ => κ ^ d * Real.exp (-B * κ)) atTop (nhds 0) := by
  have hinv0 : Tendsto (fun κ : ℝ => κ⁻¹) atTop (nhds (0 : ℝ)) := tendsto_inv_atTop_zero
  have hinv : Tendsto (fun κ : ℝ => (27 / B ^ 3) * κ⁻¹) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul hinv0
  refine squeeze_zero_norm' ?_ hinv
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with κ hκ
  have hκ_pos : 0 < κ := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hpow : κ ^ d ≤ κ ^ 2 := pow_le_pow_right₀ hκ hd
  calc κ ^ d * Real.exp (-B * κ)
    _ ≤ κ ^ 2 * (27 / (B ^ 3 * κ ^ 3)) :=
        mul_le_mul hpow (exp_neg_le_inv_cube hB hκ_pos) (Real.exp_pos _).le (by positivity)
    _ = (27 / B ^ 3) * κ⁻¹ := by field_simp [hB.ne', hκ_pos.ne']

private theorem tendsto_laplacePrim_atTop {B : ℝ} (hB : 0 < B) (r : ℝ) :
    Tendsto (laplacePrim B r) atTop (nhds 0) := by
  have he0 := tendsto_pow_mul_exp_neg_zero hB 0 (by decide)
  have he1 := tendsto_pow_mul_exp_neg_zero hB 1 (by decide)
  have he2 := tendsto_pow_mul_exp_neg_zero hB 2 (by decide)
  simp only [pow_zero, one_mul, pow_one] at he0 he1
  unfold laplacePrim
  by_cases hr : r = 0
  · simp only [hr, ↓reduceIte]
    have hrew : (fun κ : ℝ => -(κ ^ 2 / B + 2 * κ / B ^ 2 + 2 / B ^ 3) * Real.exp (-B * κ)) =
        fun κ : ℝ => -((1 / B) * (κ ^ 2 * Real.exp (-B * κ)) +
          (2 / B ^ 2) * (κ * Real.exp (-B * κ)) + (2 / B ^ 3) * Real.exp (-B * κ)) := by
      ext κ; ring
    rw [hrew]
    have hsum := ((he2.const_mul (1 / B)).add (he1.const_mul (2 / B ^ 2))).add
      (he0.const_mul (2 / B ^ 3))
    simpa using hsum.neg
  · simp only [hr, ↓reduceIte]
    let C1 : ℝ := (|B| * (r ^ 2 + B ^ 2) + |r| * (r ^ 2 + B ^ 2)) / (|r| * (r ^ 2 + B ^ 2) ^ 2)
    let C0 : ℝ := (|B ^ 2 - r ^ 2| + 2 * B * |r|) / (|r| * (r ^ 2 + B ^ 2) ^ 2)
    have hdom : Tendsto (fun κ : ℝ => C1 * (κ * Real.exp (-B * κ)) + C0 * Real.exp (-B * κ))
        atTop (nhds 0) := by
      simpa using (he1.const_mul C1).add (he0.const_mul C0)
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with κ hκ
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_of_pos (Real.exp_pos _)]
    have hD_pos : 0 < (r ^ 2 + B ^ 2) ^ 2 := by positivity
    rw [abs_mul, abs_of_pos hD_pos]
    have hsin_le : |Real.sin (κ * r)| ≤ 1 := Real.abs_sin_le_one _
    have hcos_le : |Real.cos (κ * r)| ≤ 1 := Real.abs_cos_le_one _
    have htrig_abs :
        |(B * (r ^ 2 + B ^ 2) * κ + B ^ 2 - r ^ 2) * Real.sin (κ * r) +
          (r * (r ^ 2 + B ^ 2) * κ + 2 * B * r) * Real.cos (κ * r)| ≤
        (|B| * (r ^ 2 + B ^ 2) + |r| * (r ^ 2 + B ^ 2)) * κ +
          (|B ^ 2 - r ^ 2| + 2 * B * |r|) := by
      have h1 : |(B * (r ^ 2 + B ^ 2) * κ + B ^ 2 - r ^ 2) * Real.sin (κ * r)| ≤
          |B * (r ^ 2 + B ^ 2) * κ + (B ^ 2 - r ^ 2)| := by
        rw [abs_mul, sub_eq_add_neg, add_assoc]
        exact mul_le_of_le_one_right (abs_nonneg _) hsin_le
      have h2 : |(r * (r ^ 2 + B ^ 2) * κ + 2 * B * r) * Real.cos (κ * r)| ≤
          |r * (r ^ 2 + B ^ 2) * κ + 2 * B * r| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) hcos_le
      have h3 : |B * (r ^ 2 + B ^ 2) * κ + (B ^ 2 - r ^ 2)| ≤
          |B| * (r ^ 2 + B ^ 2) * κ + |B ^ 2 - r ^ 2| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < r ^ 2 + B ^ 2), abs_of_nonneg hκ]
      have h4 : |r * (r ^ 2 + B ^ 2) * κ + 2 * B * r| ≤
          |r| * (r ^ 2 + B ^ 2) * κ + 2 * B * |r| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < r ^ 2 + B ^ 2), abs_of_nonneg hκ,
          abs_mul, abs_of_pos (by positivity : 0 < 2 * B)]
      have htri := abs_add_le
        ((B * (r ^ 2 + B ^ 2) * κ + B ^ 2 - r ^ 2) * Real.sin (κ * r))
        ((r * (r ^ 2 + B ^ 2) * κ + 2 * B * r) * Real.cos (κ * r))
      linarith
    have hdenom_pos : 0 < |r| * (r ^ 2 + B ^ 2) ^ 2 := mul_pos (abs_pos.mpr hr) hD_pos
    calc Real.exp (-B * κ) / (|r| * (r ^ 2 + B ^ 2) ^ 2) *
          |(B * (r ^ 2 + B ^ 2) * κ + B ^ 2 - r ^ 2) * Real.sin (κ * r) +
            (r * (r ^ 2 + B ^ 2) * κ + 2 * B * r) * Real.cos (κ * r)|
      _ ≤ Real.exp (-B * κ) / (|r| * (r ^ 2 + B ^ 2) ^ 2) *
          ((|B| * (r ^ 2 + B ^ 2) + |r| * (r ^ 2 + B ^ 2)) * κ +
            (|B ^ 2 - r ^ 2| + 2 * B * |r|)) :=
        mul_le_mul_of_nonneg_left htrig_abs (by positivity)
      _ = C1 * (κ * Real.exp (-B * κ)) + C0 * Real.exp (-B * κ) := by
        dsimp [C1, C0]; ring

/-- Positive semidefiniteness of the 7-term rational Poisson kernel `poissonMinorantSq (dist²)`
for arbitrary finite point sets in `ℝ³` and arbitrary real weights. -/
theorem poissonMinorantSq_matrix_posSemidef {N : ℕ} (X : Fin N → Space3) (w : Fin N → ℝ) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N,
      w i * w j * poissonMinorantSq (dist (X i) (X j) ^ 2) := by
  let G : ℝ → ℝ := fun T =>
    ∑ i : Fin N, ∑ j : Fin N,
      w i * w j *
        ∑ m : Fin 7, ∑ n : Fin 7,
          poissonWeight m * poissonWeight n *
            (laplacePrim (poissonScale m + poissonScale n) (dist (X i) (X j)) T -
              laplacePrim (poissonScale m + poissonScale n) (dist (X i) (X j)) 0)
  have hG_tendsto :
      Tendsto G atTop
        (nhds (∑ i : Fin N, ∑ j : Fin N,
          w i * w j * poissonMinorantSq (dist (X i) (X j) ^ 2))) := by
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    refine Tendsto.const_mul (w i * w j) ?_
    unfold poissonMinorantSq
    refine tendsto_finsetSum _ fun m _ => tendsto_finsetSum _ fun n _ => ?_
    have hB : 0 < poissonScale m + poissonScale n :=
      add_pos (poissonScale_pos m) (poissonScale_pos n)
    have ht0 := tendsto_laplacePrim_atTop hB (dist (X i) (X j))
    have hsub : Tendsto
        (fun T : ℝ => laplacePrim (poissonScale m + poissonScale n) (dist (X i) (X j)) T -
          laplacePrim (poissonScale m + poissonScale n) (dist (X i) (X j)) 0)
        atTop (nhds (0 - (-2 * (poissonScale m + poissonScale n) /
          (dist (X i) (X j) ^ 2 + (poissonScale m + poissonScale n) ^ 2) ^ 2))) := by
      rw [← laplacePrim_zero hB (dist (X i) (X j))]
      exact ht0.sub tendsto_const_nhds
    have hmul := hsub.const_mul (poissonWeight m * poissonWeight n)
    convert hmul using 2
    ring
  refine ge_of_tendsto hG_tendsto ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  have hG_int :
      G T = ∫ κ in (0 : ℝ)..T,
        (∑ m : Fin 7, poissonWeight m * Real.exp (-poissonScale m * κ)) ^ 2 *
          (κ ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
            w i * w j * sphericalOmega 3 (κ * dist (X i) (X j))) := by
    have hpair_int : ∀ (i j : Fin N) (m n : Fin 7),
        laplacePrim (poissonScale m + poissonScale n) (dist (X i) (X j)) T -
          laplacePrim (poissonScale m + poissonScale n) (dist (X i) (X j)) 0 =
        ∫ κ in (0 : ℝ)..T,
          laplaceIntegrand (poissonScale m + poissonScale n) (dist (X i) (X j)) κ := by
      intro i j m n
      have hB : 0 < poissonScale m + poissonScale n :=
        add_pos (poissonScale_pos m) (poissonScale_pos n)
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun κ _ => hasDerivAt_laplacePrim hB (dist (X i) (X j)) κ)
        ((continuous_laplaceIntegrand hB (dist (X i) (X j))).intervalIntegrable 0 T)).symm
    have hcont_mn : ∀ (i j : Fin N) (m n : Fin 7),
        Continuous (fun κ : ℝ => poissonWeight m * poissonWeight n *
          laplaceIntegrand (poissonScale m + poissonScale n) (dist (X i) (X j)) κ) := by
      intro i j m n
      have hB : 0 < poissonScale m + poissonScale n :=
        add_pos (poissonScale_pos m) (poissonScale_pos n)
      exact continuous_const.mul (continuous_laplaceIntegrand hB (dist (X i) (X j)))
    have hcont_m : ∀ (i j : Fin N) (m : Fin 7),
        Continuous (fun κ : ℝ => ∑ n : Fin 7, poissonWeight m * poissonWeight n *
          laplaceIntegrand (poissonScale m + poissonScale n) (dist (X i) (X j)) κ) := by
      intro i j m
      exact continuous_finsetSum _ fun n _ => hcont_mn i j m n
    have hcont_ij : ∀ i j : Fin N,
        Continuous (fun κ : ℝ => w i * w j * ∑ m : Fin 7, ∑ n : Fin 7,
          poissonWeight m * poissonWeight n *
            laplaceIntegrand (poissonScale m + poissonScale n) (dist (X i) (X j)) κ) := by
      intro i j
      exact continuous_const.mul (continuous_finsetSum _ fun m _ => hcont_m i j m)
    have hcont_i : ∀ i : Fin N,
        Continuous (fun κ : ℝ => ∑ j : Fin N, w i * w j * ∑ m : Fin 7, ∑ n : Fin 7,
          poissonWeight m * poissonWeight n *
            laplaceIntegrand (poissonScale m + poissonScale n) (dist (X i) (X j)) κ) := by
      intro i
      exact continuous_finsetSum _ fun j _ => hcont_ij i j
    have h_inner_ij : ∀ i j : Fin N,
        w i * w j * (∑ m : Fin 7, ∑ n : Fin 7,
          poissonWeight m * poissonWeight n *
            (laplacePrim (poissonScale m + poissonScale n) (dist (X i) (X j)) T -
              laplacePrim (poissonScale m + poissonScale n) (dist (X i) (X j)) 0)) =
        ∫ κ in (0 : ℝ)..T,
          w i * w j * (∑ m : Fin 7, ∑ n : Fin 7,
            poissonWeight m * poissonWeight n *
              laplaceIntegrand (poissonScale m + poissonScale n) (dist (X i) (X j)) κ) := by
      intro i j
      rw [intervalIntegral.integral_const_mul]
      congr 1
      rw [intervalIntegral.integral_finsetSum fun m _ => (hcont_m i j m).intervalIntegrable 0 T]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_finsetSum fun n _ => (hcont_mn i j m n).intervalIntegrable 0 T]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [intervalIntegral.integral_const_mul, hpair_int]
    symm
    trans (∫ κ in (0 : ℝ)..T,
      ∑ i : Fin N, ∑ j : Fin N,
        w i * w j * ∑ m : Fin 7, ∑ n : Fin 7,
          poissonWeight m * poissonWeight n *
            laplaceIntegrand (poissonScale m + poissonScale n) (dist (X i) (X j)) κ)
    · refine intervalIntegral.integral_congr fun κ _ => ?_
      unfold laplaceIntegrand
      have hsq_exp :
          (∑ m : Fin 7, poissonWeight m * Real.exp (-poissonScale m * κ)) ^ 2 =
            ∑ m : Fin 7, ∑ n : Fin 7,
              poissonWeight m * poissonWeight n *
                Real.exp (-(poissonScale m + poissonScale n) * κ) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        have he : -(poissonScale m + poissonScale n) * κ =
            (-poissonScale m * κ) + (-poissonScale n * κ) := by ring
        rw [he, Real.exp_add]
        ring
      rw [hsq_exp, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    · rw [intervalIntegral.integral_finsetSum fun i _ => (hcont_i i).intervalIntegrable 0 T]
      dsimp only [G]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum fun j _ => (hcont_ij i j).intervalIntegrable 0 T]
      refine Finset.sum_congr rfl fun j _ => (h_inner_ij i j).symm
  rw [hG_int]
  refine intervalIntegral.integral_nonneg hT fun κ hκ => ?_
  have h1 : 0 ≤ (∑ m : Fin 7, poissonWeight m * Real.exp (-poissonScale m * κ)) ^ 2 :=
    sq_nonneg _
  have h2 : 0 ≤ κ ^ 2 := sq_nonneg κ
  have h3 : 0 ≤ ∑ i : Fin N, ∑ j : Fin N,
      w i * w j * sphericalOmega 3 (κ * dist (X i) (X j)) :=
    sphericalOmega_matrix_posSemidef (d := 3) (by decide) hκ.1 X w
  exact mul_nonneg h1 (mul_nonneg h2 h3)

/-- **Weighted 3D Lennard-Jones Stability Bound**: for every collision-free `N`-particle
configuration `X : Fin N → ℝ³` and arbitrary nonnegative particle weights `w : Fin N → ℝ`,
`-(2969 / 250) * ∑_i w_i² ≤ ∑_{i < j} w_i w_j V_LJ(dist(X_i, X_j))`. -/
theorem weighted_lj_lower_bound {N : ℕ} (X : Fin N → Space3) (hX : Function.Injective X)
    (w : Fin N → ℝ) (hw : ∀ i : Fin N, 0 ≤ w i) :
    -(2969 / 250 : ℝ) * (∑ i : Fin N, w i ^ 2) ≤
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
        w i * w j * ljPairPotential (dist (X i) (X j)) := by
  have hpsd := poissonMinorantSq_matrix_posSemidef X w
  have hsplit :
      (∑ i : Fin N, ∑ j : Fin N, w i * w j * poissonMinorantSq (dist (X i) (X j) ^ 2)) =
        poissonMinorantSq 0 * (∑ i : Fin N, w i ^ 2) +
          ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· ≠ i),
            w i * w j * poissonMinorantSq (dist (X i) (X j) ^ 2) := by
    trans (∑ i : Fin N, (w i * w i * poissonMinorantSq (dist (X i) (X i) ^ 2) +
        ∑ j ∈ Finset.univ.filter (· ≠ i),
          w i * w j * poissonMinorantSq (dist (X i) (X j) ^ 2)))
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      refine Finset.sum_congr ?_ fun j _ => rfl
      ext j
      simp [Finset.mem_erase]
    · rw [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [dist_self, sq]
      ring
  have hdiag :
      poissonMinorantSq 0 * (∑ i : Fin N, w i ^ 2) ≤
        2 * (2969 / 250 : ℝ) * (∑ i : Fin N, w i ^ 2) :=
    mul_le_mul_of_nonneg_right poissonMinorantSq_zero_le
      (Finset.sum_nonneg fun i _ => sq_nonneg (w i))
  have hoff :
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· ≠ i),
        w i * w j * poissonMinorantSq (dist (X i) (X j) ^ 2)) ≤
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· ≠ i),
        w i * w j * ljPairPotential (dist (X i) (X j)) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hd_pos : 0 < dist (X i) (X j) := dist_pos.mpr (hX.ne hj.symm)
    exact mul_le_mul_of_nonneg_left (poissonMinorantSq_le_ljPairPotential hd_pos)
      (mul_nonneg (hw i) (hw j))
  have hsymm :
      2 * (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
        w i * w j * ljPairPotential (dist (X i) (X j))) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· ≠ i),
        w i * w j * ljPairPotential (dist (X i) (X j)) := by
    have hswap :
        (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
          w i * w j * ljPairPotential (dist (X i) (X j))) =
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i),
          w i * w j * ljPairPotential (dist (X i) (X j)) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · rw [dist_comm]; ring
      · rfl
    rw [two_mul]
    conv_lhs => arg 2; rw [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_union]
    · refine Finset.sum_congr ?_ fun j _ => rfl
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.elim ne_of_gt ne_of_lt, fun h => h.lt_or_gt.symm⟩
    · rw [Finset.disjoint_filter]
      intro j _ h1 h2
      exact lt_asymm h1 h2
  linarith

end TruthMines.LennardJonesClusterDiameter
