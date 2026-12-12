import TruthMines.HigherDimErdosSzekeres.Spatial8Gon
import TruthMines.HigherDimErdosSzekeres.Spatial9Gon
import TruthMines.HigherDimErdosSzekeres.Spatial7Gon

/-!
# Spatial 3-Dimensional Erdős–Szekeres and Convex Hole Lower Bounds

Combines the 3-dimensional general-position witnesses in `ℝ^3` to establish unconditional
kernel-verified lower bounds `g^(3)(7) ≥ 13`, `h^(3)(7) ≥ 13`, `g^(3)(8) ≥ 17`, `h^(3)(8) ≥ 17`,
`g^(3)(9) ≥ 20`, `h^(3)(9) ≥ 20`, `g^(3)(10) ≥ 21`, and `h^(3)(10) ≥ 21`.
-/

set_option autoImplicit false

namespace TruthMines.HigherDimErdosSzekeres

/-- Combined spatial 7-gon lower bounds: `g^(3)(7) ≥ 13` and `h^(3)(7) ≥ 13`. -/
theorem spatial_7_gon_and_hole_lower_bounds :
    ((13 : ℕ) : ENat) ≤ erdosSzekeresThreshold 3 7 ∧
    ((13 : ℕ) : ENat) ≤ convexHoleThreshold 3 7 :=
  ⟨erdosSzekeresThreshold_3_7_ge, convexHoleThreshold_3_7_ge⟩

/-- Combined spatial 8-gon lower bounds: `g^(3)(8) ≥ 17` and `h^(3)(8) ≥ 17`. -/
theorem spatial_8_gon_and_hole_lower_bounds :
    ((17 : ℕ) : ENat) ≤ erdosSzekeresThreshold 3 8 ∧
    ((17 : ℕ) : ENat) ≤ convexHoleThreshold 3 8 :=
  ⟨erdosSzekeresThreshold_3_8_ge, convexHoleThreshold_3_8_ge⟩

/-- Combined spatial 9-gon and 10-gon lower bounds: `g^(3)(9) ≥ 20`, `h^(3)(9) ≥ 20`,
`g^(3)(10) ≥ 21`, and `h^(3)(10) ≥ 21`. -/
theorem spatial_9_and_10_gon_lower_bounds :
    ((20 : ℕ) : ENat) ≤ erdosSzekeresThreshold 3 9 ∧
    ((20 : ℕ) : ENat) ≤ convexHoleThreshold 3 9 ∧
    ((21 : ℕ) : ENat) ≤ erdosSzekeresThreshold 3 10 ∧
    ((21 : ℕ) : ENat) ≤ convexHoleThreshold 3 10 :=
  ⟨erdosSzekeresThreshold_3_9_ge, convexHoleThreshold_3_9_ge,
    erdosSzekeresThreshold_3_10_ge, convexHoleThreshold_3_10_ge⟩

/-- Combined spatial threshold summary across `k ∈ {7, 8, 9, 10}` in `ℝ^3`. -/
theorem spatial_erdos_szekeres_flagship_bounds :
    ((13 : ℕ) : ENat) ≤ erdosSzekeresThreshold 3 7 ∧
    ((13 : ℕ) : ENat) ≤ convexHoleThreshold 3 7 ∧
    ((17 : ℕ) : ENat) ≤ erdosSzekeresThreshold 3 8 ∧
    ((17 : ℕ) : ENat) ≤ convexHoleThreshold 3 8 ∧
    ((20 : ℕ) : ENat) ≤ erdosSzekeresThreshold 3 9 ∧
    ((20 : ℕ) : ENat) ≤ convexHoleThreshold 3 9 ∧
    ((21 : ℕ) : ENat) ≤ erdosSzekeresThreshold 3 10 ∧
    ((21 : ℕ) : ENat) ≤ convexHoleThreshold 3 10 :=
  ⟨erdosSzekeresThreshold_3_7_ge, convexHoleThreshold_3_7_ge,
    erdosSzekeresThreshold_3_8_ge, convexHoleThreshold_3_8_ge,
    erdosSzekeresThreshold_3_9_ge, convexHoleThreshold_3_9_ge,
    erdosSzekeresThreshold_3_10_ge, convexHoleThreshold_3_10_ge⟩

end TruthMines.HigherDimErdosSzekeres
