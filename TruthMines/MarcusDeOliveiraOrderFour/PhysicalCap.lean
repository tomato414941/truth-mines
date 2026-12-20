module

public import TruthMines.MarcusDeOliveiraOrderFour.PhysicalCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A cubic sum of squares for the physical separator

For unit quaternions the product of the three signed principal minors
is the cap plus a squared gradient. Removing its radial component gives
a strictly stronger bound than the cap alone when the cap is positive.
-/

@[expose] public section
namespace TruthMines.MarcusDeOliveiraOrderFour

private noncomputable def principal (q r : RQuartet) (i : Fin 3) : ℝ :=
  (rotationDiagonal q i + rotationDiagonal r i) / 2

/-- Half of the four derivatives of the quartic cap in its first argument. -/
def capHalfGradient (q r : RQuartet) : RQuartet :=
  ![q 1*q 2*q 3-q 0*r 0^2, q 0*q 2*q 3-q 1*r 1^2,
    q 0*q 1*q 3-q 2*r 2^2, q 0*q 1*q 2-q 3*r 3^2]

private def contrast (q : RQuartet) : ℝ :=
  2*(∑ i, q i^4) - (quaternionNormSq q)^2 - 8*q 0*q 1*q 2*q 3

private theorem homogeneous_cap_product (q r : RQuartet) :
    principal q r 0 * principal q r 1 * principal q r 2 =
      (quaternionNormSq q + quaternionNormSq r) / 2 * realCap q r +
      (∑ i, ((capHalfGradient q r i)^2 + (capHalfGradient r q i)^2)) +
      (quaternionNormSq q-quaternionNormSq r)*(contrast q-contrast r)/8 := by
  simp [principal, rotationDiagonal, quaternionNormSq, realCap, contrast, capHalfGradient,
    Fin.sum_univ_succ]
  ring

private theorem cap_euler (q r : RQuartet) :
    ∑ i, (q i*capHalfGradient q r i + r i*capHalfGradient r q i) = 2*realCap q r := by
  simp [capHalfGradient, realCap, Fin.sum_univ_succ]
  ring

/-- The squared tangential remainder after subtracting the radial part. -/
noncomputable def capResidual (q r : RQuartet) : ℝ :=
  ∑ i, ((capHalfGradient q r i - realCap q r*q i)^2 +
        (capHalfGradient r q i - realCap q r*r i)^2)

theorem capResidual_nonneg (q r : RQuartet) : 0 ≤ capResidual q r :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem normalized_cap_product (q r : RQuartet)
    (hq : quaternionNormSq q=1) (hr : quaternionNormSq r=1) :
    principal q r 0 * principal q r 1 * principal q r 2 =
      realCap q r + 2*(realCap q r)^2 + capResidual q r := by
  have hom := homogeneous_cap_product q r
  rw [hq,hr] at hom
  have norm : ∑ i, (q i^2 + r i^2) = 2 := by
    simp [Fin.sum_univ_succ]
    unfold quaternionNormSq at hq hr
    linarith
  have expand : capResidual q r =
      (∑ i, ((capHalfGradient q r i)^2 + (capHalfGradient r q i)^2)) -
      2*realCap q r*(∑ i, (q i*capHalfGradient q r i + r i*capHalfGradient r q i)) +
      (realCap q r)^2*(∑ i, (q i^2+r i^2)) := by
    simp [capResidual, Fin.sum_univ_succ]
    ring
  rw [cap_euler, norm] at expand
  linarith only [hom,expand]

/-- A signed product of three actual principal two-by-two minors of the
transition matrix, not three independently chosen coordinates. -/
theorem physicalCenter_principal_product_identity (q r : RQuartet)
    (hq : quaternionNormSq q=1) (hr : quaternionNormSq r=1) :
    selectedMinor (realTransition q r) 0 * selectedMinor (realTransition q r) 4 *
      selectedMinor (realTransition q r) 8 =
      physicalCenter (realTransition q r) + 2*(physicalCenter (realTransition q r))^2 +
        capResidual q r := by
  rw [physicalCenter_realTransition q r hq hr]
  simp_rw [selectedMinor_unit q r hq hr]
  simpa [principal, planeEntry, realRotation] using normalized_cap_product q r hq hr

private theorem third_plane_bound (q r : RQuartet)
    (hq : quaternionNormSq q=1) (hr : quaternionNormSq r=1) :
    |principal q r 2| ≤ 1 := by
  unfold quaternionNormSq at hq hr
  simp [principal, rotationDiagonal]
  apply abs_le.mpr
  constructor <;> linarith [sq_nonneg (q 0),sq_nonneg (q 1),sq_nonneg (q 2),sq_nonneg (q 3),
    sq_nonneg (r 0),sq_nonneg (r 1),sq_nonneg (r 2),sq_nonneg (r 3)]

/-- Quantitative exclusion of physical masses with a small pair of principal
minors. This controls only the orthogonal representatives, not spectrality. -/
theorem physicalCenter_quadratic_le_principal_minors (q r : RQuartet)
    (hq : quaternionNormSq q=1) (hr : quaternionNormSq r=1) :
    physicalCenter (realTransition q r) + 2*(physicalCenter (realTransition q r))^2 ≤
      |selectedMinor (realTransition q r) 0 * selectedMinor (realTransition q r) 4| := by
  rw [physicalCenter_realTransition q r hq hr]
  simp_rw [selectedMinor_unit q r hq hr]
  change realCap q r + 2*(realCap q r)^2 ≤ |principal q r 0*principal q r 1|
  calc
    _ ≤ principal q r 0 * principal q r 1 * principal q r 2 := by
      rw [normalized_cap_product q r hq hr]
      linarith [capResidual_nonneg q r]
    _ ≤ |principal q r 0 * principal q r 1 * principal q r 2| := le_abs_self _
    _ ≤ _ := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (third_plane_bound q r hq hr)

end TruthMines.MarcusDeOliveiraOrderFour
