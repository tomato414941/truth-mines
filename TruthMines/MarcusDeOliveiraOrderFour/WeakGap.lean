module

public import TruthMines.MarcusDeOliveiraOrderFour.PhysicalCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A physical bound with an active weak minor

On an incident principal-minor, weak-minor and singleton triple, the product
identity bounds the cap even when the weak minor is nonzero. The final
weighted estimate applies to a full open cone of coefficients, not just
to a single choice of weights.
-/

@[expose] public section
namespace TruthMines.MarcusDeOliveiraOrderFour

private def companion (q r : RQuartet) : ℝ :=
  q 2*q 3+r 2*r 3+q 0*q 1+r 0*r 1

private theorem compatibility (q r : RQuartet)
    (hq : quaternionNormSq q=1) (hr : quaternionNormSq r=1) :
    selectedMinor (realTransition q r) 4 * selectedMinor (realTransition q r) 8 =
    selectedMinor (realTransition q r) 7 * companion q r +
    realTransition q r 0 0 * realTransition q r 1 1 := by
  simp_rw [selectedMinor_unit q r hq hr]
  have ident :
      planeEntry (realRotation q) (realRotation r) 4/2 *
        (planeEntry (realRotation q) (realRotation r) 8/2) -
      planeEntry (realRotation q) (realRotation r) 7/2 * companion q r -
      realTransition q r 0 0 * realTransition q r 1 1 =
      (quaternionNormSq q-quaternionNormSq r)*(rotationDiagonal q 0-rotationDiagonal r 0)/4 := by
    simp [planeEntry, realRotation, rotationDiagonal, quaternionNormSq, realTransition, companion]
    ring
  rw [hq,hr] at ident
  linarith only [ident]

private theorem companion_bound (q r : RQuartet)
    (hq : quaternionNormSq q=1) (hr : quaternionNormSq r=1) : |companion q r| ≤ 1 := by
  unfold quaternionNormSq at hq hr
  unfold companion
  apply abs_le.mpr
  constructor <;> nlinarith only [hq,hr,sq_nonneg (q 0-q 1),sq_nonneg (q 2-q 3),
    sq_nonneg (r 0-r 1),sq_nonneg (r 2-r 3),sq_nonneg (q 0+q 1),sq_nonneg (q 2+q 3),
    sq_nonneg (r 0+r 1),sq_nonneg (r 2+r 3)]

private theorem diagonal_bound (q r : RQuartet)
    (hq : quaternionNormSq q=1) (hr : quaternionNormSq r=1) :
    |realTransition q r 1 1| ≤ 1 := by
  unfold quaternionNormSq at hq hr
  simp [realTransition]
  apply abs_le.mpr
  constructor <;> nlinarith only [hq,hr,sq_nonneg (q 0-r 0),sq_nonneg (q 1-r 1),
    sq_nonneg (q 2+r 2),sq_nonneg (q 3+r 3),sq_nonneg (q 0+r 0),sq_nonneg (q 1+r 1),
    sq_nonneg (q 2-r 2),sq_nonneg (q 3-r 3)]

/-- Actual simultaneous entries and minors of the same normalized transition
control the center in a weak-minor-active region. -/
theorem physicalCenter_quadratic_le_incident_weak_minor (q r : RQuartet)
    (hq : quaternionNormSq q=1) (hr : quaternionNormSq r=1) :
    physicalCenter (realTransition q r) + 2*(physicalCenter (realTransition q r))^2 ≤
      |selectedMinor (realTransition q r) 0| *
        (|selectedMinor (realTransition q r) 7| + |realTransition q r 0 0|) := by
  let M := realTransition q r
  have hc := physicalCenter_principal_product_identity q r hq hr
  change selectedMinor M 0 * selectedMinor M 4 * selectedMinor M 8 =
    physicalCenter M + 2 * (physicalCenter M)^2 + capResidual q r at hc
  calc
    _ ≤ selectedMinor M 0 * selectedMinor M 4 * selectedMinor M 8 := by
      change physicalCenter M + 2*(physicalCenter M)^2 ≤ _
      linarith only [hc, capResidual_nonneg q r]
    _ ≤ |selectedMinor M 0 * (selectedMinor M 4 * selectedMinor M 8)| := by
      rw [mul_assoc]
      exact le_abs_self _
    _ = |selectedMinor M 0| * |selectedMinor M 7*companion q r + M 0 0*M 1 1| := by
      rw [abs_mul, compatibility q r hq hr]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      calc
        _ ≤ |selectedMinor M 7*companion q r| + |M 0 0*M 1 1| := abs_add_le _ _
        _ ≤ _ := by
          rw [abs_mul,abs_mul]
          exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (companion_bound q r hq hr))
            (mul_le_of_le_one_right (abs_nonneg _) (diagonal_bound q r hq hr))

private theorem three_costs (n m x d w s : ℝ)
    (hw : 0 < w) (hs : 0 < s) (hcoef : s+w ≤ 4*d*s*w) :
    |n| * (|m| + |x|) ≤ d*n^2 + w*m^2 + s*x^2 := by
  apply (mul_le_mul_iff_of_pos_left (by positivity : 0 < 4*s*w)).mp
  have ident : 4*s*w*(d*n^2+w*m^2+s*x^2) - 4*s*w*(|n| * (|m| + |x|)) =
    s*(2*w*|m|-|n|)^2 + w*(2*s*|x|-|n|)^2 + (4*d*s*w-s-w)*|n|^2 := by
    conv_lhs => rw [← sq_abs n, ← sq_abs m, ← sq_abs x]
    ring
  have hz : 0 ≤ 4*d*s*w-s-w := by linarith only [hcoef]
  linarith only [ident, mul_nonneg hs.le (sq_nonneg (2*w*|m|-|n|)),
    mul_nonneg hw.le (sq_nonneg (2*s*|x|-|n|)), mul_nonneg hz (sq_nonneg |n|)]

/-- The weak-minor and singleton costs need not separately dominate the cap.
One principal cost and the two incident costs suffice on the stated cone. -/
theorem physicalCenter_quadratic_le_incident_costs (q r : RQuartet)
    (hq : quaternionNormSq q=1) (hr : quaternionNormSq r=1)
    (d w s : ℝ) (hw : 0<w) (hs : 0<s) (hcoef : s+w ≤ 4*d*s*w) :
    physicalCenter (realTransition q r) + 2*(physicalCenter (realTransition q r))^2 ≤
      d*(selectedMinor (realTransition q r) 0)^2 +
      w*(selectedMinor (realTransition q r) 7)^2 + s*(realTransition q r 0 0)^2 :=
  (physicalCenter_quadratic_le_incident_weak_minor q r hq hr).trans
    (three_costs _ _ _ d w s hw hs hcoef)

/-- Exact balance at a pair of opposite weak incidences. The difference
between the principal cost and twice the cap is the product of the two
rotation-axis coordinates plus four further physical minor squares. -/
theorem physicalCenter_opposite_weak_balance (q r : RQuartet)
    (hq : quaternionNormSq q=1) (hr : quaternionNormSq r=1) :
    let M := realTransition q r
    2*physicalCenter M + rotationDiagonal q 0*rotationDiagonal r 0 +
      (selectedMinor M 4)^2 + (selectedMinor M 8)^2 +
      (selectedMinor M 5)^2 + (selectedMinor M 7)^2 = (selectedMinor M 0)^2 := by
  dsimp only
  rw [physicalCenter_realTransition q r hq hr]
  simp_rw [selectedMinor_unit q r hq hr]
  have h : 2*realCap q r + rotationDiagonal q 0*rotationDiagonal r 0 +
      (planeEntry (realRotation q) (realRotation r) 4/2)^2 +
      (planeEntry (realRotation q) (realRotation r) 8/2)^2 +
      (planeEntry (realRotation q) (realRotation r) 5/2)^2 +
      (planeEntry (realRotation q) (realRotation r) 7/2)^2 -
      (planeEntry (realRotation q) (realRotation r) 0/2)^2 =
      (quaternionNormSq q-quaternionNormSq r)^2/4 := by
    simp [realCap, rotationDiagonal, quaternionNormSq, planeEntry, realRotation]
    ring
  rw [hq,hr] at h
  linarith only [h]

/-- If a principal coefficient is at least one half, failure of that
principal cost alone already forces opposite signs on its two rotation axes. -/
theorem opposite_axis_sign_of_principal_cost_lt_cap (q r : RQuartet)
    (hq : quaternionNormSq q=1) (hr : quaternionNormSq r=1)
    (d : ℝ) (hd : 1/2 ≤ d)
    (hgap : d*(selectedMinor (realTransition q r) 0)^2 < physicalCenter (realTransition q r)) :
    rotationDiagonal q 0*rotationDiagonal r 0 < 0 := by
  have h := physicalCenter_opposite_weak_balance q r hq hr
  dsimp only at h
  have hh := mul_le_mul_of_nonneg_right hd (sq_nonneg (selectedMinor (realTransition q r) 0))
  linarith only [h,hgap,hh,sq_nonneg (selectedMinor (realTransition q r) 4),
    sq_nonneg (selectedMinor (realTransition q r) 8),sq_nonneg (selectedMinor (realTransition q r) 5),
    sq_nonneg (selectedMinor (realTransition q r) 7)]

end TruthMines.MarcusDeOliveiraOrderFour
