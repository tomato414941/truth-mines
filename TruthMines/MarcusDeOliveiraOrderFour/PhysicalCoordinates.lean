module

public import TruthMines.MarcusDeOliveiraOrderFour.PhysicalAxes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The thirteen physical masses in quaternion coordinates

All identities use actual entries and two-by-two minors of the matrix
of the map x ↦ q x conjugate(r) on the real quaternions. The product identity
for its two-by-two minors is homogeneous, before normalizing either factor.
-/

@[expose] public section
namespace TruthMines.MarcusDeOliveiraOrderFour
open Matrix

def realTransition (q r : RQuartet) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![q 0*r 0+q 1*r 1+q 2*r 2+q 3*r 3, q 0*r 1-q 1*r 0-q 2*r 3+q 3*r 2, q 0*r 2+q 1*r 3-q 2*r 0-q 3*r 1, q 0*r 3-q 1*r 2+q 2*r 1-q 3*r 0],
    ![-q 0*r 1+q 1*r 0-q 2*r 3+q 3*r 2, q 0*r 0+q 1*r 1-q 2*r 2-q 3*r 3, -q 0*r 3+q 1*r 2+q 2*r 1-q 3*r 0, q 0*r 2+q 1*r 3+q 2*r 0+q 3*r 1],
    ![-q 0*r 2+q 1*r 3+q 2*r 0-q 3*r 1, q 0*r 3+q 1*r 2+q 2*r 1+q 3*r 0, q 0*r 0-q 1*r 1+q 2*r 2-q 3*r 3, -q 0*r 1-q 1*r 0+q 2*r 3+q 3*r 2],
    ![-q 0*r 3-q 1*r 2+q 2*r 1+q 3*r 0, -q 0*r 2+q 1*r 3-q 2*r 0+q 3*r 1, q 0*r 1+q 1*r 0+q 2*r 3+q 3*r 2, q 0*r 0-q 1*r 1-q 2*r 2+q 3*r 3]]

def realMinor (M : Matrix (Fin 4) (Fin 4) ℝ) (i j k l : Fin 4) : ℝ :=
  M i k*M j l-M i l*M j k

def selectedMinor (M : Matrix (Fin 4) (Fin 4) ℝ) (n : Fin 9) : ℝ :=
  ![realMinor M 0 1 0 1, realMinor M 1 2 2 3, realMinor M 0 1 1 3,
    realMinor M 0 1 0 2, realMinor M 0 2 0 2, realMinor M 0 2 1 2,
    realMinor M 1 2 0 1, realMinor M 0 2 0 3, realMinor M 1 2 1 2] n

/-- The conjugation action of the unnormalized quaternion on imaginary axes. -/
def realRotation (q : RQuartet) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![rotationDiagonal q 0, 2*(q 1*q 2-q 0*q 3), 2*(q 1*q 3+q 0*q 2)],
    ![2*(q 1*q 2+q 0*q 3), rotationDiagonal q 1, 2*(q 2*q 3-q 0*q 1)],
    ![2*(q 1*q 3-q 0*q 2), 2*(q 2*q 3+q 0*q 1), rotationDiagonal q 2]]

def planeEntry (X Y : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 9) : ℝ :=
  ![X 0 0+Y 0 0, X 2 0+Y 2 0, -X 0 1+Y 0 1, X 0 1+Y 0 1, X 1 1+Y 1 1,
    X 1 2-Y 1 2, X 2 0-Y 2 0, X 1 2+Y 1 2, X 2 2+Y 2 2] n

set_option maxHeartbeats 1000000 in
theorem realTransition_orthogonal (q r : RQuartet)
    (hq : quaternionNormSq q=1) (hr : quaternionNormSq r=1) :
    (realTransition q r).transpose * realTransition q r = 1 ∧
      realTransition q r * (realTransition q r).transpose = 1 := by
  have h₁ : (realTransition q r).transpose * realTransition q r =
      (quaternionNormSq q * quaternionNormSq r) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [realTransition, quaternionNormSq, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
  have h₂ : realTransition q r * (realTransition q r).transpose =
      (quaternionNormSq q * quaternionNormSq r) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [realTransition, quaternionNormSq, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
  simpa [hq,hr] using And.intro h₁ h₂

set_option maxHeartbeats 1000000 in
theorem selectedMinor_homogeneous (q r : RQuartet) (n : Fin 9) :
    2*selectedMinor (realTransition q r) n =
      planeEntry (quaternionNormSq r • realRotation q) (quaternionNormSq q • realRotation r) n := by
  fin_cases n <;>
    simp [selectedMinor, realMinor, realTransition, planeEntry, realRotation,
      quaternionNormSq, rotationDiagonal] <;> ring

theorem selectedMinor_unit (q r : RQuartet) (hq : quaternionNormSq q=1)
    (hr : quaternionNormSq r=1) (n : Fin 9) :
    selectedMinor (realTransition q r) n = planeEntry (realRotation q) (realRotation r) n/2 := by
  have hm := selectedMinor_homogeneous q r n
  rw [hq,hr,one_smul,one_smul] at hm
  linarith

/-- Exactly (1 minus the sum of the thirteen squared minors of the table)/6. -/
noncomputable def physicalCenter (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (1 - ((∑ i, M i i^2) + ∑ n, selectedMinor M n^2))/6

theorem physicalCenter_realTransition (q r : RQuartet)
    (hq : quaternionNormSq q=1) (hr : quaternionNormSq r=1) :
    physicalCenter (realTransition q r) = realCap q r := by
  have hm (n) := selectedMinor_unit q r hq hr n
  have hpoly :
      4*(6 * realCap q r + ((∑ i, realTransition q r i i^2) +
        ∑ n, (planeEntry (realRotation q) (realRotation r) n/2)^2)) =
      3*(quaternionNormSq q)^2+3*(quaternionNormSq r)^2-
        2*quaternionNormSq q*quaternionNormSq r := by
    simp [Fin.sum_univ_succ, realTransition, realRotation, rotationDiagonal, planeEntry,
      quaternionNormSq, realCap]
    ring
  rw [hq,hr] at hpoly
  unfold physicalCenter
  simp_rw [hm]
  linarith

/-- This condition is about a unitary's real representative, not about
arbitrary independent values of thirteen nonnegative variables. -/
theorem physicalCenter_positive_uniform_dominance (q r : RQuartet)
    (hq : quaternionNormSq q=1) (hr : quaternionNormSq r=1)
    (hc : 0 < physicalCenter (realTransition q r)) :
    (∀ i, (rotationDiagonal q i)^2 < (rotationDiagonal r i)^2) ∨
      (∀ i, (rotationDiagonal r i)^2 < (rotationDiagonal q i)^2) := by
  rw [physicalCenter_realTransition q r hq hr] at hc
  exact realCap_positive_uniform_dominance q r hq hr hc

/-- The cap mass is bounded by the geometric mean of the two principal
squared minors. Relabeling the three imaginary axes gives each pair. -/
theorem physicalCenter_le_principal_minors (q r : RQuartet)
    (hq : quaternionNormSq q=1) (hr : quaternionNormSq r=1) :
    physicalCenter (realTransition q r) ≤
      |selectedMinor (realTransition q r) 0 * selectedMinor (realTransition q r) 4| := by
  rw [physicalCenter_realTransition q r hq hr, selectedMinor_unit q r hq hr 0,
    selectedMinor_unit q r hq hr 4]
  simpa [planeEntry,realRotation] using realCap_le_principal_product q r hq hr

end TruthMines.MarcusDeOliveiraOrderFour
