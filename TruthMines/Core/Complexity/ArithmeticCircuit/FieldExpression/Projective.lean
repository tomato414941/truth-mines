module

public import TruthMines.Core.Complexity.ArithmeticCircuit.FieldExpression.Semantics
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Ordered one-hole projective arithmetic

A marked one-hole expression acts on two homogeneous coordinates by an actual
two-by-two matrix over the coefficient ring. The two operand positions in division
stay distinct. Multiplying an outer and an inner matrix around a sibling value
admits a form linear in both sibling coordinates: these can arrive two ticks
later than the two matrices. This is the timing-critical identity in Brent
(1974), Section 3, Theorem 1(2).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression

/-- The two orders of division must not be identified on the marked path. -/
inductive PathOp
  | plus
  | times
  | holeDivSide
  | sideDivHole
  deriving DecidableEq

variable {S : Type*} [CommSemiring S]

/-- Matrix for one node above a hole, given the two sibling coordinates. -/
def pathMatrix (o : PathOp) (r : S × S) : Matrix (Fin 2) (Fin 2) S :=
  match o with
  | .plus => !![r.2, r.1; 0, r.2]
  | .times => !![r.1, 0; 0, r.2]
  | .holeDivSide => !![r.2, 0; 0, r.1]
  | .sideDivHole => !![0, r.1; r.2, 0]

/-- Interpret the node with the ordered children from the source syntax. -/
def pathAction (o : PathOp) (x r : S × S) : S × S :=
  match o with
  | .plus => homogeneous .plus ![x,r]
  | .times => homogeneous .times ![x,r]
  | .holeDivSide => homogeneous .quot ![x,r]
  | .sideDivHole => homogeneous .quot ![r,x]

/-- The projective matrix implements the actual homogeneous arithmetic step,
also for a division in which the marked expression is the denominator. -/
theorem pathMatrix_mulVec (o : PathOp) (x r : S × S) :
    (pathMatrix o r).mulVec ![x.1,x.2] = ![(pathAction o x r).1, (pathAction o x r).2] := by
  ext i
  fin_cases i <;> cases o <;>
    simp [pathMatrix, pathAction, homogeneous, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- A form arranged so that all products involving one late sibling coordinate
are done only after the early outer and inner factors have been combined. -/
def lateEntry (o : PathOp) (A I : Matrix (Fin 2) (Fin 2) S) (r : S × S) (i j : Fin 2) : S :=
  let a := A i 0; let b := A i 1; let c := I 0 j; let d := I 1 j
  match o with
  | .plus => (a*c+b*d)*r.2+(a*d)*r.1
  | .times => (a*c)*r.1+(b*d)*r.2
  | .holeDivSide => (a*c)*r.2+(b*d)*r.1
  | .sideDivHole => (a*d)*r.1+(b*c)*r.2

/-- One ordered matrix product accounts for all four matrix entries of the
outer context, binary arithmetic node, and inner context together. -/
theorem lateEntry_eq (o : PathOp) (A I : Matrix (Fin 2) (Fin 2) S) (r : S × S)
    (i j : Fin 2) : lateEntry o A I r i j = (A * pathMatrix o r * I) i j := by
  cases o <;> simp [lateEntry, pathMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression
