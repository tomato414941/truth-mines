module

public import TruthMines.Core.Complexity.ArithmeticCircuit.FieldExpression.Decomposition

/-!
# A two-output sibling gives all four elementary matrix entries without a gate

If both the inner and outer contexts are the identity, Brent's tight work
budget leaves no room for even a single extra operation. The four outputs
below literally refer to the existing two numerator/denominator wires or to
the fixed zero literal. The underlying gate array is definitionally unchanged.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression

open FirstOrder

variable {K V : Type*} [CommRing K]

/-- Fixed literals are already legitimate wire references in the repository model. -/
def zeroRef {m : ℕ} : WireRef K V m := .inr (.inl 0)

/-- Only change the list of output ports of the sibling circuit. This is not
a proof that a matrix arithmetic calculation happens to have the same value:
no such calculation exists in the gate array. -/
def elementaryOutput (o : PathOp) (c : MultiCircuit K V Bool) :
    MultiCircuit K V (Fin 2 × Fin 2) where
  size := c.size
  dag := c.dag
  outs := fun ij => elementaryMatrix zeroRef o (c.outs false, c.outs true) ij.1 ij.2

@[simp] theorem elementaryOutput_size (o : PathOp) (c : MultiCircuit K V Bool) :
    (elementaryOutput o c).size = c.size := rfl

@[simp] theorem elementaryOutput_dag (o : PathOp) (c : MultiCircuit K V Bool) :
    (elementaryOutput o c).dag = c.dag := rfl

/-- The four re-exposed source wires have the precise four formal coordinates. -/
theorem elementaryOutput_eval (o : PathOp) (c : MultiCircuit K V Bool) (i j : Fin 2) :
    (elementaryOutput o c).eval (i,j) = pathMatrix o (c.eval false, c.eval true) i j := by
  cases o <;> fin_cases i <;> fin_cases j <;> simp [elementaryOutput, pathMatrix, elementaryMatrix,
    MultiCircuit.eval, zeroRef]

/-- The identity-to-identity case preserves every legal supplied wire, schedule,
and gate even if the sibling has consumed its entire allotted operation budget. -/
theorem elementaryOutput_legal (o : PathOp) (c : MultiCircuit K V Bool)
    (h : ∀ b, simpleWire (c.outs b)) (p t : ℕ) (sch : c.dag.ProcessorSchedule p t) :
    (∀ ij, simpleWire ((elementaryOutput o c).outs ij)) ∧
      Nonempty ((elementaryOutput o c).dag.ProcessorSchedule p t) := by
  refine ⟨?_, ⟨sch⟩⟩
  rintro ⟨i,j⟩
  cases o <;> fin_cases i <;> fin_cases j <;>
    first | exact h true | exact h false | exact Or.inl rfl

end TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression
