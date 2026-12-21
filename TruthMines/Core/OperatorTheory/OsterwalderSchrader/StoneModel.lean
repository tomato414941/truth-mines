module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# Global unitary evolution with its exact strong derivative graph

Both directions of the domain characterization are part of the result: existence only
for a convenient core or choice of a generator as an input would not suffice.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.StoneEvolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A genuine strongly continuous unitary group for a bounded resolvent, with its exact
maximal strong derivative. Here R(y+z)=y is the graph of the unbounded Hamiltonian,
not an assumption that some group already differentiates to it. -/
def HasResolventDynamics (R : H →L[ℂ] H) : Prop :=
  ∃ U : AddChar ℝ (H ≃ₗᵢ[ℂ] H),
    (∀ x, Continuous (fun t => U t x)) ∧
    (∀ y z : H, HasDerivAt (fun t : ℝ => U t y) ((-Complex.I) • z) 0 ↔ R (y+z) = y) ∧
    ∀ t y z, R (y+z) = y ↔ R (U t y + U t z) = U t y


/-- The actual one-parameter unitary group of a given partial Hamiltonian, with its maximal
strong generator and invariance of its unbounded graph in both directions. -/
def HasHamiltonianDynamics (A : H →ₗ.[ℂ] H) : Prop :=
  ∃ U : AddChar ℝ (H ≃ₗᵢ[ℂ] H),
    (∀ x, Continuous (fun t => U t x)) ∧
    (∀ y z : H, HasDerivAt (fun t : ℝ => U t y) ((-Complex.I) • z) 0 ↔ (y,z) ∈ A.graph) ∧
    (∀ t (y z : H), (y,z) ∈ A.graph ↔ (U t y,U t z) ∈ A.graph)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.StoneEvolution
