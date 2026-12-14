import TruthMines.GraphReconstruction.Isolation

/-!
# Detecting twins by a unique induced pattern

An embedding of the induced pattern on A must fix A pointwise. Two
vertices outside A have identical open neighbourhoods and no other
outside vertex has their signature on A. The marker and the two
vertices are features of the graph. They are unmarked in its deck.
-/

open Finset SimpleGraph
open scoped Classical

namespace GraphReconstruction

variable {V : Type*}

/-- The induced pattern on A admits only its given placement, with no
freedom to permute the vertices of A. -/
def IsMarker (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ f : Equiv.Perm V, Agree G (G.comap f) A → ∀ a ∈ A, f a = a

/-- The only two vertices with the prescribed signature are false twins. -/
def MarkedTwins (G : SimpleGraph V) (A : Finset V) (x y : V) : Prop :=
  x ≠ y ∧ x ∉ A ∧ y ∉ A ∧ (∀ z, G.Adj z x ↔ G.Adj z y) ∧
    ∀ z ∉ A, signature G A z = signature G A x → z = x ∨ z = y

end GraphReconstruction
