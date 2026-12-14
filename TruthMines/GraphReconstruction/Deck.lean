import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Vertex reconstruction and the degrees of neighbours

We use the usual deck of a finite simple graph, including multiplicities.  The
matching of the deleted vertices does not prescribe where any of the surviving
vertices go under the individual card isomorphisms.
-/

open SimpleGraph

namespace GraphReconstruction

variable {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)

/-- Equality of the multisets of isomorphism classes of vertex-deleted cards. -/
def SameDeck : Prop :=
  ∃ e : V ≃ W, ∀ v, Nonempty (G.induce {v}ᶜ ≃g H.induce {e v}ᶜ)

/-- The conclusion of the Kelly–Ulam conjecture for the given graph. -/
def Reconstructible : Prop :=
  ∀ (U : Type) [Fintype U] (K : SimpleGraph U), SameDeck G K → Nonempty (G ≃g K)

noncomputable section

open Classical

variable [Fintype V]

/-- The histogram of the degrees in the original graph of the neighbours of `x`. -/
def profile (x : V) (d : ℕ) : ℕ :=
  ((G.neighborFinset x).filter fun y => G.degree y = d).card

/-- Count ordered adjacent pairs with the specified profiles at the two ends. -/
def edgeCount (a b : ℕ → ℕ) : ℕ :=
  (Finset.univ.filter fun p : V × V =>
    G.Adj p.1 p.2 ∧ profile G p.1 = a ∧ profile G p.2 = b).card

end

end GraphReconstruction
