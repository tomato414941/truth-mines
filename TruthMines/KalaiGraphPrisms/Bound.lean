module

public import TruthMines.KalaiGraphPrisms.Definitions

/-!
# Kalai's face bound for graph prisms

The ambient dimension is the number of vertices plus one. The base contains
zero and all the coordinate unit vectors, and the two heights are distinct.
-/

@[expose] public section

namespace TruthMines.KalaiGraphPrisms

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Kalai's conjectured minimum for the twisted prism over the fractional
stable-set polytope of an arbitrary finite simple graph. -/
theorem kalai_fractionalStable :
    3 ^ (Fintype.card V + 1) ≤ (faces (twistedPrism (fractionalStable G))).ncard := by
  sorry

/-- For bipartite graphs this gives the face bound for the Hansen polytope. -/
theorem kalai_hansen_bipartite (hG : G.IsBipartite) :
    3 ^ (Fintype.card V + 1) ≤ (faces (hansen G)).ncard := by
  sorry

end TruthMines.KalaiGraphPrisms
