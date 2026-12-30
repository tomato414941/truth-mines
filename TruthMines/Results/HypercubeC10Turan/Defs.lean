module

public import TruthMines.Core.Combinatorics.Hypercube.Subcube
public import TruthMines.Results.HypercubeC10Turan.Statement.Defs

/-!
# Hypercube `C₁₀`-Free Subgraphs and Subcube Pullbacks

Reuses `QVert`, `flipCoord`, `hypercubeGraph`, `HasC6`, `IsC6Free`, `edgeCount`, `edgeDensity`, and
`OrientedSubcube` from `TruthMines.Results.HypercubeC6Turan.Defs`, and defines:
* `pullback_le_hypercube`: oriented subcube pullback preserves `G ≤ hypercubeGraph n`.
* `HasC10` and `IsC10Free`: `10`-cycle containment and `C₁₀`-free subgraphs `G ≤ Qₙ`, together
  with pullback preservation `pullback_isC10Free`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.HypercubeC10Turan

open TruthMines.Results.HypercubeC6Turan TruthMines.Core.Combinatorics.Hypercube

/-- Pulling back a `C₁₀`-free subgraph `G ≤ Qₙ` along an oriented `k`-subcube yields a `C₁₀`-free
subgraph of `Qₖ`. -/
theorem pullback_isC10Free {k n : ℕ} (E : OrientedSubcube k n)
    {G : SimpleGraph (QVert n)} (hG : IsC10Free G) :
    IsC10Free (E.pullback G) := by
  refine ⟨pullback_le_hypercube E hG.1, ?_⟩
  rintro ⟨f, hf⟩
  apply hG.2
  refine ⟨⟨fun r => E.vertex (f r), fun a b hab => f.injective (E.vertex_injective hab)⟩, ?_⟩
  intro r
  exact hf r

end TruthMines.Results.HypercubeC10Turan
