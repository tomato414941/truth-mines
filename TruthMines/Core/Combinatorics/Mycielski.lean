module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Option

/-! Generalized Mycielski graph with the apex and ordered layers on `Option (Fin (r+1) × V)`. The last layer is the original graph. -/

@[expose] public section

namespace TruthMines.Core.Combinatorics

variable {V : Type} (G : SimpleGraph V)

def mycielski (r : ℕ) : SimpleGraph (Option (Fin (r + 1) × V)) where
  Adj
    | none, none => False
    | none, some (i, _) | some (i, _), none => i.val = 0
    | some (i, v), some (j, w) => G.Adj v w ∧
        (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i.val = r ∧ j.val = r))
  symm.symm a b := by
    rcases a with _ | ⟨i, v⟩ <;> rcases b with _ | ⟨j, w⟩ <;> try exact id
    rintro ⟨e, h⟩
    exact ⟨e.symm, by omega⟩
  loopless.irrefl a := by
    rcases a with _ | ⟨i, v⟩
    · exact id
    · exact fun h => G.loopless.irrefl _ h.1

end TruthMines.Core.Combinatorics
