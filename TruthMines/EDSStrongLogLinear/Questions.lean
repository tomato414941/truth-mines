module

public import TruthMines.EDSFixedAlphabet.Main
public import Mathlib.Data.Nat.Log

/-! Intended strong EDS headline, stated separately from the local
proved ingredients. -/

@[expose] public section

namespace TruthMines.EDSStrongLogLinear

open TruthMines.Core.Automata TruthMines.EDSFixedAlphabet

universe u v

def StrongEDSLogLinear : Prop :=
  ∀ (Q : Type u) (α : Type v) [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype α]
    (A : Automaton Q α),
    IsEDS ↥(transitionMonoid A) → A.IsStronglyConnected → A.IsSynchronizing →
      A.resetThreshold ≤ 2*(Fintype.card Q-1)*Nat.clog 2 (Fintype.card Q)

end TruthMines.EDSStrongLogLinear
