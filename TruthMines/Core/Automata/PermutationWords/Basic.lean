module

public import TruthMines.Core.Automata.Basic

/-!
# Permutation letters of a finite automaton

The actual injective-letter subalphabet, forward automaton, transitivity
condition, and single-letter image-defect bound. These definitions are
shared by the transitive and bounded-orbit synchronization results.
-/

@[expose] public section

open Finset TruthMines.Core.Automata

namespace TruthMines.Core.Automata.PermutationWords

abbrev Letter {Q α : Type*} (A : Automaton Q α) :=
  {a : α // Function.Injective (fun x => A.step x a)}

def forward {Q α : Type*} (A : Automaton Q α) : Automaton Q (Letter A) :=
  ⟨fun x a => A.step x a.val⟩

def Transitive {Q α : Type*} (A : Automaton Q α) :=
  (forward A).IsStronglyConnected

def Defect {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α) (d : ℕ) : Prop :=
  ∀ a : α, Fintype.card Q ≤ #(A.image univ [a]) + d

end TruthMines.Core.Automata.PermutationWords
