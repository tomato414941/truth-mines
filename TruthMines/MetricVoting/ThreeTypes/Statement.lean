module

public import TruthMines.MetricVoting.TwoLevel.Statement
public import Mathlib.Data.Finset.Image

/-!
# Randomized metric distortion with at most three distinct rankings

The number of candidates, the number of voters of each type, and all
distances are unrestricted. A lottery sees the whole preference profile.
-/

@[expose] public section

namespace TruthMines.MetricVoting.ThreeTypes

open Finset

/-- One lottery for all strict metric realizations and every comparison candidate. -/
def Attainable (D : ℝ) : Prop :=
  ∀ (C V : Type) [Fintype C] [Nonempty C] [Fintype V] [Nonempty V]
    (P : V → C → ℕ), Valid P → (univ.image P).card ≤ 3 →
      ∃ p : Lottery C, ∀ d : MetricSpace (V ⊕ C), Realizes P d →
        ∀ a : C, ∑ j, p.prob j * cost d j ≤ D * cost d a

/-- The version allowing weak consistency and coincident labels. -/
def WeaklyAttainable (D : ℝ) : Prop :=
  ∀ (C V : Type) [Fintype C] [Nonempty C] [Fintype V] [Nonempty V]
    (P : V → C → ℕ), Valid P → (univ.image P).card ≤ 3 →
      ∃ p : Lottery C, ∀ d : PseudoMetricSpace (V ⊕ C),
        (∀ v i j, P v i < P v j → d.dist (.inl v) (.inr i) ≤ d.dist (.inl v) (.inr j)) →
        ∀ a : C, ∑ j, p.prob j * (∑ v, d.dist (.inl v) (.inr j)) ≤
          D * ∑ v, d.dist (.inl v) (.inr a)

end TruthMines.MetricVoting.ThreeTypes
