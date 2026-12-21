module

public import TruthMines.MetricVoting.GroupScores.Certificate

/-!
# Uniform lists and the unrestricted optimum in randomized metric voting

A single list depends on the ordinal profile and must work for all compatible
pseudometrics. The list is indexed, so the same candidate can occur several
times, as in Cai, Gao, Ramakrishnan and Wang, *Distortion of Metric Voting
with Bounded Randomness*.
-/

@[expose] public section

namespace TruthMines.MetricVoting.UniformLists

/-- Uniformly selecting one of K entries has expected cost at most D times
the cost of each benchmark. Repetitions are allowed. -/
def Lists (K : ℕ) (D : ℝ) : Prop :=
  0 < K ∧
  ∀ (C V : Type) [Fintype C] [Fintype V] [Nonempty C] [Nonempty V]
    (P : V → C → ℕ), Valid P →
    ∃ L : Fin K → C, ∀ d : PseudoMetricSpace (V ⊕ C),
      (∀ v i j, P v i < P v j → d.dist (.inl v) (.inr i) ≤ d.dist (.inl v) (.inr j)) →
      ∀ a : C, ∑ i, (∑ v, d.dist (.inl v) (.inr (L i))) ≤
        (K : ℝ) * D * ∑ v, d.dist (.inl v) (.inr a)

end TruthMines.MetricVoting.UniformLists
