import TruthMines.ShannonCapacityComputability.Main

/-!
# Named Questions and Frontier for Meiburg's Graph Capacity NPO and Shannon Capacity Computability

Registers our machine-checked disproof of Conjecture 1 of Alexander Meiburg, *"Bounding the Graph
Capacity With Quantum Mechanics and Finite Automata"*, *IEEE Transactions on Information Theory*
**71**(5), 3305–3316 (May 2025), `DOI: 10.1109/TIT.2025.3544970` (`arXiv:2403.10985`, §5.5):

* `MeiburgConjecture1ForwardDisproved` (**proved**): under Meiburg's literal §5.2 forward-closed
  NPO constraints, for every `k ≥ 2` the complete graph `K_k` has finite-dimensional tensor-product
  value `1` while its commuting-operator value is at least `√k > 1` (unbounded gap as `k → ∞`).
* `MeiburgConjecture1BackwardDisproved` (**proved**): the same unbounded separation (`1` vs. `≥ √k`)
  holds under the Algorithm-1 backwards-reachability final-state closure constraints.

The underlying flagship question—whether the Shannon zero-error capacity `Θ(G)` of finite simple
graphs is Turing-computable—remains open.
-/

set_option autoImplicit false

namespace TruthMines.ShannonCapacityComputability

/-- **Disproof of Meiburg's Conjecture 1 (Literal §5.2 Forward-Closed Formulation, 2025)**:
For every `k ≥ 2`, on `K_k = (⊤ : SimpleGraph (Fin k))`, the finite-dimensional tensor-product
value equals `1` while the commuting-operator value is at least `√k` (hence strictly greater). -/
def MeiburgConjecture1ForwardDisproved : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    meiburgForwardTensorValue (⊤ : SimpleGraph (Fin k)) = 1 ∧
      Real.sqrt (k : ℝ) ≤ meiburgForwardCommutingValue (⊤ : SimpleGraph (Fin k)) ∧
      meiburgForwardTensorValue (⊤ : SimpleGraph (Fin k)) <
        meiburgForwardCommutingValue (⊤ : SimpleGraph (Fin k))

theorem meiburgConjecture1ForwardDisproved_proved :
    MeiburgConjecture1ForwardDisproved := by
  intro k hk
  have hcard : 2 ≤ Fintype.card (Fin k) := by simpa [Fintype.card_fin] using hk
  rcases meiburg_conjecture1_disproved_forward (V := Fin k) hcard with ⟨_, hten, hlo, _, hlt⟩
  exact ⟨hten, by simpa [Fintype.card_fin] using hlo, hlt⟩

/-- **Disproof of Meiburg's Conjecture 1 (Algorithm-1 Backwards-Closed Formulation, 2025)**:
For every `k ≥ 2`, on `K_k = (⊤ : SimpleGraph (Fin k))`, the finite-dimensional tensor-product
value equals `1` while the commuting-operator value is at least `√k` (hence strictly greater). -/
def MeiburgConjecture1BackwardDisproved : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    meiburgBackwardTensorValue (⊤ : SimpleGraph (Fin k)) = 1 ∧
      Real.sqrt (k : ℝ) ≤ meiburgBackwardCommutingValue (⊤ : SimpleGraph (Fin k)) ∧
      meiburgBackwardTensorValue (⊤ : SimpleGraph (Fin k)) <
        meiburgBackwardCommutingValue (⊤ : SimpleGraph (Fin k))

theorem meiburgConjecture1BackwardDisproved_proved :
    MeiburgConjecture1BackwardDisproved := by
  intro k hk
  have hcard : 2 ≤ Fintype.card (Fin k) := by simpa [Fintype.card_fin] using hk
  rcases meiburg_conjecture1_disproved_backward (V := Fin k) hcard with ⟨_, hten, hlo, _, hlt⟩
  exact ⟨hten, by simpa [Fintype.card_fin] using hlo, hlt⟩

end TruthMines.ShannonCapacityComputability
