import TruthMines.ShannonCapacityComputability.Main

/-!
# Named Questions and Frontier for Meiburg's Graph Capacity NPO and Shannon Capacity Computability

Registers our machine-checked disproof of the **unmixed §6.4.1 / Appendix-B transition formulation**
of Conjecture 1 of Alexander Meiburg, *"Bounding the Graph Capacity With Quantum Mechanics and
Finite Automata"*, *IEEE Transactions on Information Theory* **71**(5), 3305–3316 (May 2025),
`DOI: 10.1109/TIT.2025.3544970` (`arXiv:2403.10985v1`, §6.5):

* `MeiburgUnmixedConjecture1ForwardDisproved` (**proved**): under Meiburg's §6.2 forward-closed NPO
  constraints with the unmixed §6.4.1 / Appendix-B partial-isometry / contraction transitions, for
  every `k ≥ 2` the complete graph `K_k` has **finite-dimensional** tensor-product value `1`
  (defined as the supremum over all finite `ℂ^{d_A} ⊗ ℂ^{d_B}` per §6.4.1 and §6.5) while its
  **infinite-dimensional Hilbert-space** commuting-operator value is at least `√k > 1` (unbounded
  gap as `k → ∞`).
* `MeiburgUnmixedConjecture1BackwardDisproved` (**proved**): the same unbounded finite-dimensional
  vs. infinite-dimensional separation (`1` vs. `≥ √k`) holds under the §4.3 Algorithm-1
  backwards-reachability final-state closure constraints with the unmixed §6.4.1 / Appendix-B
  transitions.

**Model-Fidelity Note and Open Questions:**
* Because the infinite-dimensional Cuntz–Toeplitz witness (`FockSpaceCounterexample.lean`) acts on
  `ℓ²(List V × List V) ≅ ℓ²(V*) ⊗̂ ℓ²(V*)` via local spatial tensor factors `A_g ⊗ I` and `I ⊗ A_h`,
  the separation established here is **finite-dimensional vs. infinite-dimensional** rather than a
  Tsirelson-type separation between non-tensor commuting operators and spatial tensor products.
* `LiteralMixedCondition.lean` provides model-fidelity justification for adopting the unmixed
  §6.4.1 / Appendix-B transition formulation (proving that the literal §6.2 mixed-positivity
  inequality `0 ≤ U_{g,0} U_{0,g}† ≤ 1` breaks Meiburg's §6.4.1 reversible-DFA completeness
  construction on `C_5` while keeping finite-dimensional tensor values on `K_k` equal to `1`).
  Because our Cuntz–Toeplitz witness does not satisfy `0 ≤ U_{g,0} U_{0,g}† ≤ 1`, **whether the
  finite-dimensional tensor-product value equals the commuting-operator value under the literal
  §6.2 mixed-positivity condition remains open**.
* **Whether the Shannon zero-error capacity `Θ(G)` of finite simple graphs is Turing-computable in
  general remains open.**
-/

set_option autoImplicit false

namespace TruthMines.ShannonCapacityComputability

/-- **Disproof of the Unmixed §6.4.1 / Appendix-B Formulation of Meiburg's Conjecture 1
(§6.2 Forward-Closed NPO, Finite-Dimensional Tensor vs. Infinite-Dimensional Commuting-Operator)**:
For every `k ≥ 2`, on `K_k = (⊤ : SimpleGraph (Fin k))`, the finite-dimensional tensor-product
value equals `1` while the commuting-operator value under the unmixed §6.4.1 / Appendix-B
transition constraints is at least `√k` (hence strictly greater; realized on the
infinite-dimensional spatial tensor product `ℓ²(V*) ⊗̂ ℓ²(V*)`). -/
def MeiburgUnmixedConjecture1ForwardDisproved : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    meiburgForwardTensorValue (⊤ : SimpleGraph (Fin k)) = 1 ∧
      Real.sqrt (k : ℝ) ≤ meiburgForwardCommutingValue (⊤ : SimpleGraph (Fin k)) ∧
      meiburgForwardTensorValue (⊤ : SimpleGraph (Fin k)) <
        meiburgForwardCommutingValue (⊤ : SimpleGraph (Fin k))

theorem meiburgUnmixedConjecture1ForwardDisproved_proved :
    MeiburgUnmixedConjecture1ForwardDisproved := by
  intro k hk
  have hcard : 2 ≤ Fintype.card (Fin k) := by simpa [Fintype.card_fin] using hk
  rcases meiburg_unmixed_conjecture1_disproved_forward (V := Fin k) hcard with
    ⟨_, hten, hlo, _, hlt⟩
  exact ⟨hten, by simpa [Fintype.card_fin] using hlo, hlt⟩

/-- **Disproof of the Unmixed §6.4.1 / Appendix-B Formulation of Meiburg's Conjecture 1
(§4.3 Algorithm-1 Backwards-Closed NPO, Finite-Dimensional Tensor vs. Infinite-Dimensional
Commuting-Operator)**:
For every `k ≥ 2`, on `K_k = (⊤ : SimpleGraph (Fin k))`, the finite-dimensional tensor-product
value equals `1` while the commuting-operator value under the unmixed §6.4.1 / Appendix-B
transition constraints is at least `√k` (hence strictly greater; realized on the
infinite-dimensional spatial tensor product `ℓ²(V*) ⊗̂ ℓ²(V*)`). -/
def MeiburgUnmixedConjecture1BackwardDisproved : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    meiburgBackwardTensorValue (⊤ : SimpleGraph (Fin k)) = 1 ∧
      Real.sqrt (k : ℝ) ≤ meiburgBackwardCommutingValue (⊤ : SimpleGraph (Fin k)) ∧
      meiburgBackwardTensorValue (⊤ : SimpleGraph (Fin k)) <
        meiburgBackwardCommutingValue (⊤ : SimpleGraph (Fin k))

theorem meiburgUnmixedConjecture1BackwardDisproved_proved :
    MeiburgUnmixedConjecture1BackwardDisproved := by
  intro k hk
  have hcard : 2 ≤ Fintype.card (Fin k) := by simpa [Fintype.card_fin] using hk
  rcases meiburg_unmixed_conjecture1_disproved_backward (V := Fin k) hcard with
    ⟨_, hten, hlo, _, hlt⟩
  exact ⟨hten, by simpa [Fintype.card_fin] using hlo, hlt⟩

end TruthMines.ShannonCapacityComputability
