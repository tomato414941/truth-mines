import TruthMines.ShannonCapacityComputability.Main

/-!
# Named Questions and Frontier for Meiburg's Graph Capacity Formulations and Shannon Capacity Computability

Registers our machine-checked results and open frontier questions on the quantum and
reversible-automaton graph-capacity formulations of Alexander Meiburg,
*"Bounding the Graph Capacity With Quantum Mechanics and Finite Automata"*,
*IEEE Transactions on Information Theory* **71**(5), 3305–3316 (May 2025),
`DOI: 10.1109/TIT.2025.3544970` (`arXiv:2403.10985v1`):

* `MeiburgReversibleCapacityEqShannonVertexTransitive` (**proved**): for every nonempty finite
  simple vertex-transitive graph `G`, both its normal-form strongly connected Algorithm-1 reversible
  capacity `sccReversibleCapacity G` and its unrestricted operational reversible capacity
  `reversibleCapacity G` equal its Shannon capacity `shannonCapacity G` (`Θ_REV(G) = Θ(G)`),
  resolving Meiburg's Section V & Appendix A reversible-capacity question on all vertex-transitive
  graphs (including all cycle graphs `C_n`, improving Theorem 10's exponent
  `log |G| / (log |G| + log Θ(G))` to `1` and Theorem 15's `Θ_REV(C_7) ≥ √10` to
  `Θ_REV(C_7) = Θ(C_7)`).
* `MeiburgUnmixedFiniteVsCommutingGapForward` & `MeiburgUnmixedFiniteVsCommutingGapBackward`
  (**proved**): under Meiburg's §6.2 forward-closed and §4.3 Algorithm-1 backwards-closed NPO
  constraints with the unmixed §6.4.1 / Appendix-B transitions, for every `k ≥ 2` the complete graph
  `K_k` has finite-dimensional bipartite tensor-product supremum `1` across all `ℂ^{d_A} ⊗ ℂ^{d_B}`
  (`d_A, d_B : ℕ`), whereas `attainedFockNPO (Fin k) g₀ P` on
  `ℓ²(List (Fin k) × List (Fin k)) ≅ ℓ²(V*) ⊗̂ ℓ²(V*)` attains exact maximum real right eigenvalue
  `k^{P / (2(P + 1))} → √k`, proving `√k ≤ value` (an unbounded gap as `k → ∞`).
* `MeiburgReversibleCapacityEqShannonGeneral` (**open**): whether
  `reversibleCapacity G = shannonCapacity G` holds for arbitrary (non-vertex-transitive) nonempty
  finite simple graphs `G` remains open.

**Additional Open Scope Boundaries:**
* **Conjecture 1 under the unrestricted spatial tensor-product reading remains open:** Because
  `attainedFockNPO` is itself an infinite-dimensional spatial tensor-product strategy on
  `ℓ²(V*) ⊗̂ ℓ²(V*)`, whether unrestricted spatial tensor-product values equal general non-tensor
  commuting-operator values under the unmixed constraints remains open.
* **Conjecture 1 and finite- vs. infinite-dimensional equality under the literal §6.2
  mixed-positivity condition (`0 ≤ U_{g,0} U_{0,g}† ≤ 1`) remain open.**
* **Whether the Shannon zero-error capacity `Θ(G)` of finite simple graphs is Turing-computable in
  general remains open.**
-/

set_option autoImplicit false

namespace TruthMines.ShannonCapacityComputability

open TruthMines.ShannonCapacitySevenCycle

/-! ## Settled questions -/

/-- **Exact Equality `Θ_REV(G) = Θ(G)` on All Finite Vertex-Transitive Graphs (Meiburg 2025, §V)**:
For every `k ≥ 1` and every vertex-transitive simple graph `G` on `Fin k`, both its Section 3
strongly connected Algorithm-1 normal-form reversible capacity `sccReversibleCapacity G` and its
Section 5 unrestricted reversible capacity `reversibleCapacity G` equal `shannonCapacity G`. -/
def MeiburgReversibleCapacityEqShannonVertexTransitive : Prop :=
  ∀ (k : ℕ) [NeZero k] (G : SimpleGraph (Fin k)),
    IsVertexTransitive G →
      sccReversibleCapacity G = shannonCapacity G ∧
        reversibleCapacity G = shannonCapacity G

theorem meiburgReversibleCapacityEqShannonVertexTransitive_proved :
    MeiburgReversibleCapacityEqShannonVertexTransitive := by
  intro k _ G hvt
  exact meiburg_reversibleCapacity_eq_shannonCapacity_vertexTransitive hvt

/-- **Unbounded Separation Between Finite-Dimensional Tensor and Infinite-Dimensional
Commuting/Tensor Values of Meiburg's Unmixed §6.2 Forward-Closed NPO (2025)**:
For every `k ≥ 2`, on `K_k = (⊤ : SimpleGraph (Fin k))`, the finite-dimensional bipartite
tensor-product supremum equals `1`, whereas `attainedFockNPO (Fin k) g₀ P` attains exact maximum
real right eigenvalues `k^{P / (2(P + 1))} → √k` on `ℓ²(List (Fin k) × List (Fin k))` under the
unmixed §6.4.1 / Appendix-B transition constraints, establishing
`√k ≤ meiburgForwardCommutingValue K_k` (refuting Meiburg's §6.5 finite-dimensional convergence
assertion under the unmixed constraints). -/
def MeiburgUnmixedFiniteVsCommutingGapForward : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    meiburgForwardFiniteTensorValue (⊤ : SimpleGraph (Fin k)) = 1 ∧
      Real.sqrt (k : ℝ) ≤ meiburgForwardCommutingValue (⊤ : SimpleGraph (Fin k)) ∧
      meiburgForwardFiniteTensorValue (⊤ : SimpleGraph (Fin k)) <
        meiburgForwardCommutingValue (⊤ : SimpleGraph (Fin k))

theorem meiburgUnmixedFiniteVsCommutingGapForward_proved :
    MeiburgUnmixedFiniteVsCommutingGapForward := by
  intro k hk
  have hcard : 2 ≤ Fintype.card (Fin k) := by simpa [Fintype.card_fin] using hk
  rcases meiburg_unmixed_finiteTensor_commuting_gap_forward (V := Fin k) hcard with
    ⟨_, hten, hlo, _, hlt⟩
  exact ⟨hten, by simpa [Fintype.card_fin] using hlo, hlt⟩

/-- **Unbounded Separation Between Finite-Dimensional Tensor and Infinite-Dimensional
Commuting/Tensor Values of Meiburg's Unmixed §4.3 Algorithm-1 Backwards-Closed NPO (2025)**:
For every `k ≥ 2`, on `K_k = (⊤ : SimpleGraph (Fin k))`, the finite-dimensional bipartite
tensor-product supremum equals `1`, whereas `attainedFockNPO (Fin k) g₀ P` attains exact maximum
real right eigenvalues `k^{P / (2(P + 1))} → √k` on `ℓ²(List (Fin k) × List (Fin k))` under the
unmixed §6.4.1 / Appendix-B transition constraints, establishing
`√k ≤ meiburgBackwardCommutingValue K_k`. -/
def MeiburgUnmixedFiniteVsCommutingGapBackward : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    meiburgBackwardFiniteTensorValue (⊤ : SimpleGraph (Fin k)) = 1 ∧
      Real.sqrt (k : ℝ) ≤ meiburgBackwardCommutingValue (⊤ : SimpleGraph (Fin k)) ∧
      meiburgBackwardFiniteTensorValue (⊤ : SimpleGraph (Fin k)) <
        meiburgBackwardCommutingValue (⊤ : SimpleGraph (Fin k))

theorem meiburgUnmixedFiniteVsCommutingGapBackward_proved :
    MeiburgUnmixedFiniteVsCommutingGapBackward := by
  intro k hk
  have hcard : 2 ≤ Fintype.card (Fin k) := by simpa [Fintype.card_fin] using hk
  rcases meiburg_unmixed_finiteTensor_commuting_gap_backward (V := Fin k) hcard with
    ⟨_, hten, hlo, _, hlt⟩
  exact ⟨hten, by simpa [Fintype.card_fin] using hlo, hlt⟩

/-! ## Open next questions in the vein -/

/-- **General Non-Vertex-Transitive Reversible Capacity Equality (Meiburg 2025, Section V)**:
Does `reversibleCapacity G = shannonCapacity G` (`Θ_REV(G) = Θ(G)`) hold for every nonempty finite
simple graph `G` without assuming vertex-transitivity? -/
def MeiburgReversibleCapacityEqShannonGeneral : Prop :=
  ∀ (k : ℕ) [NeZero k] (G : SimpleGraph (Fin k)),
    reversibleCapacity G = shannonCapacity G

end TruthMines.ShannonCapacityComputability
