import TruthMines.ShannonCapacityComputability.Main

/-!
# Named Questions and Frontier for Meiburg's Graph Capacity NPO and Shannon Capacity Computability

Registers our machine-checked disproof of Conjecture 1 of Alexander Meiburg, *"Bounding the Graph
Capacity With Quantum Mechanics and Finite Automata"*, *IEEE Transactions on Information Theory*
**71**(5), 3305–3316 (May 2025), `DOI: 10.1109/TIT.2025.3544970` (`arXiv:2403.10985v1`, §6.5):

* `MeiburgConjecture1ForwardDisproved` (**proved**): under Meiburg's §6.2 forward-closed NPO
  constraints (with §6.4.1 / Appendix-B unmixed partial-isometry transitions), for every `k ≥ 2`
  the complete graph `K_k` has finite-dimensional tensor-product value `1` while its
  commuting-operator value is at least `√k > 1` (unbounded gap as `k → ∞`).
* `MeiburgConjecture1BackwardDisproved` (**proved**): the same unbounded separation (`1` vs. `≥ √k`)
  holds under the §4.3 Algorithm-1 backwards-reachability final-state closure constraints.
* `MeiburgSection62LiteralMixedResolved` (**proved**): under the literal §6.2 mixed positivity
  formula `0 ≤ U_{g,0} U_{0,g}† ≤ 1`, both finite-dimensional tensor values on `K_k` still equal
  `1`, whereas Meiburg's §6.4.1 reversible-DFA completeness construction fails on `C_5` (every
  `n`-state §6.4.1 reversible-DFA embedding is capped at `≤ 2 < √5 ≤ Θ(C_5)`).

The underlying flagship question—whether the Shannon zero-error capacity `Θ(G)` of finite simple
graphs is Turing-computable—remains open.
-/

set_option autoImplicit false

namespace TruthMines.ShannonCapacityComputability

open TruthMines.ShannonCapacitySevenCycle

/-- **Disproof of Meiburg's Conjecture 1 (§6.2 Forward-Closed Formulation, 2025)**:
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

/-- **Disproof of Meiburg's Conjecture 1 (§4.3 Algorithm-1 Backwards-Closed Formulation, 2025)**:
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

/-- **Resolution of the Literal §6.2 Mixed Formula (`0 ≤ U_{g,0} U_{0,g}† ≤ 1`)**:
For every `k ≥ 1`, both literal-mixed finite-dimensional tensor values on `K_k` equal `1`, while on
`C_5` Meiburg's Appendix-A 6-state reversible-DFA witness achieves `√5` under the unmixed
backwards-closed constraints yet violates the literal mixed inequality, and every `n`-state §6.4.1
reversible-DFA embedding satisfying the literal mixed condition is capped at `≤ 2 < √5 ≤ Θ(C_5)`. -/
def MeiburgSection62LiteralMixedResolved : Prop :=
  (∀ k : ℕ, 1 ≤ k →
    meiburgLiteralForwardTensorValue (⊤ : SimpleGraph (Fin k)) = 1 ∧
    meiburgLiteralBackwardTensorValue (⊤ : SimpleGraph (Fin k)) = 1) ∧
  (IsMeiburgBackwardNPO (SimpleGraph.cycleGraph 5) meiburgC5NPO ∧
    HasHermitianSqEigenvalue (objectiveOp meiburgC5NPO) (Real.sqrt 5) ∧
    ¬ IsLiteralMixedCoreValid (SimpleGraph.cycleGraph 5) meiburgC5NPO) ∧
  (∀ (n : ℕ) (M : ReversiblePartialDFA (Fin 5) n)
    (op : MeiburgNPOOperatorData (Fin 5) (EuclideanSpace ℂ (Fin n × Fin n))),
    (∀ g : Fin 5, op.U_L g = kronLeft (dfaSubpermOp M g)) →
    (∀ h : Fin 5, op.U_R h = kronRight (dfaSubpermOp M h)) →
    op.D = finMaskCLM (fun p : Fin n × Fin n => p.1 = p.2) →
    (IsMeiburgLiteralForwardNPO (SimpleGraph.cycleGraph 5) op ∨
      IsMeiburgLiteralBackwardNPO (SimpleGraph.cycleGraph 5) op) →
    ∀ (lam : ℝ), HasHermitianSqEigenvalue (objectiveOp op) lam →
      lam ≤ 2 ∧ lam < Real.sqrt 5 ∧ lam < shannonCapacity (SimpleGraph.cycleGraph 5))

theorem meiburgSection62LiteralMixedResolved_proved :
    MeiburgSection62LiteralMixedResolved := by
  refine ⟨fun k hk => ?_, ⟨meiburgC5NPO_backwardValid, meiburgC5NPO_hasEigenvalue_sqrt5,
    meiburgC5NPO_not_literalMixed⟩, fun n M op hUL hUR hD hvalid lam hlam =>
      c5_dfaTensor_literalMixed_lt_shannonCapacity M op hUL hUR hD hvalid hlam⟩
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact ⟨meiburgLiteralForwardTensorValue_top_eq_one, meiburgLiteralBackwardTensorValue_top_eq_one⟩

end TruthMines.ShannonCapacityComputability
