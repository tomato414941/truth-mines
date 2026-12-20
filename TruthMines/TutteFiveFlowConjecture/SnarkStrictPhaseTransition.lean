import TruthMines.TutteFiveFlowConjecture.SnarkOddness
import TruthMines.TutteFiveFlowConjecture.SnarkCyclicFourConn
import TruthMines.TutteFiveFlowConjecture.SnarkGirthFive

/-!
# Strict Snark Phase-Transition Theorem at Flow Resistance `r_f = 3`

Combines `SnarkOddness`, `SnarkCyclicFourConn`, and `SnarkGirthFive` to prove
`flowSnark_isStrictSnark` and `exists_strictSnark_flowResistance_three_oddness_ge`: for every
`b ≥ 5`, `flowSnark b` is a strict snark (Fiol–Mazzuoccolo–Steffen 2018 §1.1) with
`flowResistance = 3`, `weakOddness ≤ 4`, and `b ≤ oddness`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-- **Class `2` Property of `flowSnark b` for `b ≥ 5`**:
`flowSnark b` admits no nowhere-zero integer `4`-flow (hence no Tait `3`-edge-colouring). -/
theorem flowSnark_not_hasNowhereZeroIntFlow_four {b : ℕ} (hb : 5 ≤ b) :
    ¬ HasNowhereZeroIntFlow (flowSnark b) 4 := by
  intro h4
  rcases h4 with ⟨f, hf_circ, hf_nz⟩
  have hrf0 : flowResistance (flowSnark b) ≤ 0 := by
    rw [flowResistance_le_iff]
    refine ⟨f, ⟨hf_circ, fun e => (hf_nz e).2⟩, ?_⟩
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    exact (hf_nz e).1 (Finset.mem_filter.mp he).2
  have hrf3 := flowSnark_flowResistance_eq_three hb
  omega

/-- **Strict Snark Theorem (`flowSnark b` is a Strict Snark for Every `b ≥ 5`)**:
`flowSnark b` satisfies all five axioms of Fiol–Mazzuoccolo–Steffen (2018, §1.1) strict snarks:
loopless cubic, connected and `3`-edge-connected, cyclically `4`-edge-connected, girth `≥ 5`
(exact girth `5`), and class `2` (`¬ HasNowhereZeroIntFlow (flowSnark b) 4`). -/
theorem flowSnark_isStrictSnark {b : ℕ} (hb : 5 ≤ b) :
    IsStrictSnark (flowSnark b) :=
  ⟨flowSnark_isLooplessCubic b,
   flowSnark_three_le_cutEdges_of_nonempty_proper b,
   flowSnark_isCyclicallyFourEdgeConnected b,
   flowSnark_hasGirthAtLeast_five b,
   flowSnark_not_hasNowhereZeroIntFlow_four hb⟩

/-- **Strict Snark Flow-Resistance Phase-Transition Theorem (`r_f = 3`, `ω' ≤ 4`, `ω → ∞`)**:
for every target bound `B : ℕ`, there exists an explicit finite **strict snark** `G` (girth `5`,
`3`-edge-connected, cyclically `4`-edge-connected, class `2` loopless cubic) admitting a
nowhere-zero integer `5`-flow such that `flowResistance G = 3`, `weakOddness G ≤ 4`, and
`B ≤ oddness G`. -/
theorem exists_strictSnark_flowResistance_three_oddness_ge (B : ℕ) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq V) (_ : DecidableEq E)
      (G : OrientedGraph V E),
      IsStrictSnark G ∧
      HasNowhereZeroIntFlow G 5 ∧
      flowResistance G = 3 ∧
      weakOddness G ≤ 4 ∧
      B ≤ oddness G := by
  let b := max B 5
  refine ⟨SnarkV b, SnarkE b, inferInstance, inferInstance, inferInstance, inferInstance,
    flowSnark b,
    flowSnark_isStrictSnark (Nat.le_max_right B 5),
    flowSnark_hasNowhereZeroIntFlow_five b,
    flowSnark_flowResistance_eq_three (Nat.le_max_right B 5),
    flowSnark_weakOddness_le_four b,
    (Nat.le_max_left B 5).trans (flowSnark_oddness_ge b)⟩

end TruthMines.TutteFiveFlowConjecture
