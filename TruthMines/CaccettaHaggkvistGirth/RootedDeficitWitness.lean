import TruthMines.CaccettaHaggkvistGirth.RootedDeficit

/-!
# A finite equality configuration for the proposed rooted deficit inequality

The underlying five cyclic blocks have weights 25, 25, 20, 21, 25.
Blocks two and three are themselves directed 5-cycles, with vertex
weights 5 and 4 respectively. Consecutive blocks are completely joined.
All checks below use kernel reduction on the 13-vertex weighted quotient.
-/

set_option autoImplicit false

namespace TruthMines.CaccettaHaggkvistGirth
namespace RootedDeficitWitness

private def arc (i j : Fin 13) : Bool :=
  (i == 0 && 1 ≤ j.val && j.val ≤ 5) ||
  (1 ≤ i.val && i.val ≤ 5 &&
    ((6 ≤ j.val && j.val ≤ 10) || j.val == 1 + i.val % 5)) ||
  (6 ≤ i.val && i.val ≤ 10 &&
    (j == 11 || j.val == 6 + (i.val - 5) % 5)) ||
  (i == 11 && j == 12) || (i == 12 && j == 0)

def graph : Digraph (Fin 13) where
  Adj i j := arc i j = true
  loopless := by decide

instance : DecidableRel graph.Adj := fun i j => inferInstanceAs (Decidable (arc i j = true))

def weight (i : Fin 13) : ℕ :=
  if i = 0 then 25 else if i.val ≤ 5 then 5 else
  if i.val ≤ 10 then 4 else if i = 11 then 21 else 25

private theorem noFour_of_short_checks {V : Type*} (D : Digraph V)
    (h₂ : ∀ u v, D.Adj u v → ¬ D.Adj v u)
    (h₃ : ∀ u v w, D.Adj u v → D.Adj v w → ¬ D.Adj w u)
    (h₄ : ∀ u v w z, D.Adj u v → D.Adj v w → D.Adj w z → ¬ D.Adj z u) :
    ¬ D.HasCycleAtMost 4 := by
  rintro ⟨c, hc, hlen⟩
  cases c with
  | nil => exact hc
  | cons u t =>
    cases t with
    | nil => exact D.loopless u hc.2.1
    | cons v t =>
      cases t with
      | nil => exact h₂ u v hc.2.1 hc.2.2.1
      | cons w t =>
        cases t with
        | nil => exact h₃ u v w hc.2.1 hc.2.2.1 hc.2.2.2.1
        | cons z t =>
          cases t with
          | nil => exact h₄ u v w z hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1
          | cons x r => simp at hlen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem noCycleAtMostFour : ¬ graph.HasCycleAtMost 4 :=
  noFour_of_short_checks graph (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem noIndependentFour : graph.noIndependentFour := by
  unfold Digraph.noIndependentFour Digraph.nonAdjacentPair
  decide

set_option maxRecDepth 8192 in
theorem noIndependentThreeOut : graph.noIndependentThreeOut 0 := by
  unfold Digraph.noIndependentThreeOut Digraph.noIndependentThreeOn Digraph.nonAdjacentPair
  decide

theorem positive_weight : ∀ i, 0 < weight i := by decide

theorem all_outweights : ∀ i, Digraph.mass weight (graph.outNeighbors i) = 25 := by decide

theorem strict_second_weight : Digraph.mass weight (graph.strictSecondOut 0) = 20 := by decide

theorem total_weight : Digraph.mass weight Finset.univ = 116 := by decide

/-- The displayed rooted example meets every hypothesis with d = 25 and s = 5,
and saturates the proposed conclusion. In particular, the unknown universal
inequality cannot hold with a larger coefficient in place of 16. -/
theorem equality_configuration :
    (∀ i, 0 < weight i) ∧ ¬ graph.HasCycleAtMost 4 ∧ graph.noIndependentFour ∧
    graph.noIndependentThreeOut 0 ∧
    (∀ i, 25 ≤ Digraph.mass weight (graph.outNeighbors i)) ∧
    Digraph.mass weight (graph.outNeighbors 0) = 25 ∧
    Digraph.mass weight (graph.strictSecondOut 0) + 5 = 25 ∧
    20 * 25 + 16 * 5 = 5 * Digraph.mass weight Finset.univ := by
  refine ⟨positive_weight, noCycleAtMostFour, noIndependentFour, noIndependentThreeOut,
    fun i => (all_outweights i).ge, all_outweights 0, ?_, ?_⟩
  · rw [strict_second_weight]
  · rw [total_weight]

end RootedDeficitWitness
end TruthMines.CaccettaHaggkvistGirth
