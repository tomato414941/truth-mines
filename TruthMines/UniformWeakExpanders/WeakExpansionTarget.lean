module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Ring

public section

namespace TruthMines.UniformWeakExpanders

universe u

open SimpleGraph

/-- The outward oriented darts count undirected cut edges once. -/
@[expose] def EdgeExpansion {V : Type u} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (α : ℚ) : Prop :=
  ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
    α * S.card ≤ ((Finset.univ.filter fun e : G.Dart =>
      e.fst ∈ S ∧ e.snd ∉ S).card : ℚ)

/-- Deleting any one vertex leaves a connected graph. -/
@[expose] def TwoVertexConnected {V : Type u} [Fintype V] (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ G.Connected ∧ ∀ x : V, (G.induce {y | y ≠ x}).Connected

/-- An unproved Lean target for exact even lengths under uniform weak
edge expansion. T is an integer upper bound on inverse expansion.
The interval is [C s² T⁴, n / (C s T³)], where
s = floor(log₂(2n)) + 1. The size condition pays for local
switch discovery before fitting the long connectors. -/
def WeakExpansionTargetConjecture : Prop :=
  ∀ Δ : ℕ, 3 ≤ Δ → ∃ C N : ℕ, 2 ≤ C ∧ 2 ≤ N ∧
    ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (T q : ℕ),
      let n := Fintype.card V
      let s := Nat.log2 (2 * n) + 1
      N ≤ n → 1 ≤ T → TwoVertexConnected G →
      (∀ x, 3 ≤ G.degree x ∧ G.degree x ≤ Δ) →
      EdgeExpansion G (1 / (T : ℚ)) →
      q % 2 = 0 → C * s ^ 2 * T ^ 4 ≤ q →
      C * s ^ 6 * T ^ 8 ≤ n → C * q * s * T ^ 3 ≤ n →
      ∃ x : V, ∃ c : G.Walk x x, c.IsCycle ∧ c.length = q


/-- The interval contains a dyadic integer under the corresponding
product-capacity inequality. This does not prove the graph assertion. -/
theorem weak_interval_has_dyadic {C T s n : ℕ}
    (hC : 2 ≤ C) (hT : 1 ≤ T) (hs : 1 ≤ s)
    (h : 2 * C ^ 2 * s ^ 6 * T ^ 8 ≤ n) :
    ∃ j : ℕ, 2 ≤ j ∧
      C * s ^ 2 * T ^ 4 ≤ 2 ^ j ∧
      C * s ^ 6 * T ^ 8 ≤ n ∧ C * (2 ^ j) * s * T ^ 3 ≤ n := by
  let m := C * s ^ 2 * T ^ 4
  have hm : 2 ≤ m :=
    calc
      2 ≤ C := hC
      _ ≤ C * s ^ 2 * T ^ 4 := by
        have hs' : 1 ≤ s ^ 2 := Nat.one_le_pow _ _ hs
        have ht' : 1 ≤ T ^ 4 := Nat.one_le_pow _ _ hT
        calc
          C = C * 1 * 1 := by simp
          _ ≤ C * s ^ 2 * T ^ 4 := Nat.mul_le_mul (Nat.mul_le_mul_left C hs') ht'
  let j := m.log2 + 1
  have hj : 2 ≤ j := by
    have hml : 1 ≤ m.log2 := (Nat.le_log2 (by omega : m ≠ 0)).2 (by simpa using hm)
    dsimp [j]
    omega
  have hlow : m ≤ 2 ^ j := (Nat.lt_log2_self (n := m)).le
  have hu : 2 ^ j ≤ 2 * m := by
    rw [show j = m.log2 + 1 from rfl, pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.log2_self_le (by omega : m ≠ 0))
  have hC' : C ≤ 2 * C ^ 2 := by
    calc
      C = C * 1 := by simp
      _ ≤ C * (2 * C) := Nat.mul_le_mul_left C (by omega)
      _ = 2 * C ^ 2 := by ring
  refine ⟨j, hj, hlow, ?_, ?_⟩
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC')).trans h
  calc
    C * 2 ^ j * s * T ^ 3 ≤ C * (2 * m) * s * T ^ 3 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu))
    _ = 2 * C ^ 2 * s ^ 3 * T ^ 7 := by dsimp [m]; ring
    _ ≤ 2 * C ^ 2 * s ^ 6 * T ^ 8 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide)))
        (Nat.pow_le_pow_right (by omega) (by decide))
    _ ≤ n := h


end TruthMines.UniformWeakExpanders
