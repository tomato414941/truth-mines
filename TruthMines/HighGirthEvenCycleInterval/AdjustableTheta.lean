module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section

/-! Exact even cycles from three internally disjoint adjustable routes. -/

namespace TruthMines.HighGirthEvenCycleInterval

theorem two_routes_same_parity (a : Fin 3 → ℕ) :
    ∃ i j : Fin 3, i ≠ j ∧ a i % 2 = a j % 2 := by
  by_cases h01 : a 0 % 2 = a 1 % 2
  · exact ⟨0, 1, by decide, h01⟩
  by_cases h02 : a 0 % 2 = a 2 % 2
  · exact ⟨0, 2, by decide, h02⟩
  exact ⟨1, 2, by decide, by omega⟩

theorem even_gap_from_ones_twos (u v d : ℕ) (hEven : d % 2 = 0)
    (hBound : d ≤ u + 2 * v) :
    ∃ i j : ℕ, i ≤ u ∧ j ≤ v ∧ d = i + 2 * j := by
  by_cases h : d / 2 ≤ v
  · exact ⟨0, d / 2, by omega, h, by omega⟩
  · exact ⟨d - 2 * v, v, by omega, le_rfl, by omega⟩

/-- The two selected routes can reach any prescribed even target whose half
is no farther away than each route's adjustment capacity. -/
theorem theta_exact_even_length (base ones twos : Fin 3 → ℕ) (half error : ℕ)
    (hUp : ∀ i, base i ≤ half) (hDown : ∀ i, half ≤ base i + error)
    (hCapacity : ∀ i, error ≤ ones i + 2 * twos i) :
    ∃ i j : Fin 3, i ≠ j ∧ ∃ u₁ u₂ v₁ v₂ : ℕ,
      u₁ ≤ ones i ∧ u₂ ≤ ones j ∧ v₁ ≤ twos i ∧ v₂ ≤ twos j ∧
      base i + (u₁ + 2 * v₁) + (base j + (u₂ + 2 * v₂)) = 2 * half := by
  obtain ⟨i, j, hNe, hPar⟩ := two_routes_same_parity base
  let d := 2 * half - base i - base j
  have hExact : base i + base j + d = 2 * half := by
    dsimp [d]
    have := hUp i
    have := hUp j
    omega
  have hdEven : d % 2 = 0 := by omega
  have hCap : d ≤ ones i + ones j + 2 * (twos i + twos j) := by
    have := hDown i
    have := hDown j
    have := hCapacity i
    have := hCapacity j
    omega
  obtain ⟨u, v, hu, hv, hd⟩ :=
    even_gap_from_ones_twos (ones i + ones j) (twos i + twos j) d hdEven hCap
  refine ⟨i, j, hNe, min u (ones i), u - min u (ones i),
    min v (twos i), v - min v (twos i), ?_, ?_, ?_, ?_, ?_⟩
  all_goals omega

/-- The first pruning step reaching half the vertices would have boundary
strictly below the expansion paid by the surviving fourth. -/
theorem pruning_first_crossing_impossible (n α a w b : ℚ)
    (hn : 0 < n) (hα : 0 < α)
    (ha : a ≤ α * n / 32) (hw : w ≤ 3 * n / 4)
    (hup : b ≤ a + α * w / 4) (hdown : α * n / 4 ≤ b) :
    False := by
  have hmul := mul_le_mul_of_nonneg_left hw hα.le
  have hpos := mul_pos hα hn
  linarith

/-- Once pruning is known to stop before the halfway point, its mass is
at most four thirds of the explicitly charged incidences divided by expansion. -/
theorem pruning_mass (α a w b : ℚ) (hα : 0 < α)
    (hup : b ≤ a + α * w / 4) (hdown : α * w ≤ b) :
    w ≤ 4 * a / (3 * α) := by
  apply (le_div_iff₀ (by positivity : 0 < 3 * α)).2
  nlinarith



structure AdjustableTheta {V : Type*} (G : SimpleGraph V) (s t : V) where
  base : Fin 3 → ℕ
  ones : Fin 3 → ℕ
  twos : Fin 3 → ℕ
  route : ∀ i : Fin 3, Fin (ones i + 1) → Fin (twos i + 1) → G.Walk s t
  isPath : ∀ i a b, (route i a b).IsPath
  length : ∀ i a b, (route i a b).length = base i + (a.val + 2 * b.val)
  separated : ∀ i j a b c d, i ≠ j → ∀ x,
      x ∈ (route i a b).support → x ∈ (route j c d).support → x = s ∨ x = t

/-- Matching the parity of two of the three route families gives an actual simple cycle. -/
theorem exact_even_cycle_of_adjustable_theta {V : Type*} {G : SimpleGraph V}
    {s t : V} (T : AdjustableTheta G s t) (half error : ℕ) (hHalf : 2 ≤ half)
    (hUp : ∀ i, T.base i ≤ half) (hDown : ∀ i, half ≤ T.base i + error)
    (hCapacity : ∀ i, error ≤ T.ones i + 2 * T.twos i) :
    ∃ w : G.Walk s s, w.IsCycle ∧ w.length = 2 * half := by
  obtain ⟨i, j, hij, a, c, b, d, ha, hc, hb, hd, he⟩ :=
    theta_exact_even_length T.base T.ones T.twos half error hUp hDown hCapacity
  let a' : Fin (T.ones i + 1) := ⟨a, by omega⟩
  let c' : Fin (T.ones j + 1) := ⟨c, by omega⟩
  let b' : Fin (T.twos i + 1) := ⟨b, by omega⟩
  let d' : Fin (T.twos j + 1) := ⟨d, by omega⟩
  let p := T.route i a' b'
  let q := T.route j c' d'
  have hp : p.IsPath := T.isPath i a' b'
  have hq : q.IsPath := T.isPath j c' d'
  have hqr : q.reverse.IsPath := (SimpleGraph.Walk.isPath_reverse_iff q).2 hq
  have hEnds := T.separated i j a' b' c' d' hij
  have hlen : p.length + q.length = 2 * half := by
    change (T.route i a' b').length + (T.route j c' d').length = _
    rw [T.length, T.length]
    exact he
  have hdis : p.support.tail.Disjoint q.reverse.support.tail := by
    rw [List.disjoint_left]
    intro x hx hy
    have hx' : x ∈ p.support := List.mem_of_mem_tail hx
    have hy' : x ∈ q.support := by
      simpa [SimpleGraph.Walk.support_reverse] using List.mem_of_mem_tail hy
    have hns : s ∉ p.support.tail := by
      have hnodup := hp.support_nodup
      rw [← p.cons_tail_support] at hnodup
      exact (List.nodup_cons.mp hnodup).1
    have hnt : t ∉ q.reverse.support.tail := by
      have hnodup := hqr.support_nodup
      rw [← q.reverse.cons_tail_support] at hnodup
      exact (List.nodup_cons.mp hnodup).1
    rcases hEnds x hx' hy' with hs | ht
    · exact hns (hs ▸ hx)
    · exact hnt (ht ▸ hy)
  have hone : 1 < p.length ∨ 1 < q.reverse.length := by
    rw [SimpleGraph.Walk.length_reverse]
    omega
  exact ⟨p.append q.reverse, hp.isCycle_append hqr hdis hone, by simpa using hlen⟩

/-- Natural-number specification of the unconditional high-girth interval.
A definition is not a proof of this target. -/
def TargetConjecture : Prop :=
  ∀ A : ℕ, ∃ C c N₀ : ℕ, 0 < C ∧ 0 < c ∧ 16 ≤ N₀ ∧
    ∀ (n : ℕ), N₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      let L := n.log2 + 1
      (∀ v, 3 ≤ G.degree v ∧ G.degree v ≤ max 3 (L ^ A)) →
      ∀ g : ℕ, C * L * (L.log2 + 1) ≤ g ^ 2 →
        (∀ (v : Fin n) (w : G.Walk v v), w.IsCycle → g ≤ w.length) →
        ∀ q : ℕ, q % 2 = 0 → c * L ^ (2 * A + 6) ≤ q →
          q ≤ L ^ (2 * A + 10) → ∃ (v : Fin n) (w : G.Walk v v), w.IsCycle ∧ w.length = q



end TruthMines.HighGirthEvenCycleInterval
