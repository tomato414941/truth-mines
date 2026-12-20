import TruthMines.UndirectedCirculants.Basic

/-! # A common fixed-diameter limit for exact and approximate undirected circulants -/

open Finset CirculantBases TruthMines.FixedOrderBases TruthMines.CyclicTripleBasis
open Filter
open scoped Classical

namespace TruthMines.UndirectedCirculants

/-- The order normalized by the degree to the power h has a positive limit
through all degrees, even with a fixed divisibility requirement on the order.
Allowing o(d^h) missing targets and only a degree budget gives the same limit. -/
theorem undirected_limit (h : ℕ) (hh : 2 ≤ h) :
    0 < coefficient h ∧ coefficient h ≤ 1 / (h.factorial : ℝ) ∧
    (∀ L : ℕ, 0 < L →
      Tendsto (fun d : ℕ => (extremum h L d : ℝ) / (d : ℝ) ^ h) atTop (nhds (coefficient h))) ∧
    (∀ E : ℕ → ℕ, Tendsto (fun d => (E d : ℝ) / (d : ℝ) ^ h) atTop (nhds 0) →
      Tendsto (fun d => (relaxed h d (E d) : ℝ) / (d : ℝ) ^ h) atTop (nhds (coefficient h))) := by
  sorry

end TruthMines.UndirectedCirculants
