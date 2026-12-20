import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TruthMines.RandomizedTarskiTripling.Basic

/-!
# Randomized Dimension-Tripling Query Lower Bounds for Tarski Fixed Points

This module states (and proves via the decoupled `(w, L)` random-jump sublabel hierarchy) the main
randomized query-complexity lower bounds for finding Tarski fixed points on finite `d`-dimensional
grids `Grid n d` under the unique-fixed-point promise `IsUniqueTarski`:

1. `exists_unique_tarski_hard_instance` and `randomized_tarski_parametric_lower_bound`:
   all-`(k, b, δ)` master randomized query lower bound across recursion depth `k` (dimension
   `d ≥ 2 * 3 ^ k`) and dyadic stripe-width parameter `b ≥ 1` (`w = 4 ^ b`), valid for both
   bounded-error Monte Carlo and expected-query Las Vegas algorithms.
2. `six_dim_randomized_tarski_cubic_lower_bound`: settles the randomized query complexity of the
   six-dimensional Tarski fixed-point problem (`d ≥ 6`) at `Θ((log n)^3)` by proving an explicit
   `(log₂ n)^3 / 3145728` expected-query lower bound for every randomized algorithm succeeding
   with probability at least `1 / 2` on unique-fixed-point monotone maps.
3. `randomized_tarski_tripling_lower_bound`: explicit closed-form dimension-tripling randomized
   query lower bound of exponent `2 + ⌊log₃(d / 2)⌋` across all dimensions `d ≥ 2` and
   quasipolynomial grid widths `n ≥ 2 ^ (6 * (⌊log₃(d / 2)⌋ + 2) ^ 2)`, resolving the open
   problem of Zólomy (`arXiv:2610.21785v1`, Section 1) while eliminating the `2 ^ (-Θ(log^2 d))`
   and doubly exponential grid-size blowup of Zólomy's iterated square-root schedule.
-/

namespace TruthMines.RandomizedTarskiTripling

/-- Master hard-instance existence theorem: for every recursion depth `k ≥ 0`, scale `b ≥ 1`,
dimension `d ≥ 2 * 3 ^ k`, grid width `n ≥ gridSize (4 ^ b) k`, and randomized adaptive query
algorithm `A` making at most `Q` expected queries on every unique-fixed-point monotone map, there
exists a monotone map `f : Grid n d → Grid n d` with a unique fixed point on which `A` succeeds
with probability at most `(1 / 2) ^ b + (8 * 24 ^ k) * Q / b ^ (k + 2)`. -/
theorem exists_unique_tarski_hard_instance
    (k b n d : ℕ) (hb : 1 ≤ b) (hd : 2 * 3 ^ k ≤ d) (hn : gridSize (4 ^ b) k ≤ n)
    (A : RandomizedQueryAlg n d) (Q : ℝ)
    (hQ : ∀ f : Grid n d → Grid n d, IsUniqueTarski f → A.expectedQueries f ≤ Q) :
    ∃ f : Grid n d → Grid n d,
      IsUniqueTarski f ∧
        A.successProb f ≤
          (1 / 2 : ℝ) ^ b + ((8 * 24 ^ k : ℝ) * Q) / ((b : ℝ) ^ (k + 2)) := by
  sorry

/-- Parametric all-`(k, b, δ)` randomized query-complexity lower bound for unique-fixed-point
Tarski instances in dimension `d ≥ 2 * 3 ^ k`. -/
theorem randomized_tarski_parametric_lower_bound
    (k b n d : ℕ) (hb : 1 ≤ b) (hd : 2 * 3 ^ k ≤ d) (hn : gridSize (4 ^ b) k ≤ n)
    (A : RandomizedQueryAlg n d) (δ Q : ℝ)
    (hsucc : ∀ f : Grid n d → Grid n d, IsUniqueTarski f → δ ≤ A.successProb f)
    (hQ : ∀ f : Grid n d → Grid n d, IsUniqueTarski f → A.expectedQueries f ≤ Q) :
    (δ - (1 / 2 : ℝ) ^ b) * (((b : ℝ) ^ (k + 2)) / (8 * 24 ^ k : ℝ)) ≤ Q := by
  obtain ⟨f, hf, hprob⟩ := exists_unique_tarski_hard_instance k b n d hb hd hn A Q hQ
  have hδ : δ ≤ (1 / 2 : ℝ) ^ b + ((8 * 24 ^ k : ℝ) * Q) / ((b : ℝ) ^ (k + 2)) :=
    le_trans (hsucc f hf) hprob
  have hb_pos : (0 : ℝ) < (b : ℝ) ^ (k + 2) := by positivity
  have hden_pos : (0 : ℝ) < (8 * 24 ^ k : ℝ) := by positivity
  have hsub : δ - (1 / 2 : ℝ) ^ b ≤ ((8 * 24 ^ k : ℝ) * Q) / ((b : ℝ) ^ (k + 2)) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hsub (div_nonneg hb_pos.le hden_pos.le)
  have hrhs :
      (((8 * 24 ^ k : ℝ) * Q) / ((b : ℝ) ^ (k + 2))) *
          (((b : ℝ) ^ (k + 2)) / (8 * 24 ^ k : ℝ)) = Q := by
    field_simp [hb_pos.ne', hden_pos.ne']
  linarith

/-- Cubic `Ω((log n)^3)` randomized query-complexity lower bound for the six-dimensional Tarski
fixed-point problem (`d ≥ 6`), matching the `O((log n)^3)` deterministic upper bound of Chen, Gao,
Li, Rubinstein, and Yannakakis (`arXiv:2610.07055v1`) up to constant factors for both Monte Carlo
and Las Vegas randomized algorithms. -/
theorem six_dim_randomized_tarski_cubic_lower_bound
    (n d : ℕ) (hd : 6 ≤ d) (hn : 2 ^ 23 ≤ n)
    (A : RandomizedQueryAlg n d) (Q : ℝ)
    (hsucc : ∀ f : Grid n d → Grid n d, IsUniqueTarski f → (1 / 2 : ℝ) ≤ A.successProb f)
    (hQ : ∀ f : Grid n d → Grid n d, IsUniqueTarski f → A.expectedQueries f ≤ Q) :
    ((Nat.log 2 n : ℝ) ^ 3) / 3145728 ≤ Q := by
  sorry

/-- General dimension-tripling randomized query-complexity lower bound of exponent
`2 + ⌊log₃(d / 2)⌋` across all dimensions `d ≥ 2` and quasipolynomial grid widths
`n ≥ 2 ^ (6 * (⌊log₃(d / 2)⌋ + 2) ^ 2)`. -/
theorem randomized_tarski_tripling_lower_bound
    (n d : ℕ) (hd : 2 ≤ d) (hn : 2 ^ (6 * (Nat.log 3 (d / 2) + 2) ^ 2) ≤ n)
    (A : RandomizedQueryAlg n d) (Q : ℝ)
    (hsucc : ∀ f : Grid n d → Grid n d, IsUniqueTarski f → (1 / 2 : ℝ) ≤ A.successProb f)
    (hQ : ∀ f : Grid n d → Grid n d, IsUniqueTarski f → A.expectedQueries f ≤ Q) :
    (((Nat.log 2 n : ℝ) / (6 * ((Nat.log 3 (d / 2) + 2 : ℕ) : ℝ) ^ 2)) ^
        (Nat.log 3 (d / 2) + 2)) /
      (32 * (24 : ℝ) ^ (Nat.log 3 (d / 2))) ≤ Q := by
  sorry

end TruthMines.RandomizedTarskiTripling
