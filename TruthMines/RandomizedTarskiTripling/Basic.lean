import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Randomized Query Model and Dimension-Tripling Parameters for Tarski Fixed Points

This module defines the finite `d`-dimensional grid lattice `Grid n d` (`[0, n - 1]^d` under
the coordinatewise partial order), the unique-fixed-point Tarski promise predicate
`IsUniqueTarski`, the adaptive deterministic decision-tree model `QueryTree n d` (recording both
pathwise query count `queriesUsed` and worst-case `depth`), and the general randomized adaptive
query model `RandomizedQueryAlg n d` (covering both bounded-error Monte Carlo and zero-error or
expected-query Las Vegas algorithms).

It also proves the linear Yao minimax tradeoff `yao_linear_tradeoff_unique_tarski` on finite
families of unique-fixed-point Tarski instances and defines the decoupled `(w, L)` recursive
grid-width parameters `gridWidth` and `gridSize`.
-/

namespace TruthMines.RandomizedTarskiTripling

/-- The finite `d`-dimensional grid `[0, n - 1]^d`, equipped with the coordinatewise order. -/
abbrev Grid (n d : ℕ) : Type := Fin d → Fin n

/-- A map `f : Grid n d → Grid n d` is a unique-fixed-point Tarski instance if it is monotone
with respect to the coordinatewise order and admits a unique fixed point. Any algorithm that
finds a fixed point of every monotone map on `Grid n d` a fortiori succeeds on every
`IsUniqueTarski` instance. -/
def IsUniqueTarski {n d : ℕ} (f : Grid n d → Grid n d) : Prop :=
  Monotone f ∧ ∃! x : Grid n d, f x = x

/-- Every nonempty grid `Grid n d` admits a unique-fixed-point Tarski instance (for example, any
constant map). -/
lemma isUniqueTarski_const {n d : ℕ} (c : Grid n d) :
    IsUniqueTarski (fun _ : Grid n d => c) := by
  refine ⟨fun _ _ _ => le_rfl, c, rfl, ?_⟩
  intro y hy
  exact hy.symm

/-- A finite adaptive deterministic query tree over oracle `Grid n d → Grid n d` returning a
candidate fixed point in `Grid n d`. -/
inductive QueryTree (n d : ℕ) : Type
  | leaf (ans : Grid n d) : QueryTree n d
  | query (x : Grid n d) (next : Grid n d → QueryTree n d) : QueryTree n d

/-- Candidate fixed point output by `T` on oracle `f`. -/
def QueryTree.eval {n d : ℕ} : QueryTree n d → (Grid n d → Grid n d) → Grid n d
  | .leaf ans, _ => ans
  | .query x next, f => (next (f x)).eval f

/-- Exact number of oracle evaluation queries made by `T` along its execution path on `f`. -/
def QueryTree.queriesUsed {n d : ℕ} : QueryTree n d → (Grid n d → Grid n d) → ℕ
  | .leaf _, _ => 0
  | .query x next, f => 1 + (next (f x)).queriesUsed f

/-- Indicator (`1` or `0` in `ℕ`) that `T` outputs a fixed point of `f`. -/
def QueryTree.succeedsNat {n d : ℕ} (T : QueryTree n d) (f : Grid n d → Grid n d) : ℕ :=
  if f (T.eval f) = T.eval f then 1 else 0

/-- Worst-case query depth of `T`. -/
def QueryTree.depth {n d : ℕ} [Fintype (Grid n d)] : QueryTree n d → ℕ
  | .leaf _ => 0
  | .query _ next => 1 + Finset.univ.sup fun y => (next y).depth

lemma QueryTree.queriesUsed_le_depth {n d : ℕ} [Fintype (Grid n d)]
    (T : QueryTree n d) (f : Grid n d → Grid n d) :
    T.queriesUsed f ≤ T.depth := by
  induction T with
  | leaf _ => simp [QueryTree.queriesUsed, QueryTree.depth]
  | query x next ih =>
      simp only [QueryTree.queriesUsed, QueryTree.depth]
      have h1 : (next (f x)).queriesUsed f ≤ (next (f x)).depth := ih (f x)
      have h2 : (next (f x)).depth ≤ Finset.univ.sup (fun y => (next y).depth) :=
        Finset.le_sup (f := fun y => (next y).depth) (Finset.mem_univ (f x))
      exact Nat.add_le_add_left (le_trans h1 h2) 1

/-- A randomized adaptive query algorithm on `Grid n d`, modeled as a finite probability
distribution over deterministic adaptive query trees. This model simultaneously encompasses
bounded-error Monte Carlo algorithms (via `depth ≤ Q`) and zero-error or distributional
Las Vegas algorithms (via `expectedQueries f ≤ Q`). -/
structure RandomizedQueryAlg (n d : ℕ) where
  Coins : Type
  [fintypeCoins : Fintype Coins]
  weight : Coins → ℝ
  weight_nonneg : ∀ c, 0 ≤ weight c
  weight_sum_one : ∑ c, weight c = 1
  tree : Coins → QueryTree n d

attribute [instance] RandomizedQueryAlg.fintypeCoins

/-- Probability that `A` outputs a fixed point of `f`. -/
def RandomizedQueryAlg.successProb {n d : ℕ} (A : RandomizedQueryAlg n d)
    (f : Grid n d → Grid n d) : ℝ :=
  ∑ c : A.Coins, A.weight c * ((A.tree c).succeedsNat f : ℝ)

/-- Expected number of oracle queries made by `A` on input `f`. -/
def RandomizedQueryAlg.expectedQueries {n d : ℕ} (A : RandomizedQueryAlg n d)
    (f : Grid n d → Grid n d) : ℝ :=
  ∑ c : A.Coins, A.weight c * ((A.tree c).queriesUsed f : ℝ)

/-- Every Monte Carlo randomized query algorithm whose constituent trees use at most `Q` queries
along every path has expected query count at most `Q` on every input `f`. -/
lemma RandomizedQueryAlg.expectedQueries_le_of_queriesUsed_le {n d : ℕ}
    (A : RandomizedQueryAlg n d) (Q : ℕ)
    (hQ : ∀ (c : A.Coins) (f : Grid n d → Grid n d), (A.tree c).queriesUsed f ≤ Q)
    (f : Grid n d → Grid n d) :
    A.expectedQueries f ≤ (Q : ℝ) := by
  unfold RandomizedQueryAlg.expectedQueries
  calc
    ∑ c : A.Coins, A.weight c * ((A.tree c).queriesUsed f : ℝ)
        ≤ ∑ c : A.Coins, A.weight c * (Q : ℝ) := by
          refine Finset.sum_le_sum fun c _ => ?_
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hQ c f)) (A.weight_nonneg c)
    _ = (∑ c : A.Coins, A.weight c) * (Q : ℝ) := (Finset.sum_mul _ _ _).symm
    _ = (Q : ℝ) := by rw [A.weight_sum_one, one_mul]

/-- Every Monte Carlo randomized query algorithm whose constituent trees have worst-case depth
at most `Q` has expected query count at most `Q` on every input `f`. -/
lemma RandomizedQueryAlg.expectedQueries_le_of_depth_le {n d : ℕ}
    (A : RandomizedQueryAlg n d) (Q : ℕ)
    (hQ : ∀ c : A.Coins, (A.tree c).depth ≤ Q)
    (f : Grid n d → Grid n d) :
    A.expectedQueries f ≤ (Q : ℝ) :=
  A.expectedQueries_le_of_queriesUsed_le Q
    (fun c g => le_trans ((A.tree c).queriesUsed_le_depth g) (hQ c)) f

/-- Linear Yao minimax principle for expected-query randomized Tarski algorithms: if every
deterministic query tree `T` satisfies a linear success-versus-query bound
`∑ s, T.succeedsNat (fam s) ≤ α * |Ω| + β * ∑ s, T.queriesUsed (fam s)` across a nonempty
finite family `fam : Ω → Grid n d → Grid n d` of unique-fixed-point Tarski instances, then for
every randomized algorithm `A` making at most `Q` expected queries on unique-fixed-point
instances, some instance `fam s` satisfies `A.successProb (fam s) ≤ α + β * Q`. -/
theorem yao_exists_hard_instance {n d : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (fam : Ω → Grid n d → Grid n d)
    (hfam : ∀ s : Ω, IsUniqueTarski (fam s))
    (α β : ℝ) (hβ : 0 ≤ β)
    (hdet : ∀ T : QueryTree n d,
      (∑ s : Ω, (T.succeedsNat (fam s) : ℝ)) ≤
        α * (Fintype.card Ω : ℝ) + β * (∑ s : Ω, (T.queriesUsed (fam s) : ℝ)))
    (A : RandomizedQueryAlg n d) (Q : ℝ)
    (hQ : ∀ f : Grid n d → Grid n d, IsUniqueTarski f → A.expectedQueries f ≤ Q) :
    ∃ s : Ω, A.successProb (fam s) ≤ α + β * Q := by
  have hsum_succ :
      ∑ s : Ω, A.successProb (fam s) ≤ (Fintype.card Ω : ℝ) * (α + β * Q) := by
    calc
      ∑ s : Ω, A.successProb (fam s)
          = ∑ s : Ω, ∑ c : A.Coins, A.weight c * ((A.tree c).succeedsNat (fam s) : ℝ) := rfl
      _ = ∑ c : A.Coins, ∑ s : Ω, A.weight c * ((A.tree c).succeedsNat (fam s) : ℝ) :=
            Finset.sum_comm
      _ = ∑ c : A.Coins, A.weight c * (∑ s : Ω, ((A.tree c).succeedsNat (fam s) : ℝ)) := by
            refine Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ c : A.Coins, A.weight c *
            (α * (Fintype.card Ω : ℝ) +
              β * (∑ s : Ω, ((A.tree c).queriesUsed (fam s) : ℝ))) := by
            refine Finset.sum_le_sum fun c _ => ?_
            exact mul_le_mul_of_nonneg_left (hdet (A.tree c)) (A.weight_nonneg c)
      _ = (∑ c : A.Coins, A.weight c) * (α * (Fintype.card Ω : ℝ)) +
            β * (∑ c : A.Coins, A.weight c *
              (∑ s : Ω, ((A.tree c).queriesUsed (fam s) : ℝ))) := by
            simp only [mul_add, Finset.sum_add_distrib]
            congr 1
            · exact (Finset.sum_mul _ _ _).symm
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => ?_
              ring
      _ = α * (Fintype.card Ω : ℝ) + β * (∑ s : Ω, A.expectedQueries (fam s)) := by
            rw [A.weight_sum_one, one_mul]
            congr 2
            calc
              ∑ c : A.Coins, A.weight c * (∑ s : Ω, ((A.tree c).queriesUsed (fam s) : ℝ))
                  = ∑ c : A.Coins, ∑ s : Ω, A.weight c * ((A.tree c).queriesUsed (fam s) : ℝ) := by
                      refine Finset.sum_congr rfl fun c _ => Finset.mul_sum _ _ _
              _ = ∑ s : Ω, ∑ c : A.Coins, A.weight c * ((A.tree c).queriesUsed (fam s) : ℝ) :=
                    Finset.sum_comm
              _ = ∑ s : Ω, A.expectedQueries (fam s) := rfl
      _ ≤ α * (Fintype.card Ω : ℝ) + β * (∑ _s : Ω, Q) := by
            gcongr with s _
            exact hQ (fam s) (hfam s)
      _ = (Fintype.card Ω : ℝ) * (α + β * Q) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
  by_contra! hgt
  have hstrict : (Fintype.card Ω : ℝ) * (α + β * Q) < ∑ s : Ω, A.successProb (fam s) := by
    calc
      (Fintype.card Ω : ℝ) * (α + β * Q)
          = ∑ _s : Ω, (α + β * Q) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ < ∑ s : Ω, A.successProb (fam s) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ => hgt s
  exact not_lt_of_ge hsum_succ hstrict

/-- Linear Yao query-complexity lower bound corollary. -/
theorem yao_linear_tradeoff_unique_tarski {n d : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (fam : Ω → Grid n d → Grid n d)
    (hfam : ∀ s : Ω, IsUniqueTarski (fam s))
    (α β : ℝ) (hβ : 0 ≤ β)
    (hdet : ∀ T : QueryTree n d,
      (∑ s : Ω, (T.succeedsNat (fam s) : ℝ)) ≤
        α * (Fintype.card Ω : ℝ) + β * (∑ s : Ω, (T.queriesUsed (fam s) : ℝ)))
    (A : RandomizedQueryAlg n d) (δ Q : ℝ)
    (hsucc : ∀ f : Grid n d → Grid n d, IsUniqueTarski f → δ ≤ A.successProb f)
    (hQ : ∀ f : Grid n d → Grid n d, IsUniqueTarski f → A.expectedQueries f ≤ Q) :
    δ ≤ α + β * Q := by
  obtain ⟨s, hs⟩ := yao_exists_hard_instance fam hfam α β hβ hdet A Q hQ
  exact le_trans (hsucc (fam s) (hfam s)) hs

/-! ## Decoupled `(w, L)` Dimension-Tripling Grid-Width Parameters -/

/-- Number of sub-blocks `N = (4 * L + 2) * w + 1` at a tripling step with stripe width `w` and
outer label count `L`. -/
def subBlockCount (w L : ℕ) : ℕ :=
  (4 * L + 2) * w + 1

/-- Sub-level label count `L' = (L + 1) * w + 2` required by the random-jump sublabel chain with
stripe width `w` and outer label count `L`. -/
def subLabelCount (w L : ℕ) : ℕ :=
  (L + 1) * w + 2

/-- Recursive grid width `gridWidth w r L` of the level-`r` hard family (in dimension
`2 * 3 ^ r`) with stripe width `w` and top label count `L`. -/
def gridWidth (w : ℕ) : ℕ → ℕ → ℕ
  | 0, L => w * (L + 1)
  | r + 1, L => subBlockCount w L * gridWidth w r (subLabelCount w L)

/-- Canonical grid width `gridSize w k = gridWidth w k w` at recursion depth `k` (dimension
`2 * 3 ^ k`) when both the stripe width and the top-level label count equal `w`. -/
def gridSize (w k : ℕ) : ℕ :=
  gridWidth w k w

end TruthMines.RandomizedTarskiTripling
