import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Order.WellFoundedSet

/-!
# Comparison-Based Sorting Decision Trees and Ford–Johnson Count

This module defines the comparison decision-tree model (`CompTree`) for sorting `n` distinct
elements, the worst-case optimal comparison count `minSortingComparisons n` ($S(n)$, OEIS A036604),
and the Ford–Johnson merge-insertion formula `fordJohnsonComparisons n`
($F(n) = \sum_{k=1}^n \lceil \log_2(3k/4) \rceil$, OEIS A001768).
-/

namespace TruthMines.MinimumComparisonSorting

/-- A binary comparison decision tree over `n` input positions `Fin n`.
At `branch leftIdx rightIdx ltTree gtTree`, the algorithm compares `v leftIdx < v rightIdx`;
at `leaf perm`, it outputs the sorted index permutation `perm`. -/
inductive CompTree (n : ℕ) where
  | leaf (perm : List (Fin n)) : CompTree n
  | branch (leftIdx rightIdx : Fin n) (ltTree gtTree : CompTree n) : CompTree n
  deriving DecidableEq, Repr

/-- Worst-case number of comparisons (height) of a comparison decision tree. -/
def CompTree.depth {n : ℕ} : CompTree n → ℕ
  | .leaf _ => 0
  | .branch _ _ ltTree gtTree => 1 + max ltTree.depth gtTree.depth

/-- List of all leaf output lists in left-to-right order. -/
def CompTree.leafOutputs {n : ℕ} : CompTree n → List (List (Fin n))
  | .leaf perm => [perm]
  | .branch _ _ ltTree gtTree => ltTree.leafOutputs ++ gtTree.leafOutputs

/-- Evaluate a comparison decision tree on an input valuation `v : Fin n → ℤ`. -/
def CompTree.eval {n : ℕ} : CompTree n → (Fin n → ℤ) → List (Fin n)
  | .leaf perm, _ => perm
  | .branch leftIdx rightIdx ltTree gtTree, v =>
      if v leftIdx < v rightIdx then ltTree.eval v else gtTree.eval v

lemma CompTree.eval_mem_leafOutputs {n : ℕ} (t : CompTree n) (v : Fin n → ℤ) :
    t.eval v ∈ t.leafOutputs := by
  induction t with
  | leaf _ => simp [CompTree.eval, CompTree.leafOutputs]
  | branch leftIdx rightIdx ltTree gtTree ihL ihR =>
      simp only [CompTree.eval, CompTree.leafOutputs, List.mem_append]
      split_ifs
      · exact Or.inl ihL
      · exact Or.inr ihR

/-- Output list `out` sorts valuation `v` when `out` is a permutation of `List.finRange n`
whose values under `v` are strictly increasing. -/
def IsSortedFor (n : ℕ) (v : Fin n → ℤ) (out : List (Fin n)) : Prop :=
  out.Perm (List.finRange n) ∧ out.Pairwise (fun a b => v a < v b)

/-- A comparison decision tree sorts `n` elements if it produces a strictly sorted
permutation of `0, ..., n - 1` on every injective valuation `v : Fin n → ℤ`. -/
def CompTree.Sorts {n : ℕ} (t : CompTree n) : Prop :=
  ∀ v : Fin n → ℤ, Function.Injective v → IsSortedFor n v (t.eval v)

/-- `n` distinct elements can be sorted in at most `c` worst-case comparisons. -/
def SortableIn (n c : ℕ) : Prop :=
  ∃ t : CompTree n, t.Sorts ∧ t.depth ≤ c

lemma SortableIn.mono {n c d : ℕ} (h : SortableIn n c) (hcd : c ≤ d) : SortableIn n d := by
  rcases h with ⟨t, hs, hd⟩
  exact ⟨t, hs, le_trans hd hcd⟩

/-- Minimum worst-case number of comparisons $S(n)$ required to sort `n` distinct elements. -/
noncomputable def minSortingComparisons (n : ℕ) : ℕ :=
  sInf {c : ℕ | SortableIn n c}

lemma minSortingComparisons_le_of_sortableIn {n c : ℕ} (h : SortableIn n c) :
    minSortingComparisons n ≤ c :=
  Nat.sInf_le h

lemma sortableIn_minSortingComparisons {n : ℕ} (hne : ∃ c, SortableIn n c) :
    SortableIn n (minSortingComparisons n) :=
  Nat.sInf_mem hne

/-- The single-step Ford–Johnson increment $\lceil \log_2(3k/4) \rceil$, expressed in integer
arithmetic as `Nat.clog 2 ((3 * k + 3) / 4)` for $k \ge 1$. -/
def fordJohnsonStep (k : ℕ) : ℕ :=
  Nat.clog 2 ((3 * k + 3) / 4)

/-- The Ford–Johnson merge-insertion comparison count
$F(n) = \sum_{k=1}^n \lceil \log_2(3k/4) \rceil$ (OEIS A001768). -/
def fordJohnsonComparisons (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, fordJohnsonStep k

lemma fordJohnsonComparisons_zero : fordJohnsonComparisons 0 = 0 := by
  rfl

lemma fordJohnsonComparisons_one : fordJohnsonComparisons 1 = 0 := by
  decide

lemma fordJohnsonComparisons_succ (n : ℕ) :
    fordJohnsonComparisons (n + 1) = fordJohnsonComparisons n + fordJohnsonStep (n + 1) := by
  simp only [fordJohnsonComparisons]
  have hEq : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hEq, Finset.sum_insert]
  · omega
  · simp

lemma fordJohnsonStep_characterization {k t : ℕ} (_hk : 1 ≤ k) :
    fordJohnsonStep k ≤ t ↔ 3 * k ≤ 4 * 2 ^ t := by
  rw [fordJohnsonStep, Nat.clog_le_iff_le_pow (by omega : 1 < 2)]
  have hPos : 0 < 2 ^ t := Nat.two_pow_pos t
  omega

end TruthMines.MinimumComparisonSorting
