import TruthMines.NestedSymmetricModularCircuits.Defs
import TruthMines.NestedSymmetricModularCircuits.BinomialPeriod
import TruthMines.NestedSymmetricModularCircuits.PolynomialDegree

/-!
# Exponential Lower Bounds for Depth-2 Nested Block-Symmetric `MOD_m`-Circuits

Establishes exponential gate-count (and hence total size) lower bounds for general rooted DAG
`MOD_m`-circuits of depth at most `2` invariant under `TreeAut (k₁ :: ks)` (without assuming
circuit rigidity), for `boolAnd`, `boolOr`, and `boolMajority`:

* `depth_two_nested_symmetric_mod_lower`: whenever `2 ≤ m`, `2 * (s₁ + 1) ≤ k₁` (which holds
  automatically for all composite `m ≥ 4` via `two_mul_succ_le_binomialModPeriod`),
  `binomialModPeriod m s₁ ≤ k₁`, and `binomialModPeriod m s_j ≤ k_j` across `ks`, every
  `TreeAut (k₁ :: ks)`-symmetric `ModCircuit` of depth `≤ 2` computing `boolAnd` satisfies
  `(k₁.choose (s₁ + 1)) ^ (∏_{j=2}^h (s_j + 1)) ≤ C.numGates ≤ C.size`.
* `depth_two_nested_symmetric_mod_or_lower` and
  `depth_two_nested_symmetric_mod_majority_lower`: the same exponential lower bounds for
  `boolOr` and `boolMajority`.
-/

namespace TruthMines.NestedSymmetricModularCircuits

/-- Exponential gate-count lower bound for depth-2 `TreeAut (k₁ :: ks)`-symmetric `MOD_m`-circuits
computing `boolAnd` (without assuming circuit rigidity). -/
theorem depth_two_nested_symmetric_mod_lower
    {m : ℕ} (hm : 2 ≤ m)
    (k₁ s₁ : ℕ) (ks ss : List ℕ)
    (hlen : ks.length = ss.length)
    (h2s : 2 * (s₁ + 1) ≤ k₁)
    (hper₁ : binomialModPeriod m s₁ ≤ k₁)
    (hper : ∀ p ∈ List.zip ks ss, binomialModPeriod m p.2 ≤ p.1)
    (C : ModCircuit (TreeLeaf (k₁ :: ks)) m)
    (hdepth : C.depth ≤ 2)
    (hsym : C.IsSymmetric (TreeAut (k₁ :: ks)))
    (hcomp : C.Computes boolAnd) :
    (k₁.choose (s₁ + 1)) ^ (ss.map (· + 1)).prod ≤ C.numGates := by
  sorry

/-- Exponential gate-count lower bound for depth-2 `TreeAut (k₁ :: ks)`-symmetric `MOD_m`-circuits
computing `boolOr` (without assuming circuit rigidity). -/
theorem depth_two_nested_symmetric_mod_or_lower
    {m : ℕ} (hm : 2 ≤ m)
    (k₁ s₁ : ℕ) (ks ss : List ℕ)
    (hlen : ks.length = ss.length)
    (h2s : 2 * (s₁ + 1) ≤ k₁)
    (hper₁ : binomialModPeriod m s₁ ≤ k₁)
    (hper : ∀ p ∈ List.zip ks ss, binomialModPeriod m p.2 ≤ p.1)
    (C : ModCircuit (TreeLeaf (k₁ :: ks)) m)
    (hdepth : C.depth ≤ 2)
    (hsym : C.IsSymmetric (TreeAut (k₁ :: ks)))
    (hcomp : C.Computes boolOr) :
    (k₁.choose (s₁ + 1)) ^ (ss.map (· + 1)).prod ≤ C.numGates := by
  sorry

/-- Exponential gate-count lower bound for depth-2 `TreeAut (k₁ :: (ks ++ [k_top]))`-symmetric
`MOD_m`-circuits computing `boolMajority` (without assuming circuit rigidity). -/
theorem depth_two_nested_symmetric_mod_majority_lower
    {m : ℕ} (hm : 2 ≤ m)
    (k₁ s₁ : ℕ) (ks ss : List ℕ) (k_top s_top : ℕ)
    (hlen : ks.length = ss.length)
    (h2s : 2 * (s₁ + 1) ≤ k₁)
    (hper₁ : binomialModPeriod m s₁ ≤ k₁)
    (hper : ∀ p ∈ List.zip ks ss, binomialModPeriod m p.2 ≤ p.1)
    (hper_top : binomialModPeriod m s_top ≤ k_top / 2)
    (C : ModCircuit (TreeLeaf (k₁ :: (ks ++ [k_top]))) m)
    (hdepth : C.depth ≤ 2)
    (hsym : C.IsSymmetric (TreeAut (k₁ :: (ks ++ [k_top]))))
    (hcomp : C.Computes boolMajority) :
    (k₁.choose (s₁ + 1)) ^ ((s_top + 1) * (ss.map (· + 1)).prod) ≤ C.numGates := by
  sorry

end TruthMines.NestedSymmetricModularCircuits
