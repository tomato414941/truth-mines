module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Finset.Sum

/-! # The rank budget for real bilinear tests after identity stabilization -/

@[expose] public section

namespace TruthMines.CompoundBilinearConvexity

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entry of the direct sum of all squared-modulus compound matrices.
A row/column bijection merely chooses compatible enumerations of equally
sized subsets. Different choices change a determinant by a sign only. -/
noncomputable def compoundEntry (U : Matrix ι ι ℂ) (I J : Finset ι) : ℝ :=
  if h : I.card = J.card then
    let e : ↥I ≃ ↥J := Fintype.equivOfCardEq (by simpa using h)
    Complex.normSq ((U.submatrix (fun i : I => (i : ι)) (fun i : I => ((e i : J) : ι))).det)
  else 0

noncomputable def compoundPair (U : Matrix ι ι ℂ) (x y : Finset ι → ℝ) : ℝ :=
  ∑ I, ∑ J, x I * compoundEntry U I J * y J

noncomputable def permutationPair (p : Equiv.Perm ι) (x y : Finset ι → ℝ) : ℝ :=
  ∑ I, x I * y (I.map p.toEmbedding)

/-- Support-function formulation: quantifying all real left vectors also
tests the lower endpoint, by negation. -/
def RealBilinearSupport (U : Matrix ι ι ℂ) : Prop :=
  ∀ x y : Finset ι → ℝ, ∃ p : Equiv.Perm ι, compoundPair U x y ≤ permutationPair p x y

/-- Each subset of the added labels indexes one real outer product. Terms
at different old degrees are independently selectable since the two kernels
vanish between unequal degrees. -/
def RankBudgetSupport (r : ℕ) (U : Matrix ι ι ℂ) : Prop :=
  ∀ x y : Finset (Fin r) → Finset ι → ℝ, ∃ p : Equiv.Perm ι,
    ∑ S, compoundPair U (x S) (y S) ≤ ∑ S, permutationPair p (x S) (y S)

/-- Exact unrestricted target; no prior-art theorem or lifting assumption
is placed in the hypotheses. -/
def RealStabilizationRankBudget : Prop :=
  ∀ (n r : ℕ) (U : Matrix (Fin n) (Fin n) ℂ),
    Uᴴ * U = 1 → U * Uᴴ = 1 →
      (RealBilinearSupport (Matrix.fromBlocks U 0 0 (1 : Matrix (Fin r) (Fin r) ℂ)) ↔
        RankBudgetSupport r U)

end TruthMines.CompoundBilinearConvexity
