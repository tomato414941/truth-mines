module

public import TruthMines.Results.ProjectiveChordalCompression.ProjectorMoments
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Tactic

/-! Continuous orthogonal column ensembles from the positive and negative parts
of a real symmetric matrix. No eigenvector is chosen as the matrix varies. -/

@[expose] public section
namespace TruthMines.Results.ProjectiveChordalCompression

open scoped BigOperators InnerProductSpace MatrixOrder CStarAlgebra Matrix.Norms.L2Operator
open Matrix

abbrev Square (k : ℕ) := Matrix (Fin k) (Fin k) ℝ

noncomputable def column {k : ℕ} (A : Square k) (j : Fin k) : Coord k :=
  WithLp.toLp 2 (fun i => A i j)

theorem column_continuous {k : ℕ} (j : Fin k) : Continuous (fun A : Square k => column A j) := by
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi (fun i => (continuous_apply j).comp (continuous_apply i))

theorem positivePart_continuous {k : ℕ} [NeZero k] {X : Type*} [TopologicalSpace X]
    {A : X → Square k} (hA : Continuous A) (hs : ∀ x, IsSelfAdjoint (A x)) :
    Continuous (fun x => (A x)⁺) := by
  change Continuous (fun x => cfcₙ (·⁺ : ℝ → ℝ) (A x))
  exact hA.cfcₙ_of_mem_nhdsSet (·⁺ : ℝ → ℝ) (s := Set.univ) Filter.univ_mem hs
    continuous_posPart.continuousOn (by simp)

theorem jordan_columns_orthogonal {k : ℕ} (A : Square k) (i j : Fin k) :
    ⟪column A⁺ i, column A⁻ j⟫_ℝ = 0 := by
  have hm := congrFun (congrFun (CFC.posPart_mul_negPart A) i) j
  change (A⁺ * A⁻) i j = 0 at hm
  have hs : A⁺.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg A)).isHermitian
  change ∑ x, _ = _
  convert hm using 1
  simp only [Matrix.mul_apply,RCLike.inner_apply,conj_trivial,column,
    WithLp.ofLp_toLp]
  apply Finset.sum_congr rfl
  intro t _
  have he := hs.apply i t
  simp only [star_trivial] at he
  rw [mul_comm]
  congr 1

end TruthMines.Results.ProjectiveChordalCompression
