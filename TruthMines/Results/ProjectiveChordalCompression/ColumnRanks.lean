module

public import TruthMines.Results.ProjectiveChordalCompression.JordanColumns
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! The positive and negative column spaces are orthogonal. At a singular
test parameter they omit at least one further direction, without making any
continuity assertion about the two ranks. -/

@[expose] public section
namespace TruthMines.Results.ProjectiveChordalCompression

open scoped BigOperators InnerProductSpace MatrixOrder CStarAlgebra Matrix
open Submodule

noncomputable def columnSpan {k : ℕ} (A : Square k) : Submodule ℝ (Coord k) :=
  Submodule.span ℝ (Set.range (column A))

theorem mem_columnSpan {k : ℕ} (A : Square k) (j : Fin k) : column A j ∈ columnSpan A :=
  Submodule.subset_span ⟨j,rfl⟩

private theorem span_perp {k : ℕ} (A : Square k) (z : Coord k)
    (h : ∀ i, ⟪column A i,z⟫_ℝ = 0) : columnSpan A ≤ (ℝ ∙ z)ᗮ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (h j)

theorem jordan_support_orthogonal {k : ℕ} (A : Square k) : columnSpan A⁻ ≤ (columnSpan A⁺)ᗮ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  apply ((columnSpan A⁺).mem_orthogonal _).mpr
  intro v hv
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp
    (span_perp A⁺ (column A⁻ j) (fun i => jordan_columns_orthogonal A i j) hv)

theorem jordan_support_disjoint {k : ℕ} (A : Square k) : Disjoint (columnSpan A⁺) (columnSpan A⁻) :=
  Disjoint.mono_right (jordan_support_orthogonal A)
    (disjoint_iff.mpr (columnSpan A⁺).inf_orthogonal_eq_bot)

theorem support_rank_budget {k : ℕ} (A : Square k) :
    Module.finrank ℝ (columnSpan A⁺) + Module.finrank ℝ (columnSpan A⁻) ≤ k := by
  simpa using Submodule.finrank_add_finrank_le_of_disjoint (jordan_support_disjoint A)

private theorem multiply_in_span {k : ℕ} (A : Square k) (z : Fin k → ℝ) :
    WithLp.toLp 2 (A *ᵥ z) ∈ columnSpan A := by
  have he : WithLp.toLp 2 (A *ᵥ z) = ∑ i, z i • column A i := by
    ext i
    simp [column,Matrix.mulVec,dotProduct,mul_comm]
  rw [he]
  exact Submodule.sum_mem _ (fun j _ => (columnSpan A).smul_mem _ (mem_columnSpan A j))

private theorem annihilating_gram {k : ℕ} (A : Square k) (hA : A.IsHermitian)
    (z : Fin k → ℝ) (hz : A *ᵥ z = 0) : ∀ i, ⟪column A i,WithLp.toLp 2 z⟫_ℝ = 0 := by
  intro i
  have he := congrFun hz i
  change (∑ j, z j * A j i) = 0
  change (∑ j, A i j * z j) = 0 at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro j _
  have hh := hA.apply i j
  simpa only [star_trivial, mul_comm] using congrArg (fun t : ℝ => t*z j) hh

theorem singular_support_rank_budget {k : ℕ} (A : Square k) (hs : IsSelfAdjoint A)
    (hd : A.det = 0) :
    Module.finrank ℝ (columnSpan A⁺) + Module.finrank ℝ (columnSpan A⁻) < k := by
  classical
  obtain ⟨z,hz,hAz⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := A)).mpr hd
  let Z : Coord k := WithLp.toLp 2 z
  have he : A⁺ *ᵥ z = A⁻ *ᵥ z := by
    apply sub_eq_zero.mp
    rw [← Matrix.sub_mulVec, CFC.posPart_sub_negPart A hs, hAz]
  have hp := multiply_in_span A⁺ z
  have hn := multiply_in_span A⁻ z
  have hu : WithLp.toLp 2 (A⁺ *ᵥ z) = (0 : Coord k) := by
    apply (Submodule.disjoint_def.mp (jordan_support_disjoint A)) _ hp
    simpa only [he] using hn
  have hzp : A⁺ *ᵥ z = 0 := congrArg WithLp.ofLp hu
  have hzn : A⁻ *ᵥ z = 0 := he ▸ hzp
  have hpo : columnSpan A⁺ ≤ (ℝ ∙ Z)ᗮ := span_perp _ _
    (annihilating_gram _ (Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg A)).isHermitian z hzp)
  have hno : columnSpan A⁻ ≤ (ℝ ∙ Z)ᗮ := span_perp _ _
    (annihilating_gram _ (Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg A)).isHermitian z hzn)
  have hnontop : columnSpan A⁺ ⊔ columnSpan A⁻ ≠ ⊤ := by
    intro h
    have hl := sup_le hpo hno
    rw [h] at hl
    have hh := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hl (Submodule.mem_top : Z ∈ ⊤))
    exact hz (congrArg WithLp.ofLp (inner_self_eq_zero.mp hh))
  have hlt := Submodule.finrank_lt hnontop
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, (jordan_support_disjoint A).eq_bot]
  simpa using hlt

end TruthMines.Results.ProjectiveChordalCompression
