module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Orthonormal Eigenbasis of a Compact Positive Hilbert-Space Operator

Combines Mathlib's eigenspace orthogonal-complement completeness for compact symmetric operators
(`ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot`) with eigenspace Hilbert bases
to construct a global orthonormal `HilbertBasis` of eigenvectors with real nonnegative eigenvalues
for any compact positive continuous linear operator on a complex Hilbert space
(Reed–Simon, *Methods of Modern Mathematical Physics I: Functional Analysis* (1980), Theorem VI.16).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader

open Set InnerProductSpace
open scoped InnerProductSpace

private theorem eigenspace_eq_ker_clm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) (μ : ℂ) :
    Module.End.eigenspace (T : Module.End ℂ E) μ =
      LinearMap.ker ((T - μ • ContinuousLinearMap.id ℂ E : E →L[ℂ] E) : E →ₗ[ℂ] E) := by
  ext x
  rw [Module.End.mem_eigenspace_iff, LinearMap.mem_ker]
  change T x = μ • x ↔ T x - μ • x = 0
  exact sub_eq_zero.symm

/-- Every compact positive continuous linear operator `T` on a complex Hilbert space `E` admits
an orthonormal `HilbertBasis ι ℂ E` of eigenvectors with real nonnegative eigenvalues `λ j ≥ 0`. -/
theorem exists_hilbertBasis_eigenvectors_of_isCompact_isPositive.{u}
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {T : E →L[ℂ] E} (hT_comp : IsCompactOperator T) (hT_pos : T.IsPositive) :
    ∃ (ι : Type u) (e : HilbertBasis ι ℂ E) (lam : ι → ℝ),
      (∀ j, 0 ≤ lam j) ∧ (∀ j, T (e j) = (lam j : ℂ) • e j) := by
  classical
  let eigSub (μ : ℂ) : Submodule ℂ E := Module.End.eigenspace (T : Module.End ℂ E) μ
  have hclosed : ∀ μ : ℂ, IsClosed (eigSub μ : Set E) := by
    intro μ
    dsimp only [eigSub]
    rw [eigenspace_eq_ker_clm T μ]
    exact (T - μ • ContinuousLinearMap.id ℂ E).isClosed_ker
  have hcomp_sub : ∀ μ : ℂ, CompleteSpace (eigSub μ) :=
    fun μ => (hclosed μ).completeSpace_coe
  choose w b _ using fun μ : ℂ =>
    @exists_hilbertBasis ℂ _ (eigSub μ) _ _ (hcomp_sub μ)
  let ι : Type u := ULift.{0} (Σ μ : ℂ, w μ)
  let v : ι → E := fun j => (b j.down.1 j.down.2 : E)
  have hv_ortho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    rintro ⟨⟨μ₁, x₁⟩⟩ ⟨⟨μ₂, x₂⟩⟩
    by_cases hμ : μ₁ = μ₂
    · subst hμ
      have h1 := (orthonormal_iff_ite.mp (b μ₁).orthonormal) x₁ x₂
      by_cases hx : x₁ = x₂
      · subst hx
        simpa [v] using h1
      · have hne : (⟨⟨μ₁, x₁⟩⟩ : ι) ≠ ⟨⟨μ₁, x₂⟩⟩ := fun h => hx (by simpa using h)
        simp only [hne, ↓reduceIte]
        simpa [v, hx] using h1
    · have hneq : (⟨⟨μ₁, x₁⟩⟩ : ι) ≠ ⟨⟨μ₂, x₂⟩⟩ :=
        fun h => hμ (congrArg (fun q : ι => q.down.1) h)
      simp only [hneq, ↓reduceIte]
      have horth := hT_pos.isSymmetric.orthogonalFamily_eigenspaces.pairwise hμ
        (b μ₁ x₁).2 _ (b μ₂ x₂).2
      exact inner_eq_zero_symm.mp horth
  have hv_bot : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    have hle_z : (⨆ μ : ℂ, eigSub μ) ≤ (Submodule.span ℂ ({z} : Set E))ᗮ := by
      refine iSup_le fun μ y hy => ?_
      let _ : CompleteSpace (eigSub μ) := hcomp_sub μ
      let z_μ : eigSub μ := (eigSub μ).orthogonalProjectionOnto z
      have hz_μ_zero : z_μ = 0 := by
        apply (b μ).repr.injective
        rw [map_zero]
        ext x
        rw [(b μ).repr_apply_apply, lp.coeFn_zero, Pi.zero_apply]
        apply inner_eq_zero_symm.mp
        dsimp only [z_μ]
        rw [(eigSub μ).inner_orthogonalProjectionOnto_eq_of_mem_right (b μ x) z]
        have hmem : v ⟨⟨μ, x⟩⟩ ∈ Submodule.span ℂ (Set.range v) :=
          Submodule.subset_span ⟨⟨⟨μ, x⟩⟩, rfl⟩
        exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hz _ hmem)
      have hzy : ⟪z, y⟫_ℂ = 0 := by
        have hproj : ⟪z_μ, (⟨y, hy⟩ : eigSub μ)⟫_ℂ = ⟪z, y⟫_ℂ :=
          (eigSub μ).inner_orthogonalProjectionOnto_eq_of_mem_right ⟨y, hy⟩ z
        rw [← hproj, hz_μ_zero, inner_zero_left]
      rw [Submodule.mem_orthogonal]
      intro u hu
      rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
      rw [inner_smul_left, hzy, mul_zero]
    have hz_all : z ∈ (⨆ μ : ℂ, eigSub μ)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      have hzw : ⟪z, w⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ _).mp (hle_z hw) z (Submodule.mem_span_singleton_self z)
      exact inner_eq_zero_symm.mp hzw
    have hbot : (⨆ μ : ℂ, eigSub μ)ᗮ = ⊥ :=
      T.orthogonalComplement_iSup_eigenspaces_eq_bot hT_comp hT_pos.isSymmetric
    rw [hbot] at hz_all
    exact hz_all
  let e : HilbertBasis ι ℂ E := HilbertBasis.mkOfOrthogonalEqBot hv_ortho hv_bot
  have he_apply : ∀ j : ι, e j = v j := fun j =>
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hv_ortho hv_bot) j
  have heig_C : ∀ j : ι, T (e j) = j.down.1 • (e j) := by
    rintro ⟨⟨μ, x⟩⟩
    rw [he_apply]
    exact Module.End.mem_eigenspace_iff.mp (b μ x).2
  let lam : ι → ℝ := fun j => j.down.1.re
  refine ⟨ι, e, lam, ?_, ?_⟩
  · intro j
    have hpos_j := ((ContinuousLinearMap.isPositive_iff_complex T).mp hT_pos (e j)).2
    have hnorm : ⟪e j, e j⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 j]
      norm_num
    rw [heig_C j, inner_smul_left, hnorm, mul_one] at hpos_j
    simpa [lam] using hpos_j
  · intro j
    have hreal_j := ((ContinuousLinearMap.isPositive_iff_complex T).mp hT_pos (e j)).1
    have hnorm : ⟪e j, e j⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 j]
      norm_num
    rw [heig_C j, inner_smul_left, hnorm, mul_one] at hreal_j
    have hj_eq : j.down.1 = (lam j : ℂ) := by
      have him0 : j.down.1.im = 0 := by
        have him := congrArg Complex.im hreal_j
        simp at him
        exact him
      apply Complex.ext
      · rfl
      · simpa using him0
    rw [heig_C j, hj_eq]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader
