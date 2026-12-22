import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Eigenfunctions from a bound on trial spaces

Let `A` be a bounded self-adjoint operator such that every finite-dimensional space on which
its quadratic form is positive has dimension at most `k`. Then the positive part of `A` has rank
at most `k`. It supplies finitely many eigenvectors with positive eigenvalues, and the form is
nonpositive on their orthogonal complement. No compactness of `A` is used.
-/

open Module
open scoped InnerProductSpace

namespace TruthMines.NeumannUniversal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private lemma positive_kernel {p : V →L[ℂ] V} (hp : 0 ≤ p) {v : V}
    (hv : (⟪p v, v⟫_ℂ).re = 0) : p v = 0 := by
  have hs := CFC.sqrt_mul_sqrt_self p hp
  have hsa : IsSelfAdjoint (CFC.sqrt p) := (CFC.sqrt_nonneg p).isSelfAdjoint
  have hsym := hsa.isSymmetric
  have happ : ∀ w, p w = CFC.sqrt p (CFC.sqrt p w) := fun w => by
    conv_lhs => rw [← hs]
    rfl
  have h0 : CFC.sqrt p v = 0 := by
    have h1 : ⟪p v, v⟫_ℂ = ⟪CFC.sqrt p v, CFC.sqrt p v⟫_ℂ := by
      rw [happ]; exact hsym _ _
    rw [h1, inner_self_eq_norm_sq_to_K] at hv
    have h2 : ‖CFC.sqrt p v‖ ^ 2 = 0 := by exact_mod_cast hv
    simpa using h2
  rw [happ, h0, map_zero]

/-- The finite spectral decomposition above a level, from a dimension bound on trial spaces. -/
theorem exists_eigenfamily {A : V →L[ℂ] V} (hA : IsSelfAdjoint A) {k : ℕ}
    (hk : ∀ S : Submodule ℂ V, FiniteDimensional ℂ S →
      (∀ v ∈ S, v ≠ 0 → 0 < (⟪A v, v⟫_ℂ).re) → finrank ℂ S ≤ k) :
    ∃ N : ℕ, N ≤ k ∧ ∃ (ψ : Fin N → V) (τ : Fin N → ℝ),
      Orthonormal ℂ ψ ∧ (∀ j, 0 < τ j) ∧ (∀ j, A (ψ j) = (τ j : ℂ) • ψ j) ∧
      ∀ w, (∀ j, ⟪ψ j, w⟫_ℂ = 0) → (⟪A w, w⟫_ℂ).re ≤ 0 := by
  classical
  set p : V →L[ℂ] V := A⁺ with hpdef
  set m : V →L[ℂ] V := A⁻ with hmdef
  have hp : 0 ≤ p := CFC.posPart_nonneg A
  have hm : 0 ≤ m := CFC.negPart_nonneg A
  have hsub : p - m = A := CFC.posPart_sub_negPart A hA
  have hmp : m * p = 0 := CFC.negPart_mul_posPart A
  have hpsym := hp.isSelfAdjoint.isSymmetric
  have hAp : ∀ w, A (p w) = p (p w) := fun w => by
    have h : m (p w) = 0 := by simpa using congrArg (fun T : V →L[ℂ] V => T w) hmp
    rw [← hsub]; simp [h]
  let R : Submodule ℂ V := LinearMap.range (p : V →ₗ[ℂ] V)
  have hpos : ∀ v ∈ R, v ≠ 0 → 0 < (⟪A v, v⟫_ℂ).re := by
    rintro _ ⟨w, rfl⟩ hne
    change 0 < (⟪A (p w), p w⟫_ℂ).re
    change p w ≠ 0 at hne
    rw [hAp]
    have hnn : 0 ≤ (⟪p (p w), p w⟫_ℂ).re :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hp).re_inner_nonneg_left _
    refine lt_of_le_of_ne hnn fun h => hne ?_
    have h0 := positive_kernel hp h.symm
    have h1 : ⟪p w, p w⟫_ℂ = 0 := by
      have := hpsym w (p w)
      change ⟪p w, p w⟫_ℂ = ⟪w, p (p w)⟫_ℂ at this
      rw [this, h0, inner_zero_right]
    exact inner_self_eq_zero.mp h1
  have hrank : Module.rank ℂ R ≤ k := by
    refine _root_.rank_le fun s hs => ?_
    have hs' : LinearIndependent ℂ (fun i : s => ((i : R) : V)) :=
      hs.map' R.subtype (Submodule.ker_subtype R)
    have hfin := finrank_span_eq_card hs'
    have hle := hk (Submodule.span ℂ (Set.range fun i : s => ((i : R) : V)))
      (FiniteDimensional.span_of_finite ℂ (Set.finite_range _))
      (fun v hv => hpos v ((Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact i.1.2)) hv))
    rw [hfin] at hle
    simpa using hle
  have hfd : FiniteDimensional ℂ R :=
    Module.rank_lt_aleph0_iff.mp (hrank.trans_lt (Cardinal.natCast_lt_aleph0))
  have hinv : ∀ v ∈ R, (A : V →ₗ[ℂ] V) v ∈ R := by
    rintro _ ⟨w, rfl⟩
    exact ⟨p w, (hAp w).symm⟩
  let T : R →ₗ[ℂ] R := (A : V →ₗ[ℂ] V).restrict hinv
  have hT : T.IsSymmetric := hA.isSymmetric.restrict_invariant hinv
  let b := hT.eigenvectorBasis (rfl : finrank ℂ R = finrank ℂ R)
  let τ := hT.eigenvalues (rfl : finrank ℂ R = finrank ℂ R)
  have hon : Orthonormal ℂ (fun j => ((b j : R) : V)) :=
    b.orthonormal.comp_linearIsometry R.subtypeₗᵢ
  have heig : ∀ j, A (b j : V) = (τ j : ℂ) • (b j : V) := fun j => by
    exact congrArg (Subtype.val) (hT.apply_eigenvectorBasis rfl j)
  refine ⟨finrank ℂ R, by exact_mod_cast (finrank_eq_rank ℂ R).le.trans hrank,
    fun j => (b j : V), τ, hon, fun j => ?_, heig, fun w hw => ?_⟩
  · have h := hpos (b j : V) (b j).2 (hon.ne_zero j)
    rw [heig j, inner_smul_left, inner_self_eq_norm_sq_to_K, hon.1 j] at h
    simpa using h
  · have horth : ∀ r ∈ R, ⟪r, w⟫_ℂ = 0 := fun r hr => by
      have hx := b.sum_repr ⟨r, hr⟩
      have hx' : r = ∑ j, (b.repr ⟨r, hr⟩ j) • ((b j : R) : V) := by
        have := congrArg (Subtype.val) hx
        simpa using this.symm
      rw [hx', sum_inner]
      exact Finset.sum_eq_zero fun j _ => by rw [inner_smul_left, hw j, mul_zero]
    have hpw : p w = 0 := by
      have h1 : ⟪p w, p w⟫_ℂ = 0 := by
        have h := hpsym (p w) w
        change ⟪p (p w), w⟫_ℂ = ⟪p w, p w⟫_ℂ at h
        rw [← h]; exact horth _ ⟨p w, rfl⟩
      exact inner_self_eq_zero.mp h1
    have hAw : A w = -(m w) := by rw [← hsub]; simp [hpw]
    rw [hAw, inner_neg_left, Complex.neg_re, neg_nonpos]
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hm).re_inner_nonneg_left _

end TruthMines.NeumannUniversal
