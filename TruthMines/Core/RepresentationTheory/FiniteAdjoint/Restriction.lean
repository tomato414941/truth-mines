module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousCorestriction
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.DiscreteGroupCohomology

/-! # Prime-to-characteristic restriction on genuine finite group cohomology -/

@[expose] public noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.RepresentationTheory.FiniteAdjoint

open CategoryTheory groupCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open scoped Classical

universe u

/-- The finite discrete restriction map is injective when the subgroup
index is invertible. This is the specialization of the existing native
corestriction identity via the all-degree ordinary comparison. -/
theorem ordinaryRestriction_eq_zero_of_primeToIndex
    {k G : Type u} [Field k] [Group G] [Finite G]
    (U : Subgroup G) (A : Rep k G) (n : ℕ)
    (hi : (U.index : k) ≠ 0)
    (x : groupCohomology A n)
    (hx : groupCohomology.map U.subtype (𝟙 (Rep.res U.subtype A)) n x = 0) :
    x = 0 := by
  letI : TopologicalSpace G := ⊥
  letI : DiscreteTopology G := ⟨rfl⟩
  letI : IsTopologicalGroup G := inferInstance
  letI : CompactSpace G := Finite.compactSpace
  letI : LocallyCompactSpace G := inferInstance
  letI : TopologicalSpace k := ⊥
  letI : DiscreteTopology k := ⟨rfl⟩
  letI : IsTopologicalRing k := inferInstance
  let S : OpenSubgroup G := ⟨U, isOpen_discrete _⟩
  let E : (continuousCohomology n (discreteTopRep A) : Type u) ≃ₗ[k]
      groupCohomology A n := discreteContinuousCohomologyEquiv (discreteTopRep A) n
  let E' : (continuousCohomology n (discreteTopRep (openSubgroupRestricted S A)) : Type u) ≃ₗ[k]
      groupCohomology (Rep.res U.subtype A) n :=
    discreteContinuousCohomologyEquiv (discreteTopRep (openSubgroupRestricted S A)) n
  let y := E.symm x
  let φ : U →ₜ* G := ⟨U.subtype, continuous_subtype_val⟩
  have hnat : E' (nativeOpenSubgroupRestriction S A n y) =
      groupCohomology.map U.subtype (𝟙 (Rep.res U.subtype A)) n (E y) :=
    discreteContinuousCohomologyEquiv_natural φ
      (discreteTopHom (𝟙 (Rep.res U.subtype A))) n y
  have hres : nativeOpenSubgroupRestriction S A n y = 0 := by
    apply E'.injective
    rw [hnat, E.apply_symm_apply, hx, map_zero]
  have hc := continuousCorestriction_restriction S A n y
  rw [hres,map_zero] at hc
  have hs : (U.index : k) • y = 0 := by
    simpa only [Nat.cast_smul_eq_nsmul] using hc.symm
  have hy : y = 0 := (smul_eq_zero.mp hs).resolve_left hi
  exact E.symm.injective (by rw [map_zero]; exact hy)

end TruthMines.Core.RepresentationTheory.FiniteAdjoint
