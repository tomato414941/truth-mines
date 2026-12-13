module

public import TruthMines.ZetaMultiplicity.InvolutionDensity
public import TruthMines.ZetaMultiplicity.StronglyReal
public import TruthMines.ZetaMultiplicity.ProjectiveDensity

/-!
# Rigidity and the first multiplicity threshold in SL₂

At a zero of order below q−1 in the Galois field, every intermediate
field has that very same order. Only the base field can contribute
such zeros, reducing the possible loss in density to 1/|SL₂|.
-/

@[expose] public noncomputable section

open Filter
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

theorem FrobeniusPair.of_map {G Γ : Type} [Group G] [Group Γ] {C U : Subgroup G}
    {f : G →* Γ} (h : FrobeniusPair (C.map f) (U.map f)) (hi : Function.Injective f) :
    FrobeniusPair C U := by
  constructor
  · intro c hc
    apply Subgroup.mem_normalizer_iff.mpr
    intro u
    rw [← Subgroup.mem_map_iff_mem hi, ← Subgroup.mem_map_iff_mem hi (x := c*u*c⁻¹),
      map_mul, map_mul, map_inv]
    exact Subgroup.mem_normalizer_iff.mp
      (h.normalizes ((Subgroup.mem_map_iff_mem hi).mpr hc)) _
  · intro c u hc hn hu he
    apply hi
    rw [map_one]
    exact h.free ((Subgroup.mem_map_iff_mem hi).mpr hc)
      (fun he => hn (hi (he.trans (map_one f).symm))) ((Subgroup.mem_map_iff_mem hi).mpr hu)
      (by rw [← map_mul, ← map_mul, he])

namespace Split

variable {F M : Type} [Field F] [CharP F 2] [Fintype F] [Field M] [NumberField M]
    (ρ : SL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

omit [Fintype F] in
theorem frobenius : FrobeniusPair (torus F) (Odd.translations F) :=
  (Odd.affine_pair (le_refl (Odd.T F))).of_map Odd.proj_injective

include hρ

theorem rigid {s : ℂ} (hm : multiplicity M s < (Fintype.card F : ℤ) - 1) (H : Subgroup SL(2,F)) :
    multiplicity (subfield ρ H) s = multiplicity M s := by
  apply involutions.rigid ρ hρ frobenius _ H
  rw [card_torus]
  rw [card_field] at hm
  omega

theorem first_density :
    1 - 1 / (Nat.card SL(2,F) : ℝ) ≤ liminf (proportion M (Fintype.card F-1)) atTop := by
  simpa only [card_torus, Fintype.card_units] using involutions.density ρ hρ frobenius

end Split

end TruthMines.ZetaMultiplicity
