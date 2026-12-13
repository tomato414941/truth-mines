module

public import TruthMines.ZetaMultiplicity.TranslationField
public import TruthMines.ZetaMultiplicity.Primitive
import all TruthMines.ZetaMultiplicity.SplitTorus
import all TruthMines.ZetaMultiplicity.StronglyReal
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Maximal subfield subgroups in characteristic two

The overgroup is determined by its translations. For a finite field
extension of prime degree, the two possible translation fields give
only the two endpoints. This proves maximality without a classification
of subgroups of the projective linear group.
-/

@[expose] public noncomputable section

open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

variable {k F : Type} [Field k] [Fintype k] [CharP k 2]
    [Field F] [Fintype F] [CharP F 2] [Algebra k F]
    {K L : Subgroup SL(2,F)} (hk : subfieldGroup k F ≤ K) (hl : subfieldGroup k F ≤ L)
    (hq : 2 < Fintype.card k) (ht : ∀ t : F, upper 1 t ∈ K → upper 1 t ∈ L)

include hk hl hq ht

private theorem upper_le {g : SL(2,F)} (hg : g ∈ K) (hc : g 1 0 = 0) : g ∈ L := by
  obtain ⟨a, ha⟩ := Odd.upper_of_zero hc
  suffices ∀ b : F, upper a b ∈ K → upper a b ∈ L by
    exact ha.symm ▸ this _ (ha ▸ hg)
  intro b hb
  have he := K.mul_mem (K.mul_mem hb (ground_trans hk 1)) (K.inv_mem hb)
  have hs : upper 1 ((a : F)^2) ∈ K := by
    rw [upper_inv, upper_mul, upper_mul, mul_one, inv_inv, mul_inv_cancel] at he
    have hu : (a : F)*(-b) + (a*algebraMap k F 1 + b*↑(1 : Fˣ)⁻¹)*a = (a : F)^2 := by
      simp only [map_one, inv_one, Units.val_one]
      ring
    rwa [hu] at he
  have hu := (trans_square_iff hk hq).mp hs
  have hid := trans_diag hk hq (a := a) hu
  have hld := trans_diag hl hq (a := a) (ht _ hu)
  have hx : (upper a 0)⁻¹ * upper a b ∈ L := by
    have hh := K.mul_mem (K.inv_mem hid) hb
    rw [upper_inv, upper_mul, inv_mul_cancel] at hh ⊢
    exact ht _ hh
  simpa using L.mul_mem hld hx

theorem overgroup_le : K ≤ L := by
  intro g hg
  by_cases hc : g 1 0 = 0
  · exact upper_le hk hl hq ht hg hc
  let t := g 0 0 / g 1 0
  let v : SL(2,F) := anti 1 * upper 1 t
  have hu : upper 1 t ∈ K := left_ratio hk hq hg hc
  have hv : v ∈ K := K.mul_mem (ground_weyl hk) hu
  have hw : v ∈ L := L.mul_mem (ground_weyl hl) (ht _ hu)
  have he : (v*g).val 1 0 = 0 := by
    change ((anti (1 : Fˣ)).val * (upper 1 t).val * g.val) 1 0 = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simp [anti, upper, t, CharTwo.neg_eq, hc, CharTwo.add_self_eq_zero]
  have hx := upper_le hk hl hq ht (K.mul_mem hv hg) he
  simpa using L.mul_mem (L.inv_mem hw) hx

omit hk hl ht

variable (k F) (hp : (Module.finrank k F).Prime)

omit hq [Fintype k] [CharP k 2] [Fintype F] [CharP F 2] in
include hp in
theorem subfieldGroup_ne_top : subfieldGroup k F ≠ ⊤ := by
  intro he
  apply Nat.prime_one_false
  have hu : (⊥ : IntermediateField k F) = ⊤ := by
    apply top_unique
    intro x _
    have hx : upper 1 x ∈ subfieldGroup k F := by rw [he]; exact Subgroup.mem_top _
    exact mem_subfieldGroup.mp hx 0 1
  rwa [← IntermediateField.bot_eq_top_iff_finrank_eq_one.mp hu]

include hp

theorem subfieldGroup_maximal : IsCoatom (subfieldGroup k F) := by
  refine ⟨subfieldGroup_ne_top k F hp, fun L h => ?_⟩
  let D := translationField h.le hq
  rcases (IntermediateField.isSimpleOrder_of_finrank_prime k F hp).eq_bot_or_eq_top D with he|he
  · exact False.elim (h.not_ge (overgroup_le h.le le_rfl hq (by
      intro t ht
      have hh : t ∈ D := ht
      rw [he] at hh
      obtain ⟨b, rfl⟩ := hh
      exact ground_trans le_rfl b)))
  · apply top_unique
    apply overgroup_le (le_top : subfieldGroup k F ≤ ⊤) h.le hq
    intro t _
    show t ∈ D
    rw [he]
    exact IntermediateField.mem_top

theorem subfieldGroup_not_normal : ¬ (subfieldGroup k F).Normal := by
  intro h
  apply subfieldGroup_ne_top k F hp
  apply top_unique
  apply overgroup_le (le_top : subfieldGroup k F ≤ ⊤) le_rfl hq
  intro t _
  by_cases ht : t = 0
  · simp [ht,upper_one]
  have hn : upper 1 t ≠ 1 := fun he => ht (upper_inj (he.trans upper_one.symm)).2
  obtain ⟨g, hg⟩ := isConj_iff.mp (single hn ((involution_iff _).mpr rfl))
  rw [← hg]
  apply h.conj_mem
  simpa using ground_trans (le_refl (subfieldGroup k F)) 1

theorem subfield_primitive {M : Type} [Field M] [NumberField M]
    (ρ : SL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ) :
    subfield ρ ⊤ ⋖ subfield ρ (subfieldGroup k F) ∧
    (letI := (IntermediateField.inclusion (base_le ρ (subfieldGroup k F))).toAlgebra
     ¬ Normal (subfield ρ ⊤) (subfield ρ (subfieldGroup k F))) :=
  ⟨primitive_of_maximal ρ hρ (subfieldGroup_maximal k F hq hp),
    not_normal_of_action ρ hρ (subfieldGroup_not_normal k F hq hp)⟩

end TruthMines.ZetaMultiplicity.Split
