module

public import TruthMines.ZetaMultiplicity.SubfieldGroups
import all TruthMines.ZetaMultiplicity.SplitTorus
import Mathlib.Tactic.FieldSimp

/-!
# The field of translation parameters

Applying the ratio lemma to a lower translation gives inversion.
The Weyl element and translations by b and its inverse then give
the diagonal with first entry b. Diagonal conjugation acts on
translations by the square of that entry. Squaring is surjective on
the finite set of parameters, giving closure under multiplication.
-/

@[expose] public noncomputable section

open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

variable {k F : Type} [Field k] [Fintype k] [CharP k 2]
    [Field F] [Fintype F] [CharP F 2] [Algebra k F]
    {K : Subgroup SL(2,F)} (hk : subfieldGroup k F ≤ K) (hq : 2 < Fintype.card k)

include hk hq

theorem trans_inv {b : F} (hb : upper 1 b ∈ K) : upper 1 b⁻¹ ∈ K := by
  by_cases hn : b = 0
  · simp [hn,upper_one]
  let g := anti 1 * upper 1 b * anti 1
  have hg : g ∈ K := K.mul_mem (K.mul_mem (ground_weyl hk) hb) (ground_weyl hk)
  have he : g.val = !![1, 0; b, 1] := by
    change (anti (1 : Fˣ)).val * (upper 1 b).val * (anti 1).val = _
    simp [anti, upper, CharTwo.neg_eq]
  have hc : g 1 0 ≠ 0 := by rw [he]; exact hn
  have hu := left_ratio hk hq hg hc
  rw [he] at hu
  simpa using hu

theorem trans_diag {a : Fˣ} (ha : upper 1 (a : F) ∈ K) : upper a 0 ∈ K := by
  have hw := ground_weyl hk
  have he : upper 1 (a : F) * anti 1 * upper 1 (a : F)⁻¹ * anti 1 * upper 1 (a : F) *
      anti 1 = upper a 0 := by
    apply Subtype.ext
    simp only [SpecialLinearGroup.coe_mul]
    simp [upper,anti,CharTwo.neg_eq,CharTwo.add_self_eq_zero]
  rw [← he]
  exact K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem ha hw)
    (trans_inv hk hq ha)) hw) ha) hw

theorem trans_square_mul {a b : F} (ha : upper 1 a ∈ K) (hb : upper 1 b ∈ K) :
    upper 1 (a^2 * b) ∈ K := by
  by_cases hn : a = 0
  · simp [hn,upper_one]
  exact trans_scale (trans_diag hk hq (a := Units.mk0 a hn) ha) hb

theorem trans_square_iff {a : F} : upper 1 (a^2) ∈ K ↔ upper 1 a ∈ K := by
  have hs {x : F} (h : upper 1 x ∈ K) : upper 1 (x^2) ∈ K := by
    simpa using trans_square_mul hk hq h (ground_trans hk 1)
  let A := {x : F // upper 1 x ∈ K}
  let f : A → A := fun x => ⟨x.val^2, hs x.property⟩
  have hi {x y : F} (he : x^2 = y^2) : x = y :=
    (eq_or_eq_neg_of_sq_eq_sq x y he).elim id (fun e => e.trans (CharTwo.neg_eq _))
  have hj : Function.Injective f := fun _ _ he => Subtype.ext (hi (congrArg Subtype.val he))
  refine ⟨fun h => ?_, hs⟩
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hj ⟨a^2,h⟩
  have he : x.val = a := hi (congrArg Subtype.val hx)
  exact he ▸ x.property

theorem trans_mul {a b : F} (ha : upper 1 a ∈ K) (hb : upper 1 b ∈ K) :
    upper 1 (a * b) ∈ K := by
  rw [← trans_square_iff hk hq, mul_pow]
  exact trans_square_mul hk hq ha ((trans_square_iff hk hq).mpr hb)

/-- Translation parameters in an overgroup of the ground field subgroup. -/
def translationField (hk : subfieldGroup k F ≤ K) (hq : 2 < Fintype.card k) : IntermediateField k F :=
  Subfield.toIntermediateField
    { carrier := {x | upper 1 x ∈ K}
      zero_mem' := by change upper (1 : Fˣ) 0 ∈ K; simp [upper_one]
      one_mem' := by change upper (1 : Fˣ) 1 ∈ K; simpa using ground_trans hk 1
      add_mem' := by
        intro a b ha hb
        change upper 1 (a+b) ∈ K
        simpa [upper_mul, add_comm] using K.mul_mem (show upper 1 a ∈ K from ha)
          (show upper 1 b ∈ K from hb)
      neg_mem' := by intro x h; rw [CharTwo.neg_eq]; exact h
      mul_mem' := fun ha hb => trans_mul hk hq ha hb
      inv_mem' := fun _ hb => trans_inv hk hq hb }
    (fun x => ground_trans hk x)

theorem mem_translationField {x : F} : x ∈ translationField hk hq ↔ upper 1 x ∈ K := Iff.rfl

end TruthMines.ZetaMultiplicity.Split
