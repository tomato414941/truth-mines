module

public import TruthMines.ZetaMultiplicity.TranslationDegree
public import TruthMines.ZetaMultiplicity.EvenCriterion
public import TruthMines.ZetaMultiplicity.Permutation
import all TruthMines.ZetaMultiplicity.EvenConstituent
import Mathlib.Tactic.LinearCombination

/-!
# The irreducible degree bound for SL₂(q) in characteristic two

The split dihedral coset representation is multiplicity-free. Twice its
multiplicity is the sum of the translation and Borel multiplicities.
This bounds the translation invariants by two dimensions.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)]

theorem dihedral_mult (i : Irr ℂ SL(2,F)) : (cosetRep (dihedral F)).mult i ≤ 1 := by
  by_contra! h
  have he := (repeated_iff (H := dihedral F)).mp ⟨i,h⟩
  have hf := card_field F
  have hp := Fintype.card_pos (α := Fˣ)
  rcases he with he | ⟨e,hu,hb⟩
  · rw [card_dihedral] at he
    omega
  have hd := Subgroup.card_dvd_of_le hu
  have hl := Subgroup.card_lt_of_lt hb
  rw [Subgroup.card_map_of_injective e.injective,card_dihedral,Odd.card_translations] at hd
  rw [Subgroup.card_map_of_injective e.injective,card_dihedral,card_borel] at hl
  have hq : 2 < Fintype.card F := by
    rw [mul_comm] at hl
    exact Nat.lt_of_mul_lt_mul_left hl
  have hh : Fintype.card F ∣ 2 := by
    have hh := Nat.dvd_sub (dvd_mul_left (Fintype.card F) 2) hd
    rwa [show 2 * Fintype.card F - 2*Fintype.card Fˣ = 2 by omega] at hh
  exact hq.not_ge (Nat.le_of_dvd (by decide) hh)

theorem twice_dihedral (i : Irr ℂ SL(2,F)) :
    2 * (cosetRep (dihedral F)).mult i =
      (cosetRep (Odd.translations F)).mult i + (cosetRep (borel F)).mult i := by
  have hm := mult_identity ⊥ (borel F) (dihedral F) (torus F)
    1 (Fintype.card F) 2 (Fintype.card Fˣ) (fun g => by
      simpa only [one_mul] using fixed_relation g) i
  have ht : torus F ≤ borel F := by rintro _ ⟨a,rfl⟩; exact ⟨a,0,rfl⟩
  have hu : Odd.translations F ≤ borel F := by rintro _ ⟨a,rfl⟩; exact ⟨1,a,rfl⟩
  have he := sup_translations hu le_rfl
  rw [inf_eq_right.mpr ht] at he
  have hf := mult_identity (torus F) (Odd.translations F) ⊥ (torus F ⊔ Odd.translations F)
    (Nat.card (torus F)) 1 1 (Nat.card (torus F)) (fun g => by
      simpa only [one_mul] using frobenius.relation g) i
  rw [he,card_torus] at hf
  rw [card_field F,add_mul] at hm
  omega

theorem translation_mult (i : Irr ℂ SL(2,F)) :
    (cosetRep (Odd.translations F)).mult i ≤ 2 := by
  have := dihedral_mult i
  have := twice_dihedral i
  omega

theorem degree_le (i : Irr ℂ SL(2,F)) : i.rep.dim ≤ Fintype.card F + 1 := by
  rw [card_field]
  have := translation_mult i
  have := translation_degree i
  omega

theorem degree_model (i : Irr ℂ SL(2,F)) :
    (cosetRep (⊤ : Subgroup SL(2,F))).mult i = i.rep.dim ∨
    i.rep.dim = Fintype.card Fˣ + (cosetRep (Odd.translations F)).mult i := by
  by_cases he : (cosetRep (Odd.translations F)).mult i = (cosetRep (⊥ : Subgroup SL(2,F))).mult i
  · exact Or.inl ((top_mult i he).trans (regular_mult i))
  have hl := coset_antitone (show ⊥ ≤ Odd.translations F from bot_le) i
  have hd := Int.le_of_dvd (sub_pos.mpr (Int.ofNat_lt.mpr (lt_of_le_of_ne hl he)))
    (frobenius.divides_mult i)
  rw [card_torus, regular_mult] at hd
  have := translation_degree i
  right
  omega

end TruthMines.ZetaMultiplicity.Split
