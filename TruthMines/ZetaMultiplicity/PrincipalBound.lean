module

public import TruthMines.ZetaMultiplicity.BorelCharacters
import all TruthMines.ZetaMultiplicity.SplitTorus
import Mathlib.Tactic.LinearCombination

/-!
# An inequality for the principal series

All linear-character coefficients are nonnegative. Keeping just the
nontrivial twists of the Borel in the regular-character identity gives
a bound that is compatible with taking products of groups.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence
open Finset
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

open Heilbronn

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    (v : SL(2,F) → qbar) (h : ∀ ⦃x y⦄, IsConj x y → v x = v y)

include h

theorem regular_expansion :
    2 * v 1 = ((Fintype.card F : qbar) + 1) * (∑ χ ∈ univ.erase 1, principal v χ) +
      2 * principal v 1 + (2 * Fintype.card Fˣ : qbar) *
        coeff (v ∘ (dihedral F).subtype) (reflection F) := by
  have ha := principal_total v
  rw [← add_sum_erase _ _ (mem_univ 1), unipotent_sum v (fun a => h a)] at ha
  have hb : (Fintype.card Fˣ : qbar) * Fintype.card F * principal v 1 =
      ∑ g : borel F, v g := by
    rw [← Nat.cast_mul, ← card_borel, principal, map_one, coeff,
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
    simp
  have hc := class_sum v (fun a => h a)
  rw [← hb, ← Equiv.sum_comp dihedralEquiv, ← Equiv.sum_comp torusEquiv,
    Fintype.sum_sum_type] at hc
  change _ + _ = (∑ a : Fˣ, v (upper a 0)) + (∑ a : Fˣ, v (anti a)) +
    _ * (∑ a : Fˣ, v (upper a 0)) at hc
  rw [reflection_sum]
  have hq : (Fintype.card F : qbar) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ hq
  rw [card_field F] at ha hc ⊢
  push_cast at ha hc ⊢
  linear_combination -(Fintype.card Fˣ + 2 : qbar) * ha + hc

theorem principal_bound (hv : Positive v) {m : ℤ} (hm : v 1 = (m : qbar)) :
    ((Fintype.card F : ℤ) + 1) * (∑ χ ∈ univ.erase 1,
      Heilbronn.weight (v ∘ (borel F).subtype) (lift F χ)) ≤ 2*m := by
  obtain ⟨n, hn⟩ := hv _ (dihedral F).subtype_injective (reflection F)
  obtain ⟨a, ha⟩ := hv _ (borel F).subtype_injective ((Units.coeHom qbar).comp (lift F 1))
  have he : 2*m = ((Fintype.card F : ℤ)+1) * (∑ χ ∈ univ.erase 1,
      Heilbronn.weight (v ∘ (borel F).subtype) (lift F χ)) + 2*a + (2 * Fintype.card Fˣ : ℤ) * n := by
    apply Int.cast_injective (α := qbar)
    push_cast
    rw [← hm, regular_expansion v h, hn, ← ha]
    simp only [principal, weight_cast hv (borel F).subtype_injective]
  rw [he]
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

end TruthMines.ZetaMultiplicity.Split
