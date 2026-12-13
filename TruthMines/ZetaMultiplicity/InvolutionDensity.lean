module

public import TruthMines.ZetaMultiplicity.InvolutionOrders
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Counting zeros by the rigidity threshold

The only orders below the threshold come from the base field.
This reduces the cost in the proportion bound from the reciprocal
order of a Frobenius kernel to the reciprocal order of the whole group.
-/

@[expose] public noncomputable section

open Filter

namespace TruthMines.ZetaMultiplicity

variable {G M : Type} [Group G] [Finite G] [Field M] [NumberField M]
    {U C : Subgroup G} (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

omit [Finite G] in
theorem subfield_bot_order : zetaOrder (subfield ρ ⊥) = zetaOrder M := by
  apply zetaOrder_congr
  rw [subfield, Subgroup.map_bot, IntermediateField.fixedField_bot]
  exact (IntermediateField.topEquiv : (⊤ : IntermediateField ℚ M) ≃ₐ[ℚ] M).toRingEquiv

omit [Finite G] in
theorem subfield_bot_multiplicity : multiplicity (subfield ρ ⊥) = multiplicity M := by
  unfold multiplicity
  rw [subfield_bot_order]

namespace Involutions

variable (h : Involutions U) (hc : FrobeniusPair C U)

include h hρ hc

theorem rigid {s : ℂ} (hm : multiplicity M s < Nat.card C) (H : Subgroup G) :
    multiplicity (subfield ρ H) s = multiplicity M s := by
  rw [← subfield_bot_multiplicity ρ] at hm ⊢
  exact h.low_order ρ hρ hc hm H

theorem density :
    1 - 1 / (Nat.card G : ℝ) ≤ liminf (proportion M (Nat.card C)) atTop := by
  have hm := (HasMass.zeta M).sub (HasMass.fixedField ρ hρ ⊤)
  have hh := hm.bound M (n := Nat.card C) (k := 1) Nat.one_pos (by
    intro z
    rw [large, Nat.cast_one, one_mul]
    split
    · exact sub_le_self _ (multiplicity_nonneg _ _)
    · rw [h.rigid ρ hρ hc (by omega), sub_self])
  rw [Subgroup.card_top, Nat.cast_one, one_mul] at hh
  have hp : (0 : ℝ) < Module.finrank ℚ M := by exact_mod_cast Module.finrank_pos
  have hg : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  refine le_trans (le_of_eq ?_) hh
  field_simp

theorem fixed_density (H : Subgroup G) {n : ℕ} (hn : n ≤ Nat.card C) :
    1 - Nat.card H * ((n : ℝ) * (Nat.card G - 1) + Nat.card C) /
      ((Nat.card C : ℝ) * Nat.card G) ≤ liminf (proportion (subfield ρ H) (n+1)) atTop := by
  have hm := (((HasMass.fixedField ρ hρ H).mul (Nat.card C)).sub ((HasMass.zeta M).mul n)).sub
    ((HasMass.fixedField ρ hρ ⊤).mul (Nat.card C-n))
  have hh := hm.bound (subfield ρ H) Nat.card_pos (n := n+1) (by
    intro z
    have hl := fixed_le_top ρ hρ H z
    rw [subfield_bot_multiplicity] at hl
    have ha := multiplicity_nonneg (subfield ρ ⊤) z
    have h₁ := mul_nonneg (Int.natCast_nonneg (Nat.card C-n)) ha
    by_cases hlt : multiplicity M z < Nat.card C
    · apply small_order_bound hn hl (multiplicity_nonneg M z) ha
      rw [h.rigid ρ hρ hc hlt, sub_self]
      exact dvd_zero _
    rw [large]
    split
    · have h₂ := mul_nonneg (Int.natCast_nonneg n) (multiplicity_nonneg M z)
      omega
    · have he : multiplicity (subfield ρ H) z ≤ n := by omega
      have h₂ := mul_le_mul_of_nonneg_left he (Int.natCast_nonneg (Nat.card C))
      have h₃ := mul_le_mul_of_nonneg_left (le_of_not_gt hlt) (Int.natCast_nonneg n)
      rw [mul_zero]
      linear_combination h₂ + h₃ + h₁)
  have hg : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have ht : (0 : ℝ) < Nat.card C := by exact_mod_cast Nat.card_pos
  have hH : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  have he : (Module.finrank ℚ (subfield ρ H) : ℝ) = Module.finrank ℚ M / (Nat.card H : ℝ) := by
    rw [eq_div_iff hH.ne', mul_comm, ← Nat.cast_mul, subfield_degree ρ hρ]
  have hp : (0 : ℝ) < Module.finrank ℚ M := by exact_mod_cast Module.finrank_pos
  rw [he, Subgroup.card_top, Nat.cast_sub hn] at hh
  refine le_trans (le_of_eq ?_) hh
  field_simp
  ring

end Involutions

end TruthMines.ZetaMultiplicity
