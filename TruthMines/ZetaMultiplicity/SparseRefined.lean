module

public import TruthMines.ZetaMultiplicity.ProjectiveDensity
public import TruthMines.ZetaMultiplicity.RefinedOrders
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Doubling the threshold for arbitrary stabilizers

Here the quadratic term is added to the regular order. This retains
the doubled divisibility while preserving the upper bound for the
order downstairs in every fixed field.
-/

@[expose] public noncomputable section

open Filter
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

private theorem leading {q h m n c t : ℝ} (hh : 0 < h) (hm : 0 < m)
    (hc : 0 < c) (h₂ : 2*c = t) (ht : 2*t+1 = q) :
    (2*t*(m/h) - n*(m-t*(m/(t*q) - m/(c*q))) - (2*t-n)*(m/q))/(2*t*(m/h)) =
      1-h*(n/(q-1)+1/q) := by
  rw [← ht, add_sub_cancel_right, ← h₂]
  field_simp
  ring

private theorem doubled {m t a x y : ℤ} (h : 2*t ∣ m - a - t*(x-y)) :
    2*t ∣ m - t*(y-x) - a := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k+(x-y), by linear_combination hk⟩

variable {F G M : Type} [Field F] [Fintype F] [Group G] [Finite G] [Field M] [NumberField M]

theorem small_stabilizer_refined (ι : PSL(2,F) →* G) (hi : Function.Injective ι)
    (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ) (H : Subgroup G) {n : ℕ}
    (hq : Fintype.card F % 4 = 1) (hn : n < Fintype.card F) :
    1 - Nat.card H * ((n : ℝ) / (Fintype.card F - (1:ℝ)) + 1/Fintype.card F) ≤
      liminf (proportion (subfield ρ H) (n+1)) atTop := by
  let σ := ρ.comp ι
  have hσ : Function.Injective σ := hρ.comp hi
  let t := Nat.card (T F)
  have ht : 2*t+1 = Fintype.card F := card_T (by omega)
  have hn' : n ≤ 2*t := by omega
  obtain ⟨C, hc, h₂⟩ := half_torus hq
  have hu := HasMass.fixedField σ hσ
  have hm := (((HasMass.fixedField ρ hρ H).mul (2*t)).sub
    (((hu ⊥).sub (((hu (affine (T F))).sub (hu (affine C))).mul t)).mul n)).sub
    ((hu (U F)).mul (2*t-n))
  have ht' : 0 < t := Nat.card_pos
  have hh := hm.bound (subfield ρ H) (Nat.mul_pos (by decide : 0 < 2) ht') (n := n+1)
    (fun s => by
      have ha := affine_quadratic hc h₂ σ hσ s
      have hz := sub_le_sub_left (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg t)
        (sub_nonpos.mpr ha)) (multiplicity (subfield σ ⊥) s)
      rw [sub_zero] at hz
      have hl := fixed_le_top ρ hρ H s
      have he : subfield ρ ⊥ = subfield σ ⊥ := by simp [subfield]
      rw [he] at hl
      apply small_order_bound hn' (hl.trans hz) ((multiplicity_nonneg _ _).trans hz)
        (multiplicity_nonneg _ _)
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact doubled (twice_torus hc h₂ σ hσ hq s))
  have hp : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  have he : (Module.finrank ℚ (subfield ρ H) : ℝ) = Module.finrank ℚ M / (Nat.card H : ℝ) := by
    rw [eq_div_iff hp.ne', mul_comm, ← Nat.cast_mul, subfield_degree ρ hρ]
  rw [he, Subgroup.card_bot, Nat.cast_one, div_one, affine_card (le_refl _), affine_card hc,
    card_translations_image, Nat.cast_sub hn'] at hh
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hh
  have hc' : (0 : ℝ) < Nat.card C := by exact_mod_cast Nat.card_pos
  have hm' : (0 : ℝ) < Module.finrank ℚ M := by exact_mod_cast Module.finrank_pos
  exact le_trans (le_of_eq (leading (n := n) hp hm' hc'
    (by exact_mod_cast h₂ : (2 : ℝ) * Nat.card C = (t : ℝ)) (by exact_mod_cast ht)).symm) hh

end TruthMines.ZetaMultiplicity.Odd
