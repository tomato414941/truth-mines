module

public import TruthMines.ZetaMultiplicity.InvolutionDensity
public import TruthMines.ZetaMultiplicity.RefinedOrders
public import TruthMines.ZetaMultiplicity.Permutation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Multiplicities with additional symmetry of the split torus

If a group of odd order f acts freely away from the identity on the
split torus, the difference between the dihedral and Borel orders is
a multiple of f. This multiplies the threshold without costing density.
-/

@[expose] public noncomputable section

open Filter
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

private theorem outer_bound {m b c d : ℤ} {q f : ℕ} (ht : 0 ≤ (q : ℤ) - 1)
    (he : m + q * b = 2 * d + (q - 1 : ℤ) * c)
    (hbc : 0 ≤ b) (hd : d ≤ c) (hf : IsCoprime (f : ℤ) 2)
    (hq : (f : ℤ) ∣ (q : ℤ) - 2) (hm : (f : ℤ) ∣ m - c) :
    ((q+1 : ℕ) : ℤ) * (d-b) ≤ if ((f*(q+1) : ℕ) : ℤ) ≤ m then m else 0 := by
  have hdiv : (f : ℤ) ∣ d-b := by
    apply hf.dvd_of_dvd_mul_left
    rw [show 2 * (d-b) = m-c + ((q : ℤ)-2)*(b-c) by linear_combination -he]
    exact dvd_add hm (dvd_mul_of_dvd_left hq _)
  have hl : ((q+1 : ℕ) : ℤ) * (d-b) ≤ m := by
    push_cast
    linear_combination (mul_le_mul_of_nonneg_left hd ht) - he + hbc
  split
  · exact hl
  next hn =>
    by_cases h : d ≤ b
    · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h)
    · have h' := Int.le_of_dvd (sub_pos.mpr (lt_of_not_ge h)) hdiv
      rw [Nat.cast_mul, mul_comm] at hn
      exact (hn ((mul_le_mul_of_nonneg_left h' (by positivity)).trans hl)).elim

variable {F M : Type} [Field F] [CharP F 2] [Fintype F] [Field M] [NumberField M]
    (ρ : SL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

include hρ

theorem outer_density {C : Subgroup Gal(M/ℚ)}
    (h : FrobeniusPair C ((torus F).map ρ))
    (hf : IsCoprime (Nat.card C : ℤ) 2)
    (hq : (Nat.card C : ℤ) ∣ (Fintype.card F : ℤ) - 2) :
    bound (Fintype.card F : ℝ) ≤
      liminf (proportion M (Nat.card C * (Fintype.card F+1))) atTop := by
  have ha := ((HasMass.fixedField ρ hρ (dihedral F)).sub
    (HasMass.fixedField ρ hρ (borel F))).mul (Fintype.card F+1)
  have he : (Fintype.card F : ℝ) - 1 = Fintype.card Fˣ := by
    rw [card_field F]; push_cast; ring
  have ht : (0 : ℝ) < Fintype.card F - (1:ℝ) := by rw [he]; positivity
  have hp : (0 : ℝ) < Module.finrank ℚ M := by exact_mod_cast Module.finrank_pos
  refine le_trans (le_of_eq ?_) (ha.bound M (k := 1) (by decide) ?_)
  · rw [card_dihedral, card_borel]
    push_cast
    rw [bound, ← he]
    field_simp
  intro s
  rw [Nat.cast_one, one_mul]
  have hm := h.divides (MonoidHom.id (Gal(M/ℚ))) (fun _ _ h => h) s
  rw [subfield_bot_multiplicity, subfield, Subgroup.map_id] at hm
  have hd := quadratic_fixed ρ hρ (torus_le_dihedral F)
    (by rw [card_torus, card_dihedral]) s
  apply outer_bound (by rw [card_field F]; omega) _ (multiplicity_nonneg _ _) hd hf hq hm
  by_cases hs : 0 < s.re ∧ s.re < 1
  · have hh := order_identity ρ hρ ⊥ (borel F) (dihedral F) (torus F)
      1 (Fintype.card F) 2 (Fintype.card Fˣ)
      (fun x => by simpa only [one_mul] using fixed_relation x) s
    rw [subfield_bot_order, Nat.cast_one, one_mul, Nat.cast_ofNat] at hh
    simp only [multiplicity, ite_eq_left hs]
    rwa [show (Fintype.card F : ℤ) - 1 = Fintype.card Fˣ by rw [card_field F]; omega]
  · simp [multiplicity, hs]

end TruthMines.ZetaMultiplicity.Split
