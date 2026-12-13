module

public import TruthMines.ZetaMultiplicity.Aramata
public import TruthMines.ZetaMultiplicity.Counting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Multiplicities in fields with a small stabilizer

Let M be a number field with a faithful action of a finite group G.
A divisibility by t of the relative zeta orders between M and M^U
enforces high orders in every M^H with H sufficiently small. There is
no restriction on the intersection of H with the conjugates of U.
-/

@[expose] public noncomputable section

open Filter
open scoped Classical

namespace TruthMines.ZetaMultiplicity

theorem small_order_loss {t n : ℕ} (h : n ≤ t) {m l a : ℤ}
    (hl : l ≤ m) (ha : 0 ≤ a) (hn : l ≤ n) (hd : (t : ℤ) ∣ m - a) :
    (t : ℤ)*l ≤ n*m + ↑(t-n)*a := by
  rw [Nat.cast_sub h]
  rcases le_or_gt m a with e | e
  · have h₁ := mul_le_mul_of_nonneg_left hl (Int.natCast_nonneg t)
    have h₂ := mul_le_mul_of_nonneg_left e
      (sub_nonneg.mpr (show (n : ℤ) ≤ t by exact_mod_cast h))
    linear_combination h₁ + h₂
  · have hh := Int.le_of_dvd (sub_pos.mpr e) hd
    have h₁ := mul_le_mul_of_nonneg_left hn (Int.natCast_nonneg t)
    have h₂ := mul_le_mul_of_nonneg_left hh (Int.natCast_nonneg n)
    have h₃ := mul_nonneg (Int.natCast_nonneg t) ha
    linear_combination h₁ + h₂ + h₃

theorem small_order_bound {t n : ℕ} (h : n ≤ t) {m a : ℤ} {l : ℂ → ℤ} {z : ℂ}
    (hl : l z ≤ m) (hm : 0 ≤ m) (ha : 0 ≤ a) (hd : (t : ℤ) ∣ m - a) :
    (t : ℤ)*l z - n*m - ↑(t-n)*a ≤ t * large (n+1) l z := by
  rw [large]
  split
  · have h₁ := mul_nonneg (Int.natCast_nonneg n) hm
    have h₂ := mul_nonneg (Int.natCast_nonneg (t-n)) ha
    omega
  · have := small_order_loss h hl ha (by omega) hd
    omega

variable {M G : Type} [Field M] [NumberField M] [Group G] [Finite G]
  {t n : ℕ} (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

include hρ in
theorem sparse_density (H U : Subgroup G) (ht : 0 < t) (hn : n ≤ t)
    (hd : ∀ s, (t : ℤ) ∣ multiplicity (subfield ρ ⊥) s - multiplicity (subfield ρ U) s) :
    1 - Nat.card H * ((n : ℝ) * (Nat.card U - 1) + t) / (t * (Nat.card U : ℝ)) ≤
      liminf (proportion (subfield ρ H) (n+1)) atTop := by
  have hu := HasMass.fixedField ρ hρ
  have hm := (((hu H).mul t).sub ((hu ⊥).mul n)).sub ((hu U).mul (t-n))
  have hh := hm.bound (subfield ρ H) ht (n := n+1) (fun s =>
    small_order_bound hn (fixed_le_top ρ hρ H s) (multiplicity_nonneg _ _)
      (multiplicity_nonneg _ _) (hd s))
  have hu' : (0 : ℝ) < Nat.card U := by exact_mod_cast Nat.card_pos
  have hh' : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have he : (Module.finrank ℚ (subfield ρ H) : ℝ) = Module.finrank ℚ M / (Nat.card H : ℝ) := by
    rw [eq_div_iff hh'.ne', mul_comm, ← Nat.cast_mul, subfield_degree ρ hρ]
  have hm' : (0 : ℝ) < Module.finrank ℚ M := by exact_mod_cast Module.finrank_pos
  rw [he, Subgroup.card_bot, Nat.cast_one, div_one, Nat.cast_sub hn] at hh
  refine le_trans (le_of_eq ?_) hh
  field_simp
  ring

end TruthMines.ZetaMultiplicity
