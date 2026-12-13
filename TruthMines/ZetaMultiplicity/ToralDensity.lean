module

public import TruthMines.ZetaMultiplicity.ToralLoss
public import TruthMines.ZetaMultiplicity.Counting
import Mathlib.Tactic.FieldSimp

/-!
# High multiplicities in fixed fields of split subgroups

For a stabilizer of order h formed from k toral pieces, the proportion
of zeros of order at most n is asymptotically at most
(kt − hn) / (q(t − hn)), where t is the full split torus order.
-/

@[expose] public noncomputable section

open Filter Real Topology
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

variable {F M : Type} [Field F] [Fintype F] [Field M] [NumberField M]
  {H : Subgroup PSL(2,F)} {k n : ℕ}

/-- A density bound valid up to the largest n with hn strictly below t. -/
theorem ToralPieces.density (h : ToralPieces H k) (hk : 1 ≤ k)
    (ht : Nat.card H * n < Nat.card (T F))
    (ρ : PSL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ) :
    1 - ((k * Nat.card (T F) - Nat.card H * n : ℕ) : ℝ) /
      (((Nat.card (T F) - Nat.card H * n : ℕ) : ℝ) * Fintype.card F) ≤
      liminf (proportion (subfield ρ H) (n+1)) atTop := by
  let d := Nat.card (T F) - Nat.card H * n
  let b := k * Nat.card (T F) - Nat.card H * n
  have hd : 0 < d := Nat.sub_pos_of_lt ht
  have hh := (((HasMass.fixedField ρ hρ ⊥).mul d).sub
    ((HasMass.fixedField ρ hρ (U F)).mul b)).bound (subfield ρ H)
    (Nat.mul_pos hd Nat.card_pos) (n := n+1) (fun s => by
      rw [Nat.cast_mul]
      exact h.pointwise hk ht ρ hρ s)
  rw [Subgroup.card_bot, Nat.cast_one, div_one, card_translations_image,
    Nat.cast_mul, mul_assoc (d : ℝ), ← Nat.cast_mul (Nat.card H), subfield_degree ρ hρ H] at hh
  have hm : (0 : ℝ) < Module.finrank ℚ M := by exact_mod_cast Module.finrank_pos
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  refine le_trans (le_of_eq ?_) hh
  change 1 - (b : ℝ) / (d * (Fintype.card F : ℝ)) = _
  field_simp

end TruthMines.ZetaMultiplicity.Odd
