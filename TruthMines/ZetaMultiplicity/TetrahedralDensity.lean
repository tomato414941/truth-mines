module

public import TruthMines.ZetaMultiplicity.Rotation
public import TruthMines.ZetaMultiplicity.ToralDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Multiplicities growing with q in tetrahedral fixed fields

For q congruent to thirteen modulo twenty-four the remainder after
dividing the torus order by twelve is six. At the threshold just above
that quotient at least (q−1)/(2q) of the zero mass survives. At about
half the threshold the proportion tends to one with q.
-/

@[expose] public noncomputable section

open Filter Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

variable {F : Type} [Field F] [Fintype F]

theorem minus_one_ne (hq : Fintype.card F % 2 = 1) : (-1 : F) ≠ 1 :=
  fun he => two_ne hq (by linear_combination -he)

theorem card_T (hq : Fintype.card F % 2 = 1) :
    2 * Nat.card (T F) + 1 = Fintype.card F := by
  have he := proj_card_double (minus_one_ne hq) (Split.torus F) ⟨-1, upper_neg_one⟩
  rw [T, he, Split.card_torus]
  exact (Split.card_field F).symm

/-- A tetrahedron in coordinates where its two chosen axes are the
Weyl involution and the diagonal involution. -/
def Tetrahedral (H : Subgroup PSL(2,F)) : Prop :=
  ∃ (i : Fˣ) (r : PSL(2,F)), (i : F)^2 = -1 ∧
    Frame (proj F (J F)) (diagHom F i) r ∧ (∃ w ∈ T F, IsConj r w) ∧
    H = tetra (proj F (J F)) (diagHom F i) r

theorem tetrahedral_exists (hq : Fintype.card F % 12 = 1) : ∃ H : Subgroup PSL(2,F), Tetrahedral H := by
  obtain ⟨i, r, hi, h, hr⟩ := split_frame hq
  exact ⟨_, i, r, hi, h, hr, rfl⟩

namespace Tetrahedral

variable {H : Subgroup PSL(2,F)} (h : Tetrahedral H)

include h

theorem card : Nat.card H = 12 := by
  obtain ⟨i, r, _, he, _, rfl⟩ := h
  exact he.class_sum.1

theorem pieces : ToralPieces H 7 := by
  obtain ⟨i, r, _, he, ⟨w, hw, hr⟩, rfl⟩ := h
  exact he.toral (by rw [← diag_range]; exact ⟨i, rfl⟩) hw hr

variable (hq : Fintype.card F % 24 = 13)
include hq

theorem repeated [TopologicalSpace PSL(2,F)] [DiscreteTopology PSL(2,F)] :
    ∃ i : TruthMines.Core.NumberTheory.Transcendence.Artin.Irr ℂ PSL(2,F),
      Fintype.card F / 24 + 1 ≤ (cosetRep H).mult i := by
  have hh := h.card
  have ht := card_T (F := F) (by omega)
  apply h.pieces.repeated (by decide)
  · rw [hh]; omega
  · have he : Nat.card (T F) - Nat.card H * (Fintype.card F / 24) = 6 := by rw [hh]; omega
    rw [he, hh]
    omega

variable {M : Type} [Field M] [NumberField M] (ρ : PSL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

include hρ

theorem density :
    ((Fintype.card F : ℝ) - 1) / (2 * Fintype.card F) ≤
      liminf (proportion (subfield ρ H) (Fintype.card F / 24 + 1)) atTop := by
  have hh := h.card
  have ht := card_T (F := F) (by omega)
  apply le_trans _ (h.pieces.density (by decide) (by rw [hh]; omega) ρ hρ)
  have he : Nat.card (T F) - Nat.card H * (Fintype.card F / 24) = 6 := by rw [hh]; omega
  have hb : 7 * Nat.card (T F) - Nat.card H * (Fintype.card F / 24) =
      3 * Fintype.card F + 3 := by rw [hh]; omega
  rw [he, hb]
  push_cast
  have hp : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  apply le_of_eq
  field_simp
  ring

theorem density_near_one :
    1 - 13 / (Fintype.card F : ℝ) ≤
      liminf (proportion (subfield ρ H) (Fintype.card F / 48 + 1)) atTop := by
  have hh := h.card
  have ht := card_T (F := F) (by omega)
  have hl : Nat.card H * (Fintype.card F / 48) < Nat.card (T F) := by rw [hh]; omega
  apply le_trans _ (h.pieces.density (by decide) hl ρ hρ)
  apply sub_le_sub_left
  have hp : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hd : (0 : ℝ) < (↑(Nat.card (T F) - Nat.card H * (Fintype.card F / 48)) : ℝ) :=
    by exact_mod_cast Nat.sub_pos_of_lt hl
  rw [div_mul_eq_div_div]
  refine div_le_div_of_nonneg_right ((div_le_iff₀ hd).mpr ?_) hp.le
  exact_mod_cast (show 7 * Nat.card (T F) - Nat.card H * (Fintype.card F / 48) ≤
    13 * (Nat.card (T F) - Nat.card H * (Fintype.card F / 48)) by rw [hh]; omega)

end Tetrahedral
end TruthMines.ZetaMultiplicity.Odd
