module

public import TruthMines.ZetaMultiplicity.FrobeniusConstituent
public import TruthMines.ZetaMultiplicity.TetrahedralDensity
import Mathlib.Tactic.FieldSimp

/-!
# Small stabilizers in groups containing PSL₂

The subgroup giving the divisibility need not be the whole group of
field automorphisms. Apply the result to every overgroup of PSL₂.
-/

@[expose] public noncomputable section

open Filter
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem FrobeniusPair.map {Γ : Type} [Group Γ] {C U : Subgroup Γ} (h : FrobeniusPair C U)
    (ι : Γ →* G) (hi : Function.Injective ι) : FrobeniusPair (C.map ι) (U.map ι) := by
  constructor
  · exact (Subgroup.map_mono h.normalizes).trans (Subgroup.le_normalizer_map ι)
  · rintro _ _ ⟨c, hc, rfl⟩ hn ⟨u, hu, rfl⟩ he
    rw [← map_mul, ← map_mul] at he
    rw [h.free hc (fun e => hn (by rw [e, map_one])) hu (hi he), map_one]

namespace Odd

variable {F M : Type} [Field F] [Fintype F] [Field M] [NumberField M]

omit [Fintype F] in
theorem proj_injective [CharP F 2] : Function.Injective (proj F) := by
  intro x y he
  rcases proj_eq_iff.mp he with h | h
  · exact h
  · rw [h]
    apply Subtype.ext
    ext i j
    exact CharTwo.neg_eq _

theorem card_T_even [CharP F 2] : Nat.card (T F) + 1 = Fintype.card F := by
  rw [T, Subgroup.card_map_of_injective proj_injective, Split.card_torus, Split.card_field F]

variable (ι : PSL(2,F) →* G) (hi : Function.Injective ι)
  (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ) (H : Subgroup G) {n : ℕ}

include hi hρ

private theorem projective_density {r : ℕ} (ht : r * Nat.card (T F) + 1 = Fintype.card F)
    (hn : r*n < Fintype.card F) (hr : 0 < r) :
    1 - Nat.card H * ((r : ℝ) * n + 1) / Fintype.card F ≤
      liminf (proportion (subfield ρ H) (n+1)) atTop := by
  have he : n ≤ Nat.card (T F) := Nat.le_of_mul_le_mul_left (by omega) hr
  have hh := ((affine_pair (le_refl (T F))).map ι hi).density ρ hρ H
    (n := n) (by rwa [Subgroup.card_map_of_injective hi])
  rw [Subgroup.card_map_of_injective hi, Subgroup.card_map_of_injective hi,
    card_translations_image] at hh
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have ht' : (0 : ℝ) < Nat.card (T F) := by exact_mod_cast Nat.card_pos
  have hq' : (Fintype.card F : ℝ) - 1 = r * (Nat.card (T F) : ℝ) := by
    rw [sub_eq_iff_eq_add]; exact_mod_cast ht.symm
  refine le_trans (le_of_eq ?_) hh
  rw [hq']
  field_simp

theorem small_stabilizer_even [CharP F 2] (hn : n < Fintype.card F) :
    1 - Nat.card H * ((n : ℝ) + 1) / Fintype.card F ≤
      liminf (proportion (subfield ρ H) (n+1)) atTop := by
  simpa only [Nat.cast_one, one_mul] using projective_density ι hi ρ hρ H
    (r := 1) (n := n) (by rw [one_mul]; exact card_T_even) (by rwa [one_mul]) Nat.one_pos

theorem small_stabilizer_odd (hq : Fintype.card F % 2 = 1) (hn : 2*n < Fintype.card F) :
    1 - Nat.card H * (2*(n : ℝ) + 1) / Fintype.card F ≤
      liminf (proportion (subfield ρ H) (n+1)) atTop := by
  simpa only [Nat.cast_ofNat] using projective_density ι hi ρ hρ H (card_T hq) hn (by decide)

end Odd

end TruthMines.ZetaMultiplicity
