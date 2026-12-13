module

public import TruthMines.ZetaMultiplicity.TorusParity
import all TruthMines.ZetaMultiplicity.Affine
import all TruthMines.ZetaMultiplicity.FixedAction
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory
import TruthMines.Core.NumberTheory.Transcendence.Arith.Thesis.LTheory
import TruthMines.Core.NumberTheory.Transcendence.Arith.Artin.AnalyticContinuation

/-!
# The exceptional quadratic factor

Let C be the subgroup of index two in the projective torus T, of
order t. After removal of t copies of the relative zeta order for
the quadratic extension between the two affine fixed fields, the
difference between the regular and translation counts is divisible
by 2t.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory.Transcendence Arith Artin CFT NumberField
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

variable {M : Type} [Field M] [NumberField M]

theorem quadratic_fixed {G : Type} [Group G] [Finite G] (ρ : G →* Gal(M/ℚ))
    (hρ : Function.Injective ρ) {I J : Subgroup G} (hle : I ≤ J)
    (hc : 2 * Nat.card I = Nat.card J) (s : ℂ) :
    multiplicity (subfield ρ J) s ≤ multiplicity (subfield ρ I) s := by
  by_cases hs : 0 < s.re ∧ s.re < 1
  · let := classFieldTheory
    let := Thesis.assemblyStepLTheory.{0}
    let := Artin.Euler.theory
    obtain ⟨K, iK, π, hπ, h⟩ := simultaneous ρ hρ
    obtain ⟨L, iL, eL, hL, zL⟩ := h I
    obtain ⟨E, iE, eE, hE, zE⟩ := h J
    have e : E ≤ L := by
      apply (GKrel_le_iff eL).mp
      rw [hL, hE]
      exact Subgroup.comap_mono hle
    have h' : (GKrel E L).index = 2 := by
      apply Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := ℚ) (M := E))
      rw [index_degree e, ← index_degree eL, ← index_degree eE, hL, hE,
        Subgroup.index_comap_of_surjective _ hπ, Subgroup.index_comap_of_surjective _ hπ]
      apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := I))
      rw [← mul_assoc, Subgroup.card_mul_index, ← mul_assoc (Nat.card I) 2,
        mul_comm _ 2, hc, ← mul_assoc, Subgroup.card_mul_index]
    simp only [multiplicity, ite_eq_left hs, ← zL, ← zE]
    exact quadratic e h' (fun he => by simpa [he] using hs.2)
  · simp [multiplicity, hs]

namespace Odd

variable {F : Type} [Field F] [Fintype F] {C : Subgroup PSL(2,F)} (hc : C ≤ T F)

include hc

theorem affine_card : Nat.card (affine C) = Nat.card C * Fintype.card F := by
  rw [← Nat.card_congr (affineEquiv hc), Nat.card_prod, Nat.card_eq_fintype_card (α := F)]

omit hc in
theorem double_divisibility {c t m a i j x y v w : ℤ} (hc : 2*c = t)
    (hi : c*i + a = m + c*x) (hj : t*j + a = m + t*y) (hv : 2*v + j = 2*w + i) :
    2*t ∣ m - a - t*(x-y) := by
  refine ⟨v-w-(x-y), ?_⟩
  rw [← hc] at hj ⊢
  linear_combination -2 * hi + hj - 2 * c * hv

variable (h₂ : 2 * Nat.card C = Nat.card (T F))
    (ρ : PSL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

include h₂ hρ

theorem affine_quadratic (s : ℂ) :
    multiplicity (subfield ρ (affine (T F))) s ≤ multiplicity (subfield ρ (affine C)) s := by
  apply quadratic_fixed ρ hρ
  · rintro _ ⟨a, b, ha, rfl⟩
    exact ⟨a, b, hc ha, rfl⟩
  · rw [affine_card hc, affine_card (le_refl _), ← mul_assoc, h₂]

theorem twice_torus (hq : Fintype.card F % 4 = 1) (s : ℂ) :
    2 * (Nat.card (T F) : ℤ) ∣ multiplicity (subfield ρ ⊥) s - multiplicity (subfield ρ (U F)) s -
      Nat.card (T F) * (multiplicity (subfield ρ (affine C)) s -
        multiplicity (subfield ρ (affine (T F))) s) := by
  by_cases hs : 0 < s.re ∧ s.re < 1
  · simp only [multiplicity, ite_eq_left hs]
    obtain ⟨V, W, h⟩ := torus_parity hq hc
    have h₁ := order_identity ρ hρ C (U F) ⊥ (affine C) (Nat.card C) 1 1 (Nat.card C)
      (fun x => by simpa only [one_mul] using affine_relation hc x) s
    have h₂' := order_identity ρ hρ (T F) (U F) ⊥ (affine (T F)) (Nat.card (T F)) 1 1
      (Nat.card (T F)) (fun x => by simpa only [one_mul] using affine_relation (le_refl (T F)) x) s
    have h₃ := order_identity ρ hρ V (T F) W C 2 1 2 1
      (fun g => by simpa only [one_mul] using h g) s
    norm_num only [Nat.cast_ofNat, Nat.cast_one, one_mul] at h₁ h₂' h₃
    exact double_divisibility (by exact_mod_cast h₂) h₁ h₂' h₃
  · simp [multiplicity, hs]

end Odd
end TruthMines.ZetaMultiplicity
