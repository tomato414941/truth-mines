module

public import TruthMines.ZetaMultiplicity.Outer
import Mathlib.FieldTheory.Finite.Basic

/-!
# The maximum degree for semilinear groups in odd prime extension degree

For q = 2^f with f an odd prime, adjoining the field automorphism
raises the multiplicity threshold from q+1 to f(q+1). Only its action
on the diagonal matrices is needed.
-/

@[expose] public noncomputable section

open Filter
open scoped MatrixGroups

namespace TruthMines.ZetaMultiplicity.Split

private theorem squaring {G : Type} [Group G] [Finite G] {T : Subgroup G}
    {σ : G} {f : ℕ} (hf : Nat.Prime f) (ho : orderOf σ = f)
    (hx : ∀ t ∈ T, σ * t * σ⁻¹ = t ^ 2) :
    FrobeniusPair (Subgroup.zpowers σ) T := by
  constructor
  · rw [Subgroup.zpowers_le, Subgroup.mem_normalizer_iff_map_conj_eq]
    apply Subgroup.eq_of_le_of_card_ge
    · rintro _ ⟨t, ht, rfl⟩
      change σ * t * σ⁻¹ ∈ T
      rw [hx t ht]
      exact T.pow_mem ht _
    · rw [Subgroup.card_map_of_injective (MulAut.conj σ).injective]
  · intro c t hc hn ht he
    have hc' : orderOf c = f := by
      have hd := orderOf_dvd_of_mem_zpowers hc
      rw [ho] at hd
      exact ((Nat.dvd_prime hf).mp hd).resolve_left (mt orderOf_eq_one_iff.mp hn)
    have h : Subgroup.zpowers c = Subgroup.zpowers σ :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le_of_mem hc) (by
        rw [Nat.card_zpowers, Nat.card_zpowers, ho, hc'])
    have hm : σ ∈ Subgroup.zpowers c := h.symm ▸ Subgroup.mem_zpowers σ
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hm
    have hσ : Commute σ t := hk ▸ (show Commute c t from he).zpow_left k
    have h₂ := hx t ht
    rw [hσ.eq, mul_inv_cancel_right, sq] at h₂
    exact (mul_left_cancel (show t * 1 = t * t by rwa [mul_one])).symm

theorem semilinear_density {F M : Type} [Field F] [CharP F 2] [Fintype F]
    [Field M] [NumberField M] (ρ : SL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)
    {f : ℕ} (hf : Nat.Prime f) (h₂ : f ≠ 2) (hq : Fintype.card F = 2 ^ f)
    (σ : Gal(M/ℚ)) (ho : orderOf σ = f)
    (hx : ∀ t ∈ torus F, σ * ρ t * σ⁻¹ = ρ (t ^ 2)) :
    bound (Fintype.card F : ℝ) ≤
      liminf (proportion M (f * (Fintype.card F+1))) atTop := by
  have ha : FrobeniusPair (Subgroup.zpowers σ) ((torus F).map ρ) := by
    apply squaring hf ho
    rintro _ ⟨t, ht, rfl⟩
    rw [hx t ht, map_pow]
  have hc : Nat.card (Subgroup.zpowers σ) = f := (Nat.card_zpowers σ).trans ho
  rw [← hc]
  apply outer_density ρ hρ ha
  · have hh : Nat.Coprime f 2 := (Nat.coprime_primes hf Nat.prime_two).mpr h₂
    rw [hc]
    exact_mod_cast hh.isCoprime
  · let : Fact (Nat.Prime f) := ⟨hf⟩
    rw [hc, hq, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.pow_card, sub_self]

end TruthMines.ZetaMultiplicity.Split
