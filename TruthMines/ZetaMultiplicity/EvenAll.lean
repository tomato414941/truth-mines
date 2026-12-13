module

public import TruthMines.ZetaMultiplicity.EvenCriterion
import Mathlib.Tactic.FieldSimp

/-!
# Multiple zeros for every repeated coset action of SL₂ in even characteristic

This proves the assertion of Hu, Kaneko, Martin and Schildkraut,
Conjecture 6.1, for every stabilizer of every SL₂(2ᶠ) extension.
The conclusion is a positive lower proportion, counting both signs of
the ordinate and weighting each zero by its order. It is unconditional.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin Filter
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

section
variable {G M : Type} [Group G] [Finite G] [Field M] [NumberField M]
    {K J : Subgroup G} (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

include hρ

theorem SameParity.certified (h : SameParity K J) :
    1 - (Nat.card K : ℝ) / Nat.card J ≤ certifiedDensity (subfield ρ K) 2 := by
  have he := (HasMass.fixedField ρ hρ K).sub (HasMass.fixedField ρ hρ J)
  have hh := he.certify (subfield ρ K) (n := 2) (k := 1) Nat.one_pos (by
    intro z
    have hl := multiplicity_nonneg (subfield ρ J) z
    rw [large,Nat.cast_one,one_mul]
    split
    · exact sub_le_self _ hl
    by_cases hz : 0 < z.re ∧ z.re < 1
    · obtain ⟨k,hk⟩ := h (fun H => zetaOrder (subfield ρ H) z)
        (fun A B C D a b c d h' => order_identity ρ hρ A B C D a b c d h' z)
      have hd : 2 > multiplicity (subfield ρ K) z := by omega
      simp only [multiplicity, ite_eq_left hz] at hl hd ⊢
      omega
    · simp [multiplicity,hz])
  have hk : (0 : ℝ) < Nat.card K := by exact_mod_cast Nat.card_pos
  have hj : (0 : ℝ) < Nat.card J := by exact_mod_cast Nat.card_pos
  have hm : (0 : ℝ) < Module.finrank ℚ (subfield ρ K) := by exact_mod_cast Module.finrank_pos
  refine le_trans (le_of_eq ?_) hh
  rw [← subfield_degree ρ hρ K,Nat.cast_mul,Nat.cast_one,one_mul]
  field_simp

end

namespace Split

variable {M F : Type} [Field M] [NumberField M] [Field F] [Fintype F] [CharP F 2] {H : Subgroup SL(2,F)}
    (ρ : SL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

include hρ

theorem BelowBorel.certified (h : BelowBorel H) :
    1 - (Nat.card H : ℝ) / (Fintype.card Fˣ * (Fintype.card F:ℝ)) ≤
      certifiedDensity (subfield ρ H) 2 := by
  obtain ⟨J,hc,_,hp⟩ := h.parity
  simpa only [hc,Nat.cast_mul] using hp.certified ρ hρ

theorem not_reflected_certificate (h : ¬ Reflected H) :
    0 < certifiedDensity (subfield ρ H) 2 := by
  by_cases hs : Nat.card H < Fintype.card F
  · exact fixed_positive_certificate ρ hρ (n := 1) Nat.one_pos (by simpa using hs)
  have hb : BelowBorel H := large_subgroups (le_of_not_gt hs) h
  obtain ⟨J,_,hj,hp⟩ := hb.parity
  have hl : (Nat.card H : ℝ) < Nat.card J := by exact_mod_cast hj
  have hh : (0 : ℝ) < Nat.card J := by exact_mod_cast Nat.card_pos
  exact lt_of_lt_of_le (sub_pos.mpr ((div_lt_one hh).mpr hl)) (hp.certified ρ hρ)

/-- The repeated-constituent criterion for all subgroups, with a positive lower proportion. -/
theorem repeated_density [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)]
    (h : ∃ i : Irr ℂ SL(2,F), 2 ≤ (cosetRep H).mult i) :
    0 < liminf (proportion (subfield ρ H) 2) atTop :=
  (not_reflected_certificate ρ hρ (repeated_iff_not_reflected.mp h)).trans_le (certified_le _ _)

end Split

end TruthMines.ZetaMultiplicity
