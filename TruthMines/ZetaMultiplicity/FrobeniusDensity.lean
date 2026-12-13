module

public import TruthMines.ZetaMultiplicity.SparseDensity
public import TruthMines.ZetaMultiplicity.Frobenius

/-!
# A uniform multiplicity theorem for groups containing Frobenius subgroups

Take a complement C of size t and kernel U of size q. The proportion
bound applies for any stabilizer H in the ambient group. For example,
when t = q - 1 it simplifies to 1 - |H|(n+1)/q at threshold n+1.
-/

@[expose] public noncomputable section

open Filter

namespace TruthMines.ZetaMultiplicity.FrobeniusPair

variable {G M : Type} [Group G] [Finite G] [Field M] [NumberField M]
    {C U : Subgroup G} (h : FrobeniusPair C U)
    (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

include h hρ

theorem loss (s : ℂ) :
    multiplicity (subfield ρ ⊥) s - multiplicity (subfield ρ U) s =
      (Nat.card C : ℤ) * (multiplicity (subfield ρ C) s -
        multiplicity (subfield ρ (C ⊔ U)) s) := by
  by_cases hs : 0 < s.re ∧ s.re < 1
  · have hh := order_identity ρ hρ C U ⊥ (C ⊔ U) (Nat.card C) 1 1 (Nat.card C)
      (fun x => by simpa only [one_mul] using h.relation x) s
    simp only [Nat.cast_one, one_mul] at hh
    simp only [multiplicity, ite_eq_left hs, mul_sub]
    omega
  · simp [multiplicity, hs]

theorem divides (s : ℂ) :
    (Nat.card C : ℤ) ∣ multiplicity (subfield ρ ⊥) s - multiplicity (subfield ρ U) s := by
  exact ⟨_,h.loss ρ hρ s⟩

theorem density (H : Subgroup G) {n : ℕ} (hn : n ≤ Nat.card C) :
    1 - Nat.card H * ((n : ℝ) * (Nat.card U - 1) + Nat.card C) /
      ((Nat.card C : ℝ) * Nat.card U) ≤ liminf (proportion (subfield ρ H) (n+1)) atTop :=
  sparse_density ρ hρ H U Nat.card_pos hn (h.divides ρ hρ)

end TruthMines.ZetaMultiplicity.FrobeniusPair
