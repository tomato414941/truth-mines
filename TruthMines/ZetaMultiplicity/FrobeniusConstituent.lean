module

public import TruthMines.ZetaMultiplicity.CosetCharacters
public import TruthMines.ZetaMultiplicity.FrobeniusDensity

/-!
# Repeated constituents at the Frobenius threshold

Whenever the lower density bound is positive, an irreducible
constituent must occur at least as often in the permutation
representation as the multiplicity threshold in the zero count.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin
open scoped Classical

namespace TruthMines.ZetaMultiplicity.FrobeniusPair

variable {G : Type} [Group G] [Finite G] {C U H : Subgroup G} {n t : ℕ}

private theorem gap (hn : n ≤ t)
    (hgap : Nat.card H * (n * (Nat.card U - 1) + t) < t * Nat.card U) :
    n * Nat.card G + (t-n) * U.index < t * H.index := by
  have he : n * (Nat.card U - 1) + t = n * Nat.card U + (t-n) := by
    have hu := Nat.card_pos (α := U)
    rw [Nat.mul_sub, mul_one]
    have h := Nat.le_mul_of_pos_right n hu
    omega
  rw [he] at hgap
  have hd := Nat.mul_lt_mul_of_pos_right hgap (Nat.card_pos (α := G))
  apply Nat.lt_of_mul_lt_mul_left (a := Nat.card H * Nat.card U)
  calc
    _ = Nat.card H * (n * Nat.card U + (t-n)) * Nat.card G := by
      rw [mul_add, mul_add, add_mul, ← U.card_mul_index]
      ring
    _ < _ := hd
    _ = _ := by rw [← H.card_mul_index]; ring

variable [TopologicalSpace G] [DiscreteTopology G] (h : FrobeniusPair C U)

include h

theorem divides_mult (i : Irr ℂ G) :
    (Nat.card C : ℤ) ∣ ((cosetRep (⊥ : Subgroup G)).mult i : ℤ) - (cosetRep U).mult i := by
  have he := mult_identity C U ⊥ (C ⊔ U) (Nat.card C) 1 1 (Nat.card C)
    (fun x => by simpa only [one_mul] using h.relation x) i
  simp only [one_mul] at he
  refine ⟨((cosetRep C).mult i : ℤ) - (cosetRep (C ⊔ U)).mult i, ?_⟩
  zify at he
  rw [mul_sub]
  omega

theorem repeated (hn : n ≤ Nat.card C)
    (hgap : Nat.card H * (n * (Nat.card U - 1) + Nat.card C) < Nat.card C * Nat.card U) :
    ∃ i : Irr ℂ G, n+1 ≤ (cosetRep H).mult i := by
  by_contra! hne
  have hh : ((cosetRep H).copies (Nat.card C)).mult ≤
      (((cosetRep (⊥ : Subgroup G)).copies n).prod ((cosetRep U).copies (Nat.card C-n))).mult := by
    intro i
    simp only [mult_copies, mult_prod]
    have hl := coset_antitone (show (⊥ : Subgroup G) ≤ H from bot_le) i
    have hn' : (cosetRep H).mult i ≤ n := Nat.le_of_lt_succ (hne i)
    exact_mod_cast small_order_loss hn (Int.ofNat_le.mpr hl) (Int.natCast_nonneg _)
      (Int.ofNat_le.mpr hn') (h.divides_mult i)
  have he := dim_le_of_mult_le _ _ hh
  simp only [dim_prod, dim_copies, cosetRep, dim_perm, Subgroup.index_bot] at he
  exact not_lt.mpr he (gap hn hgap)

end TruthMines.ZetaMultiplicity.FrobeniusPair
