module

public import TruthMines.ZetaMultiplicity.EvenDistinct
public import TruthMines.ZetaMultiplicity.FrobeniusConstituent
import all TruthMines.ZetaMultiplicity.StronglyReal
import all TruthMines.ZetaMultiplicity.SplitTorus

/-!
# Repeated constituents in characteristic two

The same argument detects high multiplicities for permutation
representations. Equality of the space of translation invariants
with the whole representation forces the action to be trivial.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2]

private theorem translations_kernel (K : Subgroup SL(2,F)) [K.Normal]
    (h : Odd.translations F ≤ K) : K = ⊤ := by
  have ht (x : F) : upper 1 x ∈ K := h (show upper 1 x ∈ Odd.translations F from ⟨x,rfl⟩)
  have he : anti (1 : Fˣ) ≠ 1 := by
    intro he
    have hu := congrArg (fun g : SL(2,F) => g.val 0 0) he
    simp [anti] at hu
  obtain ⟨g, hg⟩ := isConj_iff.mp (single he ((involution_iff _).mpr rfl))
  have hm : anti (1 : Fˣ) ∈ K := by
    rw [← hg]
    exact Subgroup.Normal.conj_mem inferInstance _ (ht 1) _
  exact Odd.generated_by_translations ht hm (by simp [anti])

variable [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)]

private theorem top_mult (i : Irr ℂ SL(2,F))
    (h : (cosetRep (Odd.translations F)).mult i = (cosetRep (⊥ : Subgroup SL(2,F))).mult i) :
    (cosetRep (⊤ : Subgroup SL(2,F))).mult i = (cosetRep (⊥ : Subgroup SL(2,F))).mult i := by
  rw [mult, mult, pair_comm, pair_comm i.rep, cosetRep, cosetRep, pair_perm,
    pair_perm_of_le_ker _ _ bot_le] at h
  have he : (i.rep.restrict (Odd.translations F)).ρ.invariants = ⊤ :=
    Submodule.eq_top_of_finrank_eq h
  have hk : Odd.translations F ≤ i.rep.ρ.ker := by
    intro g hg
    apply LinearMap.ext
    intro x
    have hx : x ∈ (i.rep.restrict (Odd.translations F)).ρ.invariants := by rw [he]; trivial
    exact hx ⟨g,hg⟩
  rw [mult, mult, pair_comm, pair_comm i.rep, cosetRep, cosetRep,
    pair_perm_of_le_ker _ _ (translations_kernel _ hk).symm.le,
    pair_perm_of_le_ker _ _ bot_le]

theorem repeated_fixed (H : Subgroup SL(2,F)) {n : ℕ}
    (hgap : n * (Fintype.card Fˣ * (Fintype.card F+1)) + 1 < H.index) :
    ∃ i : Irr ℂ SL(2,F), n+1 ≤ (cosetRep H).mult i := by
  let U := Odd.translations F
  let t := Nat.card (torus F)
  by_contra! hne
  have hh : (((cosetRep H).copies t).prod ((cosetRep U).copies n)).mult ≤
      (((cosetRep (⊥ : Subgroup SL(2,F))).copies n).prod
      ((cosetRep (⊤ : Subgroup SL(2,F))).copies t)).mult := by
    intro i
    simp only [mult_copies, mult_prod]
    have hl := coset_antitone (show (⊥ : Subgroup SL(2,F)) ≤ H from bot_le) i
    have hu := coset_antitone (show (⊥ : Subgroup SL(2,F)) ≤ U from bot_le) i
    rcases hu.eq_or_lt with he|he
    · rw [he, top_mult i he, add_comm]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hl) _
    · have ha : (cosetRep H).mult i ≤ n := Nat.le_of_lt_succ (hne i)
      have hd : t + (cosetRep U).mult i ≤ (cosetRep (⊥ : Subgroup SL(2,F))).mult i := by
        have hv := Int.le_of_dvd (sub_pos.mpr (Int.ofNat_lt.mpr he)) (frobenius.divides_mult i)
        change (t : ℤ) ≤ _ - ((cosetRep U).mult i : ℤ) at hv
        omega
      refine le_trans ?_ (Nat.le_add_right _ _)
      refine le_trans ?_ (Nat.mul_le_mul_left n hd)
      rw [mul_add, mul_comm n t]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ ha) _
  have hd := dim_le_of_mult_le _ _ hh
  simp only [dim_prod, dim_copies, cosetRep, dim_perm, Subgroup.index_bot,
    Subgroup.index_top, mul_one] at hd
  have hu : U.index = Fintype.card Fˣ * (Fintype.card F+1) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := U))
    rw [U.card_mul_index, card_SL₂, show Nat.card U = _ from Odd.card_translations F,
      ← Fintype.card_units, mul_assoc]
  have ht : t = Fintype.card Fˣ := card_torus F
  rw [card_SL₂, hu, ht, ← Fintype.card_units] at hd
  rw [card_field F] at hgap hd
  have he := Nat.mul_lt_mul_of_pos_left hgap (Fintype.card_pos (α := Fˣ))
  apply he.not_ge
  apply Nat.le_of_add_le_add_right (b := n * (Fintype.card Fˣ * (Fintype.card Fˣ + 1 + 1)))
  exact hd.trans (le_of_eq (by ring))

end TruthMines.ZetaMultiplicity.Split
