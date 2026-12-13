module

public import TruthMines.ZetaMultiplicity.Elementary
import all TruthMines.ZetaMultiplicity.Elementary
import all TruthMines.ZetaMultiplicity.SplitTorus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Transvections over a prime field

A single nonidentity translation generates the entire translation group.
Adjoining any matrix moving infinity then generates SL₂. We prove the
second assertion directly by prescribing the lower left entry.
-/

@[expose] public noncomputable section

open Matrix Subgroup
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type*} [Field F] {K : Subgroup SL(2,F)}

theorem all_translations [Fintype F] (hp : (Fintype.card F).Prime)
    {b : F} (hb : b ≠ 0) (ht : upper 1 b ∈ K) : ∀ t : F, upper 1 t ∈ K := by
  let V := translations F ⊓ K
  have hd : Nat.card V ∣ Fintype.card F := by
    rw [← card_translations]
    exact card_dvd_of_le inf_le_left
  have he : V = translations F := by
    apply Subgroup.eq_of_le_of_card_ge inf_le_left
    rw [card_translations]
    rcases (Nat.dvd_prime hp).mp hd with hh | hh
    · have h : V = ⊥ := Subgroup.eq_bot_of_card_eq V hh
      have hm : upper 1 b ∈ V := ⟨⟨b, rfl⟩, ht⟩
      rw [h, mem_bot, ← upper_one] at hm
      exact False.elim (hb (upper_inj hm).2)
    · exact hh.ge
  intro t
  have hh : upper 1 t ∈ V := by rw [he]; exact ⟨t, rfl⟩
  exact hh.2

private theorem anti_of_translations (ht : ∀ t : F, upper 1 t ∈ K)
    {g : SL(2,F)} (hg : g ∈ K) (hc : g 1 0 ≠ 0) (a : Fˣ) : anti a ∈ K := by
  let c : F := -(↑a⁻¹ : F)
  have hc' : c ≠ 0 := neg_ne_zero.mpr (a⁻¹).ne_zero
  let t := (c / g 1 0 - g 0 0 - g 1 1) / g 1 0
  let w := g * upper 1 t * g
  have hw : w ∈ K := K.mul_mem (K.mul_mem hg (ht t)) hg
  have hl : w 1 0 = c := by
    change (g.val * (upper 1 t).val * g.val) 1 0 = c
    simp [upper, Matrix.mul_apply, Fin.sum_univ_two, t]
    field_simp
    ring
  let u := -(w 0 0) / c
  let v := -(w 1 1) / c
  let z := upper 1 u * w * upper 1 v
  have h₀ : z 0 0 = 0 := by
    change ((upper 1 u).val * w.val * (upper 1 v).val) 0 0 = 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simp [upper, hl, u, hc']
  have h₁ : z 1 1 = 0 := by
    change ((upper 1 u).val * w.val * (upper 1 v).val) 1 1 = 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simp [upper, hl, v, hc', mul_comm c]
  have h₂ : z 1 0 = c := by
    change ((upper 1 u).val * w.val * (upper 1 v).val) 1 0 = c
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simp [upper, hl]
  have h₃ : z 0 1 = a := by
    have hh := det_entries z
    rw [h₀, h₂] at hh
    simp only [c, zero_mul, mul_neg, sub_neg_eq_add, zero_add] at hh
    exact (mul_right_cancel₀ (a⁻¹).ne_zero) (hh.trans a.mul_inv.symm)
  have he : z = anti a := by
    ext i j
    fin_cases i <;> fin_cases j <;> first | exact h₀ | exact h₁ | exact h₂ | exact h₃
  rw [← he]
  exact K.mul_mem (K.mul_mem (ht u) hw) (ht v)

theorem generated_by_translations (ht : ∀ t : F, upper 1 t ∈ K)
    {g : SL(2,F)} (hg : g ∈ K) (hc : g 1 0 ≠ 0) : K = ⊤ := by
  have hh := anti_of_translations ht hg hc
  refine full_of_translations ?_ ht
  rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
  · simpa [anti_mul] using K.mul_mem (hh (-a)) (hh 1)
  · exact hh a

end TruthMines.ZetaMultiplicity.Odd
