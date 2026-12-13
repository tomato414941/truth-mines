module

public import TruthMines.ZetaMultiplicity.CentralTrace
import Mathlib.Algebra.CharP.CharAndCard

/-!
# Size bounds from trace coordinates
-/

@[expose] public noncomputable section

open Finset
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    {K : Subgroup SL(2,F)} {x : SL(2,F)}

theorem even_size (F : Type) [Field F] [Fintype F] [CharP F 2] :
    2 ∣ Fintype.card F :=
  (CharP.cast_eq_zero_iff F 2 _).mp (Nat.cast_card_eq_zero F)

theorem odd_size (ho : ∀ y ∈ K, y ≠ 1 → tr y ≠ 0) : ¬2 ∣ Nat.card K := by
  rw [Nat.card_eq_fintype_card]
  intro h
  obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card (G := K) 2 h
  have hn : y.val ≠ 1 := fun e => by
    have : y = (1:K) := Subtype.ext e
    simp [this] at hy
  exact ho y y.prop hn ((tr_zero _).mpr (congrArg Subtype.val
    (show y*y = 1 by simpa only [hy,sq] using pow_orderOf_eq_one y)))

abbrev cent (x : SL(2,F)) := Subgroup.centralizer ({x} : Set SL(2,F))

omit [Fintype F] [CharP F 2] in
theorem mem_cent {y : SL(2,F)} : y ∈ cent x ↔ Commute x y :=
  Subgroup.mem_centralizer_singleton_iff.trans eq_comm

omit [Fintype F] in
private theorem eq_of_cross (ho : ∀ y ∈ K, y ≠ 1 → tr y ≠ 0)
    {g : SL(2,F)} (hg : tr g ≠ 0) {a b : K} (hc : Commute a.val b.val)
    (he : tr b.val * tr (g*a.val) = tr a.val * tr (g*b.val)) : a = b := by
  have hh := tr_cross hc g
  rw [he, CharTwo.add_self_eq_zero, eq_comm] at hh
  exact Subtype.ext (inv_mul_eq_one.mp (by
    by_contra hn
    exact ho _ (K.mul_mem (K.inv_mem a.prop) b.prop) hn ((mul_eq_zero.mp hh).resolve_right hg)))

theorem cent_size (hx : tr x ≠ 0) : Nat.card (cent x) ≤ Fintype.card F + 1 := by
  let f (z : cent x) := tr (x*z.val) / tr z.val
  have ho : ∀ y ∈ cent x, y ≠ 1 → tr y ≠ 0 := fun _ h => tr_ne_of_comm hx (mem_cent.mp h)
  have he : (univ.erase (1 : cent x)).card ≤ (univ : Finset F).card := by
    refine card_le_card_of_injOn f (fun a _ => mem_univ _) ?_
    intro a ha b hb he
    have h₁ := ho a a.prop (fun e => (mem_erase.mp ha).1 (Subtype.ext e))
    have h₂ := ho b b.prop (fun e => (mem_erase.mp hb).1 (Subtype.ext e))
    apply eq_of_cross ho hx (comm_trans hx (mem_cent.mp a.prop) (mem_cent.mp b.prop))
    rw [mul_comm (tr b.val), mul_comm (tr a.val)]
    exact (div_eq_div_iff h₁ h₂).mp he
  rw [card_erase_of_mem (mem_univ _), card_univ, card_univ] at he
  rw [Nat.card_eq_fintype_card]
  omega

theorem reflected_odd (hq : Fintype.card F ≤ Nat.card K)
    (ho : ∀ y ∈ K, y ≠ 1 → tr y ≠ 0)
    (hc : ∀ a ∈ K, ∀ b ∈ K, Commute a b) : Reflected K := by
  intro g
  by_contra! h
  have hn (a : K) : tr (g*a.val) ≠ 0 := fun e => h a a.prop ((tr_zero _).mp e)
  have hg : tr g ≠ 0 := by simpa using hn 1
  let f (a : K) := tr a.val / tr (g*a.val)
  have hi : Function.Injective f := by
    intro a b he
    apply eq_of_cross ho hg (hc a a.prop b b.prop)
    exact ((div_eq_div_iff (hn a) (hn b)).mp he).symm
  have hl := Fintype.card_le_of_injective f hi
  rw [← Nat.card_eq_fintype_card] at hl
  exact odd_size ho ((le_antisymm hq hl) ▸ even_size F)

end TruthMines.ZetaMultiplicity.Split
