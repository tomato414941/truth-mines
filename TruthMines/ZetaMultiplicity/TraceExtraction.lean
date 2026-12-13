module

public import TruthMines.ZetaMultiplicity.StronglyReal
import all TruthMines.ZetaMultiplicity.StronglyReal
import all TruthMines.ZetaMultiplicity.SplitTorus

/-!
# Extracting a translation from the trace

In characteristic two a matrix with nonzero trace has odd order.
If a subgroup contains the translation by one and an element g
whose lower left entry c is nonzero, it contains the translation
by tr(g)/c. Indeed correcting g on the right by this translation
makes an involution j. The square of j times the unit translation
is already in the subgroup, and the product has nonzero trace.
-/

@[expose] public noncomputable section

open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2] {K : Subgroup SL(2,F)}

private theorem central_involution {x y : SL(2,F)} (hy : y*y = 1) (hn : y ≠ 1)
    (hc : Commute x y) : x*x = 1 := by
  obtain ⟨g, hg⟩ := isConj_iff.mp (single hn hy)
  let e := (MulAut.conj g).symm
  have he : e y = upper 1 1 := by
    change (MulAut.conj g).symm y = _
    rw [MulEquiv.symm_apply_eq]
    exact hg.symm
  have hf := congrArg (fun z : SL(2,F) => z.val 0 1) (hc.map e).eq
  rw [he] at hf
  simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at hf
  apply e.injective
  rw [map_mul, map_one, involution_iff]
  simp [upper] at hf
  rw [add_comm _ ((e x) 1 1)] at hf
  exact add_right_cancel hf

theorem odd_order {x : SL(2,F)} (hx : x 0 0 ≠ x 1 1) : Odd (orderOf x) := by
  apply Nat.not_even_iff_odd.mp
  rintro ⟨k, hk⟩
  have hn := orderOf_pos x
  have he : x^k * x^k = 1 := by rw [← pow_add, ← hk, pow_orderOf_eq_one]
  have hu : x^k ≠ 1 := fun h => by have := orderOf_le_of_pow_eq_one (by omega : 0 < k) h; omega
  exact hx ((involution_iff x).mp (central_involution he hu (Commute.self_pow ..)))

theorem of_square {x : SL(2,F)} (hx : x 0 0 ≠ x 1 1) (hm : x*x ∈ K) : x ∈ K := by
  obtain ⟨k,hk⟩ := odd_order hx
  have he := pow_orderOf_eq_one x
  rw [hk, pow_succ, pow_mul, sq] at he
  rw [← inv_eq_of_mul_eq_one_right he]
  exact K.inv_mem (K.pow_mem hm k)

theorem trace_ratio (ht : upper 1 1 ∈ K) {g : SL(2,F)} (hg : g ∈ K) (hc : g 1 0 ≠ 0) :
    upper 1 ((g 0 0 + g 1 1) / g 1 0) ∈ K := by
  let t := (g 0 0 + g 1 1) / g 1 0
  let j := g * upper 1 t
  have hj : j 0 0 = j 1 1 := by
    change (g.val * (upper 1 t).val) 0 0 = (g.val * (upper 1 t).val) 1 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, upper, t, mul_div_cancel₀ _ hc, add_assoc,
      CharTwo.add_self_eq_zero]
  have hd : (j * upper (1 : Fˣ) 1).val 0 0 ≠ (j * upper (1 : Fˣ) 1).val 1 1 := by
    have hh : j 1 0 = g 1 0 := by
      change (g.val * (upper 1 t).val) 1 0 = _
      simp [Matrix.mul_apply, Fin.sum_univ_two, upper]
    change (j.val * (upper (1 : Fˣ) 1).val) 0 0 ≠ (j.val * (upper (1 : Fˣ) 1).val) 1 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simp [upper, hj, hh, hc]
  have he : j * upper 1 1 * j = g * upper 1 1 * g⁻¹ := by
    have hi := mul_eq_one_iff_eq_inv.mp ((involution_iff j).mpr hj)
    conv_lhs => rhs; rw [hi]
    rw [show j = g * upper 1 t from rfl, _root_.mul_inv_rev]
    have hu : upper (1 : Fˣ) t * upper 1 1 = upper 1 1 * upper 1 t := by
      simp [upper_mul, add_comm]
    rw [mul_assoc g, hu, ← mul_assoc, ← mul_assoc, mul_inv_cancel_right]
  have hf : j * upper 1 1 ∈ K := by
    apply of_square hd
    rw [← mul_assoc, he]
    exact K.mul_mem (K.mul_mem (K.mul_mem hg ht) (K.inv_mem hg)) ht
  have hl := K.mul_mem (K.inv_mem hg) (K.mul_mem hf (K.inv_mem ht))
  rw [mul_inv_cancel_right, show j = g * upper 1 t from rfl, inv_mul_cancel_left] at hl
  exact hl

end TruthMines.ZetaMultiplicity.Split
