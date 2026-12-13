module

public import TruthMines.ZetaMultiplicity.OddSubgroups
import Mathlib.LinearAlgebra.Matrix.CharP

/-!
# Reflection in cosets of a torus normalizer

Let x have nonzero trace. If a and b are two conjugates of x or x⁻¹,
the matrix a−b intertwines b⁻¹ with a. For b = gxg⁻¹ at least one of
x−b, x⁻¹−b is nonsingular. Normalizing its determinant gives an
involution taking g into the normalizer.
-/

@[expose] public noncomputable section

open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    {x : SL(2,F)} {K : Subgroup SL(2,F)}

omit [Fintype F] [CharP F 2] in
theorem tr_inv (a : SL(2,F)) : tr a⁻¹ = tr a := by
  simp [tr, trace_fin_two, SpecialLinearGroup.coe_inv, adjugate_fin_two, add_comm]

theorem scale_to_sl {m : Matrix (Fin 2) (Fin 2) F} (hd : m.det ≠ 0) :
    ∃ c : F, ∃ z : SL(2,F), z.val = c • m := by
  have hs : Function.Surjective (fun t : F => t^2) := by
    refine Finite.surjective_of_injective fun a b he => ?_
    exact (eq_or_eq_neg_of_sq_eq_sq a b he).elim id (fun e => e.trans (CharTwo.neg_eq _))
  obtain ⟨c,hc⟩ := hs m.det⁻¹
  change c^2 = m.det⁻¹ at hc
  exact ⟨c,⟨c • m, by rw [det_smul,Fintype.card_fin,hc,inv_mul_cancel₀ hd]⟩,rfl⟩

omit [Fintype F] [CharP F 2] in
private theorem intertwine {a b : SL(2,F)} (he : tr a = tr b) :
    a.val * (a.val - b.val) = (a.val - b.val) * (b⁻¹).val := by
  have ha := tr_sum a
  rw [he, tr_sum] at ha
  have h := congrArg (fun m => a.val*m) ha
  simp only [Matrix.mul_add, ← SpecialLinearGroup.coe_mul, mul_inv_cancel,
    SpecialLinearGroup.coe_one] at h
  rw [Matrix.mul_sub,Matrix.sub_mul, ← SpecialLinearGroup.coe_mul,
    ← SpecialLinearGroup.coe_mul, ← SpecialLinearGroup.coe_mul, ← SpecialLinearGroup.coe_mul,
    mul_inv_cancel, SpecialLinearGroup.coe_one]
  exact sub_eq_sub_iff_add_eq_add.mpr (h.symm.trans (add_comm _ _))

private theorem to_involution {a b : SL(2,F)} (he : tr a = tr b)
    (hd : (a.val-b.val).det ≠ 0) : ∃ z : SL(2,F), z*z = 1 ∧ a*z = z*b⁻¹ := by
  obtain ⟨c,z,hz⟩ := scale_to_sl hd
  refine ⟨z,(tr_zero z).mp ?_,Subtype.ext ?_⟩
  · rw [tr,hz,trace_smul,trace_sub,sub_eq_zero.mpr he,smul_zero]
  · rw [SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_mul,hz,Matrix.mul_smul,Matrix.smul_mul,
      intertwine he]

omit [Fintype F] in
private theorem either_inv (hx : tr x ≠ 0) {b : SL(2,F)} (hb : tr b = tr x) :
    ∃ a : SL(2,F), (a = x ∨ a = x⁻¹) ∧ tr a = tr b ∧ (a.val-b.val).det ≠ 0 := by
  by_cases hd : (x.val-b.val).det = 0
  · refine ⟨x⁻¹, Or.inr rfl, (tr_inv _).trans hb.symm, ?_⟩
    have he : (x⁻¹).val - b.val =
        (x.val - b.val) + tr x • (1 : Matrix (Fin 2) (Fin 2) F) := by
      rw [tr_sum, sub_add_eq_add_sub, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    rw [he, det_add_scalar, hd, trace_sub, sub_eq_zero.mpr hb.symm, zero_add, add_zero]
    exact mul_ne_zero hx hx
  · exact ⟨x,Or.inl rfl,hb.symm,hd⟩

theorem reflected_normalizer (hx : tr x ≠ 0) (hle : cent x ≤ K)
    {j : SL(2,F)} (hj : j ∈ K) (hr : j*x = x⁻¹*j) : Reflected K := by
  intro g
  obtain ⟨a,ha,he,hd⟩ := either_inv hx (tr_conj g x)
  obtain ⟨z,hz,h⟩ := to_involution he hd
  rw [← map_inv, MulAut.conj_apply, ← mul_assoc, ← mul_assoc] at h
  have hu : a*(z*g) = (z*g)*x⁻¹ := by rw [← mul_assoc,h,inv_mul_cancel_right]
  have hw : z*g ∈ K := by
    rcases ha with ha|ha <;> subst a
    · have hh : (z*g)*j ∈ K := by
        apply hle
        rw [mem_cent, Commute, SemiconjBy, ← mul_assoc, hu, mul_assoc, ← hr, ← mul_assoc]
      simpa only [mul_inv_cancel_right] using K.mul_mem hh (K.inv_mem hj)
    · apply hle
      rw [mem_cent]
      simpa using (show Commute x⁻¹ (z*g) from hu).inv_left
  refine ⟨(z*g)⁻¹,K.inv_mem hw,?_⟩
  rw [_root_.mul_inv_rev, mul_inv_cancel_left, ← _root_.mul_inv_rev, hz, inv_one]

end TruthMines.ZetaMultiplicity.Split
