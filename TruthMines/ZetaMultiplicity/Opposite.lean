module

public import TruthMines.ZetaMultiplicity.SubfieldMaximal
import all TruthMines.ZetaMultiplicity.SplitTorus
import all TruthMines.ZetaMultiplicity.StronglyReal
import Mathlib.Tactic.FieldSimp

/-!
# Opposite root groups determine a field

Normalize one translation to parameter one and a second fixed line
to zero. If the subgroup contains the Weyl element w(t) and the
translation u(a²), then w(at) belongs to the subgroup. Indeed the
square of w(at)u(a²) is w(t)u(1)w(t)u(a²), and w(at)u(a²) has odd
order. Thus the group contains the diagonal of parameter a. This
gives closure under multiplication for the translation parameters.
-/

@[expose] public noncomputable section

open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    {K : Subgroup SL(2,F)} {t : Fˣ} (hu : upper 1 1 ∈ K) (hw : anti t ∈ K)

omit [Fintype F] in
theorem lower_identity (a t : Fˣ) :
    anti (a*t) * upper 1 ((a : F)^2) * anti (a*t) = anti t * upper 1 1 * anti t := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    simp [anti, upper, CharTwo.neg_eq] <;> field_simp

include hu hw

theorem diag_of_square (a : Fˣ) (ha : upper 1 ((a : F)^2) ∈ K) : upper a 0 ∈ K := by
  let v : SL(2,F) := anti (a*t) * upper 1 ((a : F)^2)
  have he : v.val 0 0 ≠ v.val 1 1 := by
    simp only [v, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [anti,upper]
  have hv : v ∈ K := by
    apply of_square he
    unfold v
    rw [← mul_assoc, lower_identity]
    exact K.mul_mem (K.mul_mem (K.mul_mem hw hu) hw) ha
  have hh : anti (a*t) ∈ K := by
    simpa [v] using K.mul_mem hv (K.inv_mem ha)
  have h := K.mul_mem hh hw
  rwa [anti_mul, mul_inv_cancel_right, show -a = a from Units.ext (CharTwo.neg_eq _)] at h

theorem opposite_mul {x y : F} (hx : upper 1 x ∈ K) (hy : upper 1 y ∈ K) :
    upper 1 (x*y) ∈ K := by
  by_cases hn : x = 0
  · simp [hn,upper_one]
  have hs : Function.Surjective (fun t : F => t^2) := by
    refine Finite.surjective_of_injective fun a b he => ?_
    exact (eq_or_eq_neg_of_sq_eq_sq a b he).elim id (fun e => e.trans (CharTwo.neg_eq _))
  obtain ⟨a,ha⟩ := hs x
  change a^2 = x at ha
  have hz : a ≠ 0 := by intro h; apply hn; rw [← ha,h]; simp
  rw [← ha] at hx ⊢
  exact trans_scale (diag_of_square hu hw (Units.mk0 a hz) hx) hy

theorem opposite_inv {x : F} (hx : upper 1 x ∈ K) : upper 1 x⁻¹ ∈ K := by
  by_cases hn : x = 0
  · simp [hn,upper_one]
  let A := {z : F // upper 1 z ∈ K}
  let f : A → A := fun z => ⟨x*z.val,opposite_mul hu hw hx z.prop⟩
  have hi : Function.Injective f :=
    fun _ _ he => Subtype.ext (mul_left_cancel₀ hn (congrArg Subtype.val he))
  obtain ⟨z,hz⟩ := Finite.surjective_of_injective hi ⟨1,hu⟩
  have he : x*z.val = 1 := congrArg Subtype.val hz
  rw [inv_eq_of_mul_eq_one_right he]
  exact z.prop

def oppositeField (hu : upper 1 1 ∈ K) (hw : anti t ∈ K) : Subfield F where
  carrier := {x | upper 1 x ∈ K}
  zero_mem' := by change upper (1 : Fˣ) 0 ∈ K; simp [upper_one]
  one_mem' := hu
  add_mem' := by
    intro a b ha hb
    change upper 1 (a+b) ∈ K
    simpa [upper_mul, add_comm] using K.mul_mem (show upper 1 a ∈ K from ha)
      (show upper 1 b ∈ K from hb)
  neg_mem' := by intro x h; rw [CharTwo.neg_eq]; exact h
  mul_mem' := fun ha hb => opposite_mul hu hw ha hb
  inv_mem' := fun _ h => opposite_inv hu hw h

theorem opposite_diag {a : Fˣ} (ha : (a : F) ∈ oppositeField hu hw) : upper a 0 ∈ K :=
  diag_of_square hu hw a ((oppositeField hu hw).pow_mem ha _)

end TruthMines.ZetaMultiplicity.Split
