module

public import TruthMines.ZetaMultiplicity.Transvections
public import TruthMines.ZetaMultiplicity.AxisOrbit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# An overgroup containing a nontrivial unipotent

After conjugating the unipotent to an upper unitriangular element, at
least one of the two perpendicular involutions still moves infinity.
They have no common eigenline. Over a prime field this generates PSL₂.
-/

@[expose] public noncomputable section

open Matrix Subgroup
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type} [Field F]

private theorem conjugate_translation {g : SL(2,F)} (ht : g.val.trace = 2) :
    ∃ (Q : SL(2,F)) (b : F), Q * upper 1 b * Q⁻¹ = g := by
  rw [trace_fin_two] at ht
  have he := det_entries g
  by_cases hc : g 1 0 = 0
  · have ha : g 0 0 = 1 := by
      rw [hc, mul_zero] at he
      apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      linear_combination g 0 0 * ht - he
    have hd : g 1 1 = 1 := by linear_combination ht - ha
    refine ⟨1, g 0 1, ?_⟩
    rw [one_mul, inv_one, mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upper, ha, hc, hd]
  let Q : SL(2,F) := ⟨!![g 0 0 - 1, -(g 1 0)⁻¹; g 1 0, 0], by simp [hc]⟩
  refine ⟨Q, -(g 1 0)⁻¹, ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  change Q.val * (upper 1 _).val = g.val * Q.val
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two] <;> simp [Q, upper, hc]
  · linear_combination -g 0 0 * ht + he
  · ring
  · linear_combination -g 1 0 * ht

private theorem fixed_infinity {i : Fˣ} (hi : (i : F)^2 = -1) (h₂ : (2 : F) ≠ 0)
    (Q : SL(2,F)) :
    (Q⁻¹ * J F * Q) 1 0 ≠ 0 ∨ (Q⁻¹ * upper i 0 * Q) 1 0 ≠ 0 := by
  by_contra! h
  obtain ⟨u, hu⟩ := upper_of_zero h.1
  obtain ⟨w, hw⟩ := upper_of_zero h.2
  rw [mul_assoc, inv_mul_eq_iff_eq_mul] at hu hw
  have a := congrArg (fun m : SL(2,F) => m.val 0 0) hu
  have b := congrArg (fun m : SL(2,F) => m.val 1 0) hu
  have c := congrArg (fun m : SL(2,F) => m.val 0 0) hw
  have d := congrArg (fun m : SL(2,F) => m.val 1 0) hw
  simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at a b c d
  simp [J, form, upper, inv_i hi] at a b c d
  have hn : Q 0 0 ≠ 0 := by
    intro hz
    have he := det_entries Q
    simp [a, hz] at he
  have h₁ : Q 1 0 ≠ 0 := by rw [a]; exact mul_ne_zero hn u.ne_zero
  have e₁ : (i : F) = w := by apply mul_right_cancel₀ hn; rw [c, mul_comm]
  have e₂ : -(i : F) = w := by apply mul_right_cancel₀ h₁; rw [neg_mul, d, mul_comm]
  apply mul_ne_zero h₂ i.ne_zero
  linear_combination e₁ - e₂

variable [Fintype F] {H L : Subgroup PSL(2,F)}

theorem Tetrahedral.full_of_unipotent (h : Tetrahedral H) (hle : H ≤ L)
    (hp : (Fintype.card F).Prime) (hq : Fintype.card F % 2 = 1)
    {g : SL(2,F)} (hg : proj F g ∈ L) (hne : proj F g ≠ 1) (hz : (direction g).det = 0) :
    L = ⊤ := by
  rw [direction_det, sub_eq_zero] at hz
  obtain ⟨g, ht, hg, hne⟩ : ∃ a : SL(2,F), a.val.trace = 2 ∧ proj F a ∈ L ∧ proj F a ≠ 1 := by
    rcases eq_or_eq_neg_of_sq_eq_sq g.val.trace 2 (by rw [← hz]; ring) with e | e
    · exact ⟨g, e, hg, hne⟩
    · exact ⟨-g, by simp [e], by rwa [proj_neg], by rwa [proj_neg]⟩
  obtain ⟨Q, b, he⟩ := conjugate_translation ht
  let f := (proj F).comp (MulAut.conj Q).toMonoidHom
  let K := L.comap f
  have hb : b ≠ 0 := by
    intro hb
    rw [hb, upper_one, mul_one, mul_inv_cancel] at he
    exact hne (by rw [← he, map_one])
  have hm : upper 1 b ∈ K := by
    change proj F (Q * upper 1 b * Q⁻¹) ∈ L
    rwa [he]
  have hv := all_translations hp hb hm
  obtain ⟨i, r, hi, _, _, rfl⟩ := h
  rw [tetra, sup_le_iff, sup_le_iff, zpowers_le, zpowers_le, zpowers_le] at hle
  have hin (x : SL(2,F)) (hx : proj F x ∈ L) : Q⁻¹ * x * Q ∈ K := by
    change proj F (Q * (Q⁻¹ * x * Q) * Q⁻¹) ∈ L
    simpa [mul_assoc] using hx
  have htop : K = ⊤ := by
    rcases fixed_infinity hi (two_ne hq) Q with e | e
    · exact generated_by_translations hv (hin _ hle.1.1) e
    · exact generated_by_translations hv (hin _ hle.1.2) e
  have hs : Function.Surjective (proj F) := QuotientGroup.mk'_surjective _
  apply Subgroup.comap_injective (show Function.Surjective f from hs.comp (MulAut.conj Q).surjective)
  rw [Subgroup.comap_top]
  exact htop

end TruthMines.ZetaMultiplicity.Odd
