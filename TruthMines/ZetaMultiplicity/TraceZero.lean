module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Trace-zero conjugacy in dimension two

For a field of size congruent to three modulo four the polynomial
`X² + 1` is irreducible. A sum of two squares allows us to choose a
conjugating matrix of determinant exactly one.
-/

@[expose] public noncomputable section

open Matrix
open scoped MatrixGroups

namespace TruthMines.ZetaMultiplicity.Odd

variable {F : Type*} [Field F] [Fintype F]

theorem nonsquare (hq : Fintype.card F % 4 = 3) : ¬ IsSquare (-1 : F) :=
  fun h => FiniteField.isSquare_neg_one_iff.mp h hq

theorem signs_ne (hq : Fintype.card F % 4 = 3) : (-1 : F) ≠ 1 :=
  fun h => nonsquare hq ⟨1, by rw [mul_one, h]⟩

theorem squares (hq : Fintype.card F % 4 = 3) (z : F) : ∃ x y : F, x^2 + y^2 = z := by
  classical
  by_cases hz : IsSquare z
  · obtain ⟨x, rfl⟩ := hz
    exact ⟨x, 0, by simp [sq]⟩
  have hn : z ≠ 0 := by rintro rfl; exact hz ⟨0, by simp⟩
  have he : IsSquare (-z) := by
    apply (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr hn)).mp
    rw [← neg_one_mul, map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr (nonsquare hq),
      quadraticChar_neg_one_iff_not_isSquare.mpr hz]
    norm_num
  obtain ⟨w, hw⟩ := he
  have : NeZero (ringChar F) := ⟨CharP.ringChar_ne_zero_of_finite F⟩
  obtain ⟨a, b, hab⟩ := CharP.sq_add_sq F (ringChar F) (-1)
  push_cast at hab
  refine ⟨(a : F) * w, (b : F) * w, ?_⟩
  rw [mul_pow, mul_pow, ← add_mul, hab, neg_one_mul, sq, ← hw, neg_neg]

omit [Fintype F] in
def form (a b c : F) (h : a^2 + b*c = -1) : SL(2, F) :=
  ⟨!![a,b;c,-a], by simp only [det_fin_two_of]; linear_combination -h⟩

variable (F) in
def J : SL(2, F) := form 0 1 (-1) (by simp)

theorem form_conj (hq : Fintype.card F % 4 = 3)
    {a b c : F} (h : a^2 + b*c = -1) : IsConj (J F) (form a b c h) := by
  have hc : c ≠ 0 := by
    rintro rfl
    simp only [mul_zero, add_zero, sq] at h
    exact nonsquare hq ⟨a, h.symm⟩
  obtain ⟨x, y, he⟩ := squares hq (-c)⁻¹
  let g : SL(2, F) := ⟨!![x + a*y, y - a*x; c*y, -c*x], by
    simp only [det_fin_two_of]
    linear_combination -c * he + mul_inv_cancel₀ (neg_ne_zero.mpr hc)⟩
  refine ⟨toUnits g, ?_⟩
  change g * J F = form a b c h * g
  apply Subtype.ext
  change g.val * (J F).val = (form a b c h).val * g.val
  ext i j
  fin_cases i <;> fin_cases j <;> simp [g, J, form]
  · linear_combination -y * h
  · linear_combination x * h
  · ring
  · ring

end TruthMines.ZetaMultiplicity.Odd
