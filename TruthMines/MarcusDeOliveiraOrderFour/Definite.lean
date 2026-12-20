module

public import TruthMines.MarcusDeOliveiraOrderFour.Pencil
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Positive and negative index bounds for the determinant lift

The first row of a complex two-by-two matrix is only four real coordinates.
On its kernel the determinant vanishes. This bounds dimensions of definite
subspaces rather than merely bounding the rank of a real part.
-/

@[expose] public section
namespace TruthMines.MarcusDeOliveiraOrderFour
open Matrix
variable {ι : Type*} [Fintype ι]

def combineSpins (z : ι → Spin) (x : ι → ℝ) : Spin :=
  fun k => ∑ i, (x i : ℂ) * z i k

def gramValue (η : ℂ) (z : ι → Spin) (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * x j * realGram η z i j

theorem combine_polar (z : ι → Spin) (x : ι → ℝ) :
    polarDet (combineSpins z x) (combineSpins z x) =
      ∑ i, ∑ j, ((x i : ℂ) * (x j : ℂ)) * polarDet (z i) (z j) := by
  classical
  unfold polarDet combineSpins
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem gramValue_eq (η : ℂ) (z : ι → Spin) (x : ι → ℝ) :
    gramValue η z x = 2 * (η * det₂ (combineSpins z x)).re := by
  have hs : ∀ f : ι → ℂ, (∑ i, f i).re = ∑ i, (f i).re := fun f =>
    map_sum Complex.reAddGroupHom f _
  calc
    _ = (η * ∑ i, ∑ j, ((x i : ℂ) * (x j : ℂ)) * polarDet (z i) (z j)).re := by
      simp only [gramValue, realGram, Matrix.of_apply, Finset.mul_sum, hs]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp [Complex.mul_re, Complex.mul_im]
      ring
    _ = _ := by
      rw [← combine_polar, polarDet_self]
      simp [Complex.mul_re, Complex.mul_im]
      ring

def firstRowMap (z : ι → Spin) : (ι → ℝ) →ₗ[ℝ] Fin 4 → ℝ where
  toFun x := ![(combineSpins z x 0).re, (combineSpins z x 0).im,
    (combineSpins z x 1).re, (combineSpins z x 1).im]
  map_add' x y := by
    have ha (k : Fin 4) : combineSpins z (x+y) k =
        combineSpins z x k + combineSpins z y k := by
      simp [combineSpins, add_mul, Finset.sum_add_distrib]
    funext k
    fin_cases k <;> simp [ha]
  map_smul' r x := by
    have ha (k : Fin 4) : combineSpins z (r • x) k =
        (r:ℂ) * combineSpins z x k := by
      simp [combineSpins, Finset.mul_sum, smul_eq_mul, mul_assoc]
    funext k
    fin_cases k <;> simp [ha, Complex.mul_re, Complex.mul_im]

theorem gramValue_eq_zero_of_firstRow (η : ℂ) (z : ι → Spin) (x : ι → ℝ)
    (hx : firstRowMap z x = 0) : gramValue η z x = 0 := by
  have h₀ : combineSpins z x 0 = 0 := by
    apply Complex.ext
    · simpa [firstRowMap] using congrFun hx 0
    · simpa [firstRowMap] using congrFun hx 1
  have h₁ : combineSpins z x 1 = 0 := by
    apply Complex.ext
    · simpa [firstRowMap] using congrFun hx 2
    · simpa [firstRowMap] using congrFun hx 3
  simp [gramValue_eq, det₂, h₀, h₁]

/-- Applies to every positive or negative definite subspace and, more generally,
to every subspace containing no nonzero null vector of the real Gram form. -/
theorem definite_finrank_le_four (η : ℂ) (z : ι → Spin) (W : Submodule ℝ (ι → ℝ))
    (hw : ∀ x ∈ W, x ≠ 0 → gramValue η z x ≠ 0) :
    Module.finrank ℝ W ≤ 4 := by
  let f := (firstRowMap z).comp W.subtype
  have hf : Function.Injective f := by
    intro u v huv
    have h₀ : f (u-v) = 0 := by rw [map_sub, huv, sub_self]
    apply sub_eq_zero.mp
    apply Subtype.ext
    change ((u-v : W) : ι → ℝ) = 0
    by_contra hne
    exact hw (u-v) (u-v).property hne (gramValue_eq_zero_of_firstRow η z (u-v) h₀)
  simpa using LinearMap.finrank_le_finrank_of_injective hf

/-- The same four-direction bound now concerns the actual 24 vertex heights,
rather than an arbitrary Gram matrix whose relation to those heights is unknown. -/
theorem projectedPencil_definite_finrank_le_four (a b : Quartet) (η : ℂ)
    (h : quartetWeight a * quartetWeight b ≠ 0) (W : Submodule ℝ (Grid → ℝ))
    (hw : ∀ x ∈ W, x ≠ 0 → (∑ i, ∑ j, x i * x j *
      projectedPencil η (differenceProducts a b) i j) ≠ 0) : Module.finrank ℝ W ≤ 4 := by
  rw [projectedPencil_eq_realGram a b η h] at hw
  exact definite_finrank_le_four _ _ W hw

end TruthMines.MarcusDeOliveiraOrderFour
