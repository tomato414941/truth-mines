module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The support functional exposing the root-class preserving matchings. -/

public section

open scoped BigOperators

namespace MerikoskiVirtanenProductCoefficients

/-- The linearized support deficit is half the total squared class displacement. -/
theorem twice_exposure {ι : Type*} [Fintype ι] (f : ι → ℂ) (σ : Equiv.Perm ι) :
    2 * ∑ i, (star (f i) * (f i - f (σ i))).re = ∑ i, ‖f i - f (σ i)‖ ^ 2 := by
  have he (i : ι) : 2 * (star (f i) * (f i - f (σ i))).re =
      ‖f i - f (σ i)‖ ^ 2 + (‖f i‖ ^ 2 - ‖f (σ i)‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
    ring
  rw [Finset.mul_sum]
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Equiv.sum_comp σ (fun i => ‖f i‖ ^ 2)]
  ring

/-- A permutation moving at least one class has strictly positive exposure. -/
theorem exposure_pos_of_moves {ι : Type*} [Fintype ι] (f : ι → ℂ) (σ : Equiv.Perm ι)
    (hm : ∃ i, f i ≠ f (σ i)) :
    0 < ∑ i, (star (f i) * (f i - f (σ i))).re := by
  obtain ⟨i, hi⟩ := hm
  have h : 0 < ∑ j, ‖f j - f (σ j)‖ ^ 2 :=
    Finset.sum_pos' (fun j _ => sq_nonneg ‖f j - f (σ j)‖)
      ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hi))⟩
  linarith [twice_exposure f σ]

end MerikoskiVirtanenProductCoefficients
