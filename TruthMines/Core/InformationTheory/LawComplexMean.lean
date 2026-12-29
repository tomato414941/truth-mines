module

public import TruthMines.Core.InformationTheory.FiniteEntropy
public import TruthMines.Core.Analysis.ComplexDirection

/-!
# Complex expectation and exact real-test projection for finite laws

Use the existing finite law and its real mean on the real and imaginary
coordinates. A separating complex test bounded on both supports can be
rotated to give a real test bounded everywhere by one, preserving exactly
its complex mean gap after scaling. This is the common argument previously
proved independently in MatrixTrace and CircularTrace.
-/

@[expose] public section

noncomputable section
open Finset Real
open scoped ComplexConjugate

namespace TruthMines.Core.InformationTheory.Law

open TruthMines.Core.Analysis.ComplexDirection

variable {Ω : Type} [Fintype Ω] (p : Law Ω)

/-- Expectation of a complex function under the existing finite law. -/
def complexMean (f : Ω → ℂ) : ℂ :=
  ⟨p.mean (fun a => (f a).re), p.mean (fun a => (f a).im)⟩

lemma complexMean_eq_sum (f : Ω → ℂ) :
    p.complexMean f = ∑ a, (p.w a : ℂ)*f a := by
  apply Complex.ext <;> simp [complexMean, mean, Complex.re_sum, Complex.im_sum]

lemma complexMean_add (f g : Ω → ℂ) :
    p.complexMean (fun a => f a + g a) = p.complexMean f + p.complexMean g := by
  apply Complex.ext <;> simp [complexMean, p.add]

lemma complexMean_sub (f g : Ω → ℂ) :
    p.complexMean (fun a => f a - g a) = p.complexMean f - p.complexMean g := by
  apply Complex.ext <;> simp [complexMean, p.sub]

lemma complexMean_mul (z : ℂ) (f : Ω → ℂ) :
    p.complexMean (fun a => z*f a) = z*p.complexMean f := by
  apply Complex.ext <;> simp [complexMean, Complex.mul_re, Complex.mul_im, p.add, p.sub, p.mul]

@[simp] lemma complexMean_const (z : ℂ) : p.complexMean (fun _ => z) = z := by
  apply Complex.ext <;> simp [complexMean]

lemma complexMean_real (f : Ω → ℝ) :
    p.complexMean (fun a => (f a : ℂ)) = (p.mean f : ℂ) := by
  apply Complex.ext <;> simp [complexMean]

lemma complexMean_norm (f : Ω → ℂ) : ‖p.complexMean f‖ ≤ p.mean (fun a => ‖f a‖) := by
  rw [complexMean_eq_sum, mean]
  refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun a _ => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (p.nonneg a)]

/-- Rotate a complex expectation gap onto the real axis. The global clipping
does not alter either mean, since the original bounds are only required at
points of positive mass. -/
lemma exists_real_test_of_complex_gap (q : Law Ω) {f : Ω → ℂ} {B : ℝ}
    (hB : 0 < B) (hp : ∀ a, 0 < p.w a → ‖f a‖ ≤ B)
    (hq : ∀ a, 0 < q.w a → ‖f a‖ ≤ B)
    (hg : 0 < ‖p.complexMean f - q.complexMean f‖) :
    ∃ T : Ω → ℝ, (∀ a, |T a| ≤ 1) ∧
      p.mean T - q.mean T = B⁻¹ * ‖p.complexMean f - q.complexMean f‖ := by
  let z := p.complexMean f - q.complexMean f
  let v := conj (NormedSpace.normalize z)
  have hunit : ‖NormedSpace.normalize z‖ = 1 :=
    NormedSpace.norm_normalize (norm_pos_iff.mp hg)
  have hv : ‖v‖ = 1 := (Complex.norm_conj _).trans hunit
  have hz : v * z = (‖z‖:ℂ) := by
    calc
      _ = v * ((‖z‖:ℂ) * NormedSpace.normalize z) := by rw [norm_mul_normalize]
      _ = _ := by rw [mul_left_comm,show v * NormedSpace.normalize z = 1 from conj_mul_unit hunit,mul_one]
  let T (a : Ω) := if ‖f a‖ ≤ B then B⁻¹ * (v*f a).re else 0
  have he (r : Law Ω) (hr : ∀ a, 0 < r.w a → ‖f a‖ ≤ B) :
      r.mean T = B⁻¹ * (v*r.complexMean f).re := by
    rw [show r.mean T = r.mean (fun a => B⁻¹ * (v*f a).re) from r.congr
      (fun a ha => ite_eq_left (hr a ha))]
    rw [r.mul, ← r.complexMean_mul]
    rfl
  refine ⟨T, fun a => ?_, ?_⟩
  · unfold T
    split
    next ha =>
      rw [abs_mul, abs_of_pos (inv_pos.mpr hB)]
      refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (inv_nonneg.mpr hB.le)).trans ?_
      rw [norm_mul,hv,one_mul]
      exact (mul_le_mul_of_nonneg_left ha (inv_nonneg.mpr hB.le)).trans_eq (inv_mul_cancel₀ hB.ne')
    simp
  rw [he p hp,he q hq,←mul_sub,←Complex.sub_re,←mul_sub,hz,Complex.ofReal_re]

end TruthMines.Core.InformationTheory.Law
