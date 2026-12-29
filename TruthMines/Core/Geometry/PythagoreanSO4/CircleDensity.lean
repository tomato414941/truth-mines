module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The irrational Pythagorean rotation

The exact unit complex number `(3 + 4i)/5` has infinite order:
a hypothetical root of unity and its inverse would both be integral
over the integers, whereas their sum is the nonintegral rational `6/5`.
The native dense-subgroup theorem for the additive circle therefore gives
density of its integer powers (the circle case of Kronecker density).
-/

@[expose] public section

noncomputable section

open Complex Metric
open scoped Real

namespace TruthMines.Core.Geometry.PythagoreanSO4

/-- The complex 3-4-5 rotation. -/
def pythagoreanComplex : ℂ := ⟨3/5, 4/5⟩

theorem pythagoreanComplex_norm : ‖pythagoreanComplex‖ = 1 := by
  have h : Complex.normSq pythagoreanComplex = 1 := by
    norm_num [pythagoreanComplex, Complex.normSq_apply]
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg pythagoreanComplex]

/-- The actual element of the native unit circle. -/
def pythagoreanCircle : Circle :=
  ⟨pythagoreanComplex, mem_sphere_zero_iff_norm.2 pythagoreanComplex_norm⟩

theorem coe_pythagoreanCircle : (pythagoreanCircle : ℂ) = pythagoreanComplex := rfl

theorem pythagoreanCircle_re : (pythagoreanCircle : ℂ).re = 3/5 := rfl

theorem pythagoreanCircle_im : (pythagoreanCircle : ℂ).im = 4/5 := rfl

theorem pythagoreanCircle_inv_re : ((pythagoreanCircle⁻¹ : Circle) : ℂ).re = 3/5 := by
  rw [Circle.coe_inv_eq_conj]
  rfl

theorem pythagoreanCircle_inv_im : ((pythagoreanCircle⁻¹ : Circle) : ℂ).im = -(4/5) := by
  rw [Circle.coe_inv_eq_conj]
  rfl

/-- No positive power of the rational Pythagorean rotation is the identity. -/
theorem pythagoreanCircle_pow_ne_one (n : ℕ) (hn : 0 < n) :
    pythagoreanCircle ^ n ≠ 1 := by
  intro h
  have hc : (pythagoreanCircle : ℂ) ^ n = 1 := by
    simpa using congrArg (fun z : Circle ↦ (z : ℂ)) h
  have hci : (pythagoreanCircle : ℂ)⁻¹ ^ n = 1 := by
    rw [inv_pow, hc, inv_one]
  have hint : IsIntegral ℤ (pythagoreanCircle : ℂ) :=
    IsIntegral.of_pow hn (by rw [hc]; exact isIntegral_one)
  have hinv : IsIntegral ℤ (pythagoreanCircle : ℂ)⁻¹ :=
    IsIntegral.of_pow hn (by rw [hci]; exact isIntegral_one)
  have hs : (pythagoreanCircle : ℂ) + (pythagoreanCircle : ℂ)⁻¹ =
      ((6/5 : ℚ) : ℂ) := by
    rw [← Circle.coe_inv, Circle.coe_inv_eq_conj, coe_pythagoreanCircle]
    apply Complex.ext <;> norm_num [pythagoreanComplex]
  have hq : IsIntegral ℤ ((6/5 : ℚ) : ℂ) := hs ▸ hint.add hinv
  have hrat : IsIntegral ℤ (6/5 : ℚ) := isIntegral_ratCast_iff.mp hq
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hrat
  have hm' : (m : ℚ) = 6/5 := hm
  have hm2 : (5 : ℚ) * m = 6 := by linarith
  have hmZ : (5 : ℤ) * m = 6 := by exact_mod_cast hm2
  omega

/-- The actual integer powers of the Pythagorean rotation are dense in
the native circle, without an assumed irrationality hypothesis. -/
theorem denseRange_pythagoreanCircle_zpow :
    DenseRange (fun n : ℤ ↦ pythagoreanCircle ^ n) := by
  let T : ℝ := 2 * Real.pi
  let : Fact (0 < T) := ⟨by dsimp [T]; positivity⟩
  have hT : T ≠ 0 := (Fact.out : 0 < T).ne'
  let e := AddCircle.homeomorphCircle hT
  let a : AddCircle T := e.symm pythagoreanCircle
  have ha : AddCircle.toCircle a = pythagoreanCircle := by
    rw [← AddCircle.homeomorphCircle_apply hT]
    exact e.apply_symm_apply pythagoreanCircle
  have horder : addOrderOf a = 0 := by
    rw [addOrderOf_eq_zero_iff']
    intro n hn hn0
    apply pythagoreanCircle_pow_ne_one n hn
    have hh := congrArg (@AddCircle.toCircle T) hn0
    simpa [AddCircle.toCircle_nsmul, ha] using hh
  have hd : DenseRange (fun n : ℤ ↦ n • a) :=
    AddCircle.denseRange_zsmul_iff.mpr horder
  have hsurj : Function.Surjective (@AddCircle.toCircle T) := by
    intro z
    refine ⟨e.symm z, ?_⟩
    rw [← AddCircle.homeomorphCircle_apply hT]
    exact e.apply_symm_apply z
  simpa only [Function.comp_def, AddCircle.toCircle_zsmul, ha] using
    hsurj.denseRange.comp hd AddCircle.continuous_toCircle

end TruthMines.Core.Geometry.PythagoreanSO4

end
