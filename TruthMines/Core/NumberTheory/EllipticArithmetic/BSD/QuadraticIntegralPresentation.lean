module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.QuadraticTwistPoints
public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.QuadraticBaseChange

/-! # Integral presentations for short Weierstrass curves and quadratic extensions -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.BSD

open NumberField WeierstrassCurve Polynomial
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.QuadraticTwist
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

/-- Every equation over a number field is related by an actual
Weierstrass coordinate change to a short equation with integral coefficients. -/
theorem exists_integral_short_model (W : WeierstrassCurve K) :
    ∃ (C : VariableChange K) (A B : 𝓞 K),
      C • W = shortWeierstrassCurve (A:K) (B:K) := by
  obtain ⟨C,a,b,hm⟩ := exists_short_model W
  obtain ⟨an,ad,had,rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) a
  obtain ⟨bn,bd,hbd,rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) b
  have had0 : (ad:K) ≠ 0 := fun h =>
    (mem_nonZeroDivisors_iff_ne_zero.mp had) (RingOfIntegers.coe_injective (by simpa using h))
  have hbd0 : (bd:K) ≠ 0 := fun h =>
    (mem_nonZeroDivisors_iff_ne_zero.mp hbd) (RingOfIntegers.coe_injective (by simpa using h))
  let u : Kˣ := Units.mk0 ((ad:K)*(bd:K)) (mul_ne_zero had0 hbd0)
  let D : VariableChange K := ⟨u⁻¹,0,0,0⟩
  refine ⟨D*C, an*ad^3*bd^4, bn*ad^6*bd^5, ?_⟩
  rw [mul_smul,hm]
  ext <;> simp [D,u,shortWeierstrassCurve,variableChange_a₁,variableChange_a₂,
    variableChange_a₃,variableChange_a₄,variableChange_a₆,Units.val_inv_eq_inv_val] <;>
    field_simp <;> ring

variable {L : Type*} [Field L] [NumberField L] [Algebra K L]

/-- Every quadratic number-field extension has a nonzero anti-invariant
square root integral over the base integers, whose square is a nonzero
base integer. This uses a denominator clearing in the actual extension. -/
theorem exists_integral_quadratic_generator (d : Module.finrank K L = 2) :
    ∃ (g : L ≃ₐ[K] L) (_ : g ≠ 1) (e : 𝓞 K) (s : 𝓞 L),
      e ≠ 0 ∧ s^2 = algebraMap (𝓞 K) (𝓞 L) e ∧ g • s = -s := by
  letI : FiniteDimensional K L := Module.finite_of_finrank_eq_succ d
  letI : Algebra.IsQuadraticExtension K L := ⟨d⟩
  letI : IsGalois K L := inferInstance
  obtain ⟨g,hg,t,c,ht0,hc0,hgt,ht⟩ := quadratic_extension_anti_fixed_sqrt (L := L) d
  obtain ⟨cn,cd,hcd,rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) c
  have hcd0 : (cd:K) ≠ 0 := fun h =>
    (mem_nonZeroDivisors_iff_ne_zero.mp hcd) (RingOfIntegers.coe_injective (by simpa using h))
  have hcn0 : cn ≠ 0 := by
    intro h
    apply hc0
    simp [h]
  let e : 𝓞 K := cn*cd
  let t' : L := algebraMap K L (cd:K)*t
  have ht' : t'^2 = algebraMap K L (e:K) := by
    dsimp [t',e]
    rw [mul_pow,ht]
    push_cast
    rw [map_div₀]
    field_simp [map_ne_zero (algebraMap K L) |>.mpr hcd0] <;> ring
  have htint : IsIntegral (𝓞 K) t' := by
    refine ⟨X^2-C e,monic_X_pow_sub_C e (by norm_num),?_⟩
    simp [ht',IsScalarTower.algebraMap_apply (𝓞 K) K L]
  have htz : IsIntegral ℤ t' := isIntegral_trans (A := 𝓞 K) t' htint
  let s : 𝓞 L := ⟨t',htz⟩
  refine ⟨g,hg,e,s,mul_ne_zero hcn0 (mem_nonZeroDivisors_iff_ne_zero.mp hcd),?_,?_⟩
  · ext
    exact ht'
  · ext
    change g t' = -t'
    simp [t',hgt]

end TruthMines.Core.NumberTheory.EllipticArithmetic.BSD
