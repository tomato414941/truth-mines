module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# A quadratic test for trace vectors

For a mean-zero vector on a finite group, testing a reduced permutation
trace against the vector and its translates gives a sum of squares. A
linear relation on the traces thus transfers vanishing conditions on
the individual linear forms.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

variable {G J : Type} [Group G] [Fintype G] [Fintype J]

/-- Test the matrix with entries w(h g⁻¹) on a rational vector. -/
def energy (t : G → ℚ) : (G → ℚ) →ₗ[ℚ] ℚ :=
  ∑ z : G × G, (t z.1 * t z.2) • LinearMap.proj (R := ℚ) (φ := fun _ => ℚ) (z.2 * z.1⁻¹)

theorem energy_iff {t : G → ℚ} (ht : ∑ g, t g = 0)
    {w : G → ℚ} {b : J → ℚ} (hb : ∀ i, 0 < b i) {u : J → G → ℚ}
    (hw : ∀ g h, w (h*g⁻¹) + 1 = ∑ i, b i * (u i g * u i h)) :
    energy t w = 0 ↔ ∀ i, ∑ g, t g * u i g = 0 := by
  let R (i) := ∑ g, t g * u i g
  have he : energy t w = ∑ i, b i * (R i)^2 := by
    have hz : (∑ z : G × G, t z.1 * t z.2) = 0 := by
      rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, ht, mul_zero]
    calc
      _ = ∑ z : G × G, t z.1 * t z.2 * (w (z.2 * z.1⁻¹) + 1) := by
        simp only [energy, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
          smul_eq_mul, mul_add, mul_one, Finset.sum_add_distrib, hz, add_zero]
      _ = ∑ z : G × G, ∑ i, t z.1 * t z.2 * (b i * (u i z.1 * u i z.2)) := by
        simp_rw [hw, Finset.mul_sum]
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold R
        rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun h _ => by ring
  rw [he, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hb i).le (sq_nonneg _))]
  exact ⟨fun h i => sq_eq_zero_iff.mp ((mul_eq_zero.mp (h i (Finset.mem_univ _))).resolve_left
    (hb i).ne'),fun h i _ => by rw [show R i = 0 from h i, zero_pow (by decide : 2 ≠ 0), mul_zero]⟩

end TruthMines.RegulatorFields
