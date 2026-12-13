module

public import TruthMines.MahlerPeriods.Disjoint
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Algebraic independence over periods

The monomials in an algebraically independent family are linearly
independent. They belong to the same field as the family, so we can
apply the transfer theorem to the whole collection of monomials.
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods

open Core.NumberTheory.Transcendence MvPolynomial

variable {I : Type} {y : I → ℂ}

private theorem monomials_iff (K : Type) [Field K] [Algebra K ℂ] :
    AlgebraicIndependent K y ↔
      LinearIndependent K (fun a : I →₀ ℕ => a.prod fun i n => y i ^ n) := by
  let f := (aeval (R := K) y).toLinearMap
  let b := basisMonomials I K
  have he : f ∘ b = (fun a : I →₀ ℕ => a.prod fun i n => y i ^ n) := by
    funext a
    simp [f, b, coe_basisMonomials, aeval_monomial]
  rw [← he, algebraicIndependent_iff_injective_aeval]
  exact ⟨fun h => b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr h),
    fun h => LinearMap.injective_of_linearIndependent b.span_eq h⟩

theorem period_algebraicIndependent (h : ∀ i, y i ∈ approximationField)
    (hy : AlgebraicIndependent qbar y) : AlgebraicIndependent Curves.periodField y := by
  rw [monomials_iff] at hy ⊢
  apply period_linearIndependent _ hy
  intro a
  exact approximationField.prod_mem (fun i _ => approximationField.pow_mem (h i) (a i))

theorem period_transcendental {z : ℂ} (h : z ∈ approximationField)
    (hz : Transcendental qbar z) : Transcendental Curves.periodField z := by
  rw [← algebraicIndependent_unique_type_iff (x := fun _ : Unit => z)] at hz ⊢
  exact period_algebraicIndependent (fun _ => h) hz

end TruthMines.MahlerPeriods
