module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Multiset.Bind
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import TruthMines.Core.NumberTheory.Arith.Place.Defs

/-! # Coefficients of unramified Rankin–Selberg Euler products

At each unramified finite place the input is the two actual multisets of
Satake eigenvalues, with their multiplicities; no bound on their norms is
assumed. This file does not assert that arbitrary local data are automorphic.
-/

@[expose] public section
noncomputable section

open scoped BigOperators ComplexOrder
open NumberField

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

/-- The formal geometric series attached to a Satake eigenvalue product. -/
def geometric (z : ℂ) : PowerSeries ℂ := PowerSeries.mk fun n => z ^ n

@[simp] theorem coeff_geometric (z : ℂ) (n : ℕ) :
    PowerSeries.coeff n (geometric z) = z ^ n := PowerSeries.coeff_mk _ _

/-- This is the reciprocal of the actual degree-one Euler denominator. -/
theorem geometric_mul_denominator (z : ℂ) :
    geometric z * (1 - PowerSeries.C z * PowerSeries.X) = 1 := by
  have h := congrArg (PowerSeries.rescale z) (PowerSeries.mk_one_mul_one_sub_eq_one (S := ℂ))
  simpa [PowerSeries.rescale_mk, PowerSeries.rescale_X, geometric, Pi.one_def] using h

/-- A product contains every pair of eigenvalues, including repeated pairs. -/
def eigenProducts (a b : Multiset ℂ) : Multiset ℂ :=
  ((a ×ˢ b) : Multiset (ℂ × ℂ)).map fun p => p.1 * star p.2

/-- Reciprocal Euler factor for the pair of local multisets. -/
def eulerSeries (a b : Multiset ℂ) : PowerSeries ℂ :=
  ((eigenProducts a b).map geometric).prod

/-- The matrix of genuine coefficients, indexed by any family of Satake data. -/
def localMatrix {ι : Type*} (a : ι → Multiset ℂ) (k : ℕ) : Matrix ι ι ℂ :=
  fun i j => PowerSeries.coeff k (eulerSeries (a i) (a j))

@[simp] private theorem constant_geometric (z : ℂ) :
    PowerSeries.constantCoeff (geometric z) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_geometric, pow_zero]

private theorem constant_product (s : Multiset ℂ) :
    PowerSeries.constantCoeff (s.map geometric).prod = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih => simpa only [Multiset.map_cons, Multiset.prod_cons, map_mul,
      constant_geometric, one_mul] using ih

@[simp] theorem constant_eulerSeries (a b : Multiset ℂ) :
    PowerSeries.constantCoeff (eulerSeries a b) = 1 := constant_product _

@[simp] theorem localMatrix_zero_apply {ι : Type*} (a : ι → Multiset ℂ) (i j : ι) :
    localMatrix a 0 i j = 1 := by
  simp [localMatrix, PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- The coefficient at a nonzero integral ideal, from its distinct prime places
and their actual multiplicities. All data at primes away from the ideal are ignored. -/
def idealMatrix {K ι : Type*} [Field K] [NumberField K]
    (a : ι → Arith.FinPlace K → Multiset ℂ) (I : Ideal (𝓞 K)) (hI : I ≠ 0) :
    Matrix ι ι ℂ := fun i j =>
  ∏ v ∈ (Ideal.finite_factors hI).toFinset,
    localMatrix (fun t => a t v) (multiplicity v.asIdeal I) i j

/-- Draft target: positive semidefiniteness at every unramified prime power. -/
def LocalPositivity (ι : Type*) [Fintype ι] : Prop :=
  ∀ (a : ι → Multiset ℂ) (k : ℕ), (localMatrix a k).PosSemidef

/-- Draft target: the unramified coefficient positivity theorem, indexed by ideals. -/
def IdealPositivity (K ι : Type*) [Field K] [NumberField K] [Fintype ι] : Prop :=
  ∀ (a : ι → Arith.FinPlace K → Multiset ℂ) (I : Ideal (𝓞 K)) (hI : I ≠ 0),
    (idealMatrix a I hI).PosSemidef

private theorem ones_posSemidef (ι : Type*) [Fintype ι] :
    (Matrix.of fun (_ _ : ι) => (1 : ℂ)).PosSemidef := by
  convert Matrix.posSemidef_vecMulVec_self_star (fun _ : ι => (1 : ℂ)) using 1
  ext i j
  simp [Matrix.vecMulVec]

private theorem prod_posSemidef {ι v : Type*} [Fintype ι] (s : Finset v)
    (m : v → Matrix ι ι ℂ) (hm : ∀ p ∈ s, (m p).PosSemidef) :
    (Matrix.of fun i j => ∏ p ∈ s, m p i j).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ones_posSemidef ι
  | insert p s hp ih =>
    have h := (hm p (Finset.mem_insert_self p s)).hadamard
      (ih fun q hq => hm q (Finset.mem_insert_of_mem hq))
    simpa only [Finset.prod_insert hp, Matrix.hadamard, Matrix.of_apply] using h

/-- Local positivity implies ideal-indexed positivity by the Schur product theorem,
applied at precisely the primes dividing the ideal. -/
theorem idealPositivity_of_local {K ι : Type*} [Field K] [NumberField K] [Fintype ι]
    (h : LocalPositivity ι) : IdealPositivity K ι := by
  intro a I hI
  apply prod_posSemidef
  exact fun v _ => h _ _

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
