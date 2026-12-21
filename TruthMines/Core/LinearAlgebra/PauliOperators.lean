module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Data.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Pauli matrices and finite product operators

The matrix entries of a tensor product on a finite configuration space are
products of the corresponding local entries. The factorization is shared by
the spin-chain and Pauli-word models. The single-qubit matrices use the order
identity, X, Y, Z, including the usual sign of Y.
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace TruthMines.Core

/-- The unnormalized `I, X, Y, Z` matrices in the computational basis. -/
def pauliMatrix (a : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; 0, 1], !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]] a

theorem pauliMatrix_zero : pauliMatrix 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliMatrix, Matrix.one_apply]

theorem pauliMatrix_conjTranspose (a : Fin 4) : (pauliMatrix a)ᴴ = pauliMatrix a := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [pauliMatrix]

theorem pauliMatrix_sq (a : Fin 4) : pauliMatrix a * pauliMatrix a = 1 := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [pauliMatrix, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I, Matrix.one_apply]

theorem pauliMatrix_trace_of_ne_zero {a : Fin 4} (ha : a ≠ 0) :
    (pauliMatrix a).trace = 0 := by
  fin_cases a <;> simp_all [pauliMatrix, Matrix.trace, Fin.sum_univ_two]

/-- Trace orthogonality of the four Pauli matrices, each of squared norm two. -/
theorem pauliMatrix_trace_mul (a b : Fin 4) :
    (pauliMatrix a * pauliMatrix b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [pauliMatrix, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

section ProductOperator

variable {ι : Type*} {d : ι → Type*} [Fintype ι] {R : Type*}

/-- Finite tensor product of local matrices, indexed by dependent configurations. -/
def productOperator [CommMonoid R] (f : (i : ι) → Matrix (d i) (d i) R) :
    Matrix ((i : ι) → d i) ((i : ι) → d i) R :=
  Matrix.of fun x y => ∏ i, f i (x i) (y i)

@[simp] theorem productOperator_apply [CommMonoid R]
    (f : (i : ι) → Matrix (d i) (d i) R) (x y : (i : ι) → d i) :
    productOperator f x y = ∏ i, f i (x i) (y i) := rfl

theorem productOperator_mul [DecidableEq ι] [CommSemiring R] [∀ i, Fintype (d i)]
    (f g : (i : ι) → Matrix (d i) (d i) R) :
    productOperator f * productOperator g = productOperator (fun i => f i * g i) := by
  ext x y
  simp only [productOperator_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := d) (fun i j => f i (x i) j * g i j (y i))).symm

theorem productOperator_conjTranspose [CommMonoid R] [StarMul R]
    (f : (i : ι) → Matrix (d i) (d i) R) :
    (productOperator f)ᴴ = productOperator (fun i => (f i)ᴴ) := by
  ext x y
  simp [Matrix.conjTranspose_apply, star_prod]

theorem productOperator_trace [DecidableEq ι] [CommSemiring R] [∀ i, Fintype (d i)]
    (f : (i : ι) → Matrix (d i) (d i) R) :
    (productOperator f).trace = ∏ i, (f i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, productOperator_apply]
  exact (Fintype.prod_sum (κ := d) (fun i j => f i j j)).symm

theorem productOperator_one [CommSemiring R] [∀ i, DecidableEq (d i)] :
    productOperator (fun i => (1 : Matrix (d i) (d i) R)) = 1 := by
  ext x y
  simp [Matrix.one_apply, Fintype.prod_boole, funext_iff]

end ProductOperator

end TruthMines.Core
