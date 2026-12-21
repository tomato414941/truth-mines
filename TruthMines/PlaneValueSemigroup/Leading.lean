import TruthMines.PlaneValueSemigroup.Defs

/-!
# The logarithmic bracket at a leading monomial

Multiplication by the product of the variables keeps all exponents nonnegative.
The determinant of the leading exponents is exactly the coefficient multiplier at
the sum of those exponents.
-/

noncomputable section

namespace TruthMines.PlaneValueSemigroup

open TruthMines.JacobianConjecture MvPolynomial
open scoped MonomialOrder

variable {K : Type*} [Field K] {P Q : Plane K}

/-- The Jacobian with the exponents shifted by (1,1). -/
def logJ (P Q : Plane K) : Plane K := X 0 * X 1 * jacobianBracket P Q

@[simp] theorem logJ_zero_right (P : Plane K) : logJ P 0 = 0 := by
  simp [logJ, jacobianBracket]

@[simp] theorem logJ_C_right (P : Plane K) (c : K) : logJ P (C c) = 0 := by
  simp [logJ, jacobianBracket]

@[simp] theorem logJ_one_right (P : Plane K) : logJ P 1 = 0 := by
  simp [logJ, jacobianBracket]

@[simp] theorem logJ_self (P : Plane K) : logJ P P = 0 := by simp [logJ]

theorem logJ_add (P Q R : Plane K) : logJ P (Q + R) = logJ P Q + logJ P R := by
  simp only [logJ, jacobianBracket, map_add]
  ring

theorem logJ_sub (P Q R : Plane K) : logJ P (Q - R) = logJ P Q - logJ P R := by
  simp only [logJ, jacobianBracket, map_sub]
  ring

theorem logJ_mul (P Q R : Plane K) :
    logJ P (Q * R) = logJ P Q * R + Q * logJ P R := by
  simp only [logJ, jacobianBracket, pderiv_mul]
  ring

theorem logJ_pow_succ (P Q : Plane K) (i : ℕ) :
    logJ P (Q ^ (i+1)) = C ((i+1 : ℕ) : K) * Q ^ i * logJ P Q := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ Q (i+1), logJ_mul, ih, pow_succ Q i, Nat.cast_succ (i+1), map_add, map_one]
    ring

@[simp] theorem logJ_eq_zero_iff : logJ P Q = 0 ↔ jacobianBracket P Q = 0 := by
  simp [logJ, X_ne_zero]

theorem logJ_ne_iff : logJ P Q ≠ 0 ↔ jacobianBracket P Q ≠ 0 :=
  not_congr logJ_eq_zero_iff

variable (o : MonomialOrder (Fin 2))

theorem left_ne_of_logJ (h : logJ P Q ≠ 0) : P ≠ 0 := by
  rintro rfl
  exact h (by simp [logJ, jacobianBracket])

theorem logJ_degree (h : jacobianBracket P Q ≠ 0) :
    o.degree (logJ P Q) = o.degree (jacobianBracket P Q) + xyExp 1 1 := by
  rw [logJ, o.degree_mul (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) h,
    o.degree_mul (X_ne_zero _) (X_ne_zero _), o.degree_X, o.degree_X, add_comm]
  congr 1
  ext i
  fin_cases i <;> simp

theorem logJ_degree_ne (h : logJ P Q ≠ 0) : o.degree (logJ P Q) ≠ 0 := by
  rw [logJ_degree o (logJ_ne_iff.mp h)]
  intro e
  have := DFunLike.congr_fun e 0
  simp at this

private theorem coeff_logDeriv (P : Plane K) (i : Fin 2) (e : Exp) :
    (X i * pderiv i P).coeff e = (e i : K) * P.coeff e := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [X_mul_pderiv_monomial, coeff_smul, nsmul_eq_mul, coeff_monomial]
    split <;> simp_all
  | add p q hp hq =>
    simp [mul_add, hp, hq]

private theorem logDeriv_le (P : Plane K) (i : Fin 2) :
    o.degree (X i * pderiv i P) ≼[o] o.degree P := by
  apply o.degree_le_iff.mpr
  intro e he
  rw [mem_support_iff, coeff_logDeriv] at he
  exact o.le_degree (mem_support_iff.mpr (right_ne_zero_of_mul he))

private theorem logJ_eq (P Q : Plane K) :
    logJ P Q = (X 0 * pderiv 0 P) * (X 1 * pderiv 1 Q) -
      (X 1 * pderiv 1 P) * (X 0 * pderiv 0 Q) := by
  unfold logJ jacobianBracket
  ring

theorem logJ_le (P Q : Plane K) :
    o.degree (logJ P Q) ≼[o] o.degree P + o.degree Q := by
  rw [logJ_eq, map_add]
  exact o.degree_sub_le.trans (sup_le
    (o.toSyn_degree_mul_le.trans (add_le_add (logDeriv_le o P 0) (logDeriv_le o Q 1)))
    (o.toSyn_degree_mul_le.trans (add_le_add (logDeriv_le o P 1) (logDeriv_le o Q 0))))

theorem logJ_top [CharZero K]
    (h : o.degree P 0 * o.degree Q 1 ≠ o.degree P 1 * o.degree Q 0) :
    logJ P Q ≠ 0 ∧ o.degree (logJ P Q) = o.degree P + o.degree Q := by
  have hp : P ≠ 0 := by rintro rfl; simp at h
  have hq : Q ≠ 0 := by rintro rfl; simp at h
  have hc : ((o.degree P 0 * o.degree Q 1 : ℕ) : K) ≠
      ((o.degree P 1 * o.degree Q 0 : ℕ) : K) := fun e => h (Nat.cast_injective e)
  have ht : (logJ P Q).coeff (o.degree P + o.degree Q) ≠ 0 := by
    rw [logJ_eq, coeff_sub,
      o.coeff_mul_of_add_of_degree_le (logDeriv_le o P 0) (logDeriv_le o Q 1),
      o.coeff_mul_of_add_of_degree_le (logDeriv_le o P 1) (logDeriv_le o Q 0)]
    simp only [coeff_logDeriv]
    convert mul_ne_zero (sub_ne_zero.mpr hc)
      (mul_ne_zero (o.coeff_degree_ne_zero_iff.mpr hp)
        (o.coeff_degree_ne_zero_iff.mpr hq)) using 1
    push_cast
    ring
  refine ⟨fun hz => ht (by simp [hz]), o.toSyn.injective ?_⟩
  exact le_antisymm (logJ_le o P Q) (o.le_degree (mem_support_iff.mpr ht))

end TruthMines.PlaneValueSemigroup
