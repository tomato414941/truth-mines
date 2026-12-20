module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # A four-coordinate determinant lift for ordered spectral quartets

A vector of length four encodes a two-by-two complex matrix in row-major order.
Polarizing its determinant factors the complex Gram matrix through four columns.
Taking an arbitrary rotated real part gives an eight-column real factorization.
The rank bound does not assume the Marcus–de Oliveira conjecture.
-/

@[expose] public section
namespace TruthMines.MarcusDeOliveiraOrderFour
open Matrix

abbrev Spin := Fin 4 → ℂ
abbrev Grid := Fin 3 × Fin 3

def mul₂ (p q : Spin) : Spin :=
  ![p 0 * q 0 + p 1 * q 2, p 0 * q 1 + p 1 * q 3,
    p 2 * q 0 + p 3 * q 2, p 2 * q 1 + p 3 * q 3]

def trace₂ (p : Spin) : ℂ := p 0 + p 3
def det₂ (p : Spin) : ℂ := p 0 * p 3 - p 1 * p 2

/-- The polarized determinant; no conjugates occur here. -/
def polarDet (p q : Spin) : ℂ :=
  p 0 * q 3 - p 1 * q 2 - p 2 * q 1 + p 3 * q 0

theorem polarDet_self (p : Spin) : polarDet p p = 2 * det₂ p := by
  unfold polarDet det₂
  ring

/-- The traceless matrix representing the involution exchanging the two pairs. -/
def pairAxis (a b c d : ℂ) : Spin :=
  ![a*b-c*d, c*d*(a+b)-a*b*(c+d), a+b-c-d, -(a*b-c*d)]

/-- The three pairings in cyclic order. -/
def axes (a : Fin 4 → ℂ) (i : Fin 3) : Spin :=
  ![pairAxis (a 0) (a 1) (a 2) (a 3),
    pairAxis (a 0) (a 2) (a 3) (a 1),
    pairAxis (a 0) (a 3) (a 1) (a 2)] i

def splitWeight (a : Fin 4 → ℂ) : Fin 3 → ℂ :=
  ![(a 0-a 1)*(a 2-a 3), (a 0-a 2)*(a 3-a 1), (a 0-a 3)*(a 1-a 2)]

theorem pairAxis_det (a b c d : ℂ) :
    det₂ (pairAxis a b c d) = ((a-c)*(d-b))*((a-d)*(b-c)) := by
  simp [det₂, pairAxis]
  ring

theorem pairAxis_cycle (a b c d : ℂ) :
    mul₂ (pairAxis a b c d) (pairAxis a c d b) =
      fun k => -((a-d)*(b-c)) * pairAxis a d b c k := by
  funext k
  fin_cases k <;> simp [mul₂, pairAxis] <;> ring

theorem pairAxis_reverse (a b c d : ℂ) :
    mul₂ (pairAxis a c d b) (pairAxis a b c d) =
      fun k => ((a-d)*(b-c)) * pairAxis a d b c k := by
  funext k
  fin_cases k <;> simp [mul₂, pairAxis] <;> ring

/-- This identity explains why only traces of paired axes appear in off-diagonal
entries of the determinant Gram matrix. -/
theorem polarDet_products (u v : Spin) (r s : Spin)
    (hu : u 3 = -u 0) (hv : v 3 = -v 0) :
    polarDet (mul₂ u v) (mul₂ r s) = trace₂ (mul₂ (mul₂ u r) (mul₂ s v)) := by
  simp [polarDet, mul₂, trace₂, hu, hv]
  ring

def spinColumn (a b : Fin 4 → ℂ) (ij : Grid) : Spin :=
  fun k => splitWeight b ij.1 * splitWeight a ij.2 *
    mul₂ (axes b ij.1) (axes a ij.2) k

def gram {ι : Type*} (z : ι → Spin) : Matrix ι ι ℂ :=
  Matrix.of fun i j => polarDet (z i) (z j)

def realGram {ι : Type*} (η : ℂ) (z : ι → Spin) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (η * polarDet (z i) (z j)).re

theorem gram_rank_le_four {ι : Type*} [Fintype ι] (z : ι → Spin) :
    (gram z).rank ≤ 4 := by
  classical
  let A : Matrix ι (Fin 4) ℂ := Matrix.of z
  let B : Matrix (Fin 4) ι ℂ :=
    Matrix.of fun k j => ![z j 3, -z j 2, -z j 1, z j 0] k
  have h : gram z = A * B := by
    ext i j
    simp [gram, polarDet, A, B, Matrix.mul_apply, Fin.sum_univ_succ]
    ring
  rw [h]
  exact (Matrix.rank_mul_le_left A B).trans (A.rank_le_card_width.trans (by simp))

theorem realGram_rank_le_eight {ι : Type*} [Fintype ι] (η : ℂ) (z : ι → Spin) :
    (realGram η z).rank ≤ 8 := by
  classical
  let A : Matrix ι (Fin 8) ℝ := Matrix.of fun i =>
    ![(η*z i 0).re, (η*z i 1).re, (η*z i 2).re, (η*z i 3).re,
      (η*z i 0).im, (η*z i 1).im, (η*z i 2).im, (η*z i 3).im]
  let B : Matrix (Fin 8) ι ℝ := Matrix.of fun k j =>
    ![(z j 3).re, -(z j 2).re, -(z j 1).re, (z j 0).re,
      -(z j 3).im, (z j 2).im, (z j 1).im, -(z j 0).im] k
  have h : realGram η z = A * B := by
    ext i j
    simp [realGram, polarDet, A, B, Matrix.mul_apply, Fin.sum_univ_succ,
      Complex.mul_re, Complex.mul_im]
    ring
  rw [h]
  exact (Matrix.rank_mul_le_left A B).trans (A.rank_le_card_width.trans (by simp))

/-- Unconditional singularity of the real rotated determinant Gram matrix for
every two spectral quartets, including repeated eigenvalues. -/
theorem spectral_realGram_det_zero (η : ℂ) (a b : Fin 4 → ℂ) :
    (realGram η (spinColumn a b)).det = 0 := by
  by_contra hn
  have h := Matrix.rank_of_det_ne_zero hn
  have hle := realGram_rank_le_eight η (spinColumn a b)
  rw [h] at hle
  norm_num [Grid] at hle

end TruthMines.MarcusDeOliveiraOrderFour
