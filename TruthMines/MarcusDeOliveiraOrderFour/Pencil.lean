module

public import TruthMines.MarcusDeOliveiraOrderFour.Coordinates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # A linear pencil of the twenty-four permutation products

Every entry of this nine-by-nine pencil is a signed sum of actual vertex
values, including under arbitrary cyclic relabeling. Its discriminant multiple
is exactly six times the polarized spin Gram matrix.
-/

@[expose] public section
namespace TruthMines.MarcusDeOliveiraOrderFour
open Matrix

def cycleMark (i : Fin 3) (k : Fin 4) : Fin 4 :=
  ![![0,1,2,3], ![0,2,3,1], ![0,3,1,2]] i k

def inverseCycle (i : Fin 3) : Fin 3 := ![0,2,1] i

theorem cyclicQuartet_apply (a : Quartet) (i : Fin 3) (k : Fin 4) :
    cyclicQuartet a i k = a (cycleMark i k) := by
  fin_cases i <;> fin_cases k <;> rfl

/-- Relabel the two marked quartets, keeping a single function on the vertices. -/
def reindexValues (g : Values) (i j : Fin 3) : Values := fun u v w x =>
  let p := ![u,v,w,x]
  let q := fun k => cycleMark i (p (cycleMark (inverseCycle j) k))
  g (q 0) (q 1) (q 2) (q 3)

theorem reindex_differenceProducts (a b : Quartet) (i j : Fin 3) :
    reindexValues (differenceProducts a b) i j =
      differenceProducts (cyclicQuartet a j) (cyclicQuartet b i) := by
  funext u v w x
  simp only [reindexValues, differenceProducts, cyclicQuartet_apply]
  fin_cases j <;> simp [cycleMark, inverseCycle] <;> ring

def remainingAxis (i k : Fin 3) : Fin 3 := ![![0,2,1],![2,1,0],![1,0,2]] i k
def orientation (i k : Fin 3) : ℂ := ![![0,1,-1],![-1,0,1],![1,-1,0]] i k

/-- Twenty-four times the cofactor/diagonal pencil, avoiding all denominators. -/
def vertexPencil (g : Values) : Matrix Grid Grid ℂ := Matrix.of fun u v =>
  if u.1 = v.1 then
    if u.2 = v.2 then 2 * pairingEntry (reindexValues g u.1 u.2) else 0
  else if u.2 = v.2 then 0
  else 3 * orientation u.1 v.1 * orientation u.2 v.2 *
    signedEntry (reindexValues g (remainingAxis u.1 v.1) (remainingAxis u.2 v.2))

theorem vertexPencil_spectral (a b : Quartet) (i j k l : Fin 3) :
    vertexPencil (differenceProducts a b) (i,j) (k,l) =
    if i = k then (if j = l then 12 * splitWeight b i * splitWeight a j else 0)
    else if j = l then 0
    else -6 * orientation i k * orientation j l *
      trace₂ (mul₂ (axes b (remainingAxis i k)) (axes a (remainingAxis j l))) := by
  simp only [vertexPencil, Matrix.of_apply, reindex_differenceProducts, pairingEntry_formula,
    signedEntry_formula, axis_cyclic, weight_cyclic]
  split_ifs <;> ring

def scaleSpin (t : ℂ) (p : Spin) : Spin := fun k => t * p k
def unitSpin : Spin := ![1,0,0,1]

def otherWeights (a : Quartet) (i : Fin 3) : ℂ :=
  ![splitWeight a 1 * splitWeight a 2, splitWeight a 2 * splitWeight a 0,
    splitWeight a 0 * splitWeight a 1] i

def quartetWeight (a : Quartet) : ℂ := splitWeight a 0 * splitWeight a 1 * splitWeight a 2

theorem axes_traceless (a : Quartet) (i : Fin 3) : axes a i 3 = -(axes a i 0) := by
  fin_cases i <;> rfl

theorem axes_mul_axes (a : Quartet) (i j : Fin 3) :
    mul₂ (axes a i) (axes a j) =
      if i = j then scaleSpin (-otherWeights a i) unitSpin
      else scaleSpin (-orientation i j * splitWeight a (remainingAxis i j))
        (axes a (remainingAxis i j)) := by
  funext k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [mul₂, axes, pairAxis, scaleSpin, unitSpin, otherWeights, splitWeight,
      orientation, remainingAxis] <;> ring

theorem trace_mul_scales (s t : ℂ) (p q : Spin) :
    trace₂ (mul₂ (scaleSpin s p) (scaleSpin t q)) = s*t*trace₂ (mul₂ p q) := by
  simp [trace₂, mul₂, scaleSpin]
  ring

@[simp] theorem trace_unit_unit : trace₂ (mul₂ unitSpin unitSpin) = 2 := by
  norm_num [unitSpin, trace₂, mul₂]

@[simp] theorem trace_unit_axis (a : Quartet) (i : Fin 3) :
    trace₂ (mul₂ unitSpin (axes a i)) = 0 := by
  simp [trace₂, unitSpin, mul₂, axes_traceless]

@[simp] theorem trace_axis_unit (a : Quartet) (i : Fin 3) :
    trace₂ (mul₂ (axes a i) unitSpin) = 0 := by
  simp [trace₂, unitSpin, mul₂, axes_traceless]

theorem polar_scales (s t : ℂ) (p q : Spin) :
    polarDet (scaleSpin s p) (scaleSpin t q) = s*t*polarDet p q := by
  simp [polarDet, scaleSpin]
  ring

theorem column_polar (a b : Quartet) (i j k l : Fin 3) :
    polarDet (spinColumn a b (i,j)) (spinColumn a b (k,l)) =
      (splitWeight b i * splitWeight a j) * (splitWeight b k * splitWeight a l) *
      trace₂ (mul₂ (mul₂ (axes b i) (axes b k)) (mul₂ (axes a l) (axes a j))) := by
  change polarDet (scaleSpin _ _) (scaleSpin _ _) = _
  rw [polar_scales, polarDet_products _ _ _ _ (axes_traceless b i) (axes_traceless a j)]

set_option maxHeartbeats 3000000 in
/-- This is an identity in the original vertex values, without a distinctness hypothesis. -/
theorem gram_vertexPencil (a b : Quartet) (u v : Grid) :
    6 * gram (spinColumn a b) u v =
      (quartetWeight a * quartetWeight b) * vertexPencil (differenceProducts a b) u v := by
  obtain ⟨i,j⟩ := u
  obtain ⟨k,l⟩ := v
  rw [vertexPencil_spectral]
  change 6 * polarDet (spinColumn a b (i,j)) (spinColumn a b (k,l)) = _
  rw [column_polar, axes_mul_axes b i k, axes_mul_axes a l j]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [quartetWeight, otherWeights, remainingAxis, orientation, trace_mul_scales] <;> ring

/-- The height pencil after projecting the complex line onto an oriented real axis. -/
def projectedPencil (η : ℂ) (g : Values) : Matrix Grid Grid ℝ :=
  Matrix.of fun i j => (η * vertexPencil g i j).re

theorem projectedPencil_eq_realGram (a b : Quartet) (η : ℂ)
    (h : quartetWeight a * quartetWeight b ≠ 0) :
    projectedPencil η (differenceProducts a b) =
      realGram (η * 6 / (quartetWeight a * quartetWeight b)) (spinColumn a b) := by
  ext i j
  change (η * vertexPencil _ i j).re = ((η * 6 / _) * gram _ i j).re
  apply congrArg Complex.re
  have hh := gram_vertexPencil a b i j
  have hp : vertexPencil (differenceProducts a b) i j =
      6 * gram (spinColumn a b) i j / (quartetWeight a * quartetWeight b) := by
    apply (eq_div_iff h).2
    rw [hh, mul_comm]
  rw [hp]
  ring

theorem projectedPencil_det_zero_of_nondegenerate (a b : Quartet) (η : ℂ)
    (h : quartetWeight a * quartetWeight b ≠ 0) :
    (projectedPencil η (differenceProducts a b)).det = 0 := by
  rw [projectedPencil_eq_realGram a b η h]
  exact spectral_realGram_det_zero _ a b

end TruthMines.MarcusDeOliveiraOrderFour
