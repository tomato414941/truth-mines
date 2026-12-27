module

public import TruthMines.Results.VacuumOneSidedObstruction.Statement.Data
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Arbitrary finite jets of the slicing function -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace Clock

/-- Tensor power of a real covector in the observer frame. -/
def power (m : ℕ) (v : Vec) : ArrayR m := fun s => ∏ a, v (s a)

def euclid (m : ℕ) : ArrayR m ≃L[ℝ] EuclideanSpace ℝ (Slots m) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Slots m => ℝ)).symm

/-- Symmetric covariant tensors are spanned by pure powers. -/
def symmetric (m : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Slots m)) :=
  Submodule.span ℝ (range fun v : Vec => euclid m (power m v))

/-- Euclidean orthogonal projection in component space. Equivalently,
keep exactly the diagonal evaluations on all repeated inputs. -/
def sym (m : ℕ) : ArrayR m →L[ℝ] ArrayR m :=
  (euclid m).symm.toContinuousLinearMap.comp
    ((symmetric m).starProjection.comp (euclid m).toContinuousLinearMap)

def derivative (g : MetricField) (t : Vec → ℝ) : (m : ℕ) → TensorField m
  | 0 => fun p _ => t p
  | m+1 => nextRow g (derivative g t m)

abbrev Higher (r : ℕ) := (i : Fin r) → ArrayR (i.val+2)
abbrev Reading (k r : ℕ) := Data k × ℝ × ℝ × Higher r

/-- The clock provides its value, log inverse lapse and symmetrized
covariant derivatives of orders 2 through r+1. Its spatial differential
already vanishes in the normal frame. -/
def readout (k r : ℕ) (g : MetricField) (t : Vec → ℝ) (E : BasisField) (p : Vec) :
    Reading k r :=
  (record k g E p, t p, Real.log (along E 0 t p),
    fun i => sym (i.val+2) (express (E p) (derivative g t (i.val+2) p)))

def detects {k r : ℕ} (J : Reading k r → Vec) : Prop :=
  ∀ (g : MetricField) (U : Set Vec), vacuum g U →
    ∀ (t : Vec → ℝ) (E : BasisField), slicing g U t E →
      ∀ p ∈ U, causal (J (readout k r g t E p)) ∧
        (record k g E p (Fin.last k) ≠ 0 → 0 < J (readout k r g t E p) 0)

/-- Fix the spacetime, point, normal tetrad, time, lapse and the value
of the current. The bound can depend arbitrarily on that value, so
in particular it can include an energy factor. Require
an upper bound over all slicings with nonpositive critical root.
If higher clock derivatives are admitted, require also a finite bound
with the whole normal derivative fixed, of either sign. No uniformity
as that fixed matrix varies is required away from the nonpositive cone. -/
def bounded {k r : ℕ} (J : Reading k r → Vec) : Prop :=
  ∀ (g : MetricField) (p : Vec) (e : Frame) (h l : ℝ) (D : Frame) (j : Vec), ∃ C : ℝ,
    ∀ (U : Set Vec), vacuum g U → p ∈ U →
      ∀ (t : Vec → ℝ) (E : BasisField), slicing g U t E → E p = e →
        t p = h → along E 0 t p = l →
        J (readout k r g t E p) = j →
        (nonpositive g E p ∨ (0 < r ∧ ∀ a b, spin g E p a 0 b = D a b)) →
          divergence g E (fun q => J (readout k r g t E q)) p ≤ C

end Clock

end TruthMines.Results.VacuumOneSidedObstruction
