module

public import TruthMines.Core.Geometry.Lorentzian.CoordinateCalculus
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Vacuum metrics, slicing normals and orthonormal frames -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

abbrev I := Fin 4
abbrev Vec := I → ℝ
abbrev Mat := Matrix I I ℝ
abbrev Frame := I → Vec
abbrev BasisField := Vec → Frame
abbrev MetricField := Vec → Mat
abbrev Slots (r : ℕ) := Fin r → I
abbrev ArrayR (r : ℕ) := Slots r → ℝ
abbrev TensorField (r : ℕ) := Vec → ArrayR r

def axis (i : I) : Vec := Pi.single i 1
def dx := Coordinate.partialAlong (E := Vec) axis
def christ (g : MetricField) := Coordinate.christoffel dx g
def curv (g : MetricField) := Coordinate.riemann dx (christ g)
def eta (a : I) : ℝ := if a = 0 then -1 else 1
def innerAt (h : Mat) (v w : Vec) := ∑ i, ∑ j, h i j * v i * w j

/-- The rows of the tetrad are vectors in the fixed chart. -/
def orthonormal (h : Mat) (e : Frame) :=
  ∀ a b, innerAt h (e a) (e b) = if a = b then eta a else 0

/-- The existence of the orthonormal frame below fixes Lorentz signature. -/
def vacuum (g : MetricField) (U : Set Vec) :=
  IsOpen U ∧ (∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) U) ∧
    ∀ q ∈ U, (g q).IsSymm ∧ (g q).det ≠ 0 ∧
      ∀ i j, Coordinate.ricci (curv g) q i j = 0

def along (E : BasisField) (a : I) (f : Vec → ℝ) (p : Vec) :=
  fderiv ℝ f p (E p a)

/-- A local time function, with future unit normal the first leg. -/
def slicing (g : MetricField) (U : Set Vec) (t : Vec → ℝ) (E : BasisField) :=
  ContDiffOn ℝ ∞ t U ∧ (∀ a i, ContDiffOn ℝ ∞ (fun q => E q a i) U) ∧
    ∀ q ∈ U, orthonormal (g q) (E q) ∧ 0 < along E 0 t q ∧
      ∀ a : I, a ≠ 0 → along E a t q = 0

/-- Coefficient of leg c in the derivative of leg b along leg a. -/
def spin (g : MetricField) (E : BasisField) (p : Vec) (a b c : I) :=
  eta c * innerAt (g p) (E p c) (fun i => along E a (fun q => E q b i) p +
    ∑ j, ∑ l, christ g p i j l * E p a j * E p b l)

def divergence (g : MetricField) (E : BasisField) (j : Vec → Vec) (p : Vec) :=
  ∑ a, (along E a (fun q => j q a) p + ∑ b, spin g E p a b a * j p b)

/-- Vanishing of the positive part of the Burtscher–Grant–LeFloch root.
This is the negative semidefinite condition of their Proposition 2.5,
with the positive lapse factor removed and k = -g(∇N, ·). -/
def nonpositive (g : MetricField) (E : BasisField) (p : Vec) : Prop :=
  let k := fun i j : Fin 3 => -spin g E p i.succ 0 j.succ
  let a := fun i : Fin 3 => spin g E p 0 0 i.succ
  let L := fun i j : Fin 3 => (if i = j then ∑ s, k s s else 0) - 2 * k i j
  let S := fun i j : Fin 3 =>
    if j = i+1 then a (i+2) else if j = i+2 then -a (i+1) else 0
  ∀ x y : Fin 3 → ℝ,
    (∑ i, ∑ j, (L i j * (x i * x j + y i * y j) - 2 * S i j * x i * y j)) ≤ 0

end TruthMines.Results.VacuumOneSidedObstruction
