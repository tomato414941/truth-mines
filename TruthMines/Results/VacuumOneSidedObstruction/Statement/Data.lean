module

public import TruthMines.Results.VacuumOneSidedObstruction.Statement.Geometry

/-! # Riemann and its full, ordered covariant derivatives -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

def lower (g : MetricField) (p : Vec) (a b c d : I) :=
  ∑ i, g p a i * curv g p i b c d

def base (g : MetricField) : TensorField 4 :=
  fun p s => lower g p (s 0) (s 1) (s 2) (s 3)

/-- Infinitesimal change of every covariant input slot. -/
def action {r : ℕ} (M : Frame) (X : ArrayR r) : ArrayR r :=
  fun s => ∑ j : Fin r, ∑ i, M (s j) i * X (Function.update s j i)

/-- Christoffel matrix acting on a covariant input. -/
def transport (g : MetricField) (p : Vec) (i : I) : Frame :=
  fun a b => christ g p b i a

def nextRow {r : ℕ} (g : MetricField) (X : TensorField r) : TensorField (r+1) :=
  fun p s => dx (s 0) (fun q => X q (Fin.tail s)) p -
    action (transport g p (s 0)) (X p) (Fin.tail s)

/-- Coordinate covariant derivatives, with the derivative index prepended. -/
def curvature (g : MetricField) : (j : ℕ) → TensorField (4+j)
  | 0 => base g
  | j+1 => nextRow g (curvature g j)

/-- Evaluate the tensor on all tuples of legs of the same tetrad. -/
def express {r : ℕ} (e : Frame) (X : ArrayR r) : ArrayR r :=
  fun s => ∑ l : Slots r, (∏ a, e (s a) (l a)) * X l

abbrev Data (k : ℕ) := (j : Fin (k+1)) → ArrayR (4+j.val)

def record (k : ℕ) (g : MetricField) (E : BasisField) (p : Vec) : Data k :=
  fun j => express (E p) (curvature g j.val p)

/-- Future causal or zero in the chosen tetrad. -/
def causal (v : Vec) :=
  0 ≤ v 0 ∧ (∑ i : Fin 3, v i.succ ^ 2) ≤ v 0 ^ 2

end TruthMines.Results.VacuumOneSidedObstruction
