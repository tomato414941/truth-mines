module

public import TruthMines.Results.ProjectiveChordalCompression.CubicalBoundary
import Mathlib.Tactic

/-! An elementary acyclic carrier from cubes to simplices. Its pivot may be any
corner. The carrier cones the already mapped facets to that corner, so no
triangulation compatibility or shrinking argument is required. -/

@[expose] public section

namespace TruthMines.Results.ProjectiveChordalCompression.Antipodal

/-- Evaluation of an n-cochain on the simplicial filling of a unit n-cube.
The formula is defined on all boxes, including ones of other dimensions. -/
def liftCube {α : Type*} (pivot : Box → α) : ℕ → Form α → BoxForm
  | 0, f, c => f [pivot c]
  | n+1, f, c => boundary (liftCube pivot n (fun t => f (pivot c :: t))) c

theorem liftCube_add {α : Type*} (p : Box → α) (n : ℕ) (f g : Form α) (c : Box) :
    liftCube p n (fun t => f t + g t) c = liftCube p n f c + liftCube p n g c := by
  induction n generalizing f g c with
  | zero => rfl
  | succ n ih =>
    simp only [liftCube]
    have h : liftCube p n (fun t => f (p c :: t) + g (p c :: t)) =
        fun b => liftCube p n (fun t => f (p c :: t)) b +
                 liftCube p n (fun t => g (p c :: t)) b :=
      funext (fun b => ih (fun t => f (p c :: t)) (fun t => g (p c :: t)) b)
    rw [h,boundary_add]

/-- Mapping a cubical boundary agrees with taking the simplicial boundary:
the apex terms cancel twice on faces of codimension two. -/
theorem liftCube_faces {α : Type*} (p : Box → α) (n : ℕ) (f : Form α) (c : Box) :
    liftCube p (n+1) (faces f) c = boundary (liftCube p n f) c := by
  induction n generalizing f c with
  | zero =>
    change boundary (fun b => f [p b] + (f [p c] + 0)) c = _
    simp only [add_zero, boundary_add, boundary_const]
    simp [liftCube]
  | succ n ih =>
    change boundary (liftCube p (n+1)
      (fun t => f t + faces (fun u => f (p c :: u)) t)) c = _
    have e : liftCube p (n+1) (fun t => f t + faces (fun u => f (p c :: u)) t) =
        fun b => liftCube p (n+1) f b +
          boundary (liftCube p n (fun u => f (p c :: u))) b := by
      funext b
      rw [liftCube_add, ih]
    rw [e, boundary_add, boundary_boundary, add_zero]

/-- A normalized constant 0-cochain evaluates to its constant on a vertex. -/
theorem liftCube_faces_empty {α : Type*} (p : Box → α) (c : Box) :
    liftCube p 0 (faces (fun s : List α => if s = [] then 1 else 0)) c = 1 := by
  classical
  simp [liftCube, faces]

/-- The construction commutes with vertex relabelling. -/
theorem liftCube_map {α β : Type*} (p : Box → α) (g : α → β)
    (n : ℕ) (f : Form β) (c : Box) :
    liftCube (fun b => g (p b)) n f c = liftCube p n (fun t => f (t.map g)) c := by
  induction n generalizing f c with
  | zero => rfl
  | succ n ih =>
    simp only [liftCube]
    congr 1
    funext b
    exact ih (fun t => f (g (p c) :: t)) b

/-- Central reflection commutes with the carrier when it is transported along
the pivot. This remains valid for reflected edges, whose ends exchange. -/
theorem liftCube_neg {α : Type*} (p : Box → α) (n : ℕ) (f : Form α) (c : Box) :
    liftCube p n f (c.map Axis.neg) = liftCube (fun b => p (b.map Axis.neg)) n f c := by
  induction n generalizing f c with
  | zero => rfl
  | succ n ih =>
    simp only [liftCube]
    rw [boundary_neg]
    congr 1
    funext b
    exact ih (fun t => f (p (c.map Axis.neg) :: t)) b

end TruthMines.Results.ProjectiveChordalCompression.Antipodal
