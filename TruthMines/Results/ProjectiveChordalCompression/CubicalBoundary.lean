module

public import TruthMines.Results.ProjectiveChordalCompression.FaceParity
import Mathlib.Tactic

/-! Oriented integer unit cubes, used only modulo two. Their boundary is
natural under central reflection. No choice of a triangulation is needed. -/

@[expose] public section

namespace TruthMines.Results.ProjectiveChordalCompression.Antipodal

inductive Axis where
  | vertex : ℤ → Axis
  | edge : ℤ → Axis
  deriving DecidableEq

abbrev Box := List Axis
abbrev BoxForm := Box → Bit

/-- Cellular boundary, dual form: endpoints of every nonconstant axis. -/
def boundary (f : BoxForm) : BoxForm
  | [] => 0
  | .vertex k :: s => boundary (fun t => f (.vertex k :: t)) s
  | .edge k :: s =>
      (f (.vertex k :: s) + f (.vertex (k+1) :: s)) +
        boundary (fun t => f (.edge k :: t)) s

@[simp] theorem boundary_nil (f : BoxForm) : boundary f [] = 0 := rfl
@[simp] theorem boundary_vertex (f : BoxForm) (k : ℤ) (s : Box) :
    boundary f (.vertex k :: s) = boundary (fun t => f (.vertex k :: t)) s := rfl
@[simp] theorem boundary_edge (f : BoxForm) (k : ℤ) (s : Box) :
    boundary f (.edge k :: s) = (f (.vertex k :: s) + f (.vertex (k+1) :: s)) +
      boundary (fun t => f (.edge k :: t)) s := rfl

theorem boundary_add (f g : BoxForm) (s : Box) :
    boundary (fun t => f t + g t) s = boundary f s + boundary g s := by
  induction s generalizing f g with
  | nil => simp
  | cons a s ih =>
    cases a with
    | vertex k => exact ih (fun t => f (.vertex k :: t)) (fun t => g (.vertex k :: t))
    | edge k =>
      simp only [boundary_edge]
      rw [ih (fun t => f (.edge k :: t)) (fun t => g (.edge k :: t))]
      abel

@[simp] theorem boundary_const (a : Bit) (s : Box) : boundary (fun _ => a) s = 0 := by
  induction s with
  | nil => rfl
  | cons i s ih => cases i <;> simp [ih, ZModModule.add_self]

theorem boundary_boundary (f : BoxForm) (s : Box) : boundary (boundary f) s = 0 := by
  induction s generalizing f with
  | nil => rfl
  | cons i s ih =>
    cases i with
    | vertex k => exact ih (fun t => f (.vertex k :: t))
    | edge k =>
      simp only [boundary_edge, boundary_vertex, boundary_add]
      rw [ih (fun t => f (.edge k :: t))]
      simp only [add_zero]
      rw [ZModModule.add_self]

def Axis.neg : Axis → Axis
  | .vertex k => .vertex (-k)
  | .edge k => .edge (-k-1)

@[simp] theorem Axis.neg_neg (a : Axis) : a.neg.neg = a := by
  cases a <;> simp [Axis.neg]

/-- A reflection-equivariant corner: use the endpoint closest to the origin. -/
def Axis.anchor : Axis → ℤ
  | .vertex k => k
  | .edge k => if 0 ≤ k then k else k+1

@[simp] theorem Axis.anchor_neg (a : Axis) : a.neg.anchor = -a.anchor := by
  cases a with
  | vertex k => rfl
  | edge k => simp only [Axis.neg, Axis.anchor]; split_ifs <;> omega

theorem boundary_neg (f : BoxForm) (s : Box) :
    boundary f (s.map Axis.neg) = boundary (fun t => f (t.map Axis.neg)) s := by
  induction s generalizing f with
  | nil => rfl
  | cons a s ih =>
    cases a with
    | vertex k => exact ih (fun t => f (.vertex (-k) :: t))
    | edge k =>
      simp only [List.map_cons, Axis.neg, boundary_edge]
      rw [ih (fun t => f (.edge (-k-1) :: t))]
      have h₁ : -k-1+1=-k := by omega
      have h₂ : -(k+1)=-k-1 := by omega
      rw [h₁,h₂]
      abel

end TruthMines.Results.ProjectiveChordalCompression.Antipodal
