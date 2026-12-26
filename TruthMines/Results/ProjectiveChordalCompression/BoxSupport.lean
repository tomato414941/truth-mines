module

public import TruthMines.Results.ProjectiveChordalCompression.CubicalCarrier
import Mathlib.Tactic

/-! The cubical carrier visits only the corners of its original cube. -/

@[expose] public section

namespace TruthMines.Results.ProjectiveChordalCompression.Antipodal

inductive SubAxis : Axis → Axis → Prop
  | refl (a : Axis) : SubAxis a a
  | left (k : ℤ) : SubAxis (.vertex k) (.edge k)
  | right (k : ℤ) : SubAxis (.vertex (k+1)) (.edge k)

abbrev SubBox := List.Forall₂ SubAxis

theorem SubAxis.trans {a b c : Axis} (h : SubAxis a b) (g : SubAxis b c) :
    SubAxis a c := by cases g <;> cases h <;> constructor

theorem subBox_refl (c : Box) : SubBox c c := by
  induction c with
  | nil => exact .nil
  | cons a t ih => exact .cons (.refl a) ih

theorem subBox_trans {a b c : Box} (h : SubBox a b) (g : SubBox b c) : SubBox a c := by
  induction h generalizing c with
  | nil => cases g; exact .nil
  | cons h t ih => cases g with | cons h' t' => exact .cons (h.trans h') (ih t')

theorem boundary_congr_on (f g : BoxForm) (c : Box) (h : ∀ b, SubBox b c → f b = g b) :
    boundary f c = boundary g c := by
  induction c generalizing f g with
  | nil => rfl
  | cons a c ih =>
    cases a with
    | vertex k => exact ih _ _ (fun b e => h _ (.cons (.refl _) e))
    | edge k =>
      simp only [boundary_edge]
      rw [h _ (.cons (.left k) (subBox_refl c)), h _ (.cons (.right k) (subBox_refl c))]
      rw [ih _ _ (fun b e => h _ (.cons (.refl _) e))]

/-- The nonconstant directions choose whichever endpoint is closest to zero. -/
def anchor (c : Box) : List ℤ := c.map Axis.anchor
def Corner (z : List ℤ) (c : Box) : Prop := SubBox (z.map Axis.vertex) c

theorem anchor_corner (c : Box) : Corner (anchor c) c := by
  induction c with
  | nil => exact .nil
  | cons a c ih =>
    apply List.Forall₂.cons _ ih
    cases a with
    | vertex k => exact .refl _
    | edge k =>
      change SubAxis (.vertex (if 0 ≤ k then k else k+1)) (.edge k)
      split
      · exact .left k
      · exact .right k

theorem corner_of_subBox {z : List ℤ} {b c : Box} (hz : Corner z b) (h : SubBox b c) :
    Corner z c := subBox_trans hz h

/-- Cochain locality includes the degree. This is what allows repeated labels
to contribute zero rather than requiring a nondegenerate triangulation. -/
theorem carrier_congr {α : Type*} (p : Box → α) (n : ℕ) (f g : Form α) (c : Box)
    (h : ∀ s : List α, s.length = n+1 →
      (∀ z ∈ s, ∃ b, SubBox b c ∧ p b = z) → f s = g s) :
    liftCube p n f c = liftCube p n g c := by
  induction n generalizing f g c with
  | zero =>
    apply h
    · rfl
    · intro z hz
      have e : z = p c := by simpa using hz
      exact ⟨c,subBox_refl c,e.symm⟩
  | succ n ih =>
    apply boundary_congr_on
    intro b hb
    apply ih
    intro s hs hS
    apply h (p c :: s)
    · simp [hs]
    · intro z hz
      rcases List.mem_cons.mp hz with e | e
      · exact ⟨c,subBox_refl c,e.symm⟩
      · obtain ⟨b',h',h'z⟩ := hS z e
        exact ⟨b',subBox_trans h' hb,h'z⟩

theorem liftCube_zero {α : Type*} (p : Box → α) (n : ℕ) (c : Box) :
    liftCube p n (fun _ => 0) c = 0 := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [liftCube]
    have e : liftCube p n (fun _ => 0) = fun _ => 0 := funext ih
    rw [e,boundary_const]

theorem liftCube_vertex {α : Type*} (p : Box → α) (n : ℕ)
    (f : Form α) (i : ℤ) (c : Box) :
    liftCube p n f (.vertex i :: c) = liftCube (fun b => p (.vertex i :: b)) n f c := by
  induction n generalizing f c with
  | zero => rfl
  | succ n ih =>
    simp only [liftCube,boundary_vertex]
    congr 1
    funext b
    exact ih (fun t => f (p (.vertex i :: c) :: t)) b

end TruthMines.Results.ProjectiveChordalCompression.Antipodal
