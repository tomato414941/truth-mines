module

public import TruthMines.Results.ProjectiveChordalCompression.BoxSupport
public import TruthMines.Results.ProjectiveChordalCompression.BoxIntegration
import Mathlib.Tactic

/-! Discrete Stokes on the actual outside facets. This locality prevents the
construction from imposing antipodality or small oscillation at the origin. -/

@[expose] public section

namespace TruthMines.Results.ProjectiveChordalCompression.Antipodal

def Admissible (L : ℕ) : Axis → Prop
  | .vertex i => -(L:ℤ) ≤ i ∧ i ≤ L
  | .edge i => -(L:ℤ) ≤ i ∧ i < L

def InBox (L : ℕ) (c : Box) : Prop := ∀ a ∈ c, Admissible L a
def Rim (L : ℕ) (c : Box) : Prop :=
  InBox L c ∧ (.vertex (L:ℤ) ∈ c ∨ .vertex (-(L:ℤ)) ∈ c)

theorem inBox_cons {L : ℕ} {a : Axis} {c : Box} (ha : Admissible L a) (hc : InBox L c) :
    InBox L (a :: c) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | e
  · exact ha
  · exact hc b e

theorem rim_cons {L : ℕ} {a : Axis} {c : Box} (ha : Admissible L a) (hc : Rim L c) :
    Rim L (a :: c) := ⟨inBox_cons ha hc.1, hc.2.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)⟩

theorem rim_top {L : ℕ} {c : Box} (hc : InBox L c) : Rim L (.vertex (L:ℤ) :: c) :=
  ⟨inBox_cons (by simp [Admissible]) hc, Or.inl List.mem_cons_self⟩

theorem rim_bottom {L : ℕ} {c : Box} (hc : InBox L c) : Rim L (.vertex (-(L:ℤ)) :: c) :=
  ⟨inBox_cons (by simp [Admissible]) hc, Or.inr List.mem_cons_self⟩

theorem grid_congr (L d : ℕ) (f g : BoxForm)
    (h : ∀ c, c.length = d → InBox L c → f c = g c) : grid L d f = grid L d g := by
  induction d generalizing f g with
  | zero => exact h [] rfl (by intro a ha; simp at ha)
  | succ d ih =>
    apply run_congr
    intro i hi hj
    have hi' : Admissible L (.edge i) := by
      simp only [Admissible]
      push_cast at hj
      omega
    apply ih
    intro c hc hc'
    exact h _ (by simp [hc]) (inBox_cons hi' hc')

/-- Discrete divergence theorem in one successive coordinate. -/
theorem grid_boundary (L d : ℕ) (f : BoxForm) :
    grid L (d+1) (boundary f) =
      (grid L d (fun c => f (.vertex (-(L:ℤ)) :: c)) +
       grid L d (fun c => f (.vertex (L:ℤ) :: c))) +
      run (L+L) (-(L:ℤ)) (fun i => grid L d (boundary (fun c => f (.edge i :: c)))) := by
  change run (L+L) (-(L:ℤ)) (fun i => grid L d (fun c => boundary f (.edge i :: c))) = _
  simp only [boundary_edge,grid_add]
  rw [run_add,run_telescopes (L+L) (-(L:ℤ)) (fun i => grid L d (fun c => f (.vertex i :: c)))]
  simp

theorem grid_boundary_congr (L d : ℕ) (f g : BoxForm)
    (h : ∀ c, c.length = d → Rim L c → f c = g c) :
    grid L d (boundary f) = grid L d (boundary g) := by
  induction d generalizing f g with
  | zero => rfl
  | succ d ih =>
    rw [grid_boundary,grid_boundary]
    congr 1
    · congr 1
      · apply grid_congr; intro b hb hr; exact h _ (by simp [hb]) (rim_bottom hr)
      · apply grid_congr; intro b hb hr; exact h _ (by simp [hb]) (rim_top hr)
    · apply run_congr
      intro i hi hj
      apply ih
      intro c hc hr
      have he : Admissible L (.edge i) := by
        simp only [Admissible]
        push_cast at hj
        omega
      exact h _ (by simp [hc]) (rim_cons he hr)

theorem hemi_congr (L d : ℕ) (f g : BoxForm)
    (h : ∀ c, c.length = d+1 → Rim L c → f c = g c) : hemi L d f = hemi L d g := by
  unfold hemi
  congr 1
  · apply grid_congr; intro b hb hr; exact h _ (by simp [hb]) (rim_top hr)
  · apply run_congr
    intro i h₁ h₂
    apply grid_boundary_congr
    intro c hc hr
    have he : Admissible L (.edge i) := by simp only [Admissible]; omega
    exact h _ (by simp [hc]) (rim_cons he hr)

end TruthMines.Results.ProjectiveChordalCompression.Antipodal
