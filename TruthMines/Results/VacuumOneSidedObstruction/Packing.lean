module

public import TruthMines.Results.VacuumOneSidedObstruction.Transverse

/-! # Packaging the tensors as full curvature data -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace Wave

variable {k : ℕ}

def move (M : Frame) (x : Data k) : Data k :=
  fun j => action M (x j)

def high (P : ArrayR (4+k)) : Data k := Pi.single (Fin.last k) P

def spread (k : ℕ) : Data k :=
  fun j => if j.val = k then C j.val else if j.val + 1 = k then -(V j.val) else 0

theorem high_last (P : ArrayR (4+k)) : high P (Fin.last k) = P := by
  simp [high]

theorem high_other (P : ArrayR (4+k)) (j : Fin (k+1)) (h : j.val ≠ k) : high P j = 0 :=
  Pi.single_eq_of_ne (fun he => h (congrArg Fin.val he)) _

theorem move_smul (M : Frame) (a : ℝ) (p : Data k) :
    move M (a • p) = a • move M p := by
  funext j
  exact action_smul M a _

theorem move_add (M : Frame) (p q : Data k) :
    move M (p+q) = move M p + move M q := by
  funext j
  exact action_add M _ _

theorem move_high (M : Frame) (P : ArrayR (4+k)) :
    move M (high P) = high (action M P) := by
  funext j
  rcases eq_or_ne j (Fin.last k) with rfl|h
  · simp [move,high_last]
  · simp [move,high_other _ j (fun he => h (Fin.ext he))]

theorem high_smul (a : ℝ) (p : ArrayR (4+k)) :
    high (a • p) = a • high p := by
  funext j
  rcases eq_or_ne j (Fin.last k) with rfl|h
  · simp [high_last]
  · simp [high_other _ j (fun he => h (Fin.ext he))]

theorem high_neg (p : ArrayR (4+k)) : high (-p) = -high p := by
  simpa using high_smul (-1) p

theorem high_zero : high (k := k) 0 = 0 := by
  simp [high]

theorem Ax_spread (k : ℕ) :
    move Ax (spread k) = (k:ℝ) • move Dx (high (V k)) + (2:ℝ) • high (U k) := by
  rw [move_high]
  funext j
  by_cases hj : j.val = k
  · have he : j = Fin.last k := Fin.ext hj
    subst j
    simp [move,spread,high_last,Ax_C]
  · simp [move,spread,hj,high_other _ _ hj]
    split <;> simp [action_neg,Ax_V]

theorem Ay_spread (k : ℕ) :
    move Ay (spread k) = (k:ℝ) • move Dy (high (V k)) + (2:ℝ) • high (Z k) := by
  rw [move_high]
  funext j
  by_cases hj : j.val = k
  · have he : j = Fin.last k := Fin.ext hj
    subst j
    simp [move,spread,high_last,Ay_C]
  · simp [move,spread,hj,high_other _ _ hj]
    split <;> simp [action_neg,Ay_V]

theorem axial_sample (k : ℕ) : V k ≠ 0 := by
  have h (n : ℕ) : ∃ s, V n s = 1 := by
    induction n with
    | zero =>
      refine ⟨![0,1,0,1],?_⟩
      norm_num [V,axial,plus,blade,front,unit,L,X,Y,Fin.tail]
    | succ n ih =>
      obtain ⟨s,hs⟩ := ih
      refine ⟨Fin.cons 0 s,?_⟩
      change front L (V n) (Fin.cons 0 s) = 1
      simp [front,L,hs]
  obtain ⟨s,hs⟩ := h k
  intro he
  simp [he] at hs

end Wave

end TruthMines.Results.VacuumOneSidedObstruction
