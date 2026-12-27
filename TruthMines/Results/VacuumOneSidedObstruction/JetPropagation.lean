module

public import TruthMines.Results.VacuumOneSidedObstruction.Rows
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # The two leading jets in the common observer frame -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

open Wave

def effect (d e : Mode) (m : ℕ) :=
  (-e.a) • V m + d.a • C m - d.h • U m - d.l • Z m

variable {m j : ℕ} {w : Profile} {d e : Mode} {T S : TensorField (4+m)}

theorem assemble (hv : ∀ i, row w T i = variation d m i) :
    express basis (nextRow (metric w) T center) =
    front F (radial d m) + front X (lateralX d m) + front Y (lateralY d m) := by
  ext s
  rw [express_split,←basis_dr,←basis_ex,←basis_ey]
  unfold row at hv
  simp only [hv,variation,front,act,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem step_effect (hv : ∀ i, row w T i = variation d m i)
    (hs : express basis (S center) = effect d e m) :
    express basis (up (metric w) T S center) = effect d e (m+1) := by
  simp only [up,Pi.add_apply,express_add,prepend,express_front,hs,basis_du,assemble hv]
  rw [effect,effect,show V (m+1) = front L (V m) from rfl,C,U,Z]
  simp only [radial,lateralX,lateralY,front_add,front_smul,front_sub]
  module

structure Matched (w : Profile) (d e : Mode) (m j : ℕ)
    (T S : TensorField (4+m)) : Prop where
  expansion : Expansion (metric w) m j T S
  leading : express basis (T center) = (-d.a) • V m
  change : ∀ i, row w T i = variation d m i
  second : express basis (S center) = effect d e m

theorem Matched.step (h : Centered w) (a : Matched w d e m (j+1) T S) :
    Matched w d e (m+1) j (prepend T) (up (metric w) T S) := by
  refine ⟨a.expansion.step (is_vacuum w),?_,
    row_prepend h a.expansion.leading a.leading a.change,step_effect a.change a.second⟩
  rw [prepend,express_front,basis_du,a.leading,front_smul]
  rfl

theorem matched (n : ℕ) (d e : Mode) (m j : ℕ) (hn : j+m = n) :
    ∃ T S, Matched (sample n d e) d e m j T S := by
  induction m generalizing j with
  | zero =>
    rw [add_zero] at hn
    subst n
    have h := sample_centered j d e
    refine ⟨_,_,expansion_sample j d e,?_,row_shape h d,?_⟩
    · rw [shape_center h,express_smul,basis_P]
      rfl
    · rw [shape_center h,express_smul,basis_P]
      simp [effect,C,U,Z,V,axial]
  | succ m ih =>
    obtain ⟨T,S,h⟩ := ih (j+1) (by omega)
    exact ⟨_,_,h.step (sample_centered _ _ _)⟩

end RT

end TruthMines.Results.VacuumOneSidedObstruction
