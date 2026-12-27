module

public import TruthMines.Results.VacuumOneSidedObstruction.Along
public import TruthMines.Results.VacuumOneSidedObstruction.ObservationBasis
public import TruthMines.Results.VacuumOneSidedObstruction.Observation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The reference time function and its positive normal -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

def clock (q : Vec) := q 1 + (1/2)*q 0
def zeta (w : Profile) (p : Vec) := 2*r p*b w p
def speed (w : Profile) (p : Vec) := √(1 + zeta w p)
def window (w : Profile) := {p | p ∈ domain ∧ 0 < 1 + zeta w p}

def legs (z s h : ℝ) : Frame :=
  ![![h⁻¹,(z+1/2)*h⁻¹,0,0], ![0,0,s⁻¹,0],
    ![0,0,0,s⁻¹], ![h⁻¹,(-1/2)*h⁻¹,0,0]]

def reference (w : Profile) (p : Vec) : Frame :=
  legs (zeta w p) (scale w p) (speed w p)

theorem legs_orthogonal (z s h : ℝ) (hs : s ≠ 0) (hh : h ≠ 0) (hz : h^2 = 1+z) :
    orthonormal (form z (s^2)) (legs z s h) := by
  rw [show z = h^2-1 by rw [hz]; ring]
  intro a b
  fin_cases a <;> fin_cases b <;>
    norm_num [innerAt,form,legs,Fin.sum_univ_four,eta] <;> field_simp <;> ring

theorem clock_smooth : ContDiff ℝ ∞ clock :=
  (coord_smooth 1).add (contDiff_const.mul (coord_smooth 0))

theorem clock_dx (p : Vec) (i : I) : dx i clock p = dr i + (1/2)*du i := by
  have h := (r_rate p i).add ((const_rate p i (1/2)).mul (co_rate p i 0))
  refine h.value.trans ?_
  fin_cases i <;> norm_num [du]

theorem along_clock (w : Profile) (p : Vec) (a : I) :
    along (reference w) a clock p =
      if a = 0 then (1+zeta w p)*(speed w p)⁻¹ else 0 := by
  rw [at_leg]
  fin_cases a <;>
    norm_num [clock_dx,Fin.sum_univ_four,reference,legs,dr,du] <;> ring

theorem zeta_smooth (w : Profile) : ContDiff ℝ ∞ (zeta w) :=
  (contDiff_const.mul r_smooth).mul (b_smooth w)

theorem open_window (w : Profile) : IsOpen (window w) :=
  open_domain.inter (isOpen_lt continuous_const (continuous_const.add (zeta_smooth w).continuous))

theorem speed_pos (w : Profile) {p : Vec} (hp : p ∈ window w) : 0 < speed w p :=
  Real.sqrt_pos.mpr hp.2

theorem speed_smooth (w : Profile) : Smooth (window w) (speed w) :=
  (contDiffOn_const.add (zeta_smooth w).contDiffOn).sqrt fun _ hp => hp.2.ne'

theorem legs_smooth (w : Profile) (a i : I) :
    Smooth (window w) (fun p => reference w p a i) := by
  have hi := (speed_smooth w).inv (fun _ hp => (speed_pos w hp).ne')
  have ht : Smooth (window w) (scale w)⁻¹ :=
    (scale_smooth w).contDiffOn.inv (fun _ hp => (scale_pos w hp.1).ne')
  have hz := ((zeta_smooth w).contDiffOn.add (contDiffOn_const (c := (1/2:ℝ)))).mul hi
  have hl := (contDiffOn_const (c := (-1/2:ℝ))).mul hi
  fin_cases a <;> fin_cases i <;> first
    | exact hi
    | exact ht
    | exact hz
    | exact hl
    | exact contDiffOn_const

theorem reference_slicing (w : Profile) : slicing (metric w) (window w) clock (reference w) := by
  refine ⟨clock_smooth.contDiffOn,legs_smooth w,?_⟩
  intro p hp
  refine ⟨legs_orthogonal _ _ _ (scale_pos w hp.1).ne' (speed_pos w hp).ne'
    (Real.sq_sqrt hp.2.le),?_,?_⟩
  · simp only [along_clock,ite_true]
    exact mul_pos hp.2 (inv_pos.mpr (speed_pos w hp))
  · intro a ha
    simp [along_clock,ha]

end RT

end TruthMines.Results.VacuumOneSidedObstruction
