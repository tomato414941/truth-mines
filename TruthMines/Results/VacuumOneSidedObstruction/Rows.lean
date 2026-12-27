module

public import TruthMines.Results.VacuumOneSidedObstruction.ShapeRates
public import TruthMines.Results.VacuumOneSidedObstruction.Bending
public import TruthMines.Results.VacuumOneSidedObstruction.Transverse
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Propagation of the connection correction through the time factors -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

open Wave

variable {l : ℕ} {w : Profile}

def row (w : Profile) (T : TensorField l) (i : I) :=
  express basis (part (nextRow (metric w) T center) i)

def radial (d : Mode) (m : ℕ) := d.a • V m
def lateralX (d : Mode) (m : ℕ) := d.a • action Dx (V m) - d.h • V m - d.l • W m
def lateralY (d : Mode) (m : ℕ) := d.a • action Dy (V m) + d.h • W m - d.l • V m

def variation (d : Mode) (m : ℕ) (i : I) :=
  dr i • radial d m + ex i • lateralX d m + ey i • lateralY d m

theorem row_shape (h : Centered w) (d : Mode) (i : I) :
    row w (shape w d) i = variation d 0 i := by
  have he : part (nextRow (metric w) (shape w d) center) i =
      ((-dr i*d.a-(d.h*ex i+d.l*ey i)) • P + (d.h*ey i-d.l*ex i) • Q) -
        (-d.a) • action (M i) P := by
    ext s
    simp only [part,nextRow,Fin.cons_zero,Fin.tail_cons,shape_diff h,shape_center h,
      transport_center h,action_smul,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  rw [row,he,express_sub,express_add,express_smul,express_smul,express_smul,
    basis_P,basis_Q,bending]
  simp only [variation,radial,lateralX,lateralY,V,W,axial]
  module

theorem part_prepend (h : Centered w) {T : TensorField l} (ht : Reg domain T) (i : I) :
    part (nextRow (metric w) (prepend T) center) i =
      front du (part (nextRow (metric w) T center) i)
      - front (act (M i) du) (T center) := by
  ext s
  have hr := ((const_rate center i (du (s 0))).mul
    (reg_rate ht center_mem (Fin.tail s) i)).value
  simp only [part,nextRow,Fin.cons_zero,Fin.tail_cons,prepend,transport_center h,
    front_action,Pi.sub_apply,Pi.add_apply]
  simp only [front,hr,part,nextRow,Fin.cons_zero,Fin.tail_cons,transport_center h]
  ring

theorem row_prepend {m : ℕ} (h : Centered w) {d : Mode} {T : TensorField (4+m)}
    (ht : Reg domain T) (hl : express basis (T center) = (-d.a) • V m)
    (hv : ∀ i, row w T i = variation d m i) (i : I) :
    row w (prepend T) i = variation d (m+1) i := by
  rw [row,part_prepend h ht,express_sub,express_front,express_front,basis_du,basis_M_du,hl]
  unfold row at hv
  rw [hv]
  simp only [variation,radial,lateralX,lateralY,
    show V (m+1) = front L (V m) from rfl,show W (m+1) = front L (W m) from rfl,
    front_action,Dx_L,Dy_L,front_add,front_sub,front_smul,add_front,smul_front]
  module

end RT

end TruthMines.Results.VacuumOneSidedObstruction
