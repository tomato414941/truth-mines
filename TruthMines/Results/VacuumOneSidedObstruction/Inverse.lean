module

public import TruthMines.Results.VacuumOneSidedObstruction.JetRates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Raising indices and the first derivatives of the metric -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

def inverse (j : Jet) : Mat :=
  !![0,-1,0,0; -1,-2*j.r*j.b,0,0; 0,0,j.d⁻¹,0; 0,0,0,j.d⁻¹]

theorem right_inverse (j : Jet) (hd : j.d ≠ 0) :
    form (2*j.r*j.b) j.d * inverse j = 1 := by
  ext a l
  fin_cases a <;> fin_cases l <;>
    norm_num [Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_four,
      form,inverse,hd]

theorem metric_det (w : Profile) {p : Vec} (hp : p ∈ domain) :
    (metric w p).det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse (right_inverse (jet w p) (size_pos w hp).ne')

theorem metric_inv (w : Profile) {p : Vec} (hp : p ∈ domain) :
    (metric w p)⁻¹ = inverse (jet w p) :=
  Matrix.inv_eq_right_inv (right_inverse (jet w p) (size_pos w hp).ne')

def dForm (j : Jet) (i : I) : Mat :=
  let dz := 2*dr i*j.b+2*j.r*db j i
  let dd := 2*j.d*(dr i*j.r⁻¹ - df j i)
  !![dz,0,0,0; 0,0,0,0; 0,0,dd,0; 0,0,0,dd]

theorem d_metric (w : Profile) {p : Vec} (hp : p ∈ domain) (i a l : I) :
    dx i (fun q => metric w q a l) p = dForm (jet w p) i a l := by
  have h := ((const_rate p i 2).mul (r_rate p i)).mul (b_rate w p i)
  have h0 := (const_rate p i 0).value
  have h1 := (const_rate p i (-1)).value
  have h2 := (size_rate w hp i).value
  have h3 := h.value
  rw [zero_mul,zero_add] at h3
  fin_cases a <;> fin_cases l <;> first | exact h0 | exact h1 | exact h2 | exact h3

end RT

end TruthMines.Results.VacuumOneSidedObstruction
