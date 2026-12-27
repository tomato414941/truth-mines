module

public import TruthMines.Results.VacuumOneSidedObstruction.Profile
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring

/-! # Scalar directional calculus in a chart -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

structure Rate (p : Vec) (i : I) (f : Vec → ℝ) (z : ℝ) : Prop where
  diff : DifferentiableAt ℝ f p
  value : dx i f p = z

variable {p : Vec} {i : I} {f g : Vec → ℝ} {a b : ℝ}

theorem const_rate (p : Vec) (i : I) (z : ℝ) : Rate p i (fun _ => z) 0 :=
  ⟨differentiableAt_const _,by simp [dx,Coordinate.partialAlong]⟩

theorem co_rate (p : Vec) (i j : I) :
    Rate p i (fun q : Vec => q j) (if j = i then 1 else 0) := by
  have h := (ContinuousLinearMap.proj j : Vec →L[ℝ] ℝ).hasFDerivAt (x := p)
  refine ⟨h.differentiableAt,?_⟩
  change fderiv ℝ (ContinuousLinearMap.proj j : Vec →L[ℝ] ℝ) p (axis i) = _
  rw [h.fderiv]
  simp [axis,Pi.single_apply]

theorem rate_of_smooth (h : ContDiff ℝ ∞ f) (p : Vec) (i : I) :
    Rate p i f (dx i f p) :=
  ⟨h.differentiable (by simp) p,rfl⟩

theorem Rate.eq (h : Rate p i f a) (he : a = b) : Rate p i f b :=
  ⟨h.diff,h.value.trans he⟩

theorem Rate.neg (h : Rate p i f a) : Rate p i (fun q => -f q) (-a) := by
  refine ⟨h.diff.neg,?_⟩
  simp [dx,Coordinate.partialAlong,← h.value]

theorem Rate.add (h : Rate p i f a) (l : Rate p i g b) :
    Rate p i (fun q => f q + g q) (a+b) := by
  refine ⟨h.diff.add l.diff,?_⟩
  simp [dx,Coordinate.partialAlong,← h.value,← l.value,fderiv_fun_add h.diff l.diff]

theorem Rate.sub (h : Rate p i f a) (l : Rate p i g b) :
    Rate p i (fun q => f q - g q) (a-b) := by
  simpa only [sub_eq_add_neg] using h.add l.neg

theorem Rate.mul (h : Rate p i f a) (l : Rate p i g b) :
    Rate p i (fun q => f q * g q) (a*g p + f p*b) := by
  refine ⟨h.diff.mul l.diff,?_⟩
  simp [dx,Coordinate.partialAlong,← h.value,← l.value,fderiv_fun_mul h.diff l.diff]
  ring

theorem Rate.inv (h : Rate p i f a) (hn : f p ≠ 0) :
    Rate p i (fun q => (f q)⁻¹) (-a/(f p)^2) := by
  have hi := (hasDerivAt_inv hn).comp_hasFDerivAt p h.diff.hasFDerivAt
  refine ⟨hi.differentiableAt,?_⟩
  change fderiv ℝ ((fun a : ℝ => a⁻¹) ∘ f) p (axis i) = _
  rw [hi.fderiv,← h.value]
  simp [dx,Coordinate.partialAlong,div_eq_mul_inv]
  ring

theorem Rate.pow (h : Rate p i f a) (n : ℕ) :
    Rate p i (fun q => f q ^ n) ((n:ℝ)*f p^(n-1)*a) := by
  refine ⟨h.diff.pow n,?_⟩
  simp [dx,Coordinate.partialAlong,← h.value,fderiv_fun_pow _ h.diff]

theorem Rate.exp (h : Rate p i f a) :
    Rate p i (fun q => Real.exp (f q)) (Real.exp (f p)*a) := by
  have he := h.diff.hasFDerivAt.exp
  refine ⟨he.differentiableAt,?_⟩
  change fderiv ℝ (fun q => Real.exp (f q)) p (axis i) = _
  rw [he.fderiv,← h.value]
  simp [dx,Coordinate.partialAlong]

end RT

end TruthMines.Results.VacuumOneSidedObstruction
