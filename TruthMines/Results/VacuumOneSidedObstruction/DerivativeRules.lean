module

public import TruthMines.Results.VacuumOneSidedObstruction.Monomials
import Mathlib.Tactic.Ring

/-! # Local product and restriction rules for iterated covariant differentiation -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

variable {l : ℕ} {A B : TensorField l} {g : MetricField} {p : Vec}

def withTime (f : Vec → ℝ) (T : TensorField l) : TensorField l := fun q => f q • T q

def prepend (T : TensorField l) : TensorField (l+1) := fun q => front du (T q)

theorem reg_prepend (ha : Reg domain A) : Reg domain (prepend A) :=
  fun s => contDiffOn_const.mul (ha (Fin.tail s))

theorem reg_withTime {f : Vec → ℝ} (hf : ContDiff ℝ ∞ f) (ha : Reg domain A) :
    Reg domain (withTime f A) := fun s => hf.contDiffOn.mul (ha s)

theorem reg_sum (ha : Reg domain A) (hb : Reg domain B) : Reg domain (A+B) :=
  fun s => (ha s).add (hb s)

theorem next_congr (g : MetricField) (he : EqOn A B domain) (hp : p ∈ domain) :
    nextRow g A p = nextRow g B p := by
  ext s
  have h : (fun q => A q (Fin.tail s)) =ᶠ[𝓝 p] (fun q => B q (Fin.tail s)) :=
    Filter.mem_of_superset (open_domain.mem_nhds hp) fun _ hq => congrFun (he hq) _
  simp only [nextRow, dx,Coordinate.partialAlong,h.fderiv_eq,he hp]

theorem reg_rate (ha : Reg domain A) (hp : p ∈ domain) (s : Slots l) (i : I) :
    Rate p i (fun q => A q s) (dx i (fun q => A q s) p) :=
  ⟨((ha s).contDiffAt (open_domain.mem_nhds hp)).differentiableAt (by simp), rfl⟩

theorem next_sum (g : MetricField) (ha : Reg domain A) (hb : Reg domain B)
    (hp : p ∈ domain) :
    nextRow g (A+B) p = nextRow g A p + nextRow g B p := by
  ext s
  have h := ((reg_rate ha hp (Fin.tail s) (s 0)).add
    (reg_rate hb hp (Fin.tail s) (s 0))).value
  simp only [Pi.add_apply,nextRow,h,action_add]
  ring

theorem next_time (g : MetricField) (ha : Reg domain A) (hp : p ∈ domain) (m : ℕ) :
    nextRow g (withTime (mono (m+1)) A) p =
      mono m p • prepend A p + mono (m+1) p • nextRow g A p := by
  ext s
  have h := ((mono_rate m p (s 0)).mul (reg_rate ha hp (Fin.tail s) (s 0))).value
  simp only [Pi.add_apply,nextRow,withTime,prepend,front,action_smul,
    Pi.smul_apply,smul_eq_mul,h]
  ring

theorem next_const (g : MetricField) (A : TensorField l) :
    nextRow g (withTime (mono 0) A) = nextRow g A := by
  simp [show withTime (mono 0) A = A by ext; simp [withTime]]

end RT

end TruthMines.Results.VacuumOneSidedObstruction
