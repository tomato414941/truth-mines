module

public import TruthMines.Results.VacuumOneSidedObstruction.ClockShift
public import TruthMines.Results.VacuumOneSidedObstruction.Comparison
import Mathlib.Tactic.Ring

/-! # Reading the next covariant differential in the divergence -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace Clock

open RT

variable {g : MetricField} {U : Set Vec} {p : Vec} {s f : Vec → ℝ}
  {E A : BasisField} {n : ℕ} {v : Vec} {c : ℝ}

def jet (g : MetricField) (s : Vec → ℝ) (E : BasisField) (m : ℕ) (q : Vec) :=
  express (E q) (derivative g s m q)

theorem add_derivative (hg : vacuum g U) (hs : Smooth U s) (hf : Smooth U f) (m : ℕ) :
    ∀ p ∈ U, derivative g (s+f) m p = derivative g s m p + derivative g f m p := by
  induction m with
  | zero => intro p _; rfl
  | succ m ih =>
    intro p hp
    ext l
    have ha := (rate_local hg.1 hp (regular_derivative hg hs m (Fin.tail l)) (l 0)).add
      (rate_local hg.1 hp (regular_derivative hg hf m (Fin.tail l)) (l 0))
    have he : (fun q => derivative g s m q (Fin.tail l) + derivative g f m q (Fin.tail l))
        =ᶠ[𝓝 p] fun q => derivative g (s+f) m q (Fin.tail l) :=
      Filter.mem_of_superset (hg.1.mem_nhds hp) fun _ hq => congrFun (ih _ hq).symm _
    simp only [derivative,nextRow,(rate_congr he ha).value,ih p hp,action_add,Pi.add_apply]
    ring

theorem add_jet (hg : vacuum g U) (hs : Smooth U s) (hf : Smooth U f) (m : ℕ) (hp : p ∈ U) :
    jet g (s+f) E m p = jet g s E m p + jet g f E m p := by
  simp only [jet,add_derivative hg hs hf m p hp,express_add]

theorem diff_jet (hg : vacuum g U) (hp : p ∈ U) (hs : Smooth U s)
    (he : ∀ a i, Smooth U fun q => E q a i) (m : ℕ) (l : Slots m) :
    DifferentiableAt ℝ (fun q => jet g s E m q l) p :=
  (rate_local hg.1 hp (reg_express he (regular_derivative hg hs m) l) 0).diff

theorem jet_zero_rate (hg : vacuum g U) (hp : p ∈ U) (hf : Smooth U f)
    (he : FrameDiff E p) (m : ℕ) (hz : derivative g f m p = 0) (a : I) (l : Slots m) :
    fderiv ℝ (fun q => jet g f E m q l) p (E p a) =
      part (jet g f E (m+1) p) a l := by
  have hd (r : Slots m) : DifferentiableAt ℝ (fun q => derivative g f m q r) p :=
    (rate_local hg.1 hp (regular_derivative hg hf m r) 0).diff
  unfold part jet
  rw [express_rate hd _ _ _ he,express_at]
  have hd' (r : Slots m) : fderiv ℝ (fun q => derivative g f m q r) p (E p a) =
      ∑ i, E p a i * derivative g f (m+1) p (Fin.cons i r) := by
    rw [directional]
    simp only [derivative,nextRow,Fin.cons_zero,Fin.tail_cons,hz,action_zero,Pi.zero_apply,sub_zero]
  simp only [hd',hz,Pi.zero_apply,zero_mul,add_zero,coeff,express,part,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Clock

end TruthMines.Results.VacuumOneSidedObstruction
