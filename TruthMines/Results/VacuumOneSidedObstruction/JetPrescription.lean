module

public import TruthMines.Results.VacuumOneSidedObstruction.JetRemainder
public import TruthMines.Results.VacuumOneSidedObstruction.Evaluation
import Mathlib.Tactic.Ring

/-! # Every pure symmetric tensor is a realizable first variation -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace Clock

open RT

variable {g : MetricField} {U : Set Vec} {p : Vec}

theorem express_power (e : Frame) (u : Vec) (m : ℕ) :
    express e (power m u) = power m (act e u) := by
  induction m with
  | zero => ext; simp [express,power]
  | succ m ih =>
    have h (w : Vec) : power (m+1) w = front w (power m w) := funext (pure_shift w m)
    rw [h,h,express_front,ih]

def dual (g : Mat) (e : Frame) (v : Vec) : Vec := fun i =>
  ∑ a, (eta a * v a) * ∑ l, g i l * e a l

theorem act_dual {m : Mat} {e : Frame} (he : orthonormal m e) (v : Vec) :
    act e (dual m e v) = v := by
  funext b
  have h : act e (dual m e v) b = ∑ a, (eta a*v a)*innerAt m (e b) (e a) := by
    simp only [act,dual,innerAt,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  unfold orthonormal at he
  rw [h]
  simp only [he,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  by_cases hb : b = 0 <;> simp [eta,hb]

/-- Coordinate polynomial, with tensor power prescribed in the observer frame. -/
def kick (g : MetricField) (p : Vec) (e : Frame) (v : Vec) (c : ℝ) (n : ℕ) :=
  perturb p (dual (g p) e v) c n

theorem kick_smooth (g : MetricField) (p : Vec) (e : Frame) (v : Vec) (c : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (kick g p e v c n) := perturb_smooth _ _ _ _

theorem kick_below (hg : vacuum g U) (hp : p ∈ U) (e : Frame) (v : Vec) (c : ℝ)
    {m n : ℕ} (hm : m < n) : derivative g (kick g p e v c n) m p = 0 := by
  obtain ⟨_,_,hr⟩ := remainder hg p (dual (g p) e v) c n m (n-m-1+1) (by omega)
  rw [kick,hr _ hp]
  simp

theorem kick_top (hg : vacuum g U) (hp : p ∈ U) {e : Frame}
    (he : orthonormal (g p) e) (v : Vec) (c : ℝ) (n : ℕ) :
    express e (derivative g (kick g p e v c n) n p) = c • power n v := by
  obtain ⟨_,_,hr⟩ := remainder hg p (dual (g p) e v) c n n 0 (by simp)
  rw [kick,hr _ hp,bump_zero,bump_center,one_smul,zero_smul,add_zero,
    express_smul,express_power,act_dual he]

end Clock

end TruthMines.Results.VacuumOneSidedObstruction
