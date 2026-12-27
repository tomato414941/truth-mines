module

public import TruthMines.Results.VacuumOneSidedObstruction.JetPower
public import TruthMines.Results.VacuumOneSidedObstruction.Algebra
import Mathlib.Tactic.Ring

/-! # All connection terms fall into the smooth remainder -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace Clock

open RT

variable {U : Set Vec} {g : MetricField} {p u : Vec} {c : ℝ} {m n j : ℕ}

theorem regular_derivative (hg : vacuum g U) {s : Vec → ℝ} (hs : Smooth U s) (m : ℕ) :
    Reg U (derivative g s m) := by
  induction m with
  | zero => exact fun _ => hs
  | succ _ ih => exact reg_next hg ih

def perturb (p u : Vec) (c : ℝ) (n : ℕ) (q : Vec) := c * bump p u n q

theorem perturb_smooth (p u : Vec) (c : ℝ) (n : ℕ) : ContDiff ℝ ∞ (perturb p u c n) :=
  contDiff_const.mul (bump_smooth _ _ _)

/-- The exponent j is the order still to be differentiated. -/
def Remainder (g : MetricField) (U : Set Vec) (p u : Vec) (c : ℝ) (n m j : ℕ) :=
  ∃ R : TensorField m, Reg U R ∧ ∀ q ∈ U, derivative g (perturb p u c n) m q =
    bump p u j q • (c • power m u) + bump p u (j+1) q • R q

theorem start (g : MetricField) (U : Set Vec) (p u : Vec) (c : ℝ) (n : ℕ) :
    Remainder g U p u c n 0 n := by
  refine ⟨0,fun _ => contDiffOn_const,?_⟩
  intro q _
  ext s
  simp [derivative,perturb,power,mul_comm]

theorem advance (hg : vacuum g U) (h : Remainder g U p u c n m (j+1)) :
    Remainder g U p u c n (m+1) j := by
  obtain ⟨R,hr,he⟩ := h
  let T : TensorField m := fun _ => c • power m u
  let S := fun q => nextRow g T q + front u (R q) +
    (linear p u q / ((j:ℝ)+1+1)) • nextRow g R q
  have ht : Reg U T := fun _ => contDiffOn_const
  refine ⟨S,?_,?_⟩
  · intro s
    exact ((reg_next hg ht s).add (contDiffOn_const.mul (hr (Fin.tail s)))).add
      (((linear_smooth p u).div_const _).contDiffOn.mul (reg_next hg hr s))
  intro q hq
  ext s
  have hr' := rate_local hg.1 hq (hr (Fin.tail s)) (s 0)
  have hz := const_rate q (s 0) (T q (Fin.tail s))
  have hd := ((bump_rate p u q (s 0) j).mul hz).add
    ((bump_rate p u q (s 0) (j+1)).mul hr')
  have he' : (fun b => bump p u (j+1) b * T q (Fin.tail s) +
      bump p u (j+2) b * R b (Fin.tail s)) =ᶠ[𝓝 q]
      fun b => derivative g (perturb p u c n) m b (Fin.tail s) :=
    Filter.mem_of_superset (hg.1.mem_nhds hq) fun _ hb => congrFun (he _ hb).symm _
  have hd' := (rate_congr he' hd).value
  have ht' : dx (s 0) (fun b => T b (Fin.tail s)) q = 0 := hz.value
  rw [derivative,nextRow,hd',he _ hq,action_add]
  simp only [S,Pi.add_apply,Pi.smul_apply,nextRow,ht']
  simp only [T,action_smul,Pi.smul_apply,smul_eq_mul,front,pure_shift]
  rw [bump_higher p u q (j+1),Nat.cast_succ]
  ring

theorem remainder (hg : vacuum g U) (p u : Vec) (c : ℝ) (n m j : ℕ) (hn : j+m = n) :
    Remainder g U p u c n m j := by
  induction m generalizing j with
  | zero => rw [add_zero] at hn; subst n; exact start _ _ _ _ _ _
  | succ m ih => exact advance hg (ih (j+1) (by omega))

end Clock

end TruthMines.Results.VacuumOneSidedObstruction
