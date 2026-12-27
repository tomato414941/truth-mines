module

public import TruthMines.Results.VacuumOneSidedObstruction.ChangedReading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Unbounded production unless the highest clock symbol vanishes -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace Clock

open RT

variable {g : MetricField} {p : Vec} {s f : Vec → ℝ}
  {E A : BasisField} {n : ℕ} {v : Vec} {c : ℝ}
variable {k r : ℕ} {J : Reading k (r+1) → Vec}

def flux {k r : ℕ} (J : Reading k r → Vec) (g : MetricField) (s : Vec → ℝ)
    (E : BasisField) (p : Vec) := J (readout k r g s E p)

def production {k r : ℕ} (J : Reading k r → Vec) (g : MetricField) (s : Vec → ℝ)
    (E : BasisField) (p : Vec) := divergence g E (flux J g s E) p

def highest (J : Reading k (r+1) → Vec) (T : Reading k (r+1)) (v : Vec) :=
  contract v (fderiv ℝ J T (lastMap k r (power (r+2) v)))

theorem Shift.spin (h : Shift g p s E v c (r+3) f A) (i j l : I) :
    spin g A p i j l = spin g E p i j l := by
  rw [(h.fixed (by omega)).spin_eq h.old.admitted]
  simp

theorem Shift.div_change (h : Shift g p s E v c (r+3) f A)
    (hj : ContDiff ℝ 1 J) : production J g (s+f) A p =
      production J g s E p + c * highest J (readout k (r+1) g s E p) v := by
  have hv : flux J g (s+f) A p = flux J g s E p :=
    congrArg J (h.read_eq k (r+1) (by omega))
  unfold production divergence highest contract
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hc := (h.readout_rate k a).chain (hj.differentiable one_ne_zero _)
  have hd := (hc.linear (ContinuousLinearMap.proj a : Vec →L[ℝ] ℝ)).rate
  change fderiv ℝ (fun q => flux J g (s+f) A q a) p (E p a) =
    fderiv ℝ (fun q => flux J g s E q a) p (E p a) +
      fderiv ℝ J (readout k (r+1) g s E p)
        (lastMap k r ((c*v a) • power (r+2) v)) a at hd
  simp only [along,h.same,hd,hv,h.spin,map_smul,Pi.smul_apply,smul_eq_mul]
  ring

theorem force_zero (hs : Slice g p s E) (hj : ContDiff ℝ 1 J)
    (hb : bounded J) (v : Vec) : highest J (readout k (r+1) g s E p) v = 0 := by
  obtain ⟨C,hC⟩ := hb g p (E p) (s p) (along E 0 s p) (fun a b => spin g E p a 0 b)
    (J (readout k (r+1) g s E p))
  have hbound (c : ℝ) : production J g s E p +
      c * highest J (readout k (r+1) g s E p) v ≤ C := by
    obtain ⟨f,A,h⟩ := hs.prescribe v c (n := r+3) (by omega)
    rw [← h.div_change hj]
    obtain ⟨U,hg,hp,ha⟩ := h.current
    exact hC U hg hp (s+f) A ha h.same (h.time (by omega)) (h.speed (by omega))
      (congrArg J (h.read_eq k (r+1) (by omega)))
      (.inr ⟨Nat.succ_pos _,fun a b => h.spin a 0 b⟩)
  by_contra he
  have h := hbound ((C+1-production J g s E p) / highest J (readout k (r+1) g s E p) v)
  rw [div_mul_cancel₀ _ he] at h
  linarith

end Clock

end TruthMines.Results.VacuumOneSidedObstruction
