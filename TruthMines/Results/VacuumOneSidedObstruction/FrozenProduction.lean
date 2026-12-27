module

public import TruthMines.Results.VacuumOneSidedObstruction.Freeze
public import TruthMines.Results.VacuumOneSidedObstruction.Elimination
import Mathlib.Tactic.Linarith

/-! # The free time contribution cancels at a fixed observation point -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace Clock

open Wave

variable {k : ℕ} {g : MetricField} {p : Vec} {s : Vec → ℝ} {E : BasisField}
  {J : Reading k 0 → Vec}

def timeTerm (J : Reading k 0 → Vec) (q : Data k) :=
  ∑ a, fderiv ℝ J (fixed q) (velocity k a) a

theorem frozen_value (h : Prepared g E p s) :
    flux J g s E p = (J ∘ fixed) (record k g E p) :=
  congrArg J (variation h 0 k).same

theorem frozen_rate (h : Prepared g E p s) (hj : ContDiff ℝ 1 J) :
    production J g s E p = measured g E p (J ∘ fixed) + timeTerm J (record k g E p) := by
  unfold production measured divergence timeTerm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hd := ((variation h a k).chain (hj.differentiable one_ne_zero _)).linear
    (ContinuousLinearMap.proj a : Vec →L[ℝ] ℝ)
  have hv : along E a (fun q => flux J g s E q a) p =
      along E a (fun q => (J ∘ fixed) (record k g E q) a) p +
        fderiv ℝ J (fixed (record k g E p)) (velocity k a) a := hd.rate
  rw [hv,frozen_value h,add_right_comm]

theorem Candidate.positive (h : Candidate J) : Wave.positive (J ∘ fixed) := by
  rintro g E p ⟨s,hs⟩
  have he := frozen_value (J := J) hs
  unfold flux at he
  rw [← he]
  obtain ⟨_,hg,hp,ht⟩ := hs.slice
  exact h.energy _ _ hg _ _ ht _ hp

theorem Candidate.bounded (h : Candidate J) : Wave.boundedAbove (J ∘ fixed) := by
  intro g p e
  let q : Data k := fun i => express e (curvature g i.val p)
  obtain ⟨C,hC⟩ := h.upper g p e 1 1 0 (J (fixed q))
  refine ⟨C - timeTerm J q,?_⟩
  rintro E ⟨s,hs⟩ he hn
  have hq : record k g E p = q := by unfold record; rw [he]
  obtain ⟨U,hg,hp,ht⟩ := hs.slice
  have hv : flux J g s E p = J (fixed q) := by rw [frozen_value hs,hq]; rfl
  have hr : production J g s E p ≤ C :=
    hC U hg hp s E ht he hs.value hs.speed hv (.inl hn)
  rw [frozen_rate hs h.diff,hq] at hr
  linarith

end Clock

end TruthMines.Results.VacuumOneSidedObstruction
