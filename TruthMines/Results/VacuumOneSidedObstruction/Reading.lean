module

public import TruthMines.Results.VacuumOneSidedObstruction.Statement.Clock

/-! # Separating the highest clock derivative from the lower observations -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace Clock

variable {k r : ℕ}

def append (x : Reading k r) (T : ArrayR (r+2)) : Reading k (r+1) :=
  (x.1,x.2.1,x.2.2.1,Fin.snoc (α := fun i : Fin (r+1) => ArrayR (i.val+2)) x.2.2.2 T)

theorem append_cast (x : Reading k r) (T : ArrayR (r+2)) (i : Fin r) :
    (append x T).2.2.2 i.castSucc = x.2.2.2 i := by
  simp [append]

theorem append_last (x : Reading k r) (T : ArrayR (r+2)) :
    (append x T).2.2.2 (Fin.last r) = T := by
  simp [append]

theorem reading_ext {x y : Reading k (r+1)}
    (h : x.1 = y.1) (ht : x.2.1 = y.2.1) (hl : x.2.2.1 = y.2.2.1)
    (hc : ∀ i : Fin r, x.2.2.2 i.castSucc = y.2.2.2 i.castSucc)
    (hh : x.2.2.2 (Fin.last r) = y.2.2.2 (Fin.last r)) : x = y := by
  exact Prod.ext h (Prod.ext ht (Prod.ext hl (funext fun i => Fin.lastCases hh hc i)))

def lastMap (k r : ℕ) : ArrayR (r+2) →L[ℝ] Reading k (r+1) :=
  LinearMap.toContinuousLinearMap {
    toFun := append 0
    map_add' := by
      intro u w
      apply reading_ext
      all_goals simp [append]
    map_smul' := by
      intro c u
      apply reading_ext
      all_goals simp [append] }

theorem lastMap_apply (T : ArrayR (r+2)) : lastMap k r T = append 0 T := rfl

def pad (k r : ℕ) : Reading k r →L[ℝ] Reading k (r+1) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => append x 0
    map_add' := by
      intro u w
      apply reading_ext
      all_goals simp [append]
    map_smul' := by
      intro c u
      apply reading_ext
      all_goals simp [append] }

theorem pad_apply (x : Reading k r) : pad k r x = append x 0 := rfl

theorem append_eq (x : Reading k r) (T : ArrayR (r+2)) :
    append x T = pad k r x + lastMap k r T := by
  apply reading_ext
  all_goals simp [lastMap_apply,pad_apply,append]

theorem append_rate (x : Reading k r) (T : ArrayR (r+2)) :
    HasFDerivAt (append x) (lastMap k r) T := by
  rw [show append x = fun T => pad k r x + lastMap k r T from funext (append_eq x)]
  exact (lastMap k r).hasFDerivAt.const_add _

theorem readout_succ (k r : ℕ) (g : MetricField) (s : Vec → ℝ) (E : BasisField) (p : Vec) :
    readout k (r+1) g s E p = append (readout k r g s E p)
      (sym (r+2) (express (E p) (derivative g s (r+2) p))) := by
  apply reading_ext
  · rfl
  · rfl
  · rfl
  · intro i; rw [append_cast]; rfl
  · rw [append_last]; rfl

end Clock

end TruthMines.Results.VacuumOneSidedObstruction
