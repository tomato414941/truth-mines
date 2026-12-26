module

public import TruthMines.Results.VacuumOpticalContinuation.Bivectors
public import TruthMines.Core.Geometry.Lorentzian.BelRobinsonPolarization
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Bel–Robinson energy, flux and stress in the ten free Weyl components -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology Pointwise
namespace TruthMines.Results.VacuumOpticalContinuation

namespace Polar

open TruthMines.Core.Geometry.Lorentzian
open PolarizedMaxwell

def Q (A B : STF) := weightedSuper BelRobinson.weight (expand (pair A B))

variable (A B : STF)

/-- A fixed-basis calculation. These are all contractions needed when
differentiating the three observer slots. -/
theorem energy : Q A B 0 0 0 0 = STF.size A B := by
  norm_num [Q,weightedSuper,stressValue,pairing,sqPair,gramEntry,BelRobinson.weight,
    Fin.sum_univ_four,Fin.sum_univ_three,expand,skew,pair,
    STF.size,STF.gram,STF.val]
  ring

theorem momentum (i : Fin 3) : Q A B i.succ 0 0 0 = STF.flux A B i := by
  fin_cases i
  all_goals
    norm_num [Q,weightedSuper,stressValue,pairing,sqPair,gramEntry,BelRobinson.weight,
      Fin.sum_univ_four,Fin.sum_univ_three,expand,skew,pair,STF.stress,STF.size,STF.gram,
      STF.flux,STF.val]
    ring

theorem left (i : Fin 3) : Q A B 0 i.succ 0 0 = STF.flux A B i := by
  fin_cases i
  all_goals
    norm_num [Q,weightedSuper,stressValue,pairing,sqPair,gramEntry,BelRobinson.weight,
      Fin.sum_univ_four,Fin.sum_univ_three,expand,skew,pair,STF.stress,STF.size,STF.gram,
      STF.flux,STF.val]
    ring

theorem right (i : Fin 3) : Q A B 0 0 i.succ 0 = STF.flux A B i := by
  fin_cases i
  all_goals
    norm_num [Q,weightedSuper,stressValue,pairing,sqPair,gramEntry,BelRobinson.weight,
      Fin.sum_univ_four,Fin.sum_univ_three,expand,skew,pair,STF.stress,STF.size,STF.gram,
      STF.flux,STF.val]
    ring

theorem first_stress (i j : Fin 3) : Q A B i.succ j.succ 0 0 = STF.stress A B i j := by
  fin_cases i <;> fin_cases j
  all_goals
    norm_num [Q,weightedSuper,stressValue,pairing,sqPair,gramEntry,BelRobinson.weight,
      Fin.sum_univ_four,Fin.sum_univ_three,expand,skew,pair,STF.stress,STF.size,STF.gram,
      STF.flux,STF.val]
    ring

theorem second_stress (i j : Fin 3) : Q A B i.succ 0 j.succ 0 = STF.stress A B i j := by
  fin_cases i <;> fin_cases j
  all_goals
    norm_num [Q,weightedSuper,stressValue,pairing,sqPair,gramEntry,BelRobinson.weight,
      Fin.sum_univ_four,Fin.sum_univ_three,expand,skew,pair,STF.stress,STF.size,STF.gram,
      STF.flux,STF.val]
    ring

theorem exchange (i j : Fin 4) : Q A B i 0 0 j = Q A B i 0 j 0 := by
  change weightedSuper _ _ i 0 0 j = weightedSuper _ _ i 0 j 0
  have h (F G : Fin 4 → Fin 4 → ℝ) : stressValue BelRobinson.weight F G i 0 =
      stressValue BelRobinson.weight G F i 0 := by
    have p : sqPair BelRobinson.weight F G = sqPair BelRobinson.weight G F := by
      unfold sqPair
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm (F l k)]
    rw [stressValue,stressValue,p,add_comm]
  have hs : gramEntry BelRobinson.weight 0 j = gramEntry BelRobinson.weight j 0 := by
    by_cases hj : j = 0 <;> simp [gramEntry,hj,Ne.symm]
  simp only [weightedSuper,hs]
  congr 1
  exact Finset.sum_congr rfl fun k _ => congrArg (_ * ·) (h _ _)

end Polar

end TruthMines.Results.VacuumOpticalContinuation
