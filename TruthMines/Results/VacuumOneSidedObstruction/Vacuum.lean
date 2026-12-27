module

public import TruthMines.Results.VacuumOneSidedObstruction.CurvatureAlgebra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The full Riemann tensor and vacuum equations on the positive-radius chart -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

theorem curvature_entries (w : Profile) {p : Vec} (hp : p ∈ domain) (a b i l : I) :
    curv (metric w) p a b i l = components (jet w p) (extra w p) a b i l := by
  rw [← all_pairs (jet w p) (extra w p) (r_pos hp).ne' (size_pos w hp).ne' i l a b]
  unfold curv Coordinate.riemann
  simp only [d_connection w hp,connection w hp,Finset.sum_sub_distrib,halfCurv]
  ring

theorem trace_zero (j : Jet) (e : Extra) (a b : I) :
    ∑ m, components j e m a m b = 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_four,components,column]

theorem is_vacuum (w : Profile) : vacuum (metric w) domain := by
  refine ⟨open_domain, fun i j => (metric_smooth w i j).contDiffOn, ?_⟩
  intro p hp
  refine ⟨metric_symm w p, metric_det w hp, fun i j => ?_⟩
  simp only [Coordinate.ricci,curvature_entries w hp]
  exact trace_zero _ _ _ _

end RT

end TruthMines.Results.VacuumOneSidedObstruction
