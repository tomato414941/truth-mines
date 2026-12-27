module

public import TruthMines.Results.VacuumOneSidedObstruction.FrameJet
import Mathlib.Tactic.FinCases

/-! # Mixed and transverse derivatives of the harmonic data -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

structure Rates (w : Profile) (p : Vec) (i : I) (j : Jet) : Prop where
  rad : Rate p i r j.r
  sq : Rate p i (size w) j.d
  time : Rate p i (b w) j.b
  left : Rate p i (x w) j.x
  right : Rate p i (y w) j.y
  twice : Rate p i (c w) j.c
  crossX : Rate p i (u w) j.u
  crossY : Rate p i (v w) j.v

theorem independent_partial {f : Vec → ℝ} (h : ContDiff ℝ ∞ f) (h1 : dx 1 f = 0)
    (j : I) : dx 1 (dx j f) = 0 := by
  rw [commute h 1 j,h1,dx_zero]

theorem rates (w : Profile) {p : Vec} (hp : p ∈ domain) (i : I) :
    Rates w p i (diffJet (jet w p) (extra w p) i) := by
  refine ⟨r_rate p i, size_rate w hp i, b_rate w p i, ?_, ?_, ?_, ?_, ?_⟩
  · refine (rate_of_smooth (partial_smooth w.smooth 2) p i).eq ?_
    fin_cases i
    · exact congrFun (commute w.smooth 0 2) p
    · exact congrFun (independent_partial w.smooth w.independent 2) p
    · rfl
    · rfl
  · refine (rate_of_smooth (partial_smooth w.smooth 3) p i).eq ?_
    fin_cases i
    · exact congrFun (commute w.smooth 0 3) p
    · exact congrFun (independent_partial w.smooth w.independent 3) p
    · exact congrFun (commute w.smooth 2 3) p
    · exact congrFun w.harmonic p
  · refine (rate_of_smooth (partial_smooth (b_smooth w) 0) p i).eq ?_
    fin_cases i
    · rfl
    · exact congrFun (independent_partial (b_smooth w) (b_independent w) 0) p
    · rfl
    · rfl
  · refine (rate_of_smooth (partial_smooth (b_smooth w) 2) p i).eq ?_
    fin_cases i
    · exact congrFun (commute (b_smooth w) 0 2) p
    · exact congrFun (independent_partial (b_smooth w) (b_independent w) 2) p
    · rfl
    · rfl
  · refine (rate_of_smooth (partial_smooth (b_smooth w) 3) p i).eq ?_
    fin_cases i
    · exact congrFun (commute (b_smooth w) 0 3) p
    · exact congrFun (independent_partial (b_smooth w) (b_independent w) 3) p
    · exact congrFun (commute (b_smooth w) 2 3) p
    · exact congrFun (b_harmonic w) p

end RT

end TruthMines.Results.VacuumOneSidedObstruction
