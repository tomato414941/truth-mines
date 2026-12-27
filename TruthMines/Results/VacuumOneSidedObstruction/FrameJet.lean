module

public import TruthMines.Results.VacuumOneSidedObstruction.Rate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The metric jet in an expanding chart -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

/-- The eight scalars used by the connection, d being the angular metric entry. -/
structure Jet where
  r : ℝ
  d : ℝ
  b : ℝ
  x : ℝ
  y : ℝ
  c : ℝ
  u : ℝ
  v : ℝ

structure Extra where
  xx : ℝ
  xy : ℝ
  cc : ℝ
  cx : ℝ
  cy : ℝ
  ux : ℝ
  uy : ℝ

def jet (w : Profile) (p : Vec) : Jet :=
  ⟨r p, size w p, b w p, x w p, y w p, c w p, u w p, v w p⟩

def extra (w : Profile) (p : Vec) : Extra :=
  ⟨dx 2 (x w) p, dx 3 (x w) p, dx 0 (c w) p, dx 2 (c w) p,
    dx 3 (c w) p, dx 2 (u w) p, dx 3 (u w) p⟩

def dr : Vec := ![0,1,0,0]
def df (j : Jet) : Vec := ![j.b,0,j.x,j.y]
def db (j : Jet) : Vec := ![j.c,0,j.u,j.v]

def diffJet (j : Jet) (e : Extra) (i : I) : Jet :=
  ⟨dr i, 2*j.d*(dr i*j.r⁻¹ - df j i), db j i,
    ![j.u,0,e.xx,e.xy] i, ![j.v,0,e.xy,-e.xx] i,
    ![e.cc,0,e.cx,e.cy] i, ![e.cx,0,e.ux,e.uy] i,
    ![e.cy,0,e.uy,-e.ux] i⟩

theorem commute {f : Vec → ℝ} (h : ContDiff ℝ ∞ f) (i j : I) :
    dx i (dx j f) = dx j (dx i f) :=
  funext fun q => Coordinate.partial_comm axis isOpen_univ h.contDiffOn (mem_univ q) i j

theorem dx_zero (i : I) : dx i 0 = 0 := funext fun p => (const_rate p i 0).value

theorem dx_neg {f : Vec → ℝ} (h : ContDiff ℝ ∞ f) (i : I) :
    dx i (-f) = -(dx i f) := funext fun p => (rate_of_smooth h p i).neg.value

theorem b_independent (w : Profile) : dx 1 (b w) = 0 := by
  rw [b,commute w.smooth 1 0,w.independent,dx_zero]

theorem b_harmonic (w : Profile) : dx 3 (dx 3 (b w)) = -(dx 2 (dx 2 (b w))) := by
  rw [b, commute w.smooth 3 0, commute (partial_smooth w.smooth 3) 3 0,
    w.harmonic, dx_neg (partial_smooth (partial_smooth w.smooth 2) 2),
    commute w.smooth 2 0, commute (partial_smooth w.smooth 2) 2 0]

theorem r_rate (p : Vec) (i : I) : Rate p i r (dr i) := by
  refine (co_rate p i 1).eq ?_
  fin_cases i <;> norm_num [dr]

theorem f_rate (w : Profile) (p : Vec) (i : I) :
    Rate p i w.f (df (jet w p) i) := by
  refine (rate_of_smooth w.smooth p i).eq ?_
  fin_cases i <;> first | rfl | exact congrFun w.independent p

theorem b_rate (w : Profile) (p : Vec) (i : I) :
    Rate p i (b w) (db (jet w p) i) := by
  refine (rate_of_smooth (b_smooth w) p i).eq ?_
  fin_cases i <;> first | rfl | exact congrFun (b_independent w) p

theorem scale_rate (w : Profile) (p : Vec) (i : I) :
    Rate p i (scale w) (dr i * Real.exp (-w.f p) - scale w p * df (jet w p) i) := by
  refine ((r_rate p i).mul (f_rate w p i).neg.exp).eq ?_
  unfold scale
  ring

theorem size_rate (w : Profile) {p : Vec} (hp : p ∈ domain) (i : I) :
    Rate p i (size w) (2*size w p*(dr i*(r p)⁻¹ - df (jet w p) i)) := by
  have hr := (r_pos hp).ne'
  refine ((scale_rate w p i).pow 2).eq ?_
  norm_num [size,scale]
  field_simp

end RT

end TruthMines.Results.VacuumOneSidedObstruction
