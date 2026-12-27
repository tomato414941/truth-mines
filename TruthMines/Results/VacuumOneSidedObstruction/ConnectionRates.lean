module

public import TruthMines.Results.VacuumOneSidedObstruction.Connection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Differentiating the Levi-Civita connection -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

def delta (j s : Jet) : I → Mat :=
  let ar := -s.r/j.r^2
  let ad := -s.d/j.d^2
  let h := s.d * j.r⁻¹ + j.d * ar
  let m := s.r*(2*j.b^2-j.c)+j.r*(4*j.b*s.b-s.c)
  let n := s.d*j.b+j.d*s.b
  let a := -(s.r*j.u+j.r*s.u)
  let l := -(s.r*j.v+j.r*s.v)
  let da := a*j.d⁻¹ + -(j.r*j.u)*ad
  let dl := l*j.d⁻¹ + -(j.r*j.v)*ad
  ![!![s.b,0,0,0; 0,0,0,0; 0,0,h,0; 0,0,0,h],
    !![m,-s.b,a,l; -s.b,0,0,0; a,0,n,0; l,0,0,n],
    !![da,0,-s.b,0; 0,0,ar,0; -s.b,ar,-s.x,-s.y; 0,0,-s.y,s.x],
    !![dl,0,0,-s.b; 0,0,0,ar; 0,0,s.y,-s.x; -s.b,ar,-s.x,-s.y]]

set_option maxHeartbeats 900000 in
theorem delta_rate (w : Profile) {p : Vec} (hp : p ∈ domain) (i a l m : I) :
    Rate p i (fun q => gamma (jet w q) a l m)
      (delta (jet w p) (diffJet (jet w p) (extra w p) i) a l m) := by
  generalize he : diffJet (jet w p) (extra w p) i = s
  have hs := rates w hp i
  rw [he] at hs
  have hr := hs.rad.inv (r_pos hp).ne'
  have hd := hs.sq.inv (size_pos w hp).ne'
  have h := hs.sq.mul hr
  have n := hs.sq.mul hs.time
  have k := hs.rad.mul (((const_rate p i 2).mul (hs.time.pow 2)).sub hs.twice)
  have k' : Rate p i (fun q => r q*(2*(b w q)^2-c w q))
      (s.r*(2*(b w p)^2-c w p)+r p*(4*b w p*s.b-s.c)) := by
    refine k.eq ?_
    norm_num only [Nat.cast_ofNat, Nat.reduceSub,pow_one]
    ring
  have u0 := (hs.rad.mul hs.crossX).neg
  have v0 := (hs.rad.mul hs.crossY).neg
  have du0 := u0.mul hd
  have dv0 := v0.mul hd
  have zz := const_rate p i 0
  fin_cases a <;> fin_cases l <;> fin_cases m <;>
    first | exact zz | exact hs.time.neg | exact hs.time | exact hs.left.neg
          | exact hs.right.neg | exact hs.left | exact hs.right | exact hr
          | exact h | exact n | exact u0 | exact v0 | exact du0 | exact dv0 | exact k'

theorem d_connection (w : Profile) {p : Vec} (hp : p ∈ domain) (i a l m : I) :
    dx i (fun q => christ (metric w) q a l m) p =
      delta (jet w p) (diffJet (jet w p) (extra w p) i) a l m := by
  have he : (fun q => christ (metric w) q a l m) =ᶠ[𝓝 p] fun q => gamma (jet w q) a l m :=
    Filter.mem_of_superset (open_domain.mem_nhds hp) fun _ hq => connection w hq a l m
  have hd := delta_rate w hp i a l m
  exact (congrArg (fun f : Vec →L[ℝ] ℝ => f (axis i)) he.fderiv_eq).trans hd.value

end RT

end TruthMines.Results.VacuumOneSidedObstruction
