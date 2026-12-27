module

public import TruthMines.Results.VacuumOneSidedObstruction.Adapt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # First-order effect of a clock change fixing the null axis to first order -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

open Wave

theorem boost_rate {p : Vec} {i : I} {z x y : Vec → ℝ} {a b : ℝ}
    (hz : Rate p i z 0) (hx : Rate p i x a) (hy : Rate p i y b)
    (z0 : z p = 0) (x0 : x p = 0) (y0 : y p = 0) (j l : I) :
    dx i (fun q => boost (z q) (x q) (y q) √(lengthSq (z q) (x q) (y q)) j l) p =
      a * Ax j l + b * Ay j l := by
  let H := fun q => lengthSq (z q) (x q) (y q)
  have h0 : H p = 1 := by simp [H,lengthSq,x0,y0,z0]
  have hs : Rate p i H 0 := by
    refine ((((const_rate p i 1).add ((const_rate p i 2).mul hz)).sub
      (hx.pow 2)).sub (hy.pow 2)).eq ?_
    norm_num [x0,y0]
  have hr : Rate p i (fun q => √(H q)) 0 :=
    (hs.sqrt (by simp [h0])).eq (by simp)
  have hi : Rate p i (fun q => (√(H q))⁻¹) 0 :=
    (hr.inv (by simp [h0])).eq (by simp)
  have ht := ((const_rate p i 1).add hz).mul hi
  have hu := hz.neg.mul hi
  have hX := ((hx.mul hi).eq (b := a) (by simp [h0])).value
  have hY := ((hy.mul hi).eq (b := b) (by simp [h0])).value
  have ht0 := (ht.eq (b := 0) (by simp)).value
  have hu0 := (hu.eq (b := 0) (by simp)).value
  have ht1 := ((ht.sub hr).eq (b := 0) (by simp)).value
  have hu1 := ((hu.add hr).eq (b := 0) (by simp)).value
  fin_cases j <;> fin_cases l <;> norm_num [Ax_rows,Ay_rows,X,Y] <;> first
    | exact ht0
    | exact hu0
    | exact ht1
    | exact hu1
    | exact hx.value
    | exact hy.value
    | exact hX
    | exact hY
    | exact hx.neg.value
    | exact hy.neg.value
    | exact (const_rate p i 0).value
    | exact (const_rate p i 1).value

theorem adapt_rate {E : BasisField} {p : Vec} {i : I} {t : Vec → ℝ} {a b : ℝ}
    (h : timelikeAt E t p) (h0 : DifferentiableAt ℝ (along E 0 t) p)
    (h3 : Rate p i (along E 3 t) 0)
    (h1 : Rate p i (along E 1 t) (-a * along E 0 t p))
    (h2 : Rate p i (along E 2 t) (-b * along E 0 t p)) (j l : I) :
    dx i (fun q => adapt E t q j l) p = a * Ax j l + b * Ay j l := by
  obtain ⟨hl,hz,hx,hy,_⟩ := h.values
  have hd : Rate p i (denom E t) (dx i (along E 0 t) p - 0) :=
    (Rate.sub ⟨h0,rfl⟩ h3)
  have hi := hd.inv hl.ne'
  refine boost_rate (h3.mul hi |>.eq ?_) (h1.neg.mul hi |>.eq ?_)
    (h2.neg.mul hi |>.eq ?_) hz hx hy j l
  · simp [h.2 3 (by decide)]
  · simp [denom,h.2 1 (by decide),h.2 3 (by decide),h.1.ne']
  · simp [denom,h.2 2 (by decide),h.2 3 (by decide),h.1.ne']

end RT

end TruthMines.Results.VacuumOneSidedObstruction
