module

public import TruthMines.Results.VacuumOneSidedObstruction.NullFrame
public import TruthMines.Results.VacuumOneSidedObstruction.ReferenceCenter
import Mathlib.Tactic.FinCases

/-! # Adapting the observer to a new local time function -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

variable {E : BasisField} {U : Set Vec} {s t : Vec → ℝ} {p : Vec} {g : MetricField}

/-- At this point the old observer is also normal to the new slice. -/
def timelikeAt (E : BasisField) (t : Vec → ℝ) (p : Vec) :=
  0 < along E 0 t p ∧ ∀ i : I, i ≠ 0 → along E i t p = 0

theorem timelikeAt.values (h : timelikeAt E t p) :
    0 < denom E t p ∧ tiltZ E t p = 0 ∧ tiltX E t p = 0 ∧ tiltY E t p = 0 ∧
    square E t p = 1 := by
  simp [square,lengthSq,tiltZ,tiltX,tiltY,denom,h.2 3 (by decide),h.2 1 (by decide),
    h.2 2 (by decide),h.1]

theorem adapt_id (h : timelikeAt E t p) : adapt E t p = ident := by
  obtain ⟨_,hz,hx,hy,hs⟩ := h.values
  rw [adapt,hz,hx,hy,hs,Real.sqrt_one,boost_ident]

private theorem boost_smooth {z x y h : Vec → ℝ}
    (hz : Smooth U z) (hx : Smooth U x) (hy : Smooth U y) (hh : Smooth U h)
    (hn : ∀ p ∈ U, h p ≠ 0) (a i : I) :
    Smooth U fun p => boost (z p) (x p) (y p) (h p) a i := by
  have hi := hh.inv hn
  have hc : Smooth U fun _ => (1:ℝ) := contDiffOn_const
  have hb := (hc.add hz).mul hi
  have hd := hz.neg.mul hi
  fin_cases a <;> fin_cases i <;> first
    | exact hb
    | exact hx.mul hi
    | exact hy.mul hi
    | exact hd
    | exact hx
    | exact hx.neg
    | exact hy
    | exact hy.neg
    | exact hb.sub hh
    | exact hd.add hh
    | exact contDiffOn_const

theorem adapt_local (hg : vacuum g U) (he : slicing g U s E)
    (hp : p ∈ U) (ht : Smooth U t) (hn : timelikeAt E t p) :
    ∃ V, vacuum g V ∧ p ∈ V ∧ slicing g V t (mix (adapt E t) E) ∧
      (∀ a i, Smooth V fun q => adapt E t q a i) := by
  have ha := smooth_leg hg.1 he.2.1 ht
  have hd : Smooth U (denom E t) := (ha 0).sub (ha 3)
  let W := U ∩ denom E t ⁻¹' Ioi 0
  have hw : IsOpen W := hd.continuousOn.isOpen_inter_preimage hg.1 isOpen_Ioi
  have hwu : W ⊆ U := inter_subset_left
  have hi := (hd.mono hwu).inv (fun _ hq => (show 0 < denom E t _ from hq.2).ne')
  have hz : Smooth W (tiltZ E t) := ((ha 3).mono hwu).mul hi
  have hx : Smooth W (tiltX E t) := ((ha 1).mono hwu).neg.mul hi
  have hy : Smooth W (tiltY E t) := ((ha 2).mono hwu).neg.mul hi
  have hs : Smooth W (square E t) :=
    ((contDiffOn_const.add (contDiffOn_const.mul hz)).sub (hx.pow 2)).sub (hy.pow 2)
  let V := W ∩ square E t ⁻¹' Ioi 0
  have hv : IsOpen V := hs.continuousOn.isOpen_inter_preimage hw isOpen_Ioi
  have hvw : V ⊆ W := inter_subset_left
  have hvu := hvw.trans hwu
  have ht' : ∀ q ∈ V, 0 < square E t q := fun _ hq => hq.2
  have hr := (hs.mono hvw).sqrt (fun _ hq => (ht' _ hq).ne')
  have hm : ∀ a i, Smooth V fun q => adapt E t q a i :=
    boost_smooth (hz.mono hvw) (hx.mono hvw) (hy.mono hvw) hr
      (fun _ hq => (Real.sqrt_pos.mpr (ht' _ hq)).ne')
  refine ⟨V,vacuum_restrict hg hv hvu,⟨⟨hp,hn.values.1⟩,?_⟩,?_,hm⟩
  · change 0 < square E t p
    rw [hn.values.2.2.2.2]
    exact zero_lt_one
  refine ⟨ht.mono hvu,mix_smooth hm (fun a i => (he.2.1 a i).mono hvu),?_⟩
  intro q hq
  have hq' := ht' q hq
  have hq0 : 0 < denom E t q := hq.1.2
  have ha' := adapt_normal hq0 hq'
  refine ⟨mix_ortho (he.2.2 q (hvu hq)).1
    (boost_preserves (Real.sqrt_pos.mpr hq') (Real.sq_sqrt hq'.le)),?_,?_⟩
  · simpa only [ha',ite_true] using mul_pos (Real.sqrt_pos.mpr hq') hq0
  · intro i hi
    simp [ha',hi]

end RT

end TruthMines.Results.VacuumOneSidedObstruction
