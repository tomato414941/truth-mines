module

public import TruthMines.Results.VacuumOneSidedObstruction.RadialTest
import Mathlib.Tactic.Linarith

/-! # The two transverse polarizations constrain the response at the axial wave -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

variable {k : ℕ} {J : Data k → Vec}

def response (J : Data k → Vec) (x y : Data k) (i : I) :=
  fderiv ℝ J x y i

theorem response_cont (h : ContDiff ℝ 1 J) {X : Type*} [TopologicalSpace X]
    {f : X → Data k} (hf : Continuous f) (z : Data k) (i : I) :
    Continuous (fun a => response J (f a) z i) :=
  (continuous_apply i).comp
    (((h.continuous_fderiv one_ne_zero).comp hf).clm_apply continuous_const)

theorem response_deriv (h : ContDiff ℝ 1 J) (x y : Data k) (i : I) (t : ℝ) :
    HasDerivAt (fun s : ℝ => J (x + s • y) i) (response J (x+t • y) y i) t := by
  have hp : HasDerivAt (fun s : ℝ => x + s • y) y t := by
    simpa using ((hasDerivAt_id' t).smul_const y).const_add x
  have hx := ((h.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t hp
  exact ((ContinuousLinearMap.proj i : Vec →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hx)

theorem response_zero {x : Data k} (h : causal (J x))
    (he : J x 0 + J x 3 ≤ 0) : J x 1 = 0 ∧ J x 2 = 0 ∧ J x 0 + J x 3 = 0 := by
  have h₁ := h.2
  norm_num [Fin.sum_univ_three] at h₁
  have h₂ := h.1
  have h₃ : J x 0 ^ 2 ≤ J x 3 ^ 2 := by
    nlinarith [mul_nonpos_of_nonpos_of_nonneg he (show 0 ≤ J x 0 - J x 3 by linarith)]
  refine ⟨?_,?_,le_antisymm he ?_⟩
  · nlinarith [sq_nonneg (J x 2)]
  · nlinarith [sq_nonneg (J x 1)]
  · by_contra! h₄
    nlinarith [sq_nonneg (J x 1), sq_nonneg (J x 2),
      mul_neg_of_neg_of_pos h₄ (show 0 < J x 0 - J x 3 by linarith)]

theorem polarization (h : ContDiff ℝ 1 J) (v w u z : Data k)
    (hbase : ∀ a : ℝ, J (a • v) 1 = 0 ∧ J (a • v) 2 = 0)
    (hx : ∀ a t : ℝ, 0 < t →
      let p := a • v + t • u
      response J p v 1 ≤ response J p w 2 ∧
      2*a*response J p w 2 + 3*t*response J p z 2 = J p 1)
    (hy : ∀ a t : ℝ, 0 < t →
      let p := a • v + t • z
      response J p v 2 ≤ -response J p w 1 ∧
      2*a*response J p w 1 - 3*t*response J p u 1 = -J p 2) :
    response J v u 1 + response J v z 2 ≤ 0 := by
  let X := fun (a t : ℝ) => a • v + t • u
  let Y := fun (a t : ℝ) => a • v + t • z
  let b := fun a t => J (X a t) 1 + J (Y a t) 2
  let c := fun a t => response J (X a t) z 2 + response J (Y a t) u 1
  let d := fun a t => response J (X a t) u 1 + response J (Y a t) z 2
  let e := fun a t => response J (X a t) v 1 + response J (Y a t) v 2
  have hX : Continuous (fun p : ℝ × ℝ => X p.1 p.2) :=
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  have hY : Continuous (fun p : ℝ × ℝ => Y p.1 p.2) :=
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  have ht (a t : ℝ) : HasDerivAt (b a) (d a t) t :=
    (response_deriv h (a • v) u 1 t).add (response_deriv h (a • v) z 2 t)
  have ha (a t : ℝ) : HasDerivAt (fun s => b s t) (e a t) a := by
    have hr (f : Data k) (i : I) : HasDerivAt (fun s : ℝ => J (s • v + f) i)
        (response J (a • v + f) v i) a := by
      simpa only [add_comm f] using response_deriv h f v i a
    exact (hr (t • u) 1).add (hr (t • z) 2)
  have hs (a t : ℝ) (h₁ : 0 ≤ a) (hp : 0 < t) : 2*a*e a t ≤ b a t - 3*t*c a t := by
    obtain ⟨hr,hr'⟩ := hx a t hp
    obtain ⟨hq,hq'⟩ := hy a t hp
    dsimp [b,c,e,X,Y]
    linarith [mul_le_mul_of_nonneg_left hr h₁,mul_le_mul_of_nonneg_left hq h₁]
  have hl : d 1 0 ≤ 0 := transverse_sign (b := b) (c := c) (e := e)
    ((response_cont h hX u 1).add (response_cont h hY z 2))
    ((response_cont h hX z 2).add (response_cont h hY u 1))
    (fun a => by simp [b,X,Y,(hbase a).1,(hbase a).2])
    (fun a => by simp [d,c,X,Y,add_comm]) ht ha hs
  simpa [d,X,Y] using hl

end TruthMines.Results.VacuumOneSidedObstruction
