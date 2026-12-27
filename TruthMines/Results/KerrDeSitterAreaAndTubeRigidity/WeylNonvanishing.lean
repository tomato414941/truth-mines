module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Statement.Curvature
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Complex.Convex
import Mathlib.Tactic

/-! # The surviving Weyl scalar cannot have an isolated zero

After both transverse curvatures equal −E, the two unshifted Bianchi
equations are a homogeneous transport system. Restrict it to a real line
segment and use the ordinary uniqueness estimate; no inverse of E occurs. -/
@[expose] public section
noncomputable section
open Complex Set Filter
open scoped ComplexConjugate Topology
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FourCurrent

private theorem real_direction (f:ℂ→ℂ) (z w:ℂ) :
    fderiv ℝ f z w=w*d (-I) f z+conj w*d I f z := by
  let L:=fderiv ℝ f z
  have split : w.re • (1:ℂ)+w.im • I=w:=by
    apply Complex.ext <;> simp [Complex.real_smul,Complex.mul_re,Complex.mul_im]
  calc
    L w=L (w.re • (1:ℂ)+w.im • I):=congrArg L split.symm
    _=(w.re:ℂ)*L 1+(w.im:ℂ)*L I:=by rw [map_add,map_smul,map_smul];rfl
    _=w*d (-I) f z+conj w*d I f z:=by
      change _=w*((L 1+(-I)*L I)/2)+conj w*((L 1+I*L I)/2)
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
        Complex.div_ofNat_re,Complex.div_ofNat_im] <;> ring

theorem zero_along_chord {Ω:Set ℂ} (conv:Convex ℝ Ω) {b:OrbitFrame} {Λ:ℝ}
    (equations:∀ z∈Ω,b.Regular z ∧ b.Equations Λ z ∧ b.Np z= -b.E z ∧ b.Nm z= -b.E z)
    {z:ℂ} (iz:z∈Ω) (h0:b.E z=0) : ∀ w∈Ω,b.E w=0 := by
  intro w iw
  let v:=w-z
  let γ:ℝ→ℂ:=AffineMap.lineMap z w
  let e:=fun s:ℝ=>b.E (γ s)
  let a:=fun s:ℝ=> -(3/2:ℂ)*(v*(b.C (γ s)+b.L (γ s))+conj v*(b.A (γ s)+conj (b.L (γ s))))
  have der (t:ℝ) : HasDerivAt γ v t:=AffineMap.hasDerivAt_lineMap
  have image (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : γ t∈Ω:=conv.lineMap_mem iz iw ht
  have ed (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : HasDerivAt e (a t*e t) t := by
    obtain ⟨reg,eq,p,m⟩:=equations _ (image t ht)
    have c:=reg.curvature.hasFDerivAt.comp_hasDerivAt t (der t)
    apply c.congr_deriv
    rw [real_direction,eq.eM,eq.eI,p,m]
    dsimp only [a,e];ring
  have ac : ContinuousOn a (Icc 0 1):=by
    intro t it
    have reg:=(equations _ (image t it)).1
    have γc:ContinuousAt γ t:=(der t).continuousAt
    have dc:=reg.frameC.continuousAt.comp γc;have lc:=reg.density.continuousAt.comp γc
    have da:=reg.frameA.continuousAt.comp γc;have lb:=Complex.continuous_conj.continuousAt.comp lc
    exact (continuousAt_const.mul ((continuousAt_const.mul (dc.add lc)).add
      (continuousAt_const.mul (da.add lb)))).continuousWithinAt
  obtain ⟨K,bnd⟩:=isCompact_Icc.exists_bound_of_continuousOn ac
  have v0 : e 0=0:=by simpa [e,γ] using h0
  have all:=eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K:=K)
    (fun t ht=>(ed t ht).continuousAt.continuousWithinAt)
    (fun t ht=>(ed t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt) v0
    (fun t ht=>by rw [norm_mul];exact mul_le_mul_of_nonneg_right (bnd t ⟨ht.1,ht.2.le⟩) (norm_nonneg _))
  simpa [γ,e] using all 1 (right_mem_Icc.mpr (by norm_num : (0:ℝ)≤1))

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FourCurrent
