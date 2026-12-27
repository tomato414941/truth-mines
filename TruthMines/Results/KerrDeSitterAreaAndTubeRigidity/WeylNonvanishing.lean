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

private theorem transport_real {v B C A L Hp Hm : ℂ} {da : ℝ}
    (t : Hp+conj B-conj L-A=0) (u : Hm-B-L-C=0)
    (s : (↑(2*da):ℂ)=v*Hm+conj v*Hp) :
    (-(3/2:ℂ)*(v*(C+L)+conj v*(A+conj L))).re= -3*da := by
  have eq : v*(C+L)+conj v*(A+conj L)=(↑(2*da):ℂ)-v*B+conj (v*B) := by
    rw [map_mul];linear_combination -v*u-(conj v)*t-s
  rw [eq]
  simp [Complex.mul_re,Complex.add_re,Complex.sub_re,Complex.mul_im] <;> ring

/-- The remaining transport preserves a metric curvature scalar, without a
nonzero-curvature hypothesis: in principal Kerr--de Sitter coordinates this
is exactly the squared mass parameter. -/
theorem weyl_mass_on_chord {Ω:Set ℂ} (conv:Convex ℝ Ω) {b:OrbitFrame} {Λ:ℝ}
    (data:∀ z∈Ω,b.Regular z ∧ b.Equations Λ z ∧ b.T z=0 ∧ b.Udefect z=0 ∧
      b.Np z= -b.E z ∧ b.Nm z= -b.E z) {z w:ℂ} (iz:z∈Ω) (iw:w∈Ω) :
    Real.exp (6*b.a w)*normSq (b.E w)=Real.exp (6*b.a z)*normSq (b.E z) := by
  let v:=w-z
  let γ:ℝ→ℂ:=AffineMap.lineMap z w
  let W:=fun t:ℝ=>Real.exp (6*b.a (γ t))*normSq (b.E (γ t))
  have zero (t:ℝ) (it:t∈Icc (0:ℝ) 1) : HasDerivAt W 0 t := by
    let p:=γ t
    obtain ⟨reg,eq,T,U,Np,Nm⟩:=data p (conv.lineMap_mem iz iw it)
    let da:=fderiv ℝ b.a p v
    let k:= -(3/2:ℂ)*(v*(b.C p+b.L p)+conj v*(b.A p+conj (b.L p)))
    have line : HasDerivAt γ v t:=AffineMap.hasDerivAt_lineMap
    have ad : HasDerivAt (fun s=>b.a (γ s)) da t := reg.a.hasFDerivAt.comp_hasDerivAt t line
    have ed : HasDerivAt (fun s=>b.E (γ s)) (k*b.E p) t := by
      apply (reg.curvature.hasFDerivAt.comp_hasDerivAt t line).congr_deriv
      rw [real_direction,eq.eM,eq.eI,Np,Nm];dsimp only [k];ring
    let h:=fun x:ℂ=>((2*b.a x:ℝ):ℂ)
    have hc:=Complex.ofRealCLM.hasFDerivAt.comp p (reg.a.hasFDerivAt.const_mul 2)
    have he : fderiv ℝ h p v=(↑(2*da):ℂ) := by
      change fderiv ℝ (fun x=>((2*b.a x:ℝ):ℂ)) p v=_
      rw [hc.fderiv];rfl
    have hs:=real_direction h p v
    rw [he] at hs
    have kr : k.re= -3*da := transport_real T U hs
    have hr:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ed
    have hi:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt t ed
    have n:=((hr.mul hr).add (hi.mul hi))
    have ep:HasDerivAt (fun s=>Real.exp (6*b.a (γ s))) (Real.exp (6*b.a p)*(6*da)) t:=
      (ad.const_mul 6).exp
    apply (ep.mul n).congr_deriv
    change Real.exp (6*b.a p)*(6*da)*((b.E p).re*(b.E p).re+(b.E p).im*(b.E p).im)+
      Real.exp (6*b.a p)*((k*b.E p).re*(b.E p).re+(b.E p).re*(k*b.E p).re+
      ((k*b.E p).im*(b.E p).im+(b.E p).im*(k*b.E p).im))=0
    rw [Complex.mul_re,Complex.mul_im,kr];ring
  have eq:=constant_of_has_deriv_right_zero
    (fun t it=>(zero t it).continuousAt.continuousWithinAt)
    (fun t it=>(zero t ⟨it.1,it.2.le⟩).hasDerivWithinAt) 1 (right_mem_Icc.mpr zero_le_one)
  simpa [W,γ] using eq

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.FourCurrent
