module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.BoyerLindquistGauge
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.IsothermalAngles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # Sign of the dualized Kerr–de Sitter twist

The clock of the curvature gauge is Ξ times the Boyer–Lindquist clock with
both cyclic one-forms divided by Ξ. With x increasing outwards and y
increasing toward the south pole, the two-horizon comparison uses the
*negative* of the displayed Boyer–Lindquist twist potential. -/
@[expose] public noncomputable section
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Gauge
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.BoyerLindquist Radial

private abbrev areaPoly (l M a r u : ℝ) :=
  (r^2+a^2)^2*(1+l*a^2*u^2)-a^2*(1-u^2)*delta l M a r

private theorem areaPoly_eq (l M a r u : ℝ) : areaPoly l M a r u=G l M a r u := by
  unfold areaPoly G kdsMetricA kdsDeltaU kdsPolarB kdsDeltaR delta
  dsimp; ring

/-- The angular shift −g(t,φ)/g(φ,φ) for the stationary generator multiplied by Ξ.
Adding a constant to this expression changes only the angular frame. -/
def boyerShift (l M a r u : ℝ) : ℝ :=
  a*kdsXi (3*l) a*((r^2+a^2)*(1+l*a^2*u^2)-delta l M a r)/
    ((r^2+a^2)^2*(1+l*a^2*u^2)-a^2*(1-u^2)*delta l M a r)

/-- Coordinate derivatives of the physical shift in terms of the *actual* derivatives of
the analytic curvature-gauge twist. The opposite signs are orientation-sensitive. -/
theorem boyerShift_derivatives {l M a r u : ℝ} (hl : 0≤l) (hM : 0≤M) (hr : 0<r) (hu : u^2<1) :
    deriv (fun t => boyerShift l M a t u) r =
      ((1-u^2)*(1+l*a^2*u^2))/(kdsXi (3*l) a*(axial l M a r u)^2)*
        deriv (fun z => twist l M a r z) u ∧
    deriv (fun z => boyerShift l M a r z) u =
      -delta l M a r/(kdsXi (3*l) a*(axial l M a r u)^2)*
        deriv (fun t => twist l M a t u) r := by
  have xi := (kdsXi_pos (by positivity : 0≤3*l) a).ne'
  have sn : sig a r u≠0 := (kdsSigma_pos (a:=a) (p:=(r,u)) hr).ne'
  have gn : G l M a r u≠0 := (kdsMetricA_pos (a:=a) (by positivity : 0≤3*l) hM (p:=(r,u)) hr hu).ne'
  have bn : 1-u^2≠0 := (sub_pos.mpr hu).ne'
  have np : areaPoly l M a r u≠0 := by simpa only [areaPoly_eq] using gn
  have ax : axial l M a r u = (1-u^2)*G l M a r u/(kdsXi (3*l) a^2*sig a r u) := rfl
  have xn : axial l M a r u≠0 := by rw [ax]; exact div_ne_zero (mul_ne_zero bn gn) (mul_ne_zero (pow_ne_zero 2 xi) sn)
  obtain ⟨tr,tu⟩ := twist_over_axial hl hM hr hu
  rw [div_eq_iff xn] at tr tu
  have j : HasDerivAt (fun t : ℝ => t^2+a^2) (2*r) r := by
    simpa using ((hasDerivAt_id r).pow 2).add_const (a^2)
  have hθ : HasDerivAt (fun z : ℝ => 1+l*a^2*z^2) (l*a^2*(2*u)) u := by
    simpa using (((hasDerivAt_id u).pow 2).const_mul (l*a^2)).const_add 1
  have dd := dRad (l:=l) (M:=M) (a:=a) (r:=r)
  have fr := (((j.mul_const (1+l*a^2*u^2)).sub dd).const_mul (a*kdsXi (3*l) a)).div
    (((j.pow 2).mul_const (1+l*a^2*u^2)).sub (dd.const_mul (a^2*(1-u^2)))) np
  have fu := (((hθ.const_mul (r^2+a^2)).sub_const (delta l M a r)).const_mul (a*kdsXi (3*l) a)).div
    ((hθ.const_mul ((r^2+a^2)^2)).sub (((polar_b u).const_mul (a^2)).mul_const (delta l M a r))) np
  constructor
  · rw [show deriv (fun t => boyerShift l M a t u) r=_ from fr.deriv,tu,ax]
    simp only [Pi.sub_apply,Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    rw [←areaPoly_eq] at gn ⊢
    field_simp [xi,sn,gn,bn]
    unfold delta Radial.slope Ypol sig kdsSigma
    dsimp <;> ring
  · rw [show deriv (fun z => boyerShift l M a r z) u=_ from fu.deriv,tr,ax]
    simp only [Pi.sub_apply]
    rw [←areaPoly_eq] at gn ⊢
    field_simp [xi,sn,gn,bn]
    unfold delta
    ring

/-- With rₓ'=√Δ and uᵧ'=−√((1−u²)Θ), the reconstructed shift has the sign of
`boyerShift` precisely when its reduced twist is −Y_BL. These are the x- and
y-components of the inverse twist equation, without dividing by rotation. -/
theorem boyerShift_inverse_twist {l M a r u : ℝ} (hl : 0≤l) (hM : 0≤M)
    (hr : 0<r) (hu : u^2<1) (hd : 0<delta l M a r) :
    let k:=dr l M a r; let q:=v u*w l a u; let c:=rho l M a r u/(axial l M a r u)^2
    k*deriv (fun t => boyerShift l M a t u) r =
      c*(q*deriv (fun z => twist l M a r z) u) ∧
    -q*deriv (fun z => boyerShift l M a r z) u =
      c*(k*deriv (fun t => twist l M a t u) r) := by
  dsimp only
  obtain ⟨h1,h2⟩:=boyerShift_derivatives hl hM hr hu
  have k2 : dr l M a r^2=delta l M a r := Real.sq_sqrt hd.le
  have v2 : v u^2=1-u^2 := Real.sq_sqrt (sub_nonneg.mpr hu.le)
  have w2 : w l a u^2=1+l*a^2*u^2 := Real.sq_sqrt (by positivity)
  rw [h1,h2]; unfold rho
  rw [←k2,←v2,←w2]
  constructor <;> simp only [div_eq_mul_inv,mul_inv_rev] <;> ring

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Gauge

namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background

open Set Real Gauge Radial BoyerLindquist

/-- Smooth signed radial extension of the determinant radius at fixed u.
The inverse radial clock comes from the actual all-spin cosine chart; using
√Δ on the whole line instead would introduce an artificial cusp at a horizon. -/
def signedDensity {l rm rp rc m K : ℝ} (C : Clock (angleSpeed l rm rp rc) m K)
    (a u x : ℝ) : ℝ :=
  let s:=C.time.symm x
  ((rc-rp)/2 * sin s * angleSpeed l rm rp rc s)*(v u*w l a u)/kdsXi (3*l) a

private theorem angleR_derivative (rp rc s : ℝ) :
    HasDerivAt (angleR rp rc) ((rc-rp)*sin s/2) s := by
  unfold angleR
  simpa only [mul_neg,neg_neg] using
    ((((Real.hasDerivAt_cos s).const_mul (rc-rp)).const_sub (rp+rc)).div_const 2)

private theorem face_gradient {l rm rp rc m K : ℝ} (hl : 0<l) (hm : 0≤rm)
    (mr : rm<rp) (pc : rp<rc) (C : Clock (angleSpeed l rm rp rc) m K)
    (a u s : ℝ) (hs : sin s=0) :
    HasDerivAt (signedDensity C a u)
      (((rc-rp)/2*cos s*(angleSpeed l rm rp rc s)^2)*(v u*w l a u)/kdsXi (3*l) a)
      (C.time s) := by
  have e : HasDerivAt C.time.symm (angleSpeed l rm rp rc s) (C.time s) := by
    simpa using C.inverseDerivative (C.time s)
  have rr:=(range_angle pc s).1
  have p : 0<l*(angleR rp rc s-rm)*(angleR rp rc s+rm+rp+rc) :=
    mul_pos (mul_pos hl (by linarith)) (by linarith)
  have ar:=(angleR_derivative rp rc s).differentiableAt
  have sd : DifferentiableAt ℝ (angleSpeed l rm rp rc) s := by
    unfold angleSpeed
    exact (((ar.sub_const rm).const_mul l).mul (((ar.add_const rm).add_const rp).add_const rc)).sqrt p.ne'
  have f := (((((Real.hasDerivAt_sin s).const_mul ((rc-rp)/2)).mul sd.hasDerivAt).mul_const
    (v u*w l a u)).div_const (kdsXi (3*l) a))
  let F := fun z : ℝ => ((rc-rp)/2*sin z*angleSpeed l rm rp rc z)*(v u*w l a u)/kdsXi (3*l) a
  have f' : HasDerivAt F (((((rc-rp)/2*cos s)*angleSpeed l rm rp rc s + ((rc-rp)/2*sin s)*deriv (angleSpeed l rm rp rc) s)*(v u*w l a u))/kdsXi (3*l) a) (C.time.symm (C.time s)) := by
    rw [C.time.symm_apply_apply]; exact f
  apply (f'.comp (C.time s) e).congr_deriv
  rw [hs];ring

/-- The actual two physical horizon weights of the signed entropy comparison:
the two derivatives of the determinant radius are the two root slopes times the
same angular density. The slopes have opposite signs. No small-spin expansion
or one-sided derivative hypothesis enters. -/
theorem exact_horizon_weights {l M a rm rp rc m K : ℝ} (hl : 0<l) (hm : 0≤rm)
    (mr : rm<rp) (pc : rp<rc) (m0 : delta l M a rm=0) (p0 : delta l M a rp=0)
    (c0 : delta l M a rc=0) (C : Clock (angleSpeed l rm rp rc) m K) (u : ℝ) :
    (∀x∈Ioo (C.time 0) (C.time Real.pi), signedDensity C a u x =
      rho l M a (angleR rp rc (C.time.symm x)) u) ∧
    HasDerivAt (signedDensity C a u)
      (slope l M a rp*(v u*w l a u)/(2*kdsXi (3*l) a)) (C.time 0) ∧
    HasDerivAt (signedDensity C a u)
      (slope l M a rc*(v u*w l a u)/(2*kdsXi (3*l) a)) (C.time Real.pi) ∧
    0<slope l M a rp ∧ slope l M a rc<0 := by
  obtain ⟨_,mm,vv⟩:=vieta_of_three_horizons mr pc m0 p0 c0
  have r0 : angleR rp rc 0=rp := by simp [angleR]; ring
  have rπ : angleR rp rc Real.pi=rc := by simp [angleR]
  have q0 : (angleSpeed l rm rp rc 0)^2=l*(rp-rm)*(rp+rm+rp+rc) := by
    unfold angleSpeed;rw [r0,Real.sq_sqrt (mul_nonneg (mul_nonneg hl.le (sub_nonneg.mpr mr.le)) (by linarith))]
  have qπ : (angleSpeed l rm rp rc Real.pi)^2=l*(rc-rm)*(rc+rm+rp+rc) := by
    unfold angleSpeed;rw [rπ,Real.sq_sqrt (mul_nonneg (mul_nonneg hl.le (by linarith)) (by linarith))]
  have sp : slope l M a rp=l*(rp-rm)*(rc-rp)*(rp+rm+rp+rc) := by
    unfold Radial.slope;linear_combination (2*rp)*vv-mm
  have sc : slope l M a rc= -(l*(rc-rm)*(rc-rp)*(rc+rm+rp+rc)) := by
    unfold Radial.slope;linear_combination (2*rc)*vv-mm
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨_,_,rad⟩:=radial_angle_ode hl hm mr pc m0 p0 c0 C hx
    have D:=(angleR_derivative rp rc (C.time.symm x)).comp x (C.inverseDerivative x)
    have same:=D.unique rad
    unfold signedDensity rho
    rw [←same];ring
  · apply (face_gradient hl hm mr pc C a u 0 Real.sin_zero).congr_deriv
    rw [q0,Real.cos_zero,sp];ring
  · apply (face_gradient hl hm mr pc C a u Real.pi Real.sin_pi).congr_deriv
    rw [qπ,Real.cos_pi,sc];ring
  · rw [sp];exact mul_pos (mul_pos (mul_pos hl (sub_pos.mpr mr)) (sub_pos.mpr pc)) (by linarith)
  · rw [sc];exact neg_neg_of_pos (mul_pos (mul_pos (mul_pos hl (by linarith)) (sub_pos.mpr pc)) (by linarith))

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
