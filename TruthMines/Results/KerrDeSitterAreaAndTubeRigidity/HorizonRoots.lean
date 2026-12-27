module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Statement.PrincipalGauge
import Mathlib.Tactic

/-! # From the physical horizons to the two-root comparison chart

No Vieta equalities need to be supplied when applying the result to an
exterior specified by three ordered simple horizons. Conversely every
ordered triple is realized, including the zero-spin slice.
-/
@[expose] public section
noncomputable section
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Radial

private theorem quadratic_three_zeros {A B C x y z : ℝ} (hxy : x<y) (hyz : y<z)
    (hx : A*x^2+B*x+C=0) (hy : A*y^2+B*y+C=0) (hz : A*z^2+B*z+C=0) :
    A=0 ∧ B=0 ∧ C=0 := by
  have h₁ : (y-x)*(A*(y+x)+B)=0 := by linear_combination hy-hx
  have h₂ : (z-y)*(A*(z+y)+B)=0 := by linear_combination hz-hy
  have h₃ := (mul_eq_zero.mp h₁).resolve_left (sub_ne_zero.mpr hxy.ne')
  have h₄ := (mul_eq_zero.mp h₂).resolve_left (sub_ne_zero.mpr hyz.ne')
  have h₅ : (z-x)*A=0 := by linear_combination h₄-h₃
  have ha := (mul_eq_zero.mp h₅).resolve_left (sub_ne_zero.mpr (hxy.trans hyz).ne')
  simp only [ha,zero_mul,zero_add] at h₃
  exact ⟨ha,h₃,by simpa [ha,h₃] using hx⟩

theorem vieta_of_three_horizons {l M a rm rp rc : ℝ} (mr : rm<rp) (pc : rp<rc)
    (m : delta l M a rm=0) (p : delta l M a rp=0) (c : delta l M a rc=0) :
    a^2=l*(rm*rp*rc*(rm+rp+rc)) ∧ 2*M=l*((rp+rc)*(rm+rp)*(rm+rc)) ∧
    1=l*(rm^2+rp^2+rc^2+rm*rp+rm*rc+rp*rc)+l*a^2 := by
  let A:=1-(l*(rm^2+rp^2+rc^2+rm*rp+rm*rc+rp*rc)+l*a^2)
  let B:=l*((rp+rc)*(rm+rp)*(rm+rc))-2*M
  let C:=a^2-l*(rm*rp*rc*(rm+rp+rc))
  have coef (x:ℝ) : A*x^2+B*x+C=delta l M a x+
      l*(x-rm)*(x-rp)*(x-rc)*(x+rm+rp+rc) := by dsimp [A,B,C,delta]; ring
  obtain ⟨s,t,v⟩:=quadratic_three_zeros mr pc (by simpa only [coef,m,sub_self,
    mul_zero,zero_mul,add_zero] : A*rm^2+B*rm+C=0) (by
      simp only [coef,p,sub_self,mul_zero,zero_mul,add_zero]) (by
      simp only [coef,c,sub_self,mul_zero,zero_mul,add_zero])
  exact ⟨sub_eq_zero.mp v,(sub_eq_zero.mp t).symm,sub_eq_zero.mp s⟩

/-- A nonempty family at every ordered triple of radial horizons: the
stable positive root of the quadratic in ℓ avoids division by the spin. -/
theorem realize_horizon_triple {x y z : ℝ} (hx : 0≤x) (hy : 0<y) (hz : y<z) :
    ∃ l M a : ℝ, 0<l ∧ 0≤a ∧
      a^2=l*(x*y*z*(x+y+z)) ∧ 2*M=l*((y+z)*(x+y)*(x+z)) ∧
      1=l*(x^2+y^2+z^2+x*y+x*z+y*z)+l*a^2 := by
  have hzp:=hy.trans hz
  let S:=x^2+y^2+z^2+x*y+x*z+y*z
  let P:=x*y*z*(x+y+z)
  have s : 0<S := by dsimp [S]; positivity
  have p : 0≤P := by dsimp [P]; positivity
  let D:=Real.sqrt (S^2+4*P)
  have d : 0≤D := Real.sqrt_nonneg _
  have sq : D^2=S^2+4*P := Real.sq_sqrt (by positivity)
  have den : 0<S+D := add_pos_of_pos_of_nonneg s d
  let l:=2/(S+D)
  have lp : 0<l := div_pos (by norm_num) den
  have a2:=Real.sq_sqrt (mul_nonneg lp.le p)
  refine ⟨l,l*((y+z)*(x+y)*(x+z))/2,Real.sqrt (l*P),lp,Real.sqrt_nonneg _,a2,by ring,?_⟩
  change 1=l*S+l*(Real.sqrt (l*P))^2
  rw [a2]
  dsimp only [l]
  field_simp [den.ne']
  linear_combination sq

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Radial
