module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Statement.PrincipalGauge

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.RadialCompactification
public import TruthMines.Core.Geometry.Lorentzian.Ernst.PetrovDeSitterMagicSquare
import Mathlib.Tactic

/-! # The two-root radial chart covers the geometric Vieta exterior -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Radial
open TruthMines.Core.Geometry.Lorentzian.Ernst

/-- Exact normalized chart quantities. No coercivity or bound on any
logarithmic derivative is part of the input. -/
structure Chart (p a h x t R : ℝ) : Prop where
  p_pos : 0 < p
  p_lt : p < 1
  a_nonneg : 0 ≤ a
  a_lt : a < 1
  h_pos : 0 < h
  h_lt : h < 1
  x_pos : 0 < x
  x_le : x ≤ 1
  t_pos : 0 < t
  x_eq : x = (1-p)*t
  lapse : h*denom p a = 1-a^2*p-(1-p)*t^2
  radial : lead p a*t^2-4*denom p a*R*t+tail p a=0
  surfaceGravity : 0 ≤ horizonTest p a t

/-- Eliminate mass and common horizon factors before compactifying the
derivative.  The orientation has normalized the sign of the spin. -/
theorem chart_of_event {l M a b r : ℝ} (hl : 0<l) (hb : 0<b) (hbr : b<r)
    (ha : 0≤a) (has : a<b) (hlr : l*r^2<1)
    (event : delta l M a b=0) (grav : 0≤slope l M a b)
    (out : 0<delta l M a r) :
    Chart (b/r) (a/b) (l*r^2) (Real.sqrt (delta l M a r)/r)
      (Real.sqrt (delta l M a r)/(r-b)) (slope l M a r/(4*Real.sqrt (delta l M a r))) := by
  have hr := hb.trans hbr
  have d : Real.sqrt (delta l M a r) ^ 2 = delta l M a r := Real.sq_sqrt out.le
  have sd := Real.sqrt_pos.mpr out
  have hpp : b/r<1 := (div_lt_one hr).2 hbr
  have hp := div_pos hb hr
  have hxa : 0 ≤ a/b := div_nonneg ha hb.le
  have hN : 0 ≤ denom (b/r) (a/b) := by unfold denom; positivity
  have he := event
  unfold delta at he
  have hD : (Real.sqrt (delta l M a r)/r)^2 =
      (1-b/r)*(1-(a/b)^2*(b/r)-(l*r^2)*denom (b/r) (a/b)) := by
    rw [div_pow,d]; unfold delta denom
    field_simp [hr.ne',hb.ne']
    linear_combination r * he
  have hx : Real.sqrt (delta l M a r)/r =
      (1-b/r)*(Real.sqrt (delta l M a r)/(r-b)) := by
    field_simp [hr.ne',ne_of_gt (sub_pos.mpr hbr)]
  have lh := after_event hpp hx hD
  have hR : 4*(Real.sqrt (delta l M a r)/r) *
      (slope l M a r/(4*Real.sqrt (delta l M a r))) =
      1-((a/b)*(b/r))^2-(l*r^2)*(3+((a/b)*(b/r))^2)+(Real.sqrt (delta l M a r)/r)^2 := by
    have ec : 4*(Real.sqrt (delta l M a r)/r)*(slope l M a r/(4*Real.sqrt (delta l M a r))) = slope l M a r/r := by
      field_simp [hr.ne',sd.ne']
    rw [ec,div_pow,d]; unfold slope delta
    field_simp [hr.ne',hb.ne']; ring
  have hgrav : 0 ≤ 1-(a/b)^2-(l*r^2)*(b/r)^2*(3+(a/b)^2) := by
    have eq : 1-(a/b)^2-(l*r^2)*(b/r)^2*(3+(a/b)^2) = slope l M a b / b := by
      unfold slope
      field_simp [hr.ne',hb.ne']
      linear_combination -he
    rw [eq]; exact div_nonneg grav hb.le
  have hxs : 0 < Real.sqrt (delta l M a r)/r := div_pos sd hr
  have hH := mul_nonneg (mul_nonneg hl.le (sq_nonneg r)) hN
  have hp2 := mul_nonneg (sq_nonneg (a/b)) hp.le
  have hxl : Real.sqrt (delta l M a r)/r ≤ 1 := by
    have e : (Real.sqrt (delta l M a r)/r)^2 ≤ (1-b/r)*1 := by
      rw [hD]
      exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hpp.le)
    nlinarith only [hp.le,e,sq_nonneg (Real.sqrt (delta l M a r)/r-1)]
  exact ⟨hp,hpp,hxa,(div_lt_one hb).2 has,mul_pos hl (sq_pos_of_pos hr),hlr,hxs,hxl,
    div_pos sd (sub_pos.mpr hbr),hx,lh,quadratic hpp hx lh hR,
    horizon_nonnegative hp.le hpp hgrav lh⟩

/-- Three nonnegative horizons give the chart, including a coincident
Cauchy and event horizon as long as the exterior interval has positive length. -/
theorem chart_of_vieta {l M a rm rp rc r : ℝ} (hl : 0<l) (hm : 0≤rm)
    (hmr : rm≤rp) (hb : 0<rp) (hr : rp<r) (hc : r<rc) (ha : 0≤a)
    (hs : a^2 = l*(rm*rp*rc*(rm+rp+rc)))
    (hM : 2*M = l*((rp+rc)*(rm+rp)*(rm+rc)))
    (hV : 1 = l*(rm^2+rp^2+rc^2+rm*rp+rm*rc+rp*rc)+l*a^2) :
    Chart (rp/r) (a/rp) (l*r^2) (Real.sqrt (delta l M a r)/r)
      (Real.sqrt (delta l M a r)/(r-rp)) (slope l M a r/(4*Real.sqrt (delta l M a r))) := by
  have hrp := hb.trans hr
  have hrc := hrp.trans hc
  have hspin := kds_spin_sq_lt_horizon_sq hl hm hmr hb hrc hs hV
  have has : a<rp := (sq_lt_sq₀ ha hb.le).mp hspin
  have hv : l*r^2<1 := by
    have h1 := mul_lt_mul_of_pos_left ((sq_lt_sq₀ hrp.le hrc.le).2 hc) hl
    nlinarith [mul_nonneg hl.le (sq_nonneg rm),mul_nonneg hl.le (sq_nonneg rp),
      mul_nonneg hl.le (mul_nonneg hm hb.le),mul_nonneg hl.le (mul_nonneg hm hrc.le),
      mul_nonneg hl.le (mul_nonneg hb.le hrc.le),mul_nonneg hl.le (sq_nonneg a)]
  have E : delta l M a rp=0 := by
    unfold delta; rw [kds_vieta_quartic_factorization rp hs hM hV]; ring
  have G : slope l M a rp = l*(rp-rm)*(rc-rp)*(2*rp+rm+rc) := by
    unfold slope
    linear_combination (2*rp)*hV - hM
  have hd : 0 < delta l M a r := by
    unfold delta; rw [kds_vieta_quartic_factorization r hs hM hV]
    have := mul_pos (mul_pos (mul_pos (mul_pos hl (sub_pos.mpr (hmr.trans_lt hr)))
      (sub_pos.mpr hr)) (sub_pos.mpr hc)) (show 0 < r+rm+rp+rc by linarith)
    linarith
  have hh : 0 ≤ slope l M a rp := by
    rw [G]
    exact mul_nonneg (mul_nonneg (mul_nonneg hl.le (sub_nonneg.mpr hmr))
      (sub_nonneg.mpr (hr.trans hc).le)) (by linarith)
  exact chart_of_event hl hb hr ha has hv E hh hd

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Radial
