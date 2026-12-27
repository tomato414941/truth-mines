module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.PhysicalCollar
import Mathlib.Tactic

/-! # Two-horizon area-density rigidity for the conformal orbit equations

The free inputs are two actual reduced solutions and quantitative geometric
rod regularity. The comparison path, first variation, and lapse ratio are
constructed in the proof. Agreement of the *pointwise* horizon densities
is stronger than agreement of the integrated areas. A value of the lapse
at any one interior point fixes the remaining time normalization.
-/
@[expose] public section
noncomputable section
open Filter Set Real
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian


theorem physical_horizon_rigidity {μ Λ a b c d C : ℝ}
    (hm : μ ≠ 0) (hl : 0 < Λ) (hx : a < b) (hy : c < d) (hc : 1 ≤ C)
    {F G : VacuumFields}
    (hF : F.Solves μ Λ (Rect a b c d)) (hG : G.Solves μ Λ (Rect a b c d))
    (rF : F.ErnstRegular (Rect a b c d)) (rG : G.ErnstRegular (Rect a b c d))
    (h : PhysicalRodData a b c d C F G) :
    ∃ s : ℝ, 0 < s ∧ ∀ p ∈ Rect a b c d,
      G.axial p = F.axial p ∧ G.twist p = F.twist p ∧ G.conformal p = F.conformal p ∧
      G.lapse p = s * F.lapse p := by
  let Ω := Rect a b c d
  have op : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo
  have reg (H : VacuumFields) (S : H.Solves μ Λ Ω) (R : H.ErnstRegular Ω) :
    ContDiffOn ℝ 3 (logAxial H.axial) Ω :=
    contDiffOn_const.mul (R.axial.log (fun p ip => (S.positive p ip).2.ne'))
  have u := reg F hF rF; have v := reg G hG rG
  let A := Uarc F G; let B := Yarc F G
  have g := canonical_plane_geodesic u rF.twist v rG.twist
  have e p := Radial.arc_endpoints (logAxial F.axial p) (F.twist p) (logAxial G.axial p) (G.twist p)
  have rates (p : OrbitPlane) (ip : p∈Ω) :
      ContDiffAt ℝ 1 (speed A 0) p ∧ ContDiffAt ℝ 1 (speed B 0) p := by
    have nh := op.mem_nhds ip
    exact Radial.initial_smooth ((u.contDiffAt nh).of_le (by norm_num))
      ((rF.twist.contDiffAt nh).of_le (by norm_num)) ((v.contDiffAt nh).of_le (by norm_num))
      ((rG.twist.contDiffAt nh).of_le (by norm_num))
  obtain ⟨M,hM,rods,cF,cG⟩ := physical_rods hc hF hG h
  exact normalized_horizon_rigidity hm hl hx hy hM hF hG g (funext fun p => (e p).1)
    (funext fun p => (e p).2.2.1) (funext fun p => (e p).2.1) (funext fun p => (e p).2.2.2)
    (fun p ip => (rates p ip).1.contDiffWithinAt) (fun p ip => (rates p ip).2.contDiffWithinAt) rods cF cG

theorem normalized_lapse_at_one_point {μ Λ a b c d C : ℝ}
    (hm : μ ≠ 0) (hl : 0 < Λ) (hx : a < b) (hy : c < d) (hc : 1 ≤ C)
    {F G : VacuumFields} (hF : F.Solves μ Λ (Rect a b c d)) (hG : G.Solves μ Λ (Rect a b c d))
    (rF : F.ErnstRegular (Rect a b c d)) (rG : G.ErnstRegular (Rect a b c d))
    (h : PhysicalRodData a b c d C F G) {q : OrbitPlane} (iq : q∈Rect a b c d)
    (clock : G.lapse q = F.lapse q) :
    ∀ p ∈ Rect a b c d, G.axial p = F.axial p ∧ G.twist p = F.twist p ∧
      G.conformal p = F.conformal p ∧ G.lapse p = F.lapse p := by
  obtain ⟨s,_,e⟩ := physical_horizon_rigidity hm hl hx hy hc hF hG rF rG h
  have atq := (e q iq).2.2.2
  have unit : s=1 := by
    apply mul_right_cancel₀ (hF.positive q iq).1.ne'
    rw [← atq,clock,one_mul]
  intro p ip
  simpa only [unit,one_mul] using e p ip

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian
