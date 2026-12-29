module

public import TruthMines.Results.ErnstFiberRigidity.FlatSystem
public import TruthMines.Results.StationaryKillingPrehorizonExclusion.PolarFlatness
public import TruthMines.Core.Analysis.FlatTaylor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set Real Asymptotics
open scoped ContDiff Topology
open TruthMines.Results.StationaryPrehorizonClosure
open TruthMines.Core.Analysis.FlatTaylor

open TruthMines.Core.Analysis.VanishingOrder

namespace TruthMines.Results.ErnstFiberRigidity

/-! # Flat-center input to the existing cylinder uniqueness theorem

Convert the already proved all-order radial estimate into vanishing Taylor
coefficients, then use the established mixed radial/angular derivative
bounds and weighted cylinder theorem. This avoids a second proof of the
log-polar Carleman estimate. -/

private lemma ray_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Plane → E} (hF : ContDiff ℝ ∞ F) (hflat : Flat F) (v : Plane) :
    IsFlat1D (fun r : ℝ => F (r • v)) := by
  apply isFlat1D_of_isBigO_pow (hF.comp (contDiff_id.smul contDiff_const))
  intro n
  obtain ⟨C,hC,hh⟩ := order_bound_iff.mp (hflat n)
  have he : Tendsto (fun r : ℝ => r • v) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => r • v) := continuous_id.smul continuous_const
    simpa only [zero_smul] using hc.tendsto 0
  refine isBigO_iff.mpr ⟨C*‖v‖^n,?_⟩
  filter_upwards [he.eventually hh] with r hr
  rw [norm_smul, mul_pow] at hr
  rw [norm_pow]
  exact hr.trans_eq (by ring)

/-- All-order radial estimates supply the established flat-cylinder input. -/
theorem disk_circle_flat {D : Disk} {x : Base} (h : D.Smooth)
    (hu : Flat (slice D.u x)) (hz : Flat (slice D.z x))
    {T : ℝ} (hT : exp T ≤ 1) :
    StationaryKillingPrehorizonExclusion.HorizontalDisk.Cylinder.Flat
      (D.cylinder x) rot (2*π) T :=
  StationaryKillingPrehorizonExclusion.disk_cylinder_flat h
    (fun θ => ray_jet (Disk.smooth_slice h.u x) hu (D.direction x θ))
    (fun θ => ray_jet (Disk.smooth_slice h.z x) hz (D.direction x θ)) hT

end TruthMines.Results.ErnstFiberRigidity
end
