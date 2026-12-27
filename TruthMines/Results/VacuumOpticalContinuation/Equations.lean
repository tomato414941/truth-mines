module

public import TruthMines.Results.VacuumOpticalContinuation.Transport
public import TruthMines.Results.VacuumOpticalContinuation.Segment
import TruthMines.Results.VacuumSimilarityRigidity.RaisedChart
import Mathlib.Tactic.Ring

/-! # Jacobi displacement measured against a parallel screen axis -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumOpticalContinuation
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)

open TruthMines.Results.VacuumCharacteristicRigidity (Rate Moves)
variable {g : LorentzianMetric I₄ M} {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  {r : Past g D} {d ℓ : ℝ} {s : Sheet r d}
  (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
  (ht : D.torsion = 0) (hc : g.toPseudoRiemannianMetric.Compatible D)
  (hr : ∀ p, ricciTensor D hs ht p = 0)
namespace Ruling
variable (a : Ruling s ℓ) {p : M}
local notation "m" => g.toPseudoRiemannianMetric
local notation "P" => along D a.U a.Y
local notation "Z" => along D a.U (along D a.U a.Y)

def force (t : ℝ) (x : Angle) :=
  let p := s.curve x t
  g.form p (Z p) (a.Z p)

variable {x : Angle} {t : ℝ}

include hc in
theorem value_deriv (hx : x ∈ tile d) (ht' : t ∈ seg) :
    HasDerivAt (fun u => a.displacement u x) (a.vel t x) t := by
  have hp : s.curve x t ∈ a.O := a.cover (x,t) ⟨hx, ht'⟩
  have h := a.rate_pair hc (a.dy hp) (a.dz hp)
  have he : along D a.U a.Z (s.curve x t) = 0 := a.parallel _ hp
  rw [he,map_zero,zero_apply,add_zero] at h
  exact (a.motion x hx t ht').along h

include hc hs in
theorem vel_deriv (hx : x ∈ tile d) (ht' : t ∈ seg) :
    HasDerivAt (fun u => a.vel u x) (a.force t x) t := by
  have hp : s.curve x t ∈ a.O := a.cover (x,t) ⟨hx, ht'⟩
  have h := a.rate_pair hc (a.dp hs hp) (a.dz hp)
  have he : along D a.U a.Z (s.curve x t) = 0 := a.parallel _ hp
  rw [he,map_zero,zero_apply,add_zero] at h
  exact (a.motion x hx t ht').along h

include hs in
theorem continuous_force (hx : x ∈ tile d) : ContinuousOn (fun t => a.force t x) seg := by
  intro t h
  have hp : s.curve x t ∈ a.O := a.cover (x,t) ⟨hx,h⟩
  have nh := a.op.mem_nhds hp
  have c := (smooth_pair g.toPseudoRiemannianMetric Z a.Z
    (((a.smooth_accel hs) _ hp).contMDiffAt nh) ((a.smoothZ _ hp).contMDiffAt nh)).continuousAt
  have ct := (show Moves (s.curve x) t _ from a.motion _ hx _ h).continuousAt
  exact (c.comp ct).continuousWithinAt

end Ruling

end TruthMines.Results.VacuumOpticalContinuation
