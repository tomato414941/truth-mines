module

public import TruthMines.Results.VacuumOpticalContinuation.Transport
public import TruthMines.Results.VacuumOpticalContinuation.JacobiCost
import TruthMines.Results.VacuumSimilarityRigidity.RaisedChart
import Mathlib.Tactic.Ring

/-! # Scalar differential identities and regularity along each generator -/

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

def energy (t : ℝ) (x : Angle) :=
  let p := s.curve x t
  2 * g.form p (P p) (P p)

def force (t : ℝ) (x : Angle) :=
  let p := s.curve x t
  2 * g.form p (Z p) (a.Y p)

def work (t : ℝ) (x : Angle) :=
  let p := s.curve x t
  4 * g.form p (Z p) (P p)

variable {x : Angle} {t : ℝ}

include hc in
theorem length_deriv (hx : x ∈ tile d) (ht' : t ∈ seg) :
    HasDerivAt (fun u => a.lengthSq u x) (a.vel t x) t := by
  have hp : s.curve x t ∈ a.O := a.cover (x,t) ⟨hx, ht'⟩
  have v := a.motion x hx t ht'
  have d := a.rate_pair hc (a.dy hp) (a.dy hp)
  rw [← two_mul] at d
  exact v.along d

include hc hs in
theorem vel_deriv (hx : x ∈ tile d) (ht' : t ∈ seg) :
    HasDerivAt (fun u => a.vel u x) (a.energy t x + a.force t x) t := by
  have hp : s.curve x t ∈ a.O := a.cover (x,t) ⟨hx, ht'⟩
  have v := a.motion x hx t ht'
  have h := (a.rate_pair hc (a.dp hs hp) (a.dy hp)).scale 2
  rw [mul_add,add_comm] at h
  exact v.along h

include hc hs in
theorem energy_deriv (hx : x ∈ tile d) (ht' : t ∈ seg) :
    HasDerivAt (fun u => a.energy u x) (a.work t x) t := by
  have hp : s.curve x t ∈ a.O := a.cover (x,t) ⟨hx, ht'⟩
  have v := a.motion x hx t ht'
  have h := (a.rate_pair hc (a.dp hs hp) (a.dp hs hp)).scale 2
  rw [← two_mul, ← mul_assoc,show (2:ℝ)*2=4 by norm_num] at h
  exact v.along h

private theorem continuous_pair {X Y : Fld}
    (dx : ContMDiffOn I₄ (I₄).tangent ∞ (T% X) a.O)
    (dy : ContMDiffOn I₄ (I₄).tangent ∞ (T% Y) a.O)
    (hx : x ∈ tile d) (b : ℝ) : ContinuousOn (fun t => b *
      g.form (s.curve x t) (X (s.curve x t)) (Y (s.curve x t))) seg := by
  intro t h
  have hp : s.curve x t ∈ a.O := a.cover (x,t) ⟨hx,h⟩
  have nh := a.op.mem_nhds hp
  have c := (smooth_pair g.toPseudoRiemannianMetric X Y
    ((dx _ hp).contMDiffAt nh) ((dy _ hp).contMDiffAt nh)).continuousAt
  have ct := (show Moves (s.curve x) t _ from a.motion _ hx _ h).continuousAt
  exact (continuousAt_const.mul (c.comp ct)).continuousWithinAt

include hs hc in
theorem make_ray {K : ℝ → ℝ} (hx : x ∈ tile d) (ck : ContinuousOn K seg)
    (a1 : ∀ t ∈ seg, (a.vel t x)^2 ≤ 4*a.energy t x ∧ (a.force t x)^2 ≤ K t ∧
      (a.work t x)^2 ≤ K t * a.energy t x) :
    Ray (fun t => a.vel t x) (fun t => a.energy t x) (fun t => a.force t x)
      (fun t => a.work t x) K :=
  ⟨a.continuous_pair (a.smooth_speed hs) a.smoothY hx 2,
    a.continuous_pair (a.smooth_speed hs) (a.smooth_speed hs) hx 2,
    a.continuous_pair (a.smooth_accel hs) a.smoothY hx 2,
    a.continuous_pair (a.smooth_accel hs) (a.smooth_speed hs) hx 4, ck,
    fun _ h => a.vel_deriv hs hc hx h, fun _ h => a.energy_deriv hs hc hx h,
    fun _ h => (a1 _ h).1,fun _ h => (a1 _ h).2.1,fun _ h => (a1 _ h).2.2⟩

end Ruling

end TruthMines.Results.VacuumOpticalContinuation
