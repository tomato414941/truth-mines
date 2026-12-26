module

public import TruthMines.Results.VacuumOpticalContinuation.Statement.Foliation
public import TruthMines.Results.VacuumCharacteristicRigidity.Flows
import TruthMines.Results.VacuumSimilarityRigidity.CompactDivergence

/-! # The geometric Jacobi equation from transport and torsion -/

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
def Ruling.vel (a : Ruling s ℓ) (t : ℝ) (x : Angle) :=
  let p := s.curve x t
  2*g.form p (D a.Y p (a.U p)) (a.Y p)

namespace Ruling
variable (a : Ruling s ℓ) {p : M}
local notation "m" => g.toPseudoRiemannianMetric
local notation "P" => along D a.U a.Y
local notation "Z" => along D a.U (along D a.U a.Y)

theorem du (hp : p ∈ a.O) : MDifferentiableAt I₄ (I₄).tangent (T% a.U) p :=
  ((a.smoothU p hp).contMDiffAt (a.op.mem_nhds hp)).mdifferentiableAt (by simp)

theorem dy (hp : p ∈ a.O) : MDifferentiableAt I₄ (I₄).tangent (T% a.Y) p :=
  ((a.smoothY p hp).contMDiffAt (a.op.mem_nhds hp)).mdifferentiableAt (by simp)

include hs in
theorem smooth_speed : ContMDiffOn I₄ (I₄).tangent ∞ (T% P) a.O :=
  ((hs _ a.op).contMDiff (σ := a.Y) a.smoothY).clm_bundle_apply a.smoothU

include hs in
theorem smooth_accel : ContMDiffOn I₄ (I₄).tangent ∞ (T% Z) a.O :=
  ((hs _ a.op).contMDiff (σ := P) (a.smooth_speed hs)).clm_bundle_apply a.smoothU

include hs in
theorem dp (hp : p ∈ a.O) : MDifferentiableAt I₄ (I₄).tangent (T% P) p :=
  (((a.smooth_speed hs) p hp).contMDiffAt (a.op.mem_nhds hp)).mdifferentiableAt (by simp)

include ht in
theorem commute_pair (hp : p ∈ a.O) : along D a.Y a.U p = P p := by
  have h := a.commute _ hp
  rw [← D.torsion_eq_zero_iff.mp ht (a.du hp) (a.dy hp)] at h
  exact (sub_eq_zero.mp h).symm

include hs ht in
theorem jacobi (hp : p ∈ a.O) :
    Z p = curvatureTensor D hs ht p (a.U p) (a.Y p) (a.U p) := by
  have dc := (covAction_mdifferentiable D a.op (hs _ a.op) hp a.U a.smoothU)
  have h0 : along D a.U a.U =ᶠ[𝓝 p] (0 : Fld) :=
    (a.op.eventually_mem hp).mono fun _ h => a.geodesic _ h
  have h1 : along D a.Y a.U =ᶠ[𝓝 p] P :=
    (a.op.eventually_mem hp).mono fun _ h => a.commute_pair ht h
  have e0 := D.isCovariantDerivativeOn.congr_of_eventuallyEq
    (dc.clm_bundle_apply (a.du hp)) (mdifferentiableAt_zeroSection ..) Filter.univ_mem h0
  have e1 := D.isCovariantDerivativeOn.congr_of_eventuallyEq
    (dc.clm_bundle_apply (a.dy hp)) (a.dp hs hp) Filter.univ_mem h1
  change D (along D a.U a.U) p = D (0 : Fld) p at e0
  change D (along D a.Y a.U) p = D P p at e1
  rw [D.isCovariantDerivativeOnUniv.zero] at e0
  rw [curvatureTensor_apply D hs ht a.op hp _ _ _ a.smoothU a.smoothY a.smoothU]
  change D P p (a.U p) =
    D (along D a.Y a.U) p (a.U p) - D (along D a.U a.U) p (a.Y p) -
    D a.U p (VectorField.mlieBracket I₄ a.U a.Y p)
  rw [a.commute _ hp,e0,e1,map_zero]
  simp

include hc in
theorem rate_pair {X Y : Fld}
    (dx : MDifferentiableAt I₄ (I₄).tangent (T% X) p)
    (dy : MDifferentiableAt I₄ (I₄).tangent (T% Y) p) :
    Rate (a.U p) (g.toPseudoRiemannianMetric.pairField X Y)
      (g.form p (along D a.U X p) (Y p) + g.form p (along D a.U Y p) (X p)) :=
  ⟨g.toPseudoRiemannianMetric.pairField_mdifferentiableAt _ _ _ dx dy,hc p X Y dx dy _⟩

include hc in
theorem perp_speed (hp : p ∈ a.O) : g.form p (a.U p) (P p) = 0 := by
  have h := (a.rate_pair hc (a.du hp) (a.dy hp)).2
  have he : g.toPseudoRiemannianMetric.pairField a.U a.Y =ᶠ[𝓝 p] (fun _ => 0) :=
    (a.op.eventually_mem hp).mono fun _ h => a.normal _ h
  rw [same_deriv he,mvfderiv_const,
    show along D a.U a.U p = 0 from a.geodesic p hp,map_zero] at h
  simp only [zero_apply,zero_add] at h
  rw [g.symmetric]
  exact h.symm

end Ruling

end TruthMines.Results.VacuumOpticalContinuation
