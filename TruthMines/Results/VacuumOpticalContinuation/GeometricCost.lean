module

public import TruthMines.Results.VacuumOpticalContinuation.Tidal
public import TruthMines.Results.VacuumOpticalContinuation.FaceEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The geometric density for Jacobi acceleration -/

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

open NullOptics
variable {g : LorentzianMetric I₄ M} {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
  (ht : D.torsion = 0) (hc : g.toPseudoRiemannianMetric.Compatible D)
  (hr : ∀ p, ricciTensor D hs ht p = 0)
  (r : Past g D)
local notation "J" => current g D hs ht r.observer
local notation "μ" => chartMeasure g.toPseudoRiemannianMetric r.chart

variable {p : M}

private theorem scaled_optical {W : CovariantFour (TangentSpace I₄ p)}
    (hw : IsWeylAt g W) {T R Y Z : TangentSpace I₄ p} (hu : g.form p T T = -1)
    (hn : g.form p R R = 0) (ho : g.form p T R = -1) (hz : g.form p R Z = 0)
    (hle : g.form p Z Z ≤ 1) (σ : ℝ) :
    W.eval (σ • R) Y (σ • R) Z ^ 2 ≤
      8*(σ^4 * (g.form p Y Y+2*g.form p R Y*g.form p T Y))*belRobinson g W R T T T := by
  have he := TensorEvaluation.eval_smul W R Y R Z σ 1 σ 1
  simp only [one_smul,mul_one] at he
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (variation_bound hw hu hn ho Y hz hle)
    (by positivity : 0 ≤ σ^4)]

variable {r} {d ℓ : ℝ} {s : Sheet r d} (a : Ruling s ℓ)
local notation "B" => along D a.U (along D a.U a.Y)
local notation "W" => loweredRiemann g.toPseudoRiemannianMetric D hs ht

include hc hr in
theorem ray_algebra {u : Label} (hu : u ∈ face d) {ρ : ℝ}
    (cap : 8*ℓ^4 ≤ ρ*(s.vol (0,u)*r.h (s.pt (0,u))))
    (jac : B (s.pt (0,u)) =
      curvatureTensor D hs ht (s.pt (0,u)) (a.U (s.pt (0,u))) (a.Y (s.pt (0,u))) (a.U (s.pt (0,u)))) :
    let x := s.pt (0,u)
    (g.form x (B x) (a.Z x))^2 ≤ ρ*s.flux hs ht u.1 u.2 := by
  let x := s.pt (0,u)
  have hx : x ∈ r.domain := s.domain _ (s.inside hu)
  have hu' := r.unit x hx
  obtain ⟨R,σ,c,hn,ho,he,hc',hsig,hle,hU⟩ := a.null u hu
  have hw := loweredRiemann_isWeylAt g D hs ht hc x (hr x)
  have hq : 0 ≤ belRobinson g (W x) R (r.observer x) (r.observer x) (r.observer x) := by
    rw [← current_pair,g.symmetric]
    exact outgoing hs ht hc hr r hx _ ⟨hn.le,ho.trans_le (by norm_num)⟩
  have he' : mvfderiv I₄ s.phase.a x (J x) = c*belRobinson g (W x) R
      (r.observer x) (r.observer x) (r.observer x) := by
    rw [he, g.symmetric, current_pair]
  have hz := a.normal _ hu
  change g.form x (a.U x) (a.Z x) = 0 at hz
  rw [hU,map_smul,smul_apply,smul_eq_mul] at hz
  have hz' := (mul_eq_zero.mp hz).resolve_left hsig.ne'
  have hy := scaled_optical (Y := a.Y x) hw hu' hn ho hz' (a.size _ hu) σ
  rw [← hU,loweredRiemann_eval,← jac] at hy
  apply hy.trans
  change _ ≤ ρ*(s.vol (0,u)*(r.h x * mvfderiv I₄ s.phase.a x (J x)))
  rw [he']
  have hcap : 8*ℓ^4*c ≤ ρ*(s.vol (0,u)*r.h x)*c :=
    mul_le_mul_of_nonneg_right cap hc'.le
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 8)) hq
  linarith only [h1,mul_le_mul_of_nonneg_right hcap hq]

end TruthMines.Results.VacuumOpticalContinuation
