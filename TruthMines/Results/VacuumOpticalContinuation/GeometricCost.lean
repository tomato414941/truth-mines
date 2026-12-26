module

public import TruthMines.Results.VacuumOpticalContinuation.Alpha
public import TruthMines.Results.VacuumOpticalContinuation.FaceEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Optical acceleration and transverse velocity -/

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

private theorem length_arith {L H F : ℝ} (h : F^2 ≤ L*H) (h1 : L ≤ 2) (h2 : 0 ≤ H) :
    (2*F)^2 ≤ 4*(2*H) := by
  linarith only [h,mul_le_mul_of_nonneg_right h1 h2]

private theorem tide_arith {L H E₀ E₁ K z Q : ℝ}
    (hL : 0 ≤ L) (h1 : L ≤ 2) (hh : 0 ≤ H) (hk : 0 ≤ z*Q) (hc : 64*z*Q ≤ K)
    (he : E₀^2 ≤ 4*z*Q*L*L) (h : E₁^2 ≤ 4*z*Q*L*H) :
    (2*E₀)^2 ≤ K ∧ (4*E₁)^2 ≤ K*(2*H) := by
  have t : 4*z*Q*L ≤ 8*z*Q := by linarith only [mul_le_mul_of_nonneg_left h1 hk]
  constructor
  · have t' := mul_le_mul t h1 hL (by linarith only [hk])
    linarith only [t',he,hc]
  · linarith only [h,mul_le_mul_of_nonneg_right t hh,mul_le_mul_of_nonneg_right hc hh]

private theorem scaled_optical {W : CovariantFour (TangentSpace I₄ p)}
    (hw : IsWeylAt g W) {T R X Y : TangentSpace I₄ p} (hu : g.form p T T = -1)
    (hn : g.form p R R = 0) (ho : g.form p T R = -1) (hx : g.form p R X = 0)
    (hy : g.form p R Y = 0) (σ : ℝ) :
    W.eval (σ • R) X (σ • R) Y ^ 2 ≤
      4*σ^4*belRobinson g W R T T T * g.form p X X * g.form p Y Y := by
  have he := TensorEvaluation.eval_smul W R X R Y σ 1 σ 1
  simp only [one_smul,mul_one] at he
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (optical_curvature hw hu hn ho hx hy) (by positivity : 0 ≤ σ^4)]

variable {r} {d ℓ : ℝ} {s : Sheet r d} (a : Ruling s ℓ)
local notation "A" => along D a.U a.Y
local notation "B" => along D a.U (along D a.U a.Y)
local notation "W" => loweredRiemann g.toPseudoRiemannianMetric D hs ht

include hc hr in
theorem ray_algebra {u : Label} (hu : u ∈ face d) {ρ : ℝ}
    (cap : 64*ℓ^4 ≤ ρ*(s.vol (0,u)*r.h (s.pt (0,u))))
    (jac : B (s.pt (0,u)) =
      curvatureTensor D hs ht (s.pt (0,u)) (a.U (s.pt (0,u))) (a.Y (s.pt (0,u))) (a.U (s.pt (0,u))))
    (hp' : g.form (s.pt (0,u)) (a.U (s.pt (0,u))) (A (s.pt (0,u))) = 0) :
    let x := s.pt (0,u)
    (2*g.form x (A x) (a.Y x))^2 ≤ 4*(2*g.form x (A x) (A x)) ∧
    (2*g.form x (B x) (a.Y x))^2 ≤ ρ*s.flux hs ht u.1 u.2 ∧
    (4*g.form x (B x) (A x))^2 ≤ ρ*s.flux hs ht u.1 u.2 * (2*g.form x (A x) (A x)) := by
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
  have hY := a.normal x (a.cover _ hu)
  rw [hU,map_smul,smul_apply,smul_eq_mul] at hY hp'
  have hY' := (mul_eq_zero.mp hY).resolve_left hsig.ne'
  have hA := (mul_eq_zero.mp hp').resolve_left hsig.ne'
  obtain ⟨b,hb,er⟩ := null_basis hu' hn ho
  have nn := perpendicular_nonneg hb er hA
  have le := a.size _ hu
  refine ⟨length_arith ((screen_inner hb er hA hY').trans_eq (mul_comm _ _)) le nn, ?_⟩
  have hy := scaled_optical hw hu' hn ho hY' hY' σ
  have ha := scaled_optical hw hu' hn ho hY' hA σ
  rw [← hU,loweredRiemann_eval,← jac] at ha hy
  refine tide_arith (perpendicular_nonneg hb er hY') le nn
    (mul_nonneg (by positivity : 0 ≤ σ^4) hq) ?_ hy ha
  have hcap : 64*σ^4 ≤ ρ*(s.vol (0,u)*r.h x)*c := by
    linarith only [hle,mul_le_mul_of_nonneg_right cap hc'.le]
  change _ ≤ ρ*(s.vol (0,u)*(r.h x * mvfderiv I₄ s.phase.a x (J x)))
  rw [he']
  convert mul_le_mul_of_nonneg_right hcap hq using 1
  ring

end TruthMines.Results.VacuumOpticalContinuation
