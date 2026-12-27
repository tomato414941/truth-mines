module

public import TruthMines.Results.VacuumOpticalContinuation.Sampling
public import TruthMines.Results.VacuumOpticalContinuation.Segment
public import TruthMines.Results.VacuumOpticalContinuation.Statement.OpticalTest
public import TruthMines.Results.VacuumOpticalContinuation.Transport
import Mathlib.Tactic.Linarith

/-! # Differentiating the balance of two null fields along the cut -/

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

open TruthMines.Results.VacuumCharacteristicRigidity (Moves Rate)
variable {g : LorentzianMetric I₄ M} {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  {r : Past g D} {d C ρ τ w : ℝ} {p : M} {V₀ X : TangentSpace I₄ p}
  (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
  (ht : D.torsion = 0) (hc : g.toPseudoRiemannianMetric.Compatible D)
  (hr : ∀ p, ricciTensor D hs ht p = 0)

namespace Probe
variable (A : Probe r d C ρ p V₀ X)

theorem inside (hd : 0 < d) : p ∈ A.ruling.O := by
  have h : A.sheet.curve 0 1 ∈ A.ruling.O := A.ruling.cover (0,1)
    ⟨tile_zero hd.le,finish⟩
  rwa [A.endpoint] at h

theorem perp (hd : 0 < d) : g.form p (A.ruling.U p) X = 0 := by
  have h := A.ruling.normal (0,1) ⟨tile_zero hd.le,finish⟩
  change g.form (A.sheet.curve 0 1) (A.ruling.U (A.sheet.curve 0 1))
    (A.ruling.Z (A.sheet.curve 0 1)) = 0 at h
  rwa [A.endpoint,A.output] at h

theorem end_displacement : A.ruling.displacement 1 0 = g.form p V₀ X := by
  change g.form (A.sheet.curve 0 1) (A.ruling.Y (A.sheet.curve 0 1))
    (A.ruling.Z (A.sheet.curve 0 1)) = _
  rw [A.endpoint,A.input,A.output]

include ht in
theorem end_rate (hd : 0 < d) :
    A.ruling.vel 1 0 = g.form p (D A.ruling.U p V₀) X := by
  change g.form (A.sheet.curve 0 1) (along D A.ruling.U A.ruling.Y
    (A.sheet.curve 0 1)) (A.ruling.Z (A.sheet.curve 0 1)) = _
  rw [A.endpoint,← A.ruling.commute_pair ht (A.inside hd)]
  unfold along
  rw [A.input,A.output]

end Probe

include hc in
private theorem eval_pair {γ : ℝ → M} (e : γ 0 = p)
    (h : Moves γ 0 (e.symm ▸ V₀)) {W Y : Fld}
    (dw : MDifferentiableAt I₄ (I₄).tangent (T% W) p)
    (dy : MDifferentiableAt I₄ (I₄).tangent (T% Y) p) (ey : Y p = X) :
    HasDerivAt (fun t => g.form (γ t) (W (γ t)) (Y (γ t)))
      (g.form p (D W p V₀) X + g.form p (D Y p V₀) (W p)) 0 := by
  subst p
  have d : Rate V₀ (g.toPseudoRiemannianMetric.pairField W Y)
      (g.form _ (D W _ V₀) (Y _) + g.form _ (D Y _ V₀) (W _)) :=
    ⟨g.toPseudoRiemannianMetric.pairField_mdifferentiableAt _ _ _ dw dy,hc _ W Y dw dy V₀⟩
  rw [ey] at d
  exact h.along d

include hc ht in
theorem paired_rate {N : Fld} (hn : MDifferentiableAt I₄ (I₄).tangent (T% N) p)
    (hd : 0 < d) {A B : Probe r d C ρ p V₀ X} (h : Paired N τ w A B) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ u+v ≤ w ∧
      τ*g.form p (D N p V₀) X = u*A.ruling.vel 1 0 + v*B.ruling.vel 1 0 := by
  obtain ⟨γ,e,u,v,hg,du,dv,hu,hv,hc',hz⟩ := h
  refine ⟨u 0,v 0,hu,hv,hc',?_⟩
  let Y := A.ruling.Z
  let j (W : Fld) (t : ℝ) := g.form (γ t) (W (γ t)) (Y (γ t))
  have hz' : (fun t => τ*j N t) =ᶠ[𝓝 0]
      (fun t => u t*j A.ruling.U t + v t*j B.ruling.U t) := by
    filter_upwards [hz] with t he
    have h' := congrArg (fun z => g.form (γ t) z (Y (γ t))) he
    simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul] at h'
    exact h'
  have dy := A.ruling.dz (A.inside hd)
  have d1 := eval_pair hc e hg hn dy A.output
  have d2 := eval_pair hc e hg (A.ruling.du (A.inside hd)) dy A.output
  have d3 := eval_pair hc e hg (B.ruling.du (B.inside hd)) dy A.output
  have dl := d1.const_mul τ
  have dr := (du.hasDerivAt.mul d2).add (dv.hasDerivAt.mul d3)
  have eq := dl.unique (dr.congr_of_eventuallyEq hz')
  have id0 : τ • N p = u 0 • A.ruling.U p + v 0 • B.ruling.U p := by
    have z := hz.self_of_nhds
    rw [e] at z
    exact z
  have h0 := congrArg (g.form p (D A.ruling.Z p V₀)) id0
  simp only [map_add,map_smul,smul_eq_mul] at h0
  have at0 (W : Fld) : g.form (γ 0) (W (γ 0)) (A.ruling.Z (γ 0)) = g.form p (W p) X := by
    have hy := congrArg (fun q => g.form q (W q) (A.ruling.Z q)) e
    rwa [A.output] at hy
  simp only [at0,A.perp hd,B.perp hd,mul_zero,zero_add] at eq
  rw [A.end_rate ht hd,B.end_rate ht hd]
  linarith only [h0,eq]

end TruthMines.Results.VacuumOpticalContinuation
