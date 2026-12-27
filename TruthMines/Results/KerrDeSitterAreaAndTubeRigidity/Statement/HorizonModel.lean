module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Statement.OrbitDirections
public import TruthMines.Core.Geometry.Lorentzian.Ernst.CircularRicci
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Positive cosmological vacuum fields and regular horizon and axis data -/
@[expose] public noncomputable section
open Set Filter
open scoped ContDiff Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity

/-- Anisotropic flat conformal metric inner product `⟨df, dh⟩_μ = μ⁻² f_x h_x + f_y h_y`. -/
def conformalDot (μ : ℝ) (f h : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  μ⁻¹ ^ 2 * (dxConformal f p * dxConformal h p) + dyConformal f p * dyConformal h p

/-- Flat conformal Laplacian `Δ_μ f = μ⁻² f_{xx} + f_{yy}`. -/
def conformalLaplacian (μ : ℝ) (f : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  μ⁻¹ ^ 2 * dxConformal (dxConformal f) p + dyConformal (dyConformal f) p

/-- Weighted conformal divergence `div_μ(w ∇f) = μ⁻² ∂_x(w f_x) + ∂_y(w f_y)`. -/
def conformalDiv (μ : ℝ) (w f : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  μ⁻¹ ^ 2 * dxConformal (fun q => w q * dxConformal f q) p +
    dyConformal (fun q => w q * dyConformal f q) p
/-- First scalar conformal Einstein–de Sitter residual
`eq_V = Δ_μ V + ⟨dU, dV⟩_μ / U + |dY|_μ² / (2 V³) + Λ e^{2a} V`. -/
def conformalEqV
    (μ Λ : ℝ) (U V a Y : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  conformalLaplacian μ V p + conformalDot μ U V p / U p +
    conformalDot μ Y Y p / (2 * (V p) ^ 3) + Λ * Real.exp (2 * a p) * V p

/-- Second scalar conformal Einstein–de Sitter residual
`eq_U = Δ_μ U + ⟨dU, dV⟩_μ / V - U |dY|_μ² / (2 V⁴) + Λ e^{2a} U`. -/
def conformalEqU
    (μ Λ : ℝ) (U V a Y : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  conformalLaplacian μ U p + conformalDot μ U V p / V p -
    U p * conformalDot μ Y Y p / (2 * (V p) ^ 4) + Λ * Real.exp (2 * a p) * U p

/-- Third scalar conformal Einstein–de Sitter residual (twist conservation)
`eq_Y = div_μ((U / V³) ∇Y)`. -/
def conformalEqY
    (μ : ℝ) (U V Y : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  conformalDiv μ (fun q => U q / (V q) ^ 3) Y p

/-- Fourth scalar conformal Einstein–de Sitter residual (orbit Gauss-curvature equation)
`eq_a = Δ_μ a - ⟨dU, dV⟩_μ / (U V) - |dY|_μ² / (4 V⁴)`. -/
def conformalEqA
    (μ : ℝ) (U V a Y : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  conformalLaplacian μ a p - conformalDot μ U V p / (U p * V p) -
    conformalDot μ Y Y p / (4 * (V p) ^ 4)

namespace Routhian
def logAxial (V : OrbitPlane→ℝ) (p : OrbitPlane) := 2*Real.log (V p)
def logArea (V a : OrbitPlane→ℝ) (p : OrbitPlane) := a p+Real.log (V p)

structure VacuumFields where
  lapse : OrbitPlane→ℝ
  axial : OrbitPlane→ℝ
  conformal : OrbitPlane→ℝ
  twist : OrbitPlane→ℝ

structure VacuumFields.Solves (F : VacuumFields) (μ Λ : ℝ) (Ω : Set OrbitPlane) : Prop where
  Ureg : ContDiffOn ℝ 2 F.lapse Ω
  Vreg : ContDiffOn ℝ 2 F.axial Ω
  Areg : ContDiffOn ℝ 2 F.conformal Ω
  Yreg : ContDiffOn ℝ 2 F.twist Ω
  positive : ∀p∈Ω, 0<F.lapse p ∧ 0<F.axial p
  equationA : ∀p∈Ω, conformalEqA μ F.lapse F.axial F.conformal F.twist p=0
  equationU : ∀p∈Ω, conformalEqU μ Λ F.lapse F.axial F.conformal F.twist p=0
  equationV : ∀p∈Ω, conformalEqV μ Λ F.lapse F.axial F.conformal F.twist p=0
  equationY : ∀p∈Ω, conformalEqY μ F.lapse F.axial F.twist p=0

abbrev VacuumFields.k (F : VacuumFields) := logArea F.axial F.conformal
abbrev offset (F G : VacuumFields) (p : OrbitPlane) := G.k p-F.k p

/-- The C³ regularity is imposed on the axial norm and twist, precisely
the two functions interpolated in the hyperbolic target. -/
structure VacuumFields.ErnstRegular (F : VacuumFields) (Ω : Set OrbitPlane) : Prop where
  axial : ContDiffOn ℝ 3 F.axial Ω
  twist : ContDiffOn ℝ 3 F.twist Ω

abbrev Rect (a b c d : ℝ) := Ioo a b ×ˢ Ioo c d
abbrev horizonDist (a b : ℝ) (p : OrbitPlane) : ℝ := min (p.1-a) (b-p.1)
abbrev axisDist (c d : ℝ) (p : OrbitPlane) : ℝ := min (p.2-c) (d-p.2)

structure RegularEdges (a b c d C : ℝ) (F : VacuumFields) : Prop where
  bounds : ∀ p∈Rect a b c d, ∀ i : Fin 2,
    |F.lapse p|≤C ∧ |F.axial p|≤C ∧ |directional (directions i) F.lapse p|≤C ∧
    |directional (directions i) F.axial p|≤C
  horizon : ∀ p∈Rect a b c d, |F.lapse p| ≤ C*horizonDist a b p
  axis : ∀ p∈Rect a b c d, |F.axial p| ≤ C*axisDist c d p

structure PhysicalRodData (a b c d C : ℝ) (F G : VacuumFields) : Prop where
  firstEdges : RegularEdges a b c d C F
  secondEdges : RegularEdges a b c d C G
  bounded : ∀ p∈Rect a b c d, ∀ i : Fin 2,
    |logAxial G.axial p-logAxial F.axial p|≤C ∧ |offset F G p|≤C ∧
    |directional (directions i) (offset F G) p|≤C ∧ |directional (directions i) F.twist p|≤C
  signedTwist : ∀ p∈Rect a b c d, |G.twist p-F.twist p| ≤ C*(F.axial p)^3
  horizonDensity : ∀ p∈Rect a b c d, |offset F G p|≤C*horizonDist a b p
  conical : ∀ p∈Rect a b c d,
    |logAxial G.axial p-logAxial F.axial p-offset F G p| ≤ C*axisDist c d p
  evenTwist : ∀ p∈Rect a b c d, |directional (directions 1) F.twist p|≤C*axisDist c d p

/-- The oriented inverse twist equation for the real frame-dragging
potential in the ansatz dφ−ω dt. For μ>0, the Hodge rotation has the
orientation dx∧dy and dY=(V³/U)⋆dω. -/
def VacuumFields.dragForm (F : VacuumFields) (μ : ℝ) (p : OrbitPlane) : OrbitPlane →L[ℝ] ℝ :=
  (μ * (F.lapse p / F.axial p ^ 3 * dyConformal F.twist p)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
  (-μ⁻¹ * (F.lapse p / F.axial p ^ 3 * dxConformal F.twist p)) • ContinuousLinearMap.snd ℝ ℝ ℝ

def VacuumFields.IsShift (F : VacuumFields) (μ : ℝ) (angle : OrbitPlane → ℝ) (Ω : Set OrbitPlane) : Prop :=
  ∀ p ∈ Ω, HasFDerivAt angle (F.dragForm μ p) p

/-- Full circular metric on the open four-dimensional coordinate cover,
as a bilinear form on actual model tangent vectors. The circular chart
orders the cyclic pair as axial angle, stationary time. -/
def VacuumFields.metric (F : VacuumFields) (μ : ℝ) (angle : OrbitPlane → ℝ)
    (x v w : SpacetimeModel) : ℝ :=
  let p := (chartProduct x).1
  let V := chartProduct v
  let W := chartProduct w
  show ℝ from (- (F.lapse p)^2) * V.2.2 * W.2.2 +
    (F.axial p)^2 * (V.2.1 - angle p * V.2.2) * (W.2.1 - angle p * W.2.2) +
    Real.exp (2*F.conformal p) * (μ^2 * V.1.1 * W.1.1 + V.1.2 * W.1.2)

/-- Both shifts exist without additional hypotheses. Every pair of choices
gives isometric circular metrics on the open four-dimensional coordinate
covers. The map fixes the orbit point and preserves the axial period. -/
def VacuumFields.MetricReconstruction (F G : VacuumFields) (μ : ℝ) (Ω : Set OrbitPlane) : Prop :=
  (∃ angle, F.IsShift μ angle Ω) ∧ (∃ ψ, G.IsShift μ ψ Ω) ∧
  ∀ {angle ψ : OrbitPlane → ℝ}, F.IsShift μ angle Ω → G.IsShift μ ψ Ω →
    ∃ s B : ℝ, 0 < s ∧ (∀ p ∈ Ω, ψ p = s * angle p + B) ∧
    ∃ E : SpacetimeModel ≃L[ℝ] SpacetimeModel,
      (∀ x, chartProduct (E x) =
        ((chartProduct x).1, ((chartProduct x).2.1 - B*(chartProduct x).2.2, s*(chartProduct x).2.2))) ∧
      ∀ x, (chartProduct x).1 ∈ Ω → ∀ v w, G.metric μ ψ x v w = F.metric μ angle (E x) (E v) (E w)

namespace Nariai
open Real
abbrev U (s : ℝ) (p : OrbitPlane) := s*sin p.1
abbrev V (p : OrbitPlane) := sin p.2
def fields (s : ℝ) : VacuumFields := ⟨U s,V,fun _=>0,fun _=>0⟩

end Nariai

end Routhian

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
