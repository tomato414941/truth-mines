module

public import TruthMines.Results.VacuumOpticalContinuation.Statement.Window
public import TruthMines.Results.VacuumOpticalContinuation.Statement.Foliation
public import TruthMines.Core.Geometry.Lorentzian.ChartFrame

/-! # Pairs of optical measurements on a marked cone -/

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

open TruthMines.Results.VacuumCharacteristicRigidity (Moves)

variable {g : LorentzianMetric I₄ M}
  {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  {r : Past g D}

def coordinate (e : OpenPartialHomeomorph M V) (i : Fin 4) : Fld :=
  AtlasChart.field e (EuclideanSpace.single i 1)

/-- A smooth identification with the given ADM chart on an open set.
The last three identities specify which normal to use. -/
structure Clock (g : LorentzianMetric I₄ M) (m : Atlas.Tensor) where
  e : OpenPartialHomeomorph M V
  N : Fld
  atlas : e ∈ IsManifold.maximalAtlas I₄ ∞ M
  smooth : ContMDiffOn I₄ (I₄).tangent ∞ (T% N) e.source
  gram : ∀ p ∈ e.source, ∀ i j,
    g.form p (coordinate e i p) (coordinate e j p) = m (e p) i j
  components : ∀ p ∈ e.source,
    N p = ∑ i, Atlas.normal (m (e p)) i • coordinate e i p
  unit : ∀ p ∈ e.source, g.form p (N p) (N p) = -1
  lower : ∀ p ∈ e.source, ∀ i,
    g.form p (N p) (coordinate e i p) = if i = 0 then -Atlas.lapse (m (e p)) else 0

/-- A unit-interval optical measurement ending at p. The scalar ρ measures
the geometric ratio of the fourth power of the affine length to weighted
three-volume, with the phase normalization in Ruling. The quantity C bounds angular third differences. -/
structure Probe (r : Past g D) (d C ρ : ℝ) (p : M) (X : TangentSpace I₄ p) where
  ℓ : ℝ
  sheet : Sheet r d
  ruling : Ruling sheet ℓ
  endpoint : sheet.curve 0 1 = p
  tangent : ruling.Y p = X
  volume : ∀ u ∈ face d, 64*ℓ^4 ≤ ρ*(sheet.vol (0,u)*r.h (sheet.pt (0,u)))
  angular : ∀ t ∈ seg, ∀ a : ℝ, 0 < a → 3*a ≤ d →
    ∀ x ∈ tile a, |third ruling.lengthSq t x| ≤ C*a^3

variable {d C ρ : ℝ} {p : M} {X : TangentSpace I₄ p}

/-- A prediction from three lengths squared, none measured at the endpoint. -/
def Probe.reading (A : Probe r d C ρ p X) : ℝ :=
  predict (fun t => A.ruling.lengthSq t 0) 1

/-- Match the two null fields along a curve in the tested direction.
Only values, not rates, occur in this identity. -/
def Paired (N : Fld) (τ L w : ℝ) (A B : Probe r d C ρ p X) : Prop :=
  ∃ (γ : ℝ → M) (eq : γ 0 = p) (u v : ℝ → ℝ),
    Moves γ 0 (eq.symm ▸ X) ∧ DifferentiableAt ℝ u 0 ∧ DifferentiableAt ℝ v 0 ∧
    0 < u 0 ∧ u 0 ≤ L ∧ 0 < v 0 ∧ v 0 ≤ L ∧
    (∀ᶠ t in 𝓝 0, τ • N (γ t) =
      u t • A.ruling.U (γ t) + v t • B.ruling.U (γ t)) ∧
    |u 0*A.reading + v 0*B.reading| ≤ w

/-- The spatial tests need only run over vectors of length at most one.
The remaining component measures the acceleration of the slice normal. -/
def Tests (r : Past g D) (N : Fld) (d C ρ τ L w : ℝ) (p : M) : Prop :=
  ∀ X : TangentSpace I₄ p, g.form p (N p) X = 0 → g.form p X X ≤ 1 →
    |τ * g.form p (D N p (N p)) X| ≤ w ∧ ∃ A B : Probe r d C ρ p X, Paired N τ L w A B

/-- Smallness is logarithmically averaged. -/
def Average (w : ℝ → ℝ) (R ε : ℝ) : Prop :=
  ContinuousOn w (Ioc 0 R) ∧ (∀ t ∈ Ioc 0 R, 0 ≤ w t) ∧
    ∃ θ b : ℝ, θ < ε^2 ∧ 0 < b ∧ ∀ a : ℝ, 0 < a → a < b →
      (∫ t in a..R, w t ^ 2 / t) ≤ θ * Real.log (R/a)

open Atlas
variable {m : Tensor}

/-- Only strictly interior points of sufficiently late sections are tested.
The probes can depend on the point, time and direction; there is no common
null gauge. The ratio bound ρ is allowed to decay arbitrarily slowly. -/
def Covered (r : Past g D) (A : Clock g m) (d C L : ℝ) (ρ w : ℝ → ℝ) : Prop :=
  0 < d ∧ 0 ≤ C ∧ 0 ≤ L ∧ Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 ≤ ρ τ ∧
      ∀ x : Space, ‖x‖ < τ → event (-τ) x ∈ A.e.target ∧
        Tests r A.N d C (ρ τ) τ L (w τ) (A.e.symm (event (-τ) x))

end TruthMines.Results.VacuumOpticalContinuation
