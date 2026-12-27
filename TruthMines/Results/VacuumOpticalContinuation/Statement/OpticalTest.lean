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

open Atlas

def Clock.axis {m : Tensor} (A : Clock g m) (E : Mat) (p : M) (i : Idx) : TangentSpace I₄ p :=
  ∑ a, E a i • coordinate A.e a p

/-- The spatial output Z is tested against the displacement of the
congruence in the input direction Y, which can be timelike. The bound at
the other end has no small parameter and no velocity enters the test. -/
structure Probe (r : Past g D) (d C ρ : ℝ) (p : M) (Y Z : TangentSpace I₄ p) where
  ℓ : ℝ
  sheet : Sheet r d
  ruling : Ruling sheet ℓ
  endpoint : sheet.curve 0 1 = p
  input : ruling.Y p = Y
  output : ruling.Z p = Z
  far : |ruling.displacement 0 0| ≤ 2
  volume : ∀ u ∈ face d, 8*ℓ^4 ≤ ρ*(sheet.vol (0,u)*r.h (sheet.pt (0,u)))
  angular : ∀ t ∈ seg, ∀ a : ℝ, 0 < a → 3*a ≤ d →
    ∀ x ∈ tile a, |third ruling.displacement t x| ≤ C*a^3

variable {d C ρ : ℝ} {p : M} {Y Z : TangentSpace I₄ p}

/-- Along just one curve with the prescribed input velocity, match the
slice normal by the two null velocities. The smaller the coefficients
at the mark, the longer the affine reach relative to the remaining time. -/
def Paired (N : Fld) (τ w : ℝ) (A B : Probe r d C ρ p Y Z) : Prop :=
  ∃ (γ : ℝ → M) (eq : γ 0 = p) (u v : ℝ → ℝ),
    Moves γ 0 (eq.symm ▸ Y) ∧ DifferentiableAt ℝ u 0 ∧ DifferentiableAt ℝ v 0 ∧
    0 < u 0 ∧ 0 < v 0 ∧ u 0 + v 0 ≤ w ∧
    ∀ᶠ t in 𝓝 0, τ • N (γ t) =
      u t • A.ruling.U (γ t) + v t • B.ruling.U (γ t)

open Matrix in
/-- Twelve tests in a single adapted tetrad at the event. No regularity
of the tetrad as the event varies is needed. -/
def Tests (r : Past g D) {m : Tensor} (A : Clock g m) (d C ρ τ w : ℝ) (p : M) : Prop :=
  ∃ E : Mat, (∀ i, E i 0 = normal (m (A.e p)) i) ∧
    Eᵀ * m (A.e p) * E = diagonal (fun μ => if μ = 0 then -1 else 1) ∧
    ∀ i j : Idx, j ≠ 0 →
      ∃ B₁ B₂ : Probe r d C ρ p (A.axis E p i) (A.axis E p j), Paired A.N τ w B₁ B₂

/-- Smallness is logarithmically averaged. -/
def Average (w : ℝ → ℝ) (R ε : ℝ) : Prop :=
  ContinuousOn w (Ioc 0 R) ∧ (∀ t ∈ Ioc 0 R, 0 ≤ w t) ∧
    ∃ θ b : ℝ, θ < ε^2 ∧ 0 < b ∧ ∀ a : ℝ, 0 < a → a < b →
      (∫ t in a..R, w t ^ 2 / t) ≤ θ * Real.log (R/a)

variable {m : Tensor}

/-- Only strictly interior points of sufficiently late sections are tested.
The probes can depend on the point, time and direction; there is no common
null gauge. The ratio bound ρ is allowed to decay arbitrarily slowly. -/
def Covered (r : Past g D) (A : Clock g m) (d C : ℝ) (ρ w : ℝ → ℝ) : Prop :=
  0 < d ∧ 0 ≤ C ∧ Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 ≤ ρ τ ∧
      ∀ x : Space, ‖x‖ < τ → event (-τ) x ∈ A.e.target ∧
        Tests r A d C (ρ τ) τ (w τ) (A.e.symm (event (-τ) x))

end TruthMines.Results.VacuumOpticalContinuation
