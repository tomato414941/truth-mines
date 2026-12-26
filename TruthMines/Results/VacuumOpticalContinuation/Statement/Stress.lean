module

public import TruthMines.Results.VacuumSimilarityRigidity.Statement.Region

/-! # One-sided deformation test on the two trace-free spatial tensors -/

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

/-- Five independent real entries of a symmetric trace-free 3 by 3 matrix. -/
structure STF where
  xx : ℝ
  xy : ℝ
  xz : ℝ
  yy : ℝ
  yz : ℝ

namespace STF

def val (A : STF) : Fin 3 → Fin 3 → ℝ :=
  ![![A.xx,A.xy,A.xz],![A.xy,A.yy,A.yz],![A.xz,A.yz,-A.xx-A.yy]]

def gram (A B : STF) (i j : Fin 3) : ℝ :=
  ∑ k, (A.val i k*A.val j k+B.val i k*B.val j k)

def size (A B : STF) : ℝ := ∑ i, gram A B i i

/-- Twice the sum of cross products of corresponding columns. -/
def flux (A B : STF) (i : Fin 3) : ℝ :=
  2 * ∑ k, (A.val (i+1) k * B.val (i+2) k - A.val (i+2) k * B.val (i+1) k)

def stress (A B : STF) (i j : Fin 3) : ℝ :=
  (if i = j then size A B else 0) - 2 * gram A B i j

end STF

/-- The sign test concerns the first derivatives of the observer and scalar
weight alone. A, B range over all pairs of real symmetric trace-free matrices,
independent of the spacetime curvature. The sign convention for the spatial
rate is g(D_X T,Y), the negative of the common ADM second fundamental form. -/
def power (g : LorentzianMetric I₄ M) (D : Conn) (T : Fld) (h : M → ℝ) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p)) (A B : STF) : ℝ :=
  -(mvfderiv I₄ h p (T p)) * STF.size A B +
    (∑ i : Fin 3, (mvfderiv I₄ h p (b i.succ) -
      3*h p*g.form p (D T p (T p)) (b i.succ))*STF.flux A B i) +
    3*h p*∑ i : Fin 3, ∑ j : Fin 3,
      g.form p (D T p (b i.succ)) (b j.succ) * STF.stress A B i j

/-- A past region with a smooth weight h and a function s for cutting off
escaping ends. No positive lower bound on h, strictness of the sign, or
control of derivatives transverse to the domain boundary is required. -/
structure Past (g : LorentzianMetric I₄ M) (D : Conn) where
  domain : Set M
  chart : OpenPartialHomeomorph M V
  observer : Fld
  h : M → ℝ
  s : M → ℝ
  φ : M → ℝ
  chart_ok : chart ∈ IsManifold.maximalAtlas I₄ ∞ M
  domain_open : IsOpen domain
  in_chart : domain ⊆ chart.source
  smooth_T : ContMDiff I₄ (I₄).tangent ∞ (T% observer)
  unit : ∀ p ∈ domain, g.form p (observer p) (observer p) = -1
  smooth_h : ContMDiffOn I₄ 𝓘(ℝ, ℝ) ∞ h domain
  smooth_s : ContMDiffOn I₄ 𝓘(ℝ, ℝ) ∞ s domain
  smooth_φ : ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ φ
  h_range : ∀ p ∈ domain, 0 < h p ∧ h p ≤ 1
  s_pos : ∀ p ∈ domain, 0 < s p
  φ_range : ∀ p, 0 ≤ φ p ∧ φ p ≤ 1
  base_compact : HasCompactSupport (fun p => 1 - φ p)
  base_in_chart : tsupport (fun p => 1 - φ p) ⊆ chart.source
  truncate : ∀ a : ℝ, 0 < a → ∃ K : Set M, IsCompact K ∧ K ⊆ domain ∧
    ∀ p ∈ domain, 0 < φ p → a ≤ s p → p ∈ K
  outflow : ∀ p ∈ domain, ∃ v : TangentSpace I₄ p,
    g.FutureCausalAt (observer p) v ∧ ∀ X, mvfderiv I₄ s p X = g.form p v X
  sign : ∀ p ∈ domain, ∃ b, Adapted g (observer p) b ∧
    ∀ A B, 0 ≤ power g D observer h p b A B

end TruthMines.Results.VacuumOpticalContinuation
