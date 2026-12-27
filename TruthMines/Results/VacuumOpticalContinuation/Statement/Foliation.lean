module

public import TruthMines.Results.VacuumOpticalContinuation.Statement.Stress
public import TruthMines.Results.VacuumOpticalContinuation.Statement.Readings
public import TruthMines.Results.VacuumCharacteristicRigidity.Statement.Screen

/-! # One-sided slabs through a marked characteristic slice -/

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

/-- This is a scalar level function on the past region only. It is allowed
to vary from slice to slice or from chart to chart. -/
structure CausalLevel {g : LorentzianMetric I₄ M} {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)} (r : Past g D) where
  a : M → ℝ
  smooth : ContMDiffOn I₄ 𝓘(ℝ,ℝ) ∞ a r.domain
  causal : ∀ p ∈ r.domain, ∃ w : TangentSpace I₄ p,
    g.FutureCausalAt (r.observer p) w ∧ ∀ X, mvfderiv I₄ a p X = g.form p w X

abbrev Label := Angle × ℝ
abbrev Param := ℝ × Label
def face (d : ℝ) := tile d ×ˢ seg
def slab (b d : ℝ) := Icc 0 b ×ˢ face d

variable {g : LorentzianMetric I₄ M} {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  (r : Past g D) (d : ℝ)

/-- The phase equals the first coordinate in a one-sided slab. No
uniform lower bound on its thickness is required. The packing map merely
identifies product Lebesgue measure with four-dimensional volume. -/
structure Sheet where
  phase : CausalLevel r
  e : OpenPartialHomeomorph M V
  pack : Param ≃ₜ V
  width : ℝ
  pos : 0 < width
  atlas : e ∈ IsManifold.maximalAtlas I₄ ∞ M
  mp : MeasurePreserving pack volume volume
  covers : ∀ z ∈ slab width d, pack z ∈ e.target
  domain : ∀ z ∈ slab width d, e.symm (pack z) ∈ r.domain
  level : ∀ z ∈ slab width d, phase.a (e.symm (pack z)) = z.1
  late : ∀ u ∈ face d, r.φ (e.symm (pack (0,u))) = 1

variable {r d}

def Sheet.pt (s : Sheet r d) (z : Param) := s.e.symm (s.pack z)

def Sheet.vol (s : Sheet r d) (z : Param) :=
  chartVolumeDensity g.toPseudoRiemannianMetric s.e (s.pack z)

open TruthMines.Results.VacuumCharacteristicRigidity (Moves)

def Sheet.curve (s : Sheet r d) (x : Angle) (t : ℝ) := s.pt (0,x,t)

/-- One null geodesic field, one connecting field and a parallel screen
axis. Y can be transverse to the level set, including a time variation.
The fourth-power condition uses the screen norm of Y modulo R together
with its component normal to the level. -/
structure Ruling (s : Sheet r d) (ℓ : ℝ) where
  O : Set M
  U : Fld
  Y : Fld
  Z : Fld
  op : IsOpen O
  cover : ∀ u ∈ face d, s.pt (0,u) ∈ O
  smoothU : ContMDiffOn I₄ (I₄).tangent ∞ (T% U) O
  smoothY : ContMDiffOn I₄ (I₄).tangent ∞ (T% Y) O
  smoothZ : ContMDiffOn I₄ (I₄).tangent ∞ (T% Z) O
  light : ∀ p ∈ O, g.form p (U p) (U p) = 0
  geodesic : ∀ p ∈ O, D U p (U p) = 0
  commute : ∀ p ∈ O, VectorField.mlieBracket I₄ U Y p = 0
  parallel : ∀ p ∈ O, D Z p (U p) = 0
  normal : ∀ u ∈ face d, let p := s.pt (0,u)
    g.form p (U p) (Z p) = 0
  motion : ∀ x ∈ tile d, ∀ t ∈ seg, Moves (s.curve x) t (U (s.curve x t))
  size : ∀ u ∈ face d, let p := s.pt (0,u)
    g.form p (Z p) (Z p) ≤ 1
  null : ∀ u ∈ face d, let p := s.pt (0,u)
    ∃ (R : TangentSpace I₄ p) (σ c : ℝ),
      g.form p R R = 0 ∧ g.form p (r.observer p) R = -1 ∧
      (∀ X, mvfderiv I₄ s.phase.a p X = c*g.form p R X) ∧
      0 < c ∧ 0 < σ ∧
      σ^4 * (g.form p (Y p) (Y p) + 2*g.form p R (Y p)*g.form p (r.observer p) (Y p))
        ≤ ℓ^4*c ∧ U p = σ • R

variable {s : Sheet r d} {ℓ : ℝ}

def Ruling.displacement (a : Ruling s ℓ) (t : ℝ) (x : Angle) :=
  let p := s.curve x t
  g.form p (a.Y p) (a.Z p)

end TruthMines.Results.VacuumOpticalContinuation
