module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Four-dimensional Lorentzian Einstein vacuum geometry and degenerate Killing horizons

Core 4D coordinate-geometric definitions on `ℝ⁴` (`Vec4 := EuclideanSpace ℝ (Fin 4)`) for the
all-order non-axisymmetric transverse spectral classification and universal infinite-multipole
pure-vacuum realization across the 4D extremal Kerr Killing horizon:

* Exact 4D Lorentzian signature `(-, +, +, +)` metrics (`IsLorentzianMetric4`), Levi-Civita
  Christoffel symbols (`christoffel4`), Riemann curvature (`riemann4`), Ricci curvature (`ricci4`),
  Kretschmann scalar (`kretschmann4`), and the 4D pure-vacuum Einstein equation `Ric(g) = 0`
  (`SatisfiesEinsteinVacuum4`).
* Exact Lie derivative of a metric along a vector field (`lieDerivMetric4`), Killing vector fields
  (`IsKillingField4`), degenerate (extremal, `κ = 0`) Killing horizons
  (`IsDegenerateKillingHorizon4`), scalar Killing norm and Lorentzian gradient invariants
  (`killingNorm4`, `gradNormSq4`), and marked local horizon isometries (`IsLocalMarkedIsometry4`).
* Explicit 4D Near-Horizon Extremal Kerr spacetime (`nhekMetric4`) and extremal Kerr horizon
  cross-section data (`extKerrGamma0`, `extKerrGyy`, `extKerrGpp`).
-/

@[expose] public section

noncomputable section

open Finset Matrix Set
open scoped ContDiff

namespace TruthMines.BlackHoleUniqueness

/-- Four-dimensional spacetime coordinate space `ℝ⁴`. -/
abbrev Vec4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Standard `μ`-th coordinate basis vector `e_μ` in `ℝ⁴`. -/
def basisVec4 (μ : Fin 4) : Vec4 :=
  EuclideanSpace.single μ (1 : ℝ)

/-- Explicit constructor `(x₀, x₁, x₂, x₃) ∈ ℝ⁴`. -/
def mkVec4 (x₀ x₁ x₂ x₃ : ℝ) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![x₀, x₁, x₂, x₃]

@[simp] lemma mkVec4_zero (x₀ x₁ x₂ x₃ : ℝ) : mkVec4 x₀ x₁ x₂ x₃ 0 = x₀ := rfl
@[simp] lemma mkVec4_one (x₀ x₁ x₂ x₃ : ℝ) : mkVec4 x₀ x₁ x₂ x₃ 1 = x₁ := rfl
@[simp] lemma mkVec4_two (x₀ x₁ x₂ x₃ : ℝ) : mkVec4 x₀ x₁ x₂ x₃ 2 = x₂ := rfl
@[simp] lemma mkVec4_three (x₀ x₁ x₂ x₃ : ℝ) : mkVec4 x₀ x₁ x₂ x₃ 3 = x₃ := rfl

/-- `μ`-th coordinate partial derivative `∂_μ f (x)` on `ℝ⁴`. -/
def pderiv4 (μ : Fin 4) (f : Vec4 → ℝ) (x : Vec4) : ℝ :=
  fderiv ℝ f x (basisVec4 μ)

/-- Covariant `(0, 2)` tensor field on `ℝ⁴` represented by its `4 × 4` matrix components. -/
abbrev Sym2Field4 : Type := Vec4 → Matrix (Fin 4) (Fin 4) ℝ

/-- Smooth vector field on `ℝ⁴`. -/
abbrev VecField4 : Type := Vec4 → Vec4

/-- Bilinear form `u^μ M_{μν} v^ν` associated to a `4 × 4` matrix `M` on `ℝ⁴`. -/
def bilinForm4 (M : Matrix (Fin 4) (Fin 4) ℝ) (u v : Vec4) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, M μ ν * u μ * v ν

/-- Quadratic form `v^μ M_{μν} v^ν` associated to a `4 × 4` matrix `M` on `ℝ⁴`. -/
def quadForm4 (M : Matrix (Fin 4) (Fin 4) ℝ) (v : Vec4) : ℝ :=
  bilinForm4 M v v

/-- Exact 4D Lorentzian metric condition of signature `(-, +, +, +) = (1, 3)` on `Ω ⊆ ℝ⁴`:
at every `x ∈ Ω`, `g(x)` is symmetric with `det g(x) < 0`, admits a `g(x)`-timelike vector `t`,
and is strictly positive-definite on a 3-dimensional spacelike span `span{e₁, e₂, e₃}` (which by
Sylvester's law of inertia rules out `(3, 1)` signature `(-, -, -, +)` and `(2, 2)` signature). -/
structure IsLorentzianMatrix4 (M : Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  isSymm : M.IsSymm
  det_neg : M.det < 0
  timelike_exists : ∃ t : Vec4, quadForm4 M t < 0
  spacelike3_exists : ∃ e₁ e₂ e₃ : Vec4,
    ∀ c₁ c₂ c₃ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) →
      0 < quadForm4 M (c₁ • e₁ + c₂ • e₂ + c₃ • e₃)

/-- Pointwise 4D Lorentzian metric of signature `(-, +, +, +)` on `Ω ⊆ ℝ⁴`. -/
def IsLorentzianMetric4 (g : Sym2Field4) (Ω : Set Vec4) : Prop :=
  ∀ x ∈ Ω, IsLorentzianMatrix4 (g x)

/-- Levi-Civita Christoffel symbols `Γ^σ_{μν}(x)` of a 4D metric `g`. -/
def christoffel4 (g : Sym2Field4) (x : Vec4) (σ μ ν : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ ρ : Fin 4, (g x)⁻¹ σ ρ *
    (pderiv4 μ (fun z => g z ν ρ) x +
     pderiv4 ν (fun z => g z μ ρ) x -
     pderiv4 ρ (fun z => g z μ ν) x)

/-- Riemann curvature tensor `R^σ_{ρμν}(x)` of a 4D metric `g`. -/
def riemann4 (g : Sym2Field4) (x : Vec4) (σ ρ μ ν : Fin 4) : ℝ :=
  pderiv4 μ (fun z => christoffel4 g z σ ν ρ) x -
  pderiv4 ν (fun z => christoffel4 g z σ μ ρ) x +
  ∑ lam : Fin 4,
    (christoffel4 g x σ μ lam * christoffel4 g x lam ν ρ -
     christoffel4 g x σ ν lam * christoffel4 g x lam μ ρ)

/-- Ricci curvature tensor `Ric_{μν}(x) = R^σ_{μσν}(x)` of a 4D metric `g`. -/
def ricci4 (g : Sym2Field4) (x : Vec4) (μ ν : Fin 4) : ℝ :=
  ∑ σ : Fin 4, riemann4 g x σ μ σ ν

/-- Lowered Riemann tensor `R_{αβμν}(x) = g_{ασ}(x) R^σ_{βμν}(x)`. -/
def riemannLower4 (g : Sym2Field4) (x : Vec4) (α β μ ν : Fin 4) : ℝ :=
  ∑ σ : Fin 4, g x α σ * riemann4 g x σ β μ ν

/-- Kretschmann curvature scalar `𝒦(x) = R_{αβμν} R^{αβμν}` of a 4D metric `g`. -/
def kretschmann4 (g : Sym2Field4) (x : Vec4) : ℝ :=
  ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
    ∑ α' : Fin 4, ∑ β' : Fin 4, ∑ μ' : Fin 4, ∑ ν' : Fin 4,
      (g x)⁻¹ α α' * (g x)⁻¹ β β' * (g x)⁻¹ μ μ' * (g x)⁻¹ ν ν' *
        riemannLower4 g x α β μ ν * riemannLower4 g x α' β' μ' ν'

/-- Exact `C^∞` 4D pure-vacuum (`Λ = 0`) Einstein equations `Ric(g) = 0` on an open domain
`Ω ⊆ ℝ⁴`. -/
structure SatisfiesEinsteinVacuum4 (g : Sym2Field4) (Ω : Set Vec4) : Prop where
  isOpen_domain : IsOpen Ω
  smooth : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω
  lorentzian : IsLorentzianMetric4 g Ω
  ricci_zero : ∀ x ∈ Ω, ∀ μ ν : Fin 4, ricci4 g x μ ν = 0

/-- Lie derivative `(ℒ_K g)_{μν}(x) = K^σ ∂_σ g_{μν} + g_{σν} ∂_μ K^σ + g_{μσ} ∂_ν K^σ`. -/
def lieDerivMetric4 (K : VecField4) (g : Sym2Field4) (x : Vec4) (μ ν : Fin 4) : ℝ :=
  (∑ σ : Fin 4, K x σ * pderiv4 σ (fun z => g z μ ν) x) +
  (∑ σ : Fin 4, g x σ ν * pderiv4 μ (fun z => K z σ) x) +
  (∑ σ : Fin 4, g x μ σ * pderiv4 ν (fun z => K z σ) x)

/-- `K` is a Killing vector field of `g` on `Ω` (`ℒ_K g = 0`). -/
def IsKillingField4 (K : VecField4) (g : Sym2Field4) (Ω : Set Vec4) : Prop :=
  ∀ x ∈ Ω, ∀ μ ν : Fin 4, lieDerivMetric4 K g x μ ν = 0

/-- Coordinate Killing vector field `∂_v = e₀` in adapted horizon coordinates `(v, r, y, φ)`. -/
def horizonGeneratorVec4 : VecField4 :=
  fun _ => basisVec4 0

/-- Azimuthal vector field `∂_φ = e₃` in adapted horizon coordinates `(v, r, y, φ)`. -/
def axialVec4 : VecField4 :=
  fun _ => basisVec4 3

/-- Scalar norm function `N_K(x) = g_x(K(x), K(x))` of a vector field `K`. -/
def killingNorm4 (K : VecField4) (g : Sym2Field4) (x : Vec4) : ℝ :=
  quadForm4 (g x) (K x)

/-- Lorentzian squared gradient norm `|∇f|_g²(x) = g^{μν}(x) ∂_μ f(x) ∂_ν f(x)`. -/
def gradNormSq4 (g : Sym2Field4) (f : Vec4 → ℝ) (x : Vec4) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, (g x)⁻¹ μ ν * pderiv4 μ f x * pderiv4 ν f x

/-- A smooth embedded null hypersurface `H ⊆ Ω` is a degenerate (extremal, `κ = 0`) Killing
horizon of `(g, K)` on `Ω` if:
1. `H = {x ∈ Ω | f(x) = 0}` is a nonempty smooth embedded regular level-set hypersurface of a
   defining function `f ∈ C^∞(Ω)` with nowhere-vanishing gradient `df|_H ≠ 0`,
2. `H` is a **null hypersurface** (`|∇f|_g²|_H = gradNormSq4 g f|_H = 0`),
3. `K` is a nowhere-vanishing Killing vector field on `Ω` that is **null normal** (and hence
   tangent) to `H` (`K^♭|_H = α df|_H` with `α(x) ≠ 0`, i.e.,
   `∑ μ, g_{μν}(x) K^μ(x) = α(x) ∂_ν f(x)`), and
4. `g(K, K)` vanishes to second order along `H` (`g(K, K)|_H = 0` and `d(g(K, K))|_H = 0`,
   equivalent to vanishing surface gravity `κ = 0`). -/
structure IsDegenerateKillingHorizon4
    (g : Sym2Field4) (K : VecField4) (Ω H : Set Vec4) : Prop where
  subset_domain : H ⊆ Ω
  nonempty_horizon : H.Nonempty
  embedded_null_hypersurface :
    ∃ f : Vec4 → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) f Ω ∧
      H = {x ∈ Ω | f x = 0} ∧
      (∀ x ∈ H, ∃ μ : Fin 4, pderiv4 μ f x ≠ 0) ∧
      (∀ x ∈ H, gradNormSq4 g f x = 0) ∧
      (∀ x ∈ H, ∃ α : ℝ, α ≠ 0 ∧
        ∀ ν : Fin 4, (∑ μ : Fin 4, g x μ ν * K x μ) = α * pderiv4 ν f x)
  killing : IsKillingField4 K g Ω
  generator_nonvanishing : ∀ x ∈ H, K x ≠ 0
  null_on_horizon : ∀ x ∈ H, killingNorm4 K g x = 0
  zero_surface_gravity : ∀ x ∈ H, ∀ μ : Fin 4, pderiv4 μ (killingNorm4 K g) x = 0

/-- Marked local `C²` diffeomorphism-isometry `ψ : (U₁, g₁, K₁) → (U₂, g₂, K₂)` preserving both the
4D Lorentzian metric (`ψ* g₂ = g₁`) and the marked Killing vector field (`ψ_* K₁ = K₂`). -/
structure IsLocalMarkedIsometry4
    (g₁ g₂ : Sym2Field4) (K₁ K₂ : VecField4) (U₁ U₂ : Set Vec4) (ψ : Vec4 → Vec4) : Prop where
  isOpen_src : IsOpen U₁
  isOpen_dst : IsOpen U₂
  contDiff : ContDiffOn ℝ 2 ψ U₁
  mapsTo : MapsTo ψ U₁ U₂
  jacobian_det_ne_zero : ∀ x ∈ U₁,
    (Matrix.of fun μ ν : Fin 4 => pderiv4 ν (fun z => ψ z μ) x).det ≠ 0
  pullback_metric : ∀ x ∈ U₁, ∀ u v : Vec4,
    bilinForm4 (g₂ (ψ x)) (fderiv ℝ ψ x u) (fderiv ℝ ψ x v) = bilinForm4 (g₁ x) u v
  pushforward_killing : ∀ x ∈ U₁, fderiv ℝ ψ x (K₁ x) = K₂ (ψ x)

/-- Any marked local isometry `ψ : (U₁, g₁, K₁) → (U₂, g₂, K₂)` preserves the scalar Killing norm
`N_K(x) = g(K, K)` pointwise (`N_{K₂}(ψ(x)) = N_{K₁}(x)`). -/
lemma IsLocalMarkedIsometry4.killingNorm_eq
    {g₁ g₂ : Sym2Field4} {K₁ K₂ : VecField4} {U₁ U₂ : Set Vec4} {ψ : Vec4 → Vec4}
    (hψ : IsLocalMarkedIsometry4 g₁ g₂ K₁ K₂ U₁ U₂ ψ) {x : Vec4} (hx : x ∈ U₁) :
    killingNorm4 K₂ g₂ (ψ x) = killingNorm4 K₁ g₁ x := by
  unfold killingNorm4 quadForm4
  rw [← hψ.pushforward_killing x hx]
  exact hψ.pullback_metric x hx (K₁ x) (K₁ x)

/-! ### Extremal Kerr horizon cross-section data and 4D Near-Horizon Extremal Kerr (NHEK) -/

/-- Boost function `Γ₀(y) = a₀² (1 + y²)` on the extremal Kerr horizon section (`y = cos θ`). -/
def extKerrGamma0 (a₀ y : ℝ) : ℝ :=
  a₀ ^ 2 * (1 + y ^ 2)

/-- Polar metric component `γ_{yy}(y) = a₀² (1 + y²) / (1 - y²)` of the extremal Kerr `S²`
horizon cross-section. -/
def extKerrGyy (a₀ y : ℝ) : ℝ :=
  a₀ ^ 2 * (1 + y ^ 2) / (1 - y ^ 2)

/-- Azimuthal metric component `γ_{φφ}(y) = 4 a₀² (1 - y²) / (1 + y²)` of the extremal Kerr `S²`
horizon cross-section. -/
def extKerrGpp (a₀ y : ℝ) : ℝ :=
  4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2)

/-- Open coordinate domain `Ω_NHEK = {x = (v, r, y, φ) ∈ ℝ⁴ | |y| < 1}` covering the two-sided
horizon collar (`r ∈ ℝ`, with degenerate Killing horizon at `{r = 0}`). -/
def nhekDomain4 : Set Vec4 :=
  {x : Vec4 | |x 2| < 1}

/-- Exact 4D Near-Horizon Extremal Kerr (NHEK) metric in boosted Gaussian-null coordinates
`x = (v, r, y, φ)` with scale `a₀ > 0`:
`g_NHEK = Γ₀(y) (-r² dv² + 2 dv dr) + γ_{yy}(y) dy² + γ_{φφ}(y) (dφ + r dv)²`. -/
def nhekMetric4 (a₀ : ℝ) (x : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let y := x 2
  let gam0 := extKerrGamma0 a₀ y
  let gyy := extKerrGyy a₀ y
  let gpp := extKerrGpp a₀ y
  !![(-gam0 + gpp) * r ^ 2, gam0, 0, r * gpp;
     gam0,                  0,    0, 0;
     0,                     0,    gyy, 0;
     r * gpp,               0,    0, gpp]

end TruthMines.BlackHoleUniqueness
