module

public import TruthMines.VacuumTrappedSurfaces.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Function spaces and 4D globally hyperbolic developments for Luk–Moschidis Problem 2.2

Exact definitions matching Jonathan Luk and Georgios Moschidis (*Pure Appl. Math. Q.* **20**
(2024), no. 4, 1463–1504, `arXiv:2204.09855v3`, Section 2, Problem 2.2, p. 4, and Section 3.5,
Definition 3.8, p. 7):

1. **Inhomogeneous Sobolev spaces `H^s(ℝ³)` (`s ≥ 0`)** (`MemHs_3`, `hsNorm3`, `sym2HsNorm3`),
   agreeing definitionally with `MemH32_3`/`MemH12_3` at `s = 3/2` and `s = 1/2` and equivalent to
   Luk–Moschidis's `B^s_{2,2}(ℝ³)`.
2. **Inhomogeneous Littlewood–Paley Besov spaces `B^s_{2,1}(ℝ³)`** (`IsLittlewoodPaleyCutoff3`,
   `lpProjectionL2_3`, `MemBesovB21_3`, `besovB21Norm3`, `sym2BesovB21Norm3`), defined verbatim via
   `P₀ f = 𝓕⁻¹(η 𝓕 f)` and `P_k f = 𝓕⁻¹((η(2^{-k}·) - η(2^{-k+1}·)) 𝓕 f)` (`k ≥ 1`) as in
   Definition 3.8(1) of `arXiv:2204.09855v3`, together with a concrete `C^∞` radial cutoff witness
   `exists_littlewoodPaleyCutoff3`.
3. **4D Lorentzian Einstein vacuum developments and spacetime compact trapped `2`-surfaces**
   (`SpacetimePt4`, `minkowskiMetric4`, `SatisfiesEinsteinVacuum4`, `InducesCauchyData4`,
   `IsCauchyHypersurface4`, `IsGloballyHyperbolicVacuumDevelopment4`,
   `IsEmbeddedSpacetimeTrappedSurface4`), imposing **no** product-slab or bounded coordinate-speed
   restriction, **no** harmonic/wave-coordinate restriction, **no** synchronous lapse/shift
   restriction, and **no** constant-time-slice or genus restriction on embedded compact spacelike
   `2`-surfaces.
-/

@[expose] public section

noncomputable section

open Finset Filter FourierTransform MeasureTheory Matrix Set
open scoped ContDiff ENNReal Real SchwartzMap Topology

namespace TruthMines.LukMoschidisProblem22

open TruthMines.VacuumTrappedSurfaces

/-! ### 1. General inhomogeneous Sobolev spaces `H^s(ℝ³)` (`s ≥ 0`) -/

/-- Inhomogeneous Sobolev `H^s(ℝ³)` membership (`f ∈ L²(ℝ³)` and
`∫ (1 + ‖ξ‖²)^s ‖𝓕 f(ξ)‖² dξ < ∞`). -/
def MemHs_3 (s : ℝ) (f : Vec3 → ℝ) : Prop :=
  MemLp f 2 (volume : Measure Vec3) ∧
  Integrable (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 2) ^ s * ‖l2Fourier3 f ξ‖ ^ 2)

/-- Squared inhomogeneous `H^s(ℝ³)` norm `∫ (1 + ‖ξ‖²)^s ‖𝓕 f(ξ)‖² dξ`. -/
def hsNormSq3 (s : ℝ) (f : Vec3 → ℝ) : ℝ :=
  ∫ ξ : Vec3, (1 + ‖ξ‖ ^ 2) ^ s * ‖l2Fourier3 f ξ‖ ^ 2

/-- Inhomogeneous `H^s(ℝ³)` norm `(∫ (1 + ‖ξ‖²)^s ‖𝓕 f(ξ)‖² dξ)^{1/2}`. -/
def hsNorm3 (s : ℝ) (f : Vec3 → ℝ) : ℝ :=
  Real.sqrt (hsNormSq3 s f)

/-- Tensor `H^s(ℝ³)` norm `∑_{i,j=1}^3 ‖T_{ij}‖_{H^s(ℝ³)}` (Luk–Moschidis Definition 3.8(2), p. 7). -/
def sym2HsNorm3 (s : ℝ) (T : Sym2Field3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, hsNorm3 s (fun x => T x i j)

/-- Tensor `H^s(ℝ³)` membership (`T_{ij} ∈ H^s(ℝ³)` for all `i, j ∈ Fin 3`). -/
def MemSym2Hs_3 (s : ℝ) (T : Sym2Field3) : Prop :=
  ∀ i j : Fin 3, MemHs_3 s (fun x => T x i j)

/-! ### 2. Verbatim Littlewood–Paley Besov spaces `B^s_{2,1}(ℝ³)` (Luk–Moschidis Definition 3.8) -/

/-- Radial smooth cutoff `η : ℝ³ → [0, 1]` satisfying Luk–Moschidis Definition 3.8
(`arXiv:2204.09855v3`, p. 7): radial, `C^∞` smooth, `η(ξ) = 1` for `‖ξ‖ ≤ 1`, and `η(ξ) = 0` for
`‖ξ‖ ≥ 2`. -/
structure IsLittlewoodPaleyCutoff3 (η : Vec3 → ℝ) : Prop where
  contDiff : ContDiff ℝ (⊤ : ℕ∞) η
  mem_Icc : ∀ ξ : Vec3, η ξ ∈ Icc (0 : ℝ) 1
  radial : ∀ ξ₁ ξ₂ : Vec3, ‖ξ₁‖ = ‖ξ₂‖ → η ξ₁ = η ξ₂
  eq_one_of_le_one : ∀ ξ : Vec3, ‖ξ‖ ≤ 1 → η ξ = 1
  eq_zero_of_two_le : ∀ ξ : Vec3, 2 ≤ ‖ξ‖ → η ξ = 0

/-- Dyadic frequency multiplier `m_k(ξ)` (`k ≥ 0`) of Luk–Moschidis Definition 3.8:
`m₀(ξ) = η(ξ)` and `m_k(ξ) = η(2^{-k} ξ) - η(2^{-k+1} ξ)` for `k ≥ 1`. -/
def lpMultiplier3 (η : Vec3 → ℝ) (k : ℕ) (ξ : Vec3) : ℝ :=
  match k with
  | 0 => η ξ
  | m + 1 => η (((2 : ℝ) ^ (-(m + 1 : ℝ))) • ξ) - η (((2 : ℝ) ^ (-(m : ℝ))) • ξ)

/-- `L²(ℝ³)` norm `‖P_k f‖_{L²(ℝ³)}` of the `k`-th Littlewood–Paley projection
`P_k f = 𝓕⁻¹(m_k · 𝓕 f)` (`k ≥ 0`), equal by `L²`-Plancherel unitarity of `𝓕⁻¹` to
`(∫ |m_k(ξ)|² ‖𝓕 f(ξ)‖² dξ)^{1/2}`. -/
def lpShellL2Norm3 (η : Vec3 → ℝ) (k : ℕ) (f : Vec3 → ℝ) : ℝ :=
  Real.sqrt (∫ ξ : Vec3, (lpMultiplier3 η k ξ) ^ 2 * ‖l2Fourier3 f ξ‖ ^ 2)

/-- Inhomogeneous Besov `B^s_{2,1}(ℝ³)` membership (`f ∈ L²(ℝ³)` and summable dyadic `ℓ¹` shell
series `∑_{k ≥ 0} 2^{s k} ‖P_k f‖_{L²(ℝ³)} < ∞`, Luk–Moschidis Definition 3.8(1), p. 7). -/
def MemBesovB21_3 (η : Vec3 → ℝ) (s : ℝ) (f : Vec3 → ℝ) : Prop :=
  MemLp f 2 (volume : Measure Vec3) ∧
  Summable (fun k : ℕ => (2 : ℝ) ^ (s * (k : ℝ)) * lpShellL2Norm3 η k f)

/-- Inhomogeneous Besov `B^s_{2,1}(ℝ³)` norm `∑_{k ≥ 0} 2^{s k} ‖P_k f‖_{L²(ℝ³)}`
(Luk–Moschidis Definition 3.8(1), p. 7, for `p = 2, q = 1`). -/
def besovB21Norm3 (η : Vec3 → ℝ) (s : ℝ) (f : Vec3 → ℝ) : ℝ :=
  ∑' k : ℕ, (2 : ℝ) ^ (s * (k : ℝ)) * lpShellL2Norm3 η k f

/-- Tensor `B^s_{2,1}(ℝ³)` membership (`T_{ij} ∈ B^s_{2,1}(ℝ³)` for all `i, j ∈ Fin 3`). -/
def MemSym2BesovB21_3 (η : Vec3 → ℝ) (s : ℝ) (T : Sym2Field3) : Prop :=
  ∀ i j : Fin 3, MemBesovB21_3 η s (fun x => T x i j)

/-- Tensor `B^s_{2,1}(ℝ³)` norm `∑_{i,j=1}^3 ‖T_{ij}‖_{B^s_{2,1}(ℝ³)}`
(Luk–Moschidis Definition 3.8(2), p. 7). -/
def sym2BesovB21Norm3 (η : Vec3 → ℝ) (s : ℝ) (T : Sym2Field3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, besovB21Norm3 η s (fun x => T x i j)

/-- Inhomogeneous Besov `B^s_{2,2}(ℝ³)` squared norm `∑_{k ≥ 0} 2^{2 s k} ‖P_k f‖²_{L²(ℝ³)}`
of Luk–Moschidis Definition 3.8(1) (`H^s(ℝ³) := B^s_{2,2}(ℝ³)`, p. 7). -/
def besovB22NormSq3 (η : Vec3 → ℝ) (s : ℝ) (f : Vec3 → ℝ) : ℝ :=
  ∑' k : ℕ, (2 : ℝ) ^ (2 * s * (k : ℝ)) * (lpShellL2Norm3 η k f) ^ 2

/-- Literal Schwartz-completion `H^s(ℝ³) = B^s_{2,2}(ℝ³)` membership of Luk–Moschidis
Definition 3.8(1) (`arXiv:2204.09855v3`, p. 7): `f ∈ L²(ℝ³)` is the `L²`-limit of a sequence of
Schwartz functions `φ_n ∈ 𝓢(ℝ³, ℝ)` that is Cauchy in the `B^s_{2,2}(ℝ³)` norm. -/
def MemSchwartzCompletionB22_3 (η : Vec3 → ℝ) (s : ℝ) (f : Vec3 → ℝ) : Prop :=
  MemLp f 2 (volume : Measure Vec3) ∧
  ∃ φ : ℕ → 𝓢(Vec3, ℝ),
    Tendsto (fun n => ∫ x : Vec3, (φ n x - f x) ^ 2) atTop (nhds 0) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      besovB22NormSq3 η s (fun x => φ m x - φ n x) < ε ^ 2

/-- Literal Schwartz-completion `B^s_{2,1}(ℝ³)` membership of Luk–Moschidis Definition 3.8(1)
(`arXiv:2204.09855v3`, p. 7): `f ∈ L²(ℝ³)` is the `L²`-limit of a sequence of Schwartz functions
`φ_n ∈ 𝓢(ℝ³, ℝ)` that is Cauchy in the `B^s_{2,1}(ℝ³)` norm. -/
def MemSchwartzCompletionB21_3 (η : Vec3 → ℝ) (s : ℝ) (f : Vec3 → ℝ) : Prop :=
  MemLp f 2 (volume : Measure Vec3) ∧
  ∃ φ : ℕ → 𝓢(Vec3, ℝ),
    Tendsto (fun n => ∫ x : Vec3, (φ n x - f x) ^ 2) atTop (nhds 0) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      besovB21Norm3 η s (fun x => φ m x - φ n x) < ε

/-- Tensor Schwartz-completion `H^s(ℝ³) = B^s_{2,2}(ℝ³)` membership of Luk–Moschidis
Definition 3.8(1)–(2) (`arXiv:2204.09855v3`, p. 7). -/
def MemSym2SchwartzCompletionB22_3 (η : Vec3 → ℝ) (s : ℝ) (T : Sym2Field3) : Prop :=
  ∀ i j : Fin 3, MemSchwartzCompletionB22_3 η s (fun x => T x i j)

/-- Tensor Schwartz-completion `B^s_{2,1}(ℝ³)` membership of Luk–Moschidis
Definition 3.8(1)–(2) (`arXiv:2204.09855v3`, p. 7). -/
def MemSym2SchwartzCompletionB21_3 (η : Vec3 → ℝ) (s : ℝ) (T : Sym2Field3) : Prop :=
  ∀ i j : Fin 3, MemSchwartzCompletionB21_3 η s (fun x => T x i j)

/-- Explicit `C^∞` radial Littlewood–Paley cutoff `η(ξ) = smoothTransition((4 - ‖ξ‖²) / 3)`. -/
def standardLPCutoff3 (ξ : Vec3) : ℝ :=
  Real.smoothTransition ((4 - ‖ξ‖ ^ 2) / 3)

lemma isLittlewoodPaleyCutoff3_standard :
    IsLittlewoodPaleyCutoff3 standardLPCutoff3 where
  contDiff := by
    have hnormSq : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : Vec3 => ‖ξ‖ ^ 2) := by
      have heq : (fun ξ : Vec3 => ‖ξ‖ ^ 2) = fun ξ : Vec3 => ∑ i : Fin 3, (ξ i) ^ 2 := by
        ext ξ
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
        simp [Real.norm_eq_abs, sq_abs]
      rw [heq]
      exact ContDiff.sum fun i _ => ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff.pow 2)
    exact (Real.smoothTransition.contDiff : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition).comp
      ((contDiff_const.sub hnormSq).div_const 3)
  mem_Icc ξ := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  radial ξ₁ ξ₂ h := by simp [standardLPCutoff3, h]
  eq_one_of_le_one ξ h := by
    apply Real.smoothTransition.one_of_one_le
    have hsq : ‖ξ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ξ]
    linarith
  eq_zero_of_two_le ξ h := by
    apply Real.smoothTransition.zero_of_nonpos
    have hsq : 4 ≤ ‖ξ‖ ^ 2 := by nlinarith [norm_nonneg ξ]
    linarith

/-! ### 3. Four-dimensional globally hyperbolic Einstein vacuum developments and trapped surfaces -/

/-- Four-dimensional spacetime `ℝ^{1+3}` (`0` = time `t`, `1..3` = spatial `x¹..x³`). -/
abbrev SpacetimePt4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Embed `(t, x) ∈ ℝ × ℝ³` into `SpacetimePt4`. -/
def mkSpacetimePt4 (t : ℝ) (x : Vec3) : SpacetimePt4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ =>
    if _ : μ = 0 then t else x ⟨μ.val - 1, by omega⟩

/-- Standard `μ`-th basis vector `e_μ` in `SpacetimePt4`. -/
def basisE4 (μ : Fin 4) : SpacetimePt4 :=
  EuclideanSpace.single μ (1 : ℝ)

/-- `μ`-th spacetime partial derivative `∂_μ f (p)` on `ℝ^{1+3}`. -/
def pderivE4 (μ : Fin 4) (f : SpacetimePt4 → ℝ) (p : SpacetimePt4) : ℝ :=
  fderiv ℝ f p (basisE4 μ)

/-- Covariant `(0, 2)` spacetime metric/tensor field on `ℝ^{1+3}`. -/
abbrev Sym2Field4 : Type := SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ

/-- Standard 4D Minkowski metric `m = diag(-1, +1, +1, +1)`. -/
def minkowskiMetric4 : Sym2Field4 :=
  fun _ => Matrix.diagonal fun μ : Fin 4 => if μ = 0 then (-1 : ℝ) else 1

/-- Lorentzian signature `(-, +, +, +)` on `U ⊆ ℝ^{1+3}`: symmetric, negative determinant,
timelike direction, and positive-definite 3D spatial subspace. -/
structure IsLorentzianMetric4 (g4 : Sym2Field4) (U : Set SpacetimePt4) : Prop where
  symm : ∀ p ∈ U, (g4 p).IsSymm
  det_neg : ∀ p ∈ U, (g4 p).det < 0
  exists_timelike : ∀ p ∈ U, ∃ v : Fin 4 → ℝ, dotProduct v ((g4 p).mulVec v) < 0
  spatial_posDef : ∀ p ∈ U, ∃ E : Matrix (Fin 4) (Fin 3) ℝ, (Eᵀ * g4 p * E).PosDef

/-- 4D Levi-Civita Christoffel symbols `Γ^ρ_{αβ}(p)` of `g4`. -/
def christoffel4 (g4 : Sym2Field4) (p : SpacetimePt4) (ρ α β : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ σ : Fin 4, (g4 p)⁻¹ ρ σ *
    (pderivE4 α (fun q => g4 q β σ) p +
     pderivE4 β (fun q => g4 q α σ) p -
     pderivE4 σ (fun q => g4 q α β) p)

/-- Full 4D Riemann curvature tensor `R^ρ_{σαβ}(p)` of `g4`. -/
def riemann4 (g4 : Sym2Field4) (p : SpacetimePt4) (ρ σ α β : Fin 4) : ℝ :=
  (pderivE4 α (fun q => christoffel4 g4 q ρ β σ) p -
   pderivE4 β (fun q => christoffel4 g4 q ρ α σ) p) +
  ∑ μ : Fin 4,
    (christoffel4 g4 p ρ α μ * christoffel4 g4 p μ β σ -
     christoffel4 g4 p ρ β μ * christoffel4 g4 p μ α σ)

/-- 4D Ricci curvature tensor `Ric^{(4)}_{αβ}(p) = R^μ_{αμβ}(p)`. -/
def ricci4 (g4 : Sym2Field4) (p : SpacetimePt4) (α β : Fin 4) : ℝ :=
  ∑ μ : Fin 4, riemann4 g4 p μ α μ β

/-- Exact nonlinear 4D Lorentzian Einstein vacuum field equations `Ric^{(4)}(g^{(4)}) = 0` on `U`. -/
structure SatisfiesEinsteinVacuum4 (g4 : Sym2Field4) (U : Set SpacetimePt4) : Prop where
  lorentzian : IsLorentzianMetric4 g4 U
  ricci_eq_zero : ∀ p ∈ U, ∀ α β : Fin 4, ricci4 g4 p α β = 0

/-- General `3 + 1` Cauchy initial-data induction `(g₀, k₀)` along a `C³` spacelike hypersurface
embedding `ι : ℝ³ → U` with respect to its future-directed unit timelike normal field
`n : ℝ³ → ℝ⁴` (matching Luk–Moschidis `arXiv:2204.09855v3`, Section 3.2, p. 4:
`g₀(X, Y) = g^{(4)}(dι X, dι Y)` and `k₀(X, Y) = g^{(4)}(∇^{(4)}_{dι X} n, dι Y)`). -/
structure InducesCauchyData4 (g4 : Sym2Field4) (U : Set SpacetimePt4)
    (T_time : SpacetimePt4 → Fin 4 → ℝ) (ι : Vec3 → SpacetimePt4)
    (n : Vec3 → Fin 4 → ℝ) (g0 k0 : Sym2Field3) : Prop where
  mapsTo : ∀ x : Vec3, ι x ∈ U
  contDiff_ι : ContDiff ℝ 3 ι
  contDiff_n : ∀ α : Fin 4, ContDiff ℝ 2 (fun x => n x α)
  unit_timelike_n : ∀ x : Vec3, dotProduct (n x) ((g4 (ι x)).mulVec (n x)) = -1
  future_directed_n : ∀ x : Vec3, dotProduct (n x) ((g4 (ι x)).mulVec (T_time (ι x))) < 0
  normal_to_slice : ∀ x : Vec3, ∀ i : Fin 3,
    ∑ α : Fin 4, ∑ β : Fin 4,
      g4 (ι x) α β * n x α * pderiv3 i (fun y => ι y β) x = 0
  induced_metric : ∀ x : Vec3, ∀ i j : Fin 3,
    ∑ α : Fin 4, ∑ β : Fin 4,
      g4 (ι x) α β * pderiv3 i (fun y => ι y α) x * pderiv3 j (fun y => ι y β) x = g0 x i j
  second_fundamental : ∀ x : Vec3, ∀ i j : Fin 3,
    ∑ α : Fin 4, ∑ β : Fin 4,
      g4 (ι x) α β *
        (pderiv3 i (fun y => n y α) x +
          ∑ γ : Fin 4, ∑ δ : Fin 4,
            christoffel4 g4 (ι x) α γ δ * pderiv3 i (fun y => ι y γ) x * n x δ) *
        pderiv3 j (fun y => ι y β) x = k0 x i j

/-- Extract spatial `Vec3` coordinates `(p 1, p 2, p 3)` from `p : SpacetimePt4`. -/
def spatialPart4 (p : SpacetimePt4) : Vec3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i => p ⟨i.val + 1, by omega⟩

/-- Future-directed `C¹` causal curve `γ : ℝ → U` that is both future-inextendible and
past-inextendible in `U` (every open parameter interval `(a, b)` is `C^∞` orientation-preservingly
diffeomorphic to `ℝ`, so `ℝ`-parameterized curves cover all maximal inextendible `C¹` causal
curves in `(U, g^{(4)})`). -/
structure IsInextendibleCausalCurve4 (g4 : Sym2Field4) (U : Set SpacetimePt4)
    (T_time : SpacetimePt4 → Fin 4 → ℝ) (γ : ℝ → SpacetimePt4) : Prop where
  mapsTo : ∀ s : ℝ, γ s ∈ U
  contDiff : ContDiff ℝ 1 γ
  future_directed : ∀ s : ℝ,
    dotProduct (fun α => deriv (fun r => γ r α) s) ((g4 (γ s)).mulVec (T_time (γ s))) < 0
  causal : ∀ s : ℝ,
    dotProduct (fun α => deriv (fun r => γ r α) s)
      ((g4 (γ s)).mulVec (fun α => deriv (fun r => γ r α) s)) ≤ 0
  future_inextendible : ¬ ∃ q ∈ U, Tendsto γ atTop (nhds q)
  past_inextendible : ¬ ∃ q ∈ U, Tendsto γ atBot (nhds q)

/-- Coordinate-invariant Cauchy hypersurface `Σ ⊆ U` in a time-oriented 4D Lorentzian spacetime
`(U, g^{(4)}, T_time)`: every future- and past-inextendible `C¹` causal curve in `(U, g^{(4)})`
intersects `Σ` at a unique parameter `s : ℝ`. -/
def IsCauchyHypersurface4 (g4 : Sym2Field4) (U : Set SpacetimePt4)
    (T_time : SpacetimePt4 → Fin 4 → ℝ) (SigmaSlice : Set SpacetimePt4) : Prop :=
  SigmaSlice ⊆ U ∧
  ∀ γ : ℝ → SpacetimePt4,
    IsInextendibleCausalCurve4 g4 U T_time γ → ∃! s : ℝ, γ s ∈ SigmaSlice

/-- Coordinate-invariant `C³` 4D globally hyperbolic Einstein vacuum development `(U, g^{(4)}, τ, ι)`
of `(ℝ³, g₀, k₀)` on a connected open spacetime chart/domain `U ⊆ ℝ^{1+3}` (with **no** product-slab
assumption, **no** bounded coordinate-speed assumption at spatial infinity, and **no**
harmonic/wave-coordinate assumption; in particular invariant under arbitrary spacetime
diffeomorphisms such as `(T, X) = (t, e^t x)`):
* `τ : U → ℝ` is a `C³` Cauchy time function (`g^{-1}(dτ, dτ) < 0`) whose zero level set
  `{p ∈ U | τ(p) = 0}` is the embedded Cauchy hypersurface `ι(ℝ³)` (`IsCauchyHypersurface4`);
* for every `p_* ∈ U`, the set of points on `C¹` causal curves in `U` connecting `p_*` and
  `ι(ℝ³)` is contained in a compact subset of `U` (compactness of causal diamonds); and
* `ι` isometrically induces `(g₀, k₀)`. -/
structure IsGloballyHyperbolicVacuumDevelopment4 (g0 k0 : Sym2Field3)
    (U : Set SpacetimePt4) (g4 : Sym2Field4) (τ : SpacetimePt4 → ℝ)
    (ι : Vec3 → SpacetimePt4) (n0 : Vec3 → Fin 4 → ℝ) : Prop where
  isOpen_U : IsOpen U
  isPreconnected_U : IsPreconnected U
  contDiff_g4 : ∀ α β : Fin 4, ContDiffOn ℝ 3 (fun p => g4 p α β) U
  vacuum : SatisfiesEinsteinVacuum4 g4 U
  contDiff_τ : ContDiffOn ℝ 3 τ U
  timelike_dτ : ∀ p ∈ U,
    ∑ α : Fin 4, ∑ β : Fin 4, (g4 p)⁻¹ α β * pderivE4 α τ p * pderivE4 β τ p < 0
  zero_set_τ : {p ∈ U | τ p = 0} = Set.range ι
  inj_ι : Function.Injective ι
  cauchy_slice :
    IsCauchyHypersurface4 g4 U
      (fun p μ => -∑ ν : Fin 4, (g4 p)⁻¹ μ ν * pderivE4 ν τ p)
      (Set.range ι)
  compact_causal_between_slice : ∀ p_star ∈ U,
    ∃ K : Set SpacetimePt4, IsCompact K ∧ K ⊆ U ∧
      ∀ (γ : ℝ → SpacetimePt4) (a b : ℝ), a ≤ b →
        ContDiffOn ℝ 1 γ (Icc a b) →
        MapsTo γ (Icc a b) U →
        ((γ a ∈ Set.range ι ∧ γ b = p_star) ∨ (γ a = p_star ∧ γ b ∈ Set.range ι)) →
        (∀ s ∈ Icc a b,
          0 ≤ ∑ α : Fin 4, pderivE4 α τ (γ s) * derivWithin (fun r => γ r α) (Icc a b) s) →
        (∀ s ∈ Icc a b,
          dotProduct (fun α => derivWithin (fun r => γ r α) (Icc a b) s)
            ((g4 (γ s)).mulVec (fun α => derivWithin (fun r => γ r α) (Icc a b) s)) ≤ 0) →
        ∀ s ∈ Icc a b, γ s ∈ K
  induces_initial_data :
    InducesCauchyData4 g4 U
      (fun p μ => -∑ ν : Fin 4, (g4 p)⁻¹ μ ν * pderivE4 ν τ p) ι n0 g0 k0

/-- Geodesic completeness of a 4D Lorentzian spacetime `(U, g^{(4)})`: for every basepoint `p ∈ U`
and initial velocity `v ∈ ℝ⁴`, there exists a globally defined `C²` affine geodesic
`γ : ℝ → U` (`γ''^ρ + Γ^ρ_{αβ} γ'^α γ'^β = 0`) with `γ(0) = p` and `γ'(0) = v` (preventing any
proper open extension). -/
def IsGeodesicallyComplete4 (g4 : Sym2Field4) (U : Set SpacetimePt4) : Prop :=
  ∀ p ∈ U, ∀ v : Fin 4 → ℝ,
    ∃ γ : ℝ → SpacetimePt4,
      (∀ s : ℝ, γ s ∈ U) ∧
      ContDiff ℝ 2 γ ∧
      γ 0 = p ∧
      (∀ α : Fin 4, deriv (fun s => γ s α) 0 = v α) ∧
      ∀ s : ℝ, ∀ ρ : Fin 4,
        deriv (deriv (fun r => γ r ρ)) s +
          ∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g4 (γ s) ρ α β *
              deriv (fun r => γ r α) s *
              deriv (fun r => γ r β) s = 0

/-- Coordinate-invariant `C²` time-orientation-preserving isometric embedding
`Ψ : (U, g^{(4)}, T_time) → (U', g'^{(4)}, T'_time)` between 4D Lorentzian spacetimes. -/
structure IsTimeOrientedIsometricEmbedding4
    (g4 : Sym2Field4) (U : Set SpacetimePt4) (T_time : SpacetimePt4 → Fin 4 → ℝ)
    (g4' : Sym2Field4) (U' : Set SpacetimePt4) (T_time' : SpacetimePt4 → Fin 4 → ℝ)
    (Ψ : SpacetimePt4 → SpacetimePt4) : Prop where
  mapsTo : MapsTo Ψ U U'
  injOn : Set.InjOn Ψ U
  contDiffOn : ContDiffOn ℝ 2 Ψ U
  metric_pullback : ∀ p ∈ U, ∀ α β : Fin 4,
    g4 p α β = ∑ μ : Fin 4, ∑ ν : Fin 4,
      g4' (Ψ p) μ ν *
        pderivE4 α (fun q => Ψ q μ) p *
        pderivE4 β (fun q => Ψ q ν) p
  time_orientation : ∀ p ∈ U,
    dotProduct (fun μ => ∑ α : Fin 4, pderivE4 α (fun q => Ψ q μ) p * T_time p α)
      ((g4' (Ψ p)).mulVec (T_time' (Ψ p))) < 0

/-- Embedded compact `C²` spacelike future-trapped `2`-surface `S ⊆ U` in a time-oriented 4D
Lorentzian spacetime `(U, g^{(4)}, T_time)` (of arbitrary genus/topology and arbitrary spacetime
tilt, not restricted to a constant-`t` coordinate slice): at every `p ∈ S`, `S` admits a local
`C²` spacelike surface parameterization `σ` around `p` along which every future-directed null
normal `L ∈ (T_p S)^⊥ \ {0}` has strictly negative null expansion `θ_L(p) = -g^{(4)}(L, H⃗_S(p)) < 0`. -/
structure IsEmbeddedSpacetimeTrappedSurface4 (g4 : Sym2Field4) (U : Set SpacetimePt4)
    (T_time : SpacetimePt4 → Fin 4 → ℝ) (S : Set SpacetimePt4) : Prop where
  subset_U : S ⊆ U
  isCompact_S : IsCompact S
  nonempty_S : S.Nonempty
  local_trapped_chart : ∀ p ∈ S,
    ∃ (σ : (Fin 2 → ℝ) → SpacetimePt4) (δ : ℝ),
      0 < δ ∧
      ContDiff ℝ 2 σ ∧
      σ 0 = p ∧
      (∀ u : Fin 2 → ℝ, (u 0) ^ 2 + (u 1) ^ 2 < δ ^ 2 → σ u ∈ S) ∧
      (Matrix.of fun A B : Fin 2 =>
        ∑ α : Fin 4, ∑ β : Fin 4,
          g4 p α β *
            fderiv ℝ (fun u => σ u α) 0 (Pi.single A 1) *
            fderiv ℝ (fun u => σ u β) 0 (Pi.single B 1)).PosDef ∧
      ∀ L : Fin 4 → ℝ,
        L ≠ 0 →
        dotProduct L ((g4 p).mulVec (T_time p)) < 0 →
        dotProduct L ((g4 p).mulVec L) = 0 →
        (∀ A : Fin 2,
          ∑ α : Fin 4, ∑ β : Fin 4,
            g4 p α β * L α * fderiv ℝ (fun u => σ u β) 0 (Pi.single A 1) = 0) →
        let γ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun A B : Fin 2 =>
          ∑ α : Fin 4, ∑ β : Fin 4,
            g4 p α β *
              fderiv ℝ (fun u => σ u α) 0 (Pi.single A 1) *
              fderiv ℝ (fun u => σ u β) 0 (Pi.single B 1);
        -(∑ A : Fin 2, ∑ B : Fin 2, γ⁻¹ A B *
            ∑ μ : Fin 4, ∑ ν : Fin 4, g4 p μ ν * L μ *
              (fderiv ℝ (fun v => fderiv ℝ (fun u => σ u ν) v (Pi.single B 1)) 0 (Pi.single A 1) +
                ∑ α : Fin 4, ∑ β : Fin 4,
                  christoffel4 g4 p ν α β *
                    fderiv ℝ (fun u => σ u α) 0 (Pi.single A 1) *
                    fderiv ℝ (fun u => σ u β) 0 (Pi.single B 1))) < 0

end TruthMines.LukMoschidisProblem22
end
