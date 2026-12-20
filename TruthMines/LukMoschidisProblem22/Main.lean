module

public import TruthMines.LukMoschidisProblem22.CliffordNester
public import TruthMines.LukMoschidisProblem22.Defs
public import TruthMines.LukMoschidisProblem22.MinkowskiNonTrapping
public import TruthMines.LukMoschidisProblem22.FunctionSpaces
public import TruthMines.LukMoschidisProblem22.MinkowskiCauchyGraph
public import TruthMines.LukMoschidisProblem22.GlobalMinkowskiEmbedding

/-!
# Negative resolution of unweighted Luk–Moschidis Problem 2.2 via spacetime Nester–Witten rigidity

Main theorems establishing the unconditional negative resolution of **Problem 2.2** of Jonathan Luk
and Georgios Moschidis (*On the non-existence of trapped surfaces under low-regularity bounds*,
*Pure Appl. Math. Q.* **20** (2024), no. 4, 1463–1504, `arXiv:2204.09855v3`, Section 2, p. 4) in
the global inhomogeneous spaces `X = H^s(ℝ³) × H^{s-1}(ℝ³)` (`s ∈ (3/2, 2)`), in the scale-critical
inhomogeneous Besov replacement `X = B^{3/2}_{2,1}(ℝ³) × B^{1/2}_{2,1}(ℝ³)` at `s = 3/2` (both in
their Fourier/Littlewood–Paley formulations and in the literal Schwartz-completion formulation of
Section 3.5, Definition 3.8, p. 7 of `arXiv:2204.09855v3`), and for `C⁰₀` asymptotically flat data
at the Sobolev endpoint `H^{3/2}(ℝ³) × H^{1/2}(ℝ³)`:

1. **`spacetime_nester_witten_minkowski_rigidity_L2`**:
   Every `C³ × C²` 3D Einstein vacuum initial data set `(g₀, k₀)` on `ℝ³` with
   `g₀ - I₃ ∈ C⁰₀(ℝ³) ∩ L²(ℝ³)` and `∂g₀, k₀ ∈ L²(ℝ³) ∩ L³(ℝ³)`—requiring **no** maximal-slice
   assumption (`tr_{g₀} k₀ = 0`), **no** Bartnik `τ > 1/2` or Bartnik–Chruściel `o(r^{-3/2})`
   pointwise gradient/extrinsic-curvature decay assumption, and **no** norm-smallness assumption—
   embeds globally isometrically into flat 4D Minkowski spacetime `(ℝ^{1+3}, m)` via a global `C³`
   diffeomorphism `Φ : ℝ³ ≃ ℝ³` and spacelike `C³` graph `f : ℝ³ → ℝ` (`|∇f(y)|_e < 1` everywhere
   on `ℝ³`), and *every* coordinate-invariant `C³` 4D globally hyperbolic Einstein vacuum
   development `(U, g^{(4)}, τ, ι)` of `(g₀, k₀)` (`IsGloballyHyperbolicVacuumDevelopment4`,
   imposing no product-slab, bounded coordinate-speed, or harmonic/wave-coordinate assumption) is
   Riemann-flat (`Rm^{(4)}(g^{(4)}) ≡ 0`), embeds globally injectively as an isometric open subset
   `Ψ : (U, g^{(4)}) ↪ (ℝ^{1+3}, m)` (`IsTimeOrientedIsometricEmbedding4`) extending `ι` and
   mapping `{τ ≥ 0}` into `J^+_M(Σ_f)`, and contains *zero* embedded compact `C²` spacelike
   future-trapped `2`-surfaces of any genus/topology or spacetime tilt.
2. **`luk_moschidis_problem_2_2_negative_af_H32`**:
   At the Sobolev endpoint `H^{3/2}(ℝ³) × H^{1/2}(ℝ³)` (`MemH32_3` / `MemH12_3`), every `C³ × C²`
   `C⁰₀`-asymptotically flat 3D Einstein vacuum initial data set `(g₀, k₀)` embeds globally
   isometrically as a spacelike graph `Σ_f` in `(ℝ^{1+3}, m)`, and every coordinate-invariant
   `IsGloballyHyperbolicVacuumDevelopment4` is Riemann-flat, embeds globally injectively as an
   isometric open subset of `(ℝ^{1+3}, m)` mapping `{τ ≥ 0}` into `J^+_M(Σ_f)`, and contains no
   embedded compact spacelike future-trapped `2`-surface.
3. **`luk_moschidis_problem_2_2_negative_besov_s32` &
   `luk_moschidis_problem_2_2_negative_schwartzCompletion_besov_s32`**:
   Unconditional negative resolution of Luk–Moschidis Problem 2.2 at the scale-critical endpoint
   `s = 3/2` in `B^{3/2}_{2,1}(ℝ³) × B^{1/2}_{2,1}(ℝ³)` (and its literal Schwartz-completion
   formulation `MemSym2SchwartzCompletionB21_3`): `Σ_f` is uniformly spacelike
   (`sup_{ℝ³} |∇f|_e ≤ θ < 1`, eq. (3.2) of `arXiv:2204.09855v3`) and forms a global Cauchy
   hypersurface of geodesically complete `(ℝ^{1+3}, m)` (so `(ℝ^{1+3}, m)` is the maximal globally
   hyperbolic development, and its future domain is `J^+_M(Σ_f)`), and *every* coordinate-invariant
   `IsGloballyHyperbolicVacuumDevelopment4` embeds globally injectively as an isometric open subset
   of `(ℝ^{1+3}, m)` (mapping `{τ ≥ 0}` into `J^+_M(Σ_f)`) and contains *no* embedded compact
   spacelike future-trapped `2`-surface.
4. **`luk_moschidis_problem_2_2_negative_Hs` &
   `luk_moschidis_problem_2_2_negative_schwartzCompletion_Hs`**:
   Unconditional negative resolution of Luk–Moschidis Problem 2.2 across the entire inhomogeneous
   Sobolev range `H^s(ℝ³) × H^{s-1}(ℝ³)`, `s ∈ (3/2, 2)` (and its literal Schwartz-completion
   formulation `MemSym2SchwartzCompletionB22_3`), with full global Cauchy-graph MGHD identification
   into geodesically complete `(ℝ^{1+3}, m)` and non-existence of compact trapped `2`-surfaces.

**Scope boundary**: These theorems resolve Problem 2.2 in the global inhomogeneous `L²`-based
Sobolev and Besov spaces specified in Definition 3.8 of `arXiv:2204.09855v3` (where `g₀ - I₃ ∈ L²`
forces `E_ADM = 0` and triggers borderline spacetime Nester–Witten rigidity). Weighted
asymptotically flat formulations allowing `m_ADM > 0` (`g₀ - I₃ ∉ L²(ℝ³)`, as permitted in
Problem 2.1 of `arXiv:2204.09855v3`) and Jonathan Luk's localized unit-ball formulation on
`B(0, 1)` (ICM survey Problem 4.6) remain genuinely open and are not claimed here.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Matrix Set
open scoped ContDiff ENNReal Real Topology

namespace TruthMines.LukMoschidisProblem22

open TruthMines.VacuumTrappedSurfaces

/-- **Borderline-`L²` Spacetime Nester–Witten Minkowski Rigidity & Non-Trapping Theorem**:
For *every* `C³ × C²` 3D Einstein vacuum initial data set `(g₀, k₀)` on `ℝ³` satisfying
`g₀ - I₃ ∈ C⁰₀(ℝ³) ∩ L²(ℝ³)` and `∂g₀, k₀ ∈ L²(ℝ³) ∩ L³(ℝ³)` (with no maximal-slice, Bartnik
`τ > 1/2`, Bartnik–Chruściel `o(r^{-3/2})` pointwise decay, or smallness assumption):
1. `(g₀, k₀)` embeds globally isometrically into flat 4D Minkowski spacetime `(ℝ^{1+3}, m)` via a
   global `C³` diffeomorphism `Φ : ℝ³ ≃ ℝ³` and a spacelike `C³` graph `f : ℝ³ → ℝ`
   (`|∇f(y)|_e < 1` everywhere on `ℝ³`); and
2. Every coordinate-invariant `C³` 4D globally hyperbolic Einstein vacuum development
   `(U, g^{(4)}, τ, ι)` of `(g₀, k₀)` (`IsGloballyHyperbolicVacuumDevelopment4`) is Riemann-flat
   (`Rm^{(4)}(g^{(4)}) ≡ 0` on `U`), embeds globally injectively as an isometric open subset
   `Ψ : (U, g^{(4)}) ↪ (ℝ^{1+3}, m)` (`IsTimeOrientedIsometricEmbedding4`) extending
   `Ψ(ι(x)) = (f(Φ(x)), Φ(x))` and mapping `{p ∈ U | 0 ≤ τ(p)}` into
   `J^+_M(Σ_f) = {q ∈ ℝ^{1+3} | f(q_sp) ≤ q⁰}`, and contains *no* embedded compact `C²` spacelike
   future-trapped `2`-surface `S`. -/
theorem spacetime_nester_witten_minkowski_rigidity_L2
    (g0 k0 : Sym2Field3)
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => k0 x i j))
    (hvac : SatisfiesVacuumConstraints3 g0 k0 Set.univ)
    (hh_c0 : ∀ i j : Fin 3,
      Tendsto (fun x : Vec3 => g0 x i j - euclidMetric3 x i j) (cocompact Vec3) (nhds 0))
    (hh_L2 : ∀ i j : Fin 3,
      MemLp (fun x : Vec3 => g0 x i j - euclidMetric3 x i j) 2 (volume : Measure Vec3))
    (hdh_L2 : ∀ a i j : Fin 3,
      MemLp (pderiv3 a (fun x => g0 x i j)) 2 (volume : Measure Vec3))
    (hdh_L3 : ∀ a i j : Fin 3,
      MemLp (pderiv3 a (fun x => g0 x i j)) 3 (volume : Measure Vec3))
    (hk_L2 : ∀ i j : Fin 3, MemLp (fun x : Vec3 => k0 x i j) 2 (volume : Measure Vec3))
    (hk_L3 : ∀ i j : Fin 3, MemLp (fun x : Vec3 => k0 x i j) 3 (volume : Measure Vec3)) :
    ∃ (Φ : Vec3 ≃ Vec3) (f : Vec3 → ℝ) (nM : Vec3 → Fin 4 → ℝ),
      ContDiff ℝ 3 Φ ∧
      ContDiff ℝ 3 Φ.symm ∧
      ContDiff ℝ 3 f ∧
      (∀ y : Vec3, Real.sqrt (∑ i : Fin 3, (pderiv3 i f y) ^ 2) < 1) ∧
      InducesCauchyData4 minkowskiMetric4 Set.univ
        (fun _ => ![1, 0, 0, 0])
        (fun x => mkSpacetimePt4 (f (Φ x)) (Φ x))
        nM g0 k0 ∧
      ∀ (U : Set SpacetimePt4) (g4 : Sym2Field4) (τ : SpacetimePt4 → ℝ)
        (ι : Vec3 → SpacetimePt4) (n0 : Vec3 → Fin 4 → ℝ),
        IsGloballyHyperbolicVacuumDevelopment4 g0 k0 U g4 τ ι n0 →
          (∀ p ∈ U, ∀ ρ σ α β : Fin 4, riemann4 g4 p ρ σ α β = 0) ∧
          (∃ Ψ : SpacetimePt4 → SpacetimePt4,
            IsTimeOrientedIsometricEmbedding4 g4 U
              (fun p μ => -∑ ν : Fin 4, (g4 p)⁻¹ μ ν * pderivE4 ν τ p)
              minkowskiMetric4 Set.univ (fun _ => ![1, 0, 0, 0]) Ψ ∧
            (∀ x : Vec3, Ψ (ι x) = mkSpacetimePt4 (f (Φ x)) (Φ x)) ∧
            (∀ p ∈ U, 0 ≤ τ p → f (spatialPart4 (Ψ p)) ≤ Ψ p 0)) ∧
          (∀ S : Set SpacetimePt4,
            ¬ IsEmbeddedSpacetimeTrappedSurface4 g4 U
                (fun p μ => -∑ ν : Fin 4, (g4 p)⁻¹ μ ν * pderivE4 ν τ p) S) := by
  obtain ⟨Φ, f, nM, hΦ_cd, hΦ_symm_cd, hf_cd, hf_lt1, hindM⟩ :=
    poincare_graph_embedding_L2 hg_smooth hk_smooth hvac hh_c0 hh_L2 hdh_L2 hdh_L3 hk_L2 hk_L3
  refine ⟨Φ, f, nM, hΦ_cd, hΦ_symm_cd, hf_cd, hf_lt1, hindM, fun U g4 τ ι n0 hdev => ?_⟩
  obtain ⟨hR0, ⟨Ψ, hiso, hΨ_slice, _, hJplus⟩, hnotrap⟩ :=
    globallyHyperbolicVacuum_minkowskiGraph_rigidity_and_nonTrapping
      hg_smooth hk_smooth hvac hf_cd hf_lt1 hindM hdev
  exact ⟨hR0, ⟨Ψ, hiso, hΨ_slice, hJplus⟩, hnotrap⟩

/-- **Sobolev Endpoint `H^{3/2}(ℝ³) × H^{1/2}(ℝ³)` Rigidity & Non-Trapping for `C⁰₀` Asymptotically
Flat Vacuum Initial Data**:
Reusing `MemH32_3` and `MemH12_3` directly from `TruthMines.VacuumTrappedSurfaces`, every `C³ × C²`
3D Einstein vacuum initial data set `(g₀, k₀)` on `ℝ³` with `g₀ - I₃ ∈ C⁰₀(ℝ³)` and
`(g₀ - I₃, k₀) ∈ H^{3/2}(ℝ³) × H^{1/2}(ℝ³)` embeds globally isometrically as a spacelike graph `Σ_f`
in `(ℝ^{1+3}, m)`, and every coordinate-invariant `IsGloballyHyperbolicVacuumDevelopment4` of
`(g₀, k₀)` is Riemann-flat, embeds globally injectively as an isometric open subset of `(ℝ^{1+3}, m)`
mapping `{τ ≥ 0}` into `J^+_M(Σ_f)`, and contains *no* embedded compact `C²` spacelike
future-trapped `2`-surface `S`. -/
theorem luk_moschidis_problem_2_2_negative_af_H32
    (g0 k0 : Sym2Field3)
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => k0 x i j))
    (hvac : SatisfiesVacuumConstraints3 g0 k0 Set.univ)
    (hh_c0 : ∀ i j : Fin 3,
      Tendsto (fun x : Vec3 => g0 x i j - euclidMetric3 x i j) (cocompact Vec3) (nhds 0))
    (hg_H32 : ∀ i j : Fin 3, MemH32_3 (fun x : Vec3 => g0 x i j - euclidMetric3 x i j))
    (hk_H12 : ∀ i j : Fin 3, MemH12_3 (fun x : Vec3 => k0 x i j)) :
    ∃ (Φ : Vec3 ≃ Vec3) (f : Vec3 → ℝ) (nM : Vec3 → Fin 4 → ℝ),
      ContDiff ℝ 3 Φ ∧
      ContDiff ℝ 3 Φ.symm ∧
      ContDiff ℝ 3 f ∧
      (∀ y : Vec3, Real.sqrt (∑ i : Fin 3, (pderiv3 i f y) ^ 2) < 1) ∧
      InducesCauchyData4 minkowskiMetric4 Set.univ
        (fun _ => ![1, 0, 0, 0])
        (fun x => mkSpacetimePt4 (f (Φ x)) (Φ x))
        nM g0 k0 ∧
      ∀ (U : Set SpacetimePt4) (g4 : Sym2Field4) (τ : SpacetimePt4 → ℝ)
        (ι : Vec3 → SpacetimePt4) (n0 : Vec3 → Fin 4 → ℝ),
        IsGloballyHyperbolicVacuumDevelopment4 g0 k0 U g4 τ ι n0 →
          (∀ p ∈ U, ∀ ρ σ α β : Fin 4, riemann4 g4 p ρ σ α β = 0) ∧
          (∃ Ψ : SpacetimePt4 → SpacetimePt4,
            IsTimeOrientedIsometricEmbedding4 g4 U
              (fun p μ => -∑ ν : Fin 4, (g4 p)⁻¹ μ ν * pderivE4 ν τ p)
              minkowskiMetric4 Set.univ (fun _ => ![1, 0, 0, 0]) Ψ ∧
            (∀ x : Vec3, Ψ (ι x) = mkSpacetimePt4 (f (Φ x)) (Φ x)) ∧
            (∀ p ∈ U, 0 ≤ τ p → f (spatialPart4 (Ψ p)) ≤ Ψ p 0)) ∧
          (∀ S : Set SpacetimePt4,
            ¬ IsEmbeddedSpacetimeTrappedSurface4 g4 U
                (fun p μ => -∑ ν : Fin 4, (g4 p)⁻¹ μ ν * pderivE4 ν τ p) S) := by
  have hpderiv_sub : ∀ (a i j : Fin 3),
      pderiv3 a (fun x => g0 x i j - euclidMetric3 x i j) = pderiv3 a (fun x => g0 x i j) := by
    intro a i j
    ext x
    let gij : Vec3 → ℝ := fun y => g0 y i j
    let cij : ℝ := euclidMetric3 0 i j
    have h1 : HasFDerivAt gij (fderiv ℝ gij x) x :=
      ((hg_smooth i j).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiable
        one_ne_zero x |>.hasFDerivAt
    exact congrArg (fun L : Vec3 →L[ℝ] ℝ => L (basisVec3 a)) ((h1.sub_const cij).fderiv)
  have hdh_H12 : ∀ a i j : Fin 3, MemH12_3 (pderiv3 a (fun x => g0 x i j)) := by
    intro a i j
    rw [← hpderiv_sub a i j]
    exact memH12_3_pderiv3_of_memH32_3
      (((hg_smooth i j).sub contDiff_const).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3))
      (hg_H32 i j) a
  exact spacetime_nester_witten_minkowski_rigidity_L2 g0 k0 hg_smooth hk_smooth hvac hh_c0
    (fun i j => (hg_H32 i j).1)
    (fun a i j => (hdh_H12 a i j).1)
    (fun a i j => memLp_three_of_memH12_3 (hdh_H12 a i j))
    (fun i j => (hk_H12 i j).1)
    (fun i j => memLp_three_of_memH12_3 (hk_H12 i j))

/-- **Negative Resolution of Luk–Moschidis Problem 2.2 at `s = 3/2` in `B^{3/2}_{2,1} × B^{1/2}_{2,1}`**:
For every radial smooth Littlewood–Paley cutoff `η` satisfying Definition 3.8 of `arXiv:2204.09855v3`
(witnessed by `isLittlewoodPaleyCutoff3_standard`) and every `C³ × C²` 3D Einstein vacuum initial
data set `(g₀, k₀)` on `ℝ³` with `(g₀ - I₃, k₀) ∈ B^{3/2}_{2,1}(ℝ³) × B^{1/2}_{2,1}(ℝ³)` (of
arbitrary norm, ruling out any sequence `‖(g_i - e, k_i)‖ ≤ 2^{-i}` with a trapped surface in its
maximal globally hyperbolic future development):
1. `(g₀, k₀)` embeds globally isometrically as a uniformly spacelike Cauchy graph
   `Σ_f = {(f(Φ x), Φ x)}` (`0 ≤ θ < 1`, `|∇f(y)|_e ≤ θ`, matching eq. (3.2) of `arXiv:2204.09855v3`)
   in geodesically complete flat 4D Minkowski spacetime `(ℝ^{1+3}, m)`
   (`IsGeodesicallyComplete4 minkowskiMetric4 Set.univ`), where `Σ_f` is a global Cauchy
   hypersurface (`IsCauchyHypersurface4`) and full `(ℝ^{1+3}, m)` with `τ_M(p) = p⁰ - f(p_sp)` is a
   global `IsGloballyHyperbolicVacuumDevelopment4` of `(g₀, k₀)`; and
2. *Every* coordinate-invariant `IsGloballyHyperbolicVacuumDevelopment4 g0 k0 U g4 τ ι n0` is
   Riemann-flat (`Rm^{(4)}(g^{(4)}) ≡ 0`), embeds **globally injectively** as an isometric open
   subset of `(ℝ^{1+3}, m)` via `Ψ : U → ℝ^{1+3}` (`IsTimeOrientedIsometricEmbedding4`) extending
   `Ψ(ι(x)) = (f(Φ(x)), Φ(x))` and mapping the future domain `{p ∈ U | 0 ≤ τ(p)}` into
   `J^+_M(Σ_f) = {q ∈ ℝ^{1+3} | f(q_sp) ≤ q⁰}`, and contains *no* embedded compact `C²` spacelike
   future-trapped `2`-surface `S`. -/
theorem luk_moschidis_problem_2_2_negative_besov_s32
    {η : Vec3 → ℝ} (hη : IsLittlewoodPaleyCutoff3 η)
    (g0 k0 : Sym2Field3)
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => k0 x i j))
    (hvac : SatisfiesVacuumConstraints3 g0 k0 Set.univ)
    (hg_B : MemSym2BesovB21_3 η (3 / 2) (fun x => g0 x - euclidMetric3 x))
    (hk_B : MemSym2BesovB21_3 η (1 / 2) k0) :
    ∃ (Φ : Vec3 ≃ Vec3) (f : Vec3 → ℝ) (θ : ℝ) (nM : Vec3 → Fin 4 → ℝ),
      0 ≤ θ ∧ θ < 1 ∧
      ContDiff ℝ 3 Φ ∧
      ContDiff ℝ 3 Φ.symm ∧
      ContDiff ℝ 3 f ∧
      (∀ y : Vec3, Real.sqrt (∑ i : Fin 3, (pderiv3 i f y) ^ 2) ≤ θ) ∧
      InducesCauchyData4 minkowskiMetric4 Set.univ
        (fun _ => ![1, 0, 0, 0])
        (fun x => mkSpacetimePt4 (f (Φ x)) (Φ x))
        nM g0 k0 ∧
      IsCauchyHypersurface4 minkowskiMetric4 Set.univ
        (fun _ => ![1, 0, 0, 0])
        (Set.range fun x => mkSpacetimePt4 (f (Φ x)) (Φ x)) ∧
      IsGeodesicallyComplete4 minkowskiMetric4 Set.univ ∧
      IsGloballyHyperbolicVacuumDevelopment4 g0 k0 Set.univ minkowskiMetric4
        (fun p => p 0 - f (spatialPart4 p))
        (fun x => mkSpacetimePt4 (f (Φ x)) (Φ x))
        nM ∧
      ∀ (U : Set SpacetimePt4) (g4 : Sym2Field4) (τ : SpacetimePt4 → ℝ)
        (ι : Vec3 → SpacetimePt4) (n0 : Vec3 → Fin 4 → ℝ),
        IsGloballyHyperbolicVacuumDevelopment4 g0 k0 U g4 τ ι n0 →
          (∀ p ∈ U, ∀ ρ σ α β : Fin 4, riemann4 g4 p ρ σ α β = 0) ∧
          (∃ Ψ : SpacetimePt4 → SpacetimePt4,
            IsTimeOrientedIsometricEmbedding4 g4 U
              (fun p μ => -∑ ν : Fin 4, (g4 p)⁻¹ μ ν * pderivE4 ν τ p)
              minkowskiMetric4 Set.univ (fun _ => ![1, 0, 0, 0]) Ψ ∧
            (∀ x : Vec3, Ψ (ι x) = mkSpacetimePt4 (f (Φ x)) (Φ x)) ∧
            (∀ p ∈ U, 0 ≤ τ p → f (spatialPart4 (Ψ p)) ≤ Ψ p 0)) ∧
          (∀ S : Set SpacetimePt4,
            ¬ IsEmbeddedSpacetimeTrappedSurface4 g4 U
                (fun p μ => -∑ ν : Fin 4, (g4 p)⁻¹ μ ν * pderivE4 ν τ p) S) := by
  obtain ⟨Φ, f, θ, nM, hθ_nn, hθ_lt1, hΦ_cd, hΦ_symm_cd, hf_cd, hf_le_θ,
      hindM, hcauchy, hgeod, hgh⟩ :=
    poincare_cauchy_graph_besov_s32 hη g0 k0 hg_smooth hk_smooth hvac hg_B hk_B
  have hf_lt1 : ∀ y : Vec3, Real.sqrt (∑ i : Fin 3, (pderiv3 i f y) ^ 2) < 1 :=
    fun y => lt_of_le_of_lt (hf_le_θ y) hθ_lt1
  refine ⟨Φ, f, θ, nM, hθ_nn, hθ_lt1, hΦ_cd, hΦ_symm_cd, hf_cd, hf_le_θ,
    hindM, hcauchy, hgeod, hgh, fun U g4 τ ι n0 hdev => ?_⟩
  obtain ⟨hR0, ⟨Ψ, hiso, hΨ_slice, _, hJplus⟩, hnotrap⟩ :=
    globallyHyperbolicVacuum_minkowskiGraph_rigidity_and_nonTrapping
      hg_smooth hk_smooth hvac hf_cd hf_lt1 hindM hdev
  exact ⟨hR0, ⟨Ψ, hiso, hΨ_slice, hJplus⟩, hnotrap⟩

/-- **Negative Resolution of Luk–Moschidis Problem 2.2 in `H^s(ℝ³) × H^{s-1}(ℝ³)` (`s ∈ (3/2, 2)`)**:
For every `s ∈ (3/2, 2)` and every `C³ × C²` 3D Einstein vacuum initial data set `(g₀, k₀)` on `ℝ³`
with `(g₀ - I₃, k₀) ∈ H^s(ℝ³) × H^{s-1}(ℝ³)` (of arbitrary norm):
1. `(g₀, k₀)` embeds globally isometrically as a uniformly spacelike Cauchy graph
   `Σ_f = {(f(Φ x), Φ x)}` (`0 ≤ θ < 1`, `|∇f(y)|_e ≤ θ`) in geodesically complete flat 4D
   Minkowski spacetime `(ℝ^{1+3}, m)`, where `Σ_f` is a global Cauchy hypersurface and `(ℝ^{1+3}, m)`
   is a global `IsGloballyHyperbolicVacuumDevelopment4` of `(g₀, k₀)`; and
2. *Every* coordinate-invariant `IsGloballyHyperbolicVacuumDevelopment4 g0 k0 U g4 τ ι n0` is
   Riemann-flat, embeds globally injectively as an isometric open subset of `(ℝ^{1+3}, m)` via
   `Ψ : U → ℝ^{1+3}` (`IsTimeOrientedIsometricEmbedding4`) extending `Ψ(ι(x)) = (f(Φ(x)), Φ(x))`
   and mapping `{p ∈ U | 0 ≤ τ(p)}` into `J^+_M(Σ_f) = {q ∈ ℝ^{1+3} | f(q_sp) ≤ q⁰}`, and contains
   *no* embedded compact `C²` spacelike future-trapped `2`-surface `S`. -/
theorem luk_moschidis_problem_2_2_negative_Hs
    {s : ℝ} (hs : s ∈ Ioo (3 / 2 : ℝ) 2)
    (g0 k0 : Sym2Field3)
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => k0 x i j))
    (hvac : SatisfiesVacuumConstraints3 g0 k0 Set.univ)
    (hg_Hs : MemSym2Hs_3 s (fun x => g0 x - euclidMetric3 x))
    (hk_Hs : MemSym2Hs_3 (s - 1) k0) :
    ∃ (Φ : Vec3 ≃ Vec3) (f : Vec3 → ℝ) (θ : ℝ) (nM : Vec3 → Fin 4 → ℝ),
      0 ≤ θ ∧ θ < 1 ∧
      ContDiff ℝ 3 Φ ∧
      ContDiff ℝ 3 Φ.symm ∧
      ContDiff ℝ 3 f ∧
      (∀ y : Vec3, Real.sqrt (∑ i : Fin 3, (pderiv3 i f y) ^ 2) ≤ θ) ∧
      InducesCauchyData4 minkowskiMetric4 Set.univ
        (fun _ => ![1, 0, 0, 0])
        (fun x => mkSpacetimePt4 (f (Φ x)) (Φ x))
        nM g0 k0 ∧
      IsCauchyHypersurface4 minkowskiMetric4 Set.univ
        (fun _ => ![1, 0, 0, 0])
        (Set.range fun x => mkSpacetimePt4 (f (Φ x)) (Φ x)) ∧
      IsGeodesicallyComplete4 minkowskiMetric4 Set.univ ∧
      IsGloballyHyperbolicVacuumDevelopment4 g0 k0 Set.univ minkowskiMetric4
        (fun p => p 0 - f (spatialPart4 p))
        (fun x => mkSpacetimePt4 (f (Φ x)) (Φ x))
        nM ∧
      ∀ (U : Set SpacetimePt4) (g4 : Sym2Field4) (τ : SpacetimePt4 → ℝ)
        (ι : Vec3 → SpacetimePt4) (n0 : Vec3 → Fin 4 → ℝ),
        IsGloballyHyperbolicVacuumDevelopment4 g0 k0 U g4 τ ι n0 →
          (∀ p ∈ U, ∀ ρ σ α β : Fin 4, riemann4 g4 p ρ σ α β = 0) ∧
          (∃ Ψ : SpacetimePt4 → SpacetimePt4,
            IsTimeOrientedIsometricEmbedding4 g4 U
              (fun p μ => -∑ ν : Fin 4, (g4 p)⁻¹ μ ν * pderivE4 ν τ p)
              minkowskiMetric4 Set.univ (fun _ => ![1, 0, 0, 0]) Ψ ∧
            (∀ x : Vec3, Ψ (ι x) = mkSpacetimePt4 (f (Φ x)) (Φ x)) ∧
            (∀ p ∈ U, 0 ≤ τ p → f (spatialPart4 (Ψ p)) ≤ Ψ p 0)) ∧
          (∀ S : Set SpacetimePt4,
            ¬ IsEmbeddedSpacetimeTrappedSurface4 g4 U
                (fun p μ => -∑ ν : Fin 4, (g4 p)⁻¹ μ ν * pderivE4 ν τ p) S) :=
  luk_moschidis_problem_2_2_negative_besov_s32 isLittlewoodPaleyCutoff3_standard
    g0 k0 hg_smooth hk_smooth hvac
    (memSym2BesovB21_3_of_memSym2Hs_3 isLittlewoodPaleyCutoff3_standard (by norm_num) hs.1 hg_Hs)
    (memSym2BesovB21_3_of_memSym2Hs_3 isLittlewoodPaleyCutoff3_standard (by norm_num)
      (by linarith [hs.1]) hk_Hs)

/-- **Literal Definition 3.8(1) Schwartz-Completion Formulation of `luk_moschidis_problem_2_2_negative_besov_s32`**:
Negative resolution of Luk–Moschidis Problem 2.2 at `s = 3/2` when `B^{3/2}_{2,1}(ℝ³)` and
`B^{1/2}_{2,1}(ℝ³)` are defined verbatim as completions of the Schwartz class `𝓢(ℝ³)` under the
inhomogeneous Littlewood–Paley Besov norms (`arXiv:2204.09855v3`, Definition 3.8(1)–(2), p. 7). -/
theorem luk_moschidis_problem_2_2_negative_schwartzCompletion_besov_s32
    {η : Vec3 → ℝ} (hη : IsLittlewoodPaleyCutoff3 η)
    (g0 k0 : Sym2Field3)
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => k0 x i j))
    (hvac : SatisfiesVacuumConstraints3 g0 k0 Set.univ)
    (hg_S : MemSym2SchwartzCompletionB21_3 η (3 / 2) (fun x => g0 x - euclidMetric3 x))
    (hk_S : MemSym2SchwartzCompletionB21_3 η (1 / 2) k0) :
    ∃ (Φ : Vec3 ≃ Vec3) (f : Vec3 → ℝ) (θ : ℝ) (nM : Vec3 → Fin 4 → ℝ),
      0 ≤ θ ∧ θ < 1 ∧
      ContDiff ℝ 3 Φ ∧
      ContDiff ℝ 3 Φ.symm ∧
      ContDiff ℝ 3 f ∧
      (∀ y : Vec3, Real.sqrt (∑ i : Fin 3, (pderiv3 i f y) ^ 2) ≤ θ) ∧
      InducesCauchyData4 minkowskiMetric4 Set.univ
        (fun _ => ![1, 0, 0, 0])
        (fun x => mkSpacetimePt4 (f (Φ x)) (Φ x))
        nM g0 k0 ∧
      IsCauchyHypersurface4 minkowskiMetric4 Set.univ
        (fun _ => ![1, 0, 0, 0])
        (Set.range fun x => mkSpacetimePt4 (f (Φ x)) (Φ x)) ∧
      IsGeodesicallyComplete4 minkowskiMetric4 Set.univ ∧
      IsGloballyHyperbolicVacuumDevelopment4 g0 k0 Set.univ minkowskiMetric4
        (fun p => p 0 - f (spatialPart4 p))
        (fun x => mkSpacetimePt4 (f (Φ x)) (Φ x))
        nM ∧
      ∀ (U : Set SpacetimePt4) (g4 : Sym2Field4) (τ : SpacetimePt4 → ℝ)
        (ι : Vec3 → SpacetimePt4) (n0 : Vec3 → Fin 4 → ℝ),
        IsGloballyHyperbolicVacuumDevelopment4 g0 k0 U g4 τ ι n0 →
          (∀ p ∈ U, ∀ ρ σ α β : Fin 4, riemann4 g4 p ρ σ α β = 0) ∧
          (∃ Ψ : SpacetimePt4 → SpacetimePt4,
            IsTimeOrientedIsometricEmbedding4 g4 U
              (fun p μ => -∑ ν : Fin 4, (g4 p)⁻¹ μ ν * pderivE4 ν τ p)
              minkowskiMetric4 Set.univ (fun _ => ![1, 0, 0, 0]) Ψ ∧
            (∀ x : Vec3, Ψ (ι x) = mkSpacetimePt4 (f (Φ x)) (Φ x)) ∧
            (∀ p ∈ U, 0 ≤ τ p → f (spatialPart4 (Ψ p)) ≤ Ψ p 0)) ∧
          (∀ S : Set SpacetimePt4,
            ¬ IsEmbeddedSpacetimeTrappedSurface4 g4 U
                (fun p μ => -∑ ν : Fin 4, (g4 p)⁻¹ μ ν * pderivE4 ν τ p) S) :=
  luk_moschidis_problem_2_2_negative_besov_s32 hη g0 k0 hg_smooth hk_smooth hvac
    (memSym2BesovB21_3_of_memSym2SchwartzCompletionB21_3 hη (by norm_num) hg_S)
    (memSym2BesovB21_3_of_memSym2SchwartzCompletionB21_3 hη (by norm_num) hk_S)

/-- **Literal Definition 3.8(1) Schwartz-Completion Formulation of `luk_moschidis_problem_2_2_negative_Hs`**:
Negative resolution of Luk–Moschidis Problem 2.2 for `s ∈ (3/2, 2)` when `H^s(ℝ³) := B^s_{2,2}(ℝ³)`
and `H^{s-1}(ℝ³) := B^{s-1}_{2,2}(ℝ³)` are defined verbatim as completions of `𝓢(ℝ³)` under the
inhomogeneous Littlewood–Paley `B^s_{2,2}` norms (`arXiv:2204.09855v3`, Definition 3.8(1)–(2), p. 7). -/
theorem luk_moschidis_problem_2_2_negative_schwartzCompletion_Hs
    {η : Vec3 → ℝ} (hη : IsLittlewoodPaleyCutoff3 η)
    {s : ℝ} (hs : s ∈ Ioo (3 / 2 : ℝ) 2)
    (g0 k0 : Sym2Field3)
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => k0 x i j))
    (hvac : SatisfiesVacuumConstraints3 g0 k0 Set.univ)
    (hg_S : MemSym2SchwartzCompletionB22_3 η s (fun x => g0 x - euclidMetric3 x))
    (hk_S : MemSym2SchwartzCompletionB22_3 η (s - 1) k0) :
    ∃ (Φ : Vec3 ≃ Vec3) (f : Vec3 → ℝ) (θ : ℝ) (nM : Vec3 → Fin 4 → ℝ),
      0 ≤ θ ∧ θ < 1 ∧
      ContDiff ℝ 3 Φ ∧
      ContDiff ℝ 3 Φ.symm ∧
      ContDiff ℝ 3 f ∧
      (∀ y : Vec3, Real.sqrt (∑ i : Fin 3, (pderiv3 i f y) ^ 2) ≤ θ) ∧
      InducesCauchyData4 minkowskiMetric4 Set.univ
        (fun _ => ![1, 0, 0, 0])
        (fun x => mkSpacetimePt4 (f (Φ x)) (Φ x))
        nM g0 k0 ∧
      IsCauchyHypersurface4 minkowskiMetric4 Set.univ
        (fun _ => ![1, 0, 0, 0])
        (Set.range fun x => mkSpacetimePt4 (f (Φ x)) (Φ x)) ∧
      IsGeodesicallyComplete4 minkowskiMetric4 Set.univ ∧
      IsGloballyHyperbolicVacuumDevelopment4 g0 k0 Set.univ minkowskiMetric4
        (fun p => p 0 - f (spatialPart4 p))
        (fun x => mkSpacetimePt4 (f (Φ x)) (Φ x))
        nM ∧
      ∀ (U : Set SpacetimePt4) (g4 : Sym2Field4) (τ : SpacetimePt4 → ℝ)
        (ι : Vec3 → SpacetimePt4) (n0 : Vec3 → Fin 4 → ℝ),
        IsGloballyHyperbolicVacuumDevelopment4 g0 k0 U g4 τ ι n0 →
          (∀ p ∈ U, ∀ ρ σ α β : Fin 4, riemann4 g4 p ρ σ α β = 0) ∧
          (∃ Ψ : SpacetimePt4 → SpacetimePt4,
            IsTimeOrientedIsometricEmbedding4 g4 U
              (fun p μ => -∑ ν : Fin 4, (g4 p)⁻¹ μ ν * pderivE4 ν τ p)
              minkowskiMetric4 Set.univ (fun _ => ![1, 0, 0, 0]) Ψ ∧
            (∀ x : Vec3, Ψ (ι x) = mkSpacetimePt4 (f (Φ x)) (Φ x)) ∧
            (∀ p ∈ U, 0 ≤ τ p → f (spatialPart4 (Ψ p)) ≤ Ψ p 0)) ∧
          (∀ S : Set SpacetimePt4,
            ¬ IsEmbeddedSpacetimeTrappedSurface4 g4 U
                (fun p μ => -∑ ν : Fin 4, (g4 p)⁻¹ μ ν * pderivE4 ν τ p) S) :=
  luk_moschidis_problem_2_2_negative_Hs hs g0 k0 hg_smooth hk_smooth hvac
    (memSym2Hs_3_of_memSym2SchwartzCompletionB22_3 hη (by linarith [hs.1]) hg_S)
    (memSym2Hs_3_of_memSym2SchwartzCompletionB22_3 hη (by linarith [hs.1]) hk_S)

end TruthMines.LukMoschidisProblem22
end
