module

public import TruthMines.LukMoschidisProblem22.CliffordNester
public import TruthMines.LukMoschidisProblem22.Defs

/-!
# Negative resolution of unweighted Luk–Moschidis Problem 2.2 via spacetime Nester–Witten rigidity

Main target theorem statements for the negative resolution of **Problem 2.2** of Jonathan Luk and
Georgios Moschidis (*On the non-existence of trapped surfaces under low-regularity bounds*,
*Pure Appl. Math. Q.* **20** (2024), no. 4, 1463–1504, `arXiv:2204.09855v3`, Section 2, p. 4) in
the global inhomogeneous spaces `X = H^s(ℝ³) × H^{s-1}(ℝ³)` (`s ∈ (3/2, 2)`) and the scale-critical
inhomogeneous Besov replacement `X = B^{3/2}_{2,1}(ℝ³) × B^{1/2}_{2,1}(ℝ³)` at `s = 3/2` (as
defined in Section 3.5, Definition 3.8, p. 7 of `arXiv:2204.09855v3`), via a borderline-`L²`
spacetime Nester–Witten spinor rigidity and Bel–Robinson flatness theorem:

1. **`spacetime_nester_witten_minkowski_rigidity_L2`**:
   Every smooth (`C³ × C²`) 3D Einstein vacuum initial data set `(g₀, k₀)` on `ℝ³` with
   `g₀ - I₃ ∈ C⁰₀(ℝ³) ∩ L²(ℝ³)` and `∂g₀, k₀ ∈ L²(ℝ³) ∩ L³(ℝ³)`—requiring **no** maximal-slice
   assumption (`tr_{g₀} k₀ = 0`), **no** Bartnik `τ > 1/2` pointwise decay assumption, and **no**
   norm-smallness assumption—embeds globally isometrically as a spacelike graph `Σ_f` over all of
   `ℝ³` in flat 4D Minkowski spacetime `(ℝ^{1+3}, m)`, and *every* `C³` Cauchy-slab Einstein vacuum
   development `(I, g^{(4)})` of `(g₀, k₀)` (arbitrary lapse and shift, no harmonic/wave-coordinate
   assumption) is Riemann-flat (`Rm^{(4)}(g^{(4)}) = 0`) and contains *zero* embedded compact
   spacelike future-trapped `2`-surfaces of any topology or spacetime tilt.
2. **`luk_moschidis_problem_2_2_negative_Hs`**:
   Unconditional negative resolution of Luk–Moschidis Problem 2.2 in inhomogeneous
   `H^s(ℝ³) × H^{s-1}(ℝ³)` across the entire range `s ∈ (3/2, 2)` (with uniform spacelikeness
   `sup_{ℝ³} |∇f|_e ≤ θ < 1` and an explicit global `I = ℝ` Minkowski Cauchy-slab development
   witness).
3. **`luk_moschidis_problem_2_2_negative_besov_s32`**:
   Unconditional negative resolution of Luk–Moschidis Problem 2.2 at the scale-critical endpoint
   `s = 3/2` in the inhomogeneous Littlewood–Paley Besov space
   `B^{3/2}_{2,1}(ℝ³) × B^{1/2}_{2,1}(ℝ³)` of Definition 3.8.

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
`τ > 1/2`, or smallness assumption):
1. `(g₀, k₀)` embeds globally isometrically into flat 4D Minkowski spacetime `(ℝ^{1+3}, m)` via a
   global `C³` diffeomorphism `Φ : ℝ³ ≃ ℝ³` and a spacelike `C³` graph `f : ℝ³ → ℝ`
   (`|∇f(y)|_e < 1` everywhere on `ℝ³`); and
2. Every `C³` Cauchy-slab 4D Einstein vacuum development `(I, g^{(4)})` of `(g₀, k₀)` is
   Riemann-flat (`Rm^{(4)}(g^{(4)}) ≡ 0`) and contains *no* embedded compact `C²` spacelike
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
    (∃ (Φ : Vec3 ≃ Vec3) (f : Vec3 → ℝ) (nM : Vec3 → Fin 4 → ℝ),
      ContDiff ℝ 3 Φ ∧
      ContDiff ℝ 3 Φ.symm ∧
      ContDiff ℝ 3 f ∧
      (∀ y : Vec3, Real.sqrt (∑ i : Fin 3, (pderiv3 i f y) ^ 2) < 1) ∧
      InducesCauchyData4 minkowskiMetric4 Set.univ
        (fun _ => ![1, 0, 0, 0])
        (fun x => mkSpacetimePt4 (f (Φ x)) (Φ x))
        nM g0 k0) ∧
    (∀ (I : Set ℝ) (g4 : Sym2Field4) (n0 : Vec3 → Fin 4 → ℝ),
      IsCauchySlabVacuumDevelopment4 g0 k0 I g4 n0 →
        (∀ p : SpacetimePt4, p 0 ∈ I → ∀ ρ σ α β : Fin 4, riemann4 g4 p ρ σ α β = 0) ∧
        (∀ S : Set SpacetimePt4,
          ¬ IsEmbeddedSpacetimeTrappedSurface4 g4 {p : SpacetimePt4 | p 0 ∈ I}
              (fun p μ => -(g4 p)⁻¹ μ 0) S)) := by
  sorry

/-- **Negative Resolution of Luk–Moschidis Problem 2.2 in `H^s(ℝ³) × H^{s-1}(ℝ³)` (`s ∈ (3/2, 2)`)**:
For every `s ∈ (3/2, 2)` and every `C^∞` 3D Einstein vacuum initial data set `(g₀, k₀)` on `ℝ³` with
`(g₀ - I₃, k₀) ∈ H^s(ℝ³) × H^{s-1}(ℝ³)` (of arbitrary norm, and in particular ruling out any
sequence `‖(g_i - e, k_i)‖_{H^s(ℝ³) × H^{s-1}(ℝ³)} ≤ 2^{-i}` with a trapped surface in its
development, `arXiv:2204.09855v3`, Section 2, Problem 2.2, p. 4):
1. `(g₀, k₀)` embeds globally isometrically as a uniformly spacelike Cauchy graph `Σ_f`
   (`sup_{y ∈ ℝ³} |∇f(y)|_e ≤ θ < 1`, matching equation (3.2) of `arXiv:2204.09855v3`) in flat 4D
   Minkowski spacetime `(ℝ^{1+3}, m)`, and admits a global `I = ℝ` Cauchy-slab vacuum development
   witness `(g4_mink, n0_mink)`; and
2. *Every* `C³` Cauchy-slab 4D Einstein vacuum development `(I, g^{(4)})` of `(g₀, k₀)` is
   Riemann-flat (`Rm^{(4)}(g^{(4)}) ≡ 0`) and contains *no* embedded compact `C²` spacelike
   future-trapped `2`-surface `S`. -/
theorem luk_moschidis_problem_2_2_negative_Hs
    {s : ℝ} (hs : s ∈ Ioo (3 / 2 : ℝ) 2)
    (g0 k0 : Sym2Field3)
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => k0 x i j))
    (hvac : SatisfiesVacuumConstraints3 g0 k0 Set.univ)
    (hg_Hs : MemSym2Hs_3 s (fun x => g0 x - euclidMetric3 x))
    (hk_Hs : MemSym2Hs_3 (s - 1) k0) :
    (∃ (Φ : Vec3 ≃ Vec3) (f : Vec3 → ℝ) (θ : ℝ) (nM : Vec3 → Fin 4 → ℝ),
      0 ≤ θ ∧ θ < 1 ∧
      ContDiff ℝ 3 Φ ∧
      ContDiff ℝ 3 Φ.symm ∧
      ContDiff ℝ 3 f ∧
      (∀ y : Vec3, Real.sqrt (∑ i : Fin 3, (pderiv3 i f y) ^ 2) ≤ θ) ∧
      InducesCauchyData4 minkowskiMetric4 Set.univ
        (fun _ => ![1, 0, 0, 0])
        (fun x => mkSpacetimePt4 (f (Φ x)) (Φ x))
        nM g0 k0) ∧
    (∃ (g4_mink : Sym2Field4) (n0_mink : Vec3 → Fin 4 → ℝ),
      IsCauchySlabVacuumDevelopment4 g0 k0 Set.univ g4_mink n0_mink) ∧
    (∀ (I : Set ℝ) (g4 : Sym2Field4) (n0 : Vec3 → Fin 4 → ℝ),
      IsCauchySlabVacuumDevelopment4 g0 k0 I g4 n0 →
        (∀ p : SpacetimePt4, p 0 ∈ I → ∀ ρ σ α β : Fin 4, riemann4 g4 p ρ σ α β = 0) ∧
        (∀ S : Set SpacetimePt4,
          ¬ IsEmbeddedSpacetimeTrappedSurface4 g4 {p : SpacetimePt4 | p 0 ∈ I}
              (fun p μ => -(g4 p)⁻¹ μ 0) S)) := by
  sorry

/-- **Negative Resolution of Luk–Moschidis Problem 2.2 at `s = 3/2` in `B^{3/2}_{2,1} × B^{1/2}_{2,1}`**:
For every radial smooth Littlewood–Paley cutoff `η` satisfying Definition 3.8 of `arXiv:2204.09855v3`
(witnessed by `isLittlewoodPaleyCutoff3_standard`) and every `C^∞` 3D Einstein vacuum initial data
set `(g₀, k₀)` on `ℝ³` with `(g₀ - I₃, k₀) ∈ B^{3/2}_{2,1}(ℝ³) × B^{1/2}_{2,1}(ℝ³)`:
1. `(g₀, k₀)` embeds globally isometrically as a uniformly spacelike Cauchy graph `Σ_f`
   (`sup_{y ∈ ℝ³} |∇f(y)|_e ≤ θ < 1`) in flat 4D Minkowski spacetime `(ℝ^{1+3}, m)`, and admits a
   global `I = ℝ` Cauchy-slab vacuum development witness `(g4_mink, n0_mink)`; and
2. *Every* `C³` Cauchy-slab 4D Einstein vacuum development `(I, g^{(4)})` of `(g₀, k₀)` is
   Riemann-flat (`Rm^{(4)}(g^{(4)}) ≡ 0`) and contains *no* embedded compact `C²` spacelike
   future-trapped `2`-surface `S`. -/
theorem luk_moschidis_problem_2_2_negative_besov_s32
    {η : Vec3 → ℝ} (hη : IsLittlewoodPaleyCutoff3 η)
    (g0 k0 : Sym2Field3)
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => k0 x i j))
    (hvac : SatisfiesVacuumConstraints3 g0 k0 Set.univ)
    (hg_B : MemSym2BesovB21_3 η (3 / 2) (fun x => g0 x - euclidMetric3 x))
    (hk_B : MemSym2BesovB21_3 η (1 / 2) k0) :
    (∃ (Φ : Vec3 ≃ Vec3) (f : Vec3 → ℝ) (θ : ℝ) (nM : Vec3 → Fin 4 → ℝ),
      0 ≤ θ ∧ θ < 1 ∧
      ContDiff ℝ 3 Φ ∧
      ContDiff ℝ 3 Φ.symm ∧
      ContDiff ℝ 3 f ∧
      (∀ y : Vec3, Real.sqrt (∑ i : Fin 3, (pderiv3 i f y) ^ 2) ≤ θ) ∧
      InducesCauchyData4 minkowskiMetric4 Set.univ
        (fun _ => ![1, 0, 0, 0])
        (fun x => mkSpacetimePt4 (f (Φ x)) (Φ x))
        nM g0 k0) ∧
    (∃ (g4_mink : Sym2Field4) (n0_mink : Vec3 → Fin 4 → ℝ),
      IsCauchySlabVacuumDevelopment4 g0 k0 Set.univ g4_mink n0_mink) ∧
    (∀ (I : Set ℝ) (g4 : Sym2Field4) (n0 : Vec3 → Fin 4 → ℝ),
      IsCauchySlabVacuumDevelopment4 g0 k0 I g4 n0 →
        (∀ p : SpacetimePt4, p 0 ∈ I → ∀ ρ σ α β : Fin 4, riemann4 g4 p ρ σ α β = 0) ∧
        (∀ S : Set SpacetimePt4,
          ¬ IsEmbeddedSpacetimeTrappedSurface4 g4 {p : SpacetimePt4 | p 0 ∈ I}
              (fun p μ => -(g4 p)⁻¹ μ 0) S)) := by
  sorry

end TruthMines.LukMoschidisProblem22
end
