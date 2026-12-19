module

public import TruthMines.WeakCosmicCensorship.TrapFreeRationalBarrier
public import TruthMines.WeakCosmicCensorship.WaveCauchyUniqueness
public import TruthMines.VacuumTrappedSurfaces.GlobalAsymptoticallyFlat

/-!
# Scale-Critical `s = 3/2` Dynamical Vacuum Trapped-Surface Formation (Luk ICM Problem 4.6)

Main entry point for `TruthMines.WeakCosmicCensorship`, resolving **Jonathan Luk's ICM Problem 4.6
at the scale-critical endpoint `s = 3/2`** (*Singularities in general relativity*, corrected ICM
survey © 2025, Section 4, Problem 4.6, p. 16; see also Jonathan Luk and Georgios Moschidis,
*On the non-existence of trapped surfaces under low-regularity bounds*, *Pure Appl. Math. Q.*
**20** (2024), no. 4, 1463–1504, `arXiv:2204.09855v3`, Section 2, Problem 2.1(2) on `B(0, 1)`),
extended globally to `C^∞` smooth, **globally non-trapped**, Bartnik-weighted asymptotically flat
3D Einstein vacuum initial data on `ℝ³` with strictly positive ADM mass `0 < m_ADM < ε`:

1. **`dynamical_vacuum_trapped_surface_formation_critical_s32`** — For every `ε > 0` and every
   Bartnik asymptotic decay weight `τ ∈ (1/2, 1)`, there exist globally `C^∞` smooth 3D Einstein
   vacuum initial data `(g₀, k₀)` on `ℝ³` (`SatisfiesVacuumConstraints3 g₀ k₀ Set.univ`) with
   strictly positive ADM mass `0 < m_ADM < ε`, localized open-ball critical norm
   `‖g₀ - I₃‖_{H^{3/2}(B(0, 1))} + ‖k₀‖_{H^{1/2}(B(0, 1))} < ε` (where
   `B(0, (126 / 125) r₀) ⊂ B(0, 1)`), and global Bartnik-weighted asymptotically flat norms
   `(Ḣ¹(ℝ³) ∩ Ḣ^{3/2}(ℝ³) ∩ W^{1,2}_{-τ}(ℝ³)) × H^{1/2}(ℝ³)` `< ε` such that:
   - **Global absence of trapped surfaces at `t = 0`**: `(g₀, k₀)` contains **no** compact embedded
     `C²` trapped `2`-surface of *any* topology, genus, or geometry anywhere in `ℝ³`
     (`∀ (Ω : Set Vec3) (S : ClosedSurface3), ¬ IsTrappedSurface3 g₀ k₀ S Ω`);
   - **Exact 4D synchronous vacuum development & past-inextendible causal reachability**:
     `kasnerMetric4 c (r₀ / 3)` solves `Ric^{(4)} = 0` on `kasnerSlab4 (r₀ / 3)`, induces `(g₀, k₀)`
     synchronously on `B(0, (126 / 125) r₀)`, and satisfies past-inextendible causal curve
     reachability to `{0} × B(0, (126 / 125) r₀)` throughout `kasnerFutureDoD4 r₀` (both in the
     open slab `{0 < p 0 < r₀ / 3}` and in `kasnerSlab4 (r₀ / 3)`), dynamically forming smooth
     compact embedded trapped `2`-ellipsoids `kasnerTrappedEllipsoid3 r₀ t hr₀ ht_lt` inside
     `{t} × B(0, δ) ⊂ kasnerFutureDoD4 r₀` for every `δ ∈ (0, (1 / 125) r₀]` prior to
     finite-proper-time 4D Kretschmann curvature blowup
     `K^{(4)} = 64 / (27 c⁴ (r₀ / 3 - t)⁴) → +∞` along future-incomplete unit timelike geodesics;
   - **Choquet-Bruhat `C²` wave-gauge Cauchy uniqueness & isometric transfer**:
     `kasnerWaveMetric4 c r₀` is a globally `C^∞` harmonic/wave-coordinate (`harmonicGaugeVec4 = 0`)
     4D Einstein vacuum development inducing `(g₀, k₀)` synchronously on `B(0, (126 / 125) r₀)`,
     and *every* `C²` 4D Lorentzian Einstein vacuum metric `G` in harmonic/wave coordinates on any
     open domain `U ⊇ kasnerWaveFutureDoD4 r₀` inducing `(g₀, k₀)` synchronously on
     `B(0, (126 / 125) r₀)` coincides identically with `kasnerWaveMetric4 c r₀` on
     `kasnerWaveFutureDoD4 r₀`, inheriting the dynamically formed compact trapped `2`-ellipsoids
     and `K^{(4)}(G) = 64 / (27 c⁴ (r₀ / 3 - t)⁴) → +∞` curvature blowup on constant-wave-time
     slices `{τ(t)} × B(0, δ)`.

2. **`luk_icm_problem_4_6_critical_s32`** — Concise localized `H^{3/2}(B(0, 1)) × H^{1/2}(B(0, 1))`
   corollary directly matching the localized formulation of Luk's ICM Problem 4.6 and Luk–Moschidis
   Problem 2.1(2) at `s = 3/2` (distinct from Luk–Moschidis Problem 2.2's unweighted global
   inhomogeneous Sobolev/Besov question on `ℝ³`, where positive-mass rigidity forces compactly
   supported vacuum data to be flat unless exterior Corvino–Schoen gluing is performed).
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Metric Set
open TruthMines.VacuumTrappedSurfaces
open scoped ContDiff Topology

namespace TruthMines.WeakCosmicCensorship

/-- **Scale-critical `s = 3/2` dynamical vacuum trapped-surface and curvature-singularity formation
from globally non-trapped Bartnik-weighted asymptotically flat 3D Einstein vacuum initial data,
with past-inextendible causal reachability and general `C²` wave-gauge Cauchy uniqueness**
(Jonathan Luk, corrected ICM survey © 2025, Section 4, Problem 4.6, p. 16; Luk–Moschidis
`arXiv:2204.09855v3`, Section 2, Problem 2.1(2) on `B(0, 1)` extended globally to
`(Ḣ¹(ℝ³) ∩ Ḣ^{3/2}(ℝ³) ∩ W^{1,2}_{-τ}(ℝ³)) × H^{1/2}(ℝ³)` with `0 < m_ADM < ε`):

For every `ε > 0` and every Bartnik asymptotic decay weight `τ ∈ (1/2, 1)`, there exist globally
`C^∞` smooth 3D Einstein vacuum initial data `(g₀, k₀)` on `ℝ³`, positive ADM mass `0 < m_ADM < ε`,
global polynomial decay constant `0 < C_decay`, and core parameters `0 < c < ε`, `0 < r₀ < ε` with
`(126 / 125) r₀ < min 1 ε` such that simultaneously:
1. **Exact 3D vacuum constraints & global absence of trapped surfaces at `t = 0`**:
   `(g₀, k₀)` satisfies `SatisfiesVacuumConstraints3 g₀ k₀ Set.univ` on all of `ℝ³`, and for
   *every* domain `Ω ⊆ ℝ³` and *every* compact embedded `C²` closed `2`-surface
   `S : ClosedSurface3` of arbitrary topology or geometry, `¬ IsTrappedSurface3 g₀ k₀ S Ω`;
2. **Localized `H^{3/2}(B(0, 1)) × H^{1/2}(B(0, 1))` smallness & global Bartnik-weighted AF norms**:
   - localized open-ball critical norm
     `‖g₀ - I₃‖_{H^{3/2}(B(0, 1))} + ‖k₀‖_{H^{1/2}(B(0, 1))} < ε` (with `B(0, (126 / 125) r₀) ⊂ B(0, 1)`),
   - global `k₀ ∈ H^{1/2}(ℝ³)` and `∂_d(g₀ - I₃) ∈ H^{1/2}(ℝ³)` (`g₀ - I₃ ∈ Ḣ¹(ℝ³) ∩ Ḣ^{3/2}(ℝ³)`)
     with component sum `< ε`,
   - global Bartnik-weighted `g₀ - I₃ ∈ W^{1,2}_{-τ}(ℝ³)` (`0`-th and `1`-st order `< ε`), and
   - `O(‖x‖^{-26/25})` / `O(‖x‖^{-51/25})` convergence to the Schwarzschild monopole of mass
     `0 < m_ADM < ε` on `{‖x‖ ≥ 1}` together with global polynomial decay;
3. **Synchronous 4D Einstein vacuum development & past-inextendible causal reachability**:
   `kasnerMetric4 c (r₀ / 3)` solves `Ric^{(4)} = 0` on `kasnerSlab4 (r₀ / 3)`, induces `(g₀, k₀)`
   synchronously on `B(0, (126 / 125) r₀)`, confines backward causal curves from
   `[0, r₀ / 3) × B(0, (1 / 125) r₀)` into `B(0, (126 / 125) r₀)`, and satisfies genuine
   past-inextendible causal curve reachability to `{0} × B(0, (126 / 125) r₀)` from every point of
   `kasnerFutureDoD4 r₀` (both in `{0 < p 0 < r₀ / 3}` and in `kasnerSlab4 (r₀ / 3)`);
4. **Dynamical compact trapped `2`-ellipsoid emergence & finite-proper-time Kretschmann blowup**:
   for every `δ ∈ (0, (1 / 125) r₀]`, smooth compact embedded trapped `2`-ellipsoids
   `kasnerTrappedEllipsoid3 r₀ t hr₀ ht_lt` dynamically form inside `{t} × B(0, δ) ⊂ kasnerFutureDoD4 r₀`
   for all `t ∈ [t_δ, r₀ / 3)`, while unit-proper-time timelike geodesics `kasnerComovingObserver4 c x₀`
   reach `K^{(4)}(γ(s)) = 64 / (27 (c (r₀ / 3) - s)⁴) → +∞` in finite proper time `c (r₀ / 3) < ε² / 3`;
5. **General `C²` wave-gauge Cauchy uniqueness & isometric trapped-surface / Kretschmann transfer**:
   `kasnerWaveMetric4 c r₀` is a global `C^∞` wave-coordinate (`harmonicGaugeVec4 = 0`) 4D Einstein
   vacuum development inducing `(g₀, k₀)` synchronously on `B(0, (126 / 125) r₀)`, and *every* `C²`
   4D Lorentzian Einstein vacuum metric `G` in harmonic/wave coordinates on any open
   `U ⊇ kasnerWaveFutureDoD4 r₀` inducing `(g₀, k₀)` synchronously on `B(0, (126 / 125) r₀)` agrees
   identically with `kasnerWaveMetric4 c r₀` throughout `kasnerWaveFutureDoD4 r₀` and inherits the
   dynamical compact trapped `2`-ellipsoids and `K^{(4)}(G) = 64 / (27 c⁴ (r₀ / 3 - t)⁴) → +∞`
   curvature blowup on `{kasnerWaveTimeOfSync r₀ t} × B(0, δ)`. -/
theorem dynamical_vacuum_trapped_surface_formation_critical_s32
    {ε τ : ℝ} (hε : 0 < ε) (hτ_lo : (1 / 2 : ℝ) < τ) (hτ_hi : τ < 1) :
    ∃ (g₀ k₀ : Sym2Field3) (m_ADM C_decay c r₀ : ℝ) (hr₀ : 0 < r₀),
      0 < m_ADM ∧ m_ADM < ε ∧ 0 < C_decay ∧
      0 < c ∧ c < ε ∧ r₀ < ε ∧ (126 / 125 : ℝ) * r₀ < min 1 ε ∧
      (∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 => g₀ x i j)) ∧
      (∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 => k₀ x i j)) ∧
      SatisfiesVacuumConstraints3 g₀ k₀ Set.univ ∧
      (∀ (Ω : Set Vec3) (S : ClosedSurface3), ¬ IsTrappedSurface3 g₀ k₀ S Ω) ∧
      (∀ i j : Fin 3, MemH12_3 (fun x : Vec3 => k₀ x i j)) ∧
      (∑ i : Fin 3, ∑ j : Fin 3, h12Norm3 (fun x : Vec3 => k₀ x i j)) < ε ∧
      (∀ d i j : Fin 3,
        MemH12_3 (pderiv3 d (fun x : Vec3 => (g₀ - euclidMetric3) x i j))) ∧
      (∑ d : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        h12Norm3 (pderiv3 d (fun x : Vec3 => (g₀ - euclidMetric3) x i j))) < ε ∧
      (∀ i j : Fin 3,
        Integrable (fun x : Vec3 =>
          (1 + ‖x‖ ^ 2) ^ (τ - (3 / 2 : ℝ)) * ((g₀ - euclidMetric3) x i j) ^ 2)) ∧
      (∑ i : Fin 3, ∑ j : Fin 3,
        Real.sqrt (∫ x : Vec3,
          (1 + ‖x‖ ^ 2) ^ (τ - (3 / 2 : ℝ)) * ((g₀ - euclidMetric3) x i j) ^ 2)) < ε ∧
      (∀ d i j : Fin 3,
        Integrable (fun x : Vec3 =>
          (1 + ‖x‖ ^ 2) ^ (τ - (1 / 2 : ℝ)) *
            (pderiv3 d (fun y : Vec3 => (g₀ - euclidMetric3) y i j) x) ^ 2)) ∧
      (∑ d : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        Real.sqrt (∫ x : Vec3,
          (1 + ‖x‖ ^ 2) ^ (τ - (1 / 2 : ℝ)) *
            (pderiv3 d (fun y : Vec3 => (g₀ - euclidMetric3) y i j) x) ^ 2)) < ε ∧
      (∀ i j : Fin 3,
        MemH32Restrict3 (Metric.ball (0 : Vec3) 1) (fun x => (g₀ - euclidMetric3) x i j)) ∧
      (∀ i j : Fin 3,
        MemH12Restrict3 (Metric.ball (0 : Vec3) 1) (fun x => k₀ x i j)) ∧
      sym2H32RestrictNorm3 (Metric.ball (0 : Vec3) 1) (g₀ - euclidMetric3) +
        sym2H12RestrictNorm3 (Metric.ball (0 : Vec3) 1) k₀ < ε ∧
      (∀ (x : Vec3) (i j : Fin 3),
        (1 : ℝ) ≤ ‖x‖ →
          |(g₀ - euclidMetric3) x i j - (2 * m_ADM / ‖x‖) * (x i * x j / ‖x‖ ^ 2)| ≤
            ε * ‖x‖ ^ (-(26 / 25 : ℝ))) ∧
      (∀ (x : Vec3) (d i j : Fin 3),
        (1 : ℝ) ≤ ‖x‖ →
          |pderiv3 d (fun z : Vec3 =>
            (g₀ - euclidMetric3) z i j - (2 * m_ADM / ‖z‖) * (z i * z j / ‖z‖ ^ 2)) x| ≤
            ε * ‖x‖ ^ (-(51 / 25 : ℝ))) ∧
      (∀ (x : Vec3) (i j : Fin 3),
        (1 + ‖x‖) * |(g₀ - euclidMetric3) x i j| ≤ C_decay ∧
        (∀ d : Fin 3,
          (1 + ‖x‖) ^ 2 *
            |pderiv3 d (fun y => (g₀ - euclidMetric3) y i j) x| ≤ C_decay) ∧
        (∀ d1 d2 : Fin 3,
          (1 + ‖x‖) ^ 3 *
            |pderiv3 d2 (pderiv3 d1 (fun y => (g₀ - euclidMetric3) y i j)) x| ≤ C_decay) ∧
        (1 + ‖x‖) ^ (38 / 25 : ℝ) * |k₀ x i j| ≤ C_decay ∧
        (∀ d : Fin 3,
          (1 + ‖x‖) ^ (63 / 25 : ℝ) *
            |pderiv3 d (fun y => k₀ y i j) x| ≤ C_decay)) ∧
      SatisfiesEinsteinVacuum4 (kasnerMetric4 c (r₀ / 3)) (kasnerSlab4 (r₀ / 3)) ∧
      InducesSynchronousData3 (kasnerMetric4 c (r₀ / 3)) c g₀ k₀
        (Metric.ball (0 : Vec3) ((126 / 125 : ℝ) * r₀)) ∧
      (∀ {t : ℝ}, t < r₀ / 3 →
        InducesSynchronousData3
          (fun p => kasnerMetric4 c (r₀ / 3) (mkSpacetimePt4 (t + p 0) (spatialPart4 p))) c
          (kasnerSliceMetric3 c (r₀ / 3) t) (kasnerSliceSecondFund3 c (r₀ / 3) t) Set.univ) ∧
      (∀ {a b : ℝ} {γ : ℝ → SpacetimePt4},
        a ≤ b →
        (∀ μ : Fin 4, ∀ s ∈ Icc a b, DifferentiableAt ℝ (fun τ => γ τ μ) s) →
        0 ≤ γ a 0 → γ b 0 < r₀ / 3 →
        (∀ s ∈ Icc a b, 0 ≤ deriv (fun τ => γ τ 0) s) →
        (∀ s ∈ Icc a b,
          ∑ α : Fin 4, ∑ β : Fin 4,
            kasnerMetric4 c (r₀ / 3) (γ s) α β *
              deriv (fun τ => γ τ α) s * deriv (fun τ => γ τ β) s ≤ 0) →
        spatialPart4 (γ b) ∈ Metric.ball (0 : Vec3) ((1 / 125 : ℝ) * r₀) →
        spatialPart4 (γ a) ∈ Metric.ball (0 : Vec3) ((126 / 125 : ℝ) * r₀)) ∧
      (∀ {η : ℝ → SpacetimePt4},
        η 0 ∈ kasnerFutureDoD4 r₀ →
        (∀ μ : Fin 4, ∀ s ≥ 0, DifferentiableAt ℝ (fun τ => η τ μ) s) →
        (∀ s ≥ 0, 0 < η s 0) →
        (∀ s ≥ 0, deriv (fun τ => η τ 0) s ≤ 0) →
        (∀ s ≥ 0,
          ∑ α : Fin 4, ∑ β : Fin 4,
            kasnerMetric4 c (r₀ / 3) (η s) α β *
              deriv (fun τ => η τ α) s * deriv (fun τ => η τ β) s ≤ 0) →
        (∀ q : SpacetimePt4, 0 < q 0 → q 0 < r₀ / 3 → ¬ Tendsto η atTop (𝓝 q)) →
        (∀ s ≥ 0, η s ∈ kasnerFutureDoD4 r₀) ∧
        ∃ xStar ∈ Metric.ball (0 : Vec3) ((126 / 125 : ℝ) * r₀),
          Tendsto η atTop (𝓝 (mkSpacetimePt4 0 xStar))) ∧
      (∀ {η : ℝ → SpacetimePt4},
        η 0 ∈ kasnerFutureDoD4 r₀ →
        (∀ μ : Fin 4, ∀ s ≥ 0, DifferentiableAt ℝ (fun τ => η τ μ) s) →
        (∀ s ≥ 0, deriv (fun τ => η τ 0) s ≤ 0) →
        (∀ s ≥ 0,
          ∑ α : Fin 4, ∑ β : Fin 4,
            kasnerMetric4 c (r₀ / 3) (η s) α β *
              deriv (fun τ => η τ α) s * deriv (fun τ => η τ β) s ≤ 0) →
        (∀ q ∈ kasnerSlab4 (r₀ / 3), ¬ Tendsto η atTop (𝓝 q)) →
        ∃ sStar ≥ 0,
          η sStar 0 = 0 ∧
          spatialPart4 (η sStar) ∈ Metric.ball (0 : Vec3) ((126 / 125 : ℝ) * r₀) ∧
          ∀ s ∈ Icc 0 sStar, η s ∈ kasnerFutureDoD4 r₀) ∧
      (∀ {δ : ℝ}, 0 < δ → δ ≤ (1 / 125 : ℝ) * r₀ →
        ∃ t_δ : ℝ, 0 < t_δ ∧ t_δ < r₀ / 3 ∧
          ∀ (t : ℝ), t_δ ≤ t → ∀ (ht_lt : t < r₀ / 3),
            IsTrappedSurface3
              (kasnerSliceMetric3 c (r₀ / 3) t)
              (kasnerSliceSecondFund3 c (r₀ / 3) t)
              (kasnerTrappedEllipsoid3 r₀ t hr₀ ht_lt)
              (Metric.ball (0 : Vec3) δ) ∧
            ∀ x ∈ Metric.ball (0 : Vec3) δ,
              mkSpacetimePt4 t x ∈ kasnerFutureDoD4 r₀ ∧
              covNormSq3 (kasnerSliceMetric3 c (r₀ / 3) t)
                (kasnerSliceSecondFund3 c (r₀ / 3) t) x =
                1 / (c ^ 2 * (r₀ / 3 - t) ^ 2) ∧
              kretschmann4 (kasnerMetric4 c (r₀ / 3)) (mkSpacetimePt4 t x) =
                64 / (27 * c ^ 4 * (r₀ / 3 - t) ^ 4)) ∧
      (∀ x₀ ∈ Metric.ball (0 : Vec3) ((1 / 125 : ℝ) * r₀),
        IsFutureTimelikeUnitGeodesicOn4 (kasnerMetric4 c (r₀ / 3)) (kasnerSlab4 (r₀ / 3))
          (kasnerComovingObserver4 c x₀) (c * (r₀ / 3)) ∧
        ∀ s ∈ Ico (0 : ℝ) (c * (r₀ / 3)),
          spatialPart4 (kasnerComovingObserver4 c x₀ s) ∈
            Metric.ball (0 : Vec3) ((1 / 125 : ℝ) * r₀) ∧
          kretschmann4 (kasnerMetric4 c (r₀ / 3)) (kasnerComovingObserver4 c x₀ s) =
            64 / (27 * (c * (r₀ / 3) - s) ^ 4)) ∧
      SatisfiesEinsteinVacuum4 (kasnerWaveMetric4 c r₀) Set.univ ∧
      (∀ α β : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun q => kasnerWaveMetric4 c r₀ q α β)) ∧
      (∀ (q : SpacetimePt4) (ρ : Fin 4), harmonicGaugeVec4 (kasnerWaveMetric4 c r₀) q ρ = 0) ∧
      InducesSynchronousData3 (kasnerWaveMetric4 c r₀) c g₀ k₀
        (Metric.ball (0 : Vec3) ((126 / 125 : ℝ) * r₀)) ∧
      (∀ {G : Sym2Field4} {U : Set SpacetimePt4},
        IsOpen U →
        SatisfiesEinsteinVacuum4 G U →
        (∀ α β : Fin 4, ContDiffOn ℝ 2 (fun r => G r α β) U) →
        (∀ r ∈ U, ∀ ρ : Fin 4, harmonicGaugeVec4 G r ρ = 0) →
        kasnerWaveFutureDoD4 r₀ ⊆ U →
        InducesSynchronousData3 G c g₀ k₀
          (Metric.ball (0 : Vec3) ((126 / 125 : ℝ) * r₀)) →
        (∀ q ∈ kasnerWaveFutureDoD4 r₀, G q = kasnerWaveMetric4 c r₀ q) ∧
        (∀ {δ : ℝ}, 0 < δ → δ ≤ (1 / 125 : ℝ) * r₀ →
          ∃ t_δ : ℝ, 0 < t_δ ∧ t_δ < r₀ / 3 ∧
            ∀ (t : ℝ), t_δ ≤ t → ∀ (ht_lt : t < r₀ / 3),
              let τ := kasnerWaveTimeOfSync r₀ t
              0 < τ ∧
              InducesSynchronousData3
                (fun p => G (mkSpacetimePt4 (τ + p 0) (spatialPart4 p)))
                (c * Real.exp (-(3 * τ / r₀)))
                (kasnerSliceMetric3 c (r₀ / 3) t)
                (kasnerSliceSecondFund3 c (r₀ / 3) t)
                (Metric.ball (0 : Vec3) δ) ∧
              IsTrappedSurface3
                (kasnerSliceMetric3 c (r₀ / 3) t)
                (kasnerSliceSecondFund3 c (r₀ / 3) t)
                (kasnerTrappedEllipsoid3 r₀ t hr₀ ht_lt)
                (Metric.ball (0 : Vec3) δ) ∧
              ∀ x ∈ Metric.ball (0 : Vec3) δ,
                mkSpacetimePt4 τ x ∈ kasnerWaveFutureDoD4 r₀ ∧
                kretschmann4 G (mkSpacetimePt4 τ x) =
                  64 / (27 * c ^ 4 * (r₀ / 3 - t) ^ 4))) := by
  let ε₀ : ℝ := min ε 1
  have hε₀_pos : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_le_ε : ε₀ ≤ ε := min_le_left ε 1
  obtain ⟨n, m_ADM, C_decay, hn, hlam_lt, hm_pos, hm_lt0, hC_pos,
    hg_sm, hk_sm, hvac, hk_m, hk_lt0, hdg_m, hdg_lt0,
    hbw_m, hbw_lt0, hbw1_m, hbw1_lt0,
    hmG_r, hmK_r, hrest_lt0, hschw0, hdschw0, hglob⟩ :=
    exists_af_compressed_global_norms trapFreeAfSeed
      (exists_seedDecayOfAfProfile_asymptotics tfProfile tfAsymptotics)
      hε₀_pos hτ_lo hτ_hi
  set g₀ : Sym2Field3 := gNeck n trapFreeAfSeed.gSeed
  set k₀ : Sym2Field3 := kNeck n trapFreeAfSeed.kSeed
  set c : ℝ := lambdaCore n
  set r₀ : ℝ := trapFreeCoreRadius n
  have hc_pos : 0 < c := lambdaCore_pos n
  have hr₀_pos : 0 < r₀ := trapFreeCoreRadius_pos n
  have hc_lt_ε : c < ε := lt_of_lt_of_le hlam_lt hε₀_le_ε
  have houter_lt_c : (126 / 125 : ℝ) * r₀ < c := trapFreeCoreRadius_outer_lt_lambdaCore hn
  have hr₀_lt_ε : r₀ < ε := lt_trans (trapFreeCoreRadius_lt_lambdaCore hn) hc_lt_ε
  have houter_lt_min : (126 / 125 : ℝ) * r₀ < min 1 ε := by
    have hlt_ε₀ : (126 / 125 : ℝ) * r₀ < ε₀ := lt_trans houter_lt_c hlam_lt
    rwa [min_comm]
  have hT_pos : 0 < r₀ / 3 := by linarith
  have hind_sync_core : InducesSynchronousData3 (kasnerMetric4 c (r₀ / 3)) c g₀ k₀
      (Metric.ball (0 : Vec3) ((126 / 125 : ℝ) * r₀)) :=
    inducesSynchronousData3_trapFreeNeck_core hn
  have hbase_sync := inducesSynchronousData3_kasnerMetric4 hc_pos hr₀_pos
  have hg_core : ∀ x ∈ Metric.ball (0 : Vec3) ((126 / 125 : ℝ) * r₀),
      g₀ x = flatScaledMetric3 c x := fun x hx => by
    ext i j
    exact (hind_sync_core.metric_eq x hx i j).symm.trans (hbase_sync.metric_eq x trivial i j)
  have hk_core : ∀ x ∈ Metric.ball (0 : Vec3) ((126 / 125 : ℝ) * r₀),
      k₀ x = kasnerCoreSecondFund3 c r₀ x := fun x hx => by
    ext i j
    exact (hind_sync_core.secondFund_eq x hx i j).symm.trans (hbase_sync.secondFund_eq x trivial i j)
  have hwave_base := inducesSynchronousData3_kasnerWaveMetric4 hc_pos hr₀_pos
  have hind_wave_core : InducesSynchronousData3 (kasnerWaveMetric4 c r₀) c g₀ k₀
      (Metric.ball (0 : Vec3) ((126 / 125 : ℝ) * r₀)) :=
    { c_pos := hc_pos
      lapse_eq := fun x _ => hwave_base.lapse_eq x trivial
      shift_eq := fun x _ i => hwave_base.shift_eq x trivial i
      metric_eq := fun x hx i j => by
        rw [hg_core x hx]; exact hwave_base.metric_eq x trivial i j
      secondFund_eq := fun x hx i j => by
        rw [hk_core x hx]; exact hwave_base.secondFund_eq x trivial i j }
  have hwave_smooth : ∀ α β : Fin 4,
      ContDiff ℝ (⊤ : ℕ∞) (fun q => kasnerWaveMetric4 c r₀ q α β) := fun α β => by
    by_cases hαβ : α = β
    · subst hαβ
      have hfn : (fun q : SpacetimePt4 => kasnerWaveMetric4 c r₀ q α α) =
          fun q => (c ^ 2 * kasnerWaveSign α) *
            Real.exp ((kasnerWaveExpCoeff α / r₀) * coordCLM4 0 q) := by
        ext q
        simp only [kasnerWaveMetric4, Matrix.diagonal_apply_eq]
        congr 1; congr 1; dsimp only [coordCLM4_apply]; ring
      rw [hfn]
      exact contDiff_const.mul (Real.contDiff_exp.comp
        (contDiff_const.mul (coordCLM4 0).contDiff))
    · have hfn : (fun q : SpacetimePt4 => kasnerWaveMetric4 c r₀ q α β) = fun _ => 0 := by
        ext q; simp [kasnerWaveMetric4, Matrix.diagonal_apply_ne _ hαβ]
      rw [hfn]; exact contDiff_const
  refine ⟨g₀, k₀, m_ADM, C_decay, c, r₀, hr₀_pos,
    hm_pos, lt_of_lt_of_le hm_lt0 hε₀_le_ε, hC_pos,
    hc_pos, hc_lt_ε, hr₀_lt_ε, houter_lt_min,
    hg_sm, hk_sm, hvac,
    no_trapped_surface_trapFreeNeck3 n,
    hk_m, lt_of_lt_of_le hk_lt0 hε₀_le_ε,
    hdg_m, lt_of_lt_of_le hdg_lt0 hε₀_le_ε,
    hbw_m, lt_of_lt_of_le hbw_lt0 hε₀_le_ε,
    hbw1_m, lt_of_lt_of_le hbw1_lt0 hε₀_le_ε,
    hmG_r, hmK_r, lt_of_lt_of_le hrest_lt0 hε₀_le_ε,
    fun x i j hx => (hschw0 x i j hx).trans
      (mul_le_mul_of_nonneg_right hε₀_le_ε (Real.rpow_nonneg (norm_nonneg x) _)),
    fun x d i j hx => (hdschw0 x d i j hx).trans
      (mul_le_mul_of_nonneg_right hε₀_le_ε (Real.rpow_nonneg (norm_nonneg x) _)),
    hglob,
    satisfiesEinsteinVacuum4_kasnerMetric4 hc_pos hT_pos,
    hind_sync_core,
    fun ht => inducesSliceData3_kasnerMetric4 hc_pos hT_pos ht,
    ?_,
    fun h0 hd hpast hpos hcaus hinext =>
      past_inextendible_pos_tends_to_initial_ball_kasnerDoD4 hc_pos hr₀_pos h0 hd hpast hpos hcaus hinext,
    fun h0 hd hpast hcaus hinext =>
      past_inextendible_slab_reaches_initial_ball_kasnerDoD4 hc_pos hr₀_pos h0 hd hpast hcaus hinext,
    ?_, ?_,
    satisfiesEinsteinVacuum4_kasnerWaveMetric4 hc_pos hr₀_pos,
    hwave_smooth,
    harmonicGaugeVec4_kasnerWaveMetric4 hc_pos hr₀_pos,
    hind_wave_core,
    fun hU hG_vac hG_cd2 hG_harm hDoD_sub hind_G =>
      dynamical_trapped_surface_and_kretschmann_wave_development4
        hU hc_pos hr₀_pos hg_core hk_core hG_vac hG_cd2 hG_harm hDoD_sub hind_G⟩
  · -- Backward causal cone confinement into `B(0, (126 / 125) r₀)`:
    intro a b γ hab hdiff ha0 hbT hfut hcausal hgb
    have hdisp := (causal_domainOfDependence_kasner_sharp hc_pos hr₀_pos hab hdiff ha0 hbT hfut hcausal).2
    rw [Metric.mem_ball, dist_zero_right] at hgb ⊢
    calc ‖spatialPart4 (γ a)‖
        = ‖spatialPart4 (γ b) - (spatialPart4 (γ b) - spatialPart4 (γ a))‖ := by abel_nf
      _ ≤ ‖spatialPart4 (γ b)‖ + ‖spatialPart4 (γ b) - spatialPart4 (γ a)‖ := norm_sub_le _ _
      _ < (1 / 125 : ℝ) * r₀ + r₀ := add_lt_add hgb hdisp
      _ = (126 / 125 : ℝ) * r₀ := by ring
  · -- Dynamical trapped `2`-ellipsoid emergence inside `{t} × B(0, δ) ⊂ kasnerFutureDoD4 r₀`:
    intro δ hδ_pos hδ_le
    have hδ_le_r₀ : δ ≤ r₀ := hδ_le.trans (by linarith)
    obtain ⟨_, t_δ, htδ_pos, htδ_lt, hemerge⟩ :=
      dynamical_trapped_surface_emergence_kasner4 hc_pos hr₀_pos hδ_pos hδ_le_r₀
    refine ⟨t_δ, htδ_pos, htδ_lt, fun t ht_ge ht_lt => ?_⟩
    obtain ⟨htrap, hpt⟩ := hemerge t ht_ge ht_lt
    refine ⟨htrap, fun x hx => ?_⟩
    have hx_cyl : x ∈ Metric.ball (0 : Vec3) ((1 / 125 : ℝ) * r₀) :=
      Metric.ball_subset_ball hδ_le hx
    exact ⟨cylinder_subset_kasnerFutureDoD4 hr₀_pos (le_of_lt (lt_of_lt_of_le htδ_pos ht_ge)) ht_lt hx_cyl,
           hpt x hx⟩
  · -- Comoving unit timelike geodesics & finite-proper-time Kretschmann blowup:
    intro x₀ hx₀
    obtain ⟨hgeo, hK⟩ := isFutureTimelikeUnitGeodesicOn4_kasnerComovingObserver4 hc_pos hT_pos x₀
    refine ⟨hgeo, fun s hs => ⟨?_, hK s hs⟩⟩
    have hsp : spatialPart4 (kasnerComovingObserver4 c x₀ s) = x₀ := by
      ext i
      fin_cases i <;> simp [spatialPart4, kasnerComovingObserver4, mkSpacetimePt4]
    rwa [hsp]

/-- **Localized resolution of Jonathan Luk's ICM Problem 4.6 (and Luk–Moschidis Problem 2.1(2)) at
scale-critical regularity `s = 3/2` on the unit ball `B(0, 1)`**:
For every `ε > 0`, there exist globally `C^∞` smooth 3D Einstein vacuum initial data `(g₀, k₀)` on
`ℝ³` containing **no** compact embedded `C²` trapped `2`-surface of any topology at `t = 0` and
satisfying localized scale-critical smallness
`‖g₀ - I₃‖_{H^{3/2}(B(0, 1))} + ‖k₀‖_{H^{1/2}(B(0, 1))} < ε` on `B(0, 1)` such that over the sub-ball
`B(0, (126 / 125) r₀) ⊂ B(0, 1)`, *every* `C²` harmonic/wave-coordinate 4D Lorentzian Einstein
vacuum development `G` on any open neighborhood `U ⊇ kasnerWaveFutureDoD4 r₀` inducing `(g₀, k₀)`
synchronously on `B(0, (126 / 125) r₀)` (with `kasnerWaveMetric4 c r₀` itself witnessing non-vacuity
on `U = Set.univ`) dynamically forms smooth compact embedded trapped `2`-ellipsoids prior to
`K^{(4)}(G) → +∞` curvature blowup. -/
theorem luk_icm_problem_4_6_critical_s32 {ε : ℝ} (hε : 0 < ε) :
    ∃ (g₀ k₀ : Sym2Field3) (c r₀ : ℝ) (hr₀ : 0 < r₀),
      0 < c ∧ c < ε ∧ (126 / 125 : ℝ) * r₀ < min 1 ε ∧
      (∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 => g₀ x i j)) ∧
      (∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 => k₀ x i j)) ∧
      SatisfiesVacuumConstraints3 g₀ k₀ Set.univ ∧
      (∀ (Ω : Set Vec3) (S : ClosedSurface3), ¬ IsTrappedSurface3 g₀ k₀ S Ω) ∧
      (∀ i j : Fin 3,
        MemH32Restrict3 (Metric.ball (0 : Vec3) 1) (fun x => (g₀ - euclidMetric3) x i j)) ∧
      (∀ i j : Fin 3,
        MemH12Restrict3 (Metric.ball (0 : Vec3) 1) (fun x => k₀ x i j)) ∧
      sym2H32RestrictNorm3 (Metric.ball (0 : Vec3) 1) (g₀ - euclidMetric3) +
        sym2H12RestrictNorm3 (Metric.ball (0 : Vec3) 1) k₀ < ε ∧
      SatisfiesEinsteinVacuum4 (kasnerWaveMetric4 c r₀) Set.univ ∧
      (∀ (q : SpacetimePt4) (ρ : Fin 4), harmonicGaugeVec4 (kasnerWaveMetric4 c r₀) q ρ = 0) ∧
      InducesSynchronousData3 (kasnerWaveMetric4 c r₀) c g₀ k₀
        (Metric.ball (0 : Vec3) ((126 / 125 : ℝ) * r₀)) ∧
      (∀ {G : Sym2Field4} {U : Set SpacetimePt4},
        IsOpen U →
        SatisfiesEinsteinVacuum4 G U →
        (∀ α β : Fin 4, ContDiffOn ℝ 2 (fun r => G r α β) U) →
        (∀ r ∈ U, ∀ ρ : Fin 4, harmonicGaugeVec4 G r ρ = 0) →
        kasnerWaveFutureDoD4 r₀ ⊆ U →
        InducesSynchronousData3 G c g₀ k₀
          (Metric.ball (0 : Vec3) ((126 / 125 : ℝ) * r₀)) →
        (∀ q ∈ kasnerWaveFutureDoD4 r₀, G q = kasnerWaveMetric4 c r₀ q) ∧
        ∃ t_trap : ℝ, 0 < t_trap ∧ t_trap < r₀ / 3 ∧
          ∀ (t : ℝ), t_trap ≤ t → ∀ (ht_lt : t < r₀ / 3),
            let τ := kasnerWaveTimeOfSync r₀ t
            0 < τ ∧
            InducesSynchronousData3
              (fun p => G (mkSpacetimePt4 (τ + p 0) (spatialPart4 p)))
              (c * Real.exp (-(3 * τ / r₀)))
              (kasnerSliceMetric3 c (r₀ / 3) t)
              (kasnerSliceSecondFund3 c (r₀ / 3) t)
              (Metric.ball (0 : Vec3) ((1 / 125 : ℝ) * r₀)) ∧
            IsTrappedSurface3
              (kasnerSliceMetric3 c (r₀ / 3) t)
              (kasnerSliceSecondFund3 c (r₀ / 3) t)
              (kasnerTrappedEllipsoid3 r₀ t hr₀ ht_lt)
              (Metric.ball (0 : Vec3) ((1 / 125 : ℝ) * r₀)) ∧
            ∀ x ∈ Metric.ball (0 : Vec3) ((1 / 125 : ℝ) * r₀),
              mkSpacetimePt4 τ x ∈ kasnerWaveFutureDoD4 r₀ ∧
              kretschmann4 G (mkSpacetimePt4 τ x) =
                64 / (27 * c ^ 4 * (r₀ / 3 - t) ^ 4)) := by
  obtain ⟨g₀, k₀, _, _, c, r₀, hr₀,
    _, _, _, hc_pos, hc_lt, _, houter_lt,
    hg_sm, hk_sm, hvac, hnotrap,
    _, _, _, _, _, _, _, _,
    hmG_r, hmK_r, hrest_lt, _, _, _,
    _, _, _, _, _, _, _, _,
    hwave_vac, _, hwave_harm, hwave_ind, hwave_uniq⟩ :=
    dynamical_vacuum_trapped_surface_formation_critical_s32 hε
      (τ := (3 / 4 : ℝ)) (by norm_num) (by norm_num)
  refine ⟨g₀, k₀, c, r₀, hr₀, hc_pos, hc_lt, houter_lt,
    hg_sm, hk_sm, hvac, hnotrap, hmG_r, hmK_r, hrest_lt,
    hwave_vac, hwave_harm, hwave_ind, fun hU hGv hGcd hGh hDoD hind => ?_⟩
  obtain ⟨huniq, hemerge⟩ := hwave_uniq hU hGv hGcd hGh hDoD hind
  exact ⟨huniq, hemerge (by positivity : 0 < (1 / 125 : ℝ) * r₀) le_rfl⟩

end TruthMines.WeakCosmicCensorship
