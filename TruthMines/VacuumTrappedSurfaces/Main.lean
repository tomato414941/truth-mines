module

public import TruthMines.VacuumTrappedSurfaces.GlobalAsymptoticallyFlat

/-!
# Trapped 2-spheres in globally asymptotically flat 3D Einstein vacuum initial data at critical `H^{3/2} × H^{1/2}` regularity

Main entry point for `TruthMines.VacuumTrappedSurfaces`, establishing unconditional negative
answers to both the local open-ball and global asymptotically flat `ℝ³` formulations of the
critical `H^{3/2} × H^{1/2}` trapped-surface questions of Jonathan Luk and Georgios Moschidis
(*On the non-existence of trapped surfaces under low-regularity bounds*, *Pure Appl. Math. Q.*
**20** (2024), no. 4, 1463–1504, `arXiv:2204.09855v3`, Section 1, p. 2 and Section 2, Problems
2.1(2)–2.2, pp. 3–4):

> "In view of Propositions 1.3 and 1.4, it is perhaps of interest to understand whether the
> constraint equations in vacuum together with a smallness assumption of `(g, k) ∈ H^{3/2} × H^{1/2}`
> would be sufficient to rule out trapped surfaces in the absence of symmetry."

## Main Results

1. **`exists_smooth_vacuum_trapped_surface_small_H32_H12`** (local `B(0, 1)` open-domain
   restriction formulation):
   For every `ε > 0`, there exist globally `C^∞` smooth 3D Einstein vacuum initial data `(g, k)` on
   all of `ℝ³` (`SatisfiesVacuumConstraints3 g k Set.univ`) and a radius `0 < r < 1` such that the
   smooth connected round `2`-sphere `roundSphere3 r hr` (`{x ∈ ℝ³ | ‖x‖ = r} ⊂ B(0, 1)`) is trapped
   in `(B(0, 1), g, k)` while
   `‖g - I₃‖_{H^{3/2}(B(0, 1))} + ‖k‖_{H^{1/2}(B(0, 1))} < ε`.

2. **`exists_asymptotically_flat_vacuum_trapped_surface_global_H32_H12`** (global `ℝ³`
   asymptotically flat vacuum counterpart to Proposition 1.2 and Problems 2.1(2)–2.2 at the
   scale-critical threshold `s = 3/2`):
   For every `ε > 0` and every Bartnik asymptotic decay weight `τ ∈ (1/2, 1)`, there exist globally
   `C^∞` smooth 3D Einstein vacuum initial data `(g, k)` on all of `ℝ³`, a trapped round `2`-sphere
   `roundSphere3 r hr` (`0 < r < 1`) inside `B(0, 1)`, a strictly positive Schwarzschild ADM mass
   `0 < m_ADM < ε`, and a global decay constant `C_decay > 0` such that simultaneously:
   - **Global unweighted extrinsic curvature in `H^{1/2}(ℝ³)`**:
     `k ∈ H^{1/2}(ℝ³)` with `∑_{i,j} ‖k_{ij}‖_{H^{1/2}(ℝ³)} < ε`;
   - **Global homogeneous metric perturbation in `Ḣ¹(ℝ³) ∩ Ḣ^{3/2}(ℝ³)`**:
     `∂_d(g - I₃) ∈ H^{1/2}(ℝ³)` for every `d, i, j ∈ {0, 1, 2}` with
     `∑_{d,i,j} ‖∂_d(g - I₃)_{ij}‖_{H^{1/2}(ℝ³)} < ε`;
   - **Global Bartnik-weighted metric perturbation in `L²_{-τ}(ℝ³)` (`g - I₃ ∈ H^{3/2}_{-τ}(ℝ³)`)**:
     `∑_{i,j} (∫_{ℝ³} (1 + ‖x‖²)^{τ - 3/2} ((g - I₃)(x)_{ij})² dx)^{1/2} < ε`;
   - **Local open-ball restriction smallness**:
     `‖g - I₃‖_{H^{3/2}(B(0, 1))} + ‖k‖_{H^{1/2}(B(0, 1))} < ε`;
   - **Schwarzschild ADM mass exterior asymptotics and global polynomial decay**:
     `|(g(x) - I₃)_{ij} - (2 m_ADM / ‖x‖)(x_i x_j / ‖x‖²)| ≤ ε ‖x‖^{-26/25}` on `{‖x‖ ≥ 1}`,
     together with `(1 + ‖x‖)^{1 + m} |∂^m(g - I₃)(x)| ≤ C_decay` (`m ≤ 2`) and
     `(1 + ‖x‖)^{38/25 + m} |∂^m k(x)| ≤ C_decay` (`m ≤ 1`) across all of `ℝ³`.

## Physical Sharpness of Homogeneous + Bartnik-Weighted `H^{3/2}_{-τ}(ℝ³)` vs. Unweighted `L²(ℝ³)`

For any non-flat asymptotically flat 3D Einstein vacuum initial data set, the Schoen–Yau / Witten
Positive Mass Rigidity Theorem forces `m_ADM > 0` whenever `(g, k)` is non-Minkowskian (in
particular whenever a trapped surface exists). Because the leading Schwarzschild monopole tail
`(2 m_ADM / ‖x‖)(x_i x_j / ‖x‖²)` decays at exact rate `O(‖x‖^{-1})` and
`∫_{\|x\| ≥ 1} ‖x‖^{-2} dx = +∞` on `ℝ³`, **no** non-flat asymptotically Schwarzschild 3D vacuum
metric can satisfy unweighted `g - I₃ ∈ L²(ℝ³)` (and hence unweighted inhomogeneous
`g - I₃ ∈ H^{3/2}(ℝ³)`). By contrast, `∂(g - I₃) = O(‖x‖^{-2}) ∈ L²(ℝ³)` and
`(1 + ‖x‖²)^{(τ - 3/2)/2} (g - I₃) = O(‖x‖^{τ - 5/2}) ∈ L²(ℝ³)` for every Bartnik weight
`τ ∈ (1/2, 1)`, while `k = O(‖x‖^{-38/25}) ∈ H¹(ℝ³) ↪ H^{1/2}(ℝ³)` is genuinely in unweighted
`H^{1/2}(ℝ³)`. Thus `g - I₃ ∈ Ḣ¹(ℝ³) ∩ Ḣ^{3/2}(ℝ³) ∩ L²_{-τ}(ℝ³)` (`H^{3/2}_{-τ}(ℝ³)`) paired
with unweighted `k ∈ H^{1/2}(ℝ³)` is the exact maximal global function space compatible with
`m_ADM > 0` on `ℝ³`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Set
open scoped ContDiff

namespace TruthMines.VacuumTrappedSurfaces

/-- **Unconditional negative resolution of the Luk–Moschidis 3D Einstein vacuum
`H^{3/2}(B(0, 1)) × H^{1/2}(B(0, 1))` trapped-surface question** (`arXiv:2204.09855v3`, Section 1,
p. 2): for every `ε > 0`, there exist globally `C^∞` smooth 3D Einstein vacuum initial data
`(g, k)` satisfying the exact vacuum constraint equations on all of `ℝ³` and a radius `0 < r < 1`
such that the explicit `C^∞` smooth connected round `2`-sphere `roundSphere3 r hr`
(`{x ∈ ℝ³ | ‖x‖ = r} ⊂ B(0, 1)`) is trapped in `(B(0, 1), g, k)` while
`‖g - e‖_{H^{3/2}(B(0, 1))} + ‖k‖_{H^{1/2}(B(0, 1))} < ε`. -/
theorem exists_smooth_vacuum_trapped_surface_small_H32_H12 {ε : ℝ} (hε : 0 < ε) :
    ∃ (g k : Sym2Field3) (r : ℝ) (hr : 0 < r),
      r < 1 ∧
      (∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 => g x i j)) ∧
      (∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 => k x i j)) ∧
      SatisfiesVacuumConstraints3 g k Set.univ ∧
      IsTrappedSurface3 g k (roundSphere3 r hr) (Metric.ball (0 : Vec3) 1) ∧
      (∀ i j : Fin 3,
        MemH32Restrict3 (Metric.ball (0 : Vec3) 1) (fun x => (g - euclidMetric3) x i j)) ∧
      (∀ i j : Fin 3,
        MemH12Restrict3 (Metric.ball (0 : Vec3) 1) (fun x => k x i j)) ∧
      sym2H32RestrictNorm3 (Metric.ball (0 : Vec3) 1) (g - euclidMetric3) +
        sym2H12RestrictNorm3 (Metric.ball (0 : Vec3) 1) k < ε :=
  exists_compressed_vacuum_trapped_surface lukMoschidisVacuumSeed hε

/-- **Unconditional existence of globally asymptotically flat 3D Einstein vacuum trapped surfaces
arbitrarily close to Minkowski space in critical `H^{3/2} × H^{1/2}` norms on `ℝ³`**
(global asymptotically flat counterpart to Luk–Moschidis Proposition 1.2, Section 1 p. 2, and
Section 2 Problems 2.1(2)–2.2 at the scale-critical regularity `s = 3/2`, `arXiv:2204.09855v3`):

For every `ε > 0` and every Bartnik asymptotic decay weight `τ ∈ (1/2, 1)`, there exist globally
`C^∞` smooth 3D Einstein vacuum initial data `(g, k)` on all of `ℝ³`, a radius `0 < r < 1`, a
strictly positive Schwarzschild ADM mass `0 < m_ADM < ε`, and a global decay constant `C_decay > 0`
such that:
1. `(g, k)` satisfies the exact nonlinear 3D Einstein vacuum constraint equations on `ℝ³`;
2. `roundSphere3 r hr` (`{x ∈ ℝ³ | ‖x‖ = r} ⊂ B(0, 1)`) is a smooth, connected, compact embedded
   trapped `2`-sphere inside `B(0, 1)`;
3. `k ∈ H^{1/2}(ℝ³)` globally with `∑_{i,j} ‖k_{ij}‖_{H^{1/2}(ℝ³)} < ε`;
4. `∂_d(g - I₃) ∈ H^{1/2}(ℝ³)` globally (so `g - I₃ ∈ Ḣ¹(ℝ³) ∩ Ḣ^{3/2}(ℝ³)`) with
   `∑_{d,i,j} ‖∂_d(g - I₃)_{ij}‖_{H^{1/2}(ℝ³)} < ε`;
5. `g - I₃ ∈ L²_{-τ}(ℝ³)` globally (so `g - I₃ ∈ H^{3/2}_{-τ}(ℝ³)`) with
   `∑_{i,j} (∫_{ℝ³} (1 + ‖x‖²)^{τ - 3/2} ((g - I₃)(x)_{ij})² dx)^{1/2} < ε`;
6. `‖g - I₃‖_{H^{3/2}(B(0, 1))} + ‖k‖_{H^{1/2}(B(0, 1))} < ε` in the Luk–Moschidis open-ball
   restriction norms; and
7. `(g(x) - I₃)_{ij} = (2 m_ADM / ‖x‖)(x_i x_j / ‖x‖²) + O_ε(‖x‖^{-26/25})` on `{‖x‖ ≥ 1}` with
   `0 < m_ADM < ε`, together with global `O((1 + ‖x‖)^{-1 - m})` (`m ≤ 2`) metric decay and
   `O((1 + ‖x‖)^{-38/25 - m})` (`m ≤ 1`) extrinsic-curvature decay on all of `ℝ³`. -/
theorem exists_asymptotically_flat_vacuum_trapped_surface_global_H32_H12
    {ε τ : ℝ} (hε : 0 < ε) (hτ_lo : (1 / 2 : ℝ) < τ) (hτ_hi : τ < 1) :
    ∃ (g k : Sym2Field3) (r m_ADM C_decay : ℝ) (hr : 0 < r),
      r < 1 ∧ 0 < m_ADM ∧ m_ADM < ε ∧ 0 < C_decay ∧
      (∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 => g x i j)) ∧
      (∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 => k x i j)) ∧
      SatisfiesVacuumConstraints3 g k Set.univ ∧
      IsTrappedSurface3 g k (roundSphere3 r hr) (Metric.ball (0 : Vec3) 1) ∧
      (∀ i j : Fin 3, MemH12_3 (fun x : Vec3 => k x i j)) ∧
      (∑ i : Fin 3, ∑ j : Fin 3, h12Norm3 (fun x : Vec3 => k x i j)) < ε ∧
      (∀ d i j : Fin 3,
        MemH12_3 (pderiv3 d (fun x : Vec3 => (g - euclidMetric3) x i j))) ∧
      (∑ d : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        h12Norm3 (pderiv3 d (fun x : Vec3 => (g - euclidMetric3) x i j))) < ε ∧
      (∀ i j : Fin 3,
        Integrable (fun x : Vec3 =>
          (1 + ‖x‖ ^ 2) ^ (τ - (3 / 2 : ℝ)) * ((g - euclidMetric3) x i j) ^ 2)) ∧
      (∑ i : Fin 3, ∑ j : Fin 3,
        Real.sqrt (∫ x : Vec3,
          (1 + ‖x‖ ^ 2) ^ (τ - (3 / 2 : ℝ)) * ((g - euclidMetric3) x i j) ^ 2)) < ε ∧
      (∀ i j : Fin 3,
        MemH32Restrict3 (Metric.ball (0 : Vec3) 1) (fun x => (g - euclidMetric3) x i j)) ∧
      (∀ i j : Fin 3,
        MemH12Restrict3 (Metric.ball (0 : Vec3) 1) (fun x => k x i j)) ∧
      sym2H32RestrictNorm3 (Metric.ball (0 : Vec3) 1) (g - euclidMetric3) +
        sym2H12RestrictNorm3 (Metric.ball (0 : Vec3) 1) k < ε ∧
      (∀ (x : Vec3) (i j : Fin 3),
        (1 : ℝ) ≤ ‖x‖ →
          |(g - euclidMetric3) x i j - (2 * m_ADM / ‖x‖) * (x i * x j / ‖x‖ ^ 2)| ≤
            ε * ‖x‖ ^ (-(26 / 25 : ℝ))) ∧
      (∀ (x : Vec3) (i j : Fin 3),
        (1 + ‖x‖) * |(g - euclidMetric3) x i j| ≤ C_decay ∧
        (∀ d : Fin 3,
          (1 + ‖x‖) ^ 2 *
            |pderiv3 d (fun y => (g - euclidMetric3) y i j) x| ≤ C_decay) ∧
        (∀ d1 d2 : Fin 3,
          (1 + ‖x‖) ^ 3 *
            |pderiv3 d2 (pderiv3 d1 (fun y => (g - euclidMetric3) y i j)) x| ≤ C_decay) ∧
        (1 + ‖x‖) ^ (38 / 25 : ℝ) * |k x i j| ≤ C_decay ∧
        (∀ d : Fin 3,
          (1 + ‖x‖) ^ (63 / 25 : ℝ) *
            |pderiv3 d (fun y => k y i j) x| ≤ C_decay)) :=
  exists_af_compressed_vacuum_trapped_surface afVacuumSeed exists_afVacuumSeed_asymptotics
    hε hτ_lo hτ_hi

end TruthMines.VacuumTrappedSurfaces
