module

public import TruthMines.VacuumTrappedSurfaces.VacuumSeed

/-!
# Trapped 2-surfaces in smooth 3D Einstein vacuum initial data arbitrarily close to Minkowski in `H^{3/2}(B(0, 1)) × H^{1/2}(B(0, 1))`

Main entry point for `TruthMines.VacuumTrappedSurfaces`, establishing an unconditional negative
answer to the open question of Jonathan Luk and Georgios Moschidis (*On the non-existence of
trapped surfaces under low-regularity bounds*, *Pure Appl. Math. Q.* **20** (2024), no. 4,
1511–1531, `arXiv:2204.09855v3`, Section 1, p. 2, immediately after Propositions 1.3–1.4):

> "In view of Propositions 1.3 and 1.4, it is perhaps of interest to understand whether the
> constraint equations in vacuum together with a smallness assumption of `(g, k) ∈ H^{3/2} × H^{1/2}`
> would be sufficient to rule out trapped surfaces in the absence of symmetry."

## Main Result

* **`exists_smooth_vacuum_trapped_surface_small_H32_H12`**: For every `ε > 0`, there exist
  globally `C^∞` smooth symmetric covariant `(0, 2)` tensor fields `(g, k)` on `ℝ³` and a smooth
  compact embedded round `2`-sphere `S_trap ⊂ B(0, 1) ⊂ ℝ³` such that:
  1. `(g, k)` is a globally defined Riemannian metric and second fundamental form satisfying the
     exact nonlinear 3D Einstein vacuum constraint equations on all of `ℝ³`
     (`SatisfiesVacuumConstraints3 g k Set.univ`):
     `R(g) + (tr_g k)² - |k|_g² = 0` and `(div_g k)_i - ∂_i (tr_g k) = 0`.
  2. `S_trap ⊂ B(0, 1)` is a trapped surface in `(B(0, 1), g, k)` (`IsTrappedSurface3 g k S_trap
     (Metric.ball 0 1)`, matching Definition 3.3, Section 3.3, p. 5 of `arXiv:2204.09855v3`):
     both outgoing and ingoing null mean curvatures `tr_{S,g} k ± H_g` are strictly negative
     everywhere on `S_trap`.
  3. Under the open-domain restriction norms `‖·‖_{H^s(Ω)} = inf { ‖ũ‖_{H^s(ℝ³)} : ũ|_Ω = · }`
     summed over Cartesian components (`sym2H32RestrictNorm3`, `sym2H12RestrictNorm3`, matching
     Section 3.5, Definitions 3.8–3.9, p. 7 and the inhomogeneous Bessel-potential Fourier norm of
     Section 5, Lemmas 5.3–5.4, p. 17 of `arXiv:2204.09855v3`, which is equivalent up to a fixed
     universal constant to the Littlewood–Paley `B^s_{2,2}(ℝ³)` norm of Definition 3.8),
     `(g - e)|_{B(0, 1)} ∈ H^{3/2}(B(0, 1))`, `k|_{B(0, 1)} ∈ H^{1/2}(B(0, 1))`, and
     `‖g - e‖_{H^{3/2}(B(0, 1))} + ‖k‖_{H^{1/2}(B(0, 1))} < ε`.

## Scope Note

In Theorem 1.1 and Propositions 1.3–1.4 of `arXiv:2204.09855v3`, initial data norms are measured on
an open domain `Ω ⊆ ℝ³` (specifically `Ω = B(0, 1)` in Proposition 1.3 and `Ω = B(0, R)` in
Proposition 1.4) via the restriction norm of Definition 3.9. Our initial data sets `(g, k)` are
globally `C^∞` solutions of the 3D Einstein vacuum constraint equations on all of `ℝ³` that are
asymptotically Euclidean at spatial infinity at rate `g(x) - I₃ = O(‖x‖^{-1/2})` and
`∂g(x), k(x) = O(‖x‖^{-3/2})` as `‖x‖ → ∞`, while achieving arbitrarily small
`H^{3/2}(B(0, 1)) × H^{1/2}(B(0, 1))` restriction norm on `B(0, 1)`. Because `O(‖x‖^{-1/2})` is not
square-integrable on `ℝ³`, this resolves the local open-domain restriction question on `B(0, 1)`
(confirming sharpness of the Besov space `B^{3/2}_{2,1}(Ω) × B^{1/2}_{2,1}(Ω)` in Luk–Moschidis
Theorem 1.1 even for smooth 3D Einstein vacuum data), whereas constructing vacuum data with
arbitrarily small global `H^{3/2}(ℝ³) × H^{1/2}(ℝ³)` norm on all of `ℝ³` (cf. Proposition 1.2 and
Problems 2.1–2.2 of `arXiv:2204.09855v3`) would additionally require exterior compact-support or
faster-decay gluing.
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace TruthMines.VacuumTrappedSurfaces

/-- **Unconditional negative resolution of the Luk–Moschidis 3D Einstein vacuum
`H^{3/2}(B(0, 1)) × H^{1/2}(B(0, 1))` trapped-surface question** (`arXiv:2204.09855v3`, Section 1,
p. 2): for every `ε > 0`, there exist globally `C^∞` smooth 3D Einstein vacuum initial data
`(g, k)` satisfying the exact vacuum constraint equations on all of `ℝ³` and a compact embedded
smooth trapped `2`-sphere `S_trap ⊂ B(0, 1)` with
`‖g - e‖_{H^{3/2}(B(0, 1))} + ‖k‖_{H^{1/2}(B(0, 1))} < ε`. -/
theorem exists_smooth_vacuum_trapped_surface_small_H32_H12 {ε : ℝ} (hε : 0 < ε) :
    ∃ (g k : Sym2Field3) (S_trap : ClosedSurface3),
      (∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 => g x i j)) ∧
      (∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 => k x i j)) ∧
      SatisfiesVacuumConstraints3 g k Set.univ ∧
      S_trap.carrier ⊆ Metric.ball (0 : Vec3) 1 ∧
      IsTrappedSurface3 g k S_trap (Metric.ball (0 : Vec3) 1) ∧
      (∀ i j : Fin 3,
        MemH32Restrict3 (Metric.ball (0 : Vec3) 1) (fun x => (g - euclidMetric3) x i j)) ∧
      (∀ i j : Fin 3,
        MemH12Restrict3 (Metric.ball (0 : Vec3) 1) (fun x => k x i j)) ∧
      sym2H32RestrictNorm3 (Metric.ball (0 : Vec3) 1) (g - euclidMetric3) +
        sym2H12RestrictNorm3 (Metric.ball (0 : Vec3) 1) k < ε :=
  exists_compressed_vacuum_trapped_surface lukMoschidisVacuumSeed hε

end TruthMines.VacuumTrappedSurfaces
