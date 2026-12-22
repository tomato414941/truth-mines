# Universal Neumann counting above Kröger's constant

Pólya conjectured that the Neumann Laplacian on a bounded set `Ω ⊂ R^d` has at least
`W(Λ) = ω_d |Ω| (√Λ / 2π)^d` eigenvalues below `Λ`. For arbitrary domains the best uniform fraction
of `W` known from the literature is `2/(d+2)`, which follows from Kröger's bound on eigenvalue sums
(J. Funct. Anal. 106 (1992), 353–357). This package proves a larger fraction in dimensions two to six.

| `d` | fraction proved | Kröger `2/(d+2)` | theorem |
| :-- | :-- | :-- | :-- |
| 2 | `11/20` | `1/2` | `neumann_two`, `neumann_planar` |
| 3 | `23/50` | `2/5` | `neumann_three` |
| 4 | `2/5` | `1/3` | `neumann_four` |
| 5 | `37/100` | `2/7` | `neumann_five` |
| 6 | `1/3` | `1/4` | `neumann_six` |

In the plane, with `0 = μ_0 ≤ μ_1 ≤ …`, this reads `μ_k |Ω| ≤ (80/11) π k`, compared with `8 π k`.
Pólya's conjecture is `4 π k`.

## Statement

`HasTrialSpace Ω Λ m` says that there are `m` smooth functions on `R^d` such that every nonzero
combination has positive mass on `Ω` and Dirichlet energy strictly below `Λ` times its mass. The
theorems give `HasTrialSpace Ω Λ (k+1)` for every integer `k` strictly below the fraction of `W(Λ)`.
By min-max this is a lower bound on the variational Neumann count. The hypotheses are that `Ω` is
measurable and bounded and `Λ > 0`. No boundary regularity, discrete spectrum or compact embedding is
assumed. Sets of finite volume that are unbounded are not covered.

## Argument

Scale to `Λ = 1`. Let `P` project onto the Neumann eigenfunctions `φ_j` below one, let `E` be the
normalized plane wave of frequency `ξ`, and put `u = P E`, `e = E - u`. Write
`B(v,w) = ⟨∇v,∇w⟩ - ⟨v,w⟩`, `f = ‖u‖²`, `T = ‖∇u‖²` and `Y_a = (1-P)(x_a u)`.

1. Kröger's inequality is `B(e,e) = f - T - 1 + |ξ|² ≥ 0`.
2. New input (`Identity.lean`): `Σ_a ξ_a Im B(Y_a,e) = |ξ|² f + r + ½ ξ·∇(f-T)`, where `r` pairs
   `ξ·∇u` with `e`. No boundary term appears, because the identity uses only the weak form and
   multiplication by coordinates.
3. The coordinate forms have trace `Σ_j B((1-P)x_a φ_j) ≤ N` (`budget`), so by Plancherel
   `∫ Σ_a B(Y_a,Y_a) dξ ≤ d ∫ f dξ`.
4. Multiply the identity by a compactly supported radial field, integrate the gradient by parts and
   use Cauchy–Schwarz for `B` on the range of `1-P`. The field `α (ρ² - |ξ|²)₊² ξ` with rational
   parameters gives the constants (`Certificate.lean`, `Constants.lean`).

The eigenfunctions need no compactness (`Spectral.lean`): if every trial space below the level has
dimension at most `k`, the positive part of the relevant bounded operator has finite rank. The form
domain is the graph closure of smooth restrictions (`Model.lean`).

The constants are not optimal for this method.
