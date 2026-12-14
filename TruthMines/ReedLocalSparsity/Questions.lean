/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.Frontier
import TruthMines.ReedLocalSparsity.IteratedNibble

/-!
# Named Questions and Open Frontier for Locally Sparse Graph Coloring

This module registers our formally proved advances on the chromatic number of locally `σ`-sparse
graphs together with central open questions in locally sparse graph coloring using
`@[open_question]`:

- **Settled advances**:
  - `LocalSparsityQuadraticSecondOrder` (`localSparsityQuadraticSecondOrder_proved`): eliminates
    the `O(σ^(3/2))` small-`σ` error term in the local-sparsity chromatic bound
    `1 - σ / 2 + O(σ^(3/2))` of Hurley, de Joannis de Verclos, and Kang (`Adv. Comb.` 2022) and
    subsequent weighted list-pairing bounds, establishing a `σ`-uniform quadratic error bound
    `χ(G) ≤ ⌈(1 - σ / 2 + (1 / 3) * σ² + ι) * Δ(G)⌉` across all `σ ∈ [0, 1]` under both the
    `(1 - σ) * Δ(Δ - 1) / 2` (`IsLocallySparse`) and `(1 - σ) * Δ² / 2` (`IsLocallySparseSq`)
    conventions, and the sharp small-`σ` Taylor bound
    `χ(G) ≤ ⌈(1 - σ / 2 + (431 / 1512) * σ² + (1 / 24) * σ³ + ι) * Δ(G)⌉` on `σ ∈ [0, 1 / 2]`.
  - `LocalSparsityStrictBeyondHJK` (`localSparsityStrictBeyondHJK_proved`): for every
    `σ ∈ (0, 1)`, there exists an `ι`-independent constant
    `c < 1 - (σ / 2 - σ ^ (3 / 2) / 6)` such that for every `ι > 0`, all `σ`-locally sparse
    graphs of sufficiently large maximum degree `Δ` satisfy `χ(G) ≤ ⌈(c + ι) * Δ⌉`.

- **Open frontier questions**:
  - `LocalSparsityOneEighthQuadraticCoefficient`: whether the small-`σ` second-order quadratic
    coefficient `431 / 1512 ≈ 0.2851` in `1 - σ / 2 + C * σ²` can be reduced all the way to the
    independent-coupon exponential expansion coefficient `1 / 8 = 0.125` (`e^(-σ / 2)`).
  - `TriangleFreeMolloyAsymptoticBound`: Molloy's asymptotic `(1 + ε) * Δ / ln Δ` chromatic
    threshold for triangle-free graphs (`σ = 1`, `G.CliqueFree 3`).
-/

set_option autoImplicit false

namespace TruthMines.ReedLocalSparsity

/-! ## Settled Advances -/

/-- **Quadratic `O(σ²)` Small-`σ` Chromatic Bound for Locally Sparse Graphs**:
For every `ι > 0`, there exists a `σ`-uniform maximum-degree threshold `Δ₀ : ℕ` such that for
every `σ ∈ [0, 1]` and every finite simple graph `G` with `Δ₀ ≤ Δ(G)`:
1. under `IsLocallySparseSq G σ` (`e(G[N(v)]) ≤ (1 - σ) * Δ(G)² / 2`, and hence also under
   `IsLocallySparse G σ`), `χ(G) ≤ ⌈(1 - σ / 2 + (1 / 3) * σ² + ι) * Δ(G)⌉`; and
2. under `IsLocallySparse G σ` with `σ ≤ 1 / 2`,
   `χ(G) ≤ ⌈(1 - σ / 2 + (431 / 1512) * σ² + (1 / 24) * σ³ + ι) * Δ(G)⌉`. -/
@[open_question, search_keys "locally sparse graphs chromatic number"
  "quadratic second-order error" "Hurley de Joannis de Verclos Kang"
  "Ahlswede Katona priority sampling"]
def LocalSparsityQuadraticSecondOrder : Prop :=
  ∀ ι : ℝ, 0 < ι →
    ∃ Δ₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : ℝ),
      Δ₀ ≤ G.maxDegree →
      0 ≤ σ → σ ≤ 1 →
      (IsLocallySparseSq G σ →
        G.chromaticNumber ≤
          (Nat.ceil ((1 - σ / 2 + (1 / 3 : ℝ) * σ ^ 2 + ι) * (G.maxDegree : ℝ)) : ℕ∞)) ∧
      (IsLocallySparse G σ → σ ≤ 1 / 2 →
        G.chromaticNumber ≤
          (Nat.ceil ((1 - σ / 2 + (431 / 1512 : ℝ) * σ ^ 2 +
            (1 / 24 : ℝ) * σ ^ 3 + ι) * (G.maxDegree : ℝ)) : ℕ∞))

theorem localSparsityQuadraticSecondOrder_proved : LocalSparsityQuadraticSecondOrder := by
  intro ι hι
  rcases chromaticNumber_le_of_isLocallySparseSq.{0} hι with ⟨Δ₁, _, hsq⟩
  rcases chromaticNumber_le_quadratic_of_isLocallySparse.{0} hι with ⟨Δ₂, _, hquad⟩
  refine ⟨max Δ₁ Δ₂, fun _ G _ σ hΔ hσ0 hσ1 => ⟨fun hspSq => ?_, fun hsp hhalf => ?_⟩⟩
  · exact (hsq G (le_trans (le_max_left _ _) hΔ) hσ0 hσ1 hspSq).2
  · exact (hquad G (le_trans (le_max_right _ _) hΔ) hσ0 hσ1 hsp).2 hhalf

/-- **Strictly Improving the Hurley–de Joannis de Verclos–Kang Local-Sparsity Saving Curve**:
For every `σ ∈ (0, 1)`, there exists an `ι`-independent constant
`c < 1 - (σ / 2 - σ ^ (3 / 2) / 6)` such that for every `ι > 0`, there exists `Δ₀ : ℕ` for which
every `σ`-locally sparse graph `G` (under either `IsLocallySparseSq` or `IsLocallySparse`) with
`Δ₀ ≤ Δ(G)` satisfies `χ(G) ≤ ⌈(c + ι) * Δ(G)⌉`. -/
@[open_question, search_keys "locally sparse graphs chromatic number"
  "Hurley de Joannis de Verclos Kang" "priority sampling nibble" "Ahlswede Katona"]
def LocalSparsityStrictBeyondHJK : Prop :=
  ∀ σ : ℝ, 0 < σ → σ < 1 →
    ∃ c : ℝ, c < 1 - hjkSaving σ ∧
      ∀ ι : ℝ, 0 < ι →
        ∃ Δ₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          Δ₀ ≤ G.maxDegree →
          IsLocallySparseSq G σ →
          G.chromaticNumber ≤ (Nat.ceil ((c + ι) * (G.maxDegree : ℝ)) : ℕ∞)

theorem localSparsityStrictBeyondHJK_proved : LocalSparsityStrictBeyondHJK := by
  intro σ hσ0 hσ1
  refine ⟨1 - prioSaving σ, by linarith [hjkSaving_lt_prioSaving hσ0 hσ1], fun ι hι => ?_⟩
  rcases chromaticNumber_le_of_isLocallySparseSq.{0} hι with ⟨Δ₀, _, hcol⟩
  exact ⟨Δ₀, fun _ G _ hΔ hspSq => (hcol G hΔ (le_of_lt hσ0) (le_of_lt hσ1) hspSq).1⟩

/-! ## Open Frontier Questions -/

/-- **Exponential-Curve Second-Order Coefficient `1 / 8` for Small Local Sparsity**:
Whether the small-`σ` quadratic coefficient `431 / 1512 ≈ 0.2851` can be improved to the
Poisson/exponential expansion constant `1 / 8 = 0.125` (`e^(-σ / 2) = 1 - σ / 2 + σ² / 8 - ...`),
i.e., whether for every `ι > 0` there exist `σ₀ > 0` and `Δ₀ : ℕ` such that every `σ`-locally
sparse graph `G` with `0 ≤ σ ≤ σ₀` and `Δ₀ ≤ Δ(G)` satisfies
`χ(G) ≤ ⌈(1 - σ / 2 + (1 / 8) * σ² + ι * σ²) * Δ(G)⌉`. -/
@[open_question, search_keys "locally sparse graphs second order"
  "1 - sigma/2 + sigma^2/8" "small local sparsity chromatic number"]
def LocalSparsityOneEighthQuadraticCoefficient : Prop :=
  ∀ ι : ℝ, 0 < ι →
    ∃ (σ₀ : ℝ) (Δ₀ : ℕ), 0 < σ₀ ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : ℝ),
        Δ₀ ≤ G.maxDegree →
        0 ≤ σ → σ ≤ σ₀ →
        IsLocallySparse G σ →
        G.chromaticNumber ≤
          (Nat.ceil ((1 - σ / 2 + (1 / 8 + ι) * σ ^ 2) * (G.maxDegree : ℝ)) : ℕ∞)

/-- **Johansson–Molloy Asymptotic `(1 + ε) Δ / ln Δ` Bound for Triangle-Free Graphs (`σ = 1`)**:
For every `ε > 0`, there exists `Δ₀ : ℕ` such that every finite triangle-free simple graph `G`
with `Δ₀ ≤ Δ(G)` satisfies `χ(G) ≤ ⌈(1 + ε) * Δ(G) / ln Δ(G)⌉`. -/
@[open_question, search_keys "Molloy 2019 triangle-free chromatic number"
  "Delta / log Delta" "Johansson theorem" "entropy compression"]
def TriangleFreeMolloyAsymptoticBound : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ Δ₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      Δ₀ ≤ G.maxDegree →
      G.CliqueFree 3 →
      G.chromaticNumber ≤
        (Nat.ceil ((1 + ε) * (G.maxDegree : ℝ) / Real.log (G.maxDegree : ℝ)) : ℕ∞)

end TruthMines.ReedLocalSparsity
