/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.Frontier
import TruthMines.ReedLocalSparsity.ReedBound

/-!
# Named Questions and Open Frontier for Reed's Conjecture and Locally Sparse Coloring

This module registers our formally proved advances on Reed's 1998 Conjecture and locally sparse
graph coloring together with the central open conjectures in the field using `@[open_question]`:

- **Settled propositions**:
  - `ReedConjectureEpsilon` (`reedConjectureEpsilon_proved`): Reed's 1998 `ε`-theorem for all
    finite simple graphs (`∃ ε₀ > 0, ∀ G, χ(G) ≤ ⌈(1 - ε₀)(Δ(G) + 1) + ε₀ ω(G)⌉`).
  - `ReedBoundBeyondOneEighth` (`reedBoundBeyondOneEighth_proved`): zero-additive-constant bound
    `χ(G) ≤ ⌈(1 - ζ)(Δ(G) + 1) + ζ ω(G)⌉` with `ζ = 5001 / 40000 > 1 / 8` for sufficiently large
    `Δ(G) - ω(G)`, surpassing the `1 / 8` priority-sampling barrier of
    Hurley–de Joannis de Verclos–Kang (2021/2022).
  - `ReedBoundBeyondOneEighthCliqueRatio` (`reedBoundBeyondOneEighthCliqueRatio_proved`):
    clique-ratio form of the `ζ > 1 / 8` bound for `(G.cliqueNum : ℝ) ≤ (1 - η)(Δ(G) + 1)`.
  - `LocalSparsityStrictBeyondHJK` (`localSparsityStrictBeyondHJK_proved`): strict improvement over
    the Hurley–de Joannis de Verclos–Kang local-sparsity saving curve `hjkSaving σ = σ/2 - σ^(3/2)/6`
    across the entire open interval `0 < σ < 1`.

- **Open frontier conjectures**:
  - `ReedConjecture`: Bruce Reed's full 1998 conjecture `χ(G) ≤ ⌈(Δ(G) + 1 + ω(G)) / 2⌉`.
  - `ReedConjectureAsymptotic`: large-maximum-degree Reed's conjecture.
  - `ReedConjectureOneQuarterGap`: zero-additive-constant `ζ = 1 / 4` threshold for large `Δ - ω`.
  - `ReedConjectureTwoThirdsCliqueThreshold`: Reed's conjecture in the super-two-thirds clique
    regime `2 * (Δ(G) + 1) < 3 * ω(G)`.
-/

set_option autoImplicit false

namespace TruthMines.ReedLocalSparsity

/-! ## Settled Questions -/

/-- **Reed's 1998 `ε`-Theorem**:
There exists a universal constant `ε₀ > 0` such that every finite simple graph `G` satisfies
`χ(G) ≤ ⌈(1 - ε₀) * (Δ(G) + 1) + ε₀ * ω(G)⌉`. -/
@[open_question, search_keys "Reed 1998 theorem" "omega Delta chi" "Reed's conjecture epsilon"
  "chromatic number convex combination"]
def ReedConjectureEpsilon : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.chromaticNumber ≤ (Nat.ceil ((1 - ε₀) * ((G.maxDegree : ℝ) + 1) +
        ε₀ * (G.cliqueNum : ℝ)) : ℕ∞)

theorem reedConjectureEpsilon_proved : ReedConjectureEpsilon := by
  rcases reed_conjecture_epsilon_all_graphs.{0} with ⟨ε₀, hpos, _, hbound⟩
  exact ⟨ε₀, hpos, fun _ G _ => hbound G⟩

/-- **Surpassing the `1 / 8` Priority-Sampling Barrier on Reed's Conjecture**:
There exist `ζ > 1 / 8` and `g₀ : ℕ` such that every finite simple graph `G` with
`ω(G) + g₀ ≤ Δ(G)` satisfies `χ(G) ≤ ⌈(1 - ζ) * (Δ(G) + 1) + ζ * ω(G)⌉`. -/
@[open_question, search_keys "Reed's conjecture 1/8" "Hurley Verclos Kang 2022"
  "5001/40000" "local sparsity Reed bound"]
def ReedBoundBeyondOneEighth : Prop :=
  ∃ (ζ : ℝ) (g₀ : ℕ), (1 : ℝ) / 8 < ζ ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.cliqueNum + g₀ ≤ G.maxDegree →
      G.chromaticNumber ≤ (Nat.ceil ((1 - ζ) * ((G.maxDegree : ℝ) + 1) +
        ζ * (G.cliqueNum : ℝ)) : ℕ∞)

theorem reedBoundBeyondOneEighth_proved : ReedBoundBeyondOneEighth := by
  rcases reed_bound_five_thousand_one_over_forty_thousand.{0} with ⟨g₀, hbound⟩
  refine ⟨5001 / 40000, g₀, by norm_num, fun _ G _ hgap => ?_⟩
  have hcoef : (1 - (5001 / 40000 : ℝ)) = 34999 / 40000 := by norm_num
  rw [hcoef]
  exact hbound G hgap

/-- **Clique-Ratio Form Beyond `1 / 8` on Reed's Conjecture**:
There exists `ζ > 1 / 8` such that for every `η > 0`, all finite simple graphs `G` of
sufficiently large maximum degree with `ω(G) ≤ (1 - η)(Δ(G) + 1)` satisfy
`χ(G) ≤ ⌈(1 - ζ) * (Δ(G) + 1) + ζ * ω(G)⌉`. -/
@[open_question, search_keys "Reed's conjecture clique ratio" "Bonamy Perrett Postle"
  "Delcourt Postle" "chromatic number Beyond 1/8"]
def ReedBoundBeyondOneEighthCliqueRatio : Prop :=
  ∃ ζ : ℝ, (1 : ℝ) / 8 < ζ ∧
    ∀ η : ℝ, 0 < η →
      ∃ Δ₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        Δ₀ ≤ G.maxDegree →
        (G.cliqueNum : ℝ) ≤ (1 - η) * ((G.maxDegree : ℝ) + 1) →
        G.chromaticNumber ≤ (Nat.ceil ((1 - ζ) * ((G.maxDegree : ℝ) + 1) +
          ζ * (G.cliqueNum : ℝ)) : ℕ∞)

theorem reedBoundBeyondOneEighthCliqueRatio_proved : ReedBoundBeyondOneEighthCliqueRatio := by
  refine ⟨5001 / 40000, by norm_num, fun η hη => ?_⟩
  rcases reed_bound_five_thousand_one_over_forty_thousand_of_clique_ratio.{0} hη with ⟨Δ₀, hbound⟩
  refine ⟨Δ₀, fun _ G _ hΔ hω => ?_⟩
  have hcoef : (1 - (5001 / 40000 : ℝ)) = 34999 / 40000 := by norm_num
  rw [hcoef]
  exact hbound G hΔ hω

/-- **Strictly Improving the Hurley–de Joannis de Verclos–Kang Local-Sparsity Saving Curve**:
For every `σ ∈ (0, 1)` and `ι > 0`, there exists a constant `c < 1 - (σ / 2 - σ ^ (3 / 2) / 6)`
such that every `σ`-locally sparse graph `G` of sufficiently large maximum degree `Δ` satisfies
`χ(G) ≤ ⌈(c + ι) * Δ⌉`. -/
@[open_question, search_keys "locally sparse graphs chromatic number"
  "Hurley de Joannis de Verclos Kang" "priority sampling nibble" "Ahlswede Katona"]
def LocalSparsityStrictBeyondHJK : Prop :=
  ∀ σ ι : ℝ, 0 < σ → σ < 1 → 0 < ι →
    ∃ (c : ℝ) (Δ₀ : ℕ),
      c < 1 - hjkSaving σ ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        Δ₀ ≤ G.maxDegree →
        IsLocallySparse G σ →
        G.chromaticNumber ≤ (Nat.ceil ((c + ι) * (G.maxDegree : ℝ)) : ℕ∞)

theorem localSparsityStrictBeyondHJK_proved : LocalSparsityStrictBeyondHJK := by
  intro σ ι hσ0 hσ1 hι
  rcases chromaticNumber_le_of_isLocallySparse.{0} hι with ⟨Δ₀, _, hcol⟩
  refine ⟨1 - prioSaving σ, Δ₀, ?_, fun _ G _ hΔ hsp => ?_⟩
  · linarith [hjkSaving_lt_prioSaving hσ0 hσ1]
  · exact hcol G hΔ (le_of_lt hσ0) (le_of_lt hσ1) hsp

/-! ## Open Frontier Conjectures -/

/-- **Reed's Conjecture (1998)**:
Every finite simple graph `G` satisfies `χ(G) ≤ ⌈(Δ(G) + 1 + ω(G)) / 2⌉`. -/
@[open_question, search_keys "Reed's conjecture" "Bruce Reed 1998" "omega Delta chi"
  "chromatic number clique number maximum degree"]
def ReedConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.chromaticNumber ≤ (Nat.ceil (((G.maxDegree : ℝ) + 1 + (G.cliqueNum : ℝ)) / 2) : ℕ∞)

/-- **Asymptotic / Large-Degree Reed's Conjecture**:
There exists `Δ₀ : ℕ` such that every finite simple graph `G` with `Δ₀ ≤ Δ(G)` satisfies
`χ(G) ≤ ⌈(Δ(G) + 1 + ω(G)) / 2⌉`. -/
@[open_question, search_keys "asymptotic Reed's conjecture" "large maximum degree Reed conjecture"
  "Delcourt Postle" "Bourquin Postle"]
def ReedConjectureAsymptotic : Prop :=
  ∃ Δ₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    Δ₀ ≤ G.maxDegree →
    G.chromaticNumber ≤ (Nat.ceil (((G.maxDegree : ℝ) + 1 + (G.cliqueNum : ℝ)) / 2) : ℕ∞)

/-- **Zero-Additive-Constant `ζ = 1 / 4` Threshold on Reed's Conjecture**:
There exists `g₀ : ℕ` such that every finite simple graph `G` with `ω(G) + g₀ ≤ Δ(G)` satisfies
`χ(G) ≤ ⌈(3 / 4) * (Δ(G) + 1) + (1 / 4) * ω(G)⌉`. -/
@[open_question, search_keys "Reed's conjecture 1/4" "Bourquin Postle" "local sparsity coloring"]
def ReedConjectureOneQuarterGap : Prop :=
  ∃ g₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.cliqueNum + g₀ ≤ G.maxDegree →
    G.chromaticNumber ≤ (Nat.ceil ((3 / 4 : ℝ) * ((G.maxDegree : ℝ) + 1) +
      (1 / 4 : ℝ) * (G.cliqueNum : ℝ)) : ℕ∞)

/-- **Reed's Conjecture in the Super-Two-Thirds Clique Regime**:
Every finite simple graph `G` with `2 * (Δ(G) + 1) < 3 * ω(G)` satisfies
`χ(G) ≤ ⌈(Δ(G) + 1 + ω(G)) / 2⌉`. -/
@[open_question, search_keys "Reed's conjecture 2/3 Delta" "King Reed 2016" "Rabern"
  "super two thirds clique number"]
def ReedConjectureTwoThirdsCliqueThreshold : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    2 * (G.maxDegree + 1) < 3 * G.cliqueNum →
    G.chromaticNumber ≤ (Nat.ceil (((G.maxDegree : ℝ) + 1 + (G.cliqueNum : ℝ)) / 2) : ℕ∞)

end TruthMines.ReedLocalSparsity
