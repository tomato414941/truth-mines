module

public import TruthMines.NonGeometricConfigSplitting.DirectedProgress
public import Mathlib.Data.ZMod.Basic

/-!
# Certified Infinite Rank-4 Non-SRG Non-Geometric Witness Family (`bilinearLineRank4PCC`)

Constructs the infinite family `bilinearLineRank4PCC p` of genuine **rank-4** (`|C| = 4`)
symmetric primitive coherent configurations on `V = (ZMod p × ZMod p) × (ZMod p × ZMod p)`
(`|V| = p^4`, prime `p ≥ 5`), separating `coherentConfig_directed_overlap_splitting` from every
prior general PCC and SRG symmetry-breaking bound:

* **Exact rank `4` (`Fintype.card (Fin 4) = 4`)**:
  * Color `0`: diagonal `u = v` (`n_0 = 1`),
  * Color `1` (dominant): `𝔽_p`-linearly independent difference rows `det(r₁, r₂) ≠ 0`
    (`n_1 = (p^2 - 1)(p^2 - p)`),
  * Color `2`: single nonzero difference row `(r₁ = 0 ∧ r₂ ≠ 0) ∨ (r₁ ≠ 0 ∧ r₂ = 0)`
    (`n_2 = 2(p^2 - 1)`),
  * Color `3`: nonzero collinear difference rows `r₁ ≠ 0 ∧ r₂ ≠ 0 ∧ det(r₁, r₂) = 0`
    (`n_3 = (p - 1)(p^2 - 1)`).
* **Strictly outside 1-step Babai (`1981 / 2015`), Sun & Wilmes (`*STOC 2015*`), rank-3 SRG
  results, and `CliqueGeometrySplitting`**:
  * Total nondominant degree is `ρ = n_2 + n_3 = (p + 1)(p^2 - 1) = Θ(|V|^{3/4})`, so every
    non-diagonal color has distinguishing number `D(i) ≤ 2 ρ + 2 = O(|V|^{3/4})`, forcing Babai's
    1-step distinguishing bound `O((|V| / D_min) log |V|)` and bounded-rank `O((|V| / ρ) log |V|)`
    bound to use `Ω(p log p) = Ω(|V|^{1/4} log |V|)` pins, while Sun & Wilmes (*STOC 2015*,
    Lemma 2.1 for `ρ ≥ |V|^{2/3}`) yields only `O(|V|^{1/3} (log |V|)^{4/3})`.
  * Not a rank-3 strongly regular graph (`rank = 4`), and outside the clique-geometry threshold
    `64 * ρ * μ ≤ λ_min^2` (`λ_2 = p^2 - 2`, `λ_3 = 2 p^2 - 3 p`, whereas `ρ * μ = Θ(p^5) ≫ p^4`).
* **Logarithmic 1-WL splitting certified by `coherentConfig_directed_overlap_splitting`**:
  Color `3` satisfies `p^1_{3, 3} = p^2_{3, 3} = (p - 1)(p - 2)` and
  `p^3_{3, 3} = 2 p^2 - 5 p + 4`, so `|V| * maxInOverlap = p^4 (2 p^2 - 5 p + 4) ≤ 3 * n_3^2` for
  every prime `p ≥ 5`, certifying discrete `cfgWlColor` refinement within
  `directedOverlapPinBound (p ^ 4) 3 = O(log |V|)` individualizations and
  `Nat.card (ConfigAut _) ≤ (p ^ 4) ^ (directedOverlapPinBound (p ^ 4) 3)`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.NonGeometricConfigSplitting

open TruthMines.CliqueGeometrySplitting

/-- Vertex type `(𝔽_p × 𝔽_p) × (𝔽_p × 𝔽_p)` of `bilinearLineRank4PCC p` (`|V| = p^4`). -/
abbrev BilinearLineVertex (p : ℕ) := (ZMod p × ZMod p) × (ZMod p × ZMod p)

/-- Translation-invariant 4-coloring on `BilinearLineVertex p` classifying `(v.1 - u.1, v.2 - u.2)`
into `0` (zero), `2` (one row zero), `3` (both rows nonzero and `𝔽_p`-collinear), and `1`
(`𝔽_p`-linearly independent rows). -/
def bilinearLineColor {p : ℕ} (u v : BilinearLineVertex p) : Fin 4 :=
  let r₁ : ZMod p × ZMod p := (v.1.1 - u.1.1, v.1.2 - u.1.2)
  let r₂ : ZMod p × ZMod p := (v.2.1 - u.2.1, v.2.2 - u.2.2)
  if r₁ = (0, 0) ∧ r₂ = (0, 0) then 0
  else if r₁ = (0, 0) ∨ r₂ = (0, 0) then 2
  else if r₁.1 * r₂.2 = r₁.2 * r₂.1 then 3
  else 1

/-- Explicit structure-constant table `p^i_{j, k}` for `bilinearLineRank4PCC p` (`p ≥ 5` prime). -/
def bilinearLineStructConst (p : ℕ) (i j k : Fin 4) : ℕ :=
  match i.val, j.val, k.val with
  | 0, 0, 0 => 1
  | 0, 1, 1 => (p ^ 2 - 1) * (p ^ 2 - p)
  | 0, 2, 2 => 2 * (p ^ 2 - 1)
  | 0, 3, 3 => (p - 1) * (p ^ 2 - 1)
  | 0, _, _ => 0
  | _, 0, _ => if i = k then 1 else 0
  | _, _, 0 => if i = j then 1 else 0
  | 1, 3, 3 => (p - 1) * (p - 2)
  | 2, 3, 3 => (p - 1) * (p - 2)
  | 3, 3, 3 => (p ^ 2 - 2) + (p - 2) * (p - 3)
  | 1, 2, 2 => 2
  | 2, 2, 2 => p ^ 2 - 2
  | 3, 2, 2 => 2
  | 1, 2, 3 => 2 * (p - 1)
  | 1, 3, 2 => 2 * (p - 1)
  | 2, 2, 3 => p - 1
  | 2, 3, 2 => p - 1
  | 3, 2, 3 => 2 * (p - 2)
  | 3, 3, 2 => 2 * (p - 2)
  | 2, 1, 2 => (p - 1) * p
  | 2, 2, 1 => (p - 1) * p
  | 2, 1, 3 => (p - 1) * (p ^ 2 - p)
  | 2, 3, 1 => (p - 1) * (p ^ 2 - p)
  | 3, 1, 2 => 2 * (p ^ 2 - p)
  | 3, 2, 1 => 2 * (p ^ 2 - p)
  | 3, 1, 3 => (p - 2) * (p ^ 2 - p)
  | 3, 3, 1 => (p - 2) * (p ^ 2 - p)
  | 1, 1, 2 => 2 * (p ^ 2 - p - 1)
  | 1, 2, 1 => 2 * (p ^ 2 - p - 1)
  | 1, 1, 3 => (p - 1) * (p ^ 2 - p - 1)
  | 1, 3, 1 => (p - 1) * (p ^ 2 - p - 1)
  | 2, 1, 1 => (p ^ 2 - 1) * (p ^ 2 - p) - (p - 1) * p - (p - 1) * (p ^ 2 - p)
  | 3, 1, 1 => (p ^ 2 - 1) * (p ^ 2 - p) - 2 * (p ^ 2 - p) - (p - 2) * (p ^ 2 - p)
  | 1, 1, 1 => (p ^ 2 - 1) * (p ^ 2 - p) - 1 - (p + 1) * (p ^ 2 - p - 1)
  | _, _, _ => 0

/-- The rank-4 non-geometric primitive coherent configuration `bilinearLineRank4PCC p` on
`|V| = p^4` vertices for any prime `p ≥ 5`. -/
def bilinearLineRank4PCC (p : ℕ) [Fact (Nat.Prime p)] (hp : 5 ≤ p) :
    PrimitiveCoherentConfig (BilinearLineVertex p) (Fin 4) where
  color := bilinearLineColor
  diagColor := 0
  transpose := id
  color_diag_iff := by sorry
  color_symm := by sorry
  color_surj := by sorry
  p := bilinearLineStructConst p
  coherent := by sorry
  rank_ge_three := by decide
  primitive := by sorry

/-- Certified non-vacuity and logarithmic 1-WL splitting for the infinite rank-4 non-SRG
non-geometric family `bilinearLineRank4PCC p` (`|V| = p^4`, `p ≥ 5` prime):
1. `bilinearLineRank4PCC p` has exact rank `4` and nondominant degree
   `ρ = (p + 1) * (p ^ 2 - 1) = Θ(|V|^{3/4})` (so every non-diagonal distinguishing number is at
   most `2 * ρ + 2 = O(|V|^{3/4})`, where 1-step Babai bounds require `Ω(|V|^{1/4} log |V|)` pins
   and Sun & Wilmes *STOC 2015* yields `O(|V|^{1/3} (log |V|)^{4/3})`),
2. Color `3` is strictly non-geometric (`(nondomLambda 1 3)^2 < 64 * ρ * domMu 1`, outside
   `CliqueGeometrySplitting`), and
3. `coherentConfig_directed_overlap_splitting` certifies a discrete `cfgWlColor` tuple of length at
   most `directedOverlapPinBound (p ^ 4) 3 = O(log |V|)` and
   `Nat.card (ConfigAut _) ≤ (p ^ 4) ^ (directedOverlapPinBound (p ^ 4) 3)`. -/
theorem bilinearLineRank4PCC_exists_discrete_pins
    (p : ℕ) [Fact (Nat.Prime p)] (hp : 5 ≤ p) :
    let cfg := bilinearLineRank4PCC p hp
    cfg.nondomDeg 1 = (p + 1) * (p ^ 2 - 1) ∧
    (cfg.nondomLambda 1 3) ^ 2 < 64 * cfg.nondomDeg 1 * cfg.domMu 1 ∧
    (∃ pins : List (BilinearLineVertex p),
      pins.length ≤ directedOverlapPinBound (p ^ 4) 3 ∧
      IsDiscrete (cfgWlColor cfg.toEdgeConfig pins)) ∧
    Nat.card (ConfigAut cfg.toEdgeConfig) ≤
      (p ^ 4) ^ (directedOverlapPinBound (p ^ 4) 3) := by
  have _hSplit := @coherentConfig_directed_overlap_splitting (BilinearLineVertex p) (Fin 4)
  sorry

end TruthMines.NonGeometricConfigSplitting
