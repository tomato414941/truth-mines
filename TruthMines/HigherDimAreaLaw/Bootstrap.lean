-- SPDX-License-Identifier: MIT
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TruthMines.HigherDimAreaLaw.BoxIsoperimetry
import TruthMines.HigherDimAreaLaw.EntropyChain
import TruthMines.HigherDimAreaLaw.CodimTwoBoxes

/-!
# Dyadic Majority-Sorting Bootstrap and Collar Trace-Decoupling Reduction

Connects the dimension-free box minority–perimeter inequality (`BoxIsoperimetry.lean`) and the
pure-state site-ordering conditional-entropy chain (`EntropyChain.lean`) to the full
higher-dimensional (`d ≥ 3`) entanglement area law:

- `productMarginal hD hB Ω`, `bipartiteTraceDiff_isHermitian`, and `bipartiteTraceDist hD hB Ω`:
  exact trace norm `‖ρ_{D ∪ B} - ρ_D ⊗ ρ_B‖₁ = ∑_i |λ_i(ρ_{D ∪ B} - ρ_D ⊗ ρ_B)|` across disjoint
  subregions `D, B ⊆ Λ`.
- `IsSubboxUnion m D` and `BoxCollarTraceDecoupling d q r₀ J Δ`: uniform inverse-power
  trace-distance decoupling `‖ρ_{D ∪ B} - ρ_D ⊗ ρ_B‖₁ ≤ C_K r^{-c}` between a union `D` of at most
  `3^d` rectangular subboxes inside an `r`-cube and any disjoint subregion `B ⊆ Λ` separated from
  `D` by `ℓ_∞`-distance at least `r / K`.
- `codimTwo_contraction_step` and `bootstrap_ratio_absorption`: kernel-verified algebraic
  contraction steps for the two-label codimension-2 cell conditioning recursion and the
  reflected-tiling area-constant bootstrap (`L ≤ C₀ + θ L ⟹ L ≤ C₀ / (1 - θ)`).
- `bootstrap_area_law_of_trace_decoupling`: derives the full finite-box entanglement area law for
  arbitrary cuts `A ⊆ Λ` from uniform `BoxCollarTraceDecoupling`.
- `box_collar_trace_decoupling`: target collar trace-decoupling theorem for uniformly gapped
  finite-range local Hamiltonians in dimension `d ≥ 3`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.HigherDimAreaLaw

/-- Tensor-product marginal `ρ_D ⊗ ρ_B` indexed directly on `Config (D ∪ B) q` for two regions
`D, B ⊆ Λ` (representing the product of marginals when `Disjoint D B`). -/
def productMarginal {d q : ℕ} {Λ D B : Finset (Site d)}
    (hD : D ⊆ Λ) (hB : B ⊆ Λ) (Ω : Config Λ q → ℂ) :
    Matrix (Config (D ∪ B) q) (Config (D ∪ B) q) ℂ :=
  Matrix.of fun c₁ c₂ =>
    reducedDensity hD Ω
      (restrictConfig (Finset.subset_union_left : D ⊆ D ∪ B) c₁)
      (restrictConfig (Finset.subset_union_left : D ⊆ D ∪ B) c₂) *
    reducedDensity hB Ω
      (restrictConfig (Finset.subset_union_right : B ⊆ D ∪ B) c₁)
      (restrictConfig (Finset.subset_union_right : B ⊆ D ∪ B) c₂)

theorem productMarginal_isHermitian {d q : ℕ} {Λ D B : Finset (Site d)}
    (hD : D ⊆ Λ) (hB : B ⊆ Λ) (Ω : Config Λ q → ℂ) :
    (productMarginal hD hB Ω).IsHermitian := by
  have hHD := reducedDensity_isHermitian hD Ω
  have hHB := reducedDensity_isHermitian hB Ω
  ext c₁ c₂
  simp only [Matrix.conjTranspose_apply, productMarginal, Matrix.of_apply, star_mul']
  have h1 : star (reducedDensity hD Ω
      (restrictConfig (Finset.subset_union_left : D ⊆ D ∪ B) c₂)
      (restrictConfig (Finset.subset_union_left : D ⊆ D ∪ B) c₁)) =
    reducedDensity hD Ω
      (restrictConfig (Finset.subset_union_left : D ⊆ D ∪ B) c₁)
      (restrictConfig (Finset.subset_union_left : D ⊆ D ∪ B) c₂) := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hHD.eq
      (restrictConfig (Finset.subset_union_left : D ⊆ D ∪ B) c₁))
      (restrictConfig (Finset.subset_union_left : D ⊆ D ∪ B) c₂)
  have h2 : star (reducedDensity hB Ω
      (restrictConfig (Finset.subset_union_right : B ⊆ D ∪ B) c₂)
      (restrictConfig (Finset.subset_union_right : B ⊆ D ∪ B) c₁)) =
    reducedDensity hB Ω
      (restrictConfig (Finset.subset_union_right : B ⊆ D ∪ B) c₁)
      (restrictConfig (Finset.subset_union_right : B ⊆ D ∪ B) c₂) := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hHB.eq
      (restrictConfig (Finset.subset_union_right : B ⊆ D ∪ B) c₁))
      (restrictConfig (Finset.subset_union_right : B ⊆ D ∪ B) c₂)
  rw [h1, h2, mul_comm]

theorem bipartiteTraceDiff_isHermitian {d q : ℕ} {Λ D B : Finset (Site d)}
    (hD : D ⊆ Λ) (hB : B ⊆ Λ) (Ω : Config Λ q → ℂ) :
    (reducedDensity (Finset.union_subset hD hB) Ω - productMarginal hD hB Ω).IsHermitian :=
  (reducedDensity_isHermitian (Finset.union_subset hD hB) Ω).sub
    (productMarginal_isHermitian hD hB Ω)

/-- Bipartite trace norm `‖ρ_{D ∪ B} - ρ_D ⊗ ρ_B‖₁ = ∑_i |λ_i(ρ_{D ∪ B} - ρ_D ⊗ ρ_B)|`. -/
noncomputable def bipartiteTraceDist {d q : ℕ} {Λ D B : Finset (Site d)}
    (hD : D ⊆ Λ) (hB : B ⊆ Λ) (Ω : Config Λ q → ℂ) : ℝ :=
  ∑ i : Config (D ∪ B) q, |(bipartiteTraceDiff_isHermitian hD hB Ω).eigenvalues i|

/-- Uniform inverse-power trace-distance decoupling hypothesis across proportional box collars:
there exist an exponent `c > 0` and threshold `K₀ ≥ 1` such that for every integer collar ratio
`K ≥ K₀`, there is a constant `C_K ≥ 0` bounding `‖ρ_{D ∪ B} - ρ_D ⊗ ρ_B‖₁ ≤ C_K r^{-c}` for every
gapped local system `(Λ, h, Ω, E₀)`, every `r`-cube `gridCube o r` (`r ≥ 1`), every union `D` of at
most `3^d` rectangular boxes inside `gridCube o r`, and every disjoint region `B ⊆ Λ` separated
from `D` by `ℓ_∞`-distance at least `r / K` (`∀ x ∈ D, ∀ y ∈ B, r ≤ K * distInf x y`). -/
def BoxCollarTraceDecoupling (d q r₀ : ℕ) (J Δ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧
      ∀ K : ℕ, K₀ ≤ K →
        ∃ C_K : ℝ, 0 ≤ C_K ∧
          ∀ (Λ : Finset (Site d)), IsGridBox Λ →
          ∀ (h : (S : Finset (Site d)) → Matrix (Config S q) (Config S q) ℂ)
            (Ω : Config Λ q → ℂ) (E₀ : ℝ),
            IsGappedLocalSystem r₀ J Δ Λ h Ω E₀ →
            ∀ (o : Site d) (r : ℕ), 1 ≤ r →
            ∀ (D B : Finset (Site d)) (hD : D ⊆ Λ) (hB : B ⊆ Λ),
              Disjoint D B →
              D ⊆ gridCube o r →
              IsSubboxUnion (3 ^ d) D →
              (∀ x ∈ D, ∀ y ∈ B, r ≤ K * distInf x y) →
                bipartiteTraceDist hD hB Ω ≤ C_K * (r : ℝ) ^ (-c)

/-- Inductive contraction step for the two-label codimension-2 cell conditioning recursion:
if `N_hole` codimension-2 subcubes of side `w` (`r = K * w`) satisfy
`N_hole * K^{-(d - 1 - c)} ≤ 1 / 2` and `C_tot ≥ 4 * C_K`, then combining two unconditioned box-union
bounds `2 * C_K * L * (K * w)^{d - 1 - c}` with `N_hole` recursive subcube bounds
`C_tot * L * w^{d - 1 - c}` closes at `C_tot * L * (K * w)^{d - 1 - c}`. -/
theorem codimTwo_contraction_step
    {K w : ℕ} (hK : 1 ≤ K) (hw : 1 ≤ w)
    {αexp C_K C_tot L N_hole : ℝ}
    (hCK : 0 ≤ C_K) (hL : 0 ≤ L) (hC : 4 * C_K ≤ C_tot)
    (hcontract : N_hole * (K : ℝ) ^ (-αexp) ≤ 1 / 2) :
    2 * C_K * L * ((K * w : ℕ) : ℝ) ^ αexp +
        N_hole * (C_tot * L * (w : ℝ) ^ αexp) ≤
      C_tot * L * ((K * w : ℕ) : ℝ) ^ αexp := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hKw_rpow : ((K * w : ℕ) : ℝ) ^ αexp = (K : ℝ) ^ αexp * (w : ℝ) ^ αexp := by
    push_cast
    exact Real.mul_rpow hK_pos.le hw_pos.le
  have hK_rpow_pos : 0 < (K : ℝ) ^ αexp := Real.rpow_pos_of_pos hK_pos αexp
  have hw_rpow_pos : 0 < (w : ℝ) ^ αexp := Real.rpow_pos_of_pos hw_pos αexp
  have hK_inv : (K : ℝ) ^ (-αexp) * (K : ℝ) ^ αexp = 1 := by
    rw [← Real.rpow_add hK_pos, neg_add_cancel, Real.rpow_zero]
  have hN_le : N_hole ≤ (1 / 2) * (K : ℝ) ^ αexp := by
    have hmul := mul_le_mul_of_nonneg_right hcontract hK_rpow_pos.le
    rwa [mul_assoc, hK_inv, mul_one] at hmul
  have hC_nn : 0 ≤ C_tot := by linarith
  have hKw_nn : 0 ≤ L * ((K : ℝ) ^ αexp * (w : ℝ) ^ αexp) :=
    mul_nonneg hL (mul_nonneg hK_rpow_pos.le hw_rpow_pos.le)
  rw [hKw_rpow]
  have hterm1 : 2 * C_K * L * ((K : ℝ) ^ αexp * (w : ℝ) ^ αexp) ≤
      (C_tot / 2) * (L * ((K : ℝ) ^ αexp * (w : ℝ) ^ αexp)) := by
    have h2CK : 2 * C_K ≤ C_tot / 2 := by linarith
    calc 2 * C_K * L * ((K : ℝ) ^ αexp * (w : ℝ) ^ αexp)
        = (2 * C_K) * (L * ((K : ℝ) ^ αexp * (w : ℝ) ^ αexp)) := by ring
      _ ≤ (C_tot / 2) * (L * ((K : ℝ) ^ αexp * (w : ℝ) ^ αexp)) :=
          mul_le_mul_of_nonneg_right h2CK hKw_nn
  have hterm2 : N_hole * (C_tot * L * (w : ℝ) ^ αexp) ≤
      (C_tot / 2) * (L * ((K : ℝ) ^ αexp * (w : ℝ) ^ αexp)) := by
    have hrhs_nn : 0 ≤ C_tot * L * (w : ℝ) ^ αexp :=
      mul_nonneg (mul_nonneg hC_nn hL) hw_rpow_pos.le
    calc N_hole * (C_tot * L * (w : ℝ) ^ αexp)
        ≤ ((1 / 2) * (K : ℝ) ^ αexp) * (C_tot * L * (w : ℝ) ^ αexp) :=
          mul_le_mul_of_nonneg_right hN_le hrhs_nn
      _ = (C_tot / 2) * (L * ((K : ℝ) ^ αexp * (w : ℝ) ^ αexp)) := by ring
  linarith

/-- Finite-box maximal entropy-to-perimeter ratio `L(Λ, Ω) = 1 + max_{A ⊆ Λ, |∂_Λ A| > 0} S(A)/|∂_Λ A|`,
well-defined and finite on every finite box `Λ`. -/
noncomputable def boxAreaRatio {d q : ℕ} (Λ : Finset (Site d)) (Ω : Config Λ q → ℂ) : ℝ :=
  1 + Λ.powerset.attach.sup' ⟨⟨∅, Finset.empty_mem_powerset Λ⟩, Finset.mem_attach _ _⟩ fun A =>
    if (edgeBoundary Λ A.1).card = 0 then 0
    else groundEntanglementEntropy (Finset.mem_powerset.mp A.2) Ω / ((edgeBoundary Λ A.1).card : ℝ)

theorem boxAreaRatio_ge_one {d q : ℕ} (Λ : Finset (Site d)) (Ω : Config Λ q → ℂ) :
    1 ≤ boxAreaRatio Λ Ω := by
  let e0 : {x // x ∈ Λ.powerset} := ⟨∅, Finset.empty_mem_powerset Λ⟩
  have h0 : (0 : ℝ) ≤
      (if (edgeBoundary Λ e0.1).card = 0 then 0
       else groundEntanglementEntropy (Finset.mem_powerset.mp e0.2) Ω /
         ((edgeBoundary Λ e0.1).card : ℝ)) := by
    simp [e0, edgeBoundary]
  have hsup := le_trans h0 (Finset.le_sup'
    (s := Λ.powerset.attach)
    (f := fun A : {x // x ∈ Λ.powerset} =>
      if (edgeBoundary Λ A.1).card = 0 then (0 : ℝ)
      else groundEntanglementEntropy (Finset.mem_powerset.mp A.2) Ω /
        ((edgeBoundary Λ A.1).card : ℝ))
    (Finset.mem_attach _ e0))
  unfold boxAreaRatio
  linarith

/-- Every cut `A ⊆ Λ` inside a rectangular grid box `Λ` (`IsGridBox Λ`) with a normalized pure
state `Ω` (`l2NormSq Ω = 1`) satisfies `S(ρ_A) ≤ (boxAreaRatio Λ Ω - 1) * |∂_Λ A|`, covering both
`|∂_Λ A| > 0` and the boundaryless cases `A = ∅` and `A = Λ` (`S(ρ_∅) = S(ρ_Λ) = 0`). -/
theorem groundEntanglementEntropy_le_boxAreaRatio {d q : ℕ} {Λ A : Finset (Site d)}
    (hΛ : IsGridBox Λ) (hA : A ⊆ Λ) {Ω : Config Λ q → ℂ} (hΩ : l2NormSq Ω = 1) :
    groundEntanglementEntropy hA Ω ≤
      (boxAreaRatio Λ Ω - 1) * ((edgeBoundary Λ A).card : ℝ) := by
  by_cases hcard : (edgeBoundary Λ A).card = 0
  · have hemp : edgeBoundary Λ A = ∅ := Finset.card_eq_zero.mp hcard
    rcases (isGridBox_edgeBoundary_eq_empty_iff hΛ hA).mp hemp with rfl | rfl
    · rw [groundEntanglementEntropy_empty hΩ, hcard]
      simp
    · rw [groundEntanglementEntropy_self hΩ, hcard]
      simp
  · let eA : {x // x ∈ Λ.powerset} := ⟨A, Finset.mem_powerset.mpr hA⟩
    have hle := Finset.le_sup'
      (s := Λ.powerset.attach)
      (f := fun X : {x // x ∈ Λ.powerset} =>
        if (edgeBoundary Λ X.1).card = 0 then (0 : ℝ)
        else groundEntanglementEntropy (Finset.mem_powerset.mp X.2) Ω /
          ((edgeBoundary Λ X.1).card : ℝ))
      (Finset.mem_attach _ eA)
    have hval : (if (edgeBoundary Λ eA.1).card = 0 then (0 : ℝ)
        else groundEntanglementEntropy (Finset.mem_powerset.mp eA.2) Ω /
          ((edgeBoundary Λ eA.1).card : ℝ)) =
        groundEntanglementEntropy hA Ω / ((edgeBoundary Λ A).card : ℝ) := by
      simp [eA, hcard]
    rw [hval] at hle
    have hpos : (0 : ℝ) < ((edgeBoundary Λ A).card : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hcard
    have hdiv : groundEntanglementEntropy hA Ω / ((edgeBoundary Λ A).card : ℝ) ≤
        boxAreaRatio Λ Ω - 1 := by
      unfold boxAreaRatio
      linarith
    exact (div_le_iff₀ hpos).mp hdiv

/-- Proportional collar separation (`K * w ≤ K * distInf x y`) for the label-`0` box union
`twoLabelZeroSet o K w inU` against any exterior site `y ∉ gridCube o (K * w)` avoiding the
`inU a s = false` adjacent `(K * w)`-cubes. -/
theorem twoLabelZeroSet_collar_sep {d K w : ℕ} (hK : 3 ≤ K)
    (o : Site d) (inU : Fin d → Bool → Bool) {x y : Site d}
    (hx : x ∈ twoLabelZeroSet o K w inU)
    (hyG : y ∉ gridCube o (K * w))
    (hyN : ∀ (a : Fin d) (s : Bool), inU a s = false → y ∉ neighborCube o (K * w) a s) :
    K * w ≤ K * distInf x y := by
  refine Nat.mul_le_mul_left K ?_
  rcases Finset.mem_union.mp hx with hxi | hxf
  · exact interiorBox_distInf_ge hK o hxi hyG
  · rw [Finset.mem_biUnion] at hxf
    rcases hxf with ⟨⟨a, s⟩, hp, hxf⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact faceSlab_distInf_ge hK o a s hxf hyG (hyN a s hp)

/-- Proportional collar separation (`K * w ≤ K * distInf x y`) for the label-`1` box union
`twoLabelOneSet o K w inU` against any exterior site `y ∉ gridCube o (K * w)` avoiding the
`inU a s = true` adjacent `(K * w)`-cubes. -/
theorem twoLabelOneSet_collar_sep {d K w : ℕ} (hK : 3 ≤ K)
    (o : Site d) (inU : Fin d → Bool → Bool) {x y : Site d}
    (hx : x ∈ twoLabelOneSet o K w inU)
    (hyG : y ∉ gridCube o (K * w))
    (hyN : ∀ (a : Fin d) (s : Bool), inU a s = true → y ∉ neighborCube o (K * w) a s) :
    K * w ≤ K * distInf x y := by
  refine Nat.mul_le_mul_left K ?_
  rw [twoLabelOneSet, Finset.mem_biUnion] at hx
  rcases hx with ⟨⟨a, s⟩, hp, hxf⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact faceSlab_distInf_ge hK o a s hxf hyG (hyN a s hp)

/-- Ordered list of codimension-2 hole subcubes of side `w` inside `gridCube o (K * w)`. -/
noncomputable def codimTwoHoleList {d : ℕ} (o : Site d) (K w : ℕ) : List (Finset (Site d)) :=
  (codimTwoIndices d K).toList.map (subCube o w)

theorem codimTwoHoleList_length_le {d K w : ℕ} (hK : 1 ≤ K) (o : Site d) :
    (codimTwoHoleList o K w).length ≤ 2 * d * (d - 1) * K ^ (d - 2) := by
  unfold codimTwoHoleList
  rw [List.length_map, Finset.length_toList]
  exact codimTwoIndices_card_le hK

private theorem foldr_map_union_eq_biUnion {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → Finset β) :
    ∀ L : List α, (L.map f).foldr (· ∪ ·) ∅ = L.toFinset.biUnion f
  | [] => by simp
  | x :: xs => by
      simp [foldr_map_union_eq_biUnion f xs, Finset.biUnion_insert]

theorem codimTwoHoleList_foldr_eq {d : ℕ} (o : Site d) (K w : ℕ) :
    (codimTwoHoleList o K w).foldr (· ∪ ·) ∅ = codimTwoHoleSet o K w := by
  unfold codimTwoHoleList codimTwoHoleSet
  rw [foldr_map_union_eq_biUnion]
  have hset : (codimTwoIndices d K).toList.toFinset = codimTwoIndices d K := by
    ext x
    simp
  rw [hset]

/-- **Geometric Two-Label Cube Conditioning Inequality**:
for any pure-state subsystem entropy profile `S` on `Λ` and pairwise disjoint regions
`U, gridCube o (K * w), B ⊆ Λ` (`K ≥ 3`, `w ≥ 1`), partitioning `gridCube o (K * w)` by a face
indicator `inU : Fin d → Bool → Bool` decomposes `I(gridCube o (K * w) : B | U)` into at most two
unconditioned mutual-information terms on `3^d`-subbox unions (`twoLabelZeroSet` and
`twoLabelOneSet`) plus a codimension-2 hole chain over at most `2 * d * (d - 1) * K ^ (d - 2)`
subcubes of side `w`. -/
theorem twoLabel_gridCube_condMutualInfo_le {d K w : ℕ}
    (hK : 3 ≤ K) (hw : 1 ≤ w)
    {Λ : Finset (Site d)} {logq : ℝ} {S : Finset (Site d) → ℝ}
    (hP : PureEntropyProfile Λ logq S)
    (o : Site d) (inU : Fin d → Bool → Bool)
    {U B : Finset (Site d)}
    (hG : gridCube o (K * w) ⊆ Λ) (hB : B ⊆ Λ) (hU : U ⊆ Λ)
    (hUG : Disjoint U (gridCube o (K * w)))
    (hUB : Disjoint U B)
    (hGB : Disjoint (gridCube o (K * w)) B) :
    IsSubboxUnion (3 ^ d) (twoLabelZeroSet o K w inU) ∧
    IsSubboxUnion (3 ^ d) (twoLabelOneSet o K w inU) ∧
    (codimTwoHoleList o K w).length ≤ 2 * d * (d - 1) * K ^ (d - 2) ∧
    condMutualInfo S U (gridCube o (K * w)) B ≤
      mutualInfo S (twoLabelZeroSet o K w inU) (B ∪ U) +
        mutualInfo S (twoLabelOneSet o K w inU)
          (B ∪ (Λ \ (U ∪ gridCube o (K * w) ∪ B))) +
        holeChainSum S (U ∪ twoLabelZeroSet o K w inU) B (codimTwoHoleList o K w) := by
  rcases gridCube_eq_twoLabel_union_holes hK hw o inU with ⟨hpart, hD01, hHD1, _hD0H⟩
  refine ⟨twoLabelZeroSet_isSubboxUnion hK hw o inU,
    twoLabelOneSet_isSubboxUnion hK hw o inU,
    codimTwoHoleList_length_le (by omega) o, ?_⟩
  refine condMutualInfo_twoLabel_le hP (codimTwoHoleList o K w) hG hB hU hUG hUB hGB ?_ hD01 ?_
  · rwa [codimTwoHoleList_foldr_eq]
  · rwa [codimTwoHoleList_foldr_eq]

/-- Reflected-tiling `n → ∞` normalization: if for every `n ≥ 1`, an `n^d`-copy alternating reflected
tiling satisfies `n^d S_A ≤ C_tot * (n^d P_A + B_ext n^{d - 1})` (where `C_tot = C_R + θ L ≥ 0` and
`B_ext ≥ 0` bounds the outer array boundary), then `S_A ≤ C_tot * P_A`. -/
theorem reflected_tiling_asymptotic_bound
    {d : ℕ} (hd : 1 ≤ d) {S_A P_A B_ext C_tot : ℝ}
    (htile : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ d * S_A ≤ C_tot * ((n : ℝ) ^ d * P_A + B_ext * (n : ℝ) ^ (d - 1))) :
    S_A ≤ C_tot * P_A := by
  by_contra hlt
  have hdiff : 0 < S_A - C_tot * P_A := by linarith
  rcases exists_nat_gt ((C_tot * B_ext) / (S_A - C_tot * P_A)) with ⟨n, hn⟩
  let m : ℕ := max n 1
  have hm1 : 1 ≤ m := le_max_right n 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_gt : (C_tot * B_ext) / (S_A - C_tot * P_A) < (m : ℝ) :=
    lt_of_lt_of_le hn (by exact_mod_cast le_max_left n 1)
  have hpow : (m : ℝ) ^ d = (m : ℝ) * (m : ℝ) ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd]
    rw [pow_succ, mul_comm]
  have hpow_pos : 0 < (m : ℝ) ^ (d - 1) := pow_pos hm_pos (d - 1)
  have hstep := htile m hm1
  rw [hpow] at hstep
  have hcancel : (m : ℝ) * (S_A - C_tot * P_A) ≤ C_tot * B_ext := by
    have hmul : ((m : ℝ) * (S_A - C_tot * P_A)) * (m : ℝ) ^ (d - 1) ≤
        (C_tot * B_ext) * (m : ℝ) ^ (d - 1) := by linarith
    exact le_of_mul_le_mul_right hmul hpow_pos
  have hlt' : C_tot * B_ext < (m : ℝ) * (S_A - C_tot * P_A) :=
    (div_lt_iff₀ hdiff).mp hm_gt
  linarith

/-- Reflected-tiling bootstrap absorption step: once `reflected_tiling_asymptotic_bound` yields
`S(A) ≤ (C_R + θ L) |∂_Λ A|` on every cut `A ⊆ Λ` (`|∂_Λ A| > 0`), maximizing `1 + S(A) / |∂_Λ A|`
over `Λ` gives `L ≤ 1 + C_R + θ L`, hence `L ≤ 2 * (1 + C_R)` for `θ ≤ 1 / 2`. -/
theorem bootstrap_ratio_absorption
    {L C_R θ : ℝ} (hL : 0 ≤ L) (hθ : θ ≤ 1 / 2)
    (hboot : L ≤ 1 + C_R + θ * L) :
    L ≤ 2 * (1 + C_R) := by
  have hmul : θ * L ≤ (1 / 2) * L := mul_le_mul_of_nonneg_right hθ hL
  linarith

/-- **Bootstrap Theorem** (Marginal surprisal variance + two-label codimension-2 cell conditioning +
shifted dyadic majority sorting + `BoxIsoperimetry` + `EntropyChain` + alternating reflected
tilings): uniform inverse-power collar trace decoupling (`BoxCollarTraceDecoupling` at promoted
local norm `max J Δ` so pure padding sites preserve the spectral gap `Δ`) implies the uniform
finite-box entanglement area law for arbitrary cuts `A ⊆ Λ`. -/
theorem bootstrap_area_law_of_trace_decoupling
    (d : ℕ) (hd : 3 ≤ d)
    (q : ℕ) (hq : 2 ≤ q)
    (r₀ : ℕ)
    (J : ℝ) (hJ : 0 ≤ J)
    (Δ : ℝ) (hΔ : 0 < Δ)
    (hdec : BoxCollarTraceDecoupling d q r₀ (max J Δ) Δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Λ : Finset (Site d)), IsGridBox Λ →
      ∀ (h : (S : Finset (Site d)) → Matrix (Config S q) (Config S q) ℂ)
        (Ω : Config Λ q → ℂ) (E₀ : ℝ),
        IsGappedLocalSystem r₀ J Δ Λ h Ω E₀ →
        ∀ (A : Finset (Site d)) (hA : A ⊆ Λ),
          groundEntanglementEntropy hA Ω ≤ C * ((edgeBoundary Λ A).card : ℝ) := by
  sorry

/-- **Target Collar Trace-Decoupling Theorem**: in every fixed dimension `d ≥ 3`, uniformly gapped
finite-range bounded-strength local Hamiltonians on finite grid boxes satisfy uniform inverse-power
trace-distance decoupling across proportional box collars. -/
theorem box_collar_trace_decoupling
    (d : ℕ) (hd : 3 ≤ d)
    (q : ℕ) (hq : 2 ≤ q)
    (r₀ : ℕ)
    (J : ℝ) (hJ : 0 ≤ J)
    (Δ : ℝ) (hΔ : 0 < Δ) :
    BoxCollarTraceDecoupling d q r₀ J Δ := by
  sorry

end TruthMines.HigherDimAreaLaw
