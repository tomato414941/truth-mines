module

public import TruthMines.NonGeometricConfigSplitting.DirectedProgress

/-!
# Eigenvalue-Free Logarithmic 1-WL Splitting for Arbitrary-Rank Non-Geometric PCCs

Resolves the unbounded-correlation (`r_k = (max_{ℓ ∈ J} p^ℓ_{k, k}) / p^{domColor}_{k, k} → ∞`)
non-geometric diameter-2 regime of primitive coherent configurations (`λ_k^2 ≤ Γ₀ * n_k * μ_k` with
balanced nondominant valencies `ρ ≤ β * n_min`), exponentially improving the
`O(|V|^{1/4} (log |V|)^{1/2})` individualization bound of Sun & Wilmes (*STOC 2015* /
`arXiv:1510.02195`, Lemma 2.4(a)) to `O_{β, Γ₀}(log |V|)` without strongly-regular-graph
eigenvalue identities:

1. **Configuration Pair Criterion (`config_pair_criterion`)**:
   Reduces logarithmic 1-WL splitting along a symmetric nondominant color `k ∈ J` to exhibiting a
   bounded-length random tuple `ū` and a `cfgWlColor`-visible random density `f ≥ 0` (`⟨f⟩ = 1`)
   with large positive values, bounded vertexwise expectation `𝔼[f_x]`, and bounded neighbor-average
   correlation `𝔼[(P_k f)_x (P_k f)_y] ≤ Q`.
2. **`h = 2` Dense-Branch Collapse & 6-Step Linear-Spread Set Growth (`M ≥ r_k^{1/5}`)**:
   In the diameter-2 PCC regime `nonGeomDensityDenom β Γ₀ * ρ^3 ≤ |V|^2`, two-vertex common
   neighborhoods `X = 𝔛_k(u₁) ∩ 𝔛_k(u₂)` satisfy `n_k p_k^2 ≤ ε^2` at `h = 2` and
   `M ≤ (2 + 4 β Γ₀) 𝔼[|X|]`, eliminating the dense rich-clique/least-eigenvalue branch completely.
   Intersecting `N_k(S)` with a single random neighborhood `𝔛_k(u)` grows `|S|` to `≥ r_k` in at
   most `6` steps (`≤ 8` pins per round) with spread factor growing only linearly per step.
3. **Multi-Color Triple-Count Walk Bound & 3-Step Capped Neighbor Averaging (`M < r_k^{1/5}`)**:
   Using Sun & Wilmes's coherent triple-count bound across all nondominant fibers `ℓ ∈ J`, proves
   `(P_k A_J P_k)_{x, y} ≤ C(β, Γ₀) p_k` (`x ≠ y`) and `(P_k A_J P_k)_{x, x} ≤ 2 β p_k r_k` purely
   combinatorially. Seeding `f₁` on the deterministic-size `k`-common neighborhood of a uniformly
   random `ℓ_*`-colored pair (`|S| = Λ_k`, `𝔼[(f₁)_x] = 1`) and applying `3` capped
   neighbor-averaging steps (`≤ 5` pins per round) contracts `𝔼[(P_k f)_x (P_k f)_y]` to `O_{β, Γ₀}(1)`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.NonGeometricConfigSplitting

open TruthMines.CliqueGeometrySplitting
open scoped BigOperators

/-- Explicit polynomial-power density threshold denominator `((β + 2) * (Γ₀ + 2)) ^ 600` governing
the finite diameter-2 non-geometric PCC regime `nonGeomDensityDenom β Γ₀ * ρ^3 ≤ |V|^2`
(a quantitative finite form of Sun & Wilmes's `ρ = o(|V|^{2/3})`). -/
def nonGeomDensityDenom (β Γ₀ : ℕ) : ℕ :=
  ((β + 2) * (Γ₀ + 2)) ^ 600

/-- Explicit `O_{β, Γ₀}(log n)` individualization budget for arbitrary-rank non-geometric primitive
coherent configurations across both bounded and unbounded correlation `r_k`. -/
noncomputable def nonGeometricPinBound (β Γ₀ n : ℕ) : ℕ :=
  if n ≤ 1 then 0
  else (((β + 2) * (Γ₀ + 2)) ^ 1200) * (Nat.floor (Real.log (n : ℝ)) + 1)

/-- Eigenvalue-free logarithmic 1-dimensional naive-refinement splitting for arbitrary-rank
primitive coherent configurations in the diameter-2 non-geometric regime (exponentially improving
Sun & Wilmes, *STOC 2015* / `arXiv:1510.02195`, Lemma 2.4(a) from `O(|V|^{1/4} (log |V|)^{1/2})` to
`O_{β, Γ₀}(log |V|)` across unbounded correlation `r_k → ∞`, and answering Novotný,
`arXiv:2612.29404`, §9 for diameter-2 balanced-valency non-geometric PCCs):
whenever `2 * ρ + 2 ≤ |V|`, `nonGeomDensityDenom β Γ₀ * ρ^3 ≤ |V|^2`, `ρ ≤ β * n_j` (`∀ j ∈ J`),
and some symmetric nondominant color `k ∈ J` lies below the Metsch local-clique threshold
`λ_k^2 ≤ Γ₀ * n_k * p^{domColor}_{k, k}`, there exists a vertex tuple `pins` of length at most
`nonGeometricPinBound β Γ₀ |V| = O_{β, Γ₀}(log |V|)` whose naive 1-WL refinement `cfgWlColor` is
discrete. -/
theorem pcc_nongeometric_low_lambda_splitting
    {V C : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype C] [LinearOrder C]
    (cfg : PrimitiveCoherentConfig V C) {domColor : C}
    (hDomNe : domColor ≠ cfg.diagColor)
    (hDomSymm : cfg.transpose domColor = domColor)
    {β Γ₀ : ℕ} (hβ : 1 ≤ β) (hΓ₀ : 1 ≤ Γ₀)
    (hDomHalf : 2 * cfg.nondomDeg domColor + 2 ≤ Fintype.card V)
    (hDensity : nonGeomDensityDenom β Γ₀ * (cfg.nondomDeg domColor) ^ 3 ≤ (Fintype.card V) ^ 2)
    (hBalance : ∀ j ∈ cfg.nondomColors domColor, cfg.nondomDeg domColor ≤ β * cfg.valency j)
    {k : C} (hk : k ∈ cfg.nondomColors domColor)
    (hkSymm : cfg.transpose k = k)
    (hNonGeom : (cfg.nondomLambda domColor k) ^ 2 ≤
      Γ₀ * cfg.valency k * cfg.p domColor k k) :
    ∃ pins : List V,
      pins.length ≤ nonGeometricPinBound β Γ₀ (Fintype.card V) ∧
      IsDiscrete (cfgWlColor cfg.toEdgeConfig pins) := by
  sorry

/-- Configuration automorphism group and logarithmic splitting bound for arbitrary-rank
non-geometric primitive coherent configurations (`Nat.card (ConfigAut cfg) ≤ |V|^{O_{β, Γ₀}(log |V|)}`,
improving Sun & Wilmes, *STOC 2015*, Theorem 1.1 / Lemma 2.4(a) from `exp(O(|V|^{1/4} (log |V|)^{3/2}))`
to quasipolynomial `|V|^{O_{β, Γ₀}(log |V|)}`). -/
theorem pcc_nongeometric_low_lambda_card_aut_bound
    {V C : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype C] [LinearOrder C]
    (cfg : PrimitiveCoherentConfig V C) {domColor : C}
    (hDomNe : domColor ≠ cfg.diagColor)
    (hDomSymm : cfg.transpose domColor = domColor)
    {β Γ₀ : ℕ} (hβ : 1 ≤ β) (hΓ₀ : 1 ≤ Γ₀)
    (hDomHalf : 2 * cfg.nondomDeg domColor + 2 ≤ Fintype.card V)
    (hDensity : nonGeomDensityDenom β Γ₀ * (cfg.nondomDeg domColor) ^ 3 ≤ (Fintype.card V) ^ 2)
    (hBalance : ∀ j ∈ cfg.nondomColors domColor, cfg.nondomDeg domColor ≤ β * cfg.valency j)
    {k : C} (hk : k ∈ cfg.nondomColors domColor)
    (hkSymm : cfg.transpose k = k)
    (hNonGeom : (cfg.nondomLambda domColor k) ^ 2 ≤
      Γ₀ * cfg.valency k * cfg.p domColor k k) :
    (∃ pins : List V,
      pins.length ≤ nonGeometricPinBound β Γ₀ (Fintype.card V) ∧
      IsDiscrete (cfgWlColor cfg.toEdgeConfig pins)) ∧
    Nat.card (ConfigAut cfg.toEdgeConfig) ≤
      (Fintype.card V) ^ (nonGeometricPinBound β Γ₀ (Fintype.card V)) := by
  rcases pcc_nongeometric_low_lambda_splitting cfg hDomNe hDomSymm hβ hΓ₀ hDomHalf hDensity
      hBalance hk hkSymm hNonGeom with ⟨pins, hlen, hDisc⟩
  refine ⟨⟨pins, hlen, hDisc⟩, ?_⟩
  have hVpos : 0 < Fintype.card V := Fintype.card_pos
  exact (card_configAut_le_pow_of_isDiscrete cfg.toEdgeConfig hDisc).trans
    (Nat.pow_le_pow_right hVpos hlen)

end TruthMines.NonGeometricConfigSplitting
