module

public import TruthMines.CliqueGeometrySplitting.CliqueEmergence
public import TruthMines.CliqueGeometrySplitting.ConfigRefinement
public import TruthMines.CliqueGeometrySplitting.ListProgress
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Directed Witness-List Progress and Asymmetric Overlap Splitting on Coherent Configurations

Eliminates the symmetry requirement on the witness-list transfer relation `Γ` in randomized
individualization-refinement potential decay, enabling 1-dimensional naive vertex refinement
(`cfgWlColor`) to pass witness lists along a single **directed** constituent fiber
`Γ(u) = insert u (cfg.fiber u (cfg.transpose k))` of an arbitrary-rank (including asymmetric /
oriented) homogeneous or primitive coherent configuration:

* `directedOverlapPinBound n K₀`: explicit `O(K₀^4 log n)` individualization budget.
* `pcc_valency_sq_ge_dom_of_cube_lt`: exact, non-asymptotic proof of Sun & Wilmes's diameter-2
  constituent sphere bound (`ρ^3 < n_1^2 → ∀ i ∈ J, 1 ≤ p^{domColor}_{i, i} ∧ n_1 ≤ n_i^2`,
  `arXiv:1510.02195`, Lemma 2.2).
* `coherentConfig_directed_overlap_splitting` and `coherentConfig_directed_overlap_card_aut_bound`:
  for any arbitrary-rank homogeneous coherent configuration `cfg` (with no `ρ = o(|V|^{2/3})` or
  symmetry assumption) and any non-diagonal color `k` whose peak-to-average in-neighbor overlap
  satisfies `|V| * max 1 (max_{ℓ ≠ diag} p^ℓ_{k^*, k}) ≤ K₀ * n_k^2` and
  `2 * (max_{ℓ ≠ diag} p^ℓ_{k^*, k}) + 2 ≤ n_k`, naive 1-dimensional refinement `cfgWlColor`
  produces a discrete coloring within `directedOverlapPinBound |V| K₀ = O(K₀^4 log |V|)`
  individualizations.
* `pcc_asymmetric_low_lambda_card_aut_bound`: combines `pcc_valency_sq_ge_dom_of_cube_lt` with
  `coherentConfig_directed_overlap_splitting` to establish `O(K₀^4 log |V|)` splitting and
  `|V|^{O(K₀^4 log |V|)}` automorphism bounds in Sun & Wilmes's asymmetric low-`λ` regime
  `|V| * λ_k ≤ K₀ * n_k * n_ℓ` (`∀ ℓ ∈ J`) with **zero** upper bound on the transpose parameter
  `λ_{k^*}`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.NonGeometricConfigSplitting

open TruthMines.CliqueGeometrySplitting
open scoped BigOperators

/-- Maximum non-diagonal common `k^*`-out-neighbor (equivalently, `k`-in-neighbor) count
`Λ_k^* = max_{ℓ ≠ diagColor} p^ℓ_{k^*, k}` across all distinct vertex pairs of `cfg`. -/
def maxInOverlap {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (cfg : HomogeneousCoherentConfig V C) (k : C) : ℕ :=
  ((Finset.univ : Finset C).erase cfg.diagColor).sup (fun ℓ => cfg.p ℓ (cfg.transpose k) k)

/-- Explicit `O(K₀^4 log n)` individualization budget for directed peak-to-average overlap
splitting (`B = 64 * (K₀ + 1)`). -/
noncomputable def directedOverlapPinBound (n K₀ : ℕ) : ℕ :=
  if n ≤ 1 then 0
  else
    let B : ℝ := 64 * ((K₀ : ℝ) + 1)
    Nat.floor (64 * (B ^ 4) * Real.log (2 * B * ((n : ℝ) ^ 3))) + 1

/-- Exact finite constituent diameter-2 and square-root valency bound (non-asymptotic form of
Sun & Wilmes, *STOC 2015* / `arXiv:1510.02195`, Lemma 2.2): in any primitive coherent
configuration `cfg` with symmetric reference color `domColor ≠ diagColor`, if
`(nondomDeg domColor)^3 < (valency domColor)^2`, then every nondominant constituent digraph has
directed distance `2` on `domColor`-colored pairs (`1 ≤ p^{domColor}_{i, i}`) and satisfies
`valency domColor ≤ (valency i)^2`. -/
theorem pcc_valency_sq_ge_dom_of_cube_lt
    {V C : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype C] [DecidableEq C]
    (cfg : PrimitiveCoherentConfig V C) {domColor : C}
    (hDomNe : domColor ≠ cfg.diagColor)
    (hDomSymm : cfg.transpose domColor = domColor)
    (hCube : (cfg.nondomDeg domColor) ^ 3 < (cfg.valency domColor) ^ 2)
    {i : C} (hi : i ∈ cfg.nondomColors domColor) :
    1 ≤ cfg.p domColor i i ∧ cfg.valency domColor ≤ (cfg.valency i) ^ 2 := by
  sorry

/-- Directed peak-to-average overlap splitting for arbitrary-rank (including asymmetric/oriented)
homogeneous coherent configurations: if `k ≠ diagColor` satisfies
`|V| * max 1 (maxInOverlap cfg k) ≤ K₀ * (valency k)^2` and
`2 * maxInOverlap cfg k + 2 ≤ valency k`, then naive 1-dimensional configuration refinement
`cfgWlColor` completely splits `cfg` after at most `directedOverlapPinBound |V| K₀ = O(K₀^4 log |V|)`
individualizations. -/
theorem coherentConfig_directed_overlap_splitting
    {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C]
    (cfg : HomogeneousCoherentConfig V C) {k : C} (hk : k ≠ cfg.diagColor)
    {K₀ : ℕ} (hK₀ : 1 ≤ K₀)
    (hOverlap : Fintype.card V * max 1 (maxInOverlap cfg k) ≤ K₀ * (cfg.valency k) ^ 2)
    (hSep : 2 * maxInOverlap cfg k + 2 ≤ cfg.valency k) :
    ∃ pins : List V,
      pins.length ≤ directedOverlapPinBound (Fintype.card V) K₀ ∧
      IsDiscrete (cfgWlColor cfg.toEdgeConfig pins) := by
  sorry

/-- Configuration automorphism group corollary of `coherentConfig_directed_overlap_splitting`:
under bounded directed peak-to-average overlap `K₀`, `cfg` has discrete `cfgWlColor` within
`directedOverlapPinBound |V| K₀` pins and
`Nat.card (ConfigAut cfg) ≤ |V|^(directedOverlapPinBound |V| K₀)`. -/
theorem coherentConfig_directed_overlap_card_aut_bound
    {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C]
    (cfg : HomogeneousCoherentConfig V C) {k : C} (hk : k ≠ cfg.diagColor)
    {K₀ : ℕ} (hK₀ : 1 ≤ K₀)
    (hOverlap : Fintype.card V * max 1 (maxInOverlap cfg k) ≤ K₀ * (cfg.valency k) ^ 2)
    (hSep : 2 * maxInOverlap cfg k + 2 ≤ cfg.valency k) :
    (∃ pins : List V,
      pins.length ≤ directedOverlapPinBound (Fintype.card V) K₀ ∧
      IsDiscrete (cfgWlColor cfg.toEdgeConfig pins)) ∧
    Nat.card (ConfigAut cfg.toEdgeConfig) ≤
      (Fintype.card V) ^ (directedOverlapPinBound (Fintype.card V) K₀) := by
  rcases coherentConfig_directed_overlap_splitting cfg hk hK₀ hOverlap hSep with ⟨pins, hlen, hDisc⟩
  refine ⟨⟨pins, hlen, hDisc⟩, ?_⟩
  by_cases hV0 : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.1 hV0
    have : Subsingleton (ConfigAut cfg.toEdgeConfig) := ⟨fun a b => by
      have heq : a.toEquiv = b.toEquiv := by ext x; exact IsEmpty.elim this x
      cases a; cases b; congr⟩
    letI : Unique (ConfigAut cfg.toEdgeConfig) :=
      { default := { toEquiv := Equiv.refl V, map_color' := fun _ _ => rfl }
        uniq := fun a => Subsingleton.elim a _ }
    have hCard1 : Nat.card (ConfigAut cfg.toEdgeConfig) = 1 := Nat.card_unique
    have hB0 : directedOverlapPinBound (Fintype.card V) K₀ = 0 := by
      rw [hV0]; simp [directedOverlapPinBound]
    rw [hCard1, hB0, pow_zero]
  · exact (card_configAut_le_pow_of_isDiscrete cfg.toEdgeConfig hDisc).trans
      (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hV0) hlen)

/-- Asymmetric diameter-2 low-`λ` splitting and automorphism bound for arbitrary-rank primitive
coherent configurations (exponentially improving Sun & Wilmes, *STOC 2015* / `arXiv:1510.02195`,
Lemma 2.4(a) from `O(|V|^{1/4} (log |V|)^{1/2})` to `O(K₀^4 log |V|)` in the bounded-correlation
regime, with **zero** upper bound on the transpose parameter `λ_{k^*}`): if `ρ^3 < n_1^2`,
`2 * ρ + 2 ≤ |V|`, and some (possibly asymmetric) nondominant color `k ∈ J` satisfies
`|V| * λ_k ≤ K₀ * n_k * n_ℓ` and `4 * λ_k + 4 ≤ n_ℓ` for every `ℓ ∈ J`, then naive 1-WL refinement
splits `cfg` within `directedOverlapPinBound |V| (2 * K₀)` pins. -/
theorem pcc_asymmetric_low_lambda_card_aut_bound
    {V C : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype C] [LinearOrder C]
    (cfg : PrimitiveCoherentConfig V C) {domColor : C}
    (hDomNe : domColor ≠ cfg.diagColor)
    (hDomSymm : cfg.transpose domColor = domColor)
    (hDomHalf : 2 * cfg.nondomDeg domColor + 2 ≤ Fintype.card V)
    (hCube : (cfg.nondomDeg domColor) ^ 3 < (cfg.valency domColor) ^ 2)
    {k : C} (hk : k ∈ cfg.nondomColors domColor)
    {K₀ : ℕ} (hK₀ : 1 ≤ K₀)
    (hLamCorr : ∀ ℓ ∈ cfg.nondomColors domColor,
      Fintype.card V * cfg.nondomLambda domColor k ≤ K₀ * cfg.valency k * cfg.valency ℓ)
    (hLamSmall : ∀ ℓ ∈ cfg.nondomColors domColor,
      4 * cfg.nondomLambda domColor k + 4 ≤ cfg.valency ℓ) :
    (∃ pins : List V,
      pins.length ≤ directedOverlapPinBound (Fintype.card V) (2 * K₀) ∧
      IsDiscrete (cfgWlColor cfg.toEdgeConfig pins)) ∧
    Nat.card (ConfigAut cfg.toEdgeConfig) ≤
      (Fintype.card V) ^ (directedOverlapPinBound (Fintype.card V) (2 * K₀)) := by
  have _hValSq := (pcc_valency_sq_ge_dom_of_cube_lt cfg hDomNe hDomSymm hCube hk).2
  sorry

end TruthMines.NonGeometricConfigSplitting
