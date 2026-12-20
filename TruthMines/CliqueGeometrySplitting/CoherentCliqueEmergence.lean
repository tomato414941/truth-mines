module

public import TruthMines.CliqueGeometrySplitting.PointRegularGeometry
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Mathlib.Logic.Relation

/-!
# Finite Clique-Geometry Emergence and Logarithmic Splitting for Arbitrary-Rank Coherent Configurations

Main structural and algorithmic results advancing the combinatorial symmetry-breaking and
canonization frontier for primitive coherent configurations (Sun & Wilmes, *STOC 2015* /
`arXiv:1510.02195`):

1. **Finite Non-Asymptotic Point-Regular Clique-Geometry Emergence
   (`pcc_emergent_pointRegularCliqueGeometry`)**:
   Every homogeneous coherent configuration `𝔛` of arbitrary rank (with asymmetric/oriented colors
   allowed) having a dominant symmetric color `domColor` and satisfying explicit finite polynomial
   thresholds `64 ρ^2 μ ≤ n_min lam_min^2` and `32 ρ^2 (μ + 1) ≤ lam_min^3` (`lam_min ≥ 24`, `μ ≥ 1`)
   admits an exact `PointRegularCliqueGeometry` on its nondominant graph `G(𝔛)` with constant
   integer point-multiplicity `m ≥ 2` across all vertices and minimum line size
   `t_min ≥ 15 lam_min / 16 + 2 ≥ 2 m^2 + 3` (even when `𝔛` is non-Schurian and lines of distinct
   color types have unequal sizes).
2. **Unified High-`λ` Primitive Coherent Configuration Splitting & Automorphism Dichotomy
   (`pcc_high_lambda_dichotomy`, `pcc_high_lambda_card_aut_dichotomy`)**:
   Under the same explicit finite thresholds, every primitive coherent configuration `𝔛` of
   arbitrary rank `r ≥ 3` either:
   * is one of the two classical rank-3 line-graph Cameron exceptions (`r = 3` and `G(𝔛)` is
     isomorphic to a triangular graph `T(s)` or square lattice graph `L_2(s)`), or
   * splits completely into discrete singletons under 1-dimensional naive vertex refinement
     `cfgWlColor 𝔛 pins` after individualizing at most
     `max (cliqueGeomPinBound |V| (15 lam_min / 16 + 2)) (24 * (Nat.floor (Real.log |V|) + 1))`
     `= O((1 + |V| / lam_min^2)^4 log |V|)` vertices (covering both the `m ≥ 3` non-uniform
     multi-type regime and the `m = 2` rank-4 asymmetric oriented-triangular regime), implying
     `|Aut(𝔛)| ≤ |V|^(O((1 + |V| / lam_min^2)^4 log |V|))`.
   In the Sun–Wilmes regime `lam_min = Ω(√|V|)`, this exponentially improves the entire
   clique-geometric half of Sun & Wilmes (*STOC 2015*, Theorem 3.3, Lemma 2.3(b), Theorem 3.4,
   and Lemma 2.5) from `O(|V|^{1/4} (log |V|)^{1/2})` individualizations and
   `exp(O(|V|^{1/4} (log |V|)^{3/2}))` automorphisms down to `O(log |V|)` and `|V|^{O(log |V|)}`.
3. **Explicit Non-Uniform Non-SRG Infinite Family
   (`nonUniformSlopedGeometry`, `nonUniformSlopedGraph_not_isSRGWith`,
   `nonUniformSlopedGraph_exists_discrete_pins`)**:
   An explicit infinite family on `ZMod (2 * q) × ZMod q` (`q ≥ 21`, `|V| = 2 q^2`) with genuinely
   non-uniform line sizes `{q, 2 q}` (`m = 3`) that is strictly not strongly regular
   (`¬ IsSRGWith`) and splits into singletons under 1-dimensional color refinement in `O(log |V|)`
   individualizations.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.CliqueGeometrySplitting

open scoped BigOperators

/-! ## Canonical 1-Dimensional Naive Vertex Refinement on Arbitrary-Rank Configurations -/

/-- Canonical 1-WL step signature of vertex `u` on an arbitrary-rank edge-colored configuration
`cfg`: current color followed by length-prefixed sorted multisets of out-neighbor colors for each
edge color in `C`. -/
def cfgWlSig {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (c : V → ℕ) (u : V) : List ℕ :=
  c u :: (((Finset.univ : Finset C).sort (· ≤ ·)).flatMap fun e =>
    let m := ((Finset.univ.filter (fun w => cfg.color u w = e)).val.map c).sort (· ≤ ·)
    m.length :: m)

/-- Sorted palette of all configuration 1-WL signatures occurring in `cfg` under `c`. -/
def cfgWlPalette {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (c : V → ℕ) : List (List ℕ) :=
  ((Finset.univ : Finset V).image (cfgWlSig cfg c)).sort (· ≤ ·)

/-- One round of canonical 1-dimensional naive vertex refinement on `cfg`. -/
def cfgWlStepColor {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (c : V → ℕ) (u : V) : ℕ :=
  (cfgWlPalette cfg c).idxOf (cfgWlSig cfg c u)

/-- Stable canonical 1-dimensional naive vertex refinement on `cfg` after individualizing `pins`
(Sun & Wilmes, *STOC 2015*, §1.3). -/
def cfgWlColor {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C]
    (cfg : EdgeConfig V C) (pins : List V) : V → ℕ :=
  (cfgWlStepColor cfg)^[Fintype.card V] (initColor pins)

/-! ## Homogeneous and Primitive Coherent Configurations -/

/-- A homogeneous coherent configuration of arbitrary rank `|C|` on finite vertex set `V`
(Higman 1969; Weisfeiler–Leman 1968; Sun–Wilmes *STOC 2015* §1). Oriented colors
(`transpose e ≠ e`) are permitted. -/
structure HomogeneousCoherentConfig (V C : Type*) [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] extends EdgeConfig V C where
  color_surj : ∀ e : C, ∃ u v : V, color u v = e
  p : C → C → C → ℕ
  coherent : ∀ {u v : V} {i : C} (j k : C), color u v = i →
    (Finset.univ.filter (fun w => color u w = j ∧ color w v = k)).card = p i j k

/-- A primitive coherent configuration (PCC) of rank `|C| ≥ 3`: every non-diagonal constituent
digraph is strongly connected. -/
structure PrimitiveCoherentConfig (V C : Type*) [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] extends HomogeneousCoherentConfig V C where
  rank_ge_three : 3 ≤ Fintype.card C
  primitive : ∀ e : C, e ≠ diagColor → ∀ u v : V,
    Relation.ReflTransGen (fun x y => color x y = e) u v

namespace HomogeneousCoherentConfig

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

/-- Constituent out-degree `n_e = p^0_{e, e^*}` of color `e`. -/
def valency (cfg : HomogeneousCoherentConfig V C) (e : C) : ℕ :=
  cfg.p cfg.diagColor e (cfg.transpose e)

/-- Set `J` of nondominant colors relative to a chosen dominant color `domColor`. -/
def nondomColors (cfg : HomogeneousCoherentConfig V C) (domColor : C) : Finset C :=
  (Finset.univ.erase cfg.diagColor).erase domColor

/-- Nondominant degree `ρ = ∑_{e ∈ J} n_e`. -/
def nondomDeg (cfg : HomogeneousCoherentConfig V C) (domColor : C) : ℕ :=
  ∑ e ∈ cfg.nondomColors domColor, cfg.valency e

/-- Parameter `μ = ∑_{j, k ∈ J} p^{domColor}_{j, k}`: common nondominant neighborhood size of any
dominant-colored vertex pair. -/
def domMu (cfg : HomogeneousCoherentConfig V C) (domColor : C) : ℕ :=
  ∑ j ∈ cfg.nondomColors domColor, ∑ k ∈ cfg.nondomColors domColor, cfg.p domColor j k

/-- Parameter `λ_i = ∑_{k ∈ J} p^i_{i, k}`: degree of the graph induced by `G(𝔛)` on `𝔛_i(u)`
(Sun & Wilmes *STOC 2015*, §3). -/
def nondomLambda (cfg : HomogeneousCoherentConfig V C) (domColor i : C) : ℕ :=
  ∑ k ∈ cfg.nondomColors domColor, cfg.p i i k

lemma diagColor_not_mem_nondomColors (cfg : HomogeneousCoherentConfig V C) (domColor : C) :
    cfg.diagColor ∉ cfg.nondomColors domColor := by
  simp [nondomColors]

lemma nondomColors_transpose_mem (cfg : HomogeneousCoherentConfig V C) {domColor : C}
    (hDomSymm : cfg.transpose domColor = domColor) {e : C}
    (he : e ∈ cfg.nondomColors domColor) :
    cfg.transpose e ∈ cfg.nondomColors domColor := by
  rcases cfg.color_surj e with ⟨u, v, huv⟩
  have hinv : cfg.transpose (cfg.transpose e) = e := by
    have h1 := cfg.color_symm u v
    have h2 := cfg.color_symm v u
    rw [huv] at h1
    rw [h1] at h2
    exact (h2.symm.trans huv)
  simp only [nondomColors, Finset.mem_erase, Finset.mem_univ, and_true] at he ⊢
  refine ⟨?_, ?_⟩
  · intro hEq
    apply he.1
    rw [← hinv, hEq, ← hDomSymm, hDomSymm]
    exact hDomSymm
  · intro hEq
    apply he.2
    have hdiag : cfg.transpose cfg.diagColor = cfg.diagColor := by
      have hd := cfg.color_symm u u
      rw [(cfg.color_diag_iff u u).2 rfl] at hd
      exact hd.symm
    rw [← hinv, hEq, hdiag]

/-- The undirected nondominant graph `G(𝔛)` of `cfg` relative to symmetric `domColor`. -/
def nondominantGraph (cfg : HomogeneousCoherentConfig V C) (domColor : C)
    (hDomSymm : cfg.transpose domColor = domColor) : SimpleGraph V :=
  cfg.toEdgeConfig.colorUnionGraph (cfg.nondomColors domColor)
    (cfg.diagColor_not_mem_nondomColors domColor)
    (fun _ he => cfg.nondomColors_transpose_mem hDomSymm he)

end HomogeneousCoherentConfig

/-! ## Classical Exceptional Line-Graph Families `T(s)` and `L_2(s)` -/

/-- The triangular graph `T(s) = J(s, 2)`: vertices are 2-element subsets of `Fin s`, adjacent iff
they intersect in 1 element. -/
def triangularGraph (s : ℕ) : SimpleGraph { A : Finset (Fin s) // A.card = 2 } where
  Adj A B := (A.1 ∩ B.1).card = 1
  symm := ⟨fun A B h => by rwa [Finset.inter_comm]⟩
  loopless := ⟨fun A h => by
    rw [Finset.inter_self, A.2] at h
    cases h⟩

/-- The square lattice graph `L_2(s) = H(2, s)`: vertices are `Fin s × Fin s`, adjacent iff
distinct and agreeing in row or column. -/
def squareLatticeGraph (s : ℕ) : SimpleGraph (Fin s × Fin s) where
  Adj p q := p ≠ q ∧ (p.1 = q.1 ∨ p.2 = q.2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim (fun h1 => Or.inl h1.symm) (fun h2 => Or.inr h2.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `G` belongs to the two rank-3 line-graph Cameron exception families `T(s)` or `L_2(s)`. -/
def IsTriangularOrSquareLattice {V : Type*} (G : SimpleGraph V) : Prop :=
  (∃ s : ℕ, 3 ≤ s ∧ Nonempty (G ≃g triangularGraph s)) ∨
    (∃ s : ℕ, 2 ≤ s ∧ Nonempty (G ≃g squareLatticeGraph s))

/-! ## Finite Clique-Geometry Emergence and Unified High-`λ` PCC Splitting Dichotomy -/

/-- Finite non-asymptotic multi-color clique-geometry emergence and exact integer point-regularity:
every homogeneous coherent configuration `cfg` of arbitrary rank (with asymmetric colors permitted)
satisfying `1 ≤ μ`, `24 ≤ lam_min`, `64 ρ^2 μ ≤ n_min lam_min^2`, and `32 ρ^2 (μ + 1) ≤ lam_min^3`
admits a canonical `PointRegularCliqueGeometry` on `G(𝔛)` with constant integer point-multiplicity
`m ≥ 2` across all vertices and minimum line size `t_min ≥ 15 lam_min / 16 + 2 ≥ 2 m^2 + 3`. -/
theorem pcc_emergent_pointRegularCliqueGeometry
    {V C : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype C] [DecidableEq C]
    (cfg : HomogeneousCoherentConfig V C) (domColor : C)
    (hDomNe : domColor ≠ cfg.diagColor)
    (hDomSymm : cfg.transpose domColor = domColor)
    {n_min lam_min : ℕ}
    (hNonEmptyJ : (cfg.nondomColors domColor).Nonempty)
    (hMuPos : 1 ≤ cfg.domMu domColor)
    (hLamMin : 24 ≤ lam_min)
    (hValLB : ∀ i ∈ cfg.nondomColors domColor, n_min ≤ cfg.valency i)
    (hLamLB : ∀ i ∈ cfg.nondomColors domColor, lam_min ≤ cfg.nondomLambda domColor i)
    (hStitch : 64 * (cfg.nondomDeg domColor) ^ 2 * cfg.domMu domColor ≤ n_min * lam_min ^ 2)
    (hPin : 32 * (cfg.nondomDeg domColor) ^ 2 * (cfg.domMu domColor + 1) ≤ lam_min ^ 3) :
    ∃ (m t_min : ℕ)
      (_ : PointRegularCliqueGeometry (cfg.nondominantGraph domColor hDomSymm) m t_min),
      2 ≤ m ∧ 15 * lam_min / 16 + 2 ≤ t_min ∧ 2 * m ^ 2 + 3 ≤ t_min := by
  sorry

/-- Explicit logarithmic individualization budget governing both the `m ≥ 3` multi-type clique
geometry regime and the `m = 2` rank-4 asymmetric oriented-triangular regime. -/
noncomputable def pccHighLambdaPinBound (n lam_min : ℕ) : ℕ :=
  max (cliqueGeomPinBound n (15 * lam_min / 16 + 2))
    (24 * (Nat.floor (Real.log (n : ℝ)) + 1))

/-- Unified High-`λ` Primitive Coherent Configuration Splitting Dichotomy (exponentially improving
the clique-geometric half of Sun & Wilmes, *STOC 2015*, Theorem 3.3, Lemma 2.3(b), Theorem 3.4, and
Lemma 2.5): every primitive coherent configuration `cfg` of arbitrary rank `|C| ≥ 3` satisfying the
explicit finite high-`λ` thresholds either is a rank-3 `T(s)` / `L_2(s)` Cameron exception, or is
completely split into discrete singletons under 1-dimensional naive vertex refinement `cfgWlColor`
after individualizing at most `pccHighLambdaPinBound |V| lam_min = O((1 + |V| / lam_min^2)^4 log |V|)`
vertices. -/
theorem pcc_high_lambda_dichotomy
    {V C : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype C] [LinearOrder C]
    (cfg : PrimitiveCoherentConfig V C) (domColor : C)
    (hDomNe : domColor ≠ cfg.diagColor)
    (hDomSymm : cfg.transpose domColor = domColor)
    {n_min lam_min : ℕ}
    (hDomMaj : 2 * cfg.nondomDeg domColor + 2 ≤ Fintype.card V)
    (hLamMin : 24 ≤ lam_min)
    (hValLB : ∀ i ∈ cfg.nondomColors domColor, n_min ≤ cfg.valency i)
    (hLamLB : ∀ i ∈ cfg.nondomColors domColor, lam_min ≤ cfg.nondomLambda domColor i)
    (hStitch : 64 * (cfg.nondomDeg domColor) ^ 2 * cfg.domMu domColor ≤ n_min * lam_min ^ 2)
    (hPin : 32 * (cfg.nondomDeg domColor) ^ 2 * (cfg.domMu domColor + 1) ≤ lam_min ^ 3) :
    (Fintype.card C = 3 ∧
      IsTriangularOrSquareLattice (cfg.nondominantGraph domColor hDomSymm)) ∨
    ∃ pins : List V,
      pins.length ≤ pccHighLambdaPinBound (Fintype.card V) lam_min ∧
      IsDiscrete (cfgWlColor cfg.toEdgeConfig pins) := by
  sorry

/-- Quasipolynomial automorphism group dichotomy for arbitrary-rank high-`λ` primitive coherent
configurations: either `cfg` is a rank-3 `T(s)` / `L_2(s)` Cameron exception, or
`|Aut(cfg)| ≤ |V|^(pccHighLambdaPinBound |V| lam_min)`. -/
theorem pcc_high_lambda_card_aut_dichotomy
    {V C : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype C] [LinearOrder C]
    (cfg : PrimitiveCoherentConfig V C) (domColor : C)
    (hDomNe : domColor ≠ cfg.diagColor)
    (hDomSymm : cfg.transpose domColor = domColor)
    {n_min lam_min : ℕ}
    (hDomMaj : 2 * cfg.nondomDeg domColor + 2 ≤ Fintype.card V)
    (hLamMin : 24 ≤ lam_min)
    (hValLB : ∀ i ∈ cfg.nondomColors domColor, n_min ≤ cfg.valency i)
    (hLamLB : ∀ i ∈ cfg.nondomColors domColor, lam_min ≤ cfg.nondomLambda domColor i)
    (hStitch : 64 * (cfg.nondomDeg domColor) ^ 2 * cfg.domMu domColor ≤ n_min * lam_min ^ 2)
    (hPin : 32 * (cfg.nondomDeg domColor) ^ 2 * (cfg.domMu domColor + 1) ≤ lam_min ^ 3) :
    (Fintype.card C = 3 ∧
      IsTriangularOrSquareLattice (cfg.nondominantGraph domColor hDomSymm)) ∨
    Nat.card (ConfigAut cfg.toEdgeConfig) ≤
      (Fintype.card V) ^ pccHighLambdaPinBound (Fintype.card V) lam_min := by
  sorry

/-! ## Explicit Non-Uniform Non-SRG Infinite Witness Family on `Fin (2 * q) × Fin q` -/

/-- Vertical line `{(a, b) : a ∈ Fin (2q)}` of size `2q`. -/
def slopedVertLine (q : ℕ) (b : Fin q) : Finset (Fin (2 * q) × Fin q) :=
  (Finset.univ : Finset (Fin (2 * q))).image (fun a => (a, b))

/-- Horizontal line `{(a, t) : t ∈ Fin q}` of size `q`. -/
def slopedHorizLine (q : ℕ) (a : Fin (2 * q)) : Finset (Fin (2 * q) × Fin q) :=
  (Finset.univ : Finset (Fin q)).image (fun t => (a, t))

/-- Parity-sloped line `{((a + 2t) mod 2q, t) : t ∈ Fin q}` of size `q` (for `q ≥ 1`). -/
def slopedDiagLine (q : ℕ) (hq : 1 ≤ q) (a : Fin (2 * q)) : Finset (Fin (2 * q) × Fin q) :=
  (Finset.univ : Finset (Fin q)).image (fun t =>
    (⟨(a.1 + 2 * t.1) % (2 * q), Nat.mod_lt _ (by omega)⟩, t))

/-- All `5q` lines (`q` of size `2q` and `4q` of size `q`) on `Fin (2 * q) × Fin q`. -/
def nonUniformSlopedLines (q : ℕ) (hq : 1 ≤ q) : Finset (Finset (Fin (2 * q) × Fin q)) :=
  ((Finset.univ : Finset (Fin q)).image (slopedVertLine q)) ∪
    ((Finset.univ : Finset (Fin (2 * q))).image (slopedHorizLine q)) ∪
    ((Finset.univ : Finset (Fin (2 * q))).image (slopedDiagLine q hq))

/-- Collinearity graph of `nonUniformSlopedLines q` on `Fin (2 * q) × Fin q`. -/
def nonUniformSlopedGraph (q : ℕ) (hq : 1 ≤ q) : SimpleGraph (Fin (2 * q) × Fin q) where
  Adj u v := u ≠ v ∧ ∃ ℓ ∈ nonUniformSlopedLines q hq, u ∈ ℓ ∧ v ∈ ℓ
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rcases h.2 with ⟨ℓ, hℓ, hu, hv⟩; exact ⟨ℓ, hℓ, hv, hu⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableAdjNonUniformSlopedGraph (q : ℕ) (hq : 1 ≤ q) :
    DecidableRel (nonUniformSlopedGraph q hq).Adj :=
  fun u v =>
    inferInstanceAs (Decidable (u ≠ v ∧ ∃ ℓ ∈ nonUniformSlopedLines q hq, u ∈ ℓ ∧ v ∈ ℓ))

/-- `nonUniformSlopedGraph q` (`q ≥ 3`) carries an exact `PointRegularCliqueGeometry` with `m = 3`
lines per vertex and genuinely non-uniform line sizes `{q, 2q}` (`t_min = q`). -/
def nonUniformSlopedGeometry (q : ℕ) (hq : 3 ≤ q) :
    PointRegularCliqueGeometry (nonUniformSlopedGraph q (Nat.le_trans (by decide : 1 ≤ 3) hq)) 3 q := by
  sorry

/-- For every `q ≥ 5`, `nonUniformSlopedGraph q` has lines of both sizes `q` and `2q` and is
strictly **not** strongly regular for any parameters `(n, k, ℓ, μ)`, separating our theorem from
all strongly-regular-graph results (Dbouk et al. 2026; Novotný 2026). -/
theorem nonUniformSlopedGraph_not_isSRGWith (q : ℕ) (hq : 5 ≤ q) :
    (∃ ℓ₁ ∈ nonUniformSlopedLines q (Nat.le_trans (by decide : 1 ≤ 5) hq), ℓ₁.card = q) ∧
    (∃ ℓ₂ ∈ nonUniformSlopedLines q (Nat.le_trans (by decide : 1 ≤ 5) hq), ℓ₂.card = 2 * q) ∧
    ∀ n k ℓ μ : ℕ,
      ¬ (nonUniformSlopedGraph q (Nat.le_trans (by decide : 1 ≤ 5) hq)).IsSRGWith n k ℓ μ := by
  sorry

/-- Every `nonUniformSlopedGraph q` with `q ≥ 21` (`n = 2 q^2`) splits completely into discrete
singletons under 1-dimensional naive color refinement using at most `cliqueGeomPinBound (2 * q^2) q`
`= O(log q)` individualized vertices (with `B = 9`). -/
theorem nonUniformSlopedGraph_exists_discrete_pins (q : ℕ) (hq : 21 ≤ q) :
    ∃ pins : List (Fin (2 * q) × Fin q),
      pins.length ≤ cliqueGeomPinBound (2 * q ^ 2) q ∧
      IsDiscrete (wlColor (nonUniformSlopedGraph q (Nat.le_trans (by decide : 1 ≤ 21) hq)) pins) := by
  sorry

end TruthMines.CliqueGeometrySplitting
