module

public import TruthMines.CliqueGeometrySplitting.Defs
public import TruthMines.CliqueGeometrySplitting.ListProgress

/-!
# Decoupled 3-Pin Logarithmic Splitting for Non-Uniform Point-Regular Clique Geometries

Logarithmic naive 1-dimensional color-refinement splitting, quasipolynomial automorphism bounds,
and complete combinatorial canonical forms for point-regular partial linear spaces (clique
geometries) with **arbitrary non-uniform line sizes** `|ℓ| ≥ t_min ≥ 2 m^2 + 3` and `m ≥ 3` lines
per vertex:

* Unlike uniform nets or Steiner 2-designs (where all lines have identical size `t`, so a uniform
  random edge samples lines uniformly and vertices uniformly simultaneously), multi-type clique
  geometries arising on general coherent configurations have unequal line sizes `t_1 < t_2 < ...`,
  so random-edge sampling biases lines by `|ℓ|^2` while uniform-line sampling biases vertices.
* Decoupling the restriction pin `y₀ ~ Unif(V)` (with uniform label `n / t_min` on lines through
  `y₀`) from the transfer pins `(x₀, x₁)` drawn uniformly among ordered pairs of distinct vertices
  on a uniformly random line `ℓ₀ ~ Unif(L)`, together with the universal incidence lower bound
  `1 + (m - 1) |ℓ| ≤ |L|` and `η = (m - 2) / |L|`, eliminates all upper-bound dependence on
  `t_max = max_{ℓ ∈ L} |ℓ|`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.CliqueGeometrySplitting

/-- A point-regular clique geometry (collinearity graph of a point-regular partial linear space)
on a simple graph `G` with `m` lines through every vertex and minimum line size `t_min`, allowing
arbitrary non-uniform line sizes across `lines`. -/
structure PointRegularCliqueGeometry {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m t_min : ℕ) where
  lines : Finset (Finset V)
  line_card_ge : ∀ ℓ ∈ lines, t_min ≤ ℓ.card
  edge_iff_unique_line : ∀ u v : V, u ≠ v →
    (G.Adj u v ↔ ∃! ℓ, ℓ ∈ lines ∧ u ∈ ℓ ∧ v ∈ ℓ)
  point_deg : ∀ u : V, (lines.filter (fun ℓ => u ∈ ℓ)).card = m

/-- Explicit step-parameter `B = max(3, 9 |V| / (2 t_min^2))` governing decoupled 3-pin list
progress on a non-uniform `PointRegularCliqueGeometry`. -/
noncomputable def cliqueGeomParam (n t_min : ℕ) : ℝ :=
  max 3 (9 * (n : ℝ) / (2 * ((t_min : ℝ) ^ 2)))

/-- Explicit upper bound `3 * (⌊64 B^4 ln(2 B n^3)⌋ + 1)` on the number of individualized vertices
needed for naive 1-dimensional color refinement to completely split `V`. -/
noncomputable def cliqueGeomPinBound (n t_min : ℕ) : ℕ :=
  let B := cliqueGeomParam n t_min
  3 * (Nat.floor (64 * B ^ 4 * Real.log (2 * B * ((n : ℝ) ^ 3))) + 1)

/-- Main non-uniform clique-geometry splitting theorem: for any finite simple graph `G` admitting a
`PointRegularCliqueGeometry G m t_min` with `m ≥ 3` and `t_min ≥ 2 m^2 + 3` (with zero upper bound
on `max_{ℓ ∈ lines} |ℓ|`, zero strong-regularity assumption, and zero transitivity assumption),
there exists a tuple `pins` of at most `cliqueGeomPinBound |V| t_min = O((1 + |V|/t_min^2)^4 log |V|)`
vertices such that 1-dimensional naive color refinement `wlColor G pins` is discrete. -/
theorem pointRegularCliqueGeometry_exists_discrete_pins
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m t_min : ℕ}
    (geom : PointRegularCliqueGeometry G m t_min)
    (hm : 3 ≤ m) (ht : 2 * m ^ 2 + 3 ≤ t_min) :
    ∃ pins : List V,
      pins.length ≤ cliqueGeomPinBound (Fintype.card V) t_min ∧
      IsDiscrete (wlColor G pins) := by
  sorry

/-- Quasipolynomial automorphism group bound `|Aut(G)| ≤ |V|^(cliqueGeomPinBound |V| t_min)` for
any non-uniform `PointRegularCliqueGeometry` with `m ≥ 3` and `t_min ≥ 2 m^2 + 3`. -/
theorem pointRegularCliqueGeometry_card_aut_le
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m t_min : ℕ}
    (geom : PointRegularCliqueGeometry G m t_min)
    (hm : 3 ≤ m) (ht : 2 * m ^ 2 + 3 ≤ t_min) :
    Nat.card (G ≃g G) ≤ (Fintype.card V) ^ cliqueGeomPinBound (Fintype.card V) t_min := by
  rcases pointRegularCliqueGeometry_exists_discrete_pins G geom hm ht with ⟨pins, hlen, hDisc⟩
  calc
    Nat.card (G ≃g G) ≤ (Fintype.card V) ^ pins.length :=
      card_aut_le_pow_of_isDiscrete G hDisc
    _ ≤ (Fintype.card V) ^ cliqueGeomPinBound (Fintype.card V) t_min :=
      Nat.pow_le_pow_right (Fintype.card_pos) hlen

/-- Soundness and completeness of the explicit combinatorial canonical form `canonicalForm · s`
on all graphs admitting a non-uniform `PointRegularCliqueGeometry` with `m ≥ 3` and
`t_min ≥ 2 m^2 + 3`, for any pin budget `s ≥ cliqueGeomPinBound |V| t_min`. -/
theorem pointRegularCliqueGeometry_canonicalForm_complete
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [Nonempty V]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {m t_min s : ℕ}
    (geom : PointRegularCliqueGeometry G m t_min)
    (hm : 3 ≤ m) (ht : 2 * m ^ 2 + 3 ≤ t_min)
    (hs : cliqueGeomPinBound (Fintype.card V) t_min ≤ s) :
    Nonempty (G ≃g H) ↔ canonicalForm G s = canonicalForm H s := by
  rcases pointRegularCliqueGeometry_exists_discrete_pins G geom hm ht with ⟨pins, hlen, hDisc⟩
  exact nonempty_iso_iff_canonicalForm_eq G H (hlen.trans hs) hDisc

end TruthMines.CliqueGeometrySplitting
