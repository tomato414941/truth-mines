module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Definitions and Analytic Dominance Bounds for Locally Sparse Graph Coloring and Reed's Conjecture

Foundational definitions and exact dominance inequalities for the `ReedLocalSparsity` campaign:

* `IsLocallySparse G σ`: standard Molloy–Reed / Hurley–de Joannis de Verclos–Kang local `σ`-sparsity
  of a finite simple graph `G` (every open vertex neighborhood induces at most
  `(1 - σ) * Δ(G) * (Δ(G) - 1) / 2` edges).
* `hjkSaving σ = σ / 2 - σ^(3/2) / 6`: the chromatic saving coefficient of Hurley,
  de Joannis de Verclos, and Kang (`arXiv:2007.07874`, Theorem 1.2).
* `cherrySaving σ = (1 - (1 - σ)^(3/2)) / 3`: the `O(σ²)`-error local-sparsity chromatic saving
  (`σ / 2 - σ² / 8 + O(σ³)`), eliminating the `O(σ^(3/2))` deficit of `hjkSaving σ` relative to
  the first-order baseline `σ / 2`.
* `hjkSaving_lt_cherrySaving`: strict inequality `hjkSaving σ < cherrySaving σ` for every
  `0 < σ < 1`, proved via the exact algebraic factorization
  `((1 - u²)³ / 4) - ((1 - u)⁴ (u + 1/2)²) = (1 - u)³ u² (3 + 5 u) / 4 > 0` for `u = √(1 - σ)`.
* `reed_ratio_strict_margin_on_third_to_one`: uniform margin confirming that on the non-King regime
  `α ∈ [1/3, 1]` (`ω(G) ≤ (2/3)(Δ(G) + 1)`), the Delcourt–Postle critical-graph sparsity
  `σ_DP(α, ζ α) = (1 - α/2 - ζ α)(α - 2 ζ α)` at `ζ = 1281 / 10000 > 1 / 8` satisfies
  `ζ α + 1 / 50000 ≤ cherrySaving (σ_DP(α, ζ α))`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ReedLocalSparsity

/-- A finite simple graph `G` is locally `σ`-sparse (in the sense of Molloy–Reed 1997 and
Hurley–de Joannis de Verclos–Kang, `arXiv:2007.07874`, Section 1) if for every vertex `v`, the
subgraph induced by the open neighborhood `G.neighborSet v` has at most
`(1 - σ) * (Δ(G) * (Δ(G) - 1) / 2)` edges. -/
def IsLocallySparse {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : ℝ) : Prop :=
  ∀ v : V,
    (((G.induce (G.neighborSet v)).edgeFinset.card : ℕ) : ℝ) ≤
      (1 - σ) * ((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 1) / 2)

/-- The chromatic saving function `ε_HJK(σ) = σ / 2 - σ^(3/2) / 6` from Theorem 1.2 of Hurley,
de Joannis de Verclos, and Kang (`arXiv:2007.07874`). -/
noncomputable def hjkSaving (σ : ℝ) : ℝ :=
  σ / 2 - σ ^ ((3 : ℝ) / 2) / 6

/-- The `O(σ²)`-accurate chromatic saving function `ε_new(σ) = (1 - (1 - σ)^(3/2)) / 3`
(`= σ / 2 - σ² / 8 + O(σ³)`), which eliminates the `-σ^(3/2) / 6` error term of `hjkSaving`. -/
noncomputable def cherrySaving (σ : ℝ) : ℝ :=
  (1 - (1 - σ) ^ ((3 : ℝ) / 2)) / 3

/-- The Delcourt–Postle critical-graph local sparsity function
`σ_DP(α, ε) = (1 - α / 2 - ε) * (α - 2 * ε)`. -/
noncomputable def criticalSparsity (α ε : ℝ) : ℝ :=
  (1 - α / 2 - ε) * (α - 2 * ε)

lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  have h32 : ((3 : ℝ) / 2) = (1 : ℝ) / 2 + 1 := by norm_num
  rw [h32, Real.rpow_add_one' hx (by norm_num), Real.sqrt_eq_rpow, mul_comm]

private lemma sq_le_sq_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : x ^ 2 ≤ y ^ 2 := by
  have hy : 0 ≤ y := le_trans hx hxy
  calc
    x ^ 2 = x * x := by ring
    _ ≤ y * y := mul_le_mul hxy hxy hx hy
    _ = y ^ 2 := by ring

private lemma cube_le_cube_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : x ^ 3 ≤ y ^ 3 := by
  have h2 : x ^ 2 ≤ y ^ 2 := sq_le_sq_of_nonneg hx hxy
  calc
    x ^ 3 = x ^ 2 * x := by ring
    _ ≤ y ^ 2 * y := mul_le_mul h2 hxy hx (sq_nonneg y)
    _ = y ^ 3 := by ring

private lemma le_of_sq_le_sq_nonneg {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hnot
  have hgt : y < x := lt_of_not_ge hnot
  have hpos : 0 < (x - y) * (x + y) := mul_pos (sub_pos.mpr hgt) (by linarith)
  have heq : (x - y) * (x + y) = x ^ 2 - y ^ 2 := by ring
  linarith

/-- Strict dominance `hjkSaving σ < cherrySaving σ` across the entire open interval `0 < σ < 1`. -/
theorem hjkSaving_lt_cherrySaving {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    hjkSaving σ < cherrySaving σ := by
  unfold hjkSaving cherrySaving
  have h1mσ_pos : 0 < 1 - σ := sub_pos.mpr hσ1
  have h1mσ_nn : 0 ≤ 1 - σ := le_of_lt h1mσ_pos
  have hσ_nn : 0 ≤ σ := le_of_lt hσ0
  rw [rpow_three_halves_eq_mul_sqrt hσ_nn, rpow_three_halves_eq_mul_sqrt h1mσ_nn]
  set u : ℝ := Real.sqrt (1 - σ)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr h1mσ_pos
  have hu_sq : u ^ 2 = 1 - σ := Real.sq_sqrt h1mσ_nn
  have hσ_eq : σ = 1 - u ^ 2 := by linarith
  have hu_lt_one : u < 1 := by
    nlinarith [hu_pos, hσ0, hσ_eq]
  have h1mu_pos : 0 < 1 - u := sub_pos.mpr hu_lt_one
  have h_lhs_nn : 0 ≤ (1 - u) ^ 2 * (u + 1 / 2) := by positivity
  have h_sq_diff :
      (σ * Real.sqrt σ / 2) ^ 2 - ((1 - u) ^ 2 * (u + 1 / 2)) ^ 2 =
        (1 - u) ^ 3 * u ^ 2 * (3 + 5 * u) / 4 := by
    have hsqrt_sq : (Real.sqrt σ) ^ 2 = σ := Real.sq_sqrt hσ_nn
    calc
      (σ * Real.sqrt σ / 2) ^ 2 - ((1 - u) ^ 2 * (u + 1 / 2)) ^ 2
          = σ ^ 2 * (Real.sqrt σ) ^ 2 / 4 - ((1 - u) ^ 2 * (u + 1 / 2)) ^ 2 := by ring
      _ = σ ^ 3 / 4 - ((1 - u) ^ 2 * (u + 1 / 2)) ^ 2 := by rw [hsqrt_sq]; ring
      _ = (1 - u) ^ 3 * u ^ 2 * (3 + 5 * u) / 4 := by rw [hσ_eq]; ring
  have h_diff_pos : 0 < (σ * Real.sqrt σ / 2) ^ 2 - ((1 - u) ^ 2 * (u + 1 / 2)) ^ 2 := by
    rw [h_sq_diff]
    positivity
  have h_rhs_nn : 0 ≤ σ * Real.sqrt σ / 2 := by
    have hsqrt_pos : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ0
    positivity
  have h_cmp : (1 - u) ^ 2 * (u + 1 / 2) < σ * Real.sqrt σ / 2 := by
    by_contra hnot
    have hge : σ * Real.sqrt σ / 2 ≤ (1 - u) ^ 2 * (u + 1 / 2) := le_of_not_gt hnot
    have hsq : (σ * Real.sqrt σ / 2) ^ 2 ≤ ((1 - u) ^ 2 * (u + 1 / 2)) ^ 2 :=
      sq_le_sq_of_nonneg h_rhs_nn hge
    linarith
  have h_ident :
      (1 - (1 - σ) * u) / 3 - (σ / 2 - σ * Real.sqrt σ / 6) =
        (σ * Real.sqrt σ / 2 - (1 - u) ^ 2 * (u + 1 / 2)) / 3 := by
    rw [hσ_eq]
    ring
  linarith

private lemma concave_subinterval_cube_le {α a b m r : ℝ}
    (hab : a < b) (ha : a ≤ α) (hb : α ≤ b)
    (hfa : m ≤ (1 - 6281 / 10000 * a) * (7438 / 10000 * a))
    (hfb : m ≤ (1 - 6281 / 10000 * b) * (7438 / 10000 * b))
    (hf1 : (1 - 6281 / 10000 * α) * (7438 / 10000 * α) ≤ 1)
    (hr : 0 ≤ r) (hrR : r ≤ 1 - 3 * (1281 / 10000) * b - 3 / 50000)
    (hcube : (1 - m) ^ 3 ≤ r ^ 2) :
    (1 - (1 - 6281 / 10000 * α) * (7438 / 10000 * α)) ^ 3 ≤
      (1 - 3 * (1281 / 10000) * α - 3 / 50000) ^ 2 := by
  set fα : ℝ := (1 - 6281 / 10000 * α) * (7438 / 10000 * α)
  set fa : ℝ := (1 - 6281 / 10000 * a) * (7438 / 10000 * a)
  set fb : ℝ := (1 - 6281 / 10000 * b) * (7438 / 10000 * b)
  have h_ident :
      (b - a) * fα =
        (b - α) * fa + (α - a) * fb +
          (6281 / 10000) * (7438 / 10000) * (b - a) * (α - a) * (b - α) := by
    unfold fα fa fb
    ring
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have h1 : (b - α) * m ≤ (b - α) * fa := mul_le_mul_of_nonneg_left hfa (sub_nonneg.mpr hb)
  have h2 : (α - a) * m ≤ (α - a) * fb := mul_le_mul_of_nonneg_left hfb (sub_nonneg.mpr ha)
  have h3 : 0 ≤ (6281 / 10000 : ℝ) * (7438 / 10000) * (b - a) * (α - a) * (b - α) := by
    have hαa : 0 ≤ α - a := sub_nonneg.mpr ha
    have hbα : 0 ≤ b - α := sub_nonneg.mpr hb
    positivity
  have h_prod : (b - a) * m ≤ (b - a) * fα := by
    have hsum : (b - a) * m = (b - α) * m + (α - a) * m := by ring
    linarith
  have hm_le : m ≤ fα := le_of_mul_le_mul_left h_prod hba_pos
  have h_one_sub : 1 - fα ≤ 1 - m := by linarith
  have h_c1 : (1 - fα) ^ 3 ≤ (1 - m) ^ 3 :=
    cube_le_cube_of_nonneg (sub_nonneg.mpr hf1) h_one_sub
  have h_rR : r ≤ 1 - 3 * (1281 / 10000) * α - 3 / 50000 := by linarith
  have h_r2 : r ^ 2 ≤ (1 - 3 * (1281 / 10000) * α - 3 / 50000) ^ 2 :=
    sq_le_sq_of_nonneg hr h_rR
  exact le_trans (le_trans h_c1 hcube) h_r2

/-- Uniform strict margin for Reed's conjecture at coefficient `ζ = 1281 / 10000 > 1 / 8`:
for every `α ∈ [1/3, 1]`, the critical-graph sparsity `σ = criticalSparsity α (1281 / 10000 * α)`
satisfies `0 < σ < 1` and `(1281 / 10000) * α + 1 / 50000 ≤ cherrySaving σ`. -/
theorem reed_ratio_strict_margin_on_third_to_one {α : ℝ}
    (hα_lo : (1 : ℝ) / 3 ≤ α) (hα_hi : α ≤ 1) :
    0 < criticalSparsity α (1281 / 10000 * α) ∧
    criticalSparsity α (1281 / 10000 * α) < 1 ∧
    (1281 / 10000 : ℝ) * α + 1 / 50000 ≤
      cherrySaving (criticalSparsity α (1281 / 10000 * α)) := by
  set σ : ℝ := criticalSparsity α (1281 / 10000 * α)
  have hσ_def : σ = (1 - 6281 / 10000 * α) * (7438 / 10000 * α) := by
    unfold σ criticalSparsity
    ring
  have hσ_pos : 0 < σ := by
    rw [hσ_def]
    exact mul_pos (by linarith) (by linarith)
  have hσ_lt_one : σ < 1 := by
    rw [hσ_def]
    have h1 : (1 - 6281 / 10000 * α) * (7438 / 10000 * α) < 1 * (7438 / 10000 * α) :=
      mul_lt_mul_of_pos_right (by linarith) (by linarith)
    linarith
  refine ⟨hσ_pos, hσ_lt_one, ?_⟩
  unfold cherrySaving
  have h1mσ_nn : 0 ≤ 1 - σ := by linarith
  rw [rpow_three_halves_eq_mul_sqrt h1mσ_nn]
  have hf1 : (1 - 6281 / 10000 * α) * (7438 / 10000 * α) ≤ 1 := by linarith
  set R : ℝ := 1 - 3 * (1281 / 10000) * α - 3 / 50000
  have hR_nn : 0 ≤ R := by unfold R; linarith
  have h_poly : (1 - σ) ^ 3 ≤ R ^ 2 := by
    rw [hσ_def]
    unfold R
    rcases le_total α (1 / 2) with h1 | h1
    · exact concave_subinterval_cube_le (a := 1 / 3) (b := 1 / 2) (m := 196 / 1000)
        (r := 807 / 1000) (by norm_num) hα_lo h1 (by norm_num) (by norm_num) hf1
        (by norm_num) (by norm_num) (by norm_num)
    · rcases le_total α (9 / 10) with h2 | h2
      · exact concave_subinterval_cube_le (a := 1 / 2) (b := 9 / 10) (m := 255 / 1000)
          (r := 654 / 1000) (by norm_num) h1 h2 (by norm_num) (by norm_num) hf1
          (by norm_num) (by norm_num) (by norm_num)
      · rcases le_total α (98 / 100) with h3 | h3
        · exact concave_subinterval_cube_le (a := 9 / 10) (b := 98 / 100) (m := 280 / 1000)
            (r := 623 / 1000) (by norm_num) h2 h3 (by norm_num) (by norm_num) hf1
            (by norm_num) (by norm_num) (by norm_num)
        · rcases le_total α (998 / 1000) with h4 | h4
          · exact concave_subinterval_cube_le (a := 98 / 100) (b := 998 / 1000)
              (m := 2769 / 10000) (r := 6164 / 10000) (by norm_num) h3 h4 (by norm_num)
              (by norm_num) hf1 (by norm_num) (by norm_num) (by norm_num)
          · exact concave_subinterval_cube_le (a := 998 / 1000) (b := 1)
              (m := 276619 / 1000000) (r := 61564 / 100000) (by norm_num) h4 hα_hi (by norm_num)
              (by norm_num) hf1 (by norm_num) (by norm_num) (by norm_num)
  have h_lhs_sq : ((1 - σ) * Real.sqrt (1 - σ)) ^ 2 = (1 - σ) ^ 3 := by
    calc
      ((1 - σ) * Real.sqrt (1 - σ)) ^ 2 = (1 - σ) ^ 2 * (Real.sqrt (1 - σ)) ^ 2 := by ring
      _ = (1 - σ) ^ 2 * (1 - σ) := by rw [Real.sq_sqrt h1mσ_nn]
      _ = (1 - σ) ^ 3 := by ring
  have h_sq_le : ((1 - σ) * Real.sqrt (1 - σ)) ^ 2 ≤ R ^ 2 := by
    rw [h_lhs_sq]
    exact h_poly
  have h_le_R : (1 - σ) * Real.sqrt (1 - σ) ≤ R :=
    le_of_sq_le_sq_nonneg hR_nn h_sq_le
  unfold R at h_le_R
  linarith

end TruthMines.ReedLocalSparsity
