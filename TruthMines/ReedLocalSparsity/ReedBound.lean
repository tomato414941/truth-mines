/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.ReedLocalSparsity.IteratedNibble
import TruthMines.ReedLocalSparsity.CriticalSparsity

/-!
# Unconditional Bounds on Reed's Conjecture Beyond `1 / 8` and Reed's 1998 `ε`-Theorem

This module combines the priority-sampled semi-random nibble (`IteratedNibble.lean`) with
Delcourt–Postle critical-graph local sparsity and King's maximum-clique transversal peeling
theorem (`CriticalSparsity.lean`) to prove unconditional chromatic-number bounds for finite
simple graphs:

1. **`reed_prioSaving_strict_margin_on_nineteen_hundredths_to_one`**:
   For every `α ∈ [19 / 100, 1]`, the Delcourt–Postle critical sparsity
   `σ = criticalSparsity α ((5001 / 40000) * α)` satisfies `1247 / 10000 ≤ σ < 1` and
   `(5001 / 40000) * α + 1 / 20000 ≤ prioSaving σ`.
2. **`colorable_reed_post_peeling`**:
   There exists `Δ_thr ≥ 16` such that every finite simple graph `G` with
   `3 * G.cliqueNum ≤ 2 * (G.maxDegree + 1)` and `Δ_thr ≤ G.maxDegree` is
   `⌈(34999 / 40000) * (G.maxDegree + 1) + (5001 / 40000) * G.cliqueNum⌉`-colorable.
3. **`reed_bound_five_thousand_one_over_forty_thousand`** (Zero-Additive-Constant Gap Form):
   There exists `g₀ : ℕ` such that every finite simple graph `G` with
   `G.cliqueNum + g₀ ≤ G.maxDegree` satisfies
   `χ(G) ≤ ⌈(34999 / 40000) * (Δ(G) + 1) + (5001 / 40000) * ω(G)⌉`,
   achieving `ζ = 5001 / 40000 = 0.125025 > 1 / 8` (surpassing the `1 / 8` barrier of
   Hurley–de Joannis de Verclos–Kang 2021/2022).
4. **`reed_bound_five_thousand_one_over_forty_thousand_of_clique_ratio`** (Clique-Ratio Form):
   For every `η > 0`, there exists `Δ₀ : ℕ` such that every finite simple graph `G` with
   `Δ₀ ≤ Δ(G)` and `ω(G) ≤ (1 - η) * (Δ(G) + 1)` satisfies
   `χ(G) ≤ ⌈(34999 / 40000) * (Δ(G) + 1) + (5001 / 40000) * ω(G)⌉`.
5. **`reed_bound_five_thousand_one_over_forty_thousand_universal`** (Universal All-Graphs Form):
   There exists `C₀ : ℕ` such that **every** finite simple graph `G` satisfies
   `χ(G) ≤ ⌈(34999 / 40000) * (Δ(G) + 1) + (5001 / 40000) * ω(G)⌉ + C₀`.
6. **`reed_conjecture_epsilon_all_graphs`** (Reed's 1998 Theorem for All Finite Simple Graphs):
   There exists `ε₀ > 0` (`ε₀ ≤ 5001 / 40000`) such that **every** finite simple graph `G`
   satisfies `χ(G) ≤ ⌈(1 - ε₀) * (Δ(G) + 1) + ε₀ * ω(G)⌉` with zero extra hypotheses and
   zero additive constant.
-/

set_option autoImplicit false

namespace TruthMines.ReedLocalSparsity

universe u

/-! ## Section 1: Extended Priority-Saving Margin Across `[19 / 100, 1]` -/

private lemma le_of_sq_le_sq_nonneg_local {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hnot
  have hgt : y < x := lt_of_not_ge hnot
  have hx_pos : 0 < x := lt_of_le_of_lt hy hgt
  have hsq : y ^ 2 < x ^ 2 := by nlinarith
  linarith

private lemma concave_sigma_ge_of_interval {α a b m : ℝ}
    (hab : a < b) (ha : a ≤ α) (hb : α ≤ b)
    (hfa : m ≤ (1 - 25001 / 40000 * a) * (29998 / 40000 * a))
    (hfb : m ≤ (1 - 25001 / 40000 * b) * (29998 / 40000 * b)) :
    m ≤ (1 - 25001 / 40000 * α) * (29998 / 40000 * α) := by
  set s : ℝ := (1 - 25001 / 40000 * α) * (29998 / 40000 * α)
  set fa : ℝ := (1 - 25001 / 40000 * a) * (29998 / 40000 * a)
  set fb : ℝ := (1 - 25001 / 40000 * b) * (29998 / 40000 * b)
  have h_ident :
      (b - a) * s =
        (b - α) * fa + (α - a) * fb +
          (25001 / 40000) * (29998 / 40000) * (b - a) * (α - a) * (b - α) := by
    unfold s fa fb; ring
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have h1 : (b - α) * m ≤ (b - α) * fa := mul_le_mul_of_nonneg_left hfa (sub_nonneg.mpr hb)
  have h2 : (α - a) * m ≤ (α - a) * fb := mul_le_mul_of_nonneg_left hfb (sub_nonneg.mpr ha)
  have h3 : 0 ≤ (25001 / 40000 : ℝ) * (29998 / 40000) * (b - a) * (α - a) * (b - α) := by
    have hαa : 0 ≤ α - a := sub_nonneg.mpr ha
    have hbα : 0 ≤ b - α := sub_nonneg.mpr hb
    positivity
  have h_prod : (b - a) * m ≤ (b - a) * s := by
    have hsum : (b - a) * m = (b - α) * m + (α - a) * m := by ring
    linarith
  exact le_of_mul_le_mul_left h_prod hba_pos

private lemma reedBarrier_subinterval_le_local {α a b m : ℝ}
    (hab : a < b) (ha : a ≤ α) (hb : α ≤ b)
    (hfa : m ≤ (1 - 25001 / 40000 * a) * (29998 / 40000 * a))
    (hfb : m ≤ (1 - 25001 / 40000 * b) * (29998 / 40000 * b))
    (hm0 : 0 ≤ m)
    (hf_half : (1 - 25001 / 40000 * α) * (29998 / 40000 * α) ≤ 1 / 2)
    (hrhs_nn : 0 ≤ (14721251 / 53424000 : ℝ) + (4756249 / 53424000) * m -
      (371 / 4000) * m ^ 2 - (5001 / 40000) * b - 1 / 20000)
    (hcert : (3311 / 12000 : ℝ) ^ 2 * (1 - m) ^ 3 ≤
      ((14721251 / 53424000 : ℝ) + (4756249 / 53424000) * m -
        (371 / 4000) * m ^ 2 - (5001 / 40000) * b - 1 / 20000) ^ 2) :
    (5001 / 40000 : ℝ) * α + 1 / 20000 ≤
      reedBarrierBranch ((1 - 25001 / 40000 * α) * (29998 / 40000 * α)) := by
  set s : ℝ := (1 - 25001 / 40000 * α) * (29998 / 40000 * α)
  have hms : m ≤ s := concave_sigma_ge_of_interval hab ha hb hfa hfb
  have hm_half : m ≤ 1 / 2 := le_trans hms hf_half
  have h_b2_m_le_s : reedBarrierBranch m ≤ reedBarrierBranch s := by
    have ⟨_, hak_lip⟩ := akDensityEnv_sub_bounds hm0 hms (by linarith)
    unfold reedBarrierBranch
    have hsq_ms : s ^ 2 - m ^ 2 ≤ s - m := by
      have : s ^ 2 - m ^ 2 = (s - m) * (s + m) := by ring
      rw [this]
      exact le_trans (mul_le_mul_of_nonneg_left (by linarith : s + m ≤ 1) (sub_nonneg.mpr hms))
        (by linarith)
    linarith
  refine le_trans ?_ h_b2_m_le_s
  unfold reedBarrierBranch
  rw [akDensityEnv_eq_compl_of_le_half hm0 hm_half]
  have h1mm : 0 ≤ 1 - m := by linarith
  rw [rpow_three_halves_eq_mul_sqrt h1mm]
  have hlhs_sq : ((3311 / 12000 : ℝ) * ((1 - m) * Real.sqrt (1 - m))) ^ 2 =
      (3311 / 12000 : ℝ) ^ 2 * (1 - m) ^ 3 := by
    calc ((3311 / 12000 : ℝ) * ((1 - m) * Real.sqrt (1 - m))) ^ 2
        = (3311 / 12000 : ℝ) ^ 2 * (1 - m) ^ 2 * (Real.sqrt (1 - m)) ^ 2 := by ring
      _ = (3311 / 12000 : ℝ) ^ 2 * (1 - m) ^ 3 := by rw [Real.sq_sqrt h1mm]; ring
  have hle_rhs : (3311 / 12000 : ℝ) * ((1 - m) * Real.sqrt (1 - m)) ≤
      (14721251 / 53424000 : ℝ) + (4756249 / 53424000) * m -
        (371 / 4000) * m ^ 2 - (5001 / 40000) * b - 1 / 20000 :=
    le_of_sq_le_sq_nonneg_local hrhs_nn (by rwa [hlhs_sq])
  linarith

/-- Uniform strict margin for `prioSaving` at coefficient `ζ = 5001 / 40000 > 1 / 8` across the
full post-peeling critical-subgraph range `α ∈ [19 / 100, 1]`. -/
theorem reed_prioSaving_strict_margin_on_nineteen_hundredths_to_one {α : ℝ}
    (hα_lo : (19 : ℝ) / 100 ≤ α) (hα_hi : α ≤ 1) :
    (1247 / 10000 : ℝ) ≤ criticalSparsity α (5001 / 40000 * α) ∧
    criticalSparsity α (5001 / 40000 * α) < 1 ∧
    (5001 / 40000 : ℝ) * α + 1 / 20000 ≤
      prioSaving (criticalSparsity α (5001 / 40000 * α)) := by
  set σ : ℝ := criticalSparsity α (5001 / 40000 * α)
  have hσ_def : σ = (1 - 25001 / 40000 * α) * (29998 / 40000 * α) := by
    unfold σ criticalSparsity; ring
  have hσ_lo : (1247 / 10000 : ℝ) ≤ σ := by
    rw [hσ_def]
    exact concave_sigma_ge_of_interval (a := 19 / 100) (b := 1) (m := 1247 / 10000)
      (by norm_num) hα_lo hα_hi (by norm_num) (by norm_num)
  rcases le_total (1 / 3 : ℝ) α with h13 | h13
  · rcases reed_prioSaving_strict_margin_on_third_to_one h13 hα_hi with ⟨_, hlt1, hmarg⟩
    exact ⟨hσ_lo, hlt1, hmarg⟩
  · have hσ_half : (1 - 25001 / 40000 * α) * (29998 / 40000 * α) ≤ 1 / 2 := by
      nlinarith [sq_nonneg (50002 * α - 40000)]
    have hbar : (5001 / 40000 : ℝ) * α + 1 / 20000 ≤ reedBarrierBranch σ := by
      rw [hσ_def]
      exact reedBarrier_subinterval_le_local (a := 19 / 100) (b := 1 / 3) (m := 1247 / 10000)
        (by norm_num) hα_lo h13 (by norm_num) (by norm_num) (by norm_num) hσ_half
        (by norm_num) (by norm_num)
    refine ⟨hσ_lo, by linarith, ?_⟩
    exact le_trans hbar (le_trans (le_max_left _ _) (le_max_right _ _))

/-! ## Section 2: Induced-Subgraph Parameters and Post-Peeling Coloring -/

/-- Every finite simple graph satisfies `G.cliqueNum ≤ G.maxDegree + 1`. -/
lemma cliqueNum_le_maxDegree_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.cliqueNum ≤ G.maxDegree + 1 := by
  rcases Nat.eq_zero_or_pos G.cliqueNum with h0 | hpos
  · omega
  · rcases G.exists_isNClique_cliqueNum with ⟨C, hC⟩
    rcases Finset.card_pos.mp (by rw [hC.card_eq]; exact hpos) with ⟨x, hxC⟩
    have hsub : C.erase x ⊆ G.neighborFinset x := by
      intro y hy
      rcases Finset.mem_erase.mp hy with ⟨hyx, hyC⟩
      exact (G.mem_neighborFinset x y).mpr (hC.isClique hxC hyC hyx.symm)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hxC, G.card_neighborFinset_eq_degree x, hC.card_eq] at h1
    have h2 := G.degree_le_maxDegree x
    omega

/-- Passing to an induced subgraph does not increase `cliqueNum`. -/
lemma cliqueNum_induce_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    (G.induce (S : Set V)).cliqueNum ≤ G.cliqueNum := by
  let H := G.induce (S : Set V)
  rcases H.exists_isNClique_cliqueNum with ⟨C', hC'⟩
  let C : Finset V := C'.image Subtype.val
  have hcard : C.card = H.cliqueNum := by
    rw [Finset.card_image_of_injective C' Subtype.val_injective, hC'.card_eq]
  have hcl : G.IsClique (C : Set V) := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨x', hx', rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨y', hy', rfl⟩
    exact hC'.isClique hx' hy' (fun h => hxy (congrArg Subtype.val h))
  rw [← hcard]
  exact hcl.card_le_cliqueNum

/-- Passing to an induced subgraph does not increase `maxDegree`. -/
lemma maxDegree_induce_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (G.induce (S : Set V)).maxDegree ≤ G.maxDegree := by
  let H := G.induce (S : Set V)
  apply H.maxDegree_le_of_forall_degree_le
  intro x
  have hdeg : H.degree x ≤ (G.neighborFinset x.1).card := by
    rw [← H.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
    intro y hy
    exact (G.mem_neighborFinset x.1 y.1).mpr ((H.mem_neighborFinset x y).mp hy)
  rw [G.card_neighborFinset_eq_degree] at hdeg
  exact le_trans hdeg (G.degree_le_maxDegree x.1)

/-- **Post-Peeling `ζ = 5001 / 40000` Coloring Theorem**:
There exists `Δ_thr ≥ 16` such that every finite simple graph `G` in the post-peeling regime
`3 * G.cliqueNum ≤ 2 * (G.maxDegree + 1)` with `Δ_thr ≤ G.maxDegree` is
`⌈(34999 / 40000) * (G.maxDegree + 1) + (5001 / 40000) * G.cliqueNum⌉`-colorable. -/
theorem colorable_reed_post_peeling :
    ∃ Δ_thr : ℕ, 16 ≤ Δ_thr ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj],
        3 * G.cliqueNum ≤ 2 * (G.maxDegree + 1) →
        Δ_thr ≤ G.maxDegree →
        G.Colorable (Nat.ceil ((34999 / 40000 : ℝ) * ((G.maxDegree : ℝ) + 1) +
          (5001 / 40000 : ℝ) * (G.cliqueNum : ℝ))) := by
  rcases colorable_of_isLocallySparse.{u} (by norm_num : (0 : ℝ) < 1 / 80000) with
    ⟨Δ_nib, hΔ_nib16, hcol_nib⟩
  let Δ_thr : ℕ := 2 * Δ_nib + 1000000
  refine ⟨Δ_thr, by omega, ?_⟩
  intro V _ _ G _ h3 hΔ_ge
  let k₀ : ℕ := Nat.ceil ((34999 / 40000 : ℝ) * ((G.maxDegree : ℝ) + 1) +
    (5001 / 40000 : ℝ) * (G.cliqueNum : ℝ))
  by_contra hnot
  rcases exists_colorCritical_induce G hnot with ⟨S, hcrit⟩
  let H := G.induce (S : Set V)
  have hk₀_le_ΔH : k₀ ≤ H.maxDegree := le_maxDegree_of_isColorCritical hcrit
  have hωH_le : H.cliqueNum ≤ G.cliqueNum := cliqueNum_induce_le G S
  have hΔH_le : H.maxDegree ≤ G.maxDegree := maxDegree_induce_le G S
  have hk₀_real : (34999 / 40000 : ℝ) * ((G.maxDegree : ℝ) + 1) +
      (5001 / 40000 : ℝ) * (G.cliqueNum : ℝ) ≤ (k₀ : ℝ) := Nat.le_ceil _
  have hΔG_real : (2 : ℝ) * (Δ_nib : ℝ) + 1000000 ≤ (G.maxDegree : ℝ) := by
    have h1 : ((2 * Δ_nib + 1000000 : ℕ) : ℝ) ≤ (G.maxDegree : ℝ) := Nat.cast_le.mpr hΔ_ge
    push_cast at h1; exact h1
  have hωG_nn : (0 : ℝ) ≤ (G.cliqueNum : ℝ) := Nat.cast_nonneg _
  have hk₀_le_ΔH_r : (k₀ : ℝ) ≤ (H.maxDegree : ℝ) := Nat.cast_le.mpr hk₀_le_ΔH
  have hΔ_nib_nn : (0 : ℝ) ≤ (Δ_nib : ℝ) := Nat.cast_nonneg _
  have hΔH_ge_nib : Δ_nib ≤ H.maxDegree :=
    Nat.cast_le.mp (by linarith : (Δ_nib : ℝ) ≤ (H.maxDegree : ℝ))
  have hΔH_ge_875k : (874000 : ℝ) ≤ (H.maxDegree : ℝ) := by linarith
  have hΔH_pos : 0 < (H.maxDegree : ℝ) := by linarith
  have hΔH1_pos : 0 < (H.maxDegree : ℝ) + 1 := by linarith
  have hΔH_ge2 : 2 ≤ H.maxDegree := le_trans (by omega : 2 ≤ Δ_nib) hΔH_ge_nib
  let α_H : ℝ := 1 - (H.cliqueNum : ℝ) / ((H.maxDegree : ℝ) + 1)
  let ε_H : ℝ := (5001 / 40000 : ℝ) * α_H
  have hα_hi : α_H ≤ 1 := by
    dsimp only [α_H]
    linarith [div_nonneg (Nat.cast_nonneg H.cliqueNum) (le_of_lt hΔH1_pos)]
  have hα_lo : (19 : ℝ) / 100 ≤ α_H := by
    have h3_r : 3 * (G.cliqueNum : ℝ) ≤ 2 * ((G.maxDegree : ℝ) + 1) := by
      have h1 : ((3 * G.cliqueNum : ℕ) : ℝ) ≤ ((2 * (G.maxDegree + 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr h3
      push_cast at h1; exact h1
    have hωH_r : (H.cliqueNum : ℝ) ≤ (G.cliqueNum : ℝ) := Nat.cast_le.mpr hωH_le
    have h_ratio_mul : (H.cliqueNum : ℝ) ≤ (81 / 100 : ℝ) * ((H.maxDegree : ℝ) + 1) := by
      linarith
    have h_div : (H.cliqueNum : ℝ) / ((H.maxDegree : ℝ) + 1) ≤ 81 / 100 :=
      (div_le_iff₀ hΔH1_pos).mpr h_ratio_mul
    dsimp only [α_H]; linarith
  have hε0 : 0 ≤ ε_H := by dsimp only [ε_H]; linarith
  have h2ε : 2 * ε_H ≤ α_H := by dsimp only [ε_H]; linarith
  have h1mα : (1 - α_H) * ((H.maxDegree : ℝ) + 1) = (H.cliqueNum : ℝ) := by
    dsimp only [α_H]
    rw [sub_sub_cancel, div_mul_cancel₀ _ (ne_of_gt hΔH1_pos)]
  have hk₀_lb : (1 - ε_H) * ((H.maxDegree : ℝ) + 1) ≤ (k₀ : ℝ) := by
    have hid : (1 - ε_H) * ((H.maxDegree : ℝ) + 1) =
        (34999 / 40000 : ℝ) * ((H.maxDegree : ℝ) + 1) +
          (5001 / 40000 : ℝ) * ((1 - α_H) * ((H.maxDegree : ℝ) + 1)) := by
      dsimp only [ε_H]; ring
    rw [hid, h1mα]
    have hΔH_r : (H.maxDegree : ℝ) ≤ (G.maxDegree : ℝ) := Nat.cast_le.mpr hΔH_le
    have hωH_r : (H.cliqueNum : ℝ) ≤ (G.cliqueNum : ℝ) := Nat.cast_le.mpr hωH_le
    linarith
  have hH_sparse :=
    delcourt_postle_critical_sparsity hcrit hΔH_ge2 hε0 h2ε hα_hi (le_of_eq h1mα.symm) hk₀_lb
  set σ_DP : ℝ := criticalSparsity α_H ε_H
  set σ_eff : ℝ := σ_DP - 6 / (H.maxDegree : ℝ)
  rcases reed_prioSaving_strict_margin_on_nineteen_hundredths_to_one hα_lo hα_hi with
    ⟨hσ_lo, hσ_lt1, hσ_marg⟩
  have h6_div_le : 6 / (H.maxDegree : ℝ) ≤ 6 / 874000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hΔH_ge_875k
  have h6_div_nn : 0 ≤ 6 / (H.maxDegree : ℝ) :=
    div_nonneg (by norm_num) (le_of_lt hΔH_pos)
  have hσ_eff_0 : 0 ≤ σ_eff := by dsimp only [σ_eff]; linarith
  have hσ_eff_1 : σ_eff ≤ 1 := by dsimp only [σ_eff]; linarith
  have hlip := prioSaving_lipschitz hσ_eff_0 hσ_eff_1 (by linarith : 0 ≤ σ_DP) (le_of_lt hσ_lt1)
  have hdiff_abs : |σ_eff - σ_DP| = 6 / (H.maxDegree : ℝ) := by
    have heq : σ_eff - σ_DP = -(6 / (H.maxDegree : ℝ)) := by dsimp only [σ_eff]; ring
    rw [heq, abs_neg, abs_of_nonneg h6_div_nn]
  rw [hdiff_abs] at hlip
  have hprio_eff_ge : prioSaving σ_DP - 6 / (H.maxDegree : ℝ) ≤ prioSaving σ_eff := by
    linarith [(abs_le.mp hlip).1]
  have hH_col := hcol_nib H hΔH_ge_nib hσ_eff_0 hσ_eff_1 hH_sparse
  have h_nib_le_k₀ :
      Nat.ceil ((1 - prioSaving σ_eff + 1 / 80000) * (H.maxDegree : ℝ)) ≤ k₀ := by
    apply Nat.ceil_le.mpr
    have hcoef_le : 1 - prioSaving σ_eff + 1 / 80000 ≤
        (1 - ε_H) - 3 / 80000 + 6 / (H.maxDegree : ℝ) := by
      dsimp only [ε_H]; linarith
    have hmul_le : (1 - prioSaving σ_eff + 1 / 80000) * (H.maxDegree : ℝ) ≤
        ((1 - ε_H) - 3 / 80000 + 6 / (H.maxDegree : ℝ)) * (H.maxDegree : ℝ) :=
      mul_le_mul_of_nonneg_right hcoef_le (le_of_lt hΔH_pos)
    have hmul_expand : ((1 - ε_H) - 3 / 80000 + 6 / (H.maxDegree : ℝ)) * (H.maxDegree : ℝ) =
        (1 - ε_H) * (H.maxDegree : ℝ) - (3 / 80000) * (H.maxDegree : ℝ) + 6 := by
      have h6 : (6 / (H.maxDegree : ℝ)) * (H.maxDegree : ℝ) = 6 :=
        div_mul_cancel₀ 6 (ne_of_gt hΔH_pos)
      calc ((1 - ε_H) - 3 / 80000 + 6 / (H.maxDegree : ℝ)) * (H.maxDegree : ℝ)
          = ((1 - ε_H) - 3 / 80000) * (H.maxDegree : ℝ) +
              (6 / (H.maxDegree : ℝ)) * (H.maxDegree : ℝ) := add_mul _ _ _
        _ = (1 - ε_H) * (H.maxDegree : ℝ) - (3 / 80000) * (H.maxDegree : ℝ) + 6 := by
              rw [h6]; ring
    have h1mε_nn : 0 ≤ 1 - ε_H := by dsimp only [ε_H]; linarith
    linarith
  exact hcrit.1 (hH_col.mono h_nib_le_k₀)

/-! ## Section 3: Iterated King Peeling Decomposition -/

private lemma ceil_add_nat_le_ceil {x y : ℝ} {p : ℕ} (hx : 0 ≤ x) (hxy : x + (p : ℝ) ≤ y) :
    Nat.ceil x + p ≤ Nat.ceil y := by
  have hy_le : y ≤ (Nat.ceil y : ℝ) := Nat.le_ceil y
  have hp_le_r : (p : ℝ) ≤ (Nat.ceil y : ℝ) := by linarith
  have hp_le : p ≤ Nat.ceil y := Nat.cast_le.mp hp_le_r
  have hx_le : x ≤ ((Nat.ceil y - p : ℕ) : ℝ) := by
    rw [Nat.cast_sub hp_le]; linarith
  have hc_le : Nat.ceil x ≤ Nat.ceil y - p := Nat.ceil_le.mpr hx_le
  omega

private lemma succ_le_ceil_of_lt {m : ℕ} {y : ℝ} (h : (m : ℝ) < y) :
    m + 1 ≤ Nat.ceil y := by
  have hlt : (m : ℝ) < (Nat.ceil y : ℝ) := lt_of_lt_of_le h (Nat.le_ceil y)
  have hmn : m < Nat.ceil y := Nat.cast_lt.mp hlt
  omega

private theorem exists_king_peeling_summary {Δ_thr : ℕ} (hΔ_thr : 1 ≤ Δ_thr)
    (hpost : ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      3 * G.cliqueNum ≤ 2 * (G.maxDegree + 1) →
      Δ_thr ≤ G.maxDegree →
      G.Colorable (Nat.ceil ((34999 / 40000 : ℝ) * ((G.maxDegree : ℝ) + 1) +
        (5001 / 40000 : ℝ) * (G.cliqueNum : ℝ)))) :
    ∀ (fuel : ℕ) {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      G.cliqueNum ≤ fuel →
      ∃ p d w : ℕ,
        w + p ≤ G.cliqueNum ∧
        d + p ≤ G.maxDegree ∧
        w ≤ d + 1 ∧
        ((d < Δ_thr ∧ G.Colorable (d + 1 + p)) ∨
         (Δ_thr ≤ d ∧ 3 * w ≤ 2 * (d + 1) ∧
          G.Colorable (Nat.ceil ((34999 / 40000 : ℝ) * ((d : ℝ) + 1) +
            (5001 / 40000 : ℝ) * (w : ℝ)) + p))) := by
  intro fuel
  induction fuel with
  | zero =>
      intro V _ _ G _ hω0
      have hω_eq0 : G.cliqueNum = 0 := Nat.eq_zero_of_le_zero hω0
      rcases lt_or_ge G.maxDegree Δ_thr with hlt | hge
      · refine ⟨0, G.maxDegree, G.cliqueNum, by omega, by omega,
          cliqueNum_le_maxDegree_succ G, Or.inl ⟨hlt, ?_⟩⟩
        simpa using colorable_succ_of_degree_le G (fun v => G.degree_le_maxDegree v)
      · refine ⟨0, G.maxDegree, G.cliqueNum, by omega, by omega,
          cliqueNum_le_maxDegree_succ G, Or.inr ⟨hge, by omega, ?_⟩⟩
        simpa using hpost G (by omega) hge
  | succ fuel ih =>
      intro V _ _ G _ hω_fuel
      rcases lt_or_ge G.maxDegree Δ_thr with hlt | hge
      · refine ⟨0, G.maxDegree, G.cliqueNum, by omega, by omega,
          cliqueNum_le_maxDegree_succ G, Or.inl ⟨hlt, ?_⟩⟩
        simpa using colorable_succ_of_degree_le G (fun v => G.degree_le_maxDegree v)
      · rcases le_or_gt (3 * G.cliqueNum) (2 * (G.maxDegree + 1)) with h3_le | h3_gt
        · refine ⟨0, G.maxDegree, G.cliqueNum, by omega, by omega,
            cliqueNum_le_maxDegree_succ G, Or.inr ⟨hge, h3_le, ?_⟩⟩
          simpa using hpost G h3_le hge
        · rcases exists_peeling_indepSet_of_large_cliqueNum G h3_gt with
            ⟨I, _, hω', hΔ', hlift⟩
          let G' := G.induce ((Finset.univ \ I : Finset V) : Set V)
          have hΔ'_succ : G'.maxDegree + 1 ≤ G.maxDegree := by
            have : 1 ≤ G.maxDegree := le_trans hΔ_thr hge
            change G'.maxDegree ≤ G.maxDegree - 1 at hΔ'
            omega
          have hω'_succ : G'.cliqueNum + 1 ≤ G.cliqueNum := hω'
          have hω'_fuel : G'.cliqueNum ≤ fuel := by omega
          rcases ih G' hω'_fuel with ⟨p', d, w, hwp', hdp', hwd, hbranch⟩
          refine ⟨p' + 1, d, w, by omega, by omega, hwd, ?_⟩
          rcases hbranch with ⟨hd_lt, hcol'⟩ | ⟨hd_ge, h3w, hcol'⟩
          · exact Or.inl ⟨hd_lt, by simpa [Nat.add_assoc] using hlift (d + 1 + p') hcol'⟩
          · refine Or.inr ⟨hd_ge, h3w, ?_⟩
            simpa [Nat.add_assoc] using hlift _ hcol'

/-! ## Section 4: Unconditional Main Theorems on Reed's Conjecture -/

/-- **`Colorable` Form of the `ζ = 5001 / 40000 > 1 / 8` Bound on Reed's Conjecture**
(Zero Additive Constant for Large `Δ - ω`):
There exists `g₀ : ℕ` such that every finite simple graph `G` with
`G.cliqueNum + g₀ ≤ G.maxDegree` is
`⌈(34999 / 40000) * (G.maxDegree + 1) + (5001 / 40000) * G.cliqueNum⌉`-colorable. -/
theorem colorable_reed_five_thousand_one_over_forty_thousand :
    ∃ g₀ : ℕ,
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj],
        G.cliqueNum + g₀ ≤ G.maxDegree →
        G.Colorable (Nat.ceil ((34999 / 40000 : ℝ) * ((G.maxDegree : ℝ) + 1) +
          (5001 / 40000 : ℝ) * (G.cliqueNum : ℝ))) := by
  rcases colorable_reed_post_peeling.{u} with ⟨Δ_thr, hΔ16, hpost⟩
  refine ⟨2 * Δ_thr, ?_⟩
  intro V _ _ G _ hgap
  rcases exists_king_peeling_summary.{u} (by omega : 1 ≤ Δ_thr) hpost G.cliqueNum G (le_refl _)
    with ⟨p, d, w, hwp, hdp, _, hbranch⟩
  rcases hbranch with ⟨hd_lt, hcol⟩ | ⟨_, _, hcol⟩
  · apply hcol.mono
    have hgap_r : (G.cliqueNum : ℝ) + 2 * (Δ_thr : ℝ) ≤ (G.maxDegree : ℝ) := by
      have h1 : ((G.cliqueNum + 2 * Δ_thr : ℕ) : ℝ) ≤ (G.maxDegree : ℝ) := Nat.cast_le.mpr hgap
      push_cast at h1; exact h1
    have hp_le_ω : (p : ℝ) ≤ (G.cliqueNum : ℝ) := Nat.cast_le.mpr (by omega : p ≤ G.cliqueNum)
    have hd1_le : (d : ℝ) + 1 ≤ (Δ_thr : ℝ) := by
      have : d + 1 ≤ Δ_thr := hd_lt
      exact_mod_cast this
    have hΔ_nn : (0 : ℝ) ≤ (Δ_thr : ℝ) := Nat.cast_nonneg _
    have htarget : ((d + 1 + p : ℕ) : ℝ) ≤
        (34999 / 40000 : ℝ) * ((G.maxDegree : ℝ) + 1) +
          (5001 / 40000 : ℝ) * (G.cliqueNum : ℝ) := by
      push_cast; linarith
    exact Nat.cast_le.mp (le_trans htarget (Nat.le_ceil _))
  · apply hcol.mono
    apply ceil_add_nat_le_ceil (by positivity)
    have hwp_r : (w : ℝ) + (p : ℝ) ≤ (G.cliqueNum : ℝ) := by exact_mod_cast hwp
    have hdp_r : (d : ℝ) + (p : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast hdp
    linarith

/-- **`ζ = 5001 / 40000 > 1 / 8` Chromatic-Number Bound on Reed's Conjecture**
(Zero Additive Constant for Large `Δ - ω`, surpassing the `1 / 8` priority-sampling barrier of
Hurley–de Joannis de Verclos–Kang 2021/2022). -/
theorem reed_bound_five_thousand_one_over_forty_thousand :
    ∃ g₀ : ℕ,
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj],
        G.cliqueNum + g₀ ≤ G.maxDegree →
        G.chromaticNumber ≤ (Nat.ceil ((34999 / 40000 : ℝ) * ((G.maxDegree : ℝ) + 1) +
          (5001 / 40000 : ℝ) * (G.cliqueNum : ℝ)) : ℕ∞) := by
  rcases colorable_reed_five_thousand_one_over_forty_thousand.{u} with ⟨g₀, hcol⟩
  refine ⟨g₀, ?_⟩
  intro V _ _ G _ hgap
  exact (hcol G hgap).chromaticNumber_le

/-- **Clique-Ratio Form of the `ζ = 5001 / 40000 > 1 / 8` Bound on Reed's Conjecture**:
For every `η > 0`, there exists `Δ₀ : ℕ` such that every finite simple graph `G` with
`Δ₀ ≤ G.maxDegree` and `(G.cliqueNum : ℝ) ≤ (1 - η) * (G.maxDegree + 1)` satisfies
`χ(G) ≤ ⌈(34999 / 40000) * (Δ(G) + 1) + (5001 / 40000) * ω(G)⌉`. -/
theorem reed_bound_five_thousand_one_over_forty_thousand_of_clique_ratio
    {η : ℝ} (hη : 0 < η) :
    ∃ Δ₀ : ℕ,
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj],
        Δ₀ ≤ G.maxDegree →
        (G.cliqueNum : ℝ) ≤ (1 - η) * ((G.maxDegree : ℝ) + 1) →
        G.chromaticNumber ≤ (Nat.ceil ((34999 / 40000 : ℝ) * ((G.maxDegree : ℝ) + 1) +
          (5001 / 40000 : ℝ) * (G.cliqueNum : ℝ)) : ℕ∞) := by
  rcases reed_bound_five_thousand_one_over_forty_thousand.{u} with ⟨g₀, hreed⟩
  let Δ₀ : ℕ := Nat.ceil (((g₀ : ℝ) + 2) / η)
  refine ⟨Δ₀, ?_⟩
  intro V _ _ G _ hΔ hω
  apply hreed G
  have hΔ_r : (((g₀ : ℝ) + 2) / η) ≤ (G.maxDegree : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hΔ)
  have hmul : (g₀ : ℝ) + 2 ≤ (G.maxDegree : ℝ) * η := (div_le_iff₀ hη).mp hΔ_r
  have hgap_r : ((G.cliqueNum + g₀ : ℕ) : ℝ) ≤ (G.maxDegree : ℝ) := by
    push_cast; linarith
  exact Nat.cast_le.mp hgap_r

/-- **Universal All-Graphs Form of the `ζ = 5001 / 40000 > 1 / 8` Bound**:
There exists an absolute constant `C₀ : ℕ` such that **every** finite simple graph `G` satisfies
`χ(G) ≤ ⌈(34999 / 40000) * (Δ(G) + 1) + (5001 / 40000) * ω(G)⌉ + C₀`. -/
theorem reed_bound_five_thousand_one_over_forty_thousand_universal :
    ∃ C₀ : ℕ,
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj],
        G.chromaticNumber ≤ (Nat.ceil ((34999 / 40000 : ℝ) * ((G.maxDegree : ℝ) + 1) +
          (5001 / 40000 : ℝ) * (G.cliqueNum : ℝ)) + C₀ : ℕ∞) := by
  rcases colorable_reed_post_peeling.{u} with ⟨Δ_thr, hΔ16, hpost⟩
  refine ⟨Δ_thr, ?_⟩
  intro V _ _ G _
  rcases exists_king_peeling_summary.{u} (by omega : 1 ≤ Δ_thr) hpost G.cliqueNum G (le_refl _)
    with ⟨p, d, w, hwp, hdp, _, hbranch⟩
  suffices hcol_univ :
      G.Colorable (Nat.ceil ((34999 / 40000 : ℝ) * ((G.maxDegree : ℝ) + 1) +
        (5001 / 40000 : ℝ) * (G.cliqueNum : ℝ)) + Δ_thr) by
    simpa [Nat.cast_add] using hcol_univ.chromaticNumber_le
  rcases hbranch with ⟨hd_lt, hcol⟩ | ⟨_, _, hcol⟩
  · apply hcol.mono
    have hp_le_ceil : p ≤ Nat.ceil ((34999 / 40000 : ℝ) * ((G.maxDegree : ℝ) + 1) +
        (5001 / 40000 : ℝ) * (G.cliqueNum : ℝ)) := by
      have hp_ω : (p : ℝ) ≤ (G.cliqueNum : ℝ) := Nat.cast_le.mpr (by omega : p ≤ G.cliqueNum)
      have hp_Δ : (p : ℝ) ≤ (G.maxDegree : ℝ) := Nat.cast_le.mpr (by omega : p ≤ G.maxDegree)
      have hp_r : (p : ℝ) ≤ (34999 / 40000 : ℝ) * ((G.maxDegree : ℝ) + 1) +
          (5001 / 40000 : ℝ) * (G.cliqueNum : ℝ) := by linarith
      exact Nat.cast_le.mp (le_trans hp_r (Nat.le_ceil _))
    omega
  · apply hcol.mono
    have hc_le : Nat.ceil ((34999 / 40000 : ℝ) * ((d : ℝ) + 1) + (5001 / 40000 : ℝ) * (w : ℝ)) + p ≤
        Nat.ceil ((34999 / 40000 : ℝ) * ((G.maxDegree : ℝ) + 1) +
          (5001 / 40000 : ℝ) * (G.cliqueNum : ℝ)) := by
      apply ceil_add_nat_le_ceil (by positivity)
      have hwp_r : (w : ℝ) + (p : ℝ) ≤ (G.cliqueNum : ℝ) := by exact_mod_cast hwp
      have hdp_r : (d : ℝ) + (p : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast hdp
      linarith
    omega

/-- **`Colorable` Form of Reed's 1998 `ε`-Theorem for All Finite Simple Graphs**:
There exists `ε₀ > 0` (`ε₀ ≤ 5001 / 40000`) such that **every** finite simple graph `G` is
`⌈(1 - ε₀) * (G.maxDegree + 1) + ε₀ * G.cliqueNum⌉`-colorable. -/
theorem colorable_reed_conjecture_epsilon_all_graphs :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 5001 / 40000 ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Colorable (Nat.ceil ((1 - ε₀) * ((G.maxDegree : ℝ) + 1) +
          ε₀ * (G.cliqueNum : ℝ))) := by
  rcases colorable_reed_post_peeling.{u} with ⟨Δ_thr, hΔ16, hpost⟩
  let ε₀ : ℝ := 1 / (2 * ((Δ_thr : ℝ) + 1))
  have hΔ_ge16_r : (16 : ℝ) ≤ (Δ_thr : ℝ) := Nat.ofNat_le_cast.mpr hΔ16
  have hden_pos : 0 < 2 * ((Δ_thr : ℝ) + 1) := by linarith
  have hε₀_pos : 0 < ε₀ := div_pos one_pos hden_pos
  have hε₀_le : ε₀ ≤ 5001 / 40000 := by
    dsimp only [ε₀]
    have h34 : (1 : ℝ) / (2 * ((Δ_thr : ℝ) + 1)) ≤ 1 / 34 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  refine ⟨ε₀, hε₀_pos, hε₀_le, ?_⟩
  intro V _ _ G _
  rcases exists_king_peeling_summary.{u} (by omega : 1 ≤ Δ_thr) hpost G.cliqueNum G (le_refl _)
    with ⟨p, d, w, hwp, hdp, hwd, hbranch⟩
  have hwp_r : (w : ℝ) + (p : ℝ) ≤ (G.cliqueNum : ℝ) := by exact_mod_cast hwp
  have hdp_r : (d : ℝ) + (p : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast hdp
  have hwd_r : (w : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hwd
  rcases hbranch with ⟨hd_lt, hcol⟩ | ⟨_, _, hcol⟩
  · have hcol' : G.Colorable ((d + p) + 1) := by
      simpa [Nat.add_right_comm d 1 p] using hcol
    apply hcol'.mono
    apply succ_le_ceil_of_lt
    have hd1_le : (d : ℝ) + 1 ≤ (Δ_thr : ℝ) := by
      have : d + 1 ≤ Δ_thr := hd_lt
      exact_mod_cast this
    have hε_mul : ε₀ * ((d : ℝ) + 1) < 1 := by
      have h1 : ε₀ * ((d : ℝ) + 1) ≤ ε₀ * (Δ_thr : ℝ) :=
        mul_le_mul_of_nonneg_left hd1_le (le_of_lt hε₀_pos)
      have h2 : ε₀ * (Δ_thr : ℝ) < ε₀ * (2 * ((Δ_thr : ℝ) + 1)) :=
        mul_lt_mul_of_pos_left (by linarith) hε₀_pos
      have h3 : ε₀ * (2 * ((Δ_thr : ℝ) + 1)) = 1 := by
        dsimp only [ε₀]; exact div_mul_cancel₀ 1 (ne_of_gt hden_pos)
      linarith
    have hw_nn : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
    have hεw_nn : 0 ≤ ε₀ * (w : ℝ) := mul_nonneg (le_of_lt hε₀_pos) hw_nn
    have h1mε_nn : 0 ≤ 1 - ε₀ := by linarith
    have hstep1 : ((d + p : ℕ) : ℝ) < (1 - ε₀) * ((d : ℝ) + 1) + ε₀ * (w : ℝ) + (p : ℝ) := by
      push_cast; linarith
    have hstep2 : (1 - ε₀) * ((d : ℝ) + 1) + ε₀ * (w : ℝ) + (p : ℝ) ≤
        (1 - ε₀) * ((G.maxDegree : ℝ) + 1) + ε₀ * (G.cliqueNum : ℝ) := by
      have hp_split : (p : ℝ) = (1 - ε₀) * (p : ℝ) + ε₀ * (p : ℝ) := by ring
      have h_d_term : (1 - ε₀) * ((d : ℝ) + 1 + (p : ℝ)) ≤ (1 - ε₀) * ((G.maxDegree : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) h1mε_nn
      have h_w_term : ε₀ * ((w : ℝ) + (p : ℝ)) ≤ ε₀ * (G.cliqueNum : ℝ) :=
        mul_le_mul_of_nonneg_left hwp_r (le_of_lt hε₀_pos)
      linarith
    exact lt_of_lt_of_le hstep1 hstep2
  · apply hcol.mono
    apply ceil_add_nat_le_ceil (by positivity)
    have hdiff_nn : 0 ≤ ((d : ℝ) + 1 - (w : ℝ)) := sub_nonneg.mpr hwd_r
    have h_eps_mono :
        (34999 / 40000 : ℝ) * ((d : ℝ) + 1) + (5001 / 40000 : ℝ) * (w : ℝ) ≤
          (1 - ε₀) * ((d : ℝ) + 1) + ε₀ * (w : ℝ) := by
      have h_id : ((1 - ε₀) * ((d : ℝ) + 1) + ε₀ * (w : ℝ)) -
          ((34999 / 40000 : ℝ) * ((d : ℝ) + 1) + (5001 / 40000 : ℝ) * (w : ℝ)) =
            (5001 / 40000 - ε₀) * ((d : ℝ) + 1 - (w : ℝ)) := by ring
      have hprod_nn : 0 ≤ (5001 / 40000 - ε₀) * ((d : ℝ) + 1 - (w : ℝ)) :=
        mul_nonneg (sub_nonneg.mpr hε₀_le) hdiff_nn
      linarith
    have h1mε_nn : 0 ≤ 1 - ε₀ := by linarith
    have h_peel_mono :
        (1 - ε₀) * ((d : ℝ) + 1) + ε₀ * (w : ℝ) + (p : ℝ) ≤
          (1 - ε₀) * ((G.maxDegree : ℝ) + 1) + ε₀ * (G.cliqueNum : ℝ) := by
      have hp_split : (p : ℝ) = (1 - ε₀) * (p : ℝ) + ε₀ * (p : ℝ) := by ring
      have h_d_term : (1 - ε₀) * ((d : ℝ) + 1 + (p : ℝ)) ≤ (1 - ε₀) * ((G.maxDegree : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) h1mε_nn
      have h_w_term : ε₀ * ((w : ℝ) + (p : ℝ)) ≤ ε₀ * (G.cliqueNum : ℝ) :=
        mul_le_mul_of_nonneg_left hwp_r (le_of_lt hε₀_pos)
      linarith
    linarith

/-- **Reed's 1998 Theorem for All Finite Simple Graphs**:
There exists `ε₀ > 0` (`ε₀ ≤ 5001 / 40000`) such that **every** finite simple graph `G` satisfies
`χ(G) ≤ ⌈(1 - ε₀) * (Δ(G) + 1) + ε₀ * ω(G)⌉`. -/
theorem reed_conjecture_epsilon_all_graphs :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 5001 / 40000 ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj],
        G.chromaticNumber ≤ (Nat.ceil ((1 - ε₀) * ((G.maxDegree : ℝ) + 1) +
          ε₀ * (G.cliqueNum : ℝ)) : ℕ∞) := by
  rcases colorable_reed_conjecture_epsilon_all_graphs.{u} with ⟨ε₀, hpos, hle, hcol⟩
  refine ⟨ε₀, hpos, hle, ?_⟩
  intro V _ _ G _
  exact (hcol G).chromaticNumber_le

end TruthMines.ReedLocalSparsity
