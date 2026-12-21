module

public import TruthMines.CliqueGeometrySplitting.CliqueEmergence
public import TruthMines.CliqueGeometrySplitting.ConfigRefinement
public import TruthMines.CliqueGeometrySplitting.ListProgress
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Directed Witness-List Progress and Asymmetric Overlap Splitting on Coherent Configurations

Applies the symmetry-free potential-decay theorem `exists_discrete_pins_of_col_progress` to
1-dimensional naive vertex refinement (`cfgWlColor`), passing witness lists along a single
**directed** constituent fiber `Γ(u) = insert u (cfg.fiber u (cfg.transpose k))` of an
arbitrary-rank (including asymmetric / oriented) homogeneous or primitive coherent configuration:

* `directedOverlapPinBound n K₀`: explicit `O((min K₀ n)^4 log n) ≤ O(K₀^4 log n)`
  individualization budget (capping `K₀` at `n`, which always bounds the normalized in-neighbor
  overlap when `2 * maxInOverlap + 2 ≤ n_k`).
* `pcc_valency_sq_ge_dom_of_cube_lt`: exact, non-asymptotic proof of Sun & Wilmes's diameter-2
  constituent sphere bound (`ρ^3 < n_1^2 → ∀ i ∈ J, 1 ≤ p^{domColor}_{i, i} ∧ n_1 ≤ n_i^2`,
  `arXiv:1510.02195`, Lemma 3.2 / *STOC 2015* Lemma 2.2).
* `coherentConfig_directed_overlap_splitting` and `coherentConfig_directed_overlap_card_aut_bound`:
  for any arbitrary-rank homogeneous coherent configuration `cfg` (with no `ρ = o(|V|^{2/3})` or
  symmetry assumption) and any non-diagonal color `k` whose peak-to-average in-neighbor overlap
  satisfies `|V| * max 1 (max_{ℓ ≠ diag} p^ℓ_{k^*, k}) ≤ K₀ * n_k^2` and
  `2 * (max_{ℓ ≠ diag} p^ℓ_{k^*, k}) + 2 ≤ n_k`, naive 1-dimensional refinement `cfgWlColor`
  produces a discrete coloring within `directedOverlapPinBound |V| K₀ = O((min K₀ |V|)^4 log |V|)`
  individualizations.
* `pcc_asymmetric_low_lambda_card_aut_bound`: combines `pcc_valency_sq_ge_dom_of_cube_lt` with
  `coherentConfig_directed_overlap_card_aut_bound` to establish `O((min (2 K₀) |V|)^4 log |V|)`
  splitting and `|V|^{O(K₀^4 log |V|)}` automorphism bounds in Sun & Wilmes's asymmetric low-`λ`
  regime `|V| * λ_k ≤ K₀ * n_k * n_ℓ` (`∀ ℓ ∈ J`) with **zero** upper bound on the transpose
  parameter `λ_{k^*}` (improving `arXiv:1510.02195`, Lemma 3.4(a)).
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

/-- Explicit uniform `O((min K₀ n)^4 log n) ≤ O(K₀^4 log n)` individualization budget for directed
peak-to-average overlap splitting (`K_eff = min K₀ n`, `B = 64 * (K_eff + 1)`). -/
noncomputable def directedOverlapPinBound (n K₀ : ℕ) : ℕ :=
  if n ≤ 1 then 0
  else
    let B : ℝ := 64 * (((min K₀ n : ℕ) : ℝ) + 1)
    Nat.floor (64 * (B ^ 4) * Real.log (2 * B * ((n : ℝ) ^ 3))) + 1

/-! ## Coherent Double-Counting Identities -/

section CoherentIdentities

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

/-- In any homogeneous coherent configuration, `valency (transpose e) = valency e`. -/
lemma valency_transpose (cfg : HomogeneousCoherentConfig V C) (e : C) :
    cfg.valency (cfg.transpose e) = cfg.valency e := by
  by_cases hV : Nonempty V
  · have hpos : 0 < Fintype.card V := Fintype.card_pos
    let P := (Finset.univ ×ˢ (Finset.univ : Finset V)).filter (fun p => cfg.color p.1 p.2 = e)
    have hL : P.card = Fintype.card V * cfg.valency e := by
      rw [Finset.card_filter, Finset.sum_product]
      have hEach : ∀ u : V, (∑ v : V, if cfg.color u v = e then 1 else 0) = cfg.valency e := by
        intro u
        rw [← Finset.card_filter]
        exact cfg.card_fiber u e
      simp [hEach]
    have hR : P.card = Fintype.card V * cfg.valency (cfg.transpose e) := by
      rw [Finset.card_filter, Finset.sum_product_right]
      have hEach : ∀ v : V,
          (∑ u : V, if cfg.color u v = e then 1 else 0) = cfg.valency (cfg.transpose e) := by
        intro v
        have hiff : ∀ u : V, cfg.color u v = e ↔ cfg.color v u = cfg.transpose e := by
          intro u
          exact ⟨fun h => by rw [cfg.color_symm u v, h],
                 fun h => by rw [cfg.color_symm v u, h, cfg.transpose_involutive]⟩
        simp_rw [hiff]
        rw [← Finset.card_filter]
        exact cfg.card_fiber v (cfg.transpose e)
      simp [hEach]
    exact Nat.eq_of_mul_eq_mul_left hpos (hR.symm.trans hL)
  · exfalso
    rcases cfg.color_surj e with ⟨u, _, _⟩
    exact hV ⟨u⟩

/-- Common `k^*`-out-neighbors of any distinct vertices `x ≠ y` have cardinality
`cfg.p (cfg.color x y) (cfg.transpose k) k ≤ maxInOverlap cfg k`. -/
lemma card_fiber_transpose_inter_eq (cfg : HomogeneousCoherentConfig V C)
    (k : C) (x y : V) :
    (cfg.fiber x (cfg.transpose k) ∩ cfg.fiber y (cfg.transpose k)).card =
      cfg.p (cfg.color x y) (cfg.transpose k) k := by
  have hEq : cfg.fiber x (cfg.transpose k) ∩ cfg.fiber y (cfg.transpose k) =
      Finset.univ.filter (fun w => cfg.color x w = cfg.transpose k ∧ cfg.color w y = k) := by
    ext w
    simp only [Finset.mem_inter, HomogeneousCoherentConfig.fiber, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine and_congr_right fun _ => ?_
    constructor
    · intro hyw
      rw [cfg.color_symm y w, hyw, cfg.transpose_involutive]
    · intro hwy
      rw [cfg.color_symm w y, hwy]
  rw [hEq]
  exact cfg.coherent (cfg.transpose k) k rfl

lemma card_fiber_transpose_inter_le_maxInOverlap (cfg : HomogeneousCoherentConfig V C)
    (k : C) {x y : V} (hne : x ≠ y) :
    (cfg.fiber x (cfg.transpose k) ∩ cfg.fiber y (cfg.transpose k)).card ≤ maxInOverlap cfg k := by
  rw [card_fiber_transpose_inter_eq]
  have hneDiag : cfg.color x y ≠ cfg.diagColor :=
    fun h => hne ((cfg.color_diag_iff x y).1 h)
  exact Finset.le_sup (f := fun ℓ => cfg.p ℓ (cfg.transpose k) k)
    (Finset.mem_erase.2 ⟨hneDiag, Finset.mem_univ _⟩)

/-- Directed triangle double-counting identity:
`valency ℓ * p^ℓ_{k^*, k} = valency k * p^k_{k, ℓ^*}`. -/
lemma valency_mul_p_transpose_eq (cfg : HomogeneousCoherentConfig V C) [Nonempty V]
    (ℓ k : C) :
    cfg.valency ℓ * cfg.p ℓ (cfg.transpose k) k =
      cfg.valency k * cfg.p k k (cfg.transpose ℓ) := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  let kt := cfg.transpose k
  let f : V → V → V → ℕ := fun u v w =>
    if cfg.color u v = ℓ ∧ cfg.color w u = k ∧ cfg.color w v = k then 1 else 0
  have hL : (∑ u : V, ∑ v : V, ∑ w : V, f u v w) =
      Fintype.card V * (cfg.valency ℓ * cfg.p ℓ kt k) := by
    have hU : ∀ u : V, (∑ v : V, ∑ w : V, f u v w) = cfg.valency ℓ * cfg.p ℓ kt k := by
      intro u
      have hF : (∑ v : V, ∑ w : V, f u v w) =
          ∑ v ∈ cfg.fiber u ℓ, (Finset.univ.filter
            (fun w => cfg.color u w = kt ∧ cfg.color w v = k)).card := by
        rw [← Finset.sum_subset (Finset.subset_univ (cfg.fiber u ℓ))]
        · refine Finset.sum_congr rfl fun v hv => ?_
          have huv : cfg.color u v = ℓ := (Finset.mem_filter.1 hv).2
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun w _ => ?_
          have hiff : cfg.color w u = k ↔ cfg.color u w = kt :=
            ⟨fun h => by rw [cfg.color_symm w u, h],
             fun h => by rw [cfg.color_symm u w, h, cfg.transpose_involutive]⟩
          dsimp [f]; simp [huv, hiff]
        · intro v _ hvNot
          have hne : cfg.color u v ≠ ℓ := fun h =>
            hvNot (Finset.mem_filter.2 ⟨Finset.mem_univ v, h⟩)
          dsimp [f]; simp [hne]
      rw [hF]
      have hEach : ∀ v ∈ cfg.fiber u ℓ,
          (Finset.univ.filter (fun w => cfg.color u w = kt ∧ cfg.color w v = k)).card =
          cfg.p ℓ kt k := fun v hv => cfg.coherent kt k (Finset.mem_filter.1 hv).2
      rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, cfg.card_fiber u ℓ]
    simp [hU]
  have hR : (∑ u : V, ∑ v : V, ∑ w : V, f u v w) =
      Fintype.card V * (cfg.valency k * cfg.p k k (cfg.transpose ℓ)) := by
    have hSwap : (∑ u : V, ∑ v : V, ∑ w : V, f u v w) =
        ∑ w : V, ∑ u : V, ∑ v : V, f u v w := by
      calc
        (∑ u : V, ∑ v : V, ∑ w : V, f u v w)
          = ∑ u : V, ∑ w : V, ∑ v : V, f u v w :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ w : V, ∑ u : V, ∑ v : V, f u v w := Finset.sum_comm
    rw [hSwap]
    have hW : ∀ w : V, (∑ u : V, ∑ v : V, f u v w) =
        cfg.valency k * cfg.p k k (cfg.transpose ℓ) := by
      intro w
      have hF : (∑ u : V, ∑ v : V, f u v w) =
          ∑ u ∈ cfg.fiber w k, (Finset.univ.filter
            (fun v => cfg.color w v = k ∧ cfg.color v u = cfg.transpose ℓ)).card := by
        rw [← Finset.sum_subset (Finset.subset_univ (cfg.fiber w k))]
        · refine Finset.sum_congr rfl fun u hu => ?_
          have hwu : cfg.color w u = k := (Finset.mem_filter.1 hu).2
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun v _ => ?_
          have hiff : cfg.color u v = ℓ ↔ cfg.color v u = cfg.transpose ℓ :=
            ⟨fun h => by rw [cfg.color_symm u v, h],
             fun h => by rw [cfg.color_symm v u, h, cfg.transpose_involutive]⟩
          dsimp [f]; simp [hwu, hiff, and_comm]
        · intro u _ huNot
          have hne : cfg.color w u ≠ k := fun h =>
            huNot (Finset.mem_filter.2 ⟨Finset.mem_univ u, h⟩)
          dsimp [f]; simp [hne]
      rw [hF]
      have hEach : ∀ u ∈ cfg.fiber w k,
          (Finset.univ.filter
            (fun v => cfg.color w v = k ∧ cfg.color v u = cfg.transpose ℓ)).card =
          cfg.p k k (cfg.transpose ℓ) :=
        fun u hu => cfg.coherent k (cfg.transpose ℓ) (Finset.mem_filter.1 hu).2
      rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, cfg.card_fiber w k]
    simp [hW]
  exact Nat.eq_of_mul_eq_mul_left hpos (hL.symm.trans hR)

/-- Row-sum decomposition of `cfg.valency k` for any non-diagonal color `k ≠ diagColor`:
`1 + cfg.p k k domColor + cfg.nondomLambda domColor k = cfg.valency k`. -/
lemma one_add_p_dom_add_nondomLambda_eq_valency (cfg : HomogeneousCoherentConfig V C) [Nonempty V]
    {domColor : C} (hDomNe : domColor ≠ cfg.diagColor)
    {k : C} (_hk : k ≠ cfg.diagColor) :
    1 + cfg.p k k domColor + cfg.nondomLambda domColor k = cfg.valency k := by
  obtain ⟨w⟩ := ‹Nonempty V›
  have hpos : 0 < (cfg.fiber w k).card := by
    rw [cfg.card_fiber w k]; exact cfg.valency_pos k
  rcases Finset.card_pos.1 hpos with ⟨u, hu⟩
  have hwu : cfg.color w u = k := (Finset.mem_filter.1 hu).2
  have hpart : (cfg.fiber w k).card =
      ∑ m : C, (Finset.univ.filter (fun v => cfg.color w v = k ∧ cfg.color v u = m)).card := by
    have hunion : cfg.fiber w k = (Finset.univ : Finset C).biUnion
        (fun m => Finset.univ.filter (fun v => cfg.color w v = k ∧ cfg.color v u = m)) := by
      ext v
      simp [HomogeneousCoherentConfig.fiber]
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset C) : Set C)
        (fun m => Finset.univ.filter (fun v => cfg.color w v = k ∧ cfg.color v u = m)) := by
      intro m₁ _ m₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      exact hne ((Finset.mem_filter.1 hv₁).2.2.symm.trans (Finset.mem_filter.1 hv₂).2.2)
    conv_lhs => rw [hunion]
    rw [Finset.card_biUnion hdisj]
  rw [cfg.card_fiber w k] at hpart
  have hEach : ∀ m : C,
      (Finset.univ.filter (fun v => cfg.color w v = k ∧ cfg.color v u = m)).card =
      cfg.p k k m := fun m => cfg.coherent k m hwu
  simp_rw [hEach] at hpart
  have hDiag1 : cfg.p k k cfg.diagColor = 1 := by
    rw [← hEach cfg.diagColor]
    have hEq : Finset.univ.filter (fun v => cfg.color w v = k ∧ cfg.color v u = cfg.diagColor) =
        {u} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        cfg.color_diag_iff]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hwu, h⟩⟩
    rw [hEq, Finset.card_singleton]
  have hdiag_mem : cfg.diagColor ∈ (Finset.univ : Finset C) := Finset.mem_univ _
  have hdom_mem : domColor ∈ (Finset.univ : Finset C).erase cfg.diagColor :=
    Finset.mem_erase.2 ⟨hDomNe, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hdiag_mem, ← Finset.add_sum_erase _ _ hdom_mem] at hpart
  dsimp [HomogeneousCoherentConfig.nondomLambda, HomogeneousCoherentConfig.nondomColors]
  rw [hDiag1] at hpart
  omega

end CoherentIdentities

/-! ## Finite Constituent Diameter-2 and Valency Lower Bound (`Sun–Wilmes Lemma 3.2`) -/

section DiameterTwoSpheres

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

/-- `t`-step directed reachable ball from `u` in constituent digraph `𝔛_e`. -/
private def dirBall (cfg : HomogeneousCoherentConfig V C) (e : C) (u : V) : ℕ → Finset V
  | 0 => {u}
  | t + 1 => dirBall cfg e u t ∪ (dirBall cfg e u t).biUnion (fun w => cfg.fiber w e)

/-- `t`-step directed shortest-path sphere from `u` in `𝔛_e`. -/
private def dirSphere (cfg : HomogeneousCoherentConfig V C) (e : C) (u : V) : ℕ → Finset V
  | 0 => {u}
  | t + 1 => dirBall cfg e u (t + 1) \ dirBall cfg e u t

private lemma mem_dirBall_zero (cfg : HomogeneousCoherentConfig V C) (e : C) (u v : V) :
    v ∈ dirBall cfg e u 0 ↔ v = u := Finset.mem_singleton

private lemma mem_dirBall_succ (cfg : HomogeneousCoherentConfig V C) (e : C) (u v : V) (t : ℕ) :
    v ∈ dirBall cfg e u (t + 1) ↔
      v ∈ dirBall cfg e u t ∨ ∃ w ∈ dirBall cfg e u t, cfg.color w v = e := by
  simp [dirBall, HomogeneousCoherentConfig.fiber]

private lemma self_mem_dirBall (cfg : HomogeneousCoherentConfig V C) (e : C) (u : V) :
    ∀ t : ℕ, u ∈ dirBall cfg e u t
  | 0 => Finset.mem_singleton_self u
  | t + 1 => (mem_dirBall_succ cfg e u u t).2 (Or.inl (self_mem_dirBall cfg e u t))

private lemma dirBall_mono (cfg : HomogeneousCoherentConfig V C) (e : C) (u : V)
    {s t : ℕ} (hst : s ≤ t) :
    dirBall cfg e u s ⊆ dirBall cfg e u t := by
  induction t, hst using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ m _ ih =>
    intro v hv
    exact (mem_dirBall_succ cfg e u v m).2 (Or.inl (ih hv))

private lemma dirBall_step_trans (cfg : HomogeneousCoherentConfig V C) (e : C)
    {u w : V} (huw : cfg.color u w = e) {t : ℕ} :
    ∀ {z : V}, z ∈ dirBall cfg e w t → z ∈ dirBall cfg e u (t + 1) := by
  induction t with
  | zero =>
    intro z hz
    have hzw : z = w := (mem_dirBall_zero cfg e w z).1 hz
    rw [hzw]
    exact (mem_dirBall_succ cfg e u w 0).2 (Or.inr ⟨u, Finset.mem_singleton_self u, huw⟩)
  | succ m ih =>
    intro z hz
    rcases (mem_dirBall_succ cfg e w z m).1 hz with hz₀ | ⟨y, hy, hyz⟩
    · exact dirBall_mono cfg e u (Nat.le_succ (m + 1)) (ih hz₀)
    · exact (mem_dirBall_succ cfg e u z (m + 1)).2 (Or.inr ⟨y, ih hy, hyz⟩)

/-- Coherence invariance of directed balls: `v ∈ dirBall cfg e u t` depends only on `cfg.color u v`. -/
private lemma mem_dirBall_iff_of_color_eq (cfg : HomogeneousCoherentConfig V C) (e : C) (t : ℕ) :
    ∀ {u₁ v₁ u₂ v₂ : V},
      cfg.color u₁ v₁ = cfg.color u₂ v₂ →
      (v₁ ∈ dirBall cfg e u₁ t ↔ v₂ ∈ dirBall cfg e u₂ t) := by
  induction t with
  | zero =>
    intro u₁ v₁ u₂ v₂ hcol
    rw [mem_dirBall_zero, mem_dirBall_zero, eq_comm, ← cfg.color_diag_iff u₁ v₁,
      hcol, cfg.color_diag_iff u₂ v₂, eq_comm]
  | succ m ih =>
    intro u₁ v₁ u₂ v₂ hcol
    have hdir : ∀ {a₁ b₁ a₂ b₂ : V}, cfg.color a₁ b₁ = cfg.color a₂ b₂ →
        b₁ ∈ dirBall cfg e a₁ (m + 1) → b₂ ∈ dirBall cfg e a₂ (m + 1) := by
      intro a₁ b₁ a₂ b₂ hc hb₁
      rcases (mem_dirBall_succ cfg e a₁ b₁ m).1 hb₁ with hb₀ | ⟨w₁, hw₁, hw₁b⟩
      · exact (mem_dirBall_succ cfg e a₂ b₂ m).2 (Or.inl ((ih hc).1 hb₀))
      · let c := cfg.color a₁ w₁
        have hpos : 0 < (Finset.univ.filter
            (fun w => cfg.color a₁ w = c ∧ cfg.color w b₁ = e)).card :=
          Finset.card_pos.2 ⟨w₁, Finset.mem_filter.2 ⟨Finset.mem_univ w₁, rfl, hw₁b⟩⟩
        rw [cfg.coherent c e rfl, hc, ← cfg.coherent c e (rfl : cfg.color a₂ b₂ = _)] at hpos
        rcases Finset.card_pos.1 hpos with ⟨w₂, hw₂f⟩
        rcases Finset.mem_filter.1 hw₂f with ⟨_, haw₂, hw₂b⟩
        have hw₂ : w₂ ∈ dirBall cfg e a₂ m := (ih (haw₂.symm : c = cfg.color a₂ w₂)).1 hw₁
        exact (mem_dirBall_succ cfg e a₂ b₂ m).2 (Or.inr ⟨w₂, hw₂, hw₂b⟩)
    exact ⟨hdir hcol, hdir hcol.symm⟩

private lemma mem_dirSphere_iff_of_color_eq (cfg : HomogeneousCoherentConfig V C) (e : C)
    (t : ℕ) {u₁ v₁ u₂ v₂ : V} (hcol : cfg.color u₁ v₁ = cfg.color u₂ v₂) :
    v₁ ∈ dirSphere cfg e u₁ t ↔ v₂ ∈ dirSphere cfg e u₂ t := by
  cases t with
  | zero => exact mem_dirBall_iff_of_color_eq cfg e 0 hcol
  | succ m =>
    simp only [dirSphere, Finset.mem_sdiff]
    exact and_congr (mem_dirBall_iff_of_color_eq cfg e (m + 1) hcol)
      (not_congr (mem_dirBall_iff_of_color_eq cfg e m hcol))

private lemma exists_mem_dirBall_of_primitive (cfg : PrimitiveCoherentConfig V C)
    {e : C} (he : e ≠ cfg.diagColor) (u v : V) :
    ∃ t : ℕ, v ∈ dirBall cfg.toHomogeneousCoherentConfig e u t := by
  have hP := cfg.primitive e he u v
  induction hP with
  | refl => exact ⟨0, Finset.mem_singleton_self u⟩
  | @tail x y _ hxy ih =>
    rcases ih with ⟨t, ht⟩
    exact ⟨t + 1, (mem_dirBall_succ cfg.toHomogeneousCoherentConfig e u y t).2
      (Or.inr ⟨x, ht, hxy⟩)⟩

private lemma dirSphere_subset_dirBall (cfg : HomogeneousCoherentConfig V C) (e : C)
    (u : V) (t : ℕ) :
    dirSphere cfg e u t ⊆ dirBall cfg e u t := by
  cases t with
  | zero => exact Finset.Subset.refl _
  | succ m => exact Finset.sdiff_subset

/-- First step of a shortest path: if `x ∈ dirSphere cfg e u (m + 1)` with `m ≥ 1`, there exists an
out-neighbor `w ∈ cfg.fiber u e` such that `x ∈ dirSphere cfg e w m`. -/
private lemma exists_first_step_of_mem_dirSphere (cfg : HomogeneousCoherentConfig V C) (e : C)
    (m : ℕ) : 1 ≤ m → ∀ {u x : V}, x ∈ dirSphere cfg e u (m + 1) →
      ∃ w ∈ cfg.fiber u e, x ∈ dirSphere cfg e w m := by
  induction m with
  | zero => intro hm; omega
  | succ r ih =>
    cases r with
    | zero =>
      intro _ u x hx
      rcases Finset.mem_sdiff.1 hx with ⟨hx2, hxNot1⟩
      rcases (mem_dirBall_succ cfg e u x 1).1 hx2 with hx1 | ⟨w, hw1, hwx⟩
      · exact False.elim (hxNot1 hx1)
      · rcases (mem_dirBall_succ cfg e u w 0).1 hw1 with hw0 | ⟨u', hu'0, hu'w⟩
        · rw [mem_dirBall_zero] at hw0
          subst hw0
          exact False.elim (hxNot1 ((mem_dirBall_succ cfg e w x 0).2
            (Or.inr ⟨w, Finset.mem_singleton_self w, hwx⟩)))
        · rw [mem_dirBall_zero] at hu'0
          subst hu'0
          refine ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ w, hu'w⟩, ?_⟩
          refine Finset.mem_sdiff.2 ⟨(mem_dirBall_succ cfg e w x 0).2
            (Or.inr ⟨w, Finset.mem_singleton_self w, hwx⟩), ?_⟩
          rw [mem_dirBall_zero]
          intro hxw
          subst hxw
          exact hxNot1 hw1
    | succ m =>
      intro _ u x hx
      rcases Finset.mem_sdiff.1 hx with ⟨hxSucc, hxNot⟩
      rcases (mem_dirBall_succ cfg e u x (m + 2)).1 hxSucc with hxPrev | ⟨y, hy, hyx⟩
      · exact False.elim (hxNot hxPrev)
      · have hyNot : y ∉ dirBall cfg e u (m + 1) := fun hyPrev =>
          hxNot ((mem_dirBall_succ cfg e u x (m + 1)).2 (Or.inr ⟨y, hyPrev, hyx⟩))
        have hySph : y ∈ dirSphere cfg e u ((m + 1) + 1) := Finset.mem_sdiff.2 ⟨hy, hyNot⟩
        rcases ih (Nat.succ_pos m) hySph with ⟨w, hwu, hyw⟩
        have huw : cfg.color u w = e := (Finset.mem_filter.1 hwu).2
        have hywBall : y ∈ dirBall cfg e w (m + 1) := (Finset.mem_sdiff.1 hyw).1
        refine ⟨w, hwu, Finset.mem_sdiff.2 ⟨?_, ?_⟩⟩
        · exact (mem_dirBall_succ cfg e w x (m + 1)).2 (Or.inr ⟨y, hywBall, hyx⟩)
        · intro hxwPrev
          exact hxNot (dirBall_step_trans cfg e huw hxwPrev)

/-- Exact finite constituent diameter-2 and square-root valency bound (non-asymptotic form of
Sun & Wilmes, `arXiv:1510.02195`, Lemma 3.2 / *STOC 2015* Lemma 2.2): in any primitive coherent
configuration `cfg` with symmetric reference color `domColor ≠ diagColor`, if
`(nondomDeg domColor)^3 < (valency domColor)^2`, then every nondominant constituent digraph has
directed distance `2` on `domColor`-colored pairs (`1 ≤ p^{domColor}_{i, i}`) and satisfies
`valency domColor ≤ (valency i)^2`. -/
theorem pcc_valency_sq_ge_dom_of_cube_lt
    {V C : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype C] [DecidableEq C]
    (cfg : PrimitiveCoherentConfig V C) {domColor : C}
    (hDomNe : domColor ≠ cfg.diagColor)
    (_hDomSymm : cfg.transpose domColor = domColor)
    (hCube : (cfg.nondomDeg domColor) ^ 3 < (cfg.valency domColor) ^ 2)
    {i : C} (hi : i ∈ cfg.nondomColors domColor) :
    1 ≤ cfg.p domColor i i ∧ cfg.valency domColor ≤ (cfg.valency i) ^ 2 := by
  classical
  let H := cfg.toHomogeneousCoherentConfig
  let J := cfg.nondomColors domColor
  let ρ := cfg.nondomDeg domColor
  let n₁ := cfg.valency domColor
  rcases cfg.color_surj domColor with ⟨x₀, y₀, hxy₀⟩
  have hxy₀_ne : x₀ ≠ y₀ := fun h => hDomNe ((cfg.color_diag_iff x₀ y₀).2 h ▸ hxy₀).symm
  -- Helper 1: `nondomSet u = J.biUnion (cfg.fiber u)` has cardinality `ρ`.
  let nondomSet : V → Finset V := fun u => J.biUnion (H.fiber u)
  have hCardNondomSet : ∀ u : V, (nondomSet u).card = ρ := by
    intro u
    have hdisj : Set.PairwiseDisjoint (J : Set C) (H.fiber u) := by
      intro e₁ _ e₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      exact hne ((Finset.mem_filter.1 hz₁).2.symm.trans (Finset.mem_filter.1 hz₂).2)
    rw [Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun e _ => H.card_fiber u e
  -- Helper 2: for every `e ∈ J`, shortest `e`-distance `δ_e` to `domColor` satisfies `2 ≤ δ_e`
  -- and `n₁ ≤ ρ * valency e`.
  have hDistInfo : ∀ e ∈ J,
      ∃ δ : ℕ, 2 ≤ δ ∧
        y₀ ∈ dirSphere H e x₀ δ ∧
        (∀ u z : V, cfg.color u z = domColor → z ∈ dirSphere H e u δ) ∧
        (∀ u : V, dirBall H e u (δ - 1) \ {u} ⊆ nondomSet u) ∧
        (∀ u : V, dirSphere H e u (δ - 1) ⊆ nondomSet u) ∧
        n₁ ≤ ρ * cfg.valency e := by
    intro e he
    rcases (H.mem_nondomColors_iff domColor e).1 he with ⟨he_ne_dom, he_ne_diag⟩
    have hex : ∃ t : ℕ, y₀ ∈ dirBall H e x₀ t :=
      exists_mem_dirBall_of_primitive cfg he_ne_diag x₀ y₀
    let δ : ℕ := Nat.find hex
    have hδ_mem : y₀ ∈ dirBall H e x₀ δ := Nat.find_spec hex
    have hδ_min : ∀ t < δ, y₀ ∉ dirBall H e x₀ t := fun t ht => Nat.find_min hex ht
    have hδ_ne0 : δ ≠ 0 := by
      intro h0
      have : y₀ = x₀ := (mem_dirBall_zero H e x₀ y₀).1 (h0 ▸ hδ_mem)
      exact hxy₀_ne this.symm
    have hδ_ne1 : δ ≠ 1 := by
      intro h1
      have h1mem : y₀ ∈ dirBall H e x₀ 1 := by simpa [h1] using hδ_mem
      rcases (mem_dirBall_succ H e x₀ y₀ 0).1 h1mem with hy0 | ⟨w, hw0, hwy⟩
      · exact hxy₀_ne ((mem_dirBall_zero H e x₀ y₀).1 hy0).symm
      · rw [mem_dirBall_zero] at hw0
        subst hw0
        exact he_ne_dom (hwy.symm.trans hxy₀)
    have hδ_ge2 : 2 ≤ δ := by omega
    have hy₀_sph : y₀ ∈ dirSphere H e x₀ δ := by
      cases hδ_eq : δ with
      | zero => exact False.elim (hδ_ne0 hδ_eq)
      | succ m =>
        have hm_lt : m < δ := by omega
        exact Finset.mem_sdiff.2 ⟨hδ_eq ▸ hδ_mem, hδ_min m hm_lt⟩
    have hAllDomSph : ∀ u z : V, cfg.color u z = domColor → z ∈ dirSphere H e u δ :=
      fun u z huz => (mem_dirSphere_iff_of_color_eq H e δ (hxy₀.trans huz.symm)).1 hy₀_sph
    have hBallSub : ∀ u : V, dirBall H e u (δ - 1) \ {u} ⊆ nondomSet u := by
      intro u z hz
      rcases Finset.mem_sdiff.1 hz with ⟨hzB, hzNe⟩
      have hzu : z ≠ u := Finset.notMem_singleton.1 hzNe
      have hc_ne_diag : cfg.color u z ≠ cfg.diagColor :=
        fun h => hzu ((cfg.color_diag_iff u z).1 h).symm
      have hc_ne_dom : cfg.color u z ≠ domColor := by
        intro hdom
        have hz_not : y₀ ∉ dirBall H e x₀ (δ - 1) := hδ_min (δ - 1) (by omega)
        exact hz_not ((mem_dirBall_iff_of_color_eq H e (δ - 1) (hdom.trans hxy₀.symm)).1 hzB)
      exact Finset.mem_biUnion.2
        ⟨cfg.color u z, (H.mem_nondomColors_iff domColor _).2 ⟨hc_ne_dom, hc_ne_diag⟩,
         Finset.mem_filter.2 ⟨Finset.mem_univ z, rfl⟩⟩
    have hSphSub : ∀ u : V, dirSphere H e u (δ - 1) ⊆ nondomSet u := by
      intro u z hz
      refine hBallSub u ?_
      cases hm : δ - 1 with
      | zero => omega
      | succ r =>
        rcases Finset.mem_sdiff.1 (hm ▸ hz) with ⟨hz1, hz0⟩
        refine Finset.mem_sdiff.2 ⟨hm ▸ hz1, ?_⟩
        rw [Finset.mem_singleton]
        intro hEq; subst hEq
        exact hz0 (self_mem_dirBall H e z r)
    have hValBound : n₁ ≤ ρ * cfg.valency e := by
      let S := dirSphere H e x₀ (δ - 1)
      let D := H.fiber x₀ domColor
      have hCover : D ⊆ S.biUnion (fun w => H.fiber w e) := by
        intro z hzD
        have huz : cfg.color x₀ z = domColor := (Finset.mem_filter.1 hzD).2
        have hzSph : z ∈ dirSphere H e x₀ δ := hAllDomSph x₀ z huz
        cases hδ_eq : δ with
        | zero => omega
        | succ m =>
          have hm_ge1 : 1 ≤ m := by omega
          rcases Finset.mem_sdiff.1 (hδ_eq ▸ hzSph) with ⟨hzNext, hzNotM⟩
          rcases (mem_dirBall_succ H e x₀ z m).1 hzNext with hzM | ⟨w, hwM, hwz⟩
          · exact False.elim (hzNotM hzM)
          · have hwSph : w ∈ dirSphere H e x₀ m := by
              cases hm_eq : m with
              | zero => omega
              | succ r =>
                refine Finset.mem_sdiff.2 ⟨hm_eq ▸ hwM, fun hwR => hzNotM ?_⟩
                rw [hm_eq]
                exact (mem_dirBall_succ H e x₀ z r).2 (Or.inr ⟨w, hwR, hwz⟩)
            have hm_sub : m = δ - 1 := by omega
            rw [hm_sub] at hwSph
            exact Finset.mem_biUnion.2
              ⟨w, hwSph, Finset.mem_filter.2 ⟨Finset.mem_univ z, hwz⟩⟩
      calc
        n₁ = D.card := (H.card_fiber x₀ domColor).symm
        _ ≤ (S.biUnion (fun w => H.fiber w e)).card := Finset.card_le_card hCover
        _ ≤ ∑ w ∈ S, (H.fiber w e).card := Finset.card_biUnion_le
        _ = S.card * cfg.valency e := by simp [H.card_fiber, H]
        _ ≤ ρ * cfg.valency e :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card (hSphSub x₀)).trans
            (le_of_eq (hCardNondomSet x₀)))
    exact ⟨δ, hδ_ge2, hy₀_sph, hAllDomSph, hBallSub, hSphSub, hValBound⟩
  -- Apply `hDistInfo` to target color `i ∈ J` and rule out `δ ≥ 3`.
  rcases hDistInfo i hi with ⟨δ, hδ_ge2, hy₀_sph, hAllDomSph, hBallSub, hSphSub, _⟩
  have hδ_eq2 : δ = 2 := by
    by_contra hne2
    have hδ_ge3 : 3 ≤ δ := by omega
    let S := dirSphere H i x₀ (δ - 1)
    let D₀ := H.fiber x₀ domColor
    have hCardS : S.card ≤ ρ :=
      (Finset.card_le_card (hSphSub x₀)).trans (le_of_eq (hCardNondomSet x₀))
    -- Every `z ∈ D₀` has the exact same positive in-degree `γ` from `S` in color `i`.
    let C_S : Finset C := Finset.univ.filter (fun c =>
      ∃ u' w' : V, cfg.color u' w' = c ∧ w' ∈ dirSphere H i u' (δ - 1))
    have hMemS_iff : ∀ u' w' : V, w' ∈ dirSphere H i u' (δ - 1) ↔ cfg.color u' w' ∈ C_S := by
      intro u' w'
      simp only [C_S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hw; exact ⟨u', w', rfl, hw⟩
      · rintro ⟨a, b, hab, hb⟩
        exact (mem_dirSphere_iff_of_color_eq H i (δ - 1) hab).1 hb
    let γ : ℕ := ∑ c ∈ C_S, cfg.p domColor c i
    have hInDegEq : ∀ z ∈ D₀, (S.filter (fun w => cfg.color w z = i)).card = γ := by
      intro z hzD
      have hxz : cfg.color x₀ z = domColor := (Finset.mem_filter.1 hzD).2
      have hPart : S.filter (fun w => cfg.color w z = i) =
          C_S.biUnion (fun c => Finset.univ.filter (fun w => cfg.color x₀ w = c ∧ cfg.color w z = i)) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S, hMemS_iff]
        exact ⟨fun ⟨hc, hwi⟩ => ⟨cfg.color x₀ w, hc, rfl, hwi⟩,
               fun ⟨c, hc, hEq, hwi⟩ => ⟨hEq ▸ hc, hwi⟩⟩
      have hdisj : Set.PairwiseDisjoint (C_S : Set C)
          (fun c => Finset.univ.filter (fun w => cfg.color x₀ w = c ∧ cfg.color w z = i)) := by
        intro c₁ _ c₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        exact hne ((Finset.mem_filter.1 hw₁).2.1.symm.trans (Finset.mem_filter.1 hw₂).2.1)
      rw [hPart, Finset.card_biUnion hdisj]
      exact Finset.sum_congr rfl fun c _ => cfg.coherent c i hxz
    have hy₀_in_D₀ : y₀ ∈ D₀ := Finset.mem_filter.2 ⟨Finset.mem_univ y₀, hxy₀⟩
    have hγ_pos : 1 ≤ γ := by
      rw [← hInDegEq y₀ hy₀_in_D₀]
      cases hδ_eq : δ with
      | zero => omega
      | succ m =>
        rcases Finset.mem_sdiff.1 (hδ_eq ▸ hy₀_sph) with ⟨hyNext, hyNotM⟩
        rcases (mem_dirBall_succ H i x₀ y₀ m).1 hyNext with hyM | ⟨w, hwM, hwy⟩
        · exact False.elim (hyNotM hyM)
        · have hwSph : w ∈ S := by
            dsimp [S]
            have hm_sub : δ - 1 = m := by omega
            rw [hm_sub]
            cases hm_eq : m with
            | zero => omega
            | succ r =>
              refine Finset.mem_sdiff.2 ⟨hm_eq ▸ hwM, fun hwR => hyNotM ?_⟩
              rw [hm_eq]
              exact (mem_dirBall_succ H i x₀ y₀ r).2 (Or.inr ⟨w, hwR, hwy⟩)
          exact Finset.one_le_card.2 ⟨w, Finset.mem_filter.2 ⟨hwSph, hwy⟩⟩
    -- Double-count color-`i` edges between `S` and `D₀`.
    have hBipSum : ∑ w ∈ S, (H.fiber w i ∩ D₀).card = n₁ * γ := by
      have hSwap : ∑ w ∈ S, (H.fiber w i ∩ D₀).card =
          ∑ z ∈ D₀, (S.filter (fun w => cfg.color w z = i)).card := by
        have h1 : ∀ w : V, (H.fiber w i ∩ D₀).card =
            ∑ z ∈ D₀, (if cfg.color w z = i then 1 else 0) := by
          intro w
          rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
          refine Finset.sum_congr rfl fun z _ => by simp [HomogeneousCoherentConfig.fiber, H]
        have h2 : ∀ z : V, (S.filter (fun w => cfg.color w z = i)).card =
            ∑ w ∈ S, (if cfg.color w z = i then 1 else 0) := fun z => Finset.card_filter _ _
        simp_rw [h1, h2]
        exact Finset.sum_comm
      rw [hSwap, Finset.sum_congr rfl hInDegEq, Finset.sum_const, smul_eq_mul,
          H.card_fiber x₀ domColor]
    have hS_nonempty : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.1 hempty, Finset.sum_empty] at hBipSum
      have hn₁_pos : 1 ≤ n₁ := by
        have : 0 < n₁ ^ 2 := lt_of_le_of_lt (Nat.zero_le _) hCube
        nlinarith
      nlinarith
    rcases S.exists_max_image (fun w => (H.fiber w i ∩ D₀).card) hS_nonempty with ⟨v, hvS, hvMax⟩
    let β : ℕ := (H.fiber v i ∩ D₀).card
    have hn₁γ_le : n₁ * γ ≤ ρ * β := by
      calc
        n₁ * γ = ∑ w ∈ S, (H.fiber w i ∩ D₀).card := hBipSum.symm
        _ ≤ ∑ _w ∈ S, β := Finset.sum_le_sum fun w hw => hvMax w hw
        _ = S.card * β := by simp
        _ ≤ ρ * β := Nat.mul_le_mul_right β hCardS
    -- Step 1 forward from `x₀` along a shortest path to `v ∈ dirSphere H i x₀ (δ - 1)`:
    have hSphV : v ∈ dirSphere H i x₀ ((δ - 2) + 1) := by
      have : δ - 1 = (δ - 2) + 1 := by omega
      rwa [← this]
    rcases exists_first_step_of_mem_dirSphere H i (δ - 2) (by omega : 1 ≤ δ - 2) hSphV with
      ⟨w, hwx₀, hvwSph⟩
    have hx₀w : cfg.color x₀ w = i := (Finset.mem_filter.1 hwx₀).2
    let j : C := cfg.color w v
    have hj_mem : j ∈ J := by
      rw [H.mem_nondomColors_iff]
      refine ⟨?_, ?_⟩
      · intro hjDom
        have hvDomSph : v ∈ dirSphere H i w δ := hAllDomSph w v hjDom
        have hvBall : v ∈ dirBall H i w (δ - 2) := (dirSphere_subset_dirBall H i w (δ - 2) hvwSph)
        have hvInPrev : v ∈ dirBall H i w (δ - 1) := dirBall_mono H i w (by omega) hvBall
        cases hδ_eq : δ with
        | zero => omega
        | succ m =>
          have hm_sub : δ - 1 = m := by omega
          exact (Finset.mem_sdiff.1 (hδ_eq ▸ hvDomSph)).2 (hm_sub ▸ hvInPrev)
      · intro hjDiag
        have hvw_eq : w = v := (cfg.color_diag_iff w v).1 hjDiag
        subst hvw_eq
        cases hm : δ - 2 with
        | zero => omega
        | succ r =>
          exact (Finset.mem_sdiff.1 (hm ▸ hvwSph)).2 (self_mem_dirBall H i w r)
    rcases hDistInfo j hj_mem with ⟨_, _, _, _, _, _, hn₁_le_ρnj⟩
    -- Define `T_w ⊆ dirBall H i w (δ - 1) \ {w} ⊆ nondomSet w` (card `≤ ρ`) as a union of `w`-fibers.
    let degFromWj : V → ℕ := fun z => ((H.fiber w j).filter (fun y => cfg.color y z = i)).card
    let T_w : Finset V := (dirBall H i w (δ - 1) \ {w}).filter (fun z => degFromWj z ≤ γ)
    have hCardTw : T_w.card ≤ ρ := by
      have hSub : T_w ⊆ nondomSet w :=
        (Finset.filter_subset _ _).trans (hBallSub w)
      exact (Finset.card_le_card hSub).trans (le_of_eq (hCardNondomSet w))
    -- Every `z ∈ H.fiber v i ∩ D₀` lies in `T_w`.
    have hBvSubTw : H.fiber v i ∩ D₀ ⊆ T_w := by
      intro z hz
      rcases Finset.mem_inter.1 hz with ⟨hvzF, hzD₀⟩
      have hvz : cfg.color v z = i := (Finset.mem_filter.1 hvzF).2
      have hxz_dom : cfg.color x₀ z = domColor := (Finset.mem_filter.1 hzD₀).2
      have hz_in_ball : z ∈ dirBall H i w (δ - 1) := by
        have h1 : δ - 1 = (δ - 2) + 1 := by omega
        rw [h1]
        exact (mem_dirBall_succ H i w z (δ - 2)).2 (Or.inr ⟨v, (dirSphere_subset_dirBall H i w (δ - 2) hvwSph), hvz⟩)
      have hzw_ne : z ≠ w := by
        intro hEq; subst hEq
        have hi_ne_dom : i ≠ domColor := (H.mem_nondomColors_iff domColor i).1 hi |>.1
        exact hi_ne_dom (hx₀w.symm.trans hxz_dom)
      refine Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hz_in_ball, Finset.notMem_singleton.2 hzw_ne⟩, ?_⟩
      -- Any `y ∈ H.fiber w j` with `cfg.color y z = i` lies in `S = dirSphere H i x₀ (δ - 1)`.
      have hSubS : (H.fiber w j).filter (fun y => cfg.color y z = i) ⊆
          S.filter (fun y => cfg.color y z = i) := by
        intro y hy
        rcases Finset.mem_filter.1 hy with ⟨hyWj, hyz⟩
        have hwy : cfg.color w y = j := (Finset.mem_filter.1 hyWj).2
        have hySphW : y ∈ dirSphere H i w (δ - 2) :=
          (mem_dirSphere_iff_of_color_eq H i (δ - 2) (rfl.trans hwy.symm)).1 hvwSph
        have hyBallX : y ∈ dirBall H i x₀ (δ - 1) := by
          have h1 : δ - 1 = (δ - 2) + 1 := by omega
          rw [h1]
          exact dirBall_step_trans H i hx₀w (dirSphere_subset_dirBall H i w (δ - 2) hySphW)
        refine Finset.mem_filter.2 ⟨?_, hyz⟩
        dsimp [S]
        cases hm : δ - 1 with
        | zero => omega
        | succ r =>
          refine Finset.mem_sdiff.2 ⟨hm ▸ hyBallX, fun hyPrev => ?_⟩
          have hzPrev : z ∈ dirBall H i x₀ (δ - 1) := by
            rw [hm]
            exact (mem_dirBall_succ H i x₀ z r).2 (Or.inr ⟨y, hyPrev, hyz⟩)
          have hzSphX : z ∈ dirSphere H i x₀ δ := hAllDomSph x₀ z hxz_dom
          cases hδ_eq : δ with
          | zero => omega
          | succ m' =>
            have : δ - 1 = m' := by omega
            exact (Finset.mem_sdiff.1 (hδ_eq ▸ hzSphX)).2 (this ▸ hzPrev)
      exact (Finset.card_le_card hSubS).trans (le_of_eq (hInDegEq z hzD₀))
    -- `T_w` is a union of `w`-fibers, so every `y ∈ H.fiber w j` has the same out-degree into `T_w`!
    have hDegFromWjEq : ∀ z : V, degFromWj z = cfg.p (cfg.color w z) j i := by
      intro z
      dsimp [degFromWj]
      have hEq : (H.fiber w j).filter (fun y => cfg.color y z = i) =
          Finset.univ.filter (fun y => cfg.color w y = j ∧ cfg.color y z = i) := by
        ext y; simp [HomogeneousCoherentConfig.fiber, H]
      rw [hEq]
      exact cfg.coherent j i rfl
    let C_Tw : Finset C := Finset.univ.filter (fun c =>
      c ≠ cfg.diagColor ∧ cfg.p c j i ≤ γ ∧
      ∃ a b : V, cfg.color a b = c ∧ b ∈ dirBall H i a (δ - 1))
    have hTwEq : T_w = C_Tw.biUnion (H.fiber w) := by
      ext z
      simp only [T_w, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton,
        hDegFromWjEq, Finset.mem_biUnion, C_Tw, Finset.mem_univ, true_and,
        HomogeneousCoherentConfig.fiber]
      constructor
      · rintro ⟨⟨hzB, hzw⟩, hle⟩
        have hc_ne : cfg.color w z ≠ cfg.diagColor :=
          fun h => hzw ((cfg.color_diag_iff w z).1 h).symm
        exact ⟨cfg.color w z, ⟨hc_ne, hle, w, z, rfl, hzB⟩, rfl⟩
      · rintro ⟨c, ⟨hc_ne, hle, a, b, hab, hbB⟩, hwz⟩
        have hzB : z ∈ dirBall H i w (δ - 1) :=
          (mem_dirBall_iff_of_color_eq H i (δ - 1) (hab.trans hwz.symm)).1 hbB
        have hzw : z ≠ w := fun h => hc_ne (hwz ▸ h ▸ (cfg.color_diag_iff z z).2 rfl)
        exact ⟨⟨hzB, hzw⟩, hwz ▸ hle⟩
    have hOutTwConst : ∀ y ∈ H.fiber w j,
        (H.fiber y i ∩ T_w).card = ∑ c ∈ C_Tw, cfg.p j c (cfg.transpose i) := by
      intro y hy
      have hwy : cfg.color w y = j := (Finset.mem_filter.1 hy).2
      have hPart : H.fiber y i ∩ T_w = C_Tw.biUnion
          (fun c => Finset.univ.filter
            (fun z => cfg.color w z = c ∧ cfg.color z y = cfg.transpose i)) := by
        ext z
        simp only [Finset.mem_inter, hTwEq, Finset.mem_biUnion,
          HomogeneousCoherentConfig.fiber, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hyz, c, hc, hwz⟩
          refine ⟨c, hc, hwz, ?_⟩
          rw [cfg.color_symm y z, hyz]
        · rintro ⟨c, hc, hwz, hzy⟩
          refine ⟨?_, c, hc, hwz⟩
          rw [cfg.color_symm z y, hzy, cfg.transpose_involutive]
      have hdisj : Set.PairwiseDisjoint (C_Tw : Set C)
          (fun c => Finset.univ.filter
            (fun z => cfg.color w z = c ∧ cfg.color z y = cfg.transpose i)) := by
        intro c₁ _ c₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        exact hne ((Finset.mem_filter.1 hz₁).2.1.symm.trans (Finset.mem_filter.1 hz₂).2.1)
      rw [hPart, Finset.card_biUnion hdisj]
      exact Finset.sum_congr rfl fun c _ => cfg.coherent c (cfg.transpose i) hwy
    have hv_in_Wj : v ∈ H.fiber w j := Finset.mem_filter.2 ⟨Finset.mem_univ v, rfl⟩
    have hβ_le_out : β ≤ ∑ c ∈ C_Tw, cfg.p j c (cfg.transpose i) := by
      rw [← hOutTwConst v hv_in_Wj]
      exact Finset.card_le_card ((fun z hz => Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hz).1, hBvSubTw hz⟩))
    -- Double-count color-`i` edges from `H.fiber w j` to `T_w`.
    have hnjβ_le_ργ : cfg.valency j * β ≤ ρ * γ := by
      have hSwap : ∑ y ∈ H.fiber w j, (H.fiber y i ∩ T_w).card =
          ∑ z ∈ T_w, degFromWj z := by
        have h1 : ∀ y : V, (H.fiber y i ∩ T_w).card =
            ∑ z ∈ T_w, (if cfg.color y z = i then 1 else 0) := by
          intro y
          rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
          refine Finset.sum_congr rfl fun z _ => by simp [HomogeneousCoherentConfig.fiber, H]
        have h2 : ∀ z : V, degFromWj z =
            ∑ y ∈ H.fiber w j, (if cfg.color y z = i then 1 else 0) :=
          fun z => Finset.card_filter _ _
        simp_rw [h1, h2]
        exact Finset.sum_comm
      calc
        cfg.valency j * β = (H.fiber w j).card * β := by rw [H.card_fiber w j]
        _ = ∑ _y ∈ H.fiber w j, β := by simp
        _ ≤ ∑ y ∈ H.fiber w j, (H.fiber y i ∩ T_w).card :=
          Finset.sum_le_sum fun y hy => by rw [hOutTwConst y hy]; exact hβ_le_out
        _ = ∑ z ∈ T_w, degFromWj z := hSwap
        _ ≤ ∑ _z ∈ T_w, γ := Finset.sum_le_sum fun z hz => (Finset.mem_filter.1 hz).2
        _ = T_w.card * γ := by simp
        _ ≤ ρ * γ := Nat.mul_le_mul_right γ hCardTw
    -- Combine `n₁ * γ ≤ ρ * β`, `n₁ ≤ ρ * n_j`, and `n_j * β ≤ ρ * γ`:
    have hComb : n₁ ^ 2 * γ ≤ ρ ^ 3 * γ := by
      calc
        n₁ ^ 2 * γ = n₁ * (n₁ * γ) := by ring
        _ ≤ (ρ * cfg.valency j) * (ρ * β) := Nat.mul_le_mul hn₁_le_ρnj hn₁γ_le
        _ = ρ ^ 2 * (cfg.valency j * β) := by ring
        _ ≤ ρ ^ 2 * (ρ * γ) := Nat.mul_le_mul_left (ρ ^ 2) hnjβ_le_ργ
        _ = ρ ^ 3 * γ := by ring
    have hn₁_sq_le : n₁ ^ 2 ≤ ρ ^ 3 :=
      Nat.le_of_mul_le_mul_right hComb (Nat.lt_of_lt_of_le Nat.zero_lt_one hγ_pos)
    dsimp [n₁, ρ] at hn₁_sq_le
    omega
  -- Now `δ = 2` implies `1 ≤ cfg.p domColor i i` and `n₁ ≤ (valency i)^2`.
  have hp_pos : 1 ≤ cfg.p domColor i i := by
    rw [← cfg.coherent i i hxy₀]
    have hy2 : y₀ ∈ dirSphere H i x₀ 2 := hδ_eq2 ▸ hy₀_sph
    rcases Finset.mem_sdiff.1 hy2 with ⟨hyB2, hyNotB1⟩
    rcases (mem_dirBall_succ H i x₀ y₀ 1).1 hyB2 with hy1 | ⟨w, hw1, hwy⟩
    · exact False.elim (hyNotB1 hy1)
    · rcases (mem_dirBall_succ H i x₀ w 0).1 hw1 with hw0 | ⟨u', hu'0, hu'w⟩
      · rw [mem_dirBall_zero] at hw0
        subst hw0
        exact False.elim (hyNotB1 ((mem_dirBall_succ H i w y₀ 0).2
          (Or.inr ⟨w, Finset.mem_singleton_self w, hwy⟩)))
      · rw [mem_dirBall_zero] at hu'0
        subst hu'0
        exact Finset.one_le_card.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ w, hu'w, hwy⟩⟩
  refine ⟨hp_pos, ?_⟩
  let D₀ := H.fiber x₀ domColor
  let F_i := H.fiber x₀ i
  have hSwap : ∑ z ∈ D₀, (Finset.univ.filter (fun w => cfg.color x₀ w = i ∧ cfg.color w z = i)).card ≤
      ∑ w ∈ F_i, (H.fiber w i).card := by
    calc
      ∑ z ∈ D₀, (Finset.univ.filter (fun w => cfg.color x₀ w = i ∧ cfg.color w z = i)).card
        = ∑ z ∈ D₀, ∑ w ∈ F_i, (if cfg.color w z = i then 1 else 0) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.card_filter, ← Finset.sum_subset (Finset.subset_univ F_i)]
          · refine Finset.sum_congr rfl fun w hw => by
              have hxw : cfg.color x₀ w = i := (Finset.mem_filter.1 hw).2
              simp [hxw]
          · intro w _ hwNot
            have hne : cfg.color x₀ w ≠ i := fun h =>
              hwNot (Finset.mem_filter.2 ⟨Finset.mem_univ w, h⟩)
            simp [hne]
      _ = ∑ w ∈ F_i, ∑ z ∈ D₀, (if cfg.color w z = i then 1 else 0) := Finset.sum_comm
      _ ≤ ∑ w ∈ F_i, (H.fiber w i).card := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [← Finset.card_filter]
        exact Finset.card_le_card fun z hz =>
          Finset.mem_filter.2 ⟨Finset.mem_univ z, (Finset.mem_filter.1 hz).2⟩
  have hL : n₁ * cfg.p domColor i i =
      ∑ z ∈ D₀, (Finset.univ.filter (fun w => cfg.color x₀ w = i ∧ cfg.color w z = i)).card := by
    have hEach : ∀ z ∈ D₀,
        (Finset.univ.filter (fun w => cfg.color x₀ w = i ∧ cfg.color w z = i)).card =
        cfg.p domColor i i := fun z hz => cfg.coherent i i (Finset.mem_filter.1 hz).2
    rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, H.card_fiber x₀ domColor]
  have hR : ∑ w ∈ F_i, (H.fiber w i).card = (cfg.valency i) ^ 2 := by
    simp [H.card_fiber, H, F_i, sq]
  calc
    n₁ = n₁ * 1 := (Nat.mul_one n₁).symm
    _ ≤ n₁ * cfg.p domColor i i := Nat.mul_le_mul_left n₁ hp_pos
    _ ≤ (cfg.valency i) ^ 2 := by rw [hL, ← hR]; exact hSwap

end DiameterTwoSpheres

/-! ## Directed Peak-to-Average Overlap Splitting (`coherentConfig_directed_overlap_splitting`) -/

section DirectedOverlapSplitting

/-- Visibility of `cfg.fiber u₀ k` once `u₀ ∈ pins` is individualized. -/
lemma isVisible_fiber_of_mem_pins {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C]
    (cfg : HomogeneousCoherentConfig V C) {pins : List V} {u₀ : V} (hu₀ : u₀ ∈ pins) (k : C) :
    IsVisible (cfgWlColor cfg.toEdgeConfig pins) (cfg.fiber u₀ k) := by
  intro z₁ z₂ hz
  have hSing : IsSingleton (cfgWlColor cfg.toEdgeConfig pins) u₀ :=
    cfgWlColor_isSingleton_of_mem cfg.toEdgeConfig hu₀
  have hVisU : IsVisible (cfgWlColor cfg.toEdgeConfig pins) ({u₀} : Finset V) := by
    intro a b hab
    simp only [Finset.mem_singleton]
    constructor
    · intro ha; subst ha; exact hSing b hab.symm
    · intro hb; subst hb; exact hSing a hab
  have hSt := cfgWlColor_stable cfg.toEdgeConfig pins z₁ z₂ hz (cfg.transpose k) {u₀} hVisU
  have hiff : ∀ z : V, (({u₀} : Finset V).filter
      (fun w => cfg.color z w = cfg.transpose k)).card = 1 ↔ z ∈ cfg.fiber u₀ k := by
    intro z
    have hcol : cfg.color z u₀ = cfg.transpose k ↔ cfg.color u₀ z = k := by
      constructor
      · intro h; rw [cfg.color_symm z u₀, h, cfg.transpose_involutive]
      · intro h; rw [cfg.color_symm u₀ z, h]
    by_cases hzu : cfg.color z u₀ = cfg.transpose k
    · simp [HomogeneousCoherentConfig.fiber, Finset.filter_singleton, hzu, hcol.1 hzu]
    · have hnot : ¬ (cfg.color u₀ z = k) := fun h => hzu (hcol.2 h)
      simp [HomogeneousCoherentConfig.fiber, Finset.filter_singleton, hzu, hnot]
  rw [← hiff z₁, ← hiff z₂, hSt]

lemma isVisible_preimage_directedGamma {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C]
    (cfg : HomogeneousCoherentConfig V C) (k : C) (pins : List V)
    {T : Finset V} (hT : IsVisible (cfgWlColor cfg.toEdgeConfig pins) T) :
    IsVisible (cfgWlColor cfg.toEdgeConfig pins)
      (Finset.univ.filter
        (fun r => ((insert r (cfg.fiber r (cfg.transpose k))) ∩ T).Nonempty)) := by
  intro r₁ r₂ hr
  have hSt := cfgWlColor_stable cfg.toEdgeConfig pins r₁ r₂ hr (cfg.transpose k) T hT
  have hmem : ∀ r : V,
      r ∈ Finset.univ.filter
          (fun x => ((insert x (cfg.fiber x (cfg.transpose k))) ∩ T).Nonempty) ↔
        r ∈ T ∨ 1 ≤ (T.filter (fun z => cfg.color r z = cfg.transpose k)).card := by
    intro r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.Nonempty, Finset.mem_inter,
      Finset.mem_insert, HomogeneousCoherentConfig.fiber, Finset.one_le_card]
    constructor
    · rintro ⟨z, rfl | hrz, hzT⟩
      · exact Or.inl hzT
      · exact Or.inr ⟨z, hzT, hrz⟩
    · rintro (hrT | ⟨z, hzT, hrz⟩)
      · exact ⟨r, Or.inl rfl, hrT⟩
      · exact ⟨z, Or.inr hrz, hzT⟩
  rw [hmem r₁, hmem r₂, hT r₁ r₂ hr, hSt]

/-- Directed peak-to-average overlap splitting for arbitrary-rank (including asymmetric/oriented)
homogeneous coherent configurations: if `k ≠ diagColor` satisfies
`|V| * max 1 (maxInOverlap cfg k) ≤ K₀ * (valency k)^2` and
`2 * maxInOverlap cfg k + 2 ≤ valency k`, then naive 1-dimensional configuration refinement
`cfgWlColor` completely splits `cfg` after at most
`directedOverlapPinBound |V| K₀ = O((min K₀ |V|)^4 log |V|)` individualizations. -/
theorem coherentConfig_directed_overlap_splitting
    {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C]
    (cfg : HomogeneousCoherentConfig V C) {k : C} (hk : k ≠ cfg.diagColor)
    {K₀ : ℕ} (hK₀ : 1 ≤ K₀)
    (hOverlap : Fintype.card V * max 1 (maxInOverlap cfg k) ≤ K₀ * (cfg.valency k) ^ 2)
    (hSep : 2 * maxInOverlap cfg k + 2 ≤ cfg.valency k) :
    ∃ pins : List V,
      pins.length ≤ directedOverlapPinBound (Fintype.card V) K₀ ∧
      IsDiscrete (cfgWlColor cfg.toEdgeConfig pins) := by
  classical
  let n : ℕ := Fintype.card V
  by_cases hn1 : n ≤ 1
  · refine ⟨[], ?_, ?_⟩
    · simp [directedOverlapPinBound, show Fintype.card V ≤ 1 from hn1]
    · intro x y _
      have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.1 hn1
      exact Subsingleton.elim x y
  · have hn_ge2 : 2 ≤ n := by omega
    have hVne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    let K : ℕ := min K₀ n
    have hK_ge1 : 1 ≤ K := le_min hK₀ (by omega)
    let B : ℝ := 64 * ((K : ℝ) + 1)
    have hB_ge2 : (2 : ℝ) ≤ B := by
      dsimp [B]
      have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge1
      linarith
    have hB_pos : 0 < B := by linarith
    let kt : C := cfg.transpose k
    let d : ℕ := cfg.valency k
    let Λ : ℕ := maxInOverlap cfg k
    have hd_ge2 : 2 ≤ d := by dsimp [d, Λ] at hSep ⊢; omega
    have hd_pos_real : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hn_pos_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hCardFiberKt : ∀ u : V, (cfg.fiber u kt).card = d := by
      intro u
      rw [cfg.card_fiber u kt, valency_transpose cfg k]
    have hOverlapK : n * max 1 Λ ≤ K * d ^ 2 := by
      have hMaxLeD2 : max 1 Λ ≤ d ^ 2 := by
        have h1 : max 1 Λ ≤ d := by dsimp [d, Λ] at hSep ⊢; omega
        have h2 : d ≤ d ^ 2 := by nlinarith
        exact h1.trans h2
      have hN : n * max 1 Λ ≤ n * d ^ 2 := Nat.mul_le_mul_left n hMaxLeD2
      dsimp [K]
      rcases min_cases K₀ n with ⟨hEq, _⟩ | ⟨hEq, _⟩
      · rw [hEq]; exact hOverlap
      · rw [hEq]; exact hN
    -- Split into Case 1 (`n ≤ 4 B d`, deterministic 1-step greedy) and Case 2 (`4 B d < n`).
    by_cases hDense : (n : ℝ) ≤ 4 * B * (d : ℝ)
    · let U : List V → Finset (V × V) := fun pins =>
        (Finset.univ ×ˢ Finset.univ).filter
          (fun p => p.1 ≠ p.2 ∧
            cfgWlColor cfg.toEdgeConfig pins p.1 = cfgWlColor cfg.toEdgeConfig pins p.2)
      have hGreedyStep : ∀ pins : List V, ∃ w : V,
          ((U (pins ++ [w])).card : ℝ) ≤ (1 - 1 / (4 * B)) * ((U pins).card : ℝ) := by
        intro pins
        let sep : V × V → Finset V := fun p =>
          (cfg.fiber p.1 kt \ cfg.fiber p.2 kt) ∪ (cfg.fiber p.2 kt \ cfg.fiber p.1 kt)
        have hSepCard : ∀ p ∈ U pins, d ≤ (sep p).card := by
          intro p hp
          have hne : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2.1
          have hIntLe : (cfg.fiber p.1 kt ∩ cfg.fiber p.2 kt).card ≤ Λ :=
            card_fiber_transpose_inter_le_maxInOverlap cfg k hne
          have hDisj : Disjoint (cfg.fiber p.1 kt \ cfg.fiber p.2 kt)
              (cfg.fiber p.2 kt \ cfg.fiber p.1 kt) := by
            rw [Finset.disjoint_left]
            intro z hz₁ hz₂
            exact (Finset.mem_sdiff.1 hz₁).2 (Finset.mem_sdiff.1 hz₂).1
          have h1 := Finset.card_sdiff_add_card_inter (cfg.fiber p.1 kt) (cfg.fiber p.2 kt)
          have h2 := Finset.card_sdiff_add_card_inter (cfg.fiber p.2 kt) (cfg.fiber p.1 kt)
          rw [hCardFiberKt p.1] at h1
          rw [hCardFiberKt p.2, Finset.inter_comm] at h2
          dsimp [sep]
          rw [Finset.card_union_of_disjoint hDisj]
          omega
        have hSepKills : ∀ p ∈ U pins, ∀ w ∈ sep p, p ∉ U (pins ++ [w]) := by
          intro p _ w hw hp'
          have hEqCol : cfgWlColor cfg.toEdgeConfig (pins ++ [w]) p.1 =
              cfgWlColor cfg.toEdgeConfig (pins ++ [w]) p.2 :=
            (Finset.mem_filter.1 hp').2.2
          have hw_mem : w ∈ pins ++ [w] := List.mem_append_right pins (List.mem_singleton_self w)
          have hVis : IsVisible (cfgWlColor cfg.toEdgeConfig (pins ++ [w])) (cfg.fiber w k) :=
            isVisible_fiber_of_mem_pins cfg hw_mem k
          have hIff : p.1 ∈ cfg.fiber w k ↔ p.2 ∈ cfg.fiber w k := hVis p.1 p.2 hEqCol
          have hTr : ∀ x : V, x ∈ cfg.fiber w k ↔ w ∈ cfg.fiber x kt := by
            intro x
            simp only [HomogeneousCoherentConfig.fiber, Finset.mem_filter, Finset.mem_univ,
              true_and, kt]
            exact ⟨fun h => by rw [cfg.color_symm w x, h],
                   fun h => by rw [cfg.color_symm x w, h, cfg.transpose_involutive]⟩
          rw [hTr p.1, hTr p.2] at hIff
          rcases Finset.mem_union.1 hw with hw1 | hw2
          · exact (Finset.mem_sdiff.1 hw1).2 (hIff.1 (Finset.mem_sdiff.1 hw1).1)
          · exact (Finset.mem_sdiff.1 hw2).2 (hIff.2 (Finset.mem_sdiff.1 hw2).1)
        -- Average removed pairs across `w ∈ Finset.univ`.
        let hitCount : V → ℕ := fun w => ((U pins).filter (fun p => w ∈ sep p)).card
        have hSumHits : (U pins).card * d ≤ ∑ w : V, hitCount w := by
          have hSwap : ∑ w : V, hitCount w = ∑ p ∈ U pins, (sep p).card := by
            have h1 : ∀ w : V, hitCount w = ∑ p ∈ U pins, (if w ∈ sep p then 1 else 0) :=
              fun w => Finset.card_filter _ _
            have h2 : ∀ p : V × V, (sep p).card = ∑ w : V, (if w ∈ sep p then 1 else 0) := by
              intro p
              rw [← Finset.card_filter]
              congr 1; ext w; simp
            simp_rw [h1, h2]
            exact Finset.sum_comm
          rw [hSwap]
          calc
            (U pins).card * d = ∑ _p ∈ U pins, d := by simp
            _ ≤ ∑ p ∈ U pins, (sep p).card := Finset.sum_le_sum hSepCard
        rcases (Finset.univ : Finset V).exists_max_image hitCount
          (Finset.univ_nonempty_iff.2 hVne) with ⟨w₀, _, hwMax⟩
        have hnHit : (U pins).card * d ≤ n * hitCount w₀ := by
          calc
            (U pins).card * d ≤ ∑ w : V, hitCount w := hSumHits
            _ ≤ ∑ _w : V, hitCount w₀ := Finset.sum_le_sum fun w hw => hwMax w hw
            _ = n * hitCount w₀ := by simp [n]
        have hSubU : U (pins ++ [w₀]) ⊆ (U pins).filter (fun p => w₀ ∉ sep p) := by
          intro p hp'
          rcases Finset.mem_filter.1 hp' with ⟨hmem, hne, hEq'⟩
          have hpU : p ∈ U pins := Finset.mem_filter.2
            ⟨hmem, hne, cfgWlColor_append_refines cfg.toEdgeConfig pins [w₀] p.1 p.2 hEq'⟩
          exact Finset.mem_filter.2 ⟨hpU, fun hw => hSepKills p hpU w₀ hw hp'⟩
        have hCardAdd : ((U pins).filter (fun p => w₀ ∈ sep p)).card +
            ((U pins).filter (fun p => w₀ ∉ sep p)).card = (U pins).card :=
          Finset.card_filter_add_card_filter_not _
        have hCardLe : (U (pins ++ [w₀])).card + hitCount w₀ ≤ (U pins).card := by
          have := Finset.card_le_card hSubU
          dsimp [hitCount]
          omega
        refine ⟨w₀, ?_⟩
        have hHitReal : ((U pins).card : ℝ) / (4 * B) ≤ (hitCount w₀ : ℝ) := by
          have hnHitR : ((U pins).card : ℝ) * (d : ℝ) ≤ (n : ℝ) * (hitCount w₀ : ℝ) := by
            exact_mod_cast hnHit
          have h1 : ((U pins).card : ℝ) * (d : ℝ) ≤ (4 * B * (d : ℝ)) * (hitCount w₀ : ℝ) :=
            hnHitR.trans (mul_le_mul_of_nonneg_right hDense (Nat.cast_nonneg _))
          have h2 : ((U pins).card : ℝ) ≤ 4 * B * (hitCount w₀ : ℝ) :=
            le_of_mul_le_mul_right (by linarith) hd_pos_real
          rw [div_le_iff₀ (by positivity)]
          linarith
        have hCardLeR : ((U (pins ++ [w₀])).card : ℝ) + (hitCount w₀ : ℝ) ≤ ((U pins).card : ℝ) := by
          exact_mod_cast hCardLe
        have hSubEq : (1 - 1 / (4 * B)) * ((U pins).card : ℝ) =
            ((U pins).card : ℝ) - ((U pins).card : ℝ) / (4 * B) := by ring
        rw [hSubEq]
        linarith
      let c₁ : ℝ := 1 - 1 / (4 * B)
      have hc₁_nonneg : 0 ≤ c₁ := by
        dsimp [c₁]
        have : 1 / (4 * B) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith
      let T₁ : ℕ := Nat.floor (4 * B * Real.log (2 * ((n : ℝ) ^ 2))) + 1
      have hIter : ∀ t : ℕ, ∃ pins : List V,
          pins.length ≤ t ∧ ((U pins).card : ℝ) ≤ c₁ ^ t * ((U []).card : ℝ) := by
        intro t
        induction t with
        | zero => exact ⟨[], le_rfl, by simp⟩
        | succ m ih =>
          rcases ih with ⟨pins, hlen, hU⟩
          rcases hGreedyStep pins with ⟨w, hw⟩
          refine ⟨pins ++ [w], ?_, ?_⟩
          · rw [List.length_append, List.length_singleton]; omega
          · calc
              ((U (pins ++ [w])).card : ℝ) ≤ c₁ * ((U pins).card : ℝ) := hw
              _ ≤ c₁ * (c₁ ^ m * ((U []).card : ℝ)) :=
                mul_le_mul_of_nonneg_left hU hc₁_nonneg
              _ = c₁ ^ (m + 1) * ((U []).card : ℝ) := by rw [pow_succ']; ring
      rcases hIter T₁ with ⟨pins, hlen₁, hU₁⟩
      have hT₁_le : T₁ ≤ directedOverlapPinBound n K₀ := by
        have hnot1 : ¬ (n ≤ 1) := hn1
        dsimp [directedOverlapPinBound]
        simp only [hnot1, ↓reduceIte]
        refine Nat.add_le_add_right (Nat.floor_mono ?_) 1
        have h4B_le : 4 * B ≤ 64 * B ^ 4 := by
          have hB2 : (4 : ℝ) ≤ B ^ 2 := by nlinarith [hB_ge2]
          have hB3 : (8 : ℝ) ≤ B ^ 3 := by nlinarith [hB_ge2, hB2]
          nlinarith [hB_pos, hB3]
        have hLog_le : Real.log (2 * ((n : ℝ) ^ 2)) ≤ Real.log (2 * B * ((n : ℝ) ^ 3)) := by
          refine Real.log_le_log (by positivity) ?_
          have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
          have hBn : (1 : ℝ) ≤ B * (n : ℝ) := by nlinarith [hB_ge2, hnR1]
          have h2n2 : (0 : ℝ) ≤ 2 * ((n : ℝ) ^ 2) := by positivity
          calc
            2 * ((n : ℝ) ^ 2) = (2 * ((n : ℝ) ^ 2)) * 1 := by ring
            _ ≤ (2 * ((n : ℝ) ^ 2)) * (B * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hBn h2n2
            _ = 2 * B * ((n : ℝ) ^ 3) := by ring
        have hLog_nonneg : 0 ≤ Real.log (2 * ((n : ℝ) ^ 2)) :=
          Real.log_nonneg (by
            have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
            nlinarith)
        exact mul_le_mul h4B_le hLog_le hLog_nonneg (by positivity)
      refine ⟨pins, hlen₁.trans hT₁_le, ?_⟩
      have hU_lt1 : ((U pins).card : ℝ) < 1 := by
        have hU0_le : ((U []).card : ℝ) ≤ (n : ℝ) ^ 2 := by
          have hSub : U [] ⊆ Finset.univ ×ˢ Finset.univ := Finset.filter_subset _ _
          calc
            ((U []).card : ℝ) ≤ (((Finset.univ : Finset V) ×ˢ Finset.univ).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hSub
            _ = (n : ℝ) ^ 2 := by simp [n, sq]
        have hc₁_exp : c₁ ≤ Real.exp (- (1 / (4 * B))) := by
          dsimp [c₁]; linarith [Real.add_one_le_exp (- (1 / (4 * B)))]
        have hpow : c₁ ^ T₁ ≤ Real.exp (- ((T₁ : ℝ) / (4 * B))) := by
          calc
            c₁ ^ T₁ ≤ (Real.exp (- (1 / (4 * B)))) ^ T₁ :=
              pow_le_pow_left₀ hc₁_nonneg hc₁_exp T₁
            _ = Real.exp ((T₁ : ℝ) * (- (1 / (4 * B)))) := (Real.exp_nat_mul _ T₁).symm
            _ = Real.exp (- ((T₁ : ℝ) / (4 * B))) := by congr 1; ring
        have h2n2_pos : 0 < 2 * ((n : ℝ) ^ 2) := by positivity
        have hT₁_gt : 4 * B * Real.log (2 * ((n : ℝ) ^ 2)) < (T₁ : ℝ) := by
          dsimp [T₁]; push_cast; exact Nat.lt_floor_add_one _
        have hexp_lt : Real.exp (- ((T₁ : ℝ) / (4 * B))) < 1 / (2 * ((n : ℝ) ^ 2)) := by
          have harg : - ((T₁ : ℝ) / (4 * B)) < - Real.log (2 * ((n : ℝ) ^ 2)) := by
            have : Real.log (2 * ((n : ℝ) ^ 2)) < (T₁ : ℝ) / (4 * B) := by
              rw [lt_div_iff₀ (by positivity)]; linarith
            linarith
          calc
            Real.exp (- ((T₁ : ℝ) / (4 * B))) < Real.exp (- Real.log (2 * ((n : ℝ) ^ 2))) :=
              Real.exp_lt_exp.2 harg
            _ = (Real.exp (Real.log (2 * ((n : ℝ) ^ 2))))⁻¹ := Real.exp_neg _
            _ = 1 / (2 * ((n : ℝ) ^ 2)) := by rw [Real.exp_log h2n2_pos, one_div]
        have hn2_pos : 0 < (n : ℝ) ^ 2 := by positivity
        calc
          ((U pins).card : ℝ) ≤ c₁ ^ T₁ * ((U []).card : ℝ) := hU₁
          _ ≤ c₁ ^ T₁ * ((n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hU0_le (pow_nonneg hc₁_nonneg T₁)
          _ ≤ Real.exp (- ((T₁ : ℝ) / (4 * B))) * ((n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hpow (le_of_lt hn2_pos)
          _ < (1 / (2 * ((n : ℝ) ^ 2))) * ((n : ℝ) ^ 2) :=
            mul_lt_mul_of_pos_right hexp_lt hn2_pos
          _ = 1 / 2 := by field_simp [ne_of_gt hn2_pos]
          _ < 1 := by norm_num
      have hU_zero : (U pins).card = 0 := by
        have : (U pins).card < 1 := by exact_mod_cast hU_lt1
        omega
      intro x y hxy
      by_contra hne
      have hIn : (x, y) ∈ U pins := Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨Finset.mem_univ x, Finset.mem_univ y⟩, hne, hxy⟩
      have := Finset.one_le_card.2 ⟨(x, y), hIn⟩
      omega
    · -- Case 2 (`4 * B * d < n`): apply `exists_discrete_pins_of_col_progress` directly!
      have hn_gt : 4 * B * (d : ℝ) < (n : ℝ) := not_le.1 hDense
      let μ : FinProb V := {
        prob := fun _ => 1 / (n : ℝ)
        prob_nonneg := fun _ => by positivity
        sum_prob := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact mul_one_div_cancel (ne_of_gt hn_pos_real)
      }
      let Vis : (V → ℕ) → Finset V → Prop := fun χ T => IsVisible χ T
      let tracked : Finset V := Finset.univ
      let col : List V → V → ℕ := cfgWlColor cfg.toEdgeConfig
      let stepPins : V → List V := fun u₀ => [u₀]
      let ρ : V → V → ℝ := fun u₀ r =>
        if u₀ ∈ cfg.fiber r kt then (4 * (n : ℝ)) / (d : ℝ) else 0
      let Γ : V → V → Finset V := fun _ r => insert r (cfg.fiber r kt)
      let D : ℕ := d + 1
      let η : ℝ := ((Λ : ℝ) + 2) / (d : ℝ)
      have hη_pos : 0 < η := by dsimp [η]; positivity
      have hRules : ObeysColListRules Vis col stepPins ρ Γ D := by
        refine {
          D_pos := by dsimp [D]; omega
          col_append_refines := cfgWlColor_append_refines cfg.toEdgeConfig
          vis_univ := fun _ _ _ _ => by simp
          rho_nonneg := fun u₀ r => by
            dsimp [ρ]; split_ifs <;> positivity
          gamma_recip_self := fun _ _ w _ => Finset.mem_insert_self w _
          gamma_card_le := fun _ r => by
            dsimp [Γ, D]
            calc
              (insert r (cfg.fiber r kt)).card ≤ (cfg.fiber r kt).card + 1 :=
                Finset.card_insert_le r _
              _ = d + 1 := by rw [hCardFiberKt r]
          restriction := ?_
          transfer := ?_
        }
        · intro u₀ pins x y r S _ hEq' hWL hρ_pos
          have hu₀_in : u₀ ∈ cfg.fiber r kt := by
            dsimp [ρ] at hρ_pos
            split_ifs at hρ_pos with h
            · exact h
            · linarith
          have hValPos : 0 < (4 * (n : ℝ)) / (d : ℝ) := by positivity
          have hFiltEq : S.filter (fun r' => ρ u₀ r' = ρ u₀ r) = S ∩ cfg.fiber u₀ k := by
            ext r'
            simp only [Finset.mem_filter, Finset.mem_inter, ρ, hu₀_in, ↓reduceIte]
            refine and_congr_right fun _ => ?_
            have hTr : u₀ ∈ cfg.fiber r' kt ↔ r' ∈ cfg.fiber u₀ k := by
              simp only [HomogeneousCoherentConfig.fiber, Finset.mem_filter, Finset.mem_univ,
                true_and, kt]
              exact ⟨fun h => by rw [cfg.color_symm r' u₀, h, cfg.transpose_involutive],
                     fun h => by rw [cfg.color_symm u₀ r', h]⟩
            split_ifs with h'
            · simp [hTr.1 h']
            · have hne0 : (0 : ℝ) ≠ (4 * (n : ℝ)) / (d : ℝ) := ne_of_lt hValPos
              simp [hne0, show r' ∉ cfg.fiber u₀ k from fun hm => h' (hTr.2 hm)]
          rw [hFiltEq]
          refine ⟨fun hm => hWL.1 (Finset.mem_inter.1 hm).1, fun more hEqMore T hVisT hrT => ?_⟩
          rw [List.append_assoc] at hEqMore hVisT
          have hu₀_pins : u₀ ∈ pins ++ ([u₀] ++ more) :=
            List.mem_append_right pins (List.mem_cons_self)
          have hVisFib : IsVisible (col (pins ++ ([u₀] ++ more))) (cfg.fiber u₀ k) :=
            isVisible_fiber_of_mem_pins cfg hu₀_pins k
          have hVisInter : IsVisible (col (pins ++ ([u₀] ++ more))) (T ∩ cfg.fiber u₀ k) := by
            intro a b hab
            simp only [Finset.mem_inter]
            rw [hVisT a b hab, hVisFib a b hab]
          have hrFib : r ∈ cfg.fiber u₀ k := by
            simp only [HomogeneousCoherentConfig.fiber, Finset.mem_filter, Finset.mem_univ,
              true_and] at hu₀_in ⊢
            rw [cfg.color_symm r u₀, hu₀_in, cfg.transpose_involutive]
          rcases hWL.2 ([u₀] ++ more) hEqMore (T ∩ cfg.fiber u₀ k) hVisInter
            (Finset.mem_inter.2 ⟨hrT, hrFib⟩) with ⟨z, hz⟩
          rcases Finset.mem_inter.1 hz with ⟨hzS, hzTF⟩
          rcases Finset.mem_inter.1 hzTF with ⟨hzT, hzF⟩
          exact ⟨z, Finset.mem_inter.2 ⟨Finset.mem_inter.2 ⟨hzS, hzF⟩, hzT⟩⟩
        · intro u₀ pins x y r w S _ _ hWL hw
          rcases Finset.mem_sdiff.1 hw with ⟨hwΓr, hwNotGS⟩
          refine ⟨hwNotGS, fun more hEqMore T hVisT hwT => ?_⟩
          rw [List.append_assoc] at hEqMore hVisT
          let T_back : Finset V := Finset.univ.filter (fun r' => (Γ u₀ r' ∩ T).Nonempty)
          have hVisBack : IsVisible (col (pins ++ (stepPins u₀ ++ more))) T_back :=
            isVisible_preimage_directedGamma cfg k (pins ++ (stepPins u₀ ++ more)) hVisT
          have hrBack : r ∈ T_back :=
            Finset.mem_filter.2 ⟨Finset.mem_univ r, ⟨w, Finset.mem_inter.2 ⟨hwΓr, hwT⟩⟩⟩
          rcases hWL.2 (stepPins u₀ ++ more) hEqMore T_back hVisBack hrBack with ⟨r', hr'⟩
          rcases Finset.mem_inter.1 hr' with ⟨hr'S, hr'Back⟩
          rcases (Finset.mem_filter.1 hr'Back).2 with ⟨z, hz⟩
          rcases Finset.mem_inter.1 hz with ⟨hzΓ, hzT⟩
          exact ⟨z, Finset.mem_inter.2 ⟨Finset.mem_biUnion.2 ⟨r', hr'S, hzΓ⟩, hzT⟩⟩
      have hWeightLB : ∀ (pins : List V) (x y : V),
          x ≠ y → col pins x = col pins y →
          1 / B ≤ colPairWeight Vis tracked col pins x y := by
        intro pins x y hne hundist
        let Fx := cfg.fiber x kt
        let Fy := cfg.fiber y kt
        have hWL_Fx : ∀ r ∈ Fx \ Fy, IsColWitnessList Vis col pins x y r Fy := by
          intro r hr
          refine ⟨(Finset.mem_sdiff.1 hr).2, fun more hEqMore T hVisT hrT => ?_⟩
          have hSt := cfgWlColor_stable cfg.toEdgeConfig (pins ++ more) x y hEqMore kt T hVisT
          have hFilt : ∀ u : V, T.filter (fun z => cfg.color u z = kt) = cfg.fiber u kt ∩ T := by
            intro u; ext z; simp [HomogeneousCoherentConfig.fiber, and_comm]
          rw [hFilt x, hFilt y] at hSt
          have hPosX : 1 ≤ (Fx ∩ T).card :=
            Finset.one_le_card.2 ⟨r, Finset.mem_inter.2 ⟨(Finset.mem_sdiff.1 hr).1, hrT⟩⟩
          have hPosY : 1 ≤ (Fy ∩ T).card := by dsimp [Fx, Fy] at hPosX ⊢; omega
          exact Finset.card_pos.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one hPosY)
        have hUniv : ∀ p : List V, Vis (col p) Finset.univ := fun _ _ _ _ => by simp
        have hDiffCard : d - Λ ≤ (Fx \ Fy).card := by
          have hIntLe : (Fx ∩ Fy).card ≤ Λ :=
            card_fiber_transpose_inter_le_maxInOverlap cfg k hne
          have h1 := Finset.card_sdiff_add_card_inter Fx Fy
          rw [hCardFiberKt x] at h1
          omega
        have hHalf : (1 : ℝ) / 2 ≤ ((Fx \ Fy).card : ℝ) / (d : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) hd_pos_real]
          have hNat : d ≤ 2 * (Fx \ Fy).card := by dsimp [d, Λ] at hSep ⊢; omega
          have hReal : (d : ℝ) ≤ 2 * ((Fx \ Fy).card : ℝ) := by exact_mod_cast hNat
          linarith
        calc
          1 / B ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hB_ge2
          _ ≤ ((Fx \ Fy).card : ℝ) / (d : ℝ) := hHalf
          _ = ∑ _r ∈ Fx \ Fy, (1 / (Fy.card : ℝ)) := by
            rw [hCardFiberKt y, Finset.sum_const, nsmul_eq_mul, mul_one_div]
          _ ≤ ∑ r ∈ Fx \ Fy, colElemWeight Vis col pins x y r :=
            Finset.sum_le_sum fun r hr =>
              le_colElemWeight_of_isColWitnessList hUniv hundist (hWL_Fx r hr)
          _ ≤ ∑ r ∈ tracked, colElemWeight Vis col pins x y r :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun r _ _ => colElemWeight_nonneg Vis col pins x y r)
          _ = colPairWeight Vis tracked col pins x y := rfl
      have hPosLabel : ∀ (u₀ r : V), 0 < ρ u₀ r → 4 * B ≤ ρ u₀ r := by
        intro u₀ r hpos
        dsimp [ρ] at hpos ⊢
        split_ifs at hpos ⊢ with h
        · rw [le_div_iff₀ hd_pos_real]
          linarith
        · linarith
      have hExpRho : ∀ r ∈ tracked, 1 ≤ μ.expect (fun u₀ => ρ u₀ r) := by
        intro r _
        dsimp [FinProb.expect, μ, ρ]
        rw [show (∑ x : V, 1 / (n : ℝ) * (if x ∈ cfg.fiber r kt then 4 * (n : ℝ) / (d : ℝ) else 0)) =
            ∑ x ∈ cfg.fiber r kt, (1 / (n : ℝ)) * (4 * (n : ℝ) / (d : ℝ)) by
          calc
            ∑ x : V, 1 / (n : ℝ) * (if x ∈ cfg.fiber r kt then 4 * (n : ℝ) / (d : ℝ) else 0)
              = ∑ x : V, (if x ∈ cfg.fiber r kt then 1 / (n : ℝ) * (4 * (n : ℝ) / (d : ℝ)) else 0) := by
                refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
            _ = ∑ x ∈ Finset.univ.filter (fun x => x ∈ cfg.fiber r kt),
                  1 / (n : ℝ) * (4 * (n : ℝ) / (d : ℝ)) := (Finset.sum_filter _ _).symm
            _ = _ := by congr 1; ext x; simp]
        rw [Finset.sum_const, hCardFiberKt r, nsmul_eq_mul]
        have : (d : ℝ) * (1 / (n : ℝ) * (4 * (n : ℝ) / (d : ℝ))) = 4 := by
          field_simp [ne_of_gt hn_pos_real, ne_of_gt hd_pos_real]
        linarith
      have hOverlapReal : (n : ℝ) * ((max 1 Λ : ℕ) : ℝ) ≤ (K : ℝ) * ((d : ℝ) ^ 2) := by
        exact_mod_cast hOverlapK
      have hΛ_le_max : (Λ : ℝ) ≤ ((max 1 Λ : ℕ) : ℝ) := by exact_mod_cast (le_max_right 1 Λ)
      have h1_le_max : (1 : ℝ) ≤ ((max 1 Λ : ℕ) : ℝ) := by exact_mod_cast (le_max_left 1 Λ)
      have hExpPair : ∀ r ∈ tracked, ∀ r' : V, r' ≠ r →
          μ.expect (fun u₀ => ρ u₀ r * ρ u₀ r') ≤ B := by
        intro r _ r' hne
        dsimp [FinProb.expect, μ, ρ]
        let I := cfg.fiber r kt ∩ cfg.fiber r' kt
        have hSumEq : (∑ u₀ : V, 1 / (n : ℝ) *
            ((if u₀ ∈ cfg.fiber r kt then 4 * (n : ℝ) / (d : ℝ) else 0) *
             (if u₀ ∈ cfg.fiber r' kt then 4 * (n : ℝ) / (d : ℝ) else 0))) =
            (I.card : ℝ) * ((1 / (n : ℝ)) * ((4 * (n : ℝ) / (d : ℝ)) ^ 2)) := by
          have h1 : ∀ u₀ : V,
              1 / (n : ℝ) *
                ((if u₀ ∈ cfg.fiber r kt then 4 * (n : ℝ) / (d : ℝ) else 0) *
                 (if u₀ ∈ cfg.fiber r' kt then 4 * (n : ℝ) / (d : ℝ) else 0)) =
              if u₀ ∈ I then (1 / (n : ℝ)) * ((4 * (n : ℝ) / (d : ℝ)) ^ 2) else 0 := by
            intro u₀
            by_cases h1 : u₀ ∈ cfg.fiber r kt <;> by_cases h2 : u₀ ∈ cfg.fiber r' kt
            · have hI : u₀ ∈ I := Finset.mem_inter.2 ⟨h1, h2⟩
              simp [h1, h2, hI, sq]
            · have hI : u₀ ∉ I := fun h => h2 (Finset.mem_inter.1 h).2
              simp [h1, h2, hI]
            · have hI : u₀ ∉ I := fun h => h1 (Finset.mem_inter.1 h).1
              simp [h1, h2, hI]
            · have hI : u₀ ∉ I := fun h => h1 (Finset.mem_inter.1 h).1
              simp [h1, h2, hI]
          simp_rw [h1]
          rw [← Finset.sum_filter]
          have hF : Finset.univ.filter (fun u₀ => u₀ ∈ I) = I := by ext u₀; simp
          rw [hF, Finset.sum_const, nsmul_eq_mul]
        rw [hSumEq]
        have hI_le : (I.card : ℝ) ≤ (Λ : ℝ) := by
          exact_mod_cast (card_fiber_transpose_inter_le_maxInOverlap cfg k hne.symm)
        calc
          (I.card : ℝ) * ((1 / (n : ℝ)) * ((4 * (n : ℝ) / (d : ℝ)) ^ 2))
            ≤ (Λ : ℝ) * ((1 / (n : ℝ)) * ((4 * (n : ℝ) / (d : ℝ)) ^ 2)) :=
              mul_le_mul_of_nonneg_right hI_le (by positivity)
          _ = 16 * ((n : ℝ) * (Λ : ℝ)) / ((d : ℝ) ^ 2) := by
              field_simp [ne_of_gt hn_pos_real, ne_of_gt hd_pos_real]; ring
          _ ≤ 16 * ((n : ℝ) * ((max 1 Λ : ℕ) : ℝ)) / ((d : ℝ) ^ 2) := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              nlinarith [hΛ_le_max, hn_pos_real]
          _ ≤ 16 * ((K : ℝ) * ((d : ℝ) ^ 2)) / ((d : ℝ) ^ 2) := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              nlinarith [hOverlapReal]
          _ = 16 * (K : ℝ) := by field_simp [ne_of_gt hd_pos_real]
          _ ≤ B := by
              dsimp [B]
              have : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
              linarith
      have hExpSq : ∀ r ∈ tracked, η * μ.expect (fun u₀ => (ρ u₀ r) ^ 2) ≤ B := by
        intro r _
        dsimp [FinProb.expect, μ, ρ, η]
        have hSumEq : (∑ u₀ : V, 1 / (n : ℝ) *
            ((if u₀ ∈ cfg.fiber r kt then 4 * (n : ℝ) / (d : ℝ) else 0) ^ 2)) =
            (d : ℝ) * ((1 / (n : ℝ)) * ((4 * (n : ℝ) / (d : ℝ)) ^ 2)) := by
          have h1 : ∀ u₀ : V,
              1 / (n : ℝ) * ((if u₀ ∈ cfg.fiber r kt then 4 * (n : ℝ) / (d : ℝ) else 0) ^ 2) =
              if u₀ ∈ cfg.fiber r kt then (1 / (n : ℝ)) * ((4 * (n : ℝ) / (d : ℝ)) ^ 2) else 0 := by
            intro u₀; split_ifs <;> ring
          simp_rw [h1]
          rw [← Finset.sum_filter]
          have hF : Finset.univ.filter (fun u₀ => u₀ ∈ cfg.fiber r kt) = cfg.fiber r kt := by
            ext u₀; simp
          rw [hF, Finset.sum_const, hCardFiberKt r, nsmul_eq_mul]
        rw [hSumEq]
        calc
          ((Λ : ℝ) + 2) / (d : ℝ) * ((d : ℝ) * (1 / (n : ℝ) * (4 * (n : ℝ) / (d : ℝ)) ^ 2))
            = 16 * ((n : ℝ) * ((Λ : ℝ) + 2)) / ((d : ℝ) ^ 2) := by
              field_simp [ne_of_gt hn_pos_real, ne_of_gt hd_pos_real]; ring
          _ ≤ 16 * (3 * ((n : ℝ) * ((max 1 Λ : ℕ) : ℝ))) / ((d : ℝ) ^ 2) := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              nlinarith [hΛ_le_max, h1_le_max, hn_pos_real]
          _ ≤ 48 * ((K : ℝ) * ((d : ℝ) ^ 2)) / ((d : ℝ) ^ 2) := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              nlinarith [hOverlapReal]
          _ = 48 * (K : ℝ) := by field_simp [ne_of_gt hd_pos_real]
          _ ≤ B := by
              dsimp [B]
              have : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
              linarith
      have hExpReach : ∀ r ∈ tracked,
          (D : ℝ) / B ≤ μ.expect (fun u₀ => (((Γ u₀ r ∩ tracked).erase r).card : ℝ)) := by
        intro r _
        have hrNot : r ∉ cfg.fiber r kt := by
          intro hm
          have : cfg.color r r = kt := (Finset.mem_filter.1 hm).2
          rw [(cfg.color_diag_iff r r).2 rfl] at this
          apply hk
          have hkt_eq : cfg.diagColor = cfg.transpose k := this
          rw [← cfg.transpose_involutive k, ← hkt_eq, cfg.transpose_diagColor]
        have hCard : ∀ u₀ : V, ((Γ u₀ r ∩ tracked).erase r).card = d := by
          intro u₀
          dsimp [Γ, tracked]
          rw [Finset.inter_univ, Finset.erase_insert hrNot, hCardFiberKt r]
        simp_rw [hCard]
        rw [μ.expect_const]
        dsimp [D]
        push_cast
        rw [div_le_iff₀ hB_pos]
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
        nlinarith [hB_ge2, hd1]
      have hExpOverlap : ∀ r ∈ tracked, ∀ r' : V, r' ≠ r →
          μ.expect (fun u₀ => ((Γ u₀ r ∩ Γ u₀ r').card : ℝ)) ≤ η * (D : ℝ) := by
        intro r _ r' hne
        have hPt : ∀ u₀ : V, (Γ u₀ r ∩ Γ u₀ r').card ≤ Λ + 2 := by
          intro u₀
          dsimp [Γ]
          have hSub : insert r (cfg.fiber r kt) ∩ insert r' (cfg.fiber r' kt) ⊆
              insert r (insert r' (cfg.fiber r kt ∩ cfg.fiber r' kt)) := by
            intro z hz
            rcases Finset.mem_inter.1 hz with ⟨hz1, hz2⟩
            rcases Finset.mem_insert.1 hz1 with rfl | h1
            · exact Finset.mem_insert_self z _
            · rcases Finset.mem_insert.1 hz2 with rfl | h2
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_self z _)
              · exact Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (Finset.mem_inter.2 ⟨h1, h2⟩))
          calc
            (insert r (cfg.fiber r kt) ∩ insert r' (cfg.fiber r' kt)).card
              ≤ (insert r (insert r' (cfg.fiber r kt ∩ cfg.fiber r' kt))).card :=
                Finset.card_le_card hSub
            _ ≤ (insert r' (cfg.fiber r kt ∩ cfg.fiber r' kt)).card + 1 :=
                Finset.card_insert_le _ _
            _ ≤ (cfg.fiber r kt ∩ cfg.fiber r' kt).card + 1 + 1 :=
                Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ ≤ Λ + 2 := by
                have hle : (cfg.fiber r kt ∩ cfg.fiber r' kt).card ≤ Λ :=
                  card_fiber_transpose_inter_le_maxInOverlap cfg k hne.symm
                omega
        calc
          μ.expect (fun u₀ => ((Γ u₀ r ∩ Γ u₀ r').card : ℝ))
            ≤ μ.expect (fun _ => ((Λ : ℝ) + 2)) :=
              μ.expect_mono fun u₀ => by exact_mod_cast hPt u₀
          _ = (Λ : ℝ) + 2 := μ.expect_const _
          _ = η * (d : ℝ) := by dsimp [η]; field_simp [ne_of_gt hd_pos_real]
          _ ≤ η * (D : ℝ) := by
              refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hη_pos)
              dsimp [D]; push_cast; linarith
      rcases exists_discrete_pins_of_col_progress μ Vis tracked col stepPins ρ Γ D 1 B η
        hn_ge2 (Finset.univ_nonempty_iff.2 hVne) hB_ge2 hη_pos (fun _ => by simp [stepPins])
        hRules hWeightLB hPosLabel hExpRho hExpPair hExpSq hExpReach hExpOverlap with
        ⟨pins, hlen, hDisc⟩
      refine ⟨pins, ?_, hDisc⟩
      have hnot1 : ¬ (Fintype.card V ≤ 1) := hn1
      unfold directedOverlapPinBound
      simp only [hnot1, ↓reduceIte]
      have hEqArg : 2 * B * (tracked.card : ℝ) * ((Fintype.card V : ℝ) ^ 2) =
          2 * B * ((n : ℝ) ^ 3) := by
        simp [tracked, n]; ring
      rw [one_mul, hEqArg] at hlen
      exact hlen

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
  · have hEmpty : IsEmpty V := Fintype.card_eq_zero_iff.1 hV0
    have hSub : Subsingleton (ConfigAut cfg.toEdgeConfig) := ⟨fun a b => by
      have heq : a.toEquiv = b.toEquiv := by ext x; exact IsEmpty.elim hEmpty x
      cases a; cases b; congr⟩
    have hNeAut : Nonempty (ConfigAut cfg.toEdgeConfig) :=
      ⟨{ toEquiv := Equiv.refl V, map_color' := fun _ _ => rfl }⟩
    have hCard1 : Nat.card (ConfigAut cfg.toEdgeConfig) = 1 :=
      Nat.card_eq_one_iff_unique.2 ⟨hSub, hNeAut⟩
    have hB0 : directedOverlapPinBound (Fintype.card V) K₀ = 0 := by
      rw [hV0]; simp [directedOverlapPinBound]
    rw [hCard1, hB0, pow_zero]
  · exact (card_configAut_le_pow_of_isDiscrete cfg.toEdgeConfig hDisc).trans
      (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hV0) hlen)

/-- Asymmetric diameter-2 low-`λ` splitting and automorphism bound for arbitrary-rank primitive
coherent configurations (exponentially improving Sun & Wilmes, `arXiv:1510.02195`, Lemma 3.4(a) /
*STOC 2015* Lemma 2.4(a) from `O(|V|^{1/4} (log |V|)^{1/2})` to
`O((min (2 K₀) |V|)^4 log |V|) ≤ O(K₀^4 log |V|)` in the bounded-correlation regime, with **zero**
upper bound on the transpose parameter `λ_{k^*}`): if `ρ^3 < n_1^2`, `2 * ρ + 2 ≤ |V|`, and some
(possibly asymmetric) nondominant color `k ∈ J` satisfies `|V| * λ_k ≤ K₀ * n_k * n_ℓ` and
`4 * λ_k + 4 ≤ n_ℓ` for every `ℓ ∈ J`, then naive 1-WL refinement splits `cfg` within
`directedOverlapPinBound |V| (2 * K₀)` pins. -/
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
  let H := cfg.toHomogeneousCoherentConfig
  let n := Fintype.card V
  let n₁ := cfg.valency domColor
  let ρ := cfg.nondomDeg domColor
  let dk := cfg.valency k
  let kt := cfg.transpose k
  let lam := cfg.nondomLambda domColor k
  have hk_ne_diag : k ≠ cfg.diagColor := (H.mem_nondomColors_iff domColor k).1 hk |>.2
  have hn_eq : n = 1 + n₁ + ρ := H.card_V_eq_one_add_dom_add_nondom hDomNe
  have hn_le_2n₁ : n ≤ 2 * n₁ := by omega
  have hValSq : n₁ ≤ dk ^ 2 := (pcc_valency_sq_ge_dom_of_cube_lt cfg hDomNe hDomSymm hCube hk).2
  have hdk_le_ρ : dk ≤ ρ :=
    Finset.single_le_sum (f := cfg.valency) (fun _ _ => Nat.zero_le _) hk
  have hdk_ge4 : 4 ≤ dk := by
    have := hLamSmall k hk
    dsimp [dk, lam]; omega
  have hRowSum : 1 + cfg.p k k domColor + lam = dk :=
    one_add_p_dom_add_nondomLambda_eq_valency H hDomNe hk_ne_diag
  have hpDom_le : cfg.p k k domColor ≤ dk - 1 := by omega
  -- Bound `cfg.p ℓ kt k` for every `ℓ ≠ diagColor`.
  have hEachOverlap : ∀ ℓ ∈ (Finset.univ : Finset C).erase cfg.diagColor,
      n * cfg.p ℓ kt k ≤ (2 * K₀) * dk ^ 2 ∧
      2 * cfg.p ℓ kt k + 2 ≤ dk := by
    intro ℓ hℓEr
    have hℓ_ne_diag : ℓ ≠ cfg.diagColor := (Finset.mem_erase.1 hℓEr).1
    by_cases hℓ_dom : ℓ = domColor
    · subst ℓ
      have hTri := valency_mul_p_transpose_eq H domColor k
      rw [hDomSymm] at hTri
      have hn₁p_le : n₁ * cfg.p domColor kt k ≤ dk * (dk - 1) := by
        calc
          n₁ * cfg.p domColor kt k = dk * cfg.p k k domColor := hTri
          _ ≤ dk * (dk - 1) := Nat.mul_le_mul_left dk hpDom_le
      refine ⟨?_, ?_⟩
      · calc
          n * cfg.p domColor kt k ≤ (2 * n₁) * cfg.p domColor kt k :=
            Nat.mul_le_mul_right _ hn_le_2n₁
          _ = 2 * (n₁ * cfg.p domColor kt k) := by ring
          _ ≤ 2 * (dk * (dk - 1)) := Nat.mul_le_mul_left 2 hn₁p_le
          _ ≤ 2 * (dk ^ 2) := by
            refine Nat.mul_le_mul_left 2 ?_
            calc
              dk * (dk - 1) ≤ dk * dk := Nat.mul_le_mul_left dk (Nat.sub_le dk 1)
              _ = dk ^ 2 := (sq dk).symm
          _ ≤ (2 * K₀) * dk ^ 2 := by nlinarith [hK₀]
      · by_contra hgt
        have h2p : dk - 1 ≤ 2 * cfg.p domColor kt k := by omega
        have hn₁_mul : n₁ * (dk - 1) ≤ 2 * dk * (dk - 1) := by
          calc
            n₁ * (dk - 1) ≤ n₁ * (2 * cfg.p domColor kt k) := Nat.mul_le_mul_left n₁ h2p
            _ = 2 * (n₁ * cfg.p domColor kt k) := by ring
            _ ≤ 2 * (dk * (dk - 1)) := Nat.mul_le_mul_left 2 hn₁p_le
            _ = 2 * dk * (dk - 1) := by ring
        have hn₁_le_2dk : n₁ ≤ 2 * dk :=
          Nat.le_of_mul_le_mul_right hn₁_mul (by omega : 0 < dk - 1)
        have hdk3_lt : dk ^ 3 < n₁ ^ 2 :=
          lt_of_le_of_lt (Nat.pow_le_pow_left hdk_le_ρ 3) hCube
        have h4dk2 : n₁ ^ 2 ≤ 4 * dk ^ 2 := by nlinarith [hn₁_le_2dk]
        have hdk3_ge : 4 * dk ^ 2 ≤ dk ^ 3 := by
          calc
            4 * dk ^ 2 ≤ dk * dk ^ 2 := Nat.mul_le_mul_right (dk ^ 2) hdk_ge4
            _ = dk ^ 3 := by ring
        omega
    · have hℓJ : ℓ ∈ cfg.nondomColors domColor :=
        (H.mem_nondomColors_iff domColor ℓ).2 ⟨hℓ_dom, hℓ_ne_diag⟩
      have hℓtJ : cfg.transpose ℓ ∈ cfg.nondomColors domColor :=
        H.nondomColors_transpose_mem hDomSymm hℓJ
      have hp_le_lam : cfg.p k k (cfg.transpose ℓ) ≤ lam :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hℓtJ
      have hTri := valency_mul_p_transpose_eq H ℓ k
      have hValP_le : cfg.valency ℓ * cfg.p ℓ kt k ≤ dk * lam := by
        calc
          cfg.valency ℓ * cfg.p ℓ kt k = dk * cfg.p k k (cfg.transpose ℓ) := hTri
          _ ≤ dk * lam := Nat.mul_le_mul_left dk hp_le_lam
      have hValPos : 0 < cfg.valency ℓ := Nat.lt_of_lt_of_le Nat.zero_lt_one (H.valency_pos ℓ)
      refine ⟨?_, ?_⟩
      · have hMul : (n * cfg.p ℓ kt k) * cfg.valency ℓ ≤ ((2 * K₀) * dk ^ 2) * cfg.valency ℓ := by
          calc
            (n * cfg.p ℓ kt k) * cfg.valency ℓ = n * (cfg.valency ℓ * cfg.p ℓ kt k) := by ring
            _ ≤ n * (dk * lam) := Nat.mul_le_mul_left n hValP_le
            _ = dk * (n * lam) := by ring
            _ ≤ dk * (K₀ * dk * cfg.valency ℓ) := Nat.mul_le_mul_left dk (hLamCorr ℓ hℓJ)
            _ = (K₀ * dk ^ 2) * cfg.valency ℓ := by ring
            _ ≤ ((2 * K₀) * dk ^ 2) * cfg.valency ℓ := by
              refine Nat.mul_le_mul_right _ ?_
              nlinarith
        exact Nat.le_of_mul_le_mul_right hMul hValPos
      · have hSmallℓ := hLamSmall ℓ hℓJ
        have hSmallk := hLamSmall k hk
        have h4p : (4 * lam + 4) * cfg.p ℓ kt k ≤ dk * lam := by
          calc
            (4 * lam + 4) * cfg.p ℓ kt k ≤ cfg.valency ℓ * cfg.p ℓ kt k :=
              Nat.mul_le_mul_right _ hSmallℓ
            _ ≤ dk * lam := hValP_le
        have hMul : (2 * cfg.p ℓ kt k + 2) * (4 * lam + 4) ≤ dk * (4 * lam + 4) := by
          calc
            (2 * cfg.p ℓ kt k + 2) * (4 * lam + 4)
              = 2 * ((4 * lam + 4) * cfg.p ℓ kt k) + 2 * (4 * lam + 4) := by ring
            _ ≤ 2 * (dk * lam) + 2 * dk := Nat.add_le_add
                (Nat.mul_le_mul_left 2 h4p) (Nat.mul_le_mul_left 2 hSmallk)
            _ = dk * (2 * lam + 2) := by ring
            _ ≤ dk * (4 * lam + 4) := Nat.mul_le_mul_left dk (by omega)
        exact Nat.le_of_mul_le_mul_right hMul (by omega : 0 < 4 * lam + 4)
  have hMaxOverlap : n * max 1 (maxInOverlap H k) ≤ (2 * K₀) * dk ^ 2 := by
    rcases max_cases 1 (maxInOverlap H k) with ⟨hEq, _⟩ | ⟨hEq, _⟩
    · rw [hEq, Nat.mul_one]
      calc
        n ≤ 2 * n₁ := hn_le_2n₁
        _ ≤ 2 * dk ^ 2 := Nat.mul_le_mul_left 2 hValSq
        _ ≤ (2 * K₀) * dk ^ 2 := by nlinarith [hK₀]
    · rw [hEq]
      by_cases hMax0 : maxInOverlap H k = 0
      · rw [hMax0, Nat.mul_zero]; exact Nat.zero_le _
      · have hNonemptyEr : ((Finset.univ : Finset C).erase cfg.diagColor).Nonempty :=
          ⟨k, Finset.mem_erase.2 ⟨hk_ne_diag, Finset.mem_univ k⟩⟩
        rcases Finset.exists_mem_eq_sup _ hNonemptyEr (fun ℓ => cfg.p ℓ kt k) with
          ⟨ℓ₀, hℓ₀Er, hSupEq⟩
        change maxInOverlap H k = cfg.p ℓ₀ kt k at hSupEq
        rw [hSupEq]
        exact (hEachOverlap ℓ₀ hℓ₀Er).1
  have hSep : 2 * maxInOverlap H k + 2 ≤ dk := by
    have hSupLe : maxInOverlap H k ≤ (dk - 2) / 2 := by
      refine Finset.sup_le fun ℓ hℓEr => ?_
      have h2 := (hEachOverlap ℓ hℓEr).2
      dsimp [H, kt] at h2 ⊢
      omega
    omega
  exact coherentConfig_directed_overlap_card_aut_bound H hk_ne_diag (by omega : 1 ≤ 2 * K₀)
    hMaxOverlap hSep

end DirectedOverlapSplitting

end TruthMines.NonGeometricConfigSplitting
