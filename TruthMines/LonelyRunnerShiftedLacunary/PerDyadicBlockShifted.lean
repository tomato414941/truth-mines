import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Set.Card
import TruthMines.LonelyRunnerShiftedLacunary.NonDyadicLacunaryMeasure

set_option autoImplicit false

/-!
# Shifted Per-Dyadic-Block Lonely Runner Bounds (`|T ∩ (2^j, 2^{j+1}]| ≤ C`)

Machine-checked improvements over Theorems 8, 9, and 10 of M. Rosenfeld and A. Shen,
*Local obstructions in sequences revisited* (`arXiv:2503.20529v1`, Mar 2025, Sections 7–8,
pp. 10–13; see also M. Rosenfeld, `arXiv:2509.14111v2`, Oct 2025, Section 8, Theorem 9) under
their **exact per-dyadic-block multiplicity hypothesis**
`∀ j : ℤ, |T ∩ (2^j, 2^{j+1}]| ≤ C`, extended simultaneously to **arbitrary real phase shifts**
`s_v ∈ ℝ` and (for `C ≥ 3` and `C → ∞`) **strictly positive good-times Lebesgue measure** on
`[0, 1)`:

1. **Shifted `C = 1` Base-`8` Multi-Cut Nested-Interval Bound (`δ = 3 / 125 > 1 / 42 > 1 / 64`,
   `per_dyadic_block_1_real_shifted_loneliness`, `per_dyadic_block_1_int_shifted_loneliness`)**:
   Under `∀ j : ℤ, |T ∩ (2^j, 2^{j+1}]| ≤ 1`, Rosenfeld and Shen (`arXiv:2503.20529v1`,
   Theorems 8 and 9, p. 12) establish unshifted `δ = 1 / 64 = 0.015625`. Grouping three
   consecutive dyadic blocks into base-`8` superblocks of scaled window `L = (1 + δ) / 4 = 32 / 125`
   limits strictly interior cuts to at most `1 + 1 + 2 = 4` (`≤ 5` surviving pieces) and total
   bad-set measure loss to `< 4 δ`, leaving a closed good subinterval of length `≥ L / 8` at every
   scale and establishing **`δ = 3 / 125 = 0.024`** (`1.536×` larger than `1 / 64`) uniformly over
   all real shifts `s` for arbitrary (finite or infinite) `T ⊆ ℤ_{>0}` (`θ ∈ [0, 1)`) and
   arbitrary `T ⊆ [t₀, ∞) ⊂ ℝ_{>0}` (`t₀ > 0`).
2. **Explicit Shifted Positive-Measure Bounds for All `C ≥ 4` (`1 / (49 C log₂ C)`) and All
   `C ≥ 3` (`1 / (61 C log₂ C)`) (`per_dyadic_block_shifted_all_C_ge_4_measure`,
   `per_dyadic_block_shifted_all_C_ge_4_infinite`,
   `per_dyadic_block_shifted_all_C_ge_3_measure`,
   `per_dyadic_block_shifted_all_C_ge_3_infinite`)**:
   Under `∀ j : ℤ, |T ∩ (2^j, 2^{j+1}]| ≤ C`, Rosenfeld and Shen (`arXiv:2503.20529v1`,
   Theorem 10, p. 13) prove unshifted existence at `δ = 1 / (64 C log₂ C)` for `C ≥ 2`
   (improving Peres–Schlag 2010 `1 / (240 C log₂ C)`). By pruning connected good components once
   every `m = 6` dyadic blocks at uniform superblock scale `μ_s = h₀ · 2^{-(6(s+1)-1)}` (so lower
   sub-blocks `u < 5` pay geometrically attenuated boundary expansion `h₀ · 2^{u - 5}`), we prove
   strictly positive good-times Lebesgue measure on `[0, 1)` for finite `F ⊂ ℤ_{>0}` and
   simultaneous `θ ∈ [0, 1)` for arbitrary `T ⊆ ℤ_{>0}` uniformly across all real shifts `s_v ∈ ℝ`
   at **`δ = 1 / (49 C log₂ C)`** for all `C ≥ 4` and **`δ = 1 / (61 C log₂ C)`** for all `C ≥ 3`.
3. **Asymptotic `2 e` Shifted Positive-Measure Per-Dyadic-Block Theorem
   (`per_dyadic_block_shifted_asymptotic_2e_measure`,
   `per_dyadic_block_shifted_asymptotic_2e_infinite`)**:
   For **every** `c > 2 e` (`2 e ≈ 5.4366`), there exists `C₀ : ℕ` such that for all `C ≥ C₀`,
   every finite `F ⊂ ℤ_{>0}` satisfying `∀ j : ℤ, |F ∩ (2^j, 2^{j+1}]| ≤ C` and arbitrary real
   phase shifts `s : ℤ → ℝ` achieves strictly positive good-times Lebesgue measure on `[0, 1)` at
   threshold **`δ = 1 / (c C log₂ C)`**, and every (finite or infinite) `T ⊆ ℤ_{>0}` with
   `∀ j : ℤ, |T ∩ (2^j, 2^{j+1}]| ≤ C` admits `θ ∈ [0, 1)` achieving
   `1 / (c C log₂ C) ≤ distInt (v θ + s v)` for all `v ∈ T`, strictly improving the unshifted
   `3 e ≈ 8.1548` asymptotic constant of Rosenfeld and Shen (`arXiv:2503.20529v1`, Theorem 9).
-/

namespace TruthMines.LonelyRunnerShiftedLacunary

open scoped BigOperators
open MeasureTheory Set TruthMines.LonelyRunnerSpectralGap

/-! ### Part I: Base-`8` Multi-Cut Nested-Interval Engine for `C = 1` (`δ = 3 / 125`) -/

private def pdUnion : List (ℝ × ℝ) → Set ℝ
  | [] => ∅
  | p :: ps => Set.Icc p.1 p.2 ∪ pdUnion ps

private def pdOpenUnion : List (ℝ × ℝ) → Set ℝ
  | [] => ∅
  | p :: ps => Set.Ioo p.1 p.2 ∪ pdOpenUnion ps

private def pdLen : List (ℝ × ℝ) → ℝ
  | [] => 0
  | p :: ps => (p.2 - p.1) + pdLen ps

private lemma mem_pdUnion {t : ℝ} {L : List (ℝ × ℝ)} :
    t ∈ pdUnion L ↔ ∃ p ∈ L, t ∈ Set.Icc p.1 p.2 := by
  induction L with
  | nil => simp [pdUnion]
  | cons p ps ih =>
      simp only [pdUnion, Set.mem_union, ih, List.mem_cons]
      constructor
      · rintro (hp | ⟨q, hq, htq⟩)
        · exact ⟨p, Or.inl rfl, hp⟩
        · exact ⟨q, Or.inr hq, htq⟩
      · rintro ⟨q, rfl | hq, htq⟩
        · exact Or.inl htq
        · exact Or.inr ⟨q, hq, htq⟩

private lemma measurableSet_pdUnion (L : List (ℝ × ℝ)) : MeasurableSet (pdUnion L) := by
  induction L with
  | nil => exact MeasurableSet.empty
  | cons _ ps ih => exact measurableSet_Icc.union ih

private lemma isClosed_pdUnion (L : List (ℝ × ℝ)) : IsClosed (pdUnion L) := by
  induction L with
  | nil => exact isClosed_empty
  | cons _ ps ih => exact isClosed_Icc.union ih

private lemma pdLen_nonneg {L : List (ℝ × ℝ)} (h : ∀ p ∈ L, p.1 ≤ p.2) : 0 ≤ pdLen L := by
  induction L with
  | nil => simp [pdLen]
  | cons p ps ih =>
      simp only [pdLen]
      exact add_nonneg (sub_nonneg.mpr (h p List.mem_cons_self))
        (ih fun q hq ↦ h q (List.mem_cons_of_mem p hq))

private lemma volume_pdUnion_eq {L : List (ℝ × ℝ)}
    (hle : ∀ p ∈ L, p.1 ≤ p.2)
    (hpair : L.Pairwise (fun p q ↦ Disjoint (Set.Icc p.1 p.2) (Set.Icc q.1 q.2))) :
    volume (pdUnion L) = ENNReal.ofReal (pdLen L) := by
  induction L with
  | nil => simp [pdUnion, pdLen]
  | cons p ps ih =>
      rcases List.pairwise_cons.mp hpair with ⟨hd_head, hp_tail⟩
      have hle_tail : ∀ q ∈ ps, q.1 ≤ q.2 := fun q hq ↦ hle q (List.mem_cons_of_mem p hq)
      have hdisj : Disjoint (Set.Icc p.1 p.2) (pdUnion ps) := by
        rw [Set.disjoint_left]
        intro t htp htps
        rcases mem_pdUnion.mp htps with ⟨q, hq, htq⟩
        exact Set.disjoint_left.mp (hd_head q hq) htp htq
      simp only [pdUnion, pdLen]
      rw [measure_union hdisj (measurableSet_pdUnion ps), Real.volume_Icc, ih hle_tail hp_tail,
        ENNReal.ofReal_add (sub_nonneg.mpr (hle p List.mem_cons_self)) (pdLen_nonneg hle_tail)]

/-- Non-degenerate pairwise-disjoint closed subintervals of `[a, b]`. -/
private def IsSubIntervalList (a b : ℝ) (L : List (ℝ × ℝ)) : Prop :=
  (∀ p ∈ L, a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b) ∧
    L.Pairwise (fun p q ↦ Disjoint (Set.Icc p.1 p.2) (Set.Icc q.1 q.2))

private noncomputable def punchOpenOne (l r : ℝ) (p : ℝ × ℝ) : List (ℝ × ℝ) := by
  classical
  exact (if p.1 < min p.2 l then [(p.1, min p.2 l)] else []) ++
    (if max p.1 r < p.2 then [(max p.1 r, p.2)] else [])

private noncomputable def punchOpenList (l r : ℝ) (L : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  L.flatMap (punchOpenOne l r)

private lemma punchOpenOne_props {a b l r : ℝ} {p : ℝ × ℝ}
    (hlr : l < r) (hp : a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b) :
    (∀ q ∈ punchOpenOne l r p,
      a ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ b ∧ Set.Icc q.1 q.2 ⊆ Set.Icc p.1 p.2 ∧
        Disjoint (Set.Icc q.1 q.2) (Set.Ioo l r)) ∧
      (punchOpenOne l r p).Pairwise (fun q₁ q₂ ↦ Disjoint (Set.Icc q₁.1 q₁.2) (Set.Icc q₂.1 q₂.2)) ∧
      (∀ t ∈ Set.Icc p.1 p.2, t ∉ pdUnion (punchOpenOne l r p) → t ∈ Set.Icc l r) ∧
      ((punchOpenOne l r p).length ≤ 1 ∨
        ((punchOpenOne l r p).length = 2 ∧ p.1 < l ∧ r < p.2)) := by
  classical
  dsimp [punchOpenOne]
  by_cases h1 : p.1 < min p.2 l <;> by_cases h2 : max p.1 r < p.2 <;>
    simp only [h1, h2, ↓reduceIte]
  · simp only [List.singleton_append]
    have hpl : p.1 < l := lt_of_lt_of_le h1 (min_le_right _ _)
    have hrp : r < p.2 := lt_of_le_of_lt (le_max_right _ _) h2
    have hmin_eq : min p.2 l = l := min_eq_right (le_of_lt (lt_trans hlr hrp))
    have hmax_eq : max p.1 r = r := max_eq_right (le_of_lt (lt_trans hpl hlr))
    refine ⟨?_, ?_, ?_, Or.inr ⟨rfl, hpl, hrp⟩⟩
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · refine ⟨hp.1, h1, le_trans (min_le_left _ _) hp.2.2,
          fun t ht ↦ ⟨ht.1, le_trans ht.2 (min_le_left _ _)⟩, ?_⟩
        rw [Set.disjoint_left]
        intro t ht htoo
        linarith [ht.2, min_le_right p.2 l, htoo.1]
      · refine ⟨le_trans hp.1 (le_max_left _ _), h2, hp.2.2,
          fun t ht ↦ ⟨le_trans (le_max_left _ _) ht.1, ht.2⟩, ?_⟩
        rw [Set.disjoint_left]
        intro t ht htoo
        linarith [ht.1, le_max_right p.1 r, htoo.2]
    · rw [List.pairwise_cons]
      refine ⟨fun q hq ↦ ?_, List.pairwise_singleton _ _⟩
      simp only [List.mem_singleton] at hq
      subst hq
      rw [Set.disjoint_left]
      intro t ht1 ht2
      linarith [ht1.2, min_le_right p.2 l, ht2.1, le_max_right p.1 r]
    · intro t htp hnot
      simp only [pdUnion, Set.mem_union, Set.mem_empty_iff_false, or_false,
        hmin_eq, hmax_eq, Set.mem_Icc, not_or, not_and_or, not_le] at hnot
      refine ⟨?_, ?_⟩
      · rcases hnot.1 with hlt | hgt
        · exfalso; linarith [htp.1]
        · exact le_of_lt hgt
      · rcases hnot.2 with hlt | hgt
        · exact le_of_lt hlt
        · exfalso; linarith [htp.2]
  · simp only [List.append_nil]
    have hp2_le_r : p.2 ≤ r := by
      by_contra hgt
      exact h2 (max_lt hp.2.1 (not_le.mp hgt))
    refine ⟨?_, List.pairwise_singleton _ _, ?_, Or.inl (by simp)⟩
    · intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      refine ⟨hp.1, h1, le_trans (min_le_left _ _) hp.2.2,
        fun t ht ↦ ⟨ht.1, le_trans ht.2 (min_le_left _ _)⟩, ?_⟩
      rw [Set.disjoint_left]
      intro t ht htoo
      linarith [ht.2, min_le_right p.2 l, htoo.1]
    · intro t htp hnot
      simp only [pdUnion, Set.mem_union, Set.mem_empty_iff_false, or_false,
        Set.mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with hlt | hgt
      · exfalso; linarith [htp.1]
      · by_cases hpl : p.2 ≤ l
        · rw [min_eq_left hpl] at hgt
          exfalso; linarith [htp.2]
        · rw [min_eq_right (le_of_lt (not_le.mp hpl))] at hgt
          exact ⟨le_of_lt hgt, le_trans htp.2 hp2_le_r⟩
  · simp only [List.nil_append]
    have hl_le_p1 : l ≤ p.1 := by
      by_contra hlt
      exact h1 (lt_min hp.2.1 (not_le.mp hlt))
    refine ⟨?_, List.pairwise_singleton _ _, ?_, Or.inl (by simp)⟩
    · intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      refine ⟨le_trans hp.1 (le_max_left _ _), h2, hp.2.2,
        fun t ht ↦ ⟨le_trans (le_max_left _ _) ht.1, ht.2⟩, ?_⟩
      rw [Set.disjoint_left]
      intro t ht htoo
      linarith [ht.1, le_max_right p.1 r, htoo.2]
    · intro t htp hnot
      simp only [pdUnion, Set.mem_union, Set.mem_empty_iff_false, or_false,
        Set.mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with hlt | hgt
      · by_cases hrp : p.1 ≤ r
        · rw [max_eq_right hrp] at hlt
          exact ⟨le_trans hl_le_p1 htp.1, le_of_lt hlt⟩
        · rw [max_eq_left (le_of_lt (not_le.mp hrp))] at hlt
          exfalso; linarith [htp.1]
      · exfalso; linarith [htp.2]
  · simp only [List.append_nil]
    have hl_le_p1 : l ≤ p.1 := by
      by_contra hlt
      exact h1 (lt_min hp.2.1 (not_le.mp hlt))
    have hp2_le_r : p.2 ≤ r := by
      by_contra hgt
      exact h2 (max_lt hp.2.1 (not_le.mp hgt))
    refine ⟨by simp, List.Pairwise.nil, ?_, Or.inl (by simp)⟩
    intro t htp _
    exact ⟨le_trans hl_le_p1 htp.1, le_trans htp.2 hp2_le_r⟩
private lemma mem_pdUnion_flatMap {t : ℝ} {L : List (ℝ × ℝ)} {f : ℝ × ℝ → List (ℝ × ℝ)} :
    t ∈ pdUnion (L.flatMap f) ↔ ∃ p ∈ L, t ∈ pdUnion (f p) := by
  simp only [mem_pdUnion, List.mem_flatMap]
  constructor
  · rintro ⟨q, ⟨p, hp, hqp⟩, htq⟩
    exact ⟨p, hp, q, hqp, htq⟩
  · rintro ⟨p, hp, q, hqp, htq⟩
    exact ⟨q, ⟨p, hp, hqp⟩, htq⟩

private lemma punchOpenList_props {a b l r : ℝ} {L : List (ℝ × ℝ)}
    (hlr : l < r) (hL : IsSubIntervalList a b L) :
    IsSubIntervalList a b (punchOpenList l r L) ∧
      pdUnion (punchOpenList l r L) ⊆ pdUnion L ∧
      (∀ t ∈ pdUnion (punchOpenList l r L), t ∉ Set.Ioo l r) ∧
      (∀ t ∈ pdUnion L, t ∉ pdUnion (punchOpenList l r L) → t ∈ Set.Icc l r) ∧
      (punchOpenList l r L).length ≤ L.length + (if a < l ∧ r < b then 1 else 0) := by
  rcases hL with ⟨hbnd, hpair⟩
  have hone := fun p (hp : p ∈ L) ↦ punchOpenOne_props hlr (hbnd p hp)
  have hvalid : IsSubIntervalList a b (punchOpenList l r L) := by
    refine ⟨?_, ?_⟩
    · intro q hq
      simp only [punchOpenList, List.mem_flatMap] at hq
      rcases hq with ⟨p, hp, hqp⟩
      have hq_pr := (hone p hp).1 q hqp
      exact ⟨hq_pr.1, hq_pr.2.1, hq_pr.2.2.1⟩
    · simp only [punchOpenList]
      induction L with
      | nil => simp
      | cons p ps ih =>
          rcases List.pairwise_cons.mp hpair with ⟨hdisj_p, hpair_ps⟩
          have hbnd_ps := fun q hq ↦ hbnd q (List.mem_cons_of_mem p hq)
          have hone_ps := fun q hq ↦ hone q (List.mem_cons_of_mem p hq)
          rw [List.flatMap_cons, List.pairwise_append]
          refine ⟨(hone p List.mem_cons_self).2.1, ih hbnd_ps hpair_ps hone_ps, ?_⟩
          intro q₁ hq1 q₂ hq2
          rw [List.mem_flatMap] at hq2
          rcases hq2 with ⟨p₂, hp2, hqp2⟩
          exact Disjoint.mono
            ((hone p List.mem_cons_self).1 q₁ hq1).2.2.2.1
            ((hone_ps p₂ hp2).1 q₂ hqp2).2.2.2.1
            (hdisj_p p₂ hp2)
  have htail_aux : ∀ (M : List (ℝ × ℝ)),
      (∀ q ∈ M, a ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ b) →
      (∀ q ∈ M, ¬ (q.1 < l ∧ r < q.2)) →
      (M.flatMap (punchOpenOne l r)).length ≤ M.length := by
    intro M hMb hMnot
    induction M with
    | nil => simp
    | cons q qs ihM =>
        have hq_one := punchOpenOne_props hlr (hMb q List.mem_cons_self)
        have hq_le1 : (punchOpenOne l r q).length ≤ 1 := by
          rcases hq_one.2.2.2 with h1 | ⟨_, h2, h3⟩
          · exact h1
          · exact False.elim (hMnot q List.mem_cons_self ⟨h2, h3⟩)
        have hihM := ihM
          (fun u hu ↦ hMb u (List.mem_cons_of_mem q hu))
          (fun u hu ↦ hMnot u (List.mem_cons_of_mem q hu))
        rw [List.flatMap_cons, List.length_append, List.length_cons]
        omega
  have hlen_le :
      (punchOpenList l r L).length ≤ L.length + (if a < l ∧ r < b then 1 else 0) := by
    simp only [punchOpenList]
    clear hvalid hone
    induction L with
    | nil => simp
    | cons p ps ih =>
        rcases List.pairwise_cons.mp hpair with ⟨hdisj_p, hpair_ps⟩
        have hbnd_ps : ∀ q ∈ ps, a ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ b :=
          fun q hq ↦ hbnd q (List.mem_cons_of_mem p hq)
        have hp_one := punchOpenOne_props hlr (hbnd p List.mem_cons_self)
        rw [List.flatMap_cons, List.length_append, List.length_cons]
        rcases hp_one.2.2.2 with hle1 | ⟨heq2, hpl, hrp⟩
        · have hih := ih hbnd_ps hpair_ps
          omega
        · have hal : a < l := lt_of_le_of_lt (hbnd p List.mem_cons_self).1 hpl
          have hrb : r < b := lt_of_lt_of_le hrp (hbnd p List.mem_cons_self).2.2
          have hnot_ps : ∀ q ∈ ps, ¬ (q.1 < l ∧ r < q.2) := by
            intro q hq ⟨hql, hrq⟩
            have hlp : l ∈ Set.Icc p.1 p.2 := ⟨le_of_lt hpl, le_of_lt (lt_trans hlr hrp)⟩
            have hlq : l ∈ Set.Icc q.1 q.2 := ⟨le_of_lt hql, le_of_lt (lt_trans hlr hrq)⟩
            exact Set.disjoint_left.mp (hdisj_p q hq) hlp hlq
          have htail := htail_aux ps hbnd_ps hnot_ps
          rw [heq2]
          simp only [hal, hrb, and_self, ↓reduceIte]
          omega
  refine ⟨hvalid, ?_, ?_, ?_, hlen_le⟩
  · intro t ht
    rw [punchOpenList, mem_pdUnion_flatMap] at ht
    rcases ht with ⟨p, hp, htp⟩
    rw [mem_pdUnion] at htp ⊢
    rcases htp with ⟨q, hqp, htq⟩
    exact ⟨p, hp, ((hone p hp).1 q hqp).2.2.2.1 htq⟩
  · intro t ht hmem_oo
    rw [punchOpenList, mem_pdUnion_flatMap] at ht
    rcases ht with ⟨p, hp, htp⟩
    rw [mem_pdUnion] at htp
    rcases htp with ⟨q, hqp, htq⟩
    exact Set.disjoint_left.mp ((hone p hp).1 q hqp).2.2.2.2 htq hmem_oo
  · intro t htL hnot
    rw [mem_pdUnion] at htL
    rcases htL with ⟨p, hp, htp⟩
    apply (hone p hp).2.2.1 t htp
    intro hmem_p
    apply hnot
    rw [punchOpenList, mem_pdUnion_flatMap]
    exact ⟨p, hp, hmem_p⟩

private noncomputable def punchIntList (v s δ : ℝ) : List ℤ → List (ℝ × ℝ) → List (ℝ × ℝ)
  | [], L => L
  | m :: ms, L =>
      punchIntList v s δ ms
        (punchOpenList (((m : ℝ) - δ - s) / v) (((m : ℝ) + δ - s) / v) L)

private lemma punchIntList_props {a b v s δ : ℝ} (hv : 0 < v) (hδ : 0 < δ)
    (ms : List ℤ) {L : List (ℝ × ℝ)} (hL : IsSubIntervalList a b L) :
    IsSubIntervalList a b (punchIntList v s δ ms L) ∧
      pdUnion (punchIntList v s δ ms L) ⊆ pdUnion L ∧
      (∀ m ∈ ms, ∀ t ∈ pdUnion (punchIntList v s δ ms L),
        t ∉ Set.Ioo (((m : ℝ) - δ - s) / v) (((m : ℝ) + δ - s) / v)) ∧
      (∀ t ∈ pdUnion L, t ∉ pdUnion (punchIntList v s δ ms L) →
        distInt (v * t + s) ≤ δ) ∧
      (punchIntList v s δ ms L).length ≤ L.length +
        (ms.filter fun m : ℤ ↦
          decide (a < ((m : ℝ) - δ - s) / v ∧ ((m : ℝ) + δ - s) / v < b)).length := by
  induction ms generalizing L with
  | nil =>
      refine ⟨hL, Set.Subset.rfl, by simp, ?_, by simp [punchIntList]⟩
      intro t ht hnot
      exact False.elim (hnot ht)
  | cons m ms ih =>
      set l := ((m : ℝ) - δ - s) / v
      set r := ((m : ℝ) + δ - s) / v
      have hlr : l < r := (div_lt_div_iff_of_pos_right hv).mpr (by linarith)
      rcases punchOpenList_props hlr hL with ⟨hL1, hsub1, hdisj1, hrem1, hlen1⟩
      rcases ih hL1 with ⟨hL2, hsub2, hdisj2, hrem2, hlen2⟩
      simp only [punchIntList]
      refine ⟨hL2, Set.Subset.trans hsub2 hsub1, ?_, ?_, ?_⟩
      · intro m' hm' t ht
        rcases List.mem_cons.mp hm' with rfl | htail
        · exact hdisj1 t (hsub2 ht)
        · exact hdisj2 m' htail t ht
      · intro t htL hnot2
        by_cases ht1 : t ∈ pdUnion (punchOpenList l r L)
        · exact hrem2 t ht1 hnot2
        · have hIcc := hrem1 t htL ht1
          have hlow : (m : ℝ) - δ - s ≤ v * t := by
            have h1 : l ≤ t := hIcc.1
            rwa [div_le_iff₀ hv, mul_comm] at h1
          have hhigh : v * t ≤ (m : ℝ) + δ - s := by
            have h2 : t ≤ r := hIcc.2
            rwa [le_div_iff₀ hv, mul_comm] at h2
          refine le_trans (distInt_le_abs_sub_int (v * t + s) m) ?_
          rw [abs_le]
          constructor <;> linarith
      · rw [List.filter_cons]
        change (punchIntList v s δ ms (punchOpenList l r L)).length ≤
          L.length +
            (if decide (a < l ∧ r < b) = true then
              m :: ms.filter (fun m' : ℤ ↦ decide (a < ((m' : ℝ) - δ - s) / v ∧ ((m' : ℝ) + δ - s) / v < b))
            else
              ms.filter (fun m' : ℤ ↦ decide (a < ((m' : ℝ) - δ - s) / v ∧ ((m' : ℝ) + δ - s) / v < b))).length
        by_cases hcond : a < l ∧ r < b
        · have hd : decide (a < l ∧ r < b) = true := decide_eq_true hcond
          simp only [hcond, and_self, ↓reduceIte] at hlen1
          simp only [hd, ↓reduceIte, List.length_cons]
          omega
        · have hd : decide (a < l ∧ r < b) = false := decide_eq_false hcond
          simp only [hcond, ↓reduceIte] at hlen1
          simp only [hd, Bool.false_eq_true, ↓reduceIte]
          omega

private noncomputable def punchRunner (a b v s δ : ℝ) (L : List (ℝ × ℝ)) : List (ℝ × ℝ) := by
  classical
  exact punchIntList v s δ
    (Finset.Icc ⌊v * a + s - δ⌋ ⌈v * b + s + δ⌉).toList L

private lemma punchRunner_props {a b v s δ : ℝ} {L : List (ℝ × ℝ)}
    (hv : 0 < v) (hδ : 0 < δ) (hL : IsSubIntervalList a b L) :
    IsSubIntervalList a b (punchRunner a b v s δ L) ∧
      pdUnion (punchRunner a b v s δ L) ⊆ pdUnion L ∧
      (∀ t ∈ pdUnion (punchRunner a b v s δ L), δ ≤ distInt (v * t + s)) ∧
      (∀ t ∈ pdUnion L, t ∉ pdUnion (punchRunner a b v s δ L) →
        distInt (v * t + s) ≤ δ) ∧
      (punchRunner a b v s δ L).length ≤ L.length +
        ((Finset.Icc ⌊v * a + s - δ⌋ ⌈v * b + s + δ⌉).filter fun m : ℤ ↦
          a < ((m : ℝ) - δ - s) / v ∧ ((m : ℝ) + δ - s) / v < b).card := by
  classical
  set S := Finset.Icc ⌊v * a + s - δ⌋ ⌈v * b + s + δ⌉
  rcases punchIntList_props hv hδ S.toList hL with ⟨hvalid, hsub, hno_oo, hrem, hlen⟩
  refine ⟨hvalid, hsub, ?_, hrem, ?_⟩
  · intro t ht
    have htab : t ∈ Set.Icc a b := by
      rcases mem_pdUnion.mp ht with ⟨q, hq, htq⟩
      have hqb := hvalid.1 q hq
      exact ⟨le_trans hqb.1 htq.1, le_trans htq.2 hqb.2.2⟩
    rw [le_distInt_iff_forall_int]
    intro z
    by_cases hzS : z ∈ S
    · have hnot_oo := hno_oo z (Finset.mem_toList.mpr hzS) t ht
      by_contra hlt_abs
      have habs : |(v * t + s) - (z : ℝ)| < δ := not_le.mp hlt_abs
      rw [abs_lt] at habs
      apply hnot_oo
      refine ⟨?_, ?_⟩
      · rw [div_lt_iff₀ hv]; linarith
      · rw [lt_div_iff₀ hv]; linarith
    · simp only [S, Finset.mem_Icc, not_and_or, not_le] at hzS
      rcases hzS with hlt_fl | hgt_cl
      · have hz_le : (z : ℝ) ≤ (⌊v * a + s - δ⌋ : ℝ) - 1 := by
          have hz1 : z + 1 ≤ ⌊v * a + s - δ⌋ := by omega
          have hzr : (z : ℝ) + 1 ≤ (⌊v * a + s - δ⌋ : ℝ) := by exact_mod_cast hz1
          linarith
        have hfl_le : (⌊v * a + s - δ⌋ : ℝ) ≤ v * a + s - δ := Int.floor_le _
        have hvat : v * a ≤ v * t := mul_le_mul_of_nonneg_left htab.1 (le_of_lt hv)
        exact le_trans (by linarith) (le_abs_self ((v * t + s) - (z : ℝ)))
      · have hz_ge : (⌈v * b + s + δ⌉ : ℝ) + 1 ≤ (z : ℝ) := by
          have hz1 : ⌈v * b + s + δ⌉ + 1 ≤ z := by omega
          exact_mod_cast hz1
        have hcl_ge : v * b + s + δ ≤ (⌈v * b + s + δ⌉ : ℝ) := Int.le_ceil _
        have hvtb : v * t ≤ v * b := mul_le_mul_of_nonneg_left htab.2 (le_of_lt hv)
        rw [abs_sub_comm]
        exact le_trans (by linarith) (le_abs_self ((z : ℝ) - (v * t + s)))
  · have hcard :
        (S.toList.filter fun m : ℤ ↦
          decide (a < ((m : ℝ) - δ - s) / v ∧ ((m : ℝ) + δ - s) / v < b)).length ≤
        (S.filter fun m : ℤ ↦
          a < ((m : ℝ) - δ - s) / v ∧ ((m : ℝ) + δ - s) / v < b).card := by
      have hnd : (S.toList.filter fun m : ℤ ↦
          decide (a < ((m : ℝ) - δ - s) / v ∧ ((m : ℝ) + δ - s) / v < b)).Nodup :=
        (Finset.nodup_toList S).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      apply Finset.card_le_card
      intro m hm
      rw [List.mem_toFinset, List.mem_filter, Finset.mem_toList, decide_eq_true_eq] at hm
      exact Finset.mem_filter.mpr hm
    dsimp only [punchRunner, S] at hlen hcard ⊢
    omega

private lemma interior_cuts_card_le_one {a b v s δ : ℝ}
    (hv : 0 < v) (hspan : v * (b - a) - 2 * δ ≤ 1) :
    ((Finset.Icc ⌊v * a + s - δ⌋ ⌈v * b + s + δ⌉).filter fun m : ℤ ↦
      a < ((m : ℝ) - δ - s) / v ∧ ((m : ℝ) + δ - s) / v < b).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_
  simp only [Finset.mem_filter] at hm₁ hm₂
  have h1l : v * a + s + δ < (m₁ : ℝ) := by
    have h := (lt_div_iff₀ hv).mp hm₁.2.1; linarith
  have h1r : (m₁ : ℝ) < v * b + s - δ := by
    have h := (div_lt_iff₀ hv).mp hm₁.2.2; linarith
  have h2l : v * a + s + δ < (m₂ : ℝ) := by
    have h := (lt_div_iff₀ hv).mp hm₂.2.1; linarith
  have h2r : (m₂ : ℝ) < v * b + s - δ := by
    have h := (div_lt_iff₀ hv).mp hm₂.2.2; linarith
  have hdiff1 : ((m₁ - m₂ : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
  have hdiff2 : ((m₂ - m₁ : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
  have hi1 : m₁ - m₂ < 1 := Int.cast_lt.mp hdiff1
  have hi2 : m₂ - m₁ < 1 := Int.cast_lt.mp hdiff2
  omega

private lemma interior_cuts_card_le_two {a b v s δ : ℝ}
    (hv : 0 < v) (hspan : v * (b - a) - 2 * δ ≤ 2) :
    ((Finset.Icc ⌊v * a + s - δ⌋ ⌈v * b + s + δ⌉).filter fun m : ℤ ↦
      a < ((m : ℝ) - δ - s) / v ∧ ((m : ℝ) + δ - s) / v < b).card ≤ 2 := by
  set F := (Finset.Icc ⌊v * a + s - δ⌋ ⌈v * b + s + δ⌉).filter fun m : ℤ ↦
    a < ((m : ℝ) - δ - s) / v ∧ ((m : ℝ) + δ - s) / v < b
  by_cases hne : F.Nonempty
  · set m_min := F.min' hne
    set m_max := F.max' hne
    have hmin_mem : m_min ∈ F := Finset.min'_mem F hne
    have hmax_mem : m_max ∈ F := Finset.max'_mem F hne
    simp only [F, Finset.mem_filter] at hmin_mem hmax_mem
    have hmin_l : v * a + s + δ < (m_min : ℝ) := by
      have h := (lt_div_iff₀ hv).mp hmin_mem.2.1; linarith
    have hmax_r : (m_max : ℝ) < v * b + s - δ := by
      have h := (div_lt_iff₀ hv).mp hmax_mem.2.2; linarith
    have hdiff : ((m_max - m_min : ℤ) : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith
    have hi : m_max - m_min < 2 := Int.cast_lt.mp hdiff
    have hsub : F ⊆ Finset.Icc m_min (m_min + 1) := by
      intro m hm
      have h1 : m_min ≤ m := Finset.min'_le F m hm
      have h2 : m ≤ m_max := Finset.le_max' F m hm
      exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
    refine le_trans (Finset.card_le_card hsub) ?_
    have hpair : Finset.Icc m_min (m_min + 1) = {m_min, m_min + 1} := by
      ext z
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [hpair]
    exact Finset.card_insert_le _ _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

private lemma volume_bad_c1_sub0 {a b P v s : ℝ}
    (hP : 0 < P) (hab : b - a = (32 / 125 : ℝ) / P)
    (hv_low : P < v) (hv_high : v ≤ 2 * P) :
    volume {t ∈ Set.Icc a b | distInt (v * t + s) ≤ (3 / 125 : ℝ)} ≤
      ENNReal.ofReal ((6 / 125 : ℝ) / P) := by
  have hv : 0 < v := lt_trans hP hv_low
  set δ : ℝ := 3 / 125
  set m₀ : ℤ := ⌊v * b + s + δ⌋
  have hm₀_le : (m₀ : ℝ) ≤ v * b + s + δ := Int.floor_le _
  have hv_span : v * (b - a) ≤ 64 / 125 := by
    rw [hab]
    have h1 : v * ((32 / 125 : ℝ) / P) ≤ (2 * P) * ((32 / 125 : ℝ) / P) :=
      mul_le_mul_of_nonneg_right hv_high (by positivity)
    have h2 : (2 * P) * ((32 / 125 : ℝ) / P) = 64 / 125 := by field_simp [ne_of_gt hP]; ring
    linarith
  have hsub :
      {t ∈ Set.Icc a b | distInt (v * t + s) ≤ δ} ⊆
        Set.Icc (((m₀ : ℝ) - δ - s) / v) (((m₀ : ℝ) + δ - s) / v) := by
    intro t ⟨⟨hat, htb⟩, hdist⟩
    rcases exists_abs_sub_int_eq_distInt (v * t + s) with ⟨z, hz⟩
    have habs : |(v * t + s) - (z : ℝ)| ≤ δ := by linarith
    rw [abs_le] at habs
    have hvat : v * a ≤ v * t := mul_le_mul_of_nonneg_left hat (le_of_lt hv)
    have hvtb : v * t ≤ v * b := mul_le_mul_of_nonneg_left htb (le_of_lt hv)
    have hz_upper : z ≤ m₀ := Int.le_floor.mpr (by linarith)
    have hz_lower : m₀ - 1 < z := by
      apply Int.cast_lt (R := ℝ).mp
      push_cast
      have hvba : v * b - v * a ≤ 64 / 125 := by rw [← mul_sub]; exact hv_span
      dsimp [δ] at hm₀_le habs
      linarith
    have hzeq : z = m₀ := by omega
    subst hzeq
    refine ⟨(div_le_iff₀ hv).mpr (by linarith), (le_div_iff₀ hv).mpr (by linarith)⟩
  refine le_trans (measure_mono hsub) ?_
  rw [Real.volume_Icc]
  apply ENNReal.ofReal_le_ofReal
  have hdiff : ((m₀ : ℝ) + δ - s) / v - ((m₀ : ℝ) - δ - s) / v = (6 / 125 : ℝ) / v := by
    dsimp [δ]; field_simp [ne_of_gt hv]; ring
  rw [hdiff]
  exact div_le_div_of_nonneg_left (by norm_num) hP (le_of_lt hv_low)

private lemma volume_bad_c1_sub1 {a b P v s : ℝ}
    (hP : 0 < P) (hab : b - a = (32 / 125 : ℝ) / P)
    (hv_low : 2 * P < v) (hv_high : v ≤ 4 * P) :
    volume {t ∈ Set.Icc a b | distInt (v * t + s) ≤ (3 / 125 : ℝ)} ≤
      ENNReal.ofReal ((3 / 125 : ℝ) / P) := by
  have hv : 0 < v := lt_trans (by positivity) hv_low
  set δ : ℝ := 3 / 125
  set m₀ : ℤ := ⌊v * b + s + δ⌋
  have hm₀_le : (m₀ : ℝ) ≤ v * b + s + δ := Int.floor_le _
  have hv_span : v * (b - a) ≤ 128 / 125 := by
    rw [hab]
    have h1 : v * ((32 / 125 : ℝ) / P) ≤ (4 * P) * ((32 / 125 : ℝ) / P) :=
      mul_le_mul_of_nonneg_right hv_high (by positivity)
    have h2 : (4 * P) * ((32 / 125 : ℝ) / P) = 128 / 125 := by field_simp [ne_of_gt hP]; ring
    linarith
  let Lf (k : ℤ) : ℝ := max a (((k : ℝ) - δ - s) / v)
  let Rf (k : ℤ) : ℝ := min b (((k : ℝ) + δ - s) / v)
  have hsub :
      {t ∈ Set.Icc a b | distInt (v * t + s) ≤ δ} ⊆
        Set.Icc (Lf (m₀ - 1)) (Rf (m₀ - 1)) ∪ Set.Icc (Lf m₀) (Rf m₀) := by
    intro t ⟨⟨hat, htb⟩, hdist⟩
    rcases exists_abs_sub_int_eq_distInt (v * t + s) with ⟨z, hz⟩
    have habs : |(v * t + s) - (z : ℝ)| ≤ δ := by linarith
    rw [abs_le] at habs
    have hvat : v * a ≤ v * t := mul_le_mul_of_nonneg_left hat (le_of_lt hv)
    have hvtb : v * t ≤ v * b := mul_le_mul_of_nonneg_left htb (le_of_lt hv)
    have hz_upper : z ≤ m₀ := Int.le_floor.mpr (by linarith)
    have hz_lower : m₀ - 2 < z := by
      apply Int.cast_lt (R := ℝ).mp
      push_cast
      have hvba : v * b - v * a ≤ 128 / 125 := by rw [← mul_sub]; exact hv_span
      dsimp [δ] at hm₀_le habs
      linarith
    have hin : ∀ k : ℤ, z = k → t ∈ Set.Icc (Lf k) (Rf k) := fun k hk ↦ by
      subst hk
      exact ⟨max_le hat ((div_le_iff₀ hv).mpr (by linarith)),
        le_min htb ((le_div_iff₀ hv).mpr (by linarith))⟩
    rcases (by omega : z = m₀ - 1 ∨ z = m₀) with h1 | h0
    · exact Or.inl (hin (m₀ - 1) h1)
    · exact Or.inr (hin m₀ h0)
  have hofReal_max : ∀ x : ℝ, ENNReal.ofReal x = ENNReal.ofReal (max 0 x) := fun x ↦ by
    rcases le_total 0 x with hx | hx
    · rw [max_eq_right hx]
    · rw [max_eq_left hx, ENNReal.ofReal_of_nonpos hx, ENNReal.ofReal_zero]
  refine le_trans (measure_mono hsub) (le_trans (measure_union_le _ _) ?_)
  rw [Real.volume_Icc, Real.volume_Icc, hofReal_max (Rf (m₀ - 1) - Lf (m₀ - 1)),
    hofReal_max (Rf m₀ - Lf m₀), ← ENNReal.ofReal_add (le_max_left _ _) (le_max_left _ _)]
  apply ENNReal.ofReal_le_ofReal
  have hone_le : ∀ k : ℤ, Rf k - Lf k ≤ (6 / 125 : ℝ) / v := fun k ↦ by
    have h1 : Rf k ≤ ((k : ℝ) + δ - s) / v := min_le_right _ _
    have h2 : ((k : ℝ) - δ - s) / v ≤ Lf k := le_max_right _ _
    have h3 : ((k : ℝ) + δ - s) / v - ((k : ℝ) - δ - s) / v = (6 / 125 : ℝ) / v := by
      dsimp [δ]; field_simp [ne_of_gt hv]; ring
    linarith
  have hv_div : (6 / 125 : ℝ) / v ≤ (3 / 125 : ℝ) / P := by
    have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 6 / 125)
      (by positivity : 0 < 2 * P) (le_of_lt hv_low)
    have h2 : (6 / 125 : ℝ) / (2 * P) = (3 / 125 : ℝ) / P := by field_simp [ne_of_gt hP]; ring
    linarith
  by_cases hc1 : Rf (m₀ - 1) - Lf (m₀ - 1) ≤ 0
  · rw [max_eq_left hc1, zero_add]
    exact max_le (by positivity) (le_trans (hone_le m₀) hv_div)
  · by_cases hc0 : Rf m₀ - Lf m₀ ≤ 0
    · rw [max_eq_left hc0, add_zero]
      exact max_le (by positivity) (le_trans (hone_le (m₀ - 1)) hv_div)
    · rw [max_eq_right (le_of_lt (not_le.mp hc1)), max_eq_right (le_of_lt (not_le.mp hc0))]
      have hr1 : Rf (m₀ - 1) ≤ (((m₀ - 1 : ℤ) : ℝ) + δ - s) / v := min_le_right _ _
      have hl1 : a ≤ Lf (m₀ - 1) := le_max_left _ _
      have hr0 : Rf m₀ ≤ b := min_le_left _ _
      have hl0 : ((m₀ : ℝ) - δ - s) / v ≤ Lf m₀ := le_max_right _ _
      have hgap :
          ((m₀ : ℝ) - δ - s) / v - ((((m₀ - 1 : ℤ) : ℝ) + δ - s) / v) =
            (119 / 125 : ℝ) / v := by
        dsimp [δ]; push_cast; field_simp [ne_of_gt hv]; ring
      have hgap_ge : (119 / 500 : ℝ) / P ≤ (119 / 125 : ℝ) / v := by
        have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 119 / 125) hv hv_high
        have h2 : (119 / 125 : ℝ) / (4 * P) = (119 / 500 : ℝ) / P := by
          field_simp [ne_of_gt hP]; ring
        linarith
      have hsum_le :
          (Rf (m₀ - 1) - Lf (m₀ - 1)) + (Rf m₀ - Lf m₀) ≤ (b - a) - (119 / 125 : ℝ) / v := by
        linarith
      rw [hab] at hsum_le
      have h9 : (32 / 125 : ℝ) / P - (119 / 500 : ℝ) / P ≤ (3 / 125 : ℝ) / P := by
        rw [← sub_div]
        exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hP)
      linarith

private lemma volume_bad_c1_sub2 {a b P v s : ℝ}
    (hP : 0 < P) (hab : b - a = (32 / 125 : ℝ) / P)
    (hv_low : 4 * P < v) (hv_high : v ≤ 8 * P) :
    volume {t ∈ Set.Icc a b | distInt (v * t + s) ≤ (3 / 125 : ℝ)} ≤
      ENNReal.ofReal ((3 / 125 : ℝ) / P) := by
  have hv : 0 < v := lt_trans (by positivity) hv_low
  set δ : ℝ := 3 / 125
  set m₀ : ℤ := ⌊v * b + s + δ⌋
  have hm₀_le : (m₀ : ℝ) ≤ v * b + s + δ := Int.floor_le _
  have hv_span : v * (b - a) ≤ 256 / 125 := by
    rw [hab]
    have h1 : v * ((32 / 125 : ℝ) / P) ≤ (8 * P) * ((32 / 125 : ℝ) / P) :=
      mul_le_mul_of_nonneg_right hv_high (by positivity)
    have h2 : (8 * P) * ((32 / 125 : ℝ) / P) = 256 / 125 := by field_simp [ne_of_gt hP]; ring
    linarith
  let Lf (k : ℤ) : ℝ := max a (((k : ℝ) - δ - s) / v)
  let Rf (k : ℤ) : ℝ := min b (((k : ℝ) + δ - s) / v)
  have hsub :
      {t ∈ Set.Icc a b | distInt (v * t + s) ≤ δ} ⊆
        Set.Icc (Lf (m₀ - 2)) (Rf (m₀ - 2)) ∪ Set.Icc (Lf (m₀ - 1)) (Rf (m₀ - 1)) ∪
          Set.Icc (Lf m₀) (Rf m₀) := by
    intro t ⟨⟨hat, htb⟩, hdist⟩
    rcases exists_abs_sub_int_eq_distInt (v * t + s) with ⟨z, hz⟩
    have habs : |(v * t + s) - (z : ℝ)| ≤ δ := by linarith
    rw [abs_le] at habs
    have hvat : v * a ≤ v * t := mul_le_mul_of_nonneg_left hat (le_of_lt hv)
    have hvtb : v * t ≤ v * b := mul_le_mul_of_nonneg_left htb (le_of_lt hv)
    have hz_upper : z ≤ m₀ := Int.le_floor.mpr (by linarith)
    have hz_lower : m₀ - 3 < z := by
      apply Int.cast_lt (R := ℝ).mp
      push_cast
      have hvba : v * b - v * a ≤ 256 / 125 := by rw [← mul_sub]; exact hv_span
      dsimp [δ] at hm₀_le habs
      linarith
    have hin : ∀ k : ℤ, z = k → t ∈ Set.Icc (Lf k) (Rf k) := fun k hk ↦ by
      subst hk
      exact ⟨max_le hat ((div_le_iff₀ hv).mpr (by linarith)),
        le_min htb ((le_div_iff₀ hv).mpr (by linarith))⟩
    rcases (by omega : z = m₀ - 2 ∨ z = m₀ - 1 ∨ z = m₀) with h2 | h1 | h0
    · exact Or.inl (Or.inl (hin (m₀ - 2) h2))
    · exact Or.inl (Or.inr (hin (m₀ - 1) h1))
    · exact Or.inr (hin m₀ h0)
  have hofReal_max : ∀ x : ℝ, ENNReal.ofReal x = ENNReal.ofReal (max 0 x) := fun x ↦ by
    rcases le_total 0 x with hx | hx
    · rw [max_eq_right hx]
    · rw [max_eq_left hx, ENNReal.ofReal_of_nonpos hx, ENNReal.ofReal_zero]
  have hvol_u :
      volume (Set.Icc (Lf (m₀ - 2)) (Rf (m₀ - 2)) ∪ Set.Icc (Lf (m₀ - 1)) (Rf (m₀ - 1)) ∪
          Set.Icc (Lf m₀) (Rf m₀)) ≤
        ENNReal.ofReal (max 0 (Rf (m₀ - 2) - Lf (m₀ - 2)) +
          max 0 (Rf (m₀ - 1) - Lf (m₀ - 1)) + max 0 (Rf m₀ - Lf m₀)) := by
    calc
      volume (Set.Icc (Lf (m₀ - 2)) (Rf (m₀ - 2)) ∪ Set.Icc (Lf (m₀ - 1)) (Rf (m₀ - 1)) ∪
          Set.Icc (Lf m₀) (Rf m₀))
        ≤ (volume (Set.Icc (Lf (m₀ - 2)) (Rf (m₀ - 2))) +
            volume (Set.Icc (Lf (m₀ - 1)) (Rf (m₀ - 1)))) +
            volume (Set.Icc (Lf m₀) (Rf m₀)) :=
          le_trans (measure_union_le _ _) (add_le_add (measure_union_le _ _) le_rfl)
      _ = ENNReal.ofReal (max 0 (Rf (m₀ - 2) - Lf (m₀ - 2))) +
            ENNReal.ofReal (max 0 (Rf (m₀ - 1) - Lf (m₀ - 1))) +
            ENNReal.ofReal (max 0 (Rf m₀ - Lf m₀)) := by
          simp only [Real.volume_Icc, ← hofReal_max]
      _ = ENNReal.ofReal (max 0 (Rf (m₀ - 2) - Lf (m₀ - 2)) +
            max 0 (Rf (m₀ - 1) - Lf (m₀ - 1)) + max 0 (Rf m₀ - Lf m₀)) := by
          rw [← ENNReal.ofReal_add (le_max_left _ _) (le_max_left _ _),
            ← ENNReal.ofReal_add (add_nonneg (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)]
  refine le_trans (measure_mono hsub) (le_trans hvol_u (ENNReal.ofReal_le_ofReal ?_))
  have hone_le : ∀ k : ℤ, max 0 (Rf k - Lf k) ≤ (6 / 125 : ℝ) / v := fun k ↦ by
    refine max_le (by positivity) ?_
    have h1 : Rf k ≤ ((k : ℝ) + δ - s) / v := min_le_right _ _
    have h2 : ((k : ℝ) - δ - s) / v ≤ Lf k := le_max_right _ _
    have h3 : ((k : ℝ) + δ - s) / v - ((k : ℝ) - δ - s) / v = (6 / 125 : ℝ) / v := by
      dsimp [δ]; field_simp [ne_of_gt hv]; ring
    linarith
  have hv_div2 : 2 * ((6 / 125 : ℝ) / v) ≤ (3 / 125 : ℝ) / P := by
    have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 6 / 125)
      (by positivity : 0 < 4 * P) (le_of_lt hv_low)
    have h2 : 2 * ((6 / 125 : ℝ) / (4 * P)) = (3 / 125 : ℝ) / P := by
      field_simp [ne_of_gt hP]; ring
    linarith
  by_cases hc2 : Rf (m₀ - 2) - Lf (m₀ - 2) ≤ 0
  · rw [max_eq_left hc2, zero_add]
    linarith [hone_le (m₀ - 1), hone_le m₀]
  · by_cases hc0 : Rf m₀ - Lf m₀ ≤ 0
    · rw [max_eq_left hc0, add_zero]
      linarith [hone_le (m₀ - 2), hone_le (m₀ - 1)]
    · rw [max_eq_right (le_of_lt (not_le.mp hc2)), max_eq_right (le_of_lt (not_le.mp hc0))]
      have hr2 : Rf (m₀ - 2) ≤ (((m₀ - 2 : ℤ) : ℝ) + δ - s) / v := min_le_right _ _
      have hl2 : a ≤ Lf (m₀ - 2) := le_max_left _ _
      have hr0 : Rf m₀ ≤ b := min_le_left _ _
      have hl0 : ((m₀ : ℝ) - δ - s) / v ≤ Lf m₀ := le_max_right _ _
      have hm1_ub : max 0 (Rf (m₀ - 1) - Lf (m₀ - 1)) ≤ (6 / 125 : ℝ) / v := hone_le (m₀ - 1)
      have hgap :
          ((m₀ : ℝ) - δ - s) / v - ((((m₀ - 2 : ℤ) : ℝ) + δ - s) / v) - (6 / 125 : ℝ) / v =
            (238 / 125 : ℝ) / v := by
        dsimp [δ]; push_cast; field_simp [ne_of_gt hv]; ring
      have hgap_ge : (119 / 500 : ℝ) / P ≤ (238 / 125 : ℝ) / v := by
        have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 238 / 125) hv hv_high
        have h2 : (238 / 125 : ℝ) / (8 * P) = (119 / 500 : ℝ) / P := by
          field_simp [ne_of_gt hP]; ring
        linarith
      have hsum_le :
          (Rf (m₀ - 2) - Lf (m₀ - 2)) + max 0 (Rf (m₀ - 1) - Lf (m₀ - 1)) + (Rf m₀ - Lf m₀) ≤
            (b - a) - (238 / 125 : ℝ) / v := by
        linarith
      rw [hab] at hsum_le
      have h9 : (32 / 125 : ℝ) / P - (119 / 500 : ℝ) / P ≤ (3 / 125 : ℝ) / P := by
        rw [← sub_div]
        exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hP)
      linarith

private lemma exists_piece_ge_div {L : List (ℝ × ℝ)} {target : ℝ}
    (hlen_pos : 0 < pdLen L)
    (hlen : (L.length : ℝ) * target ≤ pdLen L) :
    ∃ p ∈ L, target ≤ p.2 - p.1 := by
  by_contra hall
  have hall' : ∀ p ∈ L, p.2 - p.1 < target :=
    fun p hp ↦ lt_of_not_ge fun hge ↦ hall ⟨p, hp, hge⟩
  have hstrict : ∀ (M : List (ℝ × ℝ)), (∀ p ∈ M, p.2 - p.1 < target) → M ≠ [] →
      pdLen M < (M.length : ℝ) * target := by
    intro M
    induction M with
    | nil => intro _ h; exact False.elim (h rfl)
    | cons p ps ih =>
        intro hM _
        have hp_lt : p.2 - p.1 < target := hM p List.mem_cons_self
        rcases ps with _ | ⟨q, qs⟩
        · simp only [pdLen, List.length_singleton, Nat.cast_one, one_mul, add_zero]
          exact hp_lt
        · have hps_lt := ih (fun u hu ↦ hM u (List.mem_cons_of_mem p hu)) (by simp)
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one, pdLen] at hps_lt ⊢
          linarith
  have hne : L ≠ [] := by
    rintro rfl
    simp [pdLen] at hlen_pos
  linarith [hstrict L hall' hne]

private lemma punchOptRunner_step {a b : ℝ} {L : List (ℝ × ℝ)}
    (_hab : a ≤ b) (hL : IsSubIntervalList a b L)
    (S : Set ℝ) (s : ℝ → ℝ)
    (hS_pos : ∀ v ∈ S, 0 < v)
    (hS_sub : ∀ v₁ ∈ S, ∀ v₂ ∈ S, v₁ = v₂)
    (k_cuts : ℕ) (loss_ub : ℝ) (hloss_nn : 0 ≤ loss_ub)
    (hcuts : ∀ v ∈ S,
      ((Finset.Icc ⌊v * a + s v - (3 / 125 : ℝ)⌋ ⌈v * b + s v + (3 / 125 : ℝ)⌉).filter fun m : ℤ ↦
        a < ((m : ℝ) - (3 / 125 : ℝ) - s v) / v ∧
          ((m : ℝ) + (3 / 125 : ℝ) - s v) / v < b).card ≤ k_cuts)
    (hvol : ∀ v ∈ S,
      volume {t ∈ Set.Icc a b | distInt (v * t + s v) ≤ (3 / 125 : ℝ)} ≤
        ENNReal.ofReal loss_ub) :
    ∃ L' : List (ℝ × ℝ),
      IsSubIntervalList a b L' ∧
        pdUnion L' ⊆ pdUnion L ∧
        (∀ v ∈ S, ∀ t ∈ pdUnion L', (3 / 125 : ℝ) ≤ distInt (v * t + s v)) ∧
        L'.length ≤ L.length + k_cuts ∧
        pdLen L - loss_ub ≤ pdLen L' := by
  classical
  by_cases hne : S.Nonempty
  · let v₀ := Classical.choose hne
    have hv₀ : v₀ ∈ S := Classical.choose_spec hne
    set L' := punchRunner a b v₀ (s v₀) (3 / 125) L
    rcases punchRunner_props (s := s v₀) (δ := 3 / 125) (hS_pos v₀ hv₀) (by norm_num) hL with
      ⟨hL', hsub, hgood₀, hrem₀, hlen'⟩
    have hvol_L : volume (pdUnion L) = ENNReal.ofReal (pdLen L) :=
      volume_pdUnion_eq (fun p hp ↦ le_of_lt (hL.1 p hp).2.1) hL.2
    have hvol_L' : volume (pdUnion L') = ENNReal.ofReal (pdLen L') :=
      volume_pdUnion_eq (fun p hp ↦ le_of_lt (hL'.1 p hp).2.1) hL'.2
    have hlen'_nn : 0 ≤ pdLen L' := pdLen_nonneg fun p hp ↦ le_of_lt (hL'.1 p hp).2.1
    have hdiff_sub :
        pdUnion L \ pdUnion L' ⊆
          {t ∈ Set.Icc a b | distInt (v₀ * t + s v₀) ≤ (3 / 125 : ℝ)} := by
      intro t ⟨htL, htL'⟩
      rcases mem_pdUnion.mp htL with ⟨p, hp, htp⟩
      have hpb := hL.1 p hp
      exact ⟨⟨le_trans hpb.1 htp.1, le_trans htp.2 hpb.2.2⟩, hrem₀ t htL htL'⟩
    have hdiff_vol : ENNReal.ofReal (pdLen L - pdLen L') ≤ ENNReal.ofReal loss_ub := by
      have hfin : volume (pdUnion L') ≠ ⊤ := by rw [hvol_L']; exact ENNReal.ofReal_ne_top
      have heq : ENNReal.ofReal (pdLen L - pdLen L') = volume (pdUnion L \ pdUnion L') := by
        rw [measure_sdiff hsub (measurableSet_pdUnion _).nullMeasurableSet hfin,
          hvol_L, hvol_L', ENNReal.ofReal_sub _ hlen'_nn]
      rw [heq]
      exact le_trans (measure_mono hdiff_sub) (hvol v₀ hv₀)
    have hloss_le : pdLen L - pdLen L' ≤ loss_ub :=
      (ENNReal.ofReal_le_ofReal_iff hloss_nn).mp hdiff_vol
    refine ⟨L', hL', hsub, ?_, le_trans hlen' (Nat.add_le_add_left (hcuts v₀ hv₀) _), by linarith⟩
    intro v hv t ht
    rw [hS_sub v hv v₀ hv₀]
    exact hgood₀ t ht
  · refine ⟨L, hL, Set.Subset.rfl, ?_, by omega, by linarith⟩
    intro v hv
    exact False.elim (hne ⟨v, hv⟩)

private lemma base8_superblock_step {T : Set ℝ} (s : ℝ → ℝ)
    (hT_dyadic : ∀ (j : ℤ) {v₁ v₂ : ℝ}, v₁ ∈ T → v₂ ∈ T →
      (2 : ℝ) ^ j < v₁ ∧ v₁ ≤ (2 : ℝ) ^ (j + 1) →
      (2 : ℝ) ^ j < v₂ ∧ v₂ ≤ (2 : ℝ) ^ (j + 1) → v₁ = v₂)
    (J : ℤ) {a b : ℝ}
    (hab : b - a = (32 / 125 : ℝ) / (2 : ℝ) ^ J) :
    ∃ a' b' : ℝ,
      a ≤ a' ∧ b' ≤ b ∧
        b' - a' = (32 / 125 : ℝ) / (2 : ℝ) ^ (J + 3) ∧
        ∀ v ∈ T, (2 : ℝ) ^ J < v → v ≤ (2 : ℝ) ^ (J + 3) →
          ∀ t ∈ Set.Icc a' b', (3 / 125 : ℝ) ≤ distInt (v * t + s v) := by
  set P : ℝ := (2 : ℝ) ^ J
  have hP : 0 < P := zpow_pos (by norm_num) J
  have hab_lt : a < b := by
    have hpos : 0 < (32 / 125 : ℝ) / P := by positivity
    linarith
  have hpow1 : (2 : ℝ) ^ (J + 1) = 2 * P := by
    rw [zpow_add₀ (by norm_num), zpow_one]; ring
  have hpow2 : (2 : ℝ) ^ (J + 2) = 4 * P := by
    have h : J + 2 = (J + 1) + 1 := by omega
    rw [h, zpow_add₀ (by norm_num), zpow_one, hpow1]; ring
  have hpow3 : (2 : ℝ) ^ (J + 3) = 8 * P := by
    have h : J + 3 = (J + 2) + 1 := by omega
    rw [h, zpow_add₀ (by norm_num), zpow_one, hpow2]; ring
  set S₀ : Set ℝ := {v ∈ T | (2 : ℝ) ^ J < v ∧ v ≤ (2 : ℝ) ^ (J + 1)}
  set S₁ : Set ℝ := {v ∈ T | (2 : ℝ) ^ (J + 1) < v ∧ v ≤ (2 : ℝ) ^ (J + 2)}
  set S₂ : Set ℝ := {v ∈ T | (2 : ℝ) ^ (J + 2) < v ∧ v ≤ (2 : ℝ) ^ (J + 3)}
  have hL0 : IsSubIntervalList a b [(a, b)] :=
    ⟨by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact ⟨le_rfl, hab_lt, le_rfl⟩,
      List.pairwise_singleton _ _⟩
  have hstep0 :
      ∃ L₁ : List (ℝ × ℝ),
        IsSubIntervalList a b L₁ ∧
          pdUnion L₁ ⊆ pdUnion [(a, b)] ∧
          (∀ v ∈ S₀, ∀ t ∈ pdUnion L₁, (3 / 125 : ℝ) ≤ distInt (v * t + s v)) ∧
          L₁.length ≤ 1 + 1 ∧
          pdLen [(a, b)] - (6 / 125 : ℝ) / P ≤ pdLen L₁ := by
    apply punchOptRunner_step (le_of_lt hab_lt) hL0 S₀ s
      (fun v hv ↦ lt_trans hP hv.2.1)
      (fun v₁ hv₁ v₂ hv₂ ↦ hT_dyadic J hv₁.1 hv₂.1 hv₁.2 hv₂.2)
      1 ((6 / 125 : ℝ) / P) (by positivity)
    · intro v hv
      apply interior_cuts_card_le_one (lt_trans hP hv.2.1)
      have hv_ub : v ≤ 2 * P := by linarith [hv.2.2, hpow1]
      have hmul : v * (b - a) ≤ (2 * P) * ((32 / 125 : ℝ) / P) := by
        rw [hab]; exact mul_le_mul_of_nonneg_right hv_ub (by positivity)
      have hsimp : (2 * P) * ((32 / 125 : ℝ) / P) = 64 / 125 := by field_simp [ne_of_gt hP]; ring
      linarith
    · intro v hv
      exact volume_bad_c1_sub0 hP hab hv.2.1 (by linarith [hv.2.2, hpow1])
  rcases hstep0 with ⟨L₁, hL₁, hsub₁, hgood₀, hlen₁, hpd₁⟩
  have hstep1 :
      ∃ L₂ : List (ℝ × ℝ),
        IsSubIntervalList a b L₂ ∧
          pdUnion L₂ ⊆ pdUnion L₁ ∧
          (∀ v ∈ S₁, ∀ t ∈ pdUnion L₂, (3 / 125 : ℝ) ≤ distInt (v * t + s v)) ∧
          L₂.length ≤ L₁.length + 1 ∧
          pdLen L₁ - (3 / 125 : ℝ) / P ≤ pdLen L₂ := by
    apply punchOptRunner_step (le_of_lt hab_lt) hL₁ S₁ s
      (fun v hv ↦ lt_trans (zpow_pos (by norm_num) _) hv.2.1)
      (fun v₁ hv₁ v₂ hv₂ ↦ hT_dyadic (J + 1) hv₁.1 hv₂.1
        (by simpa [show J + 1 + 1 = J + 2 by omega] using hv₁.2)
        (by simpa [show J + 1 + 1 = J + 2 by omega] using hv₂.2))
      1 ((3 / 125 : ℝ) / P) (by positivity)
    · intro v hv
      apply interior_cuts_card_le_one (lt_trans (zpow_pos (by norm_num) _) hv.2.1)
      have hv_ub : v ≤ 4 * P := by linarith [hv.2.2, hpow2]
      have hmul : v * (b - a) ≤ (4 * P) * ((32 / 125 : ℝ) / P) := by
        rw [hab]; exact mul_le_mul_of_nonneg_right hv_ub (by positivity)
      have hsimp : (4 * P) * ((32 / 125 : ℝ) / P) = 128 / 125 := by field_simp [ne_of_gt hP]; ring
      linarith
    · intro v hv
      exact volume_bad_c1_sub1 hP hab (by linarith [hv.2.1, hpow1]) (by linarith [hv.2.2, hpow2])
  rcases hstep1 with ⟨L₂, hL₂, hsub₂, hgood₁, hlen₂, hpd₂⟩
  have hstep2 :
      ∃ L₃ : List (ℝ × ℝ),
        IsSubIntervalList a b L₃ ∧
          pdUnion L₃ ⊆ pdUnion L₂ ∧
          (∀ v ∈ S₂, ∀ t ∈ pdUnion L₃, (3 / 125 : ℝ) ≤ distInt (v * t + s v)) ∧
          L₃.length ≤ L₂.length + 2 ∧
          pdLen L₂ - (3 / 125 : ℝ) / P ≤ pdLen L₃ := by
    apply punchOptRunner_step (le_of_lt hab_lt) hL₂ S₂ s
      (fun v hv ↦ lt_trans (zpow_pos (by norm_num) _) hv.2.1)
      (fun v₁ hv₁ v₂ hv₂ ↦ hT_dyadic (J + 2) hv₁.1 hv₂.1
        (by simpa [show J + 2 + 1 = J + 3 by omega] using hv₁.2)
        (by simpa [show J + 2 + 1 = J + 3 by omega] using hv₂.2))
      2 ((3 / 125 : ℝ) / P) (by positivity)
    · intro v hv
      apply interior_cuts_card_le_two (lt_trans (zpow_pos (by norm_num) _) hv.2.1)
      have hv_ub : v ≤ 8 * P := by linarith [hv.2.2, hpow3]
      have hmul : v * (b - a) ≤ (8 * P) * ((32 / 125 : ℝ) / P) := by
        rw [hab]; exact mul_le_mul_of_nonneg_right hv_ub (by positivity)
      have hsimp : (8 * P) * ((32 / 125 : ℝ) / P) = 256 / 125 := by field_simp [ne_of_gt hP]; ring
      linarith
    · intro v hv
      exact volume_bad_c1_sub2 hP hab (by linarith [hv.2.1, hpow2]) (by linarith [hv.2.2, hpow3])
  rcases hstep2 with ⟨L₃, hL₃, hsub₃, hgood₂, hlen₃, hpd₃⟩
  have hlen3_le5 : L₃.length ≤ 5 := by omega
  have hpd0_eq : pdLen [(a, b)] = (32 / 125 : ℝ) / P := by simp [pdLen, hab]
  have hpd3_ge : (20 / 125 : ℝ) / P ≤ pdLen L₃ := by
    have hsum : (32 / 125 : ℝ) / P - (6 / 125 : ℝ) / P - (3 / 125 : ℝ) / P -
        (3 / 125 : ℝ) / P = (20 / 125 : ℝ) / P := by field_simp [ne_of_gt hP]; ring
    linarith
  set target : ℝ := (32 / 125 : ℝ) / (2 : ℝ) ^ (J + 3)
  have htarget_eq : target = (4 / 125 : ℝ) / P := by
    dsimp [target]; rw [hpow3]; field_simp [ne_of_gt hP]; ring
  have hmul_le : (L₃.length : ℝ) * target ≤ pdLen L₃ := by
    have hc : (L₃.length : ℝ) ≤ 5 := by exact_mod_cast hlen3_le5
    calc
      (L₃.length : ℝ) * target ≤ 5 * ((4 / 125 : ℝ) / P) := by
        rw [htarget_eq]; exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (20 / 125 : ℝ) / P := by ring
      _ ≤ pdLen L₃ := hpd3_ge
  have hpd3_pos : 0 < pdLen L₃ := lt_of_lt_of_le (by positivity) hpd3_ge
  rcases exists_piece_ge_div hpd3_pos hmul_le with ⟨p, hp_mem, hp_len⟩
  have hpb := hL₃.1 p hp_mem
  refine ⟨p.1, p.1 + target, hpb.1, by linarith, by ring, ?_⟩
  intro v hvT hv_gt hv_le t ht
  have htp : t ∈ Set.Icc p.1 p.2 := ⟨ht.1, by linarith [ht.2]⟩
  have ht3 : t ∈ pdUnion L₃ := mem_pdUnion.mpr ⟨p, hp_mem, htp⟩
  by_cases h1 : v ≤ (2 : ℝ) ^ (J + 1)
  · exact hgood₀ v ⟨hvT, hv_gt, h1⟩ t (hsub₂ (hsub₃ ht3))
  · by_cases h2 : v ≤ (2 : ℝ) ^ (J + 2)
    · exact hgood₁ v ⟨hvT, not_le.mp h1, h2⟩ t (hsub₃ ht3)
    · exact hgood₂ v ⟨hvT, not_le.mp h2, hv_le⟩ t ht3

/-- **Shifted `C = 1` Per-Dyadic-Block Lonely Runner Theorem on Positive Reals (`δ = 3 / 125`)**:
for any set `T ⊆ [t₀, ∞)` (`t₀ > 0`) of positive real speeds containing at most `1` speed in every
dyadic interval `(2^j, 2^{j + 1}]` (`j ∈ ℤ`) and arbitrary real phase shifts `s : ℝ → ℝ`, there
exists `θ ∈ ℝ` such that `3 / 125 ≤ distInt (v * θ + s v)` for all `v ∈ T`. This strictly improves
the unshifted `1 / 64` bound of M. Rosenfeld and A. Shen (`arXiv:2503.20529v1`, Mar 2025,
Theorem 8) by a factor of `192 / 125 = 1.536×` while allowing arbitrary real phase shifts. -/
theorem per_dyadic_block_1_real_shifted_loneliness
    {T : Set ℝ} {t₀ : ℝ} (s : ℝ → ℝ)
    (ht₀ : 0 < t₀)
    (hT_low : ∀ v ∈ T, t₀ ≤ v)
    (hT_dyadic : ∀ (j : ℤ) {v₁ v₂ : ℝ}, v₁ ∈ T → v₂ ∈ T →
      (2 : ℝ) ^ j < v₁ ∧ v₁ ≤ (2 : ℝ) ^ (j + 1) →
      (2 : ℝ) ^ j < v₂ ∧ v₂ ≤ (2 : ℝ) ^ (j + 1) → v₁ = v₂) :
    ∃ θ : ℝ, ∀ v ∈ T, (3 / 125 : ℝ) ≤ distInt (v * θ + s v) := by
  classical
  set k₀ : ℕ := ⌈1 / t₀⌉.toNat + 1
  have hk₀_pow : (2 : ℝ) ^ (- (3 * (k₀ : ℤ))) < t₀ := by
    have hber : ((k₀ : ℝ) + 1) ≤ (2 : ℝ) ^ (3 * k₀) := by
      have h1 : ((k₀ : ℝ) + 1) ≤ (2 : ℝ) ^ k₀ := by
        clear * -
        induction k₀ with
        | zero => norm_num
        | succ m ih =>
            push_cast; rw [pow_succ']
            linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ m from one_le_pow₀ (by norm_num)]
      have h2 : (2 : ℝ) ^ k₀ ≤ (2 : ℝ) ^ (3 * k₀) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hgt : 1 / t₀ < (k₀ : ℝ) + 1 := by
      have hnn : 0 ≤ 1 / t₀ := by positivity
      have hceil : 1 / t₀ ≤ (⌈1 / t₀⌉ : ℝ) := Int.le_ceil _
      have hcast : ((⌈1 / t₀⌉.toNat : ℕ) : ℝ) = (⌈1 / t₀⌉ : ℝ) := by
        have hz : ((⌈1 / t₀⌉.toNat : ℕ) : ℤ) = ⌈1 / t₀⌉ :=
          Int.toNat_of_nonneg (le_trans (by norm_num) (Int.ceil_mono hnn))
        exact_mod_cast hz
      dsimp [k₀]; push_cast; linarith
    have hlt_pow : 1 / t₀ < (2 : ℝ) ^ (3 * k₀) := lt_of_lt_of_le hgt hber
    have hpow_z : (2 : ℝ) ^ (- (3 * (k₀ : ℤ))) = ((2 : ℝ) ^ (3 * k₀))⁻¹ := by
      have hcast : (3 * (k₀ : ℤ)) = ((3 * k₀ : ℕ) : ℤ) := by push_cast; ring
      rw [hcast, zpow_neg, zpow_natCast]
    rw [hpow_z]
    have hpos_p : 0 < (2 : ℝ) ^ (3 * k₀) := by positivity
    rw [inv_lt_iff_one_lt_mul₀ hpos_p, mul_comm]
    exact (div_lt_iff₀ ht₀).mp hlt_pow
  set J₀ : ℤ := - (3 * (k₀ : ℤ))
  let J : ℕ → ℤ := fun n ↦ J₀ + 3 * (n : ℤ)
  let stepFn : ∀ (n : ℕ) (p : {ab : ℝ × ℝ // ab.2 - ab.1 = (32 / 125 : ℝ) / (2 : ℝ) ^ (J n)}),
      {ab' : ℝ × ℝ // ab'.2 - ab'.1 = (32 / 125 : ℝ) / (2 : ℝ) ^ (J (n + 1)) ∧
        p.1.1 ≤ ab'.1 ∧ ab'.2 ≤ p.1.2 ∧
        ∀ v ∈ T, (2 : ℝ) ^ (J n) < v → v ≤ (2 : ℝ) ^ (J (n + 1)) →
          ∀ t ∈ Set.Icc ab'.1 ab'.2, (3 / 125 : ℝ) ≤ distInt (v * t + s v)} := fun n p ↦ by
    have hex := base8_superblock_step s hT_dyadic (J n) p.2
    let a' := Classical.choose hex
    let h1 := Classical.choose_spec hex
    let b' := Classical.choose h1
    have hspec := Classical.choose_spec h1
    have hJsucc : J (n + 1) = J n + 3 := by dsimp [J]; ring
    refine ⟨(a', b'), ?_, hspec.1, hspec.2.1, ?_⟩
    · rw [hJsucc]; exact hspec.2.2.1
    · rw [hJsucc]; exact hspec.2.2.2
  let seq : ∀ n : ℕ, {ab : ℝ × ℝ // ab.2 - ab.1 = (32 / 125 : ℝ) / (2 : ℝ) ^ (J n)} :=
    fun n ↦ Nat.rec ⟨(0, (32 / 125 : ℝ) / (2 : ℝ) ^ (J 0)), by ring⟩
      (fun m p ↦ ⟨(stepFn m p).1, (stepFn m p).2.1⟩) n
  have hseq_succ : ∀ n : ℕ, (seq (n + 1)).1 = (stepFn n (seq n)).1 := fun _ ↦ rfl
  have hlr : ∀ n : ℕ, (seq n).1.1 ≤ (seq n).1.2 := fun n ↦ by
    have hpos : 0 < (32 / 125 : ℝ) / (2 : ℝ) ^ (J n) :=
      div_pos (by norm_num) (zpow_pos (by norm_num) _)
    linarith [(seq n).2]
  have ha_mono : ∀ n : ℕ, (seq n).1.1 ≤ (seq (n + 1)).1.1 := fun n ↦ by
    rw [hseq_succ]; exact (stepFn n (seq n)).2.2.1
  have hb_anti : ∀ n : ℕ, (seq (n + 1)).1.2 ≤ (seq n).1.2 := fun n ↦ by
    rw [hseq_succ]; exact (stepFn n (seq n)).2.2.2.1
  rcases nested_closed_intervals_nonempty hlr ha_mono hb_anti with ⟨θ, hθ⟩
  refine ⟨θ, fun v hv ↦ ?_⟩
  have hv_gt0 : (2 : ℝ) ^ J₀ < v := lt_of_lt_of_le hk₀_pow (hT_low v hv)
  -- Find minimal n : ℕ such that v ≤ 2^{J (n + 1)}
  have hex_n : ∃ n : ℕ, v ≤ (2 : ℝ) ^ (J (n + 1)) := by
    set M : ℕ := ⌈v / (2 : ℝ) ^ J₀⌉.toNat + 1
    refine ⟨M, ?_⟩
    have hP0 : 0 < (2 : ℝ) ^ J₀ := zpow_pos (by norm_num) J₀
    have hv_div : v / (2 : ℝ) ^ J₀ ≤ (M : ℝ) := by
      have hnn : 0 ≤ v / (2 : ℝ) ^ J₀ := div_nonneg (le_trans (le_of_lt ht₀) (hT_low v hv)) (le_of_lt hP0)
      have hc : v / (2 : ℝ) ^ J₀ ≤ (⌈v / (2 : ℝ) ^ J₀⌉ : ℝ) := Int.le_ceil _
      have hcast : ((⌈v / (2 : ℝ) ^ J₀⌉.toNat : ℕ) : ℝ) = (⌈v / (2 : ℝ) ^ J₀⌉ : ℝ) := by
        have hz : ((⌈v / (2 : ℝ) ^ J₀⌉.toNat : ℕ) : ℤ) = ⌈v / (2 : ℝ) ^ J₀⌉ :=
          Int.toNat_of_nonneg (le_trans (by norm_num) (Int.ceil_mono hnn))
        exact_mod_cast hz
      dsimp [M]; push_cast; linarith
    have hM_pow : (M : ℝ) ≤ (2 : ℝ) ^ (3 * (M + 1)) := by
      have h1 : ((M : ℝ) + 1) ≤ (2 : ℝ) ^ M := by
        clear * -
        induction M with
        | zero => norm_num
        | succ m ih =>
            push_cast; rw [pow_succ']
            linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ m from one_le_pow₀ (by norm_num)]
      have h2 : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ (3 * (M + 1)) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hJ_eq : (2 : ℝ) ^ (J (M + 1)) = (2 : ℝ) ^ J₀ * (2 : ℝ) ^ (3 * (M + 1)) := by
      have hidx : J (M + 1) = J₀ + ((3 * (M + 1) : ℕ) : ℤ) := by simp [J]
      have h2ne : (2 : ℝ) ≠ 0 := by norm_num
      rw [hidx, zpow_add₀ h2ne, zpow_natCast]
    rw [hJ_eq]
    have hv_le1 : v ≤ (2 : ℝ) ^ J₀ * (M : ℝ) := by
      have h := (div_le_iff₀ hP0).mp hv_div; linarith
    exact le_trans hv_le1 (mul_le_mul_of_nonneg_left hM_pow (le_of_lt hP0))
  let n_star := Nat.find hex_n
  have hn_le : v ≤ (2 : ℝ) ^ (J (n_star + 1)) := Nat.find_spec hex_n
  have hn_gt : (2 : ℝ) ^ (J n_star) < v := by
    rcases Nat.eq_zero_or_pos n_star with h0 | hpos
    · rw [h0]; simpa [J] using hv_gt0
    · have hnot : ¬ (v ≤ (2 : ℝ) ^ (J ((n_star - 1) + 1))) :=
        Nat.find_min hex_n (Nat.sub_lt hpos Nat.one_pos)
      have hidx : (n_star - 1) + 1 = n_star := Nat.sub_add_cancel hpos
      rw [hidx] at hnot
      exact not_le.mp hnot
  have hθ_mem : θ ∈ Set.Icc (stepFn n_star (seq n_star)).1.1 (stepFn n_star (seq n_star)).1.2 := by
    rw [← hseq_succ n_star]
    exact hθ (n_star + 1)
  exact (stepFn n_star (seq n_star)).2.2.2.2 v hv hn_gt hn_le θ hθ_mem

private lemma dyadic_int_block_finite {T : Set ℤ} (hT_pos : ∀ v ∈ T, 0 < v) (j : ℤ) :
    {v ∈ T | (2 : ℝ) ^ j < (v : ℝ) ∧ (v : ℝ) ≤ (2 : ℝ) ^ (j + 1)}.Finite := by
  refine (Set.finite_Icc (1 : ℤ) ⌈(2 : ℝ) ^ (j + 1)⌉).subset ?_
  intro v ⟨hvT, _, hv_ub⟩
  refine ⟨hT_pos v hvT, ?_⟩
  exact Int.cast_le.mp (le_trans hv_ub (Int.le_ceil _))

/-- **Shifted `C = 1` Per-Dyadic-Block Lonely Runner Theorem on Positive Integers (`δ = 3 / 125`)**:
for any (finite or infinite) set `T ⊆ ℤ_{>0}` of positive integers satisfying
`∀ j : ℤ, |T ∩ (2^j, 2^{j + 1}]| ≤ 1` and arbitrary real phase shifts `s : ℤ → ℝ`, there exists
`θ ∈ [0, 1)` such that `3 / 125 ≤ distInt (v * θ + s v)` for all `v ∈ T`. This strictly improves
the unshifted `1 / 64` bound of M. Rosenfeld and A. Shen (`arXiv:2503.20529v1`, Mar 2025,
Theorem 9 at `C = 1`, p. 12) by a factor of `192 / 125 = 1.536×` while allowing arbitrary real
phase shifts. -/
theorem per_dyadic_block_1_int_shifted_loneliness
    {T : Set ℤ} (s : ℤ → ℝ)
    (hT_pos : ∀ v ∈ T, 0 < v)
    (hT_dyadic : ∀ j : ℤ,
      {v ∈ T | (2 : ℝ) ^ j < (v : ℝ) ∧ (v : ℝ) ≤ (2 : ℝ) ^ (j + 1)}.ncard ≤ 1) :
    ∃ θ ∈ Set.Ico (0 : ℝ) 1, ∀ v ∈ T, (3 / 125 : ℝ) ≤ distInt ((v : ℝ) * θ + s v) := by
  classical
  set T_real : Set ℝ := (fun v : ℤ ↦ (v : ℝ)) '' T
  let s_real : ℝ → ℝ := fun x ↦ if h : ∃ w : ℤ, (w : ℝ) = x then s (Classical.choose h) else 0
  have hs_eq : ∀ v : ℤ, s_real (v : ℝ) = s v := by
    intro v
    have hex : ∃ w : ℤ, (w : ℝ) = (v : ℝ) := ⟨v, rfl⟩
    simp only [s_real, hex, ↓reduceDIte]
    have hch : ((Classical.choose hex : ℤ) : ℝ) = (v : ℝ) := Classical.choose_spec hex
    rw [Int.cast_inj.mp hch]
  have hlow : ∀ x ∈ T_real, (1 : ℝ) ≤ x := by
    rintro _ ⟨v, hvT, rfl⟩
    dsimp only
    have hv1 : (1 : ℤ) ≤ v := hT_pos v hvT
    exact_mod_cast hv1
  have hdyad_real : ∀ (j : ℤ) {x₁ x₂ : ℝ}, x₁ ∈ T_real → x₂ ∈ T_real →
      (2 : ℝ) ^ j < x₁ ∧ x₁ ≤ (2 : ℝ) ^ (j + 1) →
      (2 : ℝ) ^ j < x₂ ∧ x₂ ≤ (2 : ℝ) ^ (j + 1) → x₁ = x₂ := by
    rintro j _ _ ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, rfl⟩ h1 h2
    by_contra hne
    have hv_ne : v₁ ≠ v₂ := fun heq ↦ hne (congrArg (Int.cast (R := ℝ)) heq)
    set S_j := {v ∈ T | (2 : ℝ) ^ j < (v : ℝ) ∧ (v : ℝ) ≤ (2 : ℝ) ^ (j + 1)}
    have hpair_sub : ({v₁, v₂} : Set ℤ) ⊆ S_j := by
      intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw2
      · exact ⟨hv₁, h1⟩
      · rw [Set.mem_singleton_iff.mp hw2]; exact ⟨hv₂, h2⟩
    have hcard2 : ({v₁, v₂} : Set ℤ).ncard = 2 := Set.ncard_pair hv_ne
    have hle1 : ({v₁, v₂} : Set ℤ).ncard ≤ 1 :=
      le_trans (Set.ncard_le_ncard hpair_sub (dyadic_int_block_finite hT_pos j)) (hT_dyadic j)
    omega
  rcases per_dyadic_block_1_real_shifted_loneliness s_real (by norm_num : (0 : ℝ) < 1)
      hlow hdyad_real with ⟨θ₀, hθ₀⟩
  refine ⟨Int.fract θ₀, ⟨Int.fract_nonneg θ₀, Int.fract_lt_one θ₀⟩, fun v hv ↦ ?_⟩
  rw [distInt_int_mul_fract_add]
  have h := hθ₀ (v : ℝ) ⟨v, hv, rfl⟩
  rwa [hs_eq v] at h



/-! ### Part II: `m`-Dyadic Superblock Pruned-Component Measure Engine on `[0, 1)` -/

private lemma pdOpenUnion_subset_pdUnion (L : List (ℝ × ℝ)) :
    pdOpenUnion L ⊆ pdUnion L := by
  induction L with
  | nil => exact Set.Subset.rfl
  | cons _ ps ih => exact Set.union_subset_union Set.Ioo_subset_Icc_self ih

private lemma pdOpenUnion_subset_Ico {L : List (ℝ × ℝ)}
    (h : ∀ p ∈ L, 0 ≤ p.1 ∧ p.2 ≤ 1) :
    pdOpenUnion L ⊆ Set.Ico (0 : ℝ) 1 := by
  induction L with
  | nil => simp [pdOpenUnion]
  | cons p ps ih =>
      intro t ht
      rcases ht with htp | htps
      · have hp := h p List.mem_cons_self
        exact ⟨le_trans hp.1 (le_of_lt htp.1), lt_of_lt_of_le htp.2 hp.2⟩
      · exact ih (fun q hq ↦ h q (List.mem_cons_of_mem p hq)) htps

private def IsMinLenList (minLen : ℝ) (L : List (ℝ × ℝ)) : Prop :=
  (∀ p ∈ L, 0 ≤ p.1 ∧ p.2 ≤ 1 ∧ minLen ≤ p.2 - p.1) ∧
    L.Pairwise (fun p q ↦ Disjoint (Set.Icc p.1 p.2) (Set.Icc q.1 q.2))

private lemma volume_pdOpenUnion_eq {minLen : ℝ} {L : List (ℝ × ℝ)}
    (hmin : 0 ≤ minLen) (hL : IsMinLenList minLen L) :
    volume (pdOpenUnion L) = ENNReal.ofReal (pdLen L) := by
  rcases hL with ⟨hbnd, hpair⟩
  induction L with
  | nil => simp [pdOpenUnion, pdLen]
  | cons p ps ih =>
      rcases List.pairwise_cons.mp hpair with ⟨hdisj_head, hpair_tail⟩
      have hbnd_tail : ∀ q ∈ ps, 0 ≤ q.1 ∧ q.2 ≤ 1 ∧ minLen ≤ q.2 - q.1 :=
        fun q hq ↦ hbnd q (List.mem_cons_of_mem p hq)
      have hmeas_open : ∀ M : List (ℝ × ℝ), MeasurableSet (pdOpenUnion M) := by
        intro M
        induction M with
        | nil => exact MeasurableSet.empty
        | cons _ _ ihr => exact measurableSet_Ioo.union ihr
      have hdisj : Disjoint (Set.Ioo p.1 p.2) (pdOpenUnion ps) := by
        refine Disjoint.mono Set.Ioo_subset_Icc_self (pdOpenUnion_subset_pdUnion ps) ?_
        rw [Set.disjoint_left]
        intro t htp htps
        rcases mem_pdUnion.mp htps with ⟨q, hq, htq⟩
        exact Set.disjoint_left.mp (hdisj_head q hq) htp htq
      simp only [pdOpenUnion, pdLen]
      rw [measure_union hdisj (hmeas_open ps), Real.volume_Ioo, ih hbnd_tail hpair_tail]
      have hp_nn : 0 ≤ p.2 - p.1 := le_trans hmin (hbnd p List.mem_cons_self).2.2
      have hps_nn : 0 ≤ pdLen ps :=
        pdLen_nonneg fun q hq ↦ sub_nonneg.mp (le_trans hmin (hbnd_tail q hq).2.2)
      rw [ENNReal.ofReal_add hp_nn hps_nn]

private lemma nonempty_iInter_closed_Icc {U : ℕ → Set ℝ}
    (hsub0 : U 0 ⊆ Set.Icc (0 : ℝ) 1)
    (hanti : ∀ n : ℕ, U (n + 1) ⊆ U n)
    (hclosed : ∀ n : ℕ, IsClosed (U n))
    (hne : ∀ n : ℕ, (U n).Nonempty) :
    (⋂ n : ℕ, U n).Nonempty := by
  classical
  have hanti_le : ∀ {m n : ℕ}, m ≤ n → U n ⊆ U m := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | @step k _ ih => exact Set.Subset.trans (hanti k) ih
  let stepPair : ℝ × ℝ → ℝ × ℝ := fun p ↦
    let mid := (p.1 + p.2) / 2
    if ∀ n : ℕ, (U n ∩ Set.Icc p.1 mid).Nonempty then (p.1, mid) else (mid, p.2)
  let ab : ℕ → ℝ × ℝ := fun m ↦ Nat.rec (0, 1) (fun _ p ↦ stepPair p) m
  have hab_succ : ∀ m : ℕ, ab (m + 1) = stepPair (ab m) := fun _ ↦ rfl
  have hinv : ∀ m : ℕ,
      (ab m).2 - (ab m).1 = (1 / 2 : ℝ) ^ m ∧
        ∀ n : ℕ, (U n ∩ Set.Icc (ab m).1 (ab m).2).Nonempty := by
    intro m
    induction m with
    | zero =>
        refine ⟨by simp [ab], fun n ↦ ?_⟩
        rcases hne n with ⟨x, hx⟩
        exact ⟨x, hx, hsub0 (hanti_le (Nat.zero_le n) hx)⟩
    | succ m ih =>
        rw [hab_succ]
        dsimp [stepPair]
        set a := (ab m).1
        set b := (ab m).2
        set mid := (a + b) / 2
        split_ifs with hleft
        · refine ⟨?_, hleft⟩
          dsimp only [mid]; rw [pow_succ']; linarith [ih.1]
        · refine ⟨?_, fun n ↦ ?_⟩
          · dsimp only [mid]; rw [pow_succ']; linarith [ih.1]
          · have hex : ∃ n₀ : ℕ, ¬ (U n₀ ∩ Set.Icc a mid).Nonempty := not_forall.mp hleft
            rcases hex with ⟨n₀, hn₀⟩
            rcases ih.2 (max n n₀) with ⟨x, hxU, hxI⟩
            have hnot_mid : ¬ (x ≤ mid) := fun hx_mid ↦
              hn₀ ⟨x, hanti_le (le_max_right n n₀) hxU, ⟨hxI.1, hx_mid⟩⟩
            exact ⟨x, hanti_le (le_max_left n n₀) hxU, ⟨le_of_lt (not_le.mp hnot_mid), hxI.2⟩⟩
  have hlr : ∀ m : ℕ, (ab m).1 ≤ (ab m).2 := fun m ↦ by
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
    linarith [(hinv m).1]
  have ha_mono : ∀ m : ℕ, (ab m).1 ≤ (ab (m + 1)).1 := fun m ↦ by
    have hlr_m := hlr m
    rw [hab_succ]; dsimp [stepPair]; split_ifs <;> linarith
  have hb_anti : ∀ m : ℕ, (ab (m + 1)).2 ≤ (ab m).2 := fun m ↦ by
    have hlr_m := hlr m
    rw [hab_succ]; dsimp [stepPair]; split_ifs <;> linarith
  rcases nested_closed_intervals_nonempty hlr ha_mono hb_anti with ⟨t₀, ht₀⟩
  refine ⟨t₀, Set.mem_iInter.mpr fun n ↦ ?_⟩
  rw [← (hclosed n).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  set m : ℕ := ⌈1 / ε⌉.toNat + 1
  have hm_pow : (1 / 2 : ℝ) ^ m < ε := by
    have hber : ((m : ℝ) + 1) ≤ (2 : ℝ) ^ m := by
      clear * -
      induction m with
      | zero => norm_num
      | succ k ih =>
          push_cast; rw [pow_succ']
          linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ k from one_le_pow₀ (by norm_num)]
    have hgt : 1 / ε < (m : ℝ) + 1 := by
      have h1 : 0 ≤ 1 / ε := by positivity
      have hceil : 1 / ε ≤ (⌈1 / ε⌉ : ℝ) := Int.le_ceil _
      have hcast : ((⌈1 / ε⌉.toNat : ℕ) : ℝ) = (⌈1 / ε⌉ : ℝ) := by
        have hz : ((⌈1 / ε⌉.toNat : ℕ) : ℤ) = ⌈1 / ε⌉ :=
          Int.toNat_of_nonneg (le_trans (by norm_num) (Int.ceil_mono h1))
        exact_mod_cast hz
      dsimp [m]; push_cast; linarith
    have hlt_pow : 1 / ε < (2 : ℝ) ^ m := lt_of_lt_of_le hgt hber
    have hpow_pos : 0 < (2 : ℝ) ^ m := by positivity
    rw [one_div, inv_pow, inv_lt_iff_one_lt_mul₀ hpow_pos, mul_comm]
    exact (div_lt_iff₀ hε).mp hlt_pow
  rcases (hinv m).2 n with ⟨y, hyU, hyI⟩
  refine ⟨y, hyU, ?_⟩
  rw [Real.dist_eq]
  have htI := ht₀ m
  have habs_le : |t₀ - y| ≤ (ab m).2 - (ab m).1 := by
    rw [abs_le]; constructor <;> linarith [htI.1, htI.2, hyI.1, hyI.2]
  rw [(hinv m).1] at habs_le
  exact lt_of_le_of_lt habs_le hm_pow

private lemma volume_pdUnion_bad_le {v s η minLen : ℝ} {L : List (ℝ × ℝ)}
    (hv : 0 < v) (hmin_pos : 0 < minLen) (hη0 : 0 ≤ η) (hη_half : η ≤ 1 / 2)
    (hL : IsMinLenList minLen L) :
    volume (pdUnion L ∩ {t : ℝ | distInt (v * t + s) ≤ η}) ≤
      ENNReal.ofReal (2 * η * (1 + 1 / (v * minLen)) * pdLen L) := by
  rcases hL with ⟨hbnd, hpair⟩
  clear hpair
  induction L with
  | nil => simp [pdUnion, pdLen]
  | cons p ps ih =>
      have hbnd_ps : ∀ q ∈ ps, 0 ≤ q.1 ∧ q.2 ≤ 1 ∧ minLen ≤ q.2 - q.1 :=
        fun q hq ↦ hbnd q (List.mem_cons_of_mem p hq)
      have hp_len : minLen ≤ p.2 - p.1 := (hbnd p List.mem_cons_self).2.2
      have hp_ab : p.1 ≤ p.2 := by linarith
      simp only [pdUnion, pdLen, Set.union_inter_distrib_right]
      calc
        volume (Set.Icc p.1 p.2 ∩ {t : ℝ | distInt (v * t + s) ≤ η} ∪
            pdUnion ps ∩ {t : ℝ | distInt (v * t + s) ≤ η})
          ≤ volume (Set.Icc p.1 p.2 ∩ {t : ℝ | distInt (v * t + s) ≤ η}) +
              volume (pdUnion ps ∩ {t : ℝ | distInt (v * t + s) ≤ η}) :=
            measure_union_le _ _
        _ ≤ ENNReal.ofReal (2 * η * ((p.2 - p.1) + 1 / v)) +
              ENNReal.ofReal (2 * η * (1 + 1 / (v * minLen)) * pdLen ps) :=
            add_le_add (volume_Icc_real_bad_le hv hp_ab hη0 hη_half) (ih hbnd_ps)
        _ ≤ ENNReal.ofReal (2 * η * (1 + 1 / (v * minLen)) * (p.2 - p.1)) +
              ENNReal.ofReal (2 * η * (1 + 1 / (v * minLen)) * pdLen ps) := by
            refine add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl
            have h1 : 1 / v ≤ (p.2 - p.1) / (v * minLen) := by
              have hvmin_pos : 0 < v * minLen := mul_pos hv hmin_pos
              rw [div_le_div_iff₀ hv hvmin_pos]; nlinarith
            have hrew : 2 * η * (1 + 1 / (v * minLen)) * (p.2 - p.1) =
                2 * η * ((p.2 - p.1) + (p.2 - p.1) / (v * minLen)) := by ring
            rw [hrew]
            exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = ENNReal.ofReal (2 * η * (1 + 1 / (v * minLen)) * ((p.2 - p.1) + pdLen ps)) := by
            have hfac_nn : 0 ≤ 2 * η * (1 + 1 / (v * minLen)) := by positivity
            have hps_nn : 0 ≤ pdLen ps :=
              pdLen_nonneg fun q hq ↦ sub_nonneg.mp (le_trans (le_of_lt hmin_pos) (hbnd_ps q hq).2.2)
            rw [← ENNReal.ofReal_add (mul_nonneg hfac_nn (by linarith)) (mul_nonneg hfac_nn hps_nn),
              ← mul_add]

private lemma volume_unit_bad_le_pd {v s a η : ℝ} (hv : 0 < v) (hη0 : 0 ≤ η) (hη_half : η ≤ 1 / 2) :
    volume {t ∈ Set.Icc a (a + 1 / v) | distInt (v * t + s) ≤ η} ≤
      ENNReal.ofReal (2 * η / v) := by
  have hv_ne : v ≠ 0 := ne_of_gt hv
  set A := v * a + s
  set m : ℤ := ⌊A⌋
  have hm_le : (m : ℝ) ≤ A := Int.floor_le A
  have hA_lt : A < (m : ℝ) + 1 := Int.lt_floor_add_one A
  let Lf (k : ℤ) : ℝ := max a (((k : ℝ) - η - s) / v)
  let Rf (k : ℤ) : ℝ := min (a + 1 / v) (((k : ℝ) + η - s) / v)
  have hsub :
      {t ∈ Set.Icc a (a + 1 / v) | distInt (v * t + s) ≤ η} ⊆
        Set.Icc (Lf m) (Rf m) ∪ Set.Icc (Lf (m + 1)) (Rf (m + 1)) ∪
          Set.Icc (Lf (m + 2)) (Rf (m + 2)) := by
    intro t ⟨⟨hat, htb⟩, hdist⟩
    rcases exists_abs_sub_int_eq_distInt (v * t + s) with ⟨z, hz⟩
    have habs : |(v * t + s) - (z : ℝ)| ≤ η := by linarith
    rw [abs_le] at habs
    have hvt_low : A ≤ v * t + s := by dsimp [A]; nlinarith
    have hvt_high : v * t + s ≤ A + 1 := by
      dsimp [A]
      have h1 : v * t ≤ v * (a + 1 / v) := mul_le_mul_of_nonneg_left htb (le_of_lt hv)
      have h2 : v * (a + 1 / v) = v * a + 1 := by field_simp [hv_ne]
      linarith
    have hmz : m ≤ z := by
      have hlt : ((m - 1 : ℤ) : ℝ) < (z : ℝ) := by push_cast; linarith
      have hlt_int : m - 1 < z := Int.cast_lt.mp hlt
      omega
    have hzm2 : z ≤ m + 2 := by
      have hlt : (z : ℝ) < ((m + 3 : ℤ) : ℝ) := by push_cast; linarith
      have hlt_int : z < m + 3 := Int.cast_lt.mp hlt
      omega
    have ht_in : ∀ k : ℤ, z = k → t ∈ Set.Icc (Lf k) (Rf k) := by
      intro k hk
      subst hk
      refine ⟨max_le hat ?_, le_min htb ?_⟩
      · rw [div_le_iff₀ hv]; linarith
      · rw [le_div_iff₀ hv]; linarith
    have hcases : z = m ∨ z = m + 1 ∨ z = m + 2 := by omega
    rcases hcases with h0 | h1 | h2
    · exact Or.inl (Or.inl (ht_in m h0))
    · exact Or.inl (Or.inr (ht_in (m + 1) h1))
    · exact Or.inr (ht_in (m + 2) h2)
  have hofReal_max : ∀ x : ℝ, ENNReal.ofReal x = ENNReal.ofReal (max 0 x) := fun x ↦ by
    rcases le_total 0 x with hx | hx
    · rw [max_eq_right hx]
    · rw [max_eq_left hx, ENNReal.ofReal_of_nonpos hx, ENNReal.ofReal_zero]
  have hvol_union :
      volume (Set.Icc (Lf m) (Rf m) ∪ Set.Icc (Lf (m + 1)) (Rf (m + 1)) ∪
          Set.Icc (Lf (m + 2)) (Rf (m + 2))) ≤
        ENNReal.ofReal (max 0 (Rf m - Lf m) + max 0 (Rf (m + 1) - Lf (m + 1)) +
          max 0 (Rf (m + 2) - Lf (m + 2))) := by
    calc
      volume (Set.Icc (Lf m) (Rf m) ∪ Set.Icc (Lf (m + 1)) (Rf (m + 1)) ∪
          Set.Icc (Lf (m + 2)) (Rf (m + 2)))
        ≤ volume (Set.Icc (Lf m) (Rf m) ∪ Set.Icc (Lf (m + 1)) (Rf (m + 1))) +
            volume (Set.Icc (Lf (m + 2)) (Rf (m + 2))) := measure_union_le _ _
      _ ≤ (volume (Set.Icc (Lf m) (Rf m)) + volume (Set.Icc (Lf (m + 1)) (Rf (m + 1)))) +
            volume (Set.Icc (Lf (m + 2)) (Rf (m + 2))) :=
          add_le_add (measure_union_le _ _) le_rfl
      _ = ENNReal.ofReal (max 0 (Rf m - Lf m)) +
            ENNReal.ofReal (max 0 (Rf (m + 1) - Lf (m + 1))) +
            ENNReal.ofReal (max 0 (Rf (m + 2) - Lf (m + 2))) := by
          simp only [Real.volume_Icc, ← hofReal_max]
      _ = ENNReal.ofReal (max 0 (Rf m - Lf m) + max 0 (Rf (m + 1) - Lf (m + 1)) +
            max 0 (Rf (m + 2) - Lf (m + 2))) := by
          rw [← ENNReal.ofReal_add (le_max_left _ _) (le_max_left _ _),
            ← ENNReal.ofReal_add (add_nonneg (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)]
  refine le_trans (measure_mono hsub) (le_trans hvol_union (ENNReal.ofReal_le_ofReal ?_))
  rw [le_div_iff₀ hv]
  have hmul_max : ∀ x : ℝ, max 0 x * v = max 0 (x * v) := fun x ↦ by
    rcases le_total 0 x with hx | hx
    · rw [max_eq_right hx, max_eq_right (mul_nonneg hx (le_of_lt hv))]
    · rw [max_eq_left hx, zero_mul, max_eq_left (mul_nonpos_of_nonpos_of_nonneg hx (le_of_lt hv))]
  rw [add_mul, add_mul, hmul_max, hmul_max, hmul_max]
  set f := A - (m : ℝ)
  have hf0 : 0 ≤ f := by dsimp [f]; linarith
  have hf1 : f < 1 := by dsimp [f]; linarith
  have hterm_gen : ∀ (c : ℝ),
      (min (a + 1 / v) ((c + (m : ℝ) + η - s) / v) -
        max a ((c + (m : ℝ) - η - s) / v)) * v =
      min (f + 1) (c + η) - max f (c - η) := by
    intro c
    rw [sub_mul, min_mul_of_nonneg _ _ (le_of_lt hv), max_mul_of_nonneg _ _ (le_of_lt hv)]
    have ha1 : (a + 1 / v) * v = (f + 1) + ((m : ℝ) - s) := by
      dsimp [f, A]
      field_simp [hv_ne]
      ring
    have ha0 : a * v = f + ((m : ℝ) - s) := by
      dsimp [f, A]
      ring
    rw [ha1, ha0, div_mul_cancel₀ _ hv_ne, div_mul_cancel₀ _ hv_ne,
      show c + (m : ℝ) + η - s = (c + η) + ((m : ℝ) - s) by ring,
      show c + (m : ℝ) - η - s = (c - η) + ((m : ℝ) - s) by ring,
      min_add_add_right, max_add_add_right, add_sub_add_right_eq_sub]
  have hterm0 : (Rf m - Lf m) * v = min (f + 1) η - max f (-η) := by
    have h := hterm_gen 0
    simpa [Rf, Lf] using h
  have hterm1 : (Rf (m + 1) - Lf (m + 1)) * v = min (f + 1) (1 + η) - max f (1 - η) := by
    have h := hterm_gen 1
    dsimp [Rf, Lf]
    push_cast
    simpa [add_comm ((1 : ℝ)) (m : ℝ)] using h
  have hterm2 : (Rf (m + 2) - Lf (m + 2)) * v = min (f + 1) (2 + η) - max f (2 - η) := by
    have h := hterm_gen 2
    dsimp [Rf, Lf]
    push_cast
    simpa [add_comm ((2 : ℝ)) (m : ℝ)] using h
  rw [hterm0, hterm1, hterm2]
  rw [min_eq_right (by linarith : η ≤ f + 1), max_eq_left (by linarith : -η ≤ f),
    min_eq_left (by linarith : f + 1 ≤ 2 + η), max_eq_right (by linarith : f ≤ 2 - η)]
  by_cases hfη : f ≤ η
  · rw [max_eq_right (by linarith : 0 ≤ η - f),
      min_eq_left (by linarith : f + 1 ≤ 1 + η),
      max_eq_right (by linarith : f ≤ 1 - η),
      max_eq_right (by linarith : 0 ≤ f + 1 - (1 - η)),
      max_eq_left (by linarith : f + 1 - (2 - η) ≤ 0)]
    linarith
  · rw [max_eq_left (by linarith : η - f ≤ 0)]
    by_cases hf1η : f ≤ 1 - η
    · rw [min_eq_right (by linarith : 1 + η ≤ f + 1),
        max_eq_right hf1η,
        max_eq_right (by linarith : 0 ≤ 1 + η - (1 - η)),
        max_eq_left (by linarith : f + 1 - (2 - η) ≤ 0)]
      linarith
    · rw [min_eq_right (by linarith : 1 + η ≤ f + 1),
        max_eq_left (by linarith : 1 - η ≤ f),
        max_eq_right (by linarith : 0 ≤ 1 + η - f),
        max_eq_right (by linarith : 0 ≤ f + 1 - (2 - η))]
      linarith

private lemma volume_Icc_zero_one_bad_int_le {v : ℤ} {s η : ℝ}
    (hv : 0 < v) (hη0 : 0 ≤ η) (hη_half : η ≤ 1 / 2) :
    volume {t ∈ Set.Icc (0 : ℝ) 1 | distInt ((v : ℝ) * t + s) ≤ η} ≤
      ENNReal.ofReal (2 * η) := by
  have hv_r : 0 < (v : ℝ) := Int.cast_pos.mpr hv
  have hv_ne : (v : ℝ) ≠ 0 := ne_of_gt hv_r
  set N : ℕ := v.toNat
  have hN_pos : 0 < N := by
    dsimp [N]
    omega
  have hN_cast : (N : ℝ) = (v : ℝ) := by
    have hz : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg (le_of_lt hv)
    exact_mod_cast hz
  have hcover :
      {t ∈ Set.Icc (0 : ℝ) 1 | distInt ((v : ℝ) * t + s) ≤ η} ⊆
        ⋃ j ∈ Finset.range N,
          {t ∈ Set.Icc ((j : ℝ) / (v : ℝ)) ((j : ℝ) / (v : ℝ) + 1 / (v : ℝ)) |
            distInt ((v : ℝ) * t + s) ≤ η} := by
    intro t ⟨⟨ht0, ht1⟩, hdist⟩
    rw [Set.mem_iUnion₂]
    rcases lt_or_eq_of_le ht1 with ht_lt1 | rfl
    · set j : ℕ := ⌊(v : ℝ) * t⌋.toNat
      have hvt_nn : 0 ≤ (v : ℝ) * t := mul_nonneg (le_of_lt hv_r) ht0
      have hfl_nn : 0 ≤ ⌊(v : ℝ) * t⌋ := Int.floor_nonneg.mpr hvt_nn
      have hj_cast : (j : ℝ) = (⌊(v : ℝ) * t⌋ : ℝ) := by
        have hz : ((⌊(v : ℝ) * t⌋.toNat : ℕ) : ℤ) = ⌊(v : ℝ) * t⌋ := Int.toNat_of_nonneg hfl_nn
        exact_mod_cast hz
      have hj_lt : j < N := by
        have hvt_lt : (v : ℝ) * t < (v : ℝ) := by nlinarith
        have hfl_lt : (⌊(v : ℝ) * t⌋ : ℝ) < (N : ℝ) := by
          rw [hN_cast]
          exact lt_of_le_of_lt (Int.floor_le _) hvt_lt
        rw [← hj_cast] at hfl_lt
        exact Nat.cast_lt.mp hfl_lt
      refine ⟨j, Finset.mem_range.mpr hj_lt, ⟨?_, ?_⟩, hdist⟩
      · rw [div_le_iff₀ hv_r, hj_cast, mul_comm t (v : ℝ)]
        exact Int.floor_le ((v : ℝ) * t)
      · rw [← add_div, le_div_iff₀ hv_r, hj_cast, mul_comm t (v : ℝ)]
        exact le_of_lt (Int.lt_floor_add_one ((v : ℝ) * t))
    · refine ⟨N - 1, Finset.mem_range.mpr (by omega), ⟨?_, ?_⟩, hdist⟩
      · rw [div_le_iff₀ hv_r]
        have hle : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
        linarith
      · rw [← add_div, le_div_iff₀ hv_r, Nat.cast_sub hN_pos, Nat.cast_one, hN_cast]
        linarith
  calc
    volume {t ∈ Set.Icc (0 : ℝ) 1 | distInt ((v : ℝ) * t + s) ≤ η}
      ≤ volume (⋃ j ∈ Finset.range N,
          {t ∈ Set.Icc ((j : ℝ) / (v : ℝ)) ((j : ℝ) / (v : ℝ) + 1 / (v : ℝ)) |
            distInt ((v : ℝ) * t + s) ≤ η}) := measure_mono hcover
    _ ≤ ∑ j ∈ Finset.range N,
          volume {t ∈ Set.Icc ((j : ℝ) / (v : ℝ)) ((j : ℝ) / (v : ℝ) + 1 / (v : ℝ)) |
            distInt ((v : ℝ) * t + s) ≤ η} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ Finset.range N, ENNReal.ofReal (2 * η / (v : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ volume_unit_bad_le_pd hv_r hη0 hη_half
    _ = ENNReal.ofReal (2 * η) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N), hN_cast,
            mul_div_cancel₀ _ hv_ne]

private noncomputable def sbClipGood (v s δ : ℝ) (p : ℝ × ℝ) (m : ℤ) : ℝ × ℝ :=
  (max p.1 (((m : ℝ) + δ - s) / v), min p.2 (((m : ℝ) + 1 - δ - s) / v))

private noncomputable def pruneRunnerOne (μ v s δ : ℝ) (p : ℝ × ℝ) : List (ℝ × ℝ) := by
  classical
  exact ((Finset.Icc ⌊v * p.1 + s⌋ ⌈v * p.2 + s⌉).toList.map (sbClipGood v s δ p)).filter
    fun q ↦ decide (μ ≤ q.2 - q.1)

private noncomputable def pruneRunnerList (μ v s δ : ℝ) (L : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  L.flatMap (pruneRunnerOne μ v s δ)

private lemma pruneRunnerOne_props {μ v s δ : ℝ} {p : ℝ × ℝ}
    (hv : 0 < v) (hδ : 0 < δ) (hμ : 0 < μ) (h2δvμ : 2 * δ + v * μ ≤ 1)
    (hp0 : 0 ≤ p.1) (hp1 : p.2 ≤ 1) (hplen : μ ≤ p.2 - p.1) :
    IsMinLenList μ (pruneRunnerOne μ v s δ p) ∧
      (∀ q ∈ pruneRunnerOne μ v s δ p,
        Set.Icc q.1 q.2 ⊆ Set.Icc p.1 p.2 ∧
          ∀ t ∈ Set.Icc q.1 q.2, δ ≤ distInt (v * t + s)) ∧
      (∀ t ∈ Set.Icc p.1 p.2,
        t ∉ pdUnion (pruneRunnerOne μ v s δ p) →
          distInt (v * t + s) ≤ δ + v * μ) := by
  classical
  have hv_ne : v ≠ 0 := ne_of_gt hv
  have hsub_props : ∀ q ∈ pruneRunnerOne μ v s δ p,
      0 ≤ q.1 ∧ q.2 ≤ 1 ∧ μ ≤ q.2 - q.1 ∧
        Set.Icc q.1 q.2 ⊆ Set.Icc p.1 p.2 ∧
        ∀ t ∈ Set.Icc q.1 q.2, δ ≤ distInt (v * t + s) := by
    intro q hq
    simp only [pruneRunnerOne, List.mem_filter, List.mem_map, decide_eq_true_eq] at hq
    rcases hq with ⟨⟨m, _, rfl⟩, hqlen⟩
    have hq1_ge : p.1 ≤ (sbClipGood v s δ p m).1 := le_max_left _ _
    have hq2_le : (sbClipGood v s δ p m).2 ≤ p.2 := min_le_left _ _
    refine ⟨le_trans hp0 hq1_ge, le_trans hq2_le hp1, hqlen,
      fun t ht ↦ ⟨le_trans hq1_ge ht.1, le_trans ht.2 hq2_le⟩, fun t ht ↦ ?_⟩
    have hlow : ((m : ℝ) + δ - s) / v ≤ t := le_trans (le_max_right _ _) ht.1
    have hhigh : t ≤ ((m : ℝ) + 1 - δ - s) / v := le_trans ht.2 (min_le_right _ _)
    rw [div_le_iff₀ hv] at hlow
    rw [le_div_iff₀ hv] at hhigh
    exact distInt_ge_of_mem_Icc_int (m := m) (by linarith) (by linarith)
  have hpair_map :
      ((Finset.Icc ⌊v * p.1 + s⌋ ⌈v * p.2 + s⌉).toList.map (sbClipGood v s δ p)).Pairwise
        (fun q₁ q₂ ↦ Disjoint (Set.Icc q₁.1 q₁.2) (Set.Icc q₂.1 q₂.2)) := by
    rw [List.pairwise_map]
    refine ((Finset.nodup_toList _).pairwise_of_forall_ne fun m₁ _ m₂ _ hne ↦ ?_)
    rw [Set.disjoint_left]
    intro t ht1 ht2
    have h1_high : t ≤ ((m₁ : ℝ) + 1 - δ - s) / v := le_trans ht1.2 (min_le_right _ _)
    have h1_low : ((m₁ : ℝ) + δ - s) / v ≤ t := le_trans (le_max_right _ _) ht1.1
    have h2_high : t ≤ ((m₂ : ℝ) + 1 - δ - s) / v := le_trans ht2.2 (min_le_right _ _)
    have h2_low : ((m₂ : ℝ) + δ - s) / v ≤ t := le_trans (le_max_right _ _) ht2.1
    rw [le_div_iff₀ hv] at h1_high h2_high
    rw [div_le_iff₀ hv] at h1_low h2_low
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm_le : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast (by omega : m₁ + 1 ≤ m₂)
      linarith
    · have hm_le : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast (by omega : m₂ + 1 ≤ m₁)
      linarith
  have hpair :
      (pruneRunnerOne μ v s δ p).Pairwise
        (fun q₁ q₂ ↦ Disjoint (Set.Icc q₁.1 q₁.2) (Set.Icc q₂.1 q₂.2)) := by
    simpa only [pruneRunnerOne] using hpair_map.filter _
  refine ⟨⟨fun q hq ↦ ⟨(hsub_props q hq).1, (hsub_props q hq).2.1, (hsub_props q hq).2.2.1⟩, hpair⟩,
    fun q hq ↦ (hsub_props q hq).2.2.2, fun t htp hnotmem ↦ ?_⟩
  by_cases hlt_δ : distInt (v * t + s) < δ
  · linarith [mul_pos hv hμ]
  · have hge_δ : δ ≤ distInt (v * t + s) := not_lt.mp hlt_δ
    set m : ℤ := ⌊v * t + s⌋
    have hf_eq : (m : ℝ) + Int.fract (v * t + s) = v * t + s := Int.floor_add_fract (v * t + s)
    have hm_low : (m : ℝ) + δ ≤ v * t + s := by
      unfold distInt at hge_δ
      linarith [le_trans hge_δ (min_le_left _ _)]
    have hm_high : v * t + s ≤ (m : ℝ) + 1 - δ := by
      unfold distInt at hge_δ
      linarith [le_trans hge_δ (min_le_right _ _)]
    have hm_mem : m ∈ (Finset.Icc ⌊v * p.1 + s⌋ ⌈v * p.2 + s⌉).toList := by
      rw [Finset.mem_toList, Finset.mem_Icc]
      refine ⟨Int.floor_mono (by nlinarith [htp.1]),
        le_trans (Int.floor_le_ceil _) (Int.ceil_mono (by nlinarith [htp.2]))⟩
    set q := sbClipGood v s δ p m
    have htq : t ∈ Set.Icc q.1 q.2 := by
      refine ⟨max_le htp.1 ?_, le_min htp.2 ?_⟩
      · rw [div_le_iff₀ hv]; linarith
      · rw [le_div_iff₀ hv]; linarith
    have hq_short : q.2 - q.1 < μ := by
      by_contra hnot_short
      have hge_μ : μ ≤ q.2 - q.1 := not_lt.mp hnot_short
      apply hnotmem
      rw [mem_pdUnion]
      refine ⟨q, ?_, htq⟩
      simp only [pruneRunnerOne, List.mem_filter, List.mem_map, decide_eq_true_eq]
      exact ⟨⟨m, hm_mem, rfl⟩, hge_μ⟩
    set α_m := ((m : ℝ) + δ - s) / v
    set β_m := ((m : ℝ) + 1 - δ - s) / v
    have hβα : μ ≤ β_m - α_m := by
      dsimp [α_m, β_m]
      rw [div_sub_div_same]
      have hnum : ((m : ℝ) + 1 - δ - s) - ((m : ℝ) + δ - s) = 1 - 2 * δ := by ring
      rw [hnum, le_div_iff₀ hv]
      linarith
    by_cases hleft : p.1 ≤ α_m
    · have hq1 : q.1 = α_m := max_eq_right hleft
      by_cases hright : p.2 ≤ β_m
      · have hq2 : q.2 = p.2 := min_eq_left hright
        rw [hq1, hq2] at hq_short
        have hp2_lt : v * p.2 + s < (m : ℝ) + δ + v * μ := by
          have h1 : (p.2 - α_m) * v < μ * v := mul_lt_mul_of_pos_right hq_short hv
          have h2 : (p.2 - α_m) * v = v * p.2 + s - ((m : ℝ) + δ) := by
            dsimp [α_m]; field_simp [hv_ne]; ring
          linarith
        refine le_trans (distInt_le_abs_sub_int (v * t + s) m) ?_
        rw [abs_le]; constructor <;> nlinarith [htp.2]
      · have hq2 : q.2 = β_m := min_eq_right (le_of_lt (not_le.mp hright))
        rw [hq1, hq2] at hq_short
        linarith
    · have hq1 : q.1 = p.1 := max_eq_left (le_of_lt (not_le.mp hleft))
      by_cases hright : p.2 ≤ β_m
      · have hq2 : q.2 = p.2 := min_eq_left hright
        rw [hq1, hq2] at hq_short
        linarith
      · have hq2 : q.2 = β_m := min_eq_right (le_of_lt (not_le.mp hright))
        rw [hq1, hq2] at hq_short
        have hp1_gt : (m : ℝ) + 1 - δ - v * μ < v * p.1 + s := by
          have h1 : (β_m - p.1) * v < μ * v := mul_lt_mul_of_pos_right hq_short hv
          have h2 : (β_m - p.1) * v = ((m : ℝ) + 1 - δ) - (v * p.1 + s) := by
            dsimp [β_m]; field_simp [hv_ne]; ring
          linarith
        refine le_trans (distInt_le_abs_sub_int (v * t + s) (m + 1)) ?_
        push_cast; rw [abs_le]; constructor <;> nlinarith [htp.1]

private lemma pruneRunnerList_props {μ v s δ minPrev : ℝ} {L : List (ℝ × ℝ)}
    (hv : 0 < v) (hδ : 0 < δ) (hμ : 0 < μ) (h2δvμ : 2 * δ + v * μ ≤ 1)
    (hmin_ge : μ ≤ minPrev) (hL : IsMinLenList minPrev L) :
    IsMinLenList μ (pruneRunnerList μ v s δ L) ∧
      pdUnion (pruneRunnerList μ v s δ L) ⊆ pdUnion L ∧
      (∀ t ∈ pdUnion (pruneRunnerList μ v s δ L), δ ≤ distInt (v * t + s)) ∧
      (∀ t ∈ pdUnion L,
        t ∉ pdUnion (pruneRunnerList μ v s δ L) →
          distInt (v * t + s) ≤ δ + v * μ) := by
  rcases hL with ⟨hbnd, hpair⟩
  have hone := fun p (hp : p ∈ L) ↦
    pruneRunnerOne_props (s := s) hv hδ hμ h2δvμ (hbnd p hp).1 (hbnd p hp).2.1
      (le_trans hmin_ge (hbnd p hp).2.2)
  have hvalid : IsMinLenList μ (pruneRunnerList μ v s δ L) := by
    refine ⟨?_, ?_⟩
    · intro q hq
      simp only [pruneRunnerList, List.mem_flatMap] at hq
      rcases hq with ⟨p, hp, hqp⟩
      exact (hone p hp).1.1 q hqp
    · simp only [pruneRunnerList]
      clear hmin_ge
      induction L with
      | nil => simp
      | cons p ps ih =>
          rcases List.pairwise_cons.mp hpair with ⟨hdisj_p, hpair_ps⟩
          have hbnd_ps := fun r hr ↦ hbnd r (List.mem_cons_of_mem p hr)
          have hone_ps := fun r hr ↦ hone r (List.mem_cons_of_mem p hr)
          rw [List.flatMap_cons, List.pairwise_append]
          refine ⟨(hone p List.mem_cons_self).1.2, ih hbnd_ps hpair_ps hone_ps, ?_⟩
          intro q₁ hq1 q₂ hq2
          rw [List.mem_flatMap] at hq2
          rcases hq2 with ⟨r, hr, hqr⟩
          exact Disjoint.mono
            ((hone p List.mem_cons_self).2.1 q₁ hq1).1
            ((hone_ps r hr).2.1 q₂ hqr).1
            (hdisj_p r hr)
  refine ⟨hvalid, ?_, ?_, ?_⟩
  · intro t ht
    rw [pruneRunnerList, mem_pdUnion_flatMap] at ht
    rcases ht with ⟨p, hp, htp⟩
    rw [mem_pdUnion] at htp ⊢
    rcases htp with ⟨q, hqp, htq⟩
    exact ⟨p, hp, ((hone p hp).2.1 q hqp).1 htq⟩
  · intro t ht
    rw [pruneRunnerList, mem_pdUnion_flatMap] at ht
    rcases ht with ⟨p, hp, htp⟩
    rw [mem_pdUnion] at htp
    rcases htp with ⟨q, hqp, htq⟩
    exact ((hone p hp).2.1 q hqp).2 t htq
  · intro t htL hnot
    rw [mem_pdUnion] at htL
    rcases htL with ⟨p, hp, htp⟩
    apply (hone p hp).2.2 t htp
    intro hmem_p
    apply hnot
    rw [pruneRunnerList, mem_pdUnion_flatMap]
    exact ⟨p, hp, hmem_p⟩

private noncomputable def pruneRunnerGroup (μ : ℝ) (s : ℤ → ℝ) (δ : ℝ) :
    List ℤ → List (ℝ × ℝ) → List (ℝ × ℝ)
  | [], L => L
  | v :: vs, L => pruneRunnerGroup μ s δ vs (pruneRunnerList μ (v : ℝ) (s v) δ L)

private lemma pruneRunnerGroup_props {μ δ minPrev : ℝ} {s : ℤ → ℝ}
    (hδ : 0 < δ) (hμ : 0 < μ) (hmin_ge : μ ≤ minPrev)
    {vs : List ℤ}
    (hvs_pos : ∀ v ∈ vs, 0 < v)
    (hvs_2δ : ∀ v ∈ vs, 2 * δ + (v : ℝ) * μ ≤ 1)
    {L : List (ℝ × ℝ)} (hL : IsMinLenList minPrev L) :
    IsMinLenList μ (pruneRunnerGroup μ s δ vs L) ∧
      pdUnion (pruneRunnerGroup μ s δ vs L) ⊆ pdUnion L ∧
      (∀ v ∈ vs, ∀ t ∈ pdUnion (pruneRunnerGroup μ s δ vs L),
        δ ≤ distInt ((v : ℝ) * t + s v)) ∧
      (∀ t ∈ pdUnion L, t ∉ pdUnion (pruneRunnerGroup μ s δ vs L) →
        ∃ v ∈ vs, distInt ((v : ℝ) * t + s v) ≤ δ + (v : ℝ) * μ) := by
  induction vs generalizing minPrev L with
  | nil =>
      refine ⟨⟨fun p hp ↦ ⟨(hL.1 p hp).1, (hL.1 p hp).2.1, le_trans hmin_ge (hL.1 p hp).2.2⟩,
        hL.2⟩, Set.Subset.rfl, by simp, ?_⟩
      intro t ht hnot
      exact False.elim (hnot ht)
  | cons v vs ih =>
      have hv_pos : 0 < (v : ℝ) := Int.cast_pos.mpr (hvs_pos v List.mem_cons_self)
      have hv_2δ : 2 * δ + (v : ℝ) * μ ≤ 1 := hvs_2δ v List.mem_cons_self
      rcases pruneRunnerList_props (s := s v) hv_pos hδ hμ hv_2δ hmin_ge hL with
        ⟨hL1, hsub1, hgood1, hrem1⟩
      rcases ih le_rfl (fun w hw ↦ hvs_pos w (List.mem_cons_of_mem v hw))
          (fun w hw ↦ hvs_2δ w (List.mem_cons_of_mem v hw)) hL1 with
        ⟨hL2, hsub2, hgood2, hrem2⟩
      simp only [pruneRunnerGroup]
      refine ⟨hL2, Set.Subset.trans hsub2 hsub1, ?_, ?_⟩
      · intro w hw t ht
        rcases List.mem_cons.mp hw with rfl | htail
        · exact hgood1 t (hsub2 ht)
        · exact hgood2 w htail t ht
      · intro t htL hnot2
        by_cases ht1 : t ∈ pdUnion (pruneRunnerList μ (v : ℝ) (s v) δ L)
        · rcases hrem2 t ht1 hnot2 with ⟨w, hw, hdw⟩
          exact ⟨w, List.mem_cons_of_mem v hw, hdw⟩
        · exact ⟨v, List.mem_cons_self, hrem1 t htL ht1⟩

private lemma exists_nat_dyadic_bucket :
    ∀ {n : ℕ}, 2 ≤ n → ∃ L : ℕ, 1 ≤ L ∧ 2 ^ (L - 1) < n ∧ n ≤ 2 ^ L := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
      by_cases hm2 : 2 ≤ m
      · rcases ih hm2 with ⟨L, hL1, hlow, hhigh⟩
        rcases lt_or_eq_of_le hhigh with hlt | rfl
        · exact ⟨L, hL1, lt_trans hlow (Nat.lt_succ_self m), hlt⟩
        · refine ⟨L + 1, by omega, ?_, ?_⟩
          · simp only [Nat.add_sub_cancel]; exact Nat.lt_succ_self _
          · rw [pow_succ]; have : 1 ≤ 2 ^ L := Nat.one_le_two_pow; omega
      · have hm1 : m = 1 := by omega
        subst hm1
        exact ⟨1, le_rfl, by norm_num, by norm_num⟩

private noncomputable def dyadicSlotFinset (T : Set ℤ) (k : ℕ) : Finset ℤ := by
  classical
  exact (Finset.Icc 1 (2 ^ k : ℤ)).filter
    fun v : ℤ ↦ v ∈ T ∧ (2 : ℝ) ^ k / 2 < (v : ℝ) ∧ (v : ℝ) ≤ (2 : ℝ) ^ k

private lemma mem_dyadicSlotFinset_iff {T : Set ℤ} (hT_pos : ∀ v ∈ T, 0 < v) (k : ℕ) (v : ℤ) :
    v ∈ dyadicSlotFinset T k ↔
      v ∈ T ∧ (2 : ℝ) ^ k / 2 < (v : ℝ) ∧ (v : ℝ) ≤ (2 : ℝ) ^ k := by
  simp only [dyadicSlotFinset, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨_, hv⟩; exact hv
  · rintro ⟨hvT, hlow, hhigh⟩
    refine ⟨⟨hT_pos v hvT, ?_⟩, hvT, hlow, hhigh⟩
    have hcast : (v : ℝ) ≤ (((2 ^ k : ℤ) : ℤ) : ℝ) := by push_cast; exact hhigh
    exact Int.cast_le.mp hcast

private lemma card_dyadicSlotFinset_le {T : Set ℤ} {C : ℕ}
    (hT_pos : ∀ v ∈ T, 0 < v)
    (hT_dyadic : ∀ j : ℤ,
      {v ∈ T | (2 : ℝ) ^ j < (v : ℝ) ∧ (v : ℝ) ≤ (2 : ℝ) ^ (j + 1)}.ncard ≤ C)
    (k : ℕ) :
    (dyadicSlotFinset T k).card ≤ C := by
  set j : ℤ := (k : ℤ) - 1
  have hj1 : (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ k := by
    have h : j + 1 = (k : ℤ) := by dsimp [j]; ring
    rw [h, zpow_natCast]
  have hj0 : (2 : ℝ) ^ j = (2 : ℝ) ^ k / 2 := by
    have h2ne : (2 : ℝ) ≠ 0 := by norm_num
    have hp : (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ j * 2 := by
      rw [zpow_add₀ h2ne, zpow_one]
    linarith [hj1, hp]
  have hsub : (↑(dyadicSlotFinset T k) : Set ℤ) ⊆
      {v ∈ T | (2 : ℝ) ^ j < (v : ℝ) ∧ (v : ℝ) ≤ (2 : ℝ) ^ (j + 1)} := by
    intro v hv
    rw [Finset.mem_coe, mem_dyadicSlotFinset_iff hT_pos] at hv
    exact ⟨hv.1, by linarith [hv.2.1], by linarith [hv.2.2]⟩
  calc
    (dyadicSlotFinset T k).card = (↑(dyadicSlotFinset T k) : Set ℤ).ncard :=
      (Set.ncard_coe_finset _).symm
    _ ≤ {v ∈ T | (2 : ℝ) ^ j < (v : ℝ) ∧ (v : ℝ) ≤ (2 : ℝ) ^ (j + 1)}.ncard :=
      Set.ncard_le_ncard hsub (dyadic_int_block_finite hT_pos j)
    _ ≤ C := hT_dyadic j

private lemma exists_dyadicSlot_of_pos_int {v : ℤ} (hv : 0 < v) :
    ∃ k : ℕ, (2 : ℝ) ^ k / 2 < (v : ℝ) ∧ (v : ℝ) ≤ (2 : ℝ) ^ k := by
  set n : ℕ := v.toNat
  have hn1 : 1 ≤ n := by dsimp [n]; omega
  have hn_cast : (n : ℝ) = (v : ℝ) := by
    have hz : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg (le_of_lt hv)
    exact_mod_cast hz
  rw [← hn_cast]
  by_cases hn2 : 2 ≤ n
  · rcases exists_nat_dyadic_bucket hn2 with ⟨L, hL1, hlow, hhigh⟩
    refine ⟨L, ?_, by exact_mod_cast hhigh⟩
    have hlow_r : ((2 ^ (L - 1) : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hlow
    have hpow : ((2 ^ (L - 1) : ℕ) : ℝ) = (2 : ℝ) ^ L / 2 := by
      push_cast
      have hL_eq : L = (L - 1) + 1 := by omega
      nth_rw 2 [hL_eq]
      rw [pow_succ]
      ring
    linarith
  · have hneq : n = 1 := by omega
    rw [hneq]
    exact ⟨0, by norm_num, by norm_num⟩


private noncomputable def sbMinLen (m : ℕ) (h₀ : ℝ) (n : ℕ) : ℝ :=
  2 * h₀ / (2 : ℝ) ^ (m * (n + 1))

private noncomputable def superblockRunners (T : Set ℤ) (m n : ℕ) : List ℤ :=
  (List.range m).flatMap fun u ↦ (dyadicSlotFinset T (m * n + u)).toList

private noncomputable def superblockSeq (T : Set ℤ) (s : ℤ → ℝ) (m : ℕ) (δ h₀ : ℝ) :
    ℕ → List (ℝ × ℝ)
  | 0 => [(0, 1)]
  | n + 1 =>
      pruneRunnerGroup (sbMinLen m h₀ n) s δ (superblockRunners T m n)
        (superblockSeq T s m δ h₀ n)

private lemma geom_half_sum (m : ℕ) :
    ∑ u ∈ Finset.range m, (1 / (2 : ℝ) ^ u) = 2 * (1 - 1 / (2 : ℝ) ^ m) := by
  induction m with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have hk : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [hk]
      ring

private lemma geom_two_sum (m : ℕ) :
    ∑ u ∈ Finset.range m, ((2 : ℝ) ^ u) = (2 : ℝ) ^ m - 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring

private lemma geom_half_rev_sum {m : ℕ} (hm : 1 ≤ m) :
    ∑ u ∈ Finset.range m, (1 / (2 : ℝ) ^ (m - 1 - u)) = 2 * (1 - 1 / (2 : ℝ) ^ m) := by
  have hterm : ∀ u ∈ Finset.range m,
      (1 / (2 : ℝ) ^ (m - 1 - u)) = (2 : ℝ) ^ u / (2 : ℝ) ^ (m - 1) := by
    intro u hu
    have hum : u < m := Finset.mem_range.mp hu
    have hpow : (2 : ℝ) ^ (m - 1) = (2 : ℝ) ^ (m - 1 - u) * (2 : ℝ) ^ u := by
      rw [← pow_add]
      congr 1
      omega
    have h1 : (2 : ℝ) ^ (m - 1 - u) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
    rw [hpow]
    field_simp [h1]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, geom_two_sum]
  have hpow_m : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1) * 2 := by
    rw [← pow_succ, show m - 1 + 1 = m by omega]
  have hp : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
  rw [hpow_m]
  field_simp [hp]

private def SuperblockBound (m q C : ℕ) (δ h₀ : ℝ) : Prop :=
  2 * (C : ℝ) *
    ((m : ℝ) * δ +
      2 * (1 - 1 / (2 : ℝ) ^ m) * (h₀ + δ / (h₀ * (2 : ℝ) ^ (m * (q - 1)))) +
      (m : ℝ) * (2 / (2 : ℝ) ^ (m * q))) ≤
    (1 / (q : ℝ)) * (1 - 1 / (q : ℝ)) ^ (q - 1)

private lemma superblock_params_small {m q C : ℕ} {δ h₀ : ℝ}
    (hm : 1 ≤ m) (hq : 2 ≤ q) (hC : 1 ≤ C) (hδ : 0 < δ) (hh₀ : 0 < h₀)
    (hSB : SuperblockBound m q C δ h₀) :
    2 * δ + h₀ ≤ 1 ∧ δ + h₀ ≤ 1 / 2 := by
  have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hC_r : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hq_r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hpow_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one _).symm
      _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hgeom_ge1 : (1 : ℝ) ≤ 2 * (1 - 1 / (2 : ℝ) ^ m) := by
    have hinv : 1 / (2 : ℝ) ^ m ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpow_ge2
    linarith
  have hrhs_le : (1 / (q : ℝ)) * (1 - 1 / (q : ℝ)) ^ (q - 1) ≤ 1 / 2 := by
    have h0 : 0 ≤ 1 / (q : ℝ) := by positivity
    have h1 : 1 / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq_r
    have h2 : (1 - 1 / (q : ℝ)) ^ (q - 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith
  have hlhs_ge : 2 * (δ + h₀) ≤
      2 * (C : ℝ) *
        ((m : ℝ) * δ +
          2 * (1 - 1 / (2 : ℝ) ^ m) * (h₀ + δ / (h₀ * (2 : ℝ) ^ (m * (q - 1)))) +
          (m : ℝ) * (2 / (2 : ℝ) ^ (m * q))) := by
    have ht1 : δ ≤ (C : ℝ) * ((m : ℝ) * δ) := by
      have : 1 * (1 * δ) ≤ (C : ℝ) * ((m : ℝ) * δ) :=
        mul_le_mul hC_r (mul_le_mul_of_nonneg_right hm_r (le_of_lt hδ)) (by positivity) (by positivity)
      linarith
    have hpos_div : 0 ≤ δ / (h₀ * (2 : ℝ) ^ (m * (q - 1))) := by positivity
    have hpos_tail : 0 ≤ (m : ℝ) * (2 / (2 : ℝ) ^ (m * q)) := by positivity
    have ht2 : h₀ ≤ (C : ℝ) * (2 * (1 - 1 / (2 : ℝ) ^ m) *
        (h₀ + δ / (h₀ * (2 : ℝ) ^ (m * (q - 1))))) := by
      have hh1 : h₀ ≤ 2 * (1 - 1 / (2 : ℝ) ^ m) * (h₀ + δ / (h₀ * (2 : ℝ) ^ (m * (q - 1)))) := by
        nlinarith
      nlinarith
    nlinarith
  unfold SuperblockBound at hSB
  have hsum : 2 * (δ + h₀) ≤ 1 / 2 := le_trans hlhs_ge (le_trans hSB hrhs_le)
  exact ⟨by linarith, by linarith⟩

private lemma superblockSeq_structural {T : Set ℤ} {s : ℤ → ℝ} {m : ℕ} {δ h₀ : ℝ}
    (hm : 1 ≤ m) (hδ : 0 < δ) (hh₀ : 0 < h₀) (h2δh : 2 * δ + h₀ ≤ 1)
    (hT_pos : ∀ v ∈ T, 0 < v) :
    ∀ n : ℕ,
      IsMinLenList (if n = 0 then 1 else sbMinLen m h₀ (n - 1))
          (superblockSeq T s m δ h₀ n) ∧
        pdUnion (superblockSeq T s m δ h₀ (n + 1)) ⊆
          pdUnion (superblockSeq T s m δ h₀ n) ∧
        (∀ u < m, ∀ v ∈ dyadicSlotFinset T (m * n + u),
          ∀ t ∈ pdUnion (superblockSeq T s m δ h₀ (n + 1)),
            δ ≤ distInt ((v : ℝ) * t + s v)) ∧
        (∀ t ∈ pdUnion (superblockSeq T s m δ h₀ n),
          t ∉ pdUnion (superblockSeq T s m δ h₀ (n + 1)) →
            ∃ u ∈ Finset.range m, ∃ v ∈ dyadicSlotFinset T (m * n + u),
              distInt ((v : ℝ) * t + s v) ≤ δ + h₀ / (2 : ℝ) ^ (m - 1 - u)) := by
  have hpow_m_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one _).symm
      _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hμ_pos : ∀ k : ℕ, 0 < sbMinLen m h₀ k := fun k ↦ by
    dsimp [sbMinLen]; positivity
  have hμ_step : ∀ n : ℕ, sbMinLen m h₀ n ≤ (if n = 0 then 1 else sbMinLen m h₀ (n - 1)) := by
    intro n
    split_ifs with hn0
    · subst hn0
      dsimp [sbMinLen]
      rw [mul_one, div_le_iff₀ (by positivity)]
      nlinarith
    · dsimp [sbMinLen]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left m (by omega))
  have hv_ub_μ : ∀ (n u : ℕ), u < m → ∀ v ∈ dyadicSlotFinset T (m * n + u),
      (v : ℝ) * sbMinLen m h₀ n ≤ h₀ / (2 : ℝ) ^ (m - 1 - u) := by
    intro n u hum v hv
    rw [mem_dyadicSlotFinset_iff hT_pos] at hv
    dsimp [sbMinLen]
    have h1 : (v : ℝ) * (2 * h₀ / (2 : ℝ) ^ (m * (n + 1))) ≤
        (2 : ℝ) ^ (m * n + u) * (2 * h₀ / (2 : ℝ) ^ (m * (n + 1))) :=
      mul_le_mul_of_nonneg_right hv.2.2 (by positivity)
    have hexp : m * (n + 1) = (m * n + u) + 1 + (m - 1 - u) := by
      have hmul : m * (n + 1) = m * n + m := Nat.mul_succ m n
      omega
    have h2 : (2 : ℝ) ^ (m * n + u) * (2 * h₀ / (2 : ℝ) ^ (m * (n + 1))) =
        h₀ / (2 : ℝ) ^ (m - 1 - u) := by
      have hpow_split : (2 : ℝ) ^ (m * (n + 1)) =
          (2 : ℝ) ^ (m * n + u) * 2 * (2 : ℝ) ^ (m - 1 - u) := by
        rw [hexp, pow_add (2 : ℝ) (m * n + u + 1) (m - 1 - u), pow_succ]
      rw [hpow_split]
      have hp1 : (2 : ℝ) ^ (m * n + u) ≠ 0 := by positivity
      have hp2 : (2 : ℝ) ^ (m - 1 - u) ≠ 0 := by positivity
      field_simp [hp1, hp2]
    linarith
  have hvs_props : ∀ n : ℕ,
      (∀ v ∈ superblockRunners T m n, 0 < v) ∧
        (∀ v ∈ superblockRunners T m n, 2 * δ + (v : ℝ) * sbMinLen m h₀ n ≤ 1) := by
    intro n
    refine ⟨?_, ?_⟩
    · intro v hv
      simp only [superblockRunners, List.mem_flatMap, List.mem_range, Finset.mem_toList] at hv
      rcases hv with ⟨u, _, hvu⟩
      exact hT_pos v ((mem_dyadicSlotFinset_iff hT_pos _ _).mp hvu).1
    · intro v hv
      simp only [superblockRunners, List.mem_flatMap, List.mem_range, Finset.mem_toList] at hv
      rcases hv with ⟨u, hum, hvu⟩
      have hub := hv_ub_μ n u hum v hvu
      have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m - 1 - u) := one_le_pow₀ (by norm_num)
      have hh_le : h₀ / (2 : ℝ) ^ (m - 1 - u) ≤ h₀ :=
        div_le_self (le_of_lt hh₀) hpow1
      linarith
  intro n
  have hvalid :
      IsMinLenList (if n = 0 then 1 else sbMinLen m h₀ (n - 1))
        (superblockSeq T s m δ h₀ n) := by
    induction n with
    | zero =>
        refine ⟨?_, List.pairwise_singleton _ _⟩
        intro p hp
        simp only [superblockSeq, List.mem_singleton] at hp
        subst hp; norm_num
    | succ k ih =>
        simpa [superblockSeq] using
          (pruneRunnerGroup_props hδ (hμ_pos k) (hμ_step k) (hvs_props k).1 (hvs_props k).2 ih).1
  have hgrp := pruneRunnerGroup_props (s := s) hδ (hμ_pos n) (hμ_step n)
    (hvs_props n).1 (hvs_props n).2 hvalid
  refine ⟨hvalid, hgrp.2.1, ?_, ?_⟩
  · intro u hum v hvu t ht
    apply hgrp.2.2.1 v _ t ht
    simp only [superblockRunners, List.mem_flatMap, List.mem_range, Finset.mem_toList]
    exact ⟨u, hum, hvu⟩
  · intro t htn htn1
    rcases hgrp.2.2.2 t htn htn1 with ⟨v, hvs, hdist⟩
    simp only [superblockRunners, List.mem_flatMap, List.mem_range, Finset.mem_toList] at hvs
    rcases hvs with ⟨u, hum, hvu⟩
    exact ⟨u, Finset.mem_range.mpr hum, v, hvu, le_trans hdist (by linarith [hv_ub_μ n u hum v hvu])⟩

private lemma superblockBound_sum_le {m q C : ℕ} {δ h₀ : ℝ}
    (hm : 1 ≤ m) (hq : 2 ≤ q) (hh₀ : 0 < h₀)
    (hSB : SuperblockBound m q C δ h₀) :
    2 * (C : ℝ) *
      (∑ u ∈ Finset.range m,
        (δ + h₀ / (2 : ℝ) ^ (m - 1 - u)) *
          (1 + 1 / (h₀ * (2 : ℝ) ^ (m * (q - 1) + u)))) ≤
      (1 / (q : ℝ)) * (1 - 1 / (q : ℝ)) ^ (q - 1) := by
  have hterm_eq : ∀ u ∈ Finset.range m,
      (δ + h₀ / (2 : ℝ) ^ (m - 1 - u)) *
          (1 + 1 / (h₀ * (2 : ℝ) ^ (m * (q - 1) + u))) =
        δ + h₀ * (1 / (2 : ℝ) ^ (m - 1 - u)) +
          (δ / (h₀ * (2 : ℝ) ^ (m * (q - 1)))) * (1 / (2 : ℝ) ^ u) +
          (2 / (2 : ℝ) ^ (m * q)) := by
    intro u hu
    have hum : u < m := Finset.mem_range.mp hu
    have hh_ne : h₀ ≠ 0 := ne_of_gt hh₀
    have hexp : m * q = (m - 1 - u) + (m * (q - 1) + u) + 1 := by
      have hq1 : 1 + (q - 1) = q := by omega
      calc
        m * q = m * (1 + (q - 1)) := by rw [hq1]
        _ = m + m * (q - 1) := by ring
        _ = (m - 1 - u) + (m * (q - 1) + u) + 1 := by omega
    have hprod_pow :
        (2 : ℝ) ^ (m - 1 - u) * (2 : ℝ) ^ (m * (q - 1) + u) =
          (2 : ℝ) ^ (m * q) / 2 := by
      rw [← pow_add, hexp, pow_succ]
      ring
    have h1 : (2 : ℝ) ^ (m - 1 - u) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ (m * (q - 1) + u) ≠ 0 := by positivity
    have h3 : (2 : ℝ) ^ (m * (q - 1)) ≠ 0 := by positivity
    have h4 : (2 : ℝ) ^ u ≠ 0 := by positivity
    have h5 : (2 : ℝ) ^ (m * q) ≠ 0 := by positivity
    have hsplit : (2 : ℝ) ^ (m * (q - 1) + u) = (2 : ℝ) ^ (m * (q - 1)) * (2 : ℝ) ^ u :=
      pow_add _ _ _
    have hcross :
        (h₀ / (2 : ℝ) ^ (m - 1 - u)) * (1 / (h₀ * (2 : ℝ) ^ (m * (q - 1) + u))) =
          2 / (2 : ℝ) ^ (m * q) := by
      calc
        (h₀ / (2 : ℝ) ^ (m - 1 - u)) * (1 / (h₀ * (2 : ℝ) ^ (m * (q - 1) + u)))
          = 1 / ((2 : ℝ) ^ (m - 1 - u) * (2 : ℝ) ^ (m * (q - 1) + u)) := by
              field_simp [hh_ne, h1, h2]
        _ = 1 / ((2 : ℝ) ^ (m * q) / 2) := by rw [hprod_pow]
        _ = 2 / (2 : ℝ) ^ (m * q) := by field_simp [h5]
    have hmid :
        δ * (1 / (h₀ * (2 : ℝ) ^ (m * (q - 1) + u))) =
          (δ / (h₀ * (2 : ℝ) ^ (m * (q - 1)))) * (1 / (2 : ℝ) ^ u) := by
      rw [hsplit]
      field_simp [hh_ne, h3, h4]
    calc
      (δ + h₀ / (2 : ℝ) ^ (m - 1 - u)) *
          (1 + 1 / (h₀ * (2 : ℝ) ^ (m * (q - 1) + u)))
        = δ + (h₀ / (2 : ℝ) ^ (m - 1 - u)) +
            δ * (1 / (h₀ * (2 : ℝ) ^ (m * (q - 1) + u))) +
            (h₀ / (2 : ℝ) ^ (m - 1 - u)) * (1 / (h₀ * (2 : ℝ) ^ (m * (q - 1) + u))) := by ring
      _ = δ + h₀ * (1 / (2 : ℝ) ^ (m - 1 - u)) +
            (δ / (h₀ * (2 : ℝ) ^ (m * (q - 1)))) * (1 / (2 : ℝ) ^ u) +
            (2 / (2 : ℝ) ^ (m * q)) := by
          rw [hmid, hcross]; ring
  rw [Finset.sum_congr rfl hterm_eq]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum, geom_half_rev_sum hm, geom_half_sum]
  have halg :
      2 * (C : ℝ) *
        ((m : ℝ) * δ + h₀ * (2 * (1 - 1 / (2 : ℝ) ^ m)) +
          δ / (h₀ * (2 : ℝ) ^ (m * (q - 1))) * (2 * (1 - 1 / (2 : ℝ) ^ m)) +
          (m : ℝ) * (2 / (2 : ℝ) ^ (m * q))) =
      2 * (C : ℝ) *
        ((m : ℝ) * δ +
          2 * (1 - 1 / (2 : ℝ) ^ m) * (h₀ + δ / (h₀ * (2 : ℝ) ^ (m * (q - 1)))) +
          (m : ℝ) * (2 / (2 : ℝ) ^ (m * q))) := by ring
  rw [halg]
  exact hSB

private lemma superblockSeq_len_ge {T : Set ℤ} {s : ℤ → ℝ} {m q C : ℕ} {δ h₀ : ℝ}
    (hm : 1 ≤ m) (hq : 2 ≤ q) (hC : 1 ≤ C) (hδ : 0 < δ) (hh₀ : 0 < h₀)
    (hT_pos : ∀ v ∈ T, 0 < v)
    (hT_dyadic : ∀ j : ℤ,
      {v ∈ T | (2 : ℝ) ^ j < (v : ℝ) ∧ (v : ℝ) ≤ (2 : ℝ) ^ (j + 1)}.ncard ≤ C)
    (hSB : SuperblockBound m q C δ h₀) :
    ∀ n : ℕ,
      (∀ r ≤ n, pdUnion (superblockSeq T s m δ h₀ n) ⊆
        pdUnion (superblockSeq T s m δ h₀ r)) ∧
        (∀ k < m * n, ∀ v ∈ dyadicSlotFinset T k,
          ∀ t ∈ pdUnion (superblockSeq T s m δ h₀ n),
            δ ≤ distInt ((v : ℝ) * t + s v)) ∧
        (1 - 1 / (q : ℝ)) ^ n ≤ pdLen (superblockSeq T s m δ h₀ n) ∧
        (∀ i < n,
          (1 - 1 / (q : ℝ)) * pdLen (superblockSeq T s m δ h₀ i) ≤
            pdLen (superblockSeq T s m δ h₀ (i + 1))) := by
  rcases superblock_params_small hm hq hC hδ hh₀ hSB with ⟨h2δh, hδh_half⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  set ρ : ℝ := 1 - 1 / (q : ℝ)
  have hρ_pos : 0 < ρ := by
    dsimp [ρ]
    have : 1 / (q : ℝ) < 1 := (div_lt_one hq_pos).mpr (by linarith)
    linarith
  have hρ_le1 : ρ ≤ 1 := by
    dsimp [ρ]
    have : 0 ≤ 1 / (q : ℝ) := by positivity
    linarith
  have hstruct := superblockSeq_structural (s := s) hm hδ hh₀ h2δh hT_pos
  have hη_half : ∀ u : ℕ, δ + h₀ / (2 : ℝ) ^ (m - 1 - u) ≤ 1 / 2 := fun u ↦ by
    have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m - 1 - u) := one_le_pow₀ (by norm_num)
    have hh_le : h₀ / (2 : ℝ) ^ (m - 1 - u) ≤ h₀ := div_le_self (le_of_lt hh₀) hp1
    linarith
  have hsum_full :
      2 * (C : ℝ) *
        (∑ u ∈ Finset.range m,
          (δ + h₀ / (2 : ℝ) ^ (m - 1 - u)) *
            (1 + 1 / (h₀ * (2 : ℝ) ^ (m * (q - 1) + u)))) ≤
        (1 / (q : ℝ)) * ρ ^ (q - 1) :=
    superblockBound_sum_le hm hq hh₀ hSB
  intro n
  induction n with
  | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro r hr; have hr0 : r = 0 := Nat.le_zero.mp hr; subst hr0; exact Set.Subset.rfl
      · intro k hk; omega
      · simp [superblockSeq, pdLen]
      · intro i hi; omega
  | succ n ih =>
      rcases ih with ⟨hsub_n, hgood_n, hlen_n, hstep_n⟩
      rcases hstruct n with ⟨hvalid_n, hsub_one, hgood_cur, hrem_cur⟩
      have hvalid_succ := (hstruct (n + 1)).1
      have hsub_all : ∀ r ≤ n + 1,
          pdUnion (superblockSeq T s m δ h₀ (n + 1)) ⊆
            pdUnion (superblockSeq T s m δ h₀ r) := by
        intro r hr
        rcases Nat.of_le_succ hr with hrn | rfl
        · exact Set.Subset.trans hsub_one (hsub_n r hrn)
        · exact Set.Subset.rfl
      have hgood_all : ∀ k < m * (n + 1), ∀ v ∈ dyadicSlotFinset T k,
          ∀ t ∈ pdUnion (superblockSeq T s m δ h₀ (n + 1)),
            δ ≤ distInt ((v : ℝ) * t + s v) := by
        intro k hk v hvk t ht
        by_cases hkn : k < m * n
        · exact hgood_n k hkn v hvk t (hsub_one ht)
        · have hu_lt : k - m * n < m := by
            have : m * (n + 1) = m * n + m := by ring
            omega
          have hk_eq : m * n + (k - m * n) = k := by omega
          rw [← hk_eq] at hvk
          exact hgood_cur (k - m * n) hu_lt v hvk t ht
      have hratio_step :
          ρ * pdLen (superblockSeq T s m δ h₀ n) ≤
            pdLen (superblockSeq T s m δ h₀ (n + 1)) := by
        set Un := pdUnion (superblockSeq T s m δ h₀ n)
        set Un1 := pdUnion (superblockSeq T s m δ h₀ (n + 1))
        set Ln := pdLen (superblockSeq T s m δ h₀ n)
        set Ln1 := pdLen (superblockSeq T s m δ h₀ (n + 1))
        have hmin_nn_n : 0 ≤ (if n = 0 then (1 : ℝ) else sbMinLen m h₀ (n - 1)) := by
          split_ifs
          · norm_num
          · dsimp [sbMinLen]; positivity
        have hmin_nn_n1 : 0 ≤ (if n + 1 = 0 then (1 : ℝ) else sbMinLen m h₀ n) := by
          simp only [Nat.succ_ne_zero, ↓reduceIte]; dsimp [sbMinLen]; positivity
        have hvol_n : volume Un = ENNReal.ofReal Ln :=
          volume_pdUnion_eq (fun p hp ↦ sub_nonneg.mp (le_trans hmin_nn_n (hvalid_n.1 p hp).2.2)) hvalid_n.2
        have hvol_n1 : volume Un1 = ENNReal.ofReal Ln1 :=
          volume_pdUnion_eq (fun p hp ↦ sub_nonneg.mp (le_trans hmin_nn_n1 (hvalid_succ.1 p hp).2.2)) hvalid_succ.2
        have hLn1_nn : 0 ≤ Ln1 :=
          pdLen_nonneg fun p hp ↦ sub_nonneg.mp (le_trans hmin_nn_n1 (hvalid_succ.1 p hp).2.2)
        have hdiff_vol : ENNReal.ofReal (Ln - Ln1) = volume (Un \ Un1) := by
          have hfin : volume Un1 ≠ ⊤ := by rw [hvol_n1]; exact ENNReal.ofReal_ne_top
          rw [measure_sdiff hsub_one (measurableSet_pdUnion _).nullMeasurableSet hfin,
            hvol_n, hvol_n1, ENNReal.ofReal_sub _ hLn1_nn]
        by_cases hlt_q : n < q
        · have hdiff_sub0 :
              Un \ Un1 ⊆
                ⋃ u ∈ Finset.range m, ⋃ v ∈ dyadicSlotFinset T (m * n + u),
                  {t ∈ Set.Icc (0 : ℝ) 1 |
                    distInt ((v : ℝ) * t + s v) ≤ δ + h₀ / (2 : ℝ) ^ (m - 1 - u)} := by
            intro t ⟨htn, htn1⟩
            have ht0 := hsub_n 0 (Nat.zero_le n) htn
            have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := by
              simpa [superblockSeq, pdUnion] using ht0
            rcases hrem_cur t htn htn1 with ⟨u, hu, v, hv, hdist⟩
            rw [Set.mem_iUnion₂]
            refine ⟨u, hu, ?_⟩
            rw [Set.mem_iUnion₂]
            exact ⟨v, hv, ht_Icc, hdist⟩
          have hvol_le :
              ENNReal.ofReal (Ln - Ln1) ≤
                ENNReal.ofReal (2 * (C : ℝ) *
                  ∑ u ∈ Finset.range m, (δ + h₀ / (2 : ℝ) ^ (m - 1 - u))) := by
            rw [hdiff_vol]
            calc
              volume (Un \ Un1)
                ≤ ∑ u ∈ Finset.range m,
                    volume (⋃ v ∈ dyadicSlotFinset T (m * n + u),
                      {t ∈ Set.Icc (0 : ℝ) 1 |
                        distInt ((v : ℝ) * t + s v) ≤ δ + h₀ / (2 : ℝ) ^ (m - 1 - u)}) :=
                    le_trans (measure_mono hdiff_sub0) (measure_biUnion_finset_le _ _)
              _ ≤ ∑ u ∈ Finset.range m,
                    ∑ v ∈ dyadicSlotFinset T (m * n + u),
                      volume {t ∈ Set.Icc (0 : ℝ) 1 |
                        distInt ((v : ℝ) * t + s v) ≤ δ + h₀ / (2 : ℝ) ^ (m - 1 - u)} :=
                    Finset.sum_le_sum fun u _ ↦ measure_biUnion_finset_le _ _
              _ ≤ ∑ u ∈ Finset.range m,
                    ∑ _v ∈ dyadicSlotFinset T (m * n + u),
                      ENNReal.ofReal (2 * (δ + h₀ / (2 : ℝ) ^ (m - 1 - u))) :=
                    Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v hv ↦
                      volume_Icc_zero_one_bad_int_le
                        (hT_pos v ((mem_dyadicSlotFinset_iff hT_pos _ _).mp hv).1)
                        (by positivity) (hη_half u)
              _ ≤ ∑ u ∈ Finset.range m,
                    ENNReal.ofReal (2 * (C : ℝ) * (δ + h₀ / (2 : ℝ) ^ (m - 1 - u))) := by
                    refine Finset.sum_le_sum fun u _ ↦ ?_
                    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
                    apply ENNReal.ofReal_le_ofReal
                    have hcard : ((dyadicSlotFinset T (m * n + u)).card : ℝ) ≤ (C : ℝ) := by
                      exact_mod_cast card_dyadicSlotFinset_le hT_pos hT_dyadic (m * n + u)
                    nlinarith [show 0 ≤ δ + h₀ / (2 : ℝ) ^ (m - 1 - u) by positivity]
              _ = ENNReal.ofReal (2 * (C : ℝ) *
                    ∑ u ∈ Finset.range m, (δ + h₀ / (2 : ℝ) ^ (m - 1 - u))) := by
                    rw [Finset.mul_sum]
                    exact (ENNReal.ofReal_sum_of_nonneg fun u _ ↦ by positivity).symm
          have hloss1 :
              Ln - Ln1 ≤ 2 * (C : ℝ) * ∑ u ∈ Finset.range m, (δ + h₀ / (2 : ℝ) ^ (m - 1 - u)) :=
            (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_le
          have hle_full :
              2 * (C : ℝ) * ∑ u ∈ Finset.range m, (δ + h₀ / (2 : ℝ) ^ (m - 1 - u)) ≤
                (1 / (q : ℝ)) * ρ ^ (q - 1) := by
            refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hsum_full
            refine Finset.sum_le_sum fun u _ ↦ ?_
            have h1 : (1 : ℝ) ≤ 1 + 1 / (h₀ * (2 : ℝ) ^ (m * (q - 1) + u)) := by
              have : 0 ≤ 1 / (h₀ * (2 : ℝ) ^ (m * (q - 1) + u)) := by positivity
              linarith
            nlinarith [show 0 ≤ δ + h₀ / (2 : ℝ) ^ (m - 1 - u) by positivity]
          have hρ_pow : ρ ^ (q - 1) ≤ ρ ^ n :=
            pow_le_pow_of_le_one (le_of_lt hρ_pos) hρ_le1 (by omega)
          have hloss_le : Ln - Ln1 ≤ (1 / (q : ℝ)) * Ln := by
            calc
              Ln - Ln1 ≤ (1 / (q : ℝ)) * ρ ^ (q - 1) := le_trans hloss1 hle_full
              _ ≤ (1 / (q : ℝ)) * ρ ^ n := mul_le_mul_of_nonneg_left hρ_pow (by positivity)
              _ ≤ (1 / (q : ℝ)) * Ln := mul_le_mul_of_nonneg_left hlen_n (by positivity)
          have hgoal : (1 - 1 / (q : ℝ)) * Ln ≤ Ln1 := by linarith
          exact hgoal
        · have hge_q : q ≤ n := not_lt.mp hlt_q
          obtain ⟨r, hr_eq⟩ : ∃ r : ℕ, r = n - q + 1 := ⟨n - q + 1, rfl⟩
          have hrn : r ≤ n := by omega
          have hr_ne0 : r ≠ 0 := by omega
          have hr_sub : r - 1 = n - q := by omega
          set Ur := pdUnion (superblockSeq T s m δ h₀ r)
          set Lr := pdLen (superblockSeq T s m δ h₀ r)
          have hvalid_r : IsMinLenList (sbMinLen m h₀ (n - q)) (superblockSeq T s m δ h₀ r) := by
            have hraw := (hstruct r).1
            simpa [hr_ne0, hr_sub] using hraw
          have hLr_nn : 0 ≤ Lr :=
            pdLen_nonneg fun p hp ↦ sub_nonneg.mp
              (le_trans (by dsimp [sbMinLen]; positivity) (hvalid_r.1 p hp).2.2)
          have hdiff_subr :
              Un \ Un1 ⊆
                ⋃ u ∈ Finset.range m, ⋃ v ∈ dyadicSlotFinset T (m * n + u),
                  (Ur ∩ {t : ℝ |
                    distInt ((v : ℝ) * t + s v) ≤ δ + h₀ / (2 : ℝ) ^ (m - 1 - u)}) := by
            intro t ⟨htn, htn1⟩
            have htr := hsub_n r hrn htn
            rcases hrem_cur t htn htn1 with ⟨u, hu, v, hv, hdist⟩
            rw [Set.mem_iUnion₂]
            refine ⟨u, hu, ?_⟩
            rw [Set.mem_iUnion₂]
            exact ⟨v, hv, htr, hdist⟩
          have hv_min_prod : ∀ u < m, ∀ v ∈ dyadicSlotFinset T (m * n + u),
              h₀ * (2 : ℝ) ^ (m * (q - 1) + u) ≤ (v : ℝ) * sbMinLen m h₀ (n - q) := by
            intro u _ v hv
            rw [mem_dyadicSlotFinset_iff hT_pos] at hv
            dsimp [sbMinLen]
            have h1 : ((2 : ℝ) ^ (m * n + u) / 2) * (2 * h₀ / (2 : ℝ) ^ (m * (n - q + 1))) ≤
                (v : ℝ) * (2 * h₀ / (2 : ℝ) ^ (m * (n - q + 1))) :=
              mul_le_mul_of_nonneg_right (le_of_lt hv.2.1) (by positivity)
            have hexp : m * n + u = m * (n - q + 1) + (m * (q - 1) + u) := by
              have hadd : (n - q + 1) + (q - 1) = n := by omega
              calc
                m * n + u = m * ((n - q + 1) + (q - 1)) + u := by rw [hadd]
                _ = m * (n - q + 1) + (m * (q - 1) + u) := by ring
            have h2 : ((2 : ℝ) ^ (m * n + u) / 2) * (2 * h₀ / (2 : ℝ) ^ (m * (n - q + 1))) =
                h₀ * (2 : ℝ) ^ (m * (q - 1) + u) := by
              rw [hexp, pow_add]
              have hp : (2 : ℝ) ^ (m * (n - q + 1)) ≠ 0 := by positivity
              field_simp [hp]
            linarith
          have hvol_le :
              ENNReal.ofReal (Ln - Ln1) ≤
                ENNReal.ofReal (2 * (C : ℝ) *
                  (∑ u ∈ Finset.range m,
                    (δ + h₀ / (2 : ℝ) ^ (m - 1 - u)) *
                      (1 + 1 / (h₀ * (2 : ℝ) ^ (m * (q - 1) + u)))) * Lr) := by
            rw [hdiff_vol]
            calc
              volume (Un \ Un1)
                ≤ ∑ u ∈ Finset.range m,
                    volume (⋃ v ∈ dyadicSlotFinset T (m * n + u),
                      (Ur ∩ {t : ℝ |
                        distInt ((v : ℝ) * t + s v) ≤ δ + h₀ / (2 : ℝ) ^ (m - 1 - u)})) :=
                    le_trans (measure_mono hdiff_subr) (measure_biUnion_finset_le _ _)
              _ ≤ ∑ u ∈ Finset.range m,
                    ∑ v ∈ dyadicSlotFinset T (m * n + u),
                      volume (Ur ∩ {t : ℝ |
                        distInt ((v : ℝ) * t + s v) ≤ δ + h₀ / (2 : ℝ) ^ (m - 1 - u)}) :=
                    Finset.sum_le_sum fun u _ ↦ measure_biUnion_finset_le _ _
              _ ≤ ∑ u ∈ Finset.range m,
                    ∑ _v ∈ dyadicSlotFinset T (m * n + u),
                      ENNReal.ofReal (2 * (δ + h₀ / (2 : ℝ) ^ (m - 1 - u)) *
                        (1 + 1 / (h₀ * (2 : ℝ) ^ (m * (q - 1) + u))) * Lr) := by
                    refine Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ ?_
                    have hum : u < m := Finset.mem_range.mp hu
                    have hv_pos : 0 < (v : ℝ) :=
                      Int.cast_pos.mpr (hT_pos v ((mem_dyadicSlotFinset_iff hT_pos _ _).mp hv).1)
                    refine le_trans
                      (volume_pdUnion_bad_le hv_pos (by dsimp [sbMinLen]; positivity)
                        (by positivity) (hη_half u) hvalid_r)
                      (ENNReal.ofReal_le_ofReal ?_)
                    have hinv : 1 / ((v : ℝ) * sbMinLen m h₀ (n - q)) ≤
                        1 / (h₀ * (2 : ℝ) ^ (m * (q - 1) + u)) :=
                      one_div_le_one_div_of_le (by positivity) (hv_min_prod u hum v hv)
                    have hfac : 2 * (δ + h₀ / (2 : ℝ) ^ (m - 1 - u)) *
                        (1 + 1 / ((v : ℝ) * sbMinLen m h₀ (n - q))) ≤
                      2 * (δ + h₀ / (2 : ℝ) ^ (m - 1 - u)) *
                        (1 + 1 / (h₀ * (2 : ℝ) ^ (m * (q - 1) + u))) :=
                      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
                    exact mul_le_mul_of_nonneg_right hfac hLr_nn
              _ ≤ ∑ u ∈ Finset.range m,
                    ENNReal.ofReal (2 * (C : ℝ) *
                      ((δ + h₀ / (2 : ℝ) ^ (m - 1 - u)) *
                        (1 + 1 / (h₀ * (2 : ℝ) ^ (m * (q - 1) + u)))) * Lr) := by
                    refine Finset.sum_le_sum fun u _ ↦ ?_
                    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
                    apply ENNReal.ofReal_le_ofReal
                    have hcard : ((dyadicSlotFinset T (m * n + u)).card : ℝ) ≤ (C : ℝ) := by
                      exact_mod_cast card_dyadicSlotFinset_le hT_pos hT_dyadic (m * n + u)
                    have hfac_nn : 0 ≤ (δ + h₀ / (2 : ℝ) ^ (m - 1 - u)) *
                        (1 + 1 / (h₀ * (2 : ℝ) ^ (m * (q - 1) + u))) * Lr := by positivity
                    nlinarith
              _ = ENNReal.ofReal (2 * (C : ℝ) *
                    (∑ u ∈ Finset.range m,
                      (δ + h₀ / (2 : ℝ) ^ (m - 1 - u)) *
                        (1 + 1 / (h₀ * (2 : ℝ) ^ (m * (q - 1) + u)))) * Lr) := by
                    rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ by positivity)]
                    congr 1
                    rw [Finset.mul_sum, Finset.sum_mul]
          have hrhs_nn :
              0 ≤ 2 * (C : ℝ) *
                (∑ u ∈ Finset.range m,
                  (δ + h₀ / (2 : ℝ) ^ (m - 1 - u)) *
                    (1 + 1 / (h₀ * (2 : ℝ) ^ (m * (q - 1) + u)))) * Lr :=
            mul_nonneg
              (mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ ↦ by positivity))
              hLr_nn
          have hloss_r :
              Ln - Ln1 ≤
                2 * (C : ℝ) *
                  (∑ u ∈ Finset.range m,
                    (δ + h₀ / (2 : ℝ) ^ (m - 1 - u)) *
                      (1 + 1 / (h₀ * (2 : ℝ) ^ (m * (q - 1) + u)))) * Lr :=
            (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hvol_le
          have hρ_iter : ∀ d : ℕ, r + d ≤ n →
              ρ ^ d * Lr ≤ pdLen (superblockSeq T s m δ h₀ (r + d)) := by
            intro d
            induction d with
            | zero => intro _; simp [Lr]
            | succ d ihd =>
                intro hrd
                have hprev := ihd (by omega)
                have hst := hstep_n (r + d) (by omega)
                rw [pow_succ']
                calc
                  ρ * ρ ^ d * Lr = ρ * (ρ ^ d * Lr) := by ring
                  _ ≤ ρ * pdLen (superblockSeq T s m δ h₀ (r + d)) :=
                      mul_le_mul_of_nonneg_left hprev (le_of_lt hρ_pos)
                  _ ≤ pdLen (superblockSeq T s m δ h₀ (r + d + 1)) := hst
          have hρLr_le_Ln : ρ ^ (q - 1) * Lr ≤ Ln := by
            have hrd : r + (q - 1) = n := by omega
            have h := hρ_iter (q - 1) (by omega)
            rwa [hrd] at h
          have hloss_le : Ln - Ln1 ≤ (1 / (q : ℝ)) * Ln := by
            calc
              Ln - Ln1 ≤ ((1 / (q : ℝ)) * ρ ^ (q - 1)) * Lr :=
                  le_trans hloss_r (mul_le_mul_of_nonneg_right hsum_full hLr_nn)
              _ = (1 / (q : ℝ)) * (ρ ^ (q - 1) * Lr) := by ring
              _ ≤ (1 / (q : ℝ)) * Ln := mul_le_mul_of_nonneg_left hρLr_le_Ln (by positivity)
          have hgoal : (1 - 1 / (q : ℝ)) * Ln ≤ Ln1 := by linarith
          exact hgoal
      refine ⟨hsub_all, hgood_all, ?_, ?_⟩
      · rw [pow_succ']
        exact le_trans (mul_le_mul_of_nonneg_left hlen_n (le_of_lt hρ_pos)) hratio_step
      · intro i hi
        by_cases hin : i < n
        · exact hstep_n i hin
        · have heq : i = n := by omega
          subst heq
          exact hratio_step

private lemma superblock_finset_measure_pos {F : Finset ℤ} {s : ℤ → ℝ} {m q C : ℕ} {δ h₀ : ℝ}
    (hm : 1 ≤ m) (hq : 2 ≤ q) (hC : 1 ≤ C) (hδ : 0 < δ) (hh₀ : 0 < h₀)
    (hF_pos : ∀ v ∈ F, 0 < v)
    (hF_dyadic : ∀ j : ℤ,
      (F.filter (fun v : ℤ ↦ (2 : ℝ) ^ j < (v : ℝ) ∧ (v : ℝ) ≤ (2 : ℝ) ^ (j + 1))).card ≤ C)
    (hSB : SuperblockBound m q C δ h₀) :
    0 < (volume {θ ∈ Set.Ico (0 : ℝ) 1 |
      ∀ v ∈ F, δ ≤ distInt ((v : ℝ) * θ + s v)}).toReal := by
  have hT_pos : ∀ v ∈ (↑F : Set ℤ), 0 < v := fun v hv ↦ hF_pos v (Finset.mem_coe.mp hv)
  have hT_dyadic : ∀ j : ℤ,
      {v ∈ (↑F : Set ℤ) | (2 : ℝ) ^ j < (v : ℝ) ∧ (v : ℝ) ≤ (2 : ℝ) ^ (j + 1)}.ncard ≤ C := by
    intro j
    have heq : {v ∈ (↑F : Set ℤ) | (2 : ℝ) ^ j < (v : ℝ) ∧ (v : ℝ) ≤ (2 : ℝ) ^ (j + 1)} =
        (↑(F.filter (fun v : ℤ ↦ (2 : ℝ) ^ j < (v : ℝ) ∧ (v : ℝ) ≤ (2 : ℝ) ^ (j + 1))) : Set ℤ) := by
      ext v; simp
    rw [heq, Set.ncard_coe_finset]
    exact hF_dyadic j
  rcases superblock_params_small hm hq hC hδ hh₀ hSB with ⟨h2δh, _⟩
  have hstruct := superblockSeq_structural (T := (↑F : Set ℤ)) (s := s) hm hδ hh₀ h2δh hT_pos
  have hlen := superblockSeq_len_ge (T := (↑F : Set ℤ)) (s := s) hm hq hC hδ hh₀ hT_pos hT_dyadic hSB
  set A : ℕ := F.sup Int.natAbs
  set S : ℕ := A + 1
  set LS := superblockSeq (↑F : Set ℤ) s m δ h₀ S
  set Target := {θ ∈ Set.Ico (0 : ℝ) 1 | ∀ v ∈ F, δ ≤ distInt ((v : ℝ) * θ + s v)}
  have hvalid_S := (hstruct S).1
  have hopen_sub : pdOpenUnion LS ⊆ Target := by
    intro θ hθ
    have hbnd : ∀ p ∈ LS, 0 ≤ p.1 ∧ p.2 ≤ 1 :=
      fun p hp ↦ ⟨(hvalid_S.1 p hp).1, (hvalid_S.1 p hp).2.1⟩
    refine ⟨pdOpenUnion_subset_Ico hbnd hθ, fun v hvF ↦ ?_⟩
    rcases exists_dyadicSlot_of_pos_int (hF_pos v hvF) with ⟨k, hk_low, hk_high⟩
    have hk_lt : k < m * S := by
      have hv_le_sup : v.natAbs ≤ A := Finset.le_sup hvF
      have hv_cast : (v : ℝ) ≤ (A : ℝ) := by
        have hz : v ≤ (v.natAbs : ℤ) := Int.le_natAbs
        have hz2 : (v.natAbs : ℤ) ≤ (A : ℤ) := by exact_mod_cast hv_le_sup
        exact_mod_cast le_trans hz hz2
      have hpow_lt : (2 : ℝ) ^ k < (2 : ℝ) ^ S := by
        have h1 : (2 : ℝ) ^ k < 2 * (v : ℝ) := by linarith
        have h2 : 2 * (A : ℝ) ≤ (2 : ℝ) ^ S := by
          have hber : (A : ℝ) + 1 ≤ (2 : ℝ) ^ A := by
            clear * -
            induction A with
            | zero => norm_num
            | succ r ihr =>
                push_cast; rw [pow_succ']
                linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ r from one_le_pow₀ (by norm_num)]
          have hS_eq : S = A + 1 := rfl
          rw [hS_eq, pow_succ]
          nlinarith [Nat.cast_nonneg (α := ℝ) A]
        linarith
      have hkS : k < S := by
        by_contra hge
        have : (2 : ℝ) ^ S ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (not_lt.mp hge)
        linarith
      calc
        k < S := hkS
        _ = 1 * S := (one_mul S).symm
        _ ≤ m * S := Nat.mul_le_mul_right S hm
    have hv_slot : v ∈ dyadicSlotFinset (↑F : Set ℤ) k :=
      (mem_dyadicSlotFinset_iff hT_pos k v).mpr ⟨Finset.mem_coe.mpr hvF, hk_low, hk_high⟩
    exact (hlen S).2.1 k hk_lt v hv_slot θ (pdOpenUnion_subset_pdUnion LS hθ)
  have hTarget_fin : volume Target ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono (fun _ h ↦ h.1 : Target ⊆ Set.Ico 0 1)) ?_)
    rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
  have hmin_nn : 0 ≤ (if S = 0 then (1 : ℝ) else sbMinLen m h₀ (S - 1)) := by
    have hS_ne : S ≠ 0 := Nat.succ_ne_zero A
    simp only [hS_ne, ↓reduceIte]
    dsimp [sbMinLen]; positivity
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hρ_pos : 0 < (1 - 1 / (q : ℝ)) ^ S := by
    apply pow_pos
    have : 1 / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq_ge2
    linarith
  have hvol_ge : ENNReal.ofReal ((1 - 1 / (q : ℝ)) ^ S) ≤ volume Target := by
    calc
      ENNReal.ofReal ((1 - 1 / (q : ℝ)) ^ S)
        ≤ ENNReal.ofReal (pdLen LS) := ENNReal.ofReal_le_ofReal (hlen S).2.2.1
      _ = volume (pdOpenUnion LS) := (volume_pdOpenUnion_eq hmin_nn hvalid_S).symm
      _ ≤ volume Target := measure_mono hopen_sub
  exact lt_of_lt_of_le hρ_pos ((ENNReal.ofReal_le_iff_le_toReal hTarget_fin).mp hvol_ge)

private lemma superblock_infinite_loneliness {T : Set ℤ} {s : ℤ → ℝ} {m q C : ℕ} {δ h₀ : ℝ}
    (hm : 1 ≤ m) (hq : 2 ≤ q) (hC : 1 ≤ C) (hδ : 0 < δ) (hh₀ : 0 < h₀)
    (hT_pos : ∀ v ∈ T, 0 < v)
    (hT_dyadic : ∀ j : ℤ,
      {v ∈ T | (2 : ℝ) ^ j < (v : ℝ) ∧ (v : ℝ) ≤ (2 : ℝ) ^ (j + 1)}.ncard ≤ C)
    (hSB : SuperblockBound m q C δ h₀) :
    ∃ θ ∈ Set.Ico (0 : ℝ) 1, ∀ v ∈ T, δ ≤ distInt ((v : ℝ) * θ + s v) := by
  rcases superblock_params_small hm hq hC hδ hh₀ hSB with ⟨h2δh, _⟩
  have hstruct := superblockSeq_structural (s := s) hm hδ hh₀ h2δh hT_pos
  have hlen := superblockSeq_len_ge (s := s) hm hq hC hδ hh₀ hT_pos hT_dyadic hSB
  let U : ℕ → Set ℝ := fun n ↦ pdUnion (superblockSeq T s m δ h₀ n)
  have hU0 : U 0 ⊆ Set.Icc (0 : ℝ) 1 := by
    intro t ht; simpa [U, superblockSeq, pdUnion] using ht
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hρ_pos : 0 < 1 - 1 / (q : ℝ) := by
    have : 1 / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq_ge2
    linarith
  have hUne : ∀ n : ℕ, (U n).Nonempty := by
    intro n
    by_contra hempty
    have hvol0 : volume (U n) = 0 := by
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, measure_empty]
    have hmin_nn : 0 ≤ (if n = 0 then (1 : ℝ) else sbMinLen m h₀ (n - 1)) := by
      split_ifs
      · norm_num
      · dsimp [sbMinLen]; positivity
    have hvalid_n := (hstruct n).1
    rw [volume_pdUnion_eq (fun p hp ↦ sub_nonneg.mp (le_trans hmin_nn (hvalid_n.1 p hp).2.2))
      hvalid_n.2] at hvol0
    have hle0 : pdLen (superblockSeq T s m δ h₀ n) ≤ 0 := ENNReal.ofReal_eq_zero.mp hvol0
    linarith [pow_pos hρ_pos n, (hlen n).2.2.1]
  rcases nonempty_iInter_closed_Icc hU0 (fun n ↦ (hstruct n).2.1)
      (fun _ ↦ isClosed_pdUnion _) hUne with ⟨θ₀, hθ₀⟩
  refine ⟨Int.fract θ₀, ⟨Int.fract_nonneg θ₀, Int.fract_lt_one θ₀⟩, fun v hvT ↦ ?_⟩
  rw [distInt_int_mul_fract_add]
  rcases exists_dyadicSlot_of_pos_int (hT_pos v hvT) with ⟨k, hk_low, hk_high⟩
  have hk_lt : k < m * (k + 1) := by
    calc
      k < k + 1 := Nat.lt_succ_self k
      _ = 1 * (k + 1) := (one_mul _).symm
      _ ≤ m * (k + 1) := Nat.mul_le_mul_right (k + 1) hm
  have hv_slot : v ∈ dyadicSlotFinset T k :=
    (mem_dyadicSlotFinset_iff hT_pos k v).mpr ⟨hvT, hk_low, hk_high⟩
  exact (hlen (k + 1)).2.1 k hk_lt v hv_slot θ₀ (Set.mem_iInter.mp hθ₀ (k + 1))


/-! ### Part III: Explicit `C ≥ 4`, `C ≥ 3`, and Asymptotic `2 e` Per-Dyadic-Block Theorems -/

private lemma one_sub_inv_pow_ge_exp_neg_one {q : ℕ} (hq : 2 ≤ q) :
    (Real.exp 1)⁻¹ ≤ (1 - 1 / (q : ℝ)) ^ (q - 1) := by
  set n : ℕ := q - 1
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hq_eq : (q : ℝ) = (n : ℝ) + 1 := by
    have h : q = n + 1 := by omega
    rw [h]; push_cast; ring
  have h1 : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (n : ℝ))]
  have h2 : (1 + 1 / (n : ℝ)) ^ n ≤ (Real.exp (1 / (n : ℝ))) ^ n :=
    pow_le_pow_left₀ (by positivity) h1 n
  rw [← Real.exp_nat_mul, mul_one_div_cancel hn_ne] at h2
  have hprod1 : ((1 + 1 / (n : ℝ)) * (1 - 1 / (q : ℝ))) = 1 := by
    rw [hq_eq]
    have hnp1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn_ne, hnp1]
    ring
  have hpow1 : (1 + 1 / (n : ℝ)) ^ n * (1 - 1 / (q : ℝ)) ^ n = 1 := by
    rw [← mul_pow, hprod1, one_pow]
  have hnn_rhs : 0 ≤ (1 - 1 / (q : ℝ)) ^ n := by
    apply pow_nonneg
    rw [hq_eq]
    have : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have hmul_exp : 1 ≤ Real.exp 1 * (1 - 1 / (q : ℝ)) ^ n := by
    calc
      (1 : ℝ) = (1 + 1 / (n : ℝ)) ^ n * (1 - 1 / (q : ℝ)) ^ n := hpow1.symm
      _ ≤ Real.exp 1 * (1 - 1 / (q : ℝ)) ^ n := mul_le_mul_of_nonneg_right h2 hnn_rhs
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hres : (Real.exp 1)⁻¹ ≤ (1 - 1 / (q : ℝ)) ^ n := by
    have h3 := mul_le_mul_of_nonneg_left hmul_exp (le_of_lt (inv_pos.mpr hexp_pos))
    rwa [mul_one, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hexp_pos), one_mul] at h3
  exact hres

private lemma exp_neg_one_ge_rat : (1000 / 2719 : ℝ) ≤ (Real.exp 1)⁻¹ := by
  have hexp_lt : Real.exp 1 < 2719 / 1000 :=
    lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num) hexp_pos]
  linarith

private lemma div_le_logb_two_of_pow_le {a b C : ℕ}
    (hb : 0 < b) (hC : 2 ≤ C) (hpow : 2 ^ a ≤ C ^ b) :
    (a : ℝ) / (b : ℝ) ≤ Real.logb 2 (C : ℝ) := by
  unfold Real.logb
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  have hpow_r : (2 : ℝ) ^ a ≤ (C : ℝ) ^ b := by exact_mod_cast hpow
  have hlog_le : Real.log ((2 : ℝ) ^ a) ≤ Real.log ((C : ℝ) ^ b) :=
    Real.log_le_log (by positivity) hpow_r
  rw [Real.log_pow, Real.log_pow] at hlog_le
  rw [div_le_div_iff₀ hb_r hlog2]
  nlinarith

private lemma logb_two_pos_of_ge_two {C : ℕ} (hC : 2 ≤ C) :
    0 < Real.logb 2 (C : ℝ) := by
  have h1 : (1 : ℝ) ≤ Real.logb 2 (C : ℝ) := by
    simpa using
      div_le_logb_two_of_pow_le (a := 1) (b := 1) (C := C) Nat.one_pos hC (by simpa using hC)
  linarith

private lemma superblockBound_mono_delta {m q C : ℕ} {δ δ' h₀ : ℝ}
    (hδ_le : δ ≤ δ') (hh₀ : 0 < h₀)
    (hSB : SuperblockBound m q C δ' h₀) :
    SuperblockBound m q C δ h₀ := by
  unfold SuperblockBound at hSB ⊢
  refine le_trans ?_ hSB
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h1 : (m : ℝ) * δ ≤ (m : ℝ) * δ' :=
    mul_le_mul_of_nonneg_left hδ_le (Nat.cast_nonneg m)
  have h2 : δ / (h₀ * (2 : ℝ) ^ (m * (q - 1))) ≤ δ' / (h₀ * (2 : ℝ) ^ (m * (q - 1))) :=
    div_le_div_of_nonneg_right hδ_le (by positivity)
  have hgeom_nn : 0 ≤ 2 * (1 - 1 / (2 : ℝ) ^ m) := by
    have : 1 / (2 : ℝ) ^ m ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
    linarith
  nlinarith

private lemma superblock_witness_C_ge_4 {C : ℕ} (hC : 4 ≤ C) :
    ∃ q : ℕ, ∃ h₀ : ℝ,
      2 ≤ q ∧ 0 < h₀ ∧
        SuperblockBound 6 q C (1 / (49 * (C : ℝ) * Real.logb 2 (C : ℝ))) h₀ := by
  set δ : ℝ := 1 / (49 * (C : ℝ) * Real.logb 2 (C : ℝ))
  have hC2 : 2 ≤ C := by omega
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  have hlog_pos : 0 < Real.logb 2 (C : ℝ) := logb_two_pos_of_ge_two hC2
  by_cases hle8 : C ≤ 8
  · have hcases : C = 4 ∨ C = 5 ∨ C = 6 ∨ C = 7 ∨ C = 8 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · refine ⟨3, 6 / 8192, by norm_num, by norm_num, ?_⟩
      have hlb : (4 : ℝ) / (2 : ℝ) ≤ Real.logb 2 ((4 : ℕ) : ℝ) :=
        div_le_logb_two_of_pow_le (a := 4) (b := 2) (C := 4) (by norm_num) (by norm_num) (by norm_num)
      have hδ_ub : δ ≤ 1 / (49 * 4 * (4 / 2)) := by
        dsimp [δ]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      exact superblockBound_mono_delta hδ_ub (by norm_num) (by unfold SuperblockBound; norm_num)
    · refine ⟨3, 1 / 1024, by norm_num, by norm_num, ?_⟩
      have hlb : (9 : ℝ) / (4 : ℝ) ≤ Real.logb 2 ((5 : ℕ) : ℝ) :=
        div_le_logb_two_of_pow_le (a := 9) (b := 4) (C := 5) (by norm_num) (by norm_num) (by norm_num)
      have hδ_ub : δ ≤ 1 / (49 * 5 * (9 / 4)) := by
        dsimp [δ]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      exact superblockBound_mono_delta hδ_ub (by norm_num) (by unfold SuperblockBound; norm_num)
    · refine ⟨3, 1 / 1024, by norm_num, by norm_num, ?_⟩
      have hlb : (5 : ℝ) / (2 : ℝ) ≤ Real.logb 2 ((6 : ℕ) : ℝ) :=
        div_le_logb_two_of_pow_le (a := 5) (b := 2) (C := 6) (by norm_num) (by norm_num) (by norm_num)
      have hδ_ub : δ ≤ 1 / (49 * 6 * (5 / 2)) := by
        dsimp [δ]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      exact superblockBound_mono_delta hδ_ub (by norm_num) (by unfold SuperblockBound; norm_num)
    · refine ⟨3, 1 / 512, by norm_num, by norm_num, ?_⟩
      have hlb : (11 : ℝ) / (4 : ℝ) ≤ Real.logb 2 ((7 : ℕ) : ℝ) :=
        div_le_logb_two_of_pow_le (a := 11) (b := 4) (C := 7) (by norm_num) (by norm_num) (by norm_num)
      have hδ_ub : δ ≤ 1 / (49 * 7 * (11 / 4)) := by
        dsimp [δ]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      exact superblockBound_mono_delta hδ_ub (by norm_num) (by unfold SuperblockBound; norm_num)
    · refine ⟨3, 1 / 512, by norm_num, by norm_num, ?_⟩
      have hlb : (6 : ℝ) / (2 : ℝ) ≤ Real.logb 2 ((8 : ℕ) : ℝ) :=
        div_le_logb_two_of_pow_le (a := 6) (b := 2) (C := 8) (by norm_num) (by norm_num) (by norm_num)
      have hδ_ub : δ ≤ 1 / (49 * 8 * (6 / 2)) := by
        dsimp [δ]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      exact superblockBound_mono_delta hδ_ub (by norm_num) (by unfold SuperblockBound; norm_num)
  · have hC9 : 9 ≤ C := by omega
    rcases exists_nat_dyadic_bucket hC2 with ⟨L, hL1, hlow_L, hhigh_L⟩
    have hL4 : 4 ≤ L := by
      by_contra hlt4
      have hle3 : L ≤ 3 := by omega
      have hpow8 : 2 ^ L ≤ 8 := by
        calc
          2 ^ L ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hle3
          _ = 8 := by norm_num
      omega
    have hlog_ge : ((L - 1 : ℕ) : ℝ) ≤ Real.logb 2 (C : ℝ) := by
      have h := div_le_logb_two_of_pow_le (a := L - 1) (b := 1) (C := C)
        Nat.one_pos hC2 (by simpa using le_of_lt hlow_L)
      simpa using h
    have hL1_pos : (0 : ℝ) < ((L - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L - 1)
    have hCδ_le : (C : ℝ) * δ ≤ 1 / (49 * ((L - 1 : ℕ) : ℝ)) := by
      dsimp [δ]
      have hC_ne : (C : ℝ) ≠ 0 := ne_of_gt hC_pos
      have heq : (C : ℝ) * (1 / (49 * (C : ℝ) * Real.logb 2 (C : ℝ))) =
          1 / (49 * Real.logb 2 (C : ℝ)) := by field_simp [hC_ne]
      rw [heq]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hC_ub : (C : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hhigh_L
    have hbucket_step : ∀ (q : ℕ) (h₀ : ℝ), 0 < h₀ →
        2 * (6 * (1 / (49 * ((L - 1 : ℕ) : ℝ))) +
          (63 / 32 : ℝ) * ((2 : ℝ) ^ L * h₀ +
            (1 / (49 * ((L - 1 : ℕ) : ℝ))) / (h₀ * (2 : ℝ) ^ (6 * (q - 1)))) +
          6 * (2 : ℝ) ^ L * (2 / (2 : ℝ) ^ (6 * q))) ≤
          (1 / (q : ℝ)) * (1 - 1 / (q : ℝ)) ^ (q - 1) →
        SuperblockBound 6 q C δ h₀ := by
      intro q h₀ hh₀ hbound
      unfold SuperblockBound
      refine le_trans ?_ hbound
      have h63 : 2 * (1 - 1 / (2 : ℝ) ^ 6) = (63 / 32 : ℝ) := by norm_num
      have hexpand :
          2 * (C : ℝ) *
            ((6 : ℕ) * δ +
              2 * (1 - 1 / (2 : ℝ) ^ 6) * (h₀ + δ / (h₀ * (2 : ℝ) ^ (6 * (q - 1)))) +
              (6 : ℕ) * (2 / (2 : ℝ) ^ (6 * q))) =
          2 * (6 * ((C : ℝ) * δ) +
            (63 / 32 : ℝ) * ((C : ℝ) * h₀ +
              ((C : ℝ) * δ) / (h₀ * (2 : ℝ) ^ (6 * (q - 1)))) +
            6 * (C : ℝ) * (2 / (2 : ℝ) ^ (6 * q))) := by
        rw [h63]; push_cast; ring
      rw [hexpand]
      have ht1 : (C : ℝ) * h₀ ≤ (2 : ℝ) ^ L * h₀ := mul_le_mul_of_nonneg_right hC_ub (le_of_lt hh₀)
      have ht2 : ((C : ℝ) * δ) / (h₀ * (2 : ℝ) ^ (6 * (q - 1))) ≤
          (1 / (49 * ((L - 1 : ℕ) : ℝ))) / (h₀ * (2 : ℝ) ^ (6 * (q - 1))) :=
        div_le_div_of_nonneg_right hCδ_le (by positivity)
      have ht3 : 6 * (C : ℝ) * (2 / (2 : ℝ) ^ (6 * q)) ≤
          6 * (2 : ℝ) ^ L * (2 / (2 : ℝ) ^ (6 * q)) := by
        have : 0 ≤ (2 / (2 : ℝ) ^ (6 * q)) := by positivity
        nlinarith
      linarith
    have hL_cases : L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 ∨ 9 ≤ L := by omega
    rcases hL_cases with rfl | rfl | rfl | rfl | rfl | hL9
    · exact ⟨3, 1 / 2048, by norm_num, by norm_num,
        hbucket_step 3 (1 / 2048) (by norm_num) (by norm_num)⟩
    · exact ⟨3, 1 / 2048, by norm_num, by norm_num,
        hbucket_step 3 (1 / 2048) (by norm_num) (by norm_num)⟩
    · exact ⟨3, 1 / 4096, by norm_num, by norm_num,
        hbucket_step 3 (1 / 4096) (by norm_num) (by norm_num)⟩
    · exact ⟨3, 1 / 8192, by norm_num, by norm_num,
        hbucket_step 3 (1 / 8192) (by norm_num) (by norm_num)⟩
    · exact ⟨4, 1 / 16384, by norm_num, by norm_num,
        hbucket_step 4 (1 / 16384) (by norm_num) (by norm_num)⟩
    · refine ⟨L, 1 / (2 : ℝ) ^ (2 * L), by omega, by positivity, ?_⟩
      apply hbucket_step L (1 / (2 : ℝ) ^ (2 * L)) (by positivity)
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
      have hrhs_ge : (1000 / 2719 : ℝ) / (L : ℝ) ≤
          (1 / (L : ℝ)) * (1 - 1 / (L : ℝ)) ^ (L - 1) := by
        have h1 : (1000 / 2719 : ℝ) ≤ (1 - 1 / (L : ℝ)) ^ (L - 1) :=
          le_trans exp_neg_one_ge_rat (one_sub_inv_pow_ge_exp_neg_one (by omega))
        rw [div_eq_mul_one_div, mul_comm]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      refine le_trans ?_ hrhs_ge
      rw [le_div_iff₀ hL_pos]
      have hLm1_cast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
      have hratio98 : (L : ℝ) / ((L - 1 : ℕ) : ℝ) ≤ 9 / 8 := by
        rw [div_le_div_iff₀ hL1_pos (by norm_num), hLm1_cast]
        have hL9_r : (9 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL9
        linarith
      have hterm1 : 12 * (1 / (49 * ((L - 1 : ℕ) : ℝ))) * (L : ℝ) ≤ 27 / 98 := by
        have heq : 12 * (1 / (49 * ((L - 1 : ℕ) : ℝ))) * (L : ℝ) =
            (12 / 49 : ℝ) * ((L : ℝ) / ((L - 1 : ℕ) : ℝ)) := by ring
        rw [heq]; linarith
      have hL_pow : (L : ℝ) * 512 ≤ 9 * (2 : ℝ) ^ L := by
        clear * - hL9
        induction L, hL9 using Nat.le_induction with
        | base => norm_num
        | succ k hk ih =>
            have hk_r : (9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            have hp_ge : (512 : ℝ) ≤ (2 : ℝ) ^ k := by
              calc
                (512 : ℝ) = (2 : ℝ) ^ 9 := by norm_num
                _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
            push_cast; rw [pow_succ]; linarith
      have hterm2 : 2 * (63 / 32 : ℝ) * ((2 : ℝ) ^ L * (1 / (2 : ℝ) ^ (2 * L))) * (L : ℝ) ≤
          9 / 128 := by
        have hp_eq : (2 : ℝ) ^ (2 * L) = (2 : ℝ) ^ L * (2 : ℝ) ^ L := by
          rw [two_mul, pow_add]
        have hp_ne : (2 : ℝ) ^ L ≠ 0 := by positivity
        have hsimp : (2 : ℝ) ^ L * (1 / (2 : ℝ) ^ (2 * L)) = 1 / (2 : ℝ) ^ L := by
          rw [hp_eq]; field_simp [hp_ne]
        rw [hsimp]
        have hlt4 : 2 * (63 / 32 : ℝ) * (1 / (2 : ℝ) ^ L) * (L : ℝ) ≤ 4 * (L : ℝ) / (2 : ℝ) ^ L := by
          have : (0 : ℝ) ≤ (L : ℝ) / (2 : ℝ) ^ L := by positivity
          have hrew : 2 * (63 / 32 : ℝ) * (1 / (2 : ℝ) ^ L) * (L : ℝ) =
              (63 / 16 : ℝ) * ((L : ℝ) / (2 : ℝ) ^ L) := by ring
          have hrew2 : 4 * (L : ℝ) / (2 : ℝ) ^ L = 4 * ((L : ℝ) / (2 : ℝ) ^ L) := by ring
          linarith
        have hdiv : 4 * (L : ℝ) / (2 : ℝ) ^ L ≤ 9 / 128 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        exact le_trans hlt4 hdiv
      have hpow36 : (2 : ℝ) ^ 36 ≤ (2 : ℝ) ^ (4 * L) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hterm3 :
          2 * (63 / 32 : ℝ) *
            ((1 / (49 * ((L - 1 : ℕ) : ℝ))) /
              ((1 / (2 : ℝ) ^ (2 * L)) * (2 : ℝ) ^ (6 * (L - 1)))) * (L : ℝ) ≤ 1 / 1000 := by
        have hexp : 6 * (L - 1) + 6 = 2 * L + 4 * L := by omega
        have hp1 : (1 / (2 : ℝ) ^ (2 * L)) * (2 : ℝ) ^ (6 * (L - 1)) =
            (2 : ℝ) ^ (4 * L) / 64 := by
          have h64 : (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
          have h2L : (2 : ℝ) ^ (2 * L) ≠ 0 := by positivity
          rw [h64]
          have hmul : (2 : ℝ) ^ (6 * (L - 1)) * (2 : ℝ) ^ 6 =
              (2 : ℝ) ^ (2 * L) * (2 : ℝ) ^ (4 * L) := by
            rw [← pow_add, ← pow_add, hexp]
          field_simp [h2L]
          linarith
        rw [hp1]
        have hp4L : (0 : ℝ) < (2 : ℝ) ^ (4 * L) := by positivity
        have hrew :
            2 * (63 / 32 : ℝ) *
              ((1 / (49 * ((L - 1 : ℕ) : ℝ))) / ((2 : ℝ) ^ (4 * L) / 64)) * (L : ℝ) =
            ((63 * 4 / 49 : ℝ) * ((L : ℝ) / ((L - 1 : ℕ) : ℝ))) / (2 : ℝ) ^ (4 * L) := by
          field_simp [ne_of_gt hL1_pos, ne_of_gt hp4L]; ring
        rw [hrew, div_le_div_iff₀ hp4L (by norm_num)]
        have hnum_ub : (63 * 4 / 49 : ℝ) * ((L : ℝ) / ((L - 1 : ℕ) : ℝ)) ≤ 6 := by linarith
        nlinarith [hpow36, show (6000 : ℝ) ≤ (2 : ℝ) ^ 36 by norm_num]
      have hterm4 :
          2 * 6 * (2 : ℝ) ^ L * (2 / (2 : ℝ) ^ (6 * L)) * (L : ℝ) ≤ 1 / 1000 := by
        have hL_le_pow : (L : ℝ) ≤ (2 : ℝ) ^ L := by
          have : (L : ℝ) * 512 ≤ 9 * (2 : ℝ) ^ L := hL_pow
          linarith [show (0 : ℝ) < (2 : ℝ) ^ L by positivity]
        have h1 : 2 * 6 * (2 : ℝ) ^ L * (2 / (2 : ℝ) ^ (6 * L)) * (L : ℝ) ≤
            24 * (2 : ℝ) ^ L * (2 : ℝ) ^ L / (2 : ℝ) ^ (6 * L) := by
          have : 0 ≤ 24 * (2 : ℝ) ^ L / (2 : ℝ) ^ (6 * L) := by positivity
          have hr1 : 2 * 6 * (2 : ℝ) ^ L * (2 / (2 : ℝ) ^ (6 * L)) * (L : ℝ) =
              (24 * (2 : ℝ) ^ L / (2 : ℝ) ^ (6 * L)) * (L : ℝ) := by ring
          have hr2 : 24 * (2 : ℝ) ^ L * (2 : ℝ) ^ L / (2 : ℝ) ^ (6 * L) =
              (24 * (2 : ℝ) ^ L / (2 : ℝ) ^ (6 * L)) * (2 : ℝ) ^ L := by ring
          rw [hr1, hr2]
          exact mul_le_mul_of_nonneg_left hL_le_pow this
        have hexp6 : (2 : ℝ) ^ (6 * L) = (2 : ℝ) ^ L * (2 : ℝ) ^ L * (2 : ℝ) ^ (4 * L) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have hpL_ne : (2 : ℝ) ^ L ≠ 0 := by positivity
        have h2 : 24 * (2 : ℝ) ^ L * (2 : ℝ) ^ L / (2 : ℝ) ^ (6 * L) =
            24 / (2 : ℝ) ^ (4 * L) := by
          rw [hexp6]; field_simp [hpL_ne]
        rw [h2] at h1
        refine le_trans h1 ?_
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [hpow36, show (24000 : ℝ) ≤ (2 : ℝ) ^ 36 by norm_num]
      linarith

/-- **Shifted Positive-Measure Per-Dyadic-Block Theorem for All `C ≥ 4` (`1 / (49 C log₂ C)`)**:
for every integer `C ≥ 4`, every finite set `F ⊂ ℤ_{>0}` of positive integers satisfying
`∀ j : ℤ, |F ∩ (2^j, 2^{j + 1}]| ≤ C`, and arbitrary real phase shifts `s : ℤ → ℝ`, the set of
lonely times on `[0, 1)` achieving `1 / (49 * C * log₂ C) ≤ distInt (v * θ + s v)` for all `v ∈ F`
has **strictly positive Lebesgue measure**, strictly improving the unshifted `1 / (64 * C * log₂ C)`
existence bound of M. Rosenfeld and A. Shen (`arXiv:2503.20529v1`, Mar 2025, Theorem 10, p. 13). -/
theorem per_dyadic_block_shifted_all_C_ge_4_measure
    {C : ℕ} {F : Finset ℤ} (s : ℤ → ℝ)
    (hC : 4 ≤ C)
    (hF_pos : ∀ v ∈ F, 0 < v)
    (hF_dyadic : ∀ j : ℤ,
      (F.filter (fun v : ℤ ↦ (2 : ℝ) ^ j < (v : ℝ) ∧ (v : ℝ) ≤ (2 : ℝ) ^ (j + 1))).card ≤ C) :
    0 < (volume {θ ∈ Set.Ico (0 : ℝ) 1 |
      ∀ v ∈ F,
        1 / (49 * (C : ℝ) * Real.logb 2 (C : ℝ)) ≤ distInt ((v : ℝ) * θ + s v)}).toReal := by
  rcases superblock_witness_C_ge_4 hC with ⟨q, h₀, hq, hh₀, hSB⟩
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  have hlog_pos : 0 < Real.logb 2 (C : ℝ) := logb_two_pos_of_ge_two (by omega)
  exact superblock_finset_measure_pos (by norm_num) hq (by omega) (by positivity) hh₀
    hF_pos hF_dyadic hSB

/-- **Shifted Infinite-Set Per-Dyadic-Block Theorem for All `C ≥ 4` (`1 / (49 C log₂ C)`)**:
for every integer `C ≥ 4`, every (finite or infinite) set `T ⊆ ℤ_{>0}` of positive integers
satisfying `∀ j : ℤ, |T ∩ (2^j, 2^{j + 1}]| ≤ C`, and arbitrary real phase shifts `s : ℤ → ℝ`,
there exists `θ ∈ [0, 1)` such that `1 / (49 * C * log₂ C) ≤ distInt (v * θ + s v)` for all `v ∈ T`,
strictly improving Theorem 10 (`1 / (64 * C * log₂ C)`) of M. Rosenfeld and A. Shen
(`arXiv:2503.20529v1`, Mar 2025, p. 13) by a factor of `64 / 49 ≈ 1.306×` while allowing arbitrary
real phase shifts. -/
theorem per_dyadic_block_shifted_all_C_ge_4_infinite
    {C : ℕ} {T : Set ℤ} (s : ℤ → ℝ)
    (hC : 4 ≤ C)
    (hT_pos : ∀ v ∈ T, 0 < v)
    (hT_dyadic : ∀ j : ℤ,
      {v ∈ T | (2 : ℝ) ^ j < (v : ℝ) ∧ (v : ℝ) ≤ (2 : ℝ) ^ (j + 1)}.ncard ≤ C) :
    ∃ θ ∈ Set.Ico (0 : ℝ) 1,
      ∀ v ∈ T,
        1 / (49 * (C : ℝ) * Real.logb 2 (C : ℝ)) ≤ distInt ((v : ℝ) * θ + s v) := by
  rcases superblock_witness_C_ge_4 hC with ⟨q, h₀, hq, hh₀, hSB⟩
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  have hlog_pos : 0 < Real.logb 2 (C : ℝ) := logb_two_pos_of_ge_two (by omega)
  exact superblock_infinite_loneliness (by norm_num) hq (by omega) (by positivity) hh₀
    hT_pos hT_dyadic hSB

private lemma superblock_witness_C_ge_3 {C : ℕ} (hC : 3 ≤ C) :
    ∃ q : ℕ, ∃ h₀ : ℝ,
      2 ≤ q ∧ 0 < h₀ ∧
        SuperblockBound 6 q C (1 / (61 * (C : ℝ) * Real.logb 2 (C : ℝ))) h₀ := by
  by_cases hC4 : 4 ≤ C
  · rcases superblock_witness_C_ge_4 hC4 with ⟨q, h₀, hq, hh₀, hSB⟩
    have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
    have hlog_pos : 0 < Real.logb 2 (C : ℝ) := logb_two_pos_of_ge_two (by omega)
    have hle : 1 / (61 * (C : ℝ) * Real.logb 2 (C : ℝ)) ≤
        1 / (49 * (C : ℝ) * Real.logb 2 (C : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    exact ⟨q, h₀, hq, hh₀, superblockBound_mono_delta hle hh₀ hSB⟩
  · have hC3 : C = 3 := by omega
    subst hC3
    refine ⟨3, 1 / 1024, by norm_num, by norm_num, ?_⟩
    have hlb : (11 : ℝ) / (7 : ℝ) ≤ Real.logb 2 ((3 : ℕ) : ℝ) :=
      div_le_logb_two_of_pow_le (a := 11) (b := 7) (C := 3) (by norm_num) (by norm_num) (by norm_num)
    have hδ_ub : 1 / (61 * ((3 : ℕ) : ℝ) * Real.logb 2 ((3 : ℕ) : ℝ)) ≤
        1 / (61 * 3 * (11 / 7)) :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    exact superblockBound_mono_delta hδ_ub (by norm_num) (by unfold SuperblockBound; norm_num)

/-- **Shifted Positive-Measure Per-Dyadic-Block Theorem for All `C ≥ 3` (`1 / (61 C log₂ C)`)**:
for every integer `C ≥ 3`, every finite set `F ⊂ ℤ_{>0}` of positive integers satisfying
`∀ j : ℤ, |F ∩ (2^j, 2^{j + 1}]| ≤ C`, and arbitrary real phase shifts `s : ℤ → ℝ`, the set of
lonely times on `[0, 1)` achieving `1 / (61 * C * log₂ C) ≤ distInt (v * θ + s v)` for all `v ∈ F`
has **strictly positive Lebesgue measure**, strictly improving `1 / (64 * C * log₂ C)` in
Theorem 10 of M. Rosenfeld and A. Shen (`arXiv:2503.20529v1`, Mar 2025, p. 13) for all `C ≥ 3`. -/
theorem per_dyadic_block_shifted_all_C_ge_3_measure
    {C : ℕ} {F : Finset ℤ} (s : ℤ → ℝ)
    (hC : 3 ≤ C)
    (hF_pos : ∀ v ∈ F, 0 < v)
    (hF_dyadic : ∀ j : ℤ,
      (F.filter (fun v : ℤ ↦ (2 : ℝ) ^ j < (v : ℝ) ∧ (v : ℝ) ≤ (2 : ℝ) ^ (j + 1))).card ≤ C) :
    0 < (volume {θ ∈ Set.Ico (0 : ℝ) 1 |
      ∀ v ∈ F,
        1 / (61 * (C : ℝ) * Real.logb 2 (C : ℝ)) ≤ distInt ((v : ℝ) * θ + s v)}).toReal := by
  rcases superblock_witness_C_ge_3 hC with ⟨q, h₀, hq, hh₀, hSB⟩
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  have hlog_pos : 0 < Real.logb 2 (C : ℝ) := logb_two_pos_of_ge_two (by omega)
  exact superblock_finset_measure_pos (by norm_num) hq (by omega) (by positivity) hh₀
    hF_pos hF_dyadic hSB

/-- **Shifted Infinite-Set Per-Dyadic-Block Theorem for All `C ≥ 3` (`1 / (61 C log₂ C)`)**:
for every integer `C ≥ 3`, every (finite or infinite) set `T ⊆ ℤ_{>0}` of positive integers
satisfying `∀ j : ℤ, |T ∩ (2^j, 2^{j + 1}]| ≤ C`, and arbitrary real phase shifts `s : ℤ → ℝ`,
there exists `θ ∈ [0, 1)` such that `1 / (61 * C * log₂ C) ≤ distInt (v * θ + s v)` for all `v ∈ T`,
strictly improving `1 / (64 * C * log₂ C)` in Theorem 10 of M. Rosenfeld and A. Shen
(`arXiv:2503.20529v1`, Mar 2025, p. 13) across all `C ≥ 3`. -/
theorem per_dyadic_block_shifted_all_C_ge_3_infinite
    {C : ℕ} {T : Set ℤ} (s : ℤ → ℝ)
    (hC : 3 ≤ C)
    (hT_pos : ∀ v ∈ T, 0 < v)
    (hT_dyadic : ∀ j : ℤ,
      {v ∈ T | (2 : ℝ) ^ j < (v : ℝ) ∧ (v : ℝ) ≤ (2 : ℝ) ^ (j + 1)}.ncard ≤ C) :
    ∃ θ ∈ Set.Ico (0 : ℝ) 1,
      ∀ v ∈ T,
        1 / (61 * (C : ℝ) * Real.logb 2 (C : ℝ)) ≤ distInt ((v : ℝ) * θ + s v) := by
  rcases superblock_witness_C_ge_3 hC with ⟨q, h₀, hq, hh₀, hSB⟩
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  have hlog_pos : 0 < Real.logb 2 (C : ℝ) := logb_two_pos_of_ge_two (by omega)
  exact superblock_infinite_loneliness (by norm_num) hq (by omega) (by positivity) hh₀
    hT_pos hT_dyadic hSB

private lemma nat_sq_le_two_pow_pred : ∀ {d : ℕ}, 7 ≤ d → d * d ≤ 2 ^ (d - 1) := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [hsub, pow_succ]
      have hlin : (k + 1) * (k + 1) ≤ 2 * (k * k) := by nlinarith
      omega

private lemma superblockBound_asymptotic_2e_arith
    {c ε δ h₀ : ℝ} {C L d q : ℕ}
    (hc_gt4 : 4 < c) (hε_pos : 0 < ε)
    (hL1 : 1 ≤ L) (hd7 : 7 ≤ d)
    (hq_eq : q = L + 6 * d)
    (hh₀_eq : h₀ = 1 / (2 : ℝ) ^ (L + 2 * d))
    (hh₀_pos : 0 < h₀)
    (hC_ub : (C : ℝ) ≤ (2 : ℝ) ^ L)
    (hhigh_L : L ≤ 2 ^ d)
    (hdd_le_Lm1 : d * d ≤ L - 1)
    (hCδ_le : (C : ℝ) * δ ≤ 1 / (c * ((L - 1 : ℕ) : ℝ)))
    (h1_div_d : 1 / (d : ℝ) < ε / 24) :
    2 * ((C : ℝ) * δ) * (q : ℝ) +
      2 * (C : ℝ) * h₀ * (q : ℝ) +
      2 * ((C : ℝ) * δ) / (h₀ * (2 : ℝ) ^ (q - 1)) * (q : ℝ) +
      4 * (C : ℝ) / (2 : ℝ) ^ q * (q : ℝ) ≤ 2 / c + ε := by
  have hL2 : 2 ≤ L := by
    have h1 : 1 ≤ d * d := Nat.mul_pos (by omega) (by omega)
    omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hLm1_pos : (0 : ℝ) < ((L - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L - 1)
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hLm1_cast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
    rw [Nat.cast_sub hL1, Nat.cast_one]
  have hdd_le_r : (d : ℝ) * (d : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast hdd_le_Lm1
  have hq_cast : (q : ℝ) = (L : ℝ) + 6 * (d : ℝ) := by rw [hq_eq]; push_cast; ring
  have hq_le_pow : (q : ℝ) ≤ 2 * (2 : ℝ) ^ d := by
    have hL_le_d : (L : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast hhigh_L
    have h7r : (7 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd7
    have h6d_le_L : 6 * (d : ℝ) ≤ (L : ℝ) := by nlinarith
    linarith
  have hd_le_pow : (d : ℝ) ≤ (2 : ℝ) ^ d := by
    have hber : (d : ℝ) + 1 ≤ (2 : ℝ) ^ d := by
      clear * -
      induction d with
      | zero => norm_num
      | succ k ih =>
          push_cast; rw [pow_succ']
          linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ k from one_le_pow₀ (by norm_num)]
    linarith
  have hterm1 : 2 * ((C : ℝ) * δ) * (q : ℝ) ≤ 2 / c + (7 / 24 : ℝ) * ε := by
    have h1 : 2 * ((C : ℝ) * δ) * (q : ℝ) ≤ 2 * (1 / (c * ((L - 1 : ℕ) : ℝ))) * (q : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCδ_le (by norm_num)) hq_nn
    have hsplit : 2 * (1 / (c * ((L - 1 : ℕ) : ℝ))) * (q : ℝ) =
        2 / c + (2 / c) * ((6 * (d : ℝ) + 1) / ((L - 1 : ℕ) : ℝ)) := by
      rw [hq_cast]
      have hrew : (L : ℝ) + 6 * (d : ℝ) = ((L - 1 : ℕ) : ℝ) + (6 * (d : ℝ) + 1) := by
        rw [hLm1_cast]; ring
      rw [hrew]
      field_simp [ne_of_gt hLm1_pos, show c ≠ 0 by linarith]
    rw [hsplit] at h1
    have h2c_le1 : 2 / c ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hfrac : (6 * (d : ℝ) + 1) / ((L - 1 : ℕ) : ℝ) ≤ 7 / (d : ℝ) := by
      rw [div_le_div_iff₀ hLm1_pos hd_pos]
      have h7 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
      nlinarith
    have hprod : (2 / c) * ((6 * (d : ℝ) + 1) / ((L - 1 : ℕ) : ℝ)) ≤ 7 * (1 / (d : ℝ)) := by
      have hmul : (2 / c) * ((6 * (d : ℝ) + 1) / ((L - 1 : ℕ) : ℝ)) ≤ 1 * (7 / (d : ℝ)) :=
        mul_le_mul h2c_le1 hfrac (by positivity) (by norm_num)
      have hrew7 : 1 * (7 / (d : ℝ)) = 7 * (1 / (d : ℝ)) := by ring
      linarith
    linarith
  have hterm2 : 2 * (C : ℝ) * h₀ * (q : ℝ) ≤ (4 / 24 : ℝ) * ε := by
    have h1 : 2 * (C : ℝ) * h₀ * (q : ℝ) ≤ 2 * (2 : ℝ) ^ L * h₀ * (2 * (2 : ℝ) ^ d) := by
      have ha : 2 * (C : ℝ) * h₀ ≤ 2 * (2 : ℝ) ^ L * h₀ := by nlinarith [le_of_lt hh₀_pos]
      exact mul_le_mul ha hq_le_pow hq_nn (by positivity)
    have hsimp : 2 * (2 : ℝ) ^ L * h₀ * (2 * (2 : ℝ) ^ d) = 4 / (2 : ℝ) ^ d := by
      rw [hh₀_eq]
      have hexp : L + 2 * d = L + d + d := by omega
      rw [hexp, pow_add, pow_add]
      have hpL : (2 : ℝ) ^ L ≠ 0 := by positivity
      have hpd : (2 : ℝ) ^ d ≠ 0 := by positivity
      field_simp [hpL, hpd]
      ring
    rw [hsimp] at h1
    have h2 : 4 / (2 : ℝ) ^ d ≤ 4 * (1 / (d : ℝ)) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) hd_pos hd_le_pow
    linarith
  have hterm3 : 2 * ((C : ℝ) * δ) / (h₀ * (2 : ℝ) ^ (q - 1)) * (q : ℝ) ≤ (4 / 24 : ℝ) * ε := by
    have h2Cδ_le1 : 2 * ((C : ℝ) * δ) ≤ 1 := by
      have : 1 / (c * ((L - 1 : ℕ) : ℝ)) ≤ 1 / 4 := by
        apply one_div_le_one_div_of_le (by norm_num)
        have : (1 : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ L - 1)
        nlinarith
      linarith
    have hden_pos : 0 < h₀ * (2 : ℝ) ^ (q - 1) := mul_pos hh₀_pos (by positivity)
    have h1 : 2 * ((C : ℝ) * δ) / (h₀ * (2 : ℝ) ^ (q - 1)) * (q : ℝ) ≤
        1 / (h₀ * (2 : ℝ) ^ (q - 1)) * (2 * (2 : ℝ) ^ d) := by
      have ha : 2 * ((C : ℝ) * δ) / (h₀ * (2 : ℝ) ^ (q - 1)) ≤ 1 / (h₀ * (2 : ℝ) ^ (q - 1)) :=
        div_le_div_of_nonneg_right h2Cδ_le1 (le_of_lt hden_pos)
      exact mul_le_mul ha hq_le_pow hq_nn (le_of_lt (one_div_pos.mpr hden_pos))
    have hsimp : 1 / (h₀ * (2 : ℝ) ^ (q - 1)) * (2 * (2 : ℝ) ^ d) = 4 / (2 : ℝ) ^ (3 * d) := by
      have hqm1 : L + 2 * d + d + 3 * d = (q - 1) + 1 := by omega
      have hpow_eq : (2 : ℝ) ^ (q - 1) =
          (2 : ℝ) ^ (L + 2 * d) * (2 : ℝ) ^ d * (2 : ℝ) ^ (3 * d) / 2 := by
        have hp : (2 : ℝ) ^ (L + 2 * d) * (2 : ℝ) ^ d * (2 : ℝ) ^ (3 * d) =
            (2 : ℝ) ^ (q - 1) * 2 := by
          rw [← pow_add, ← pow_add, hqm1, pow_succ]
        linarith
      rw [hh₀_eq, hpow_eq]
      have hp1 : (2 : ℝ) ^ (L + 2 * d) ≠ 0 := by positivity
      have hpd : (2 : ℝ) ^ d ≠ 0 := by positivity
      have hp3 : (2 : ℝ) ^ (3 * d) ≠ 0 := by positivity
      field_simp [hp1, hpd, hp3]
      ring
    rw [hsimp] at h1
    have hpow3d : (d : ℝ) ≤ (2 : ℝ) ^ (3 * d) :=
      le_trans hd_le_pow (pow_le_pow_right₀ (by norm_num) (by omega))
    have h2 : 4 / (2 : ℝ) ^ (3 * d) ≤ 4 * (1 / (d : ℝ)) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) hd_pos hpow3d
    linarith
  have hterm4 : 4 * (C : ℝ) / (2 : ℝ) ^ q * (q : ℝ) ≤ (8 / 24 : ℝ) * ε := by
    have h1 : 4 * (C : ℝ) / (2 : ℝ) ^ q * (q : ℝ) ≤
        4 * (2 : ℝ) ^ L / (2 : ℝ) ^ q * (2 * (2 : ℝ) ^ d) := by
      have ha : 4 * (C : ℝ) / (2 : ℝ) ^ q ≤ 4 * (2 : ℝ) ^ L / (2 : ℝ) ^ q :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      exact mul_le_mul ha hq_le_pow hq_nn (by positivity)
    have hsimp : 4 * (2 : ℝ) ^ L / (2 : ℝ) ^ q * (2 * (2 : ℝ) ^ d) = 8 / (2 : ℝ) ^ (5 * d) := by
      have hq_exp : q = L + d + 5 * d := by omega
      rw [hq_exp, pow_add, pow_add]
      have hpL : (2 : ℝ) ^ L ≠ 0 := by positivity
      have hpd : (2 : ℝ) ^ d ≠ 0 := by positivity
      have hp5 : (2 : ℝ) ^ (5 * d) ≠ 0 := by positivity
      field_simp [hpL, hpd, hp5]
      ring
    rw [hsimp] at h1
    have hpow5d : (d : ℝ) ≤ (2 : ℝ) ^ (5 * d) :=
      le_trans hd_le_pow (pow_le_pow_right₀ (by norm_num) (by omega))
    have h2 : 8 / (2 : ℝ) ^ (5 * d) ≤ 8 * (1 / (d : ℝ)) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) hd_pos hpow5d
    linarith
  linarith

private lemma superblockBound_asymptotic_2e_step
    {c ε : ℝ} {C L d : ℕ}
    (hc_gt4 : 4 < c) (hε_pos : 0 < ε) (hε_id : 2 / c + ε = (Real.exp 1)⁻¹)
    (hC2 : 2 ≤ C) (hL1 : 1 ≤ L) (hd7 : 7 ≤ d)
    (hlow_C : 2 ^ (L - 1) < C) (hhigh_C : C ≤ 2 ^ L)
    (hhigh_L : L ≤ 2 ^ d) (hdd_le_Lm1 : d * d ≤ L - 1)
    (h1_div_d : 1 / (d : ℝ) < ε / 24) :
    ∃ q : ℕ, ∃ h₀ : ℝ,
      2 ≤ q ∧ 0 < h₀ ∧
        SuperblockBound 1 q C (1 / (c * (C : ℝ) * Real.logb 2 (C : ℝ))) h₀ := by
  obtain ⟨q, hq_eq⟩ : ∃ q : ℕ, q = L + 6 * d := ⟨L + 6 * d, rfl⟩
  obtain ⟨h₀, hh₀_eq⟩ : ∃ h₀ : ℝ, h₀ = 1 / (2 : ℝ) ^ (L + 2 * d) :=
    ⟨1 / (2 : ℝ) ^ (L + 2 * d), rfl⟩
  obtain ⟨δ, hδ_eq⟩ : ∃ δ : ℝ, δ = 1 / (c * (C : ℝ) * Real.logb 2 (C : ℝ)) :=
    ⟨1 / (c * (C : ℝ) * Real.logb 2 (C : ℝ)), rfl⟩
  have hq2 : 2 ≤ q := by omega
  have hh₀_pos : 0 < h₀ := by rw [hh₀_eq]; positivity
  refine ⟨q, h₀, hq2, hh₀_pos, ?_⟩
  rw [← hδ_eq]
  unfold SuperblockBound
  have h1_half : 2 * (1 - 1 / (2 : ℝ) ^ 1) = (1 : ℝ) := by norm_num
  rw [h1_half, one_mul]
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  have hlog_ge : ((L - 1 : ℕ) : ℝ) ≤ Real.logb 2 (C : ℝ) := by
    have h := div_le_logb_two_of_pow_le (a := L - 1) (b := 1) (C := C)
      Nat.one_pos hC2 (by simpa using le_of_lt hlow_C)
    simpa using h
  have hL2 : 2 ≤ L := by
    have h1 : 1 ≤ d * d := Nat.mul_pos (by omega) (by omega)
    omega
  have hLm1_pos : (0 : ℝ) < ((L - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L - 1)
  have hCδ_le : (C : ℝ) * δ ≤ 1 / (c * ((L - 1 : ℕ) : ℝ)) := by
    rw [hδ_eq]
    have hC_ne : (C : ℝ) ≠ 0 := ne_of_gt hC_pos
    have heq : (C : ℝ) * (1 / (c * (C : ℝ) * Real.logb 2 (C : ℝ))) =
        1 / (c * Real.logb 2 (C : ℝ)) := by field_simp [hC_ne]
    rw [heq]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hlog_ge (by linarith))
  have hC_ub : (C : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hhigh_C
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hrhs_ge : (2 / c + ε) / (q : ℝ) ≤ (1 / (q : ℝ)) * (1 - 1 / (q : ℝ)) ^ (q - 1) := by
    rw [hε_id, div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left (one_sub_inv_pow_ge_exp_neg_one hq2) (by positivity)
  refine le_trans ?_ hrhs_ge
  rw [le_div_iff₀ hq_pos]
  have hexpand :
      2 * (C : ℝ) *
        (((1 : ℕ) : ℝ) * δ + (h₀ + δ / (h₀ * (2 : ℝ) ^ (1 * (q - 1)))) +
          ((1 : ℕ) : ℝ) * (2 / (2 : ℝ) ^ (1 * q))) * (q : ℝ) =
      2 * ((C : ℝ) * δ) * (q : ℝ) +
        2 * (C : ℝ) * h₀ * (q : ℝ) +
        2 * ((C : ℝ) * δ) / (h₀ * (2 : ℝ) ^ (q - 1)) * (q : ℝ) +
        4 * (C : ℝ) / (2 : ℝ) ^ q * (q : ℝ) := by
    push_cast; ring
  rw [hexpand]
  exact superblockBound_asymptotic_2e_arith hc_gt4 hε_pos hL1 hd7 hq_eq hh₀_eq hh₀_pos
    hC_ub hhigh_L hdd_le_Lm1 hCδ_le h1_div_d

private lemma superblock_witness_asymptotic_2e {c : ℝ} (hc : 2 * Real.exp 1 < c) :
    ∃ C₀ : ℕ, 2 ≤ C₀ ∧ ∀ C : ℕ, C₀ ≤ C →
      ∃ q : ℕ, ∃ h₀ : ℝ,
        2 ≤ q ∧ 0 < h₀ ∧
          SuperblockBound 1 q C (1 / (c * (C : ℝ) * Real.logb 2 (C : ℝ))) h₀ := by
  have hexp_gt2 : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    have hlt : (2 : ℝ) < Real.exp 1 := by
      have h2 := Real.add_one_le_exp (1 / 2 : ℝ)
      have hsq : (3 / 2 : ℝ) ^ 2 ≤ (Real.exp (1 / 2)) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 2
      rw [← Real.exp_nat_mul] at hsq
      have : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [this] at hsq
      linarith
    exact hlt
  have hc_gt4 : (4 : ℝ) < c := by linarith
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  set ε : ℝ := (c - 2 * Real.exp 1) / (c * Real.exp 1)
  have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
  have hε_id : 2 / c + ε = (Real.exp 1)⁻¹ := by
    dsimp [ε]
    rw [inv_eq_one_div]
    field_simp [ne_of_gt hexp_pos, show c ≠ 0 by linarith]
    ring
  obtain ⟨d₀, hd₀_7, hd₀_ceil⟩ :
      ∃ d₀ : ℕ, 7 ≤ d₀ ∧ ⌈24 / ε⌉.toNat + 2 ≤ d₀ :=
    ⟨max 7 (⌈24 / ε⌉.toNat + 2), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨P₀, hP₀_eq⟩ : ∃ P₀ : ℕ, P₀ = 2 ^ d₀ := ⟨2 ^ d₀, rfl⟩
  obtain ⟨C₀, hC₀_eq⟩ : ∃ C₀ : ℕ, C₀ = 2 ^ P₀ + 1 := ⟨2 ^ P₀ + 1, rfl⟩
  have hC₀2 : 2 ≤ C₀ := by
    have h1 : 1 ≤ 2 ^ P₀ := Nat.one_le_two_pow
    omega
  refine ⟨C₀, hC₀2, ?_⟩
  intro C hC
  have hC2 : 2 ≤ C := le_trans hC₀2 hC
  rcases exists_nat_dyadic_bucket hC2 with ⟨L, hL1, hlow_C, hhigh_C⟩
  have hL_gt_P₀ : P₀ < L := by
    by_contra hle
    have hpow_le : 2 ^ L ≤ 2 ^ P₀ :=
      Nat.pow_le_pow_right (by norm_num) (not_lt.mp hle)
    omega
  have hL_gt_pow : 2 ^ d₀ < L := by rwa [← hP₀_eq]
  clear C₀ hC₀_eq hC₀2 P₀ hP₀_eq hC hL_gt_P₀
  have hL2 : 2 ≤ L := by
    have : 1 ≤ 2 ^ d₀ := Nat.one_le_two_pow
    omega
  rcases exists_nat_dyadic_bucket hL2 with ⟨d, hd1, hlow_L, hhigh_L⟩
  have hd_gt : d₀ < d := by
    by_contra hle
    have hpow_le : 2 ^ d ≤ 2 ^ d₀ :=
      Nat.pow_le_pow_right (by norm_num) (not_lt.mp hle)
    omega
  have hd7 : 7 ≤ d := le_trans hd₀_7 (le_of_lt hd_gt)
  have hd_eps : 24 / ε < (d : ℝ) := by
    have hgt_nat : ⌈24 / ε⌉.toNat + 2 < d := lt_of_le_of_lt hd₀_ceil hd_gt
    have hnn : 0 ≤ 24 / ε := by positivity
    have hc_cl := Int.le_ceil (24 / ε)
    have hcast : ((⌈24 / ε⌉.toNat : ℕ) : ℝ) = (⌈24 / ε⌉ : ℝ) := by
      have hz : ((⌈24 / ε⌉.toNat : ℕ) : ℤ) = ⌈24 / ε⌉ :=
        Int.toNat_of_nonneg (le_trans (by norm_num) (Int.ceil_mono hnn))
      exact_mod_cast hz
    have hd_cast : ((⌈24 / ε⌉.toNat : ℕ) : ℝ) + 2 < (d : ℝ) := by exact_mod_cast hgt_nat
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h1_div_d : 1 / (d : ℝ) < ε / 24 := by
    rw [div_lt_div_iff₀ hd_pos (by norm_num)]
    have h := (div_lt_iff₀ hε_pos).mp hd_eps
    linarith
  have hdd_lt_L : d * d < L := lt_of_le_of_lt (nat_sq_le_two_pow_pred hd7) hlow_L
  have hdd_le_Lm1 : d * d ≤ L - 1 := by omega
  exact superblockBound_asymptotic_2e_step hc_gt4 hε_pos hε_id hC2 hL1 hd7
    hlow_C hhigh_C hhigh_L hdd_le_Lm1 h1_div_d

/-- **Asymptotic `2 e` Shifted Positive-Measure Per-Dyadic-Block Theorem (`F ⊂ ℤ_{>0}`)**:
for every real `c > 2 e` (`2 e ≈ 5.4366`), there exists `C₀ : ℕ` (`C₀ ≥ 2`) such that for all
`C ≥ C₀`, every finite set `F ⊂ ℤ_{>0}` of positive integers satisfying
`∀ j : ℤ, |F ∩ (2^j, 2^{j + 1}]| ≤ C`, and arbitrary real phase shifts `s : ℤ → ℝ`, the set of
lonely times on `[0, 1)` achieving `1 / (c * C * log₂ C) ≤ distInt (v * θ + s v)` for all `v ∈ F`
has **strictly positive Lebesgue measure**, strictly improving the unshifted `3 e ≈ 8.1548`
asymptotic threshold of M. Rosenfeld and A. Shen (`arXiv:2503.20529v1`, Mar 2025, Theorem 9, p. 12;
M. Rosenfeld, `arXiv:2509.14111v2`, Oct 2025, Section 8, Theorem 9). -/
theorem per_dyadic_block_shifted_asymptotic_2e_measure
    {c : ℝ} (hc : 2 * Real.exp 1 < c) :
    ∃ C₀ : ℕ, 2 ≤ C₀ ∧ ∀ C : ℕ, C₀ ≤ C →
      ∀ (F : Finset ℤ) (s : ℤ → ℝ),
        (∀ v ∈ F, 0 < v) →
        (∀ j : ℤ,
          (F.filter (fun v : ℤ ↦ (2 : ℝ) ^ j < (v : ℝ) ∧ (v : ℝ) ≤ (2 : ℝ) ^ (j + 1))).card ≤ C) →
        0 < (volume {θ ∈ Set.Ico (0 : ℝ) 1 |
          ∀ v ∈ F,
            1 / (c * (C : ℝ) * Real.logb 2 (C : ℝ)) ≤ distInt ((v : ℝ) * θ + s v)}).toReal := by
  rcases superblock_witness_asymptotic_2e hc with ⟨C₀, hC₀2, hwit⟩
  refine ⟨C₀, hC₀2, fun C hC F s hF_pos hF_dyadic ↦ ?_⟩
  rcases hwit C hC with ⟨q, h₀, hq, hh₀, hSB⟩
  have hC2 : 2 ≤ C := le_trans hC₀2 hC
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  have hlog_pos : 0 < Real.logb 2 (C : ℝ) := logb_two_pos_of_ge_two hC2
  have hc_pos : 0 < c := lt_trans (mul_pos (by norm_num) (Real.exp_pos 1)) hc
  exact superblock_finset_measure_pos (by norm_num) hq (by omega) (by positivity) hh₀
    hF_pos hF_dyadic hSB

/-- **Asymptotic `2 e` Shifted Infinite-Set Per-Dyadic-Block Theorem (`T ⊆ ℤ_{>0}`)**:
for every real `c > 2 e` (`2 e ≈ 5.4366`), there exists `C₀ : ℕ` (`C₀ ≥ 2`) such that for all
`C ≥ C₀`, every (finite or infinite) set `T ⊆ ℤ_{>0}` of positive integers satisfying
`∀ j : ℤ, |T ∩ (2^j, 2^{j + 1}]| ≤ C`, and arbitrary real phase shifts `s : ℤ → ℝ`, there exists
`θ ∈ [0, 1)` such that `1 / (c * C * log₂ C) ≤ distInt (v * θ + s v)` for all `v ∈ T`, strictly
improving the unshifted `3 e ≈ 8.1548` asymptotic constant of M. Rosenfeld and A. Shen
(`arXiv:2503.20529v1`, Mar 2025, Theorem 9, p. 12) by a factor of `3 / 2` while allowing arbitrary
real phase shifts. -/
theorem per_dyadic_block_shifted_asymptotic_2e_infinite
    {c : ℝ} (hc : 2 * Real.exp 1 < c) :
    ∃ C₀ : ℕ, 2 ≤ C₀ ∧ ∀ C : ℕ, C₀ ≤ C →
      ∀ (T : Set ℤ) (s : ℤ → ℝ),
        (∀ v ∈ T, 0 < v) →
        (∀ j : ℤ,
          {v ∈ T | (2 : ℝ) ^ j < (v : ℝ) ∧ (v : ℝ) ≤ (2 : ℝ) ^ (j + 1)}.ncard ≤ C) →
        ∃ θ ∈ Set.Ico (0 : ℝ) 1,
          ∀ v ∈ T,
            1 / (c * (C : ℝ) * Real.logb 2 (C : ℝ)) ≤ distInt ((v : ℝ) * θ + s v) := by
  rcases superblock_witness_asymptotic_2e hc with ⟨C₀, hC₀2, hwit⟩
  refine ⟨C₀, hC₀2, fun C hC T s hT_pos hT_dyadic ↦ ?_⟩
  rcases hwit C hC with ⟨q, h₀, hq, hh₀, hSB⟩
  have hC2 : 2 ≤ C := le_trans hC₀2 hC
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  have hlog_pos : 0 < Real.logb 2 (C : ℝ) := logb_two_pos_of_ge_two hC2
  have hc_pos : 0 < c := lt_trans (mul_pos (by norm_num) (Real.exp_pos 1)) hc
  exact superblock_infinite_loneliness (by norm_num) hq (by omega) (by positivity) hh₀
    hT_pos hT_dyadic hSB

end TruthMines.LonelyRunnerShiftedLacunary
