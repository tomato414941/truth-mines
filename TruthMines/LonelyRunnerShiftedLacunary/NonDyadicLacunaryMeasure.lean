import Mathlib.Analysis.SpecialFunctions.Log.Base
import TruthMines.LonelyRunnerShiftedLacunary.TwoStepPhaseSeparation

set_option autoImplicit false

/-!
# Non-Dyadic Pruned-Component Lacunary Good-Times Measure and Asymptotic `2 e` Shifted Bounded-Dyadic-Multiplicity Bounds

Machine-checked non-dyadic sharpening of Proposition 21.2 and Corollary 21.3(a) of Yi–Gill–Kim–Bu
(`arXiv:2610.40694v3`, Dec 2026), together with asymptotic `1 / ((2 e + ε) D log₂ D)` shifted
bounded-dyadic-multiplicity lower bounds strictly surpassing the `1 / ((3 e + o(1)) D log₂ D)`
asymptotic constant of Rosenfeld–Shen (`arXiv:2503.20529v1`, Section 8, Theorem 9), Dubickas
(`Combin. Probab. Comput. 17 (2008), 339–345`), and Peres–Schlag
(`Bull. London Math. Soc. 42 (2010), 295–300, Theorem 3.1`):

1. **Non-Dyadic Sharpening of `(r, G)`-Lacunary Good-Times Measure
   (`non_dyadic_lacunary_good_times_measure_ge`, `non_dyadic_lacunary_shifted_loneliness_infinite`)**:
   By pruning exact closed connected interval components of length `< h / v_i` rather than rounding
   to a base-`2` dyadic grid, the hypothesis
   `2 (δ + h) (1 + 2 / (G h)) ≤ (1 / r) (1 - 1 / r)^{r - 1}` of Yi–Gill–Kim–Bu Proposition 21.2 is
   sharpened strictly to `2 (δ + h) (1 + 1 / (G h)) ≤ (1 / r) (1 - 1 / r)^{r - 1}`, guaranteeing
   Lebesgue measure `≥ (1 - 1 / r)^k` on `[0, 1)` uniformly over all real phase shifts `s_i ∈ ℝ`
   (and simultaneous lonely times on `[0, 1)` for infinite sequences).
2. **Exact Perfect-Square Closed-Form `(r, G)`-Lacunary Threshold
   (`non_dyadic_lacunary_closed_form_measure_ge`)**:
   Choosing `h = √(δ / G)` factors `2 (δ + h) (1 + 1 / (G h)) = 2 (√δ + 1 / √G)²`, yielding the
   closed-form threshold `δ ≤ (√(((1 / r)(1 - 1 / r)^{r - 1}) / 2) - 1 / √G)²` whenever
   `2 / G < (1 / r)(1 - 1 / r)^{r - 1}`.
3. **Simultaneous Positive-Lebesgue-Measure & Threshold Improvement for Superincreasing Speeds
   (`superincreasing_positive_measure_one_over_90`)**:
   At `r = 13, G = 2^{12} = 4096`, every strictly superincreasing positive integer tuple achieves
   shifted good-times Lebesgue measure at least `(12 / 13)^k` at threshold `δ = 1 / 90`,
   simultaneously improving both the positive-measure threshold `δ = 1 / 97` and the exponential
   measure base `(14 / 15)^k` of Yi–Gill–Kim–Bu Corollary 21.3(a) (whereas their `1 / 69` existence
   record in Appendix A7, Theorem A7.1 has Hausdorff dimension `< 1` and Lebesgue measure `0`, and
   is surpassed `3.20×` in existence by `SuperincreasingAndTwoLacunary.lean`).
4. **Asymptotic `2 e` Shifted Bounded-Dyadic-Multiplicity Bounds
   (`bounded_dyadic_multiplicity_shifted_measure_ge`,
   `bounded_dyadic_multiplicity_shifted_infinite`,
   `bounded_dyadic_multiplicity_asymptotic_two_e`,
   `bounded_dyadic_multiplicity_infinite_asymptotic_two_e`)**:
   For positive integer sequences with `v_{i + D} ≥ 2 v_i` (at most `D` terms per dyadic interval)
   and arbitrary shifts `s_i ∈ ℝ`, asymmetric allocation `1 / √G ≤ η √(E / 2)` (`η ∈ (0, 1)`) gives
   `δ = (1 - η)² / (2 e m D)` whenever `2 e m D / η² ≤ 2^m`. Consequently, for every `ε > 0` and all
   `D ≥ D_0(ε)`, shifted good-times measure is at least `(1 - 1 / (m D))^k` (and infinite sequences
   admit `t ∈ [0, 1)`) at threshold `δ = 1 / ((2 e + ε) D log₂ D)`, reducing Rosenfeld–Shen's
   asymptotic constant `3 e ≈ 8.1548` (`arXiv:2503.20529v1`, Theorem 9) to `2 e ≈ 5.4366` (`1.5×`
   improvement) uniformly across all real phase shifts `s_i ∈ ℝ`.
-/

namespace TruthMines.LonelyRunnerShiftedLacunary

open scoped BigOperators
open MeasureTheory Set TruthMines.LonelyRunnerSpectralGap

/-! ### Explicit pairwise-disjoint closed-interval lists and Lebesgue measure -/

private def listClosedUnion : List (ℝ × ℝ) → Set ℝ
  | [] => ∅
  | p :: ps => Set.Icc p.1 p.2 ∪ listClosedUnion ps

private def listOpenUnion : List (ℝ × ℝ) → Set ℝ
  | [] => ∅
  | p :: ps => Set.Ioo p.1 p.2 ∪ listOpenUnion ps

private def listTotalLen : List (ℝ × ℝ) → ℝ
  | [] => 0
  | p :: ps => (p.2 - p.1) + listTotalLen ps

private lemma mem_listClosedUnion {t : ℝ} {L : List (ℝ × ℝ)} :
    t ∈ listClosedUnion L ↔ ∃ p ∈ L, t ∈ Set.Icc p.1 p.2 := by
  induction L with
  | nil => simp [listClosedUnion]
  | cons p ps ih =>
      simp only [listClosedUnion, Set.mem_union, ih, List.mem_cons]
      constructor
      · rintro (hp | ⟨q, hq, htq⟩)
        · exact ⟨p, Or.inl rfl, hp⟩
        · exact ⟨q, Or.inr hq, htq⟩
      · rintro ⟨q, rfl | hq, htq⟩
        · exact Or.inl htq
        · exact Or.inr ⟨q, hq, htq⟩

private lemma measurableSet_listClosedUnion (L : List (ℝ × ℝ)) :
    MeasurableSet (listClosedUnion L) := by
  induction L with
  | nil => exact MeasurableSet.empty
  | cons _ ps ih => exact measurableSet_Icc.union ih

private lemma isClosed_listClosedUnion (L : List (ℝ × ℝ)) :
    IsClosed (listClosedUnion L) := by
  induction L with
  | nil => exact isClosed_empty
  | cons _ ps ih => exact isClosed_Icc.union ih

private lemma listOpenUnion_subset_listClosedUnion (L : List (ℝ × ℝ)) :
    listOpenUnion L ⊆ listClosedUnion L := by
  induction L with
  | nil => exact Set.Subset.rfl
  | cons _ ps ih => exact Set.union_subset_union Set.Ioo_subset_Icc_self ih

private lemma listOpenUnion_subset_Ico {L : List (ℝ × ℝ)}
    (h : ∀ p ∈ L, 0 ≤ p.1 ∧ p.2 ≤ 1) :
    listOpenUnion L ⊆ Set.Ico (0 : ℝ) 1 := by
  induction L with
  | nil => simp [listOpenUnion]
  | cons p ps ih =>
      intro t ht
      rcases ht with htp | htps
      · have hp := h p List.mem_cons_self
        exact ⟨le_trans hp.1 (le_of_lt htp.1), lt_of_lt_of_le htp.2 hp.2⟩
      · exact ih (fun q hq ↦ h q (List.mem_cons_of_mem p hq)) htps

private def IsDisjointValidList (minLen : ℝ) (L : List (ℝ × ℝ)) : Prop :=
  (∀ p ∈ L, 0 ≤ p.1 ∧ p.2 ≤ 1 ∧ minLen ≤ p.2 - p.1) ∧
    L.Pairwise (fun p q ↦ Disjoint (Set.Icc p.1 p.2) (Set.Icc q.1 q.2))

private lemma listTotalLen_nonneg {L : List (ℝ × ℝ)} (h : ∀ p ∈ L, 0 ≤ p.2 - p.1) :
    0 ≤ listTotalLen L := by
  induction L with
  | nil => simp [listTotalLen]
  | cons p ps ih =>
      simp only [listTotalLen]
      exact add_nonneg (h p List.mem_cons_self) (ih fun q hq ↦ h q (List.mem_cons_of_mem p hq))

private lemma volume_listClosedUnion_eq {minLen : ℝ} {L : List (ℝ × ℝ)}
    (hmin : 0 ≤ minLen) (hL : IsDisjointValidList minLen L) :
    volume (listClosedUnion L) = ENNReal.ofReal (listTotalLen L) := by
  rcases hL with ⟨hbnd, hpair⟩
  induction L with
  | nil => simp [listClosedUnion, listTotalLen]
  | cons p ps ih =>
      rcases List.pairwise_cons.mp hpair with ⟨hdisj_head, hpair_tail⟩
      have hbnd_tail : ∀ q ∈ ps, 0 ≤ q.1 ∧ q.2 ≤ 1 ∧ minLen ≤ q.2 - q.1 :=
        fun q hq ↦ hbnd q (List.mem_cons_of_mem p hq)
      have hdisj : Disjoint (Set.Icc p.1 p.2) (listClosedUnion ps) := by
        rw [Set.disjoint_left]
        intro t htp htps
        rcases mem_listClosedUnion.mp htps with ⟨q, hq, htq⟩
        exact Set.disjoint_left.mp (hdisj_head q hq) htp htq
      simp only [listClosedUnion, listTotalLen]
      rw [measure_union hdisj (measurableSet_listClosedUnion ps), Real.volume_Icc,
        ih hbnd_tail hpair_tail]
      have hp_nn : 0 ≤ p.2 - p.1 := le_trans hmin (hbnd p List.mem_cons_self).2.2
      have hps_nn : 0 ≤ listTotalLen ps :=
        listTotalLen_nonneg fun q hq ↦ le_trans hmin (hbnd_tail q hq).2.2
      rw [ENNReal.ofReal_add hp_nn hps_nn]

private lemma volume_listOpenUnion_eq {minLen : ℝ} {L : List (ℝ × ℝ)}
    (hmin : 0 ≤ minLen) (hL : IsDisjointValidList minLen L) :
    volume (listOpenUnion L) = ENNReal.ofReal (listTotalLen L) := by
  rcases hL with ⟨hbnd, hpair⟩
  induction L with
  | nil => simp [listOpenUnion, listTotalLen]
  | cons p ps ih =>
      rcases List.pairwise_cons.mp hpair with ⟨hdisj_head, hpair_tail⟩
      have hbnd_tail : ∀ q ∈ ps, 0 ≤ q.1 ∧ q.2 ≤ 1 ∧ minLen ≤ q.2 - q.1 :=
        fun q hq ↦ hbnd q (List.mem_cons_of_mem p hq)
      have hmeas_open : ∀ M : List (ℝ × ℝ), MeasurableSet (listOpenUnion M) := by
        intro M
        induction M with
        | nil => exact MeasurableSet.empty
        | cons _ _ ihr => exact measurableSet_Ioo.union ihr
      have hdisj : Disjoint (Set.Ioo p.1 p.2) (listOpenUnion ps) := by
        refine Disjoint.mono Set.Ioo_subset_Icc_self (listOpenUnion_subset_listClosedUnion ps) ?_
        rw [Set.disjoint_left]
        intro t htp htps
        rcases mem_listClosedUnion.mp htps with ⟨q, hq, htq⟩
        exact Set.disjoint_left.mp (hdisj_head q hq) htp htq
      simp only [listOpenUnion, listTotalLen]
      rw [measure_union hdisj (hmeas_open ps), Real.volume_Ioo, ih hbnd_tail hpair_tail]
      have hp_nn : 0 ≤ p.2 - p.1 := le_trans hmin (hbnd p List.mem_cons_self).2.2
      have hps_nn : 0 ≤ listTotalLen ps :=
        listTotalLen_nonneg fun q hq ↦ le_trans hmin (hbnd_tail q hq).2.2
      rw [ENNReal.ofReal_add hp_nn hps_nn]

/-! ### Bisection compactness for decreasing closed subsets of `[0, 1]` -/

private lemma nonempty_iInter_decreasing_closed_in_Icc {U : ℕ → Set ℝ}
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
          dsimp only [mid]
          rw [pow_succ']
          linarith [ih.1]
        · refine ⟨?_, fun n ↦ ?_⟩
          · dsimp only [mid]
            rw [pow_succ']
            linarith [ih.1]
          · have hex : ∃ n₀ : ℕ, ¬ (U n₀ ∩ Set.Icc a mid).Nonempty := not_forall.mp hleft
            rcases hex with ⟨n₀, hn₀⟩
            rcases ih.2 (max n n₀) with ⟨x, hxU, hxI⟩
            have hnot_mid : ¬ (x ≤ mid) := by
              intro hx_mid
              exact hn₀ ⟨x, hanti_le (le_max_right n n₀) hxU, ⟨hxI.1, hx_mid⟩⟩
            exact ⟨x, hanti_le (le_max_left n n₀) hxU, ⟨le_of_lt (not_le.mp hnot_mid), hxI.2⟩⟩
  have hlr : ∀ m : ℕ, (ab m).1 ≤ (ab m).2 := by
    intro m
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
    linarith [(hinv m).1]
  have ha_mono : ∀ m : ℕ, (ab m).1 ≤ (ab (m + 1)).1 := by
    intro m
    have hlr_m := hlr m
    rw [hab_succ]
    dsimp [stepPair]
    split_ifs <;> linarith
  have hb_anti : ∀ m : ℕ, (ab (m + 1)).2 ≤ (ab m).2 := by
    intro m
    have hlr_m := hlr m
    rw [hab_succ]
    dsimp [stepPair]
    split_ifs <;> linarith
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
          push_cast
          rw [pow_succ']
          linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ k from one_le_pow₀ (by norm_num)]
    have hgt : 1 / ε < (m : ℝ) + 1 := by
      have h1 : 0 ≤ 1 / ε := by positivity
      have hceil : 1 / ε ≤ (⌈1 / ε⌉ : ℝ) := Int.le_ceil (1 / ε)
      have hcast : ((⌈1 / ε⌉.toNat : ℕ) : ℝ) = (⌈1 / ε⌉ : ℝ) := by
        have hz : ((⌈1 / ε⌉.toNat : ℕ) : ℤ) = ⌈1 / ε⌉ :=
          Int.toNat_of_nonneg (le_trans (by norm_num) (Int.ceil_mono h1))
        exact_mod_cast hz
      dsimp [m]
      push_cast
      linarith
    have hlt_pow : 1 / ε < (2 : ℝ) ^ m := lt_of_lt_of_le hgt hber
    have hpow_pos : 0 < (2 : ℝ) ^ m := by positivity
    rw [one_div, inv_pow, inv_lt_iff_one_lt_mul₀ hpow_pos, mul_comm]
    exact (div_lt_iff₀ hε).mp hlt_pow
  rcases (hinv m).2 n with ⟨y, hyU, hyI⟩
  refine ⟨y, hyU, ?_⟩
  rw [Real.dist_eq]
  have htI := ht₀ m
  have habs_le : |t₀ - y| ≤ (ab m).2 - (ab m).1 := by
    rw [abs_le]
    constructor <;> linarith [htI.1, htI.2, hyI.1, hyI.2]
  rw [(hinv m).1] at habs_le
  exact lt_of_le_of_lt habs_le hm_pow

/-! ### Three-interval unit-period Lebesgue measure bound for `distInt (v t + s) ≤ η` -/

private lemma volume_unit_bad_le {v s a η : ℝ} (hv : 0 < v) (hη0 : 0 ≤ η) (hη_half : η ≤ 1 / 2) :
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

private lemma volume_Icc_zero_one_int_bad_le {v : ℤ} {s η : ℝ}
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
          Finset.sum_le_sum fun j _ ↦ volume_unit_bad_le hv_r hη0 hη_half
    _ = ENNReal.ofReal (2 * η) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N), hN_cast,
            mul_div_cancel₀ _ hv_ne]

/-- Any interval `[a, b]` has bad-stripe Lebesgue measure `{t ∈ [a, b] | distInt (v t + s) ≤ η}`
at most `2 η ((b - a) + 1 / v)` for any `v > 0`, `s ∈ ℝ`, and `0 ≤ η ≤ 1 / 2`. -/
lemma volume_Icc_real_bad_le {v s a b η : ℝ}
    (hv : 0 < v) (hab : a ≤ b) (hη0 : 0 ≤ η) (hη_half : η ≤ 1 / 2) :
    volume {t ∈ Set.Icc a b | distInt (v * t + s) ≤ η} ≤
      ENNReal.ofReal (2 * η * ((b - a) + 1 / v)) := by
  have hv_ne : v ≠ 0 := ne_of_gt hv
  have hM_nn : 0 ≤ v * (b - a) := mul_nonneg (le_of_lt hv) (by linarith)
  set N : ℕ := ⌊v * (b - a)⌋.toNat + 1
  have hN_cast : (N : ℝ) = (⌊v * (b - a)⌋ : ℝ) + 1 := by
    have hz : ((⌊v * (b - a)⌋.toNat : ℕ) : ℤ) = ⌊v * (b - a)⌋ :=
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr hM_nn)
    dsimp [N]
    push_cast
    exact congrArg (fun x : ℝ ↦ x + 1) (by exact_mod_cast hz)
  have hcover :
      {t ∈ Set.Icc a b | distInt (v * t + s) ≤ η} ⊆
        ⋃ j ∈ Finset.range N,
          {t ∈ Set.Icc (a + (j : ℝ) / v) (a + (j : ℝ) / v + 1 / v) |
            distInt (v * t + s) ≤ η} := by
    intro t ⟨⟨hat, htb⟩, hdist⟩
    rw [Set.mem_iUnion₂]
    set j : ℕ := ⌊v * (t - a)⌋.toNat
    have hvta_nn : 0 ≤ v * (t - a) := mul_nonneg (le_of_lt hv) (by linarith)
    have hj_cast : (j : ℝ) = (⌊v * (t - a)⌋ : ℝ) := by
      have hz : ((⌊v * (t - a)⌋.toNat : ℕ) : ℤ) = ⌊v * (t - a)⌋ :=
        Int.toNat_of_nonneg (Int.floor_nonneg.mpr hvta_nn)
      exact_mod_cast hz
    have hj_lt : j < N := by
      have hmono : ⌊v * (t - a)⌋ ≤ ⌊v * (b - a)⌋ :=
        Int.floor_mono (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hv))
      have hlt_r : (j : ℝ) < (N : ℝ) := by
        rw [hj_cast, hN_cast]
        have hm_r : (⌊v * (t - a)⌋ : ℝ) ≤ (⌊v * (b - a)⌋ : ℝ) := Int.cast_le.mpr hmono
        linarith
      exact Nat.cast_lt.mp hlt_r
    refine ⟨j, Finset.mem_range.mpr hj_lt, ⟨?_, ?_⟩, hdist⟩
    · have h1 : (j : ℝ) ≤ v * (t - a) := by rw [hj_cast]; exact Int.floor_le (v * (t - a))
      have h2 : (j : ℝ) / v ≤ t - a := (div_le_iff₀ hv).mpr (by linarith)
      linarith
    · have h1 : v * (t - a) ≤ (j : ℝ) + 1 := by
        rw [hj_cast]
        exact le_of_lt (Int.lt_floor_add_one (v * (t - a)))
      have h2 : t - a ≤ ((j : ℝ) + 1) / v := (le_div_iff₀ hv).mpr (by linarith)
      rw [add_div] at h2
      linarith
  calc
    volume {t ∈ Set.Icc a b | distInt (v * t + s) ≤ η}
      ≤ volume (⋃ j ∈ Finset.range N,
          {t ∈ Set.Icc (a + (j : ℝ) / v) (a + (j : ℝ) / v + 1 / v) |
            distInt (v * t + s) ≤ η}) := measure_mono hcover
    _ ≤ ∑ j ∈ Finset.range N,
          volume {t ∈ Set.Icc (a + (j : ℝ) / v) (a + (j : ℝ) / v + 1 / v) |
            distInt (v * t + s) ≤ η} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ Finset.range N, ENNReal.ofReal (2 * η / v) :=
          Finset.sum_le_sum fun j _ ↦ volume_unit_bad_le hv hη0 hη_half
    _ = ENNReal.ofReal ((N : ℝ) * (2 * η / v)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    _ ≤ ENNReal.ofReal (2 * η * ((b - a) + 1 / v)) := by
          apply ENNReal.ofReal_le_ofReal
          have hN_le : (N : ℝ) ≤ v * (b - a) + 1 := by
            rw [hN_cast]
            linarith [Int.floor_le (v * (b - a))]
          have h1 : (N : ℝ) * (2 * η / v) ≤ (v * (b - a) + 1) * (2 * η / v) :=
            mul_le_mul_of_nonneg_right hN_le (div_nonneg (by linarith) (le_of_lt hv))
          have h2 : (v * (b - a) + 1) * (2 * η / v) = 2 * η * ((b - a) + 1 / v) := by
            field_simp [hv_ne]
          linarith

/-! ### Non-dyadic subdivide-and-prune operator -/

private noncomputable def clipGoodForInt (v s δ : ℝ) (p : ℝ × ℝ) (m : ℤ) : ℝ × ℝ :=
  (max p.1 (((m : ℝ) + δ - s) / v), min p.2 (((m : ℝ) + 1 - δ - s) / v))

private noncomputable def subdivideAndPruneOne (v s δ h : ℝ) (p : ℝ × ℝ) : List (ℝ × ℝ) := by
  classical
  exact ((Finset.Icc ⌊v * p.1 + s⌋ ⌈v * p.2 + s⌉).toList.map (clipGoodForInt v s δ p)).filter
    fun q ↦ decide (h / v ≤ q.2 - q.1)

private noncomputable def subdivideAndPruneList (v s δ h : ℝ) (L : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  L.flatMap (subdivideAndPruneOne v s δ h)

private lemma mem_listClosedUnion_flatMap {t : ℝ} {L : List (ℝ × ℝ)} {f : ℝ × ℝ → List (ℝ × ℝ)} :
    t ∈ listClosedUnion (L.flatMap f) ↔ ∃ p ∈ L, t ∈ listClosedUnion (f p) := by
  simp only [mem_listClosedUnion, List.mem_flatMap]
  constructor
  · rintro ⟨q, ⟨p, hp, hqp⟩, htq⟩
    exact ⟨p, hp, q, hqp, htq⟩
  · rintro ⟨p, hp, q, hqp, htq⟩
    exact ⟨q, ⟨p, hp, hqp⟩, htq⟩

private lemma subdivideAndPruneOne_props {v s δ h : ℝ} {p : ℝ × ℝ}
    (hv : 0 < v) (hδ : 0 < δ) (hh : 0 < h) (h2δh : 2 * δ + h ≤ 1)
    (hp0 : 0 ≤ p.1) (hp1 : p.2 ≤ 1) (hplen : h / v ≤ p.2 - p.1) :
    IsDisjointValidList (h / v) (subdivideAndPruneOne v s δ h p) ∧
      (∀ q ∈ subdivideAndPruneOne v s δ h p,
        Set.Icc q.1 q.2 ⊆ Set.Icc p.1 p.2 ∧
          ∀ t ∈ Set.Icc q.1 q.2, δ ≤ distInt (v * t + s)) ∧
      (∀ t ∈ Set.Icc p.1 p.2,
        t ∉ listClosedUnion (subdivideAndPruneOne v s δ h p) →
          distInt (v * t + s) ≤ δ + h) := by
  classical
  have hv_ne : v ≠ 0 := ne_of_gt hv
  have hsub_props : ∀ q ∈ subdivideAndPruneOne v s δ h p,
      0 ≤ q.1 ∧ q.2 ≤ 1 ∧ h / v ≤ q.2 - q.1 ∧
        Set.Icc q.1 q.2 ⊆ Set.Icc p.1 p.2 ∧
        ∀ t ∈ Set.Icc q.1 q.2, δ ≤ distInt (v * t + s) := by
    intro q hq
    simp only [subdivideAndPruneOne, List.mem_filter, List.mem_map,
      decide_eq_true_eq] at hq
    rcases hq with ⟨⟨m, _, rfl⟩, hqlen⟩
    have hq1_ge : p.1 ≤ (clipGoodForInt v s δ p m).1 := le_max_left _ _
    have hq2_le : (clipGoodForInt v s δ p m).2 ≤ p.2 := min_le_left _ _
    refine ⟨le_trans hp0 hq1_ge, le_trans hq2_le hp1, hqlen,
      fun t ht ↦ ⟨le_trans hq1_ge ht.1, le_trans ht.2 hq2_le⟩, fun t ht ↦ ?_⟩
    have hlow : ((m : ℝ) + δ - s) / v ≤ t := le_trans (le_max_right _ _) ht.1
    have hhigh : t ≤ ((m : ℝ) + 1 - δ - s) / v := le_trans ht.2 (min_le_right _ _)
    rw [div_le_iff₀ hv] at hlow
    rw [le_div_iff₀ hv] at hhigh
    exact distInt_ge_of_mem_Icc_int (m := m) (by linarith) (by linarith)
  have hpair_map :
      ((Finset.Icc ⌊v * p.1 + s⌋ ⌈v * p.2 + s⌉).toList.map (clipGoodForInt v s δ p)).Pairwise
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
    · have hm_le : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast (show m₁ + 1 ≤ m₂ by omega)
      linarith
    · have hm_le : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast (show m₂ + 1 ≤ m₁ by omega)
      linarith
  have hpair :
      (subdivideAndPruneOne v s δ h p).Pairwise
        (fun q₁ q₂ ↦ Disjoint (Set.Icc q₁.1 q₁.2) (Set.Icc q₂.1 q₂.2)) := by
    simpa only [subdivideAndPruneOne] using hpair_map.filter _
  refine ⟨⟨fun q hq ↦ ⟨(hsub_props q hq).1, (hsub_props q hq).2.1, (hsub_props q hq).2.2.1⟩, hpair⟩,
    fun q hq ↦ (hsub_props q hq).2.2.2, fun t htp hnotmem ↦ ?_⟩
  by_cases hlt_δ : distInt (v * t + s) < δ
  · linarith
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
    set q := clipGoodForInt v s δ p m
    have htq : t ∈ Set.Icc q.1 q.2 := by
      refine ⟨max_le htp.1 ?_, le_min htp.2 ?_⟩
      · rw [div_le_iff₀ hv]; linarith
      · rw [le_div_iff₀ hv]; linarith
    have hq_short : q.2 - q.1 < h / v := by
      by_contra hnot_short
      have hge_hv : h / v ≤ q.2 - q.1 := not_lt.mp hnot_short
      apply hnotmem
      rw [mem_listClosedUnion]
      refine ⟨q, ?_, htq⟩
      simp only [subdivideAndPruneOne, List.mem_filter, List.mem_map, decide_eq_true_eq]
      exact ⟨⟨m, hm_mem, rfl⟩, hge_hv⟩
    set α_m := ((m : ℝ) + δ - s) / v
    set β_m := ((m : ℝ) + 1 - δ - s) / v
    have hβα : h / v ≤ β_m - α_m := by
      dsimp [α_m, β_m]
      rw [div_sub_div_same]
      have hnum : ((m : ℝ) + 1 - δ - s) - ((m : ℝ) + δ - s) = 1 - 2 * δ := by ring
      rw [hnum]
      exact (div_le_div_iff_of_pos_right hv).mpr (by linarith)
    by_cases hleft : p.1 ≤ α_m
    · have hq1 : q.1 = α_m := max_eq_right hleft
      by_cases hright : p.2 ≤ β_m
      · have hq2 : q.2 = p.2 := min_eq_left hright
        rw [hq1, hq2] at hq_short
        have hp2_lt : v * p.2 + s < (m : ℝ) + δ + h := by
          have h1 : p.2 - α_m < h / v := hq_short
          rw [lt_div_iff₀ hv] at h1
          have h2 : (p.2 - α_m) * v = v * p.2 + s - ((m : ℝ) + δ) := by
            dsimp [α_m]
            field_simp [hv_ne]
            ring
          linarith
        have hdist_m := distInt_le_abs_sub_int (v * t + s) m
        have habs : |(v * t + s) - (m : ℝ)| ≤ δ + h := by
          rw [abs_le]
          constructor <;> nlinarith [htp.2]
        exact le_trans hdist_m habs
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
        have hp1_gt : (m : ℝ) + 1 - δ - h < v * p.1 + s := by
          have h1 : β_m - p.1 < h / v := hq_short
          rw [lt_div_iff₀ hv] at h1
          have h2 : (β_m - p.1) * v = ((m : ℝ) + 1 - δ) - (v * p.1 + s) := by
            dsimp [β_m]
            field_simp [hv_ne]
            ring
          linarith
        have hdist_m1 := distInt_le_abs_sub_int (v * t + s) (m + 1)
        have habs : |(v * t + s) - ((m + 1 : ℤ) : ℝ)| ≤ δ + h := by
          push_cast
          rw [abs_le]
          constructor <;> nlinarith [htp.1]
        exact le_trans hdist_m1 habs

private lemma subdivideAndPruneList_props {v s δ h minPrev : ℝ} {L : List (ℝ × ℝ)}
    (hv : 0 < v) (hδ : 0 < δ) (hh : 0 < h) (h2δh : 2 * δ + h ≤ 1)
    (hmin_ge : h / v ≤ minPrev) (hL : IsDisjointValidList minPrev L) :
    IsDisjointValidList (h / v) (subdivideAndPruneList v s δ h L) ∧
      listClosedUnion (subdivideAndPruneList v s δ h L) ⊆ listClosedUnion L ∧
      (∀ t ∈ listClosedUnion (subdivideAndPruneList v s δ h L), δ ≤ distInt (v * t + s)) ∧
      (∀ t ∈ listClosedUnion L,
        t ∉ listClosedUnion (subdivideAndPruneList v s δ h L) →
          distInt (v * t + s) ≤ δ + h) := by
  rcases hL with ⟨hbnd, hpair⟩
  have hone : ∀ p ∈ L,
      IsDisjointValidList (h / v) (subdivideAndPruneOne v s δ h p) ∧
        (∀ q ∈ subdivideAndPruneOne v s δ h p,
          Set.Icc q.1 q.2 ⊆ Set.Icc p.1 p.2 ∧
            ∀ t ∈ Set.Icc q.1 q.2, δ ≤ distInt (v * t + s)) ∧
        (∀ t ∈ Set.Icc p.1 p.2,
          t ∉ listClosedUnion (subdivideAndPruneOne v s δ h p) →
            distInt (v * t + s) ≤ δ + h) := fun p hp ↦
    subdivideAndPruneOne_props hv hδ hh h2δh (hbnd p hp).1 (hbnd p hp).2.1
      (le_trans hmin_ge (hbnd p hp).2.2)
  have hvalid_flat : IsDisjointValidList (h / v) (subdivideAndPruneList v s δ h L) := by
    refine ⟨?_, ?_⟩
    · intro q hq
      simp only [subdivideAndPruneList, List.mem_flatMap] at hq
      rcases hq with ⟨p, hp, hqp⟩
      exact (hone p hp).1.1 q hqp
    · simp only [subdivideAndPruneList]
      clear hmin_ge
      induction L with
      | nil => simp
      | cons p ps ih =>
          rcases List.pairwise_cons.mp hpair with ⟨hdisj_p, hpair_ps⟩
          have hbnd_ps : ∀ r ∈ ps, 0 ≤ r.1 ∧ r.2 ≤ 1 ∧ minPrev ≤ r.2 - r.1 :=
            fun r hr ↦ hbnd r (List.mem_cons_of_mem p hr)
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
  refine ⟨hvalid_flat, ?_, ?_, ?_⟩
  · intro t ht
    rw [subdivideAndPruneList, mem_listClosedUnion_flatMap] at ht
    rcases ht with ⟨p, hp, htp⟩
    rw [mem_listClosedUnion] at htp ⊢
    rcases htp with ⟨q, hqp, htq⟩
    exact ⟨p, hp, ((hone p hp).2.1 q hqp).1 htq⟩
  · intro t ht
    rw [subdivideAndPruneList, mem_listClosedUnion_flatMap] at ht
    rcases ht with ⟨p, hp, htp⟩
    rw [mem_listClosedUnion] at htp
    rcases htp with ⟨q, hqp, htq⟩
    exact ((hone p hp).2.1 q hqp).2 t htq
  · intro t htL hnot
    rw [mem_listClosedUnion] at htL
    rcases htL with ⟨p, hp, htp⟩
    apply (hone p hp).2.2 t htp
    intro hmem_p
    apply hnot
    rw [subdivideAndPruneList, mem_listClosedUnion_flatMap]
    exact ⟨p, hp, hmem_p⟩

private lemma volume_listClosedUnion_bad_le {v s η minLen : ℝ} {L : List (ℝ × ℝ)}
    (hv : 0 < v) (hmin_pos : 0 < minLen) (hη0 : 0 ≤ η) (hη_half : η ≤ 1 / 2)
    (hL : IsDisjointValidList minLen L) :
    volume (listClosedUnion L ∩ {t : ℝ | distInt (v * t + s) ≤ η}) ≤
      ENNReal.ofReal (2 * η * (1 + 1 / (v * minLen)) * listTotalLen L) := by
  rcases hL with ⟨hbnd, hpair⟩
  clear hpair
  induction L with
  | nil => simp [listClosedUnion, listTotalLen]
  | cons p ps ih =>
      have hbnd_ps : ∀ q ∈ ps, 0 ≤ q.1 ∧ q.2 ≤ 1 ∧ minLen ≤ q.2 - q.1 :=
        fun q hq ↦ hbnd q (List.mem_cons_of_mem p hq)
      have hp_len : minLen ≤ p.2 - p.1 := (hbnd p List.mem_cons_self).2.2
      have hp_ab : p.1 ≤ p.2 := by linarith
      simp only [listClosedUnion, listTotalLen, Set.union_inter_distrib_right]
      calc
        volume (Set.Icc p.1 p.2 ∩ {t : ℝ | distInt (v * t + s) ≤ η} ∪
            listClosedUnion ps ∩ {t : ℝ | distInt (v * t + s) ≤ η})
          ≤ volume (Set.Icc p.1 p.2 ∩ {t : ℝ | distInt (v * t + s) ≤ η}) +
              volume (listClosedUnion ps ∩ {t : ℝ | distInt (v * t + s) ≤ η}) :=
            measure_union_le _ _
        _ ≤ ENNReal.ofReal (2 * η * ((p.2 - p.1) + 1 / v)) +
              ENNReal.ofReal (2 * η * (1 + 1 / (v * minLen)) * listTotalLen ps) :=
            add_le_add (volume_Icc_real_bad_le hv hp_ab hη0 hη_half) (ih hbnd_ps)
        _ ≤ ENNReal.ofReal (2 * η * (1 + 1 / (v * minLen)) * (p.2 - p.1)) +
              ENNReal.ofReal (2 * η * (1 + 1 / (v * minLen)) * listTotalLen ps) := by
            refine add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl
            have h1 : 1 / v ≤ (p.2 - p.1) / (v * minLen) := by
              have hvmin_pos : 0 < v * minLen := mul_pos hv hmin_pos
              rw [div_le_div_iff₀ hv hvmin_pos]
              nlinarith
            have hrew : 2 * η * (1 + 1 / (v * minLen)) * (p.2 - p.1) =
                2 * η * ((p.2 - p.1) + (p.2 - p.1) / (v * minLen)) := by ring
            rw [hrew]
            exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = ENNReal.ofReal (2 * η * (1 + 1 / (v * minLen)) * ((p.2 - p.1) + listTotalLen ps)) := by
            have hfac_nn : 0 ≤ 2 * η * (1 + 1 / (v * minLen)) := by positivity
            have hps_nn : 0 ≤ listTotalLen ps :=
              listTotalLen_nonneg fun q hq ↦ le_trans (le_of_lt hmin_pos) (hbnd_ps q hq).2.2
            rw [← ENNReal.ofReal_add (mul_nonneg hfac_nn (by linarith)) (mul_nonneg hfac_nn hps_nn),
              ← mul_add]

/-! ### Headline Theorem 3a: Non-Dyadic `(r, G)`-Lacunary Good-Times Measure Bound -/

private noncomputable def lacunaryPrunedSeq (v : ℕ → ℤ) (s : ℕ → ℝ) (δ h : ℝ) :
    ℕ → List (ℝ × ℝ)
  | 0 => [(0, 1)]
  | n + 1 => subdivideAndPruneList (v n : ℝ) (s n) δ h (lacunaryPrunedSeq v s δ h n)

private lemma lacunaryPrunedSeq_structural {δ h : ℝ} {v : ℕ → ℤ} {s : ℕ → ℝ}
    (hδ : 0 < δ) (hh : 0 < h) (h2δ_plus_h : 2 * δ + h ≤ 1)
    (hv_pos : ∀ i : ℕ, 0 < v i) (hv_mono : Monotone v) :
    ∀ n : ℕ,
      IsDisjointValidList (if n = 0 then 1 else h / (v (n - 1) : ℝ))
          (lacunaryPrunedSeq v s δ h n) ∧
        listClosedUnion (lacunaryPrunedSeq v s δ h (n + 1)) ⊆
          listClosedUnion (lacunaryPrunedSeq v s δ h n) ∧
        (∀ t ∈ listClosedUnion (lacunaryPrunedSeq v s δ h (n + 1)),
          δ ≤ distInt ((v n : ℝ) * t + s n)) ∧
        (∀ t ∈ listClosedUnion (lacunaryPrunedSeq v s δ h n),
          t ∉ listClosedUnion (lacunaryPrunedSeq v s δ h (n + 1)) →
            distInt ((v n : ℝ) * t + s n) ≤ δ + h) := by
  have hh_lt1 : h < 1 := by linarith
  intro n
  have hvalid :
      IsDisjointValidList (if n = 0 then 1 else h / (v (n - 1) : ℝ))
        (lacunaryPrunedSeq v s δ h n) := by
    induction n with
    | zero =>
        refine ⟨?_, List.pairwise_singleton _ _⟩
        intro p hp
        simp only [lacunaryPrunedSeq, List.mem_singleton] at hp
        subst hp
        norm_num
    | succ k ih =>
        have hvk_pos : 0 < (v k : ℝ) := Int.cast_pos.mpr (hv_pos k)
        have hmin_ge : h / (v k : ℝ) ≤ (if k = 0 then 1 else h / (v (k - 1) : ℝ)) := by
          split_ifs with hk0
          · have hv_ge1 : (1 : ℝ) ≤ (v k : ℝ) := by exact_mod_cast hv_pos k
            rw [div_le_iff₀ hvk_pos]
            linarith
          · exact div_le_div_of_nonneg_left (le_of_lt hh) (Int.cast_pos.mpr (hv_pos (k - 1)))
              (Int.cast_le.mpr (hv_mono (by omega)))
        simpa [lacunaryPrunedSeq] using
          (subdivideAndPruneList_props (s := s k) hvk_pos hδ hh h2δ_plus_h hmin_ge ih).1
  have hvn_pos : 0 < (v n : ℝ) := Int.cast_pos.mpr (hv_pos n)
  have hmin_ge : h / (v n : ℝ) ≤ (if n = 0 then 1 else h / (v (n - 1) : ℝ)) := by
    split_ifs with hn0
    · have hv_ge1 : (1 : ℝ) ≤ (v n : ℝ) := by exact_mod_cast hv_pos n
      rw [div_le_iff₀ hvn_pos]
      linarith
    · exact div_le_div_of_nonneg_left (le_of_lt hh) (Int.cast_pos.mpr (hv_pos (n - 1)))
        (Int.cast_le.mpr (hv_mono (by omega)))
  have hprops := subdivideAndPruneList_props (s := s n) hvn_pos hδ hh h2δ_plus_h hmin_ge hvalid
  exact ⟨hvalid, hprops.2.1, hprops.2.2.1, hprops.2.2.2⟩

private lemma two_delta_add_h_le_one {r : ℕ} {G δ h : ℝ}
    (hr : 2 ≤ r) (hG : 1 < G) (hδ : 0 < δ) (hh : 0 < h)
    (hcond : 2 * (δ + h) * (1 + 1 / (G * h)) ≤
      (1 / (r : ℝ)) * (1 - 1 / (r : ℝ)) ^ (r - 1)) :
    2 * (δ + h) ≤ (1 / (r : ℝ)) * (1 - 1 / (r : ℝ)) ^ (r - 1) ∧
      δ + h ≤ 1 / 2 ∧
      2 * δ + h ≤ 1 := by
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hinv_half : 1 / (r : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hr_ge2
  have hinv_nn : 0 ≤ 1 / (r : ℝ) := by positivity
  have hqp : (1 - 1 / (r : ℝ)) ^ (r - 1) ≤ 1 :=
    pow_le_one₀ (by linarith) (by linarith)
  have hE_half : (1 / (r : ℝ)) * (1 - 1 / (r : ℝ)) ^ (r - 1) ≤ 1 / 2 := by
    calc
      (1 / (r : ℝ)) * (1 - 1 / (r : ℝ)) ^ (r - 1)
        ≤ (1 / (r : ℝ)) * 1 := mul_le_mul_of_nonneg_left hqp hinv_nn
      _ ≤ 1 / 2 := by linarith
  have h1_le_fac : 1 ≤ 1 + 1 / (G * h) := by
    have hpos : 0 < 1 / (G * h) := by positivity
    linarith
  have h2δh_le : 2 * (δ + h) ≤ (1 / (r : ℝ)) * (1 - 1 / (r : ℝ)) ^ (r - 1) := by
    calc
      2 * (δ + h) = 2 * (δ + h) * 1 := (mul_one _).symm
      _ ≤ 2 * (δ + h) * (1 + 1 / (G * h)) :=
          mul_le_mul_of_nonneg_left h1_le_fac (by linarith)
      _ ≤ (1 / (r : ℝ)) * (1 - 1 / (r : ℝ)) ^ (r - 1) := hcond
  refine ⟨h2δh_le, by linarith, by linarith⟩

private lemma lacunaryPrunedSeq_len_ge {r : ℕ} {G δ h : ℝ} {v : ℕ → ℤ} {s : ℕ → ℝ}
    (hr : 2 ≤ r) (hG : 1 < G) (hδ : 0 < δ) (hh : 0 < h)
    (hv_pos : ∀ i : ℕ, 0 < v i)
    (hv_mono : Monotone v)
    (hv_lac : ∀ i : ℕ, G * (v i : ℝ) ≤ (v (i + r) : ℝ))
    (hcond : 2 * (δ + h) * (1 + 1 / (G * h)) ≤
      (1 / (r : ℝ)) * (1 - 1 / (r : ℝ)) ^ (r - 1)) :
    ∀ n : ℕ,
      (∀ m ≤ n, listClosedUnion (lacunaryPrunedSeq v s δ h n) ⊆
        listClosedUnion (lacunaryPrunedSeq v s δ h m)) ∧
        (∀ i < n, ∀ t ∈ listClosedUnion (lacunaryPrunedSeq v s δ h n),
          δ ≤ distInt ((v i : ℝ) * t + s i)) ∧
        (1 - 1 / (r : ℝ)) ^ n ≤ listTotalLen (lacunaryPrunedSeq v s δ h n) ∧
        (∀ i < n,
          (1 - 1 / (r : ℝ)) * listTotalLen (lacunaryPrunedSeq v s δ h i) ≤
            listTotalLen (lacunaryPrunedSeq v s δ h (i + 1))) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  set q : ℝ := 1 - 1 / (r : ℝ)
  have hq_pos : 0 < q := by
    dsimp [q]
    have h1 : 1 / (r : ℝ) < 1 := (div_lt_one hr_pos).mpr (by linarith)
    linarith
  have hq_le1 : q ≤ 1 := by
    dsimp [q]
    have h1 : 0 ≤ 1 / (r : ℝ) := by positivity
    linarith
  rcases two_delta_add_h_le_one hr hG hδ hh hcond with ⟨h2δh_le, hδh_half, h2δ_plus_h⟩
  have hstruct := lacunaryPrunedSeq_structural (s := s) hδ hh h2δ_plus_h hv_pos hv_mono
  intro n
  induction n with
  | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro m hm
        have hm0 : m = 0 := Nat.le_zero.mp hm
        subst hm0
        exact Set.Subset.rfl
      · intro i hi; omega
      · simp [lacunaryPrunedSeq, listTotalLen]
      · intro i hi; omega
  | succ n ih =>
      rcases ih with ⟨hsub_n, hgood_n, hlen_n, hstep_n⟩
      rcases hstruct n with ⟨hvalid_n, hsub_one, hgood_last, hdiff_bad⟩
      have hvalid_succ := (hstruct (n + 1)).1
      have hsub_all : ∀ m ≤ n + 1,
          listClosedUnion (lacunaryPrunedSeq v s δ h (n + 1)) ⊆
            listClosedUnion (lacunaryPrunedSeq v s δ h m) := by
        intro m hm
        rcases Nat.of_le_succ hm with hmn | rfl
        · exact Set.Subset.trans hsub_one (hsub_n m hmn)
        · exact Set.Subset.rfl
      have hgood_all : ∀ i < n + 1,
          ∀ t ∈ listClosedUnion (lacunaryPrunedSeq v s δ h (n + 1)),
            δ ≤ distInt ((v i : ℝ) * t + s i) := by
        intro i hi t ht
        by_cases hin : i < n
        · exact hgood_n i hin t (hsub_one ht)
        · have heq : i = n := by omega
          subst heq
          exact hgood_last t ht
      have hratio_step :
          q * listTotalLen (lacunaryPrunedSeq v s δ h n) ≤
            listTotalLen (lacunaryPrunedSeq v s δ h (n + 1)) := by
        set Un := listClosedUnion (lacunaryPrunedSeq v s δ h n)
        set Un1 := listClosedUnion (lacunaryPrunedSeq v s δ h (n + 1))
        set Ln := listTotalLen (lacunaryPrunedSeq v s δ h n)
        set Ln1 := listTotalLen (lacunaryPrunedSeq v s δ h (n + 1))
        have hvn_pos : 0 < (v n : ℝ) := Int.cast_pos.mpr (hv_pos n)
        have hmin_nn_n : 0 ≤ (if n = 0 then (1 : ℝ) else h / (v (n - 1) : ℝ)) := by
          split_ifs with hn0
          · norm_num
          · exact div_nonneg (le_of_lt hh) (le_of_lt (Int.cast_pos.mpr (hv_pos (n - 1))))
        have hmin_nn_n1 : 0 ≤ (if n + 1 = 0 then (1 : ℝ) else h / (v n : ℝ)) := by
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          exact div_nonneg (le_of_lt hh) (le_of_lt hvn_pos)
        have hvol_n : volume Un = ENNReal.ofReal Ln :=
          volume_listClosedUnion_eq hmin_nn_n hvalid_n
        have hvol_n1 : volume Un1 = ENNReal.ofReal Ln1 :=
          volume_listClosedUnion_eq hmin_nn_n1 hvalid_succ
        have hLn1_nn : 0 ≤ Ln1 :=
          listTotalLen_nonneg fun p hp ↦ le_trans hmin_nn_n1 (hvalid_succ.1 p hp).2.2
        have hdiff_vol : ENNReal.ofReal (Ln - Ln1) = volume (Un \ Un1) := by
          have hfin : volume Un1 ≠ ⊤ := by rw [hvol_n1]; exact ENNReal.ofReal_ne_top
          rw [measure_sdiff hsub_one (measurableSet_listClosedUnion _).nullMeasurableSet hfin,
            hvol_n, hvol_n1, ENNReal.ofReal_sub _ hLn1_nn]
        by_cases hlt_r : n < r
        · have hdiff_sub0 :
              Un \ Un1 ⊆ {t ∈ Set.Icc (0 : ℝ) 1 | distInt ((v n : ℝ) * t + s n) ≤ δ + h} := by
            intro t ⟨htn, htn1⟩
            have ht0 := hsub_n 0 (Nat.zero_le n) htn
            have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := by
              simpa [lacunaryPrunedSeq, listClosedUnion] using ht0
            exact ⟨ht_Icc, hdiff_bad t htn htn1⟩
          have hloss_enn : ENNReal.ofReal (Ln - Ln1) ≤ ENNReal.ofReal (2 * (δ + h)) := by
            rw [hdiff_vol]
            exact le_trans (measure_mono hdiff_sub0)
              (volume_Icc_zero_one_int_bad_le (hv_pos n) (by linarith) hδh_half)
          have hloss : Ln - Ln1 ≤ 2 * (δ + h) :=
            (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hloss_enn
          have hq_pow : q ^ (r - 1) ≤ q ^ n :=
            pow_le_pow_of_le_one (le_of_lt hq_pos) hq_le1 (by omega)
          have hloss_le : Ln - Ln1 ≤ (1 / (r : ℝ)) * Ln := by
            calc
              Ln - Ln1 ≤ 2 * (δ + h) := hloss
              _ ≤ (1 / (r : ℝ)) * q ^ (r - 1) := h2δh_le
              _ ≤ (1 / (r : ℝ)) * q ^ n := mul_le_mul_of_nonneg_left hq_pow (by positivity)
              _ ≤ (1 / (r : ℝ)) * Ln := mul_le_mul_of_nonneg_left hlen_n (by positivity)
          dsimp [q]
          linarith
        · have hge_r : r ≤ n := not_lt.mp hlt_r
          set m := n - r + 1
          have hmn : m ≤ n := by omega
          have hm_ne0 : m ≠ 0 := by omega
          have hm_sub : m - 1 = n - r := by omega
          set Um := listClosedUnion (lacunaryPrunedSeq v s δ h m)
          set Lm := listTotalLen (lacunaryPrunedSeq v s δ h m)
          have hdiff_subm :
              Un \ Un1 ⊆ Um ∩ {t : ℝ | distInt ((v n : ℝ) * t + s n) ≤ δ + h} :=
            fun t ⟨htn, htn1⟩ ↦ ⟨hsub_n m hmn htn, hdiff_bad t htn htn1⟩
          have hvnr_pos : 0 < (v (n - r) : ℝ) := Int.cast_pos.mpr (hv_pos (n - r))
          have hvalid_m :
              IsDisjointValidList (h / (v (n - r) : ℝ)) (lacunaryPrunedSeq v s δ h m) := by
            have hm_raw := (hstruct m).1
            simpa [hm_ne0, hm_sub] using hm_raw
          have hLm_nn : 0 ≤ Lm :=
            listTotalLen_nonneg fun p hp ↦ le_trans (by positivity) (hvalid_m.1 p hp).2.2
          have hloss_enn :
              ENNReal.ofReal (Ln - Ln1) ≤
                ENNReal.ofReal (2 * (δ + h) *
                  (1 + 1 / ((v n : ℝ) * (h / (v (n - r) : ℝ)))) * Lm) := by
            rw [hdiff_vol]
            exact le_trans (measure_mono hdiff_subm)
              (volume_listClosedUnion_bad_le hvn_pos (by positivity) (by linarith) hδh_half hvalid_m)
          have hloss_m :
              Ln - Ln1 ≤
                2 * (δ + h) * (1 + 1 / ((v n : ℝ) * (h / (v (n - r) : ℝ)))) * Lm :=
            (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hloss_enn
          have hv_ratio : G * h ≤ (v n : ℝ) * (h / (v (n - r) : ℝ)) := by
            have hidx : n - r + r = n := by omega
            have hlac := hv_lac (n - r)
            rw [hidx] at hlac
            have hmul := mul_le_mul_of_nonneg_right hlac (div_nonneg (le_of_lt hh) (le_of_lt hvnr_pos))
            have hsimp : G * (v (n - r) : ℝ) * (h / (v (n - r) : ℝ)) = G * h := by
              field_simp [ne_of_gt hvnr_pos]
            linarith
          have hcoeff_le :
              2 * (δ + h) * (1 + 1 / ((v n : ℝ) * (h / (v (n - r) : ℝ)))) ≤
                (1 / (r : ℝ)) * q ^ (r - 1) := by
            have hinv : 1 / ((v n : ℝ) * (h / (v (n - r) : ℝ))) ≤ 1 / (G * h) :=
              one_div_le_one_div_of_le (by positivity) hv_ratio
            have h1 : 2 * (δ + h) * (1 + 1 / ((v n : ℝ) * (h / (v (n - r) : ℝ)))) ≤
                2 * (δ + h) * (1 + 1 / (G * h)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by linarith)
            exact le_trans h1 hcond
          have hq_iter : ∀ d : ℕ, m + d ≤ n →
              q ^ d * Lm ≤ listTotalLen (lacunaryPrunedSeq v s δ h (m + d)) := by
            intro d
            induction d with
            | zero => intro _; simp [Lm]
            | succ d ihd =>
                intro hmd
                have hprev := ihd (by omega)
                have hst := hstep_n (m + d) (by omega)
                rw [pow_succ']
                calc
                  q * q ^ d * Lm = q * (q ^ d * Lm) := by ring
                  _ ≤ q * listTotalLen (lacunaryPrunedSeq v s δ h (m + d)) :=
                      mul_le_mul_of_nonneg_left hprev (le_of_lt hq_pos)
                  _ ≤ listTotalLen (lacunaryPrunedSeq v s δ h (m + d + 1)) := hst
          have hqLm_le_Ln : q ^ (r - 1) * Lm ≤ Ln := by
            have hmd : m + (r - 1) = n := by omega
            have h1 := hq_iter (r - 1) (by omega)
            simpa [hmd, Ln] using h1
          have hloss_le : Ln - Ln1 ≤ (1 / (r : ℝ)) * Ln := by
            calc
              Ln - Ln1 ≤ ((1 / (r : ℝ)) * q ^ (r - 1)) * Lm :=
                  le_trans hloss_m (mul_le_mul_of_nonneg_right hcoeff_le hLm_nn)
              _ = (1 / (r : ℝ)) * (q ^ (r - 1) * Lm) := by ring
              _ ≤ (1 / (r : ℝ)) * Ln := mul_le_mul_of_nonneg_left hqLm_le_Ln (by positivity)
          dsimp [q]
          linarith
      refine ⟨hsub_all, hgood_all, ?_, ?_⟩
      · rw [pow_succ']
        exact le_trans (mul_le_mul_of_nonneg_left hlen_n (le_of_lt hq_pos)) hratio_step
      · intro i hi
        by_cases hin : i < n
        · exact hstep_n i hin
        · have heq : i = n := by omega
          subst heq
          exact hratio_step

/-- **Headline Theorem 3a (Non-Dyadic `(r, G)`-Lacunary Good-Times Lebesgue Measure Bound)**:
for `r ≥ 2`, `G > 1`, `δ > 0`, `h > 0`, nondecreasing positive integer speeds `v : Fin k → ℤ`
satisfying `(v j : ℝ) ≥ G * (v i : ℝ)` whenever `i + r = j`, and arbitrary real phase shifts
`s : Fin k → ℝ`, if
`2 (δ + h) (1 + 1 / (G h)) ≤ (1 / r) (1 - 1 / r)^{r - 1}`, then
`volume {t ∈ [0, 1) : ∀ i, δ ≤ distInt (v_i t + s_i)} ≥ (1 - 1 / r)^k`.
This eliminates the base-`2` dyadic rounding factor `2 / (G h)` in Proposition 21.2 of
Yi–Gill–Kim–Bu (`arXiv:2610.40694v3`, Dec 2026), sharpening it strictly to `1 / (G h)`. -/
theorem non_dyadic_lacunary_good_times_measure_ge {k r : ℕ} {G δ h : ℝ}
    {v : Fin k → ℤ} {s : Fin k → ℝ}
    (hr : 2 ≤ r) (hG : 1 < G) (hδ : 0 < δ) (hh : 0 < h)
    (hv_pos : ∀ i : Fin k, 0 < v i)
    (hv_mono : Monotone v)
    (hv_lac : ∀ i j : Fin k, (i : ℕ) + r = (j : ℕ) → G * (v i : ℝ) ≤ (v j : ℝ))
    (hcond : 2 * (δ + h) * (1 + 1 / (G * h)) ≤
      (1 / (r : ℝ)) * (1 - 1 / (r : ℝ)) ^ (r - 1)) :
    (1 - 1 / (r : ℝ)) ^ k ≤
      (volume {t ∈ Set.Ico (0 : ℝ) 1 |
        ∀ i : Fin k, δ ≤ distInt ((v i : ℝ) * t + s i)}).toReal := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [pow_zero]
    have hset : {t ∈ Set.Ico (0 : ℝ) 1 | ∀ i : Fin 0, δ ≤ distInt ((v i : ℝ) * t + s i)} =
        Set.Ico (0 : ℝ) 1 := by
      ext t
      simp
    rw [hset, Real.volume_Ico]
    norm_num
  · have hk1 : k - 1 < k := by omega
    set C : ℤ := max 2 (⌈G⌉ + 1)
    have hC_ge2 : (2 : ℤ) ≤ C := le_max_left _ _
    have hC_gt_G : G < (C : ℝ) := by
      have h1 : G ≤ (⌈G⌉ : ℝ) := Int.le_ceil G
      have h2 : (⌈G⌉ : ℝ) + 1 ≤ (C : ℝ) := by
        have hz : ⌈G⌉ + 1 ≤ C := le_max_right _ _
        exact_mod_cast hz
      linarith
    set vExt : ℕ → ℤ := fun n ↦
      if hn : n < k then v ⟨n, hn⟩ else C ^ (n - (k - 1)) * v ⟨k - 1, hk1⟩
    set sExt : ℕ → ℝ := fun n ↦
      if hn : n < k then s ⟨n, hn⟩ else 0
    have hvExt_pos : ∀ n : ℕ, 0 < vExt n := by
      intro n
      dsimp [vExt]
      split_ifs with hn
      · exact hv_pos ⟨n, hn⟩
      · exact mul_pos (pow_pos (by omega) _) (hv_pos ⟨k - 1, hk1⟩)
    have hvExt_mono : Monotone vExt := by
      refine monotone_nat_of_le_succ fun n ↦ ?_
      by_cases hn1 : n + 1 < k
      · have hn : n < k := by omega
        simp only [vExt, hn, hn1, ↓reduceDIte]
        exact hv_mono (show (⟨n, hn⟩ : Fin k) ≤ ⟨n + 1, hn1⟩ from Nat.le_succ n)
      · by_cases hn : n < k
        · have hneq : n = k - 1 := by omega
          have hsub : n + 1 - (k - 1) = 1 := by omega
          simp only [vExt, hn, hn1, ↓reduceDIte, hsub, pow_one]
          have hfin : (⟨n, hn⟩ : Fin k) = ⟨k - 1, hk1⟩ := Fin.ext hneq
          rw [hfin]
          nlinarith [hv_pos ⟨k - 1, hk1⟩]
        · have hsub : n + 1 - (k - 1) = (n - (k - 1)) + 1 := by omega
          simp only [vExt, hn, hn1, ↓reduceDIte, hsub, pow_succ']
          have hpos_pow : 0 < C ^ (n - (k - 1)) * v ⟨k - 1, hk1⟩ :=
            mul_pos (pow_pos (by omega) _) (hv_pos ⟨k - 1, hk1⟩)
          nlinarith
    have hvExt_lac : ∀ n : ℕ, G * (vExt n : ℝ) ≤ (vExt (n + r) : ℝ) := by
      intro n
      by_cases hnr : n + r < k
      · have hn : n < k := by omega
        simp only [vExt, hn, hnr, ↓reduceDIte]
        exact hv_lac ⟨n, hn⟩ ⟨n + r, hnr⟩ rfl
      · by_cases hn : n < k
        · have hsub_ge1 : 1 ≤ n + r - (k - 1) := by omega
          simp only [vExt, hn, hnr, ↓reduceDIte, Int.cast_mul, Int.cast_pow]
          have hv_le : (v ⟨n, hn⟩ : ℝ) ≤ (v ⟨k - 1, hk1⟩ : ℝ) :=
            Int.cast_le.mpr (hv_mono (show (⟨n, hn⟩ : Fin k) ≤ ⟨k - 1, hk1⟩ from Nat.le_sub_one_of_lt hn))
          have hpow_ge : (C : ℝ) ≤ (C : ℝ) ^ (n + r - (k - 1)) := by
            have hC1 : (1 : ℝ) ≤ (C : ℝ) := by linarith
            calc
              (C : ℝ) = (C : ℝ) ^ (1 : ℕ) := (pow_one (C : ℝ)).symm
              _ ≤ (C : ℝ) ^ (n + r - (k - 1)) := pow_le_pow_right₀ hC1 hsub_ge1
          have hvk_pos_r : 0 < (v ⟨k - 1, hk1⟩ : ℝ) := Int.cast_pos.mpr (hv_pos ⟨k - 1, hk1⟩)
          calc
            G * (v ⟨n, hn⟩ : ℝ) ≤ (C : ℝ) * (v ⟨k - 1, hk1⟩ : ℝ) :=
                mul_le_mul (le_of_lt hC_gt_G) hv_le
                  (le_of_lt (Int.cast_pos.mpr (hv_pos ⟨n, hn⟩))) (by linarith)
            _ ≤ (C : ℝ) ^ (n + r - (k - 1)) * (v ⟨k - 1, hk1⟩ : ℝ) :=
                mul_le_mul_of_nonneg_right hpow_ge (le_of_lt hvk_pos_r)
        · have hsub_add : n + r - (k - 1) = r + (n - (k - 1)) := by omega
          have hvn_val : vExt n = C ^ (n - (k - 1)) * v ⟨k - 1, hk1⟩ := by
            simp only [vExt, hn, ↓reduceDIte]
          have hvnr_val : vExt (n + r) = C ^ r * vExt n := by
            simp only [vExt, hnr, ↓reduceDIte, hsub_add, pow_add, hvn_val]
            ring
          rw [hvnr_val, Int.cast_mul, Int.cast_pow]
          have hCr : (C : ℝ) ≤ (C : ℝ) ^ r := by
            calc
              (C : ℝ) = (C : ℝ) ^ (1 : ℕ) := (pow_one (C : ℝ)).symm
              _ ≤ (C : ℝ) ^ r := pow_le_pow_right₀ (by linarith) (by omega)
          have hvn_pos : 0 < (vExt n : ℝ) := Int.cast_pos.mpr (hvExt_pos n)
          nlinarith
    have h2δ_plus_h : 2 * δ + h ≤ 1 := (two_delta_add_h_le_one hr hG hδ hh hcond).2.2
    have hvalid_k :=
      (lacunaryPrunedSeq_structural (s := sExt) hδ hh h2δ_plus_h hvExt_pos hvExt_mono k).1
    rcases lacunaryPrunedSeq_len_ge (s := sExt) hr hG hδ hh hvExt_pos hvExt_mono hvExt_lac hcond k with
      ⟨_, hgood_k, hlen_k, _⟩
    set Lk := lacunaryPrunedSeq vExt sExt δ h k
    set Target := {t ∈ Set.Ico (0 : ℝ) 1 | ∀ i : Fin k, δ ≤ distInt ((v i : ℝ) * t + s i)}
    have hopen_sub : listOpenUnion Lk ⊆ Target := by
      intro t ht
      have hbnd : ∀ p ∈ Lk, 0 ≤ p.1 ∧ p.2 ≤ 1 :=
        fun p hp ↦ ⟨(hvalid_k.1 p hp).1, (hvalid_k.1 p hp).2.1⟩
      refine ⟨listOpenUnion_subset_Ico hbnd ht, fun i ↦ ?_⟩
      have ht_closed := listOpenUnion_subset_listClosedUnion Lk ht
      have hgi := hgood_k i.1 i.2 t ht_closed
      simp only [vExt, sExt, i.2, ↓reduceDIte] at hgi
      exact hgi
    have hTarget_sub : Target ⊆ Set.Ico (0 : ℝ) 1 := fun _ ht ↦ ht.1
    have hTarget_fin : volume Target ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt (measure_mono hTarget_sub) ?_)
      rw [Real.volume_Ico]
      exact ENNReal.ofReal_lt_top
    have hmin_nn_k : 0 ≤ (if k = 0 then (1 : ℝ) else h / (vExt (k - 1) : ℝ)) := by
      split_ifs with hk0
      · norm_num
      · exact div_nonneg (le_of_lt hh) (le_of_lt (Int.cast_pos.mpr (hvExt_pos (k - 1))))
    have hvol_open : volume (listOpenUnion Lk) = ENNReal.ofReal (listTotalLen Lk) :=
      volume_listOpenUnion_eq hmin_nn_k hvalid_k
    have hvol_le : ENNReal.ofReal ((1 - 1 / (r : ℝ)) ^ k) ≤ volume Target := by
      calc
        ENNReal.ofReal ((1 - 1 / (r : ℝ)) ^ k)
          ≤ ENNReal.ofReal (listTotalLen Lk) := ENNReal.ofReal_le_ofReal hlen_k
        _ = volume (listOpenUnion Lk) := hvol_open.symm
        _ ≤ volume Target := measure_mono hopen_sub
    exact (ENNReal.ofReal_le_iff_le_toReal hTarget_fin).mp hvol_le

/-- Infinite-sequence shifted `(r, G)`-lacunary loneliness on `[0, 1)` under the sharpened
non-dyadic condition `2 (δ + h) (1 + 1 / (G h)) ≤ (1 / r) (1 - 1 / r)^{r - 1}`. -/
theorem non_dyadic_lacunary_shifted_loneliness_infinite {r : ℕ} {G δ h : ℝ}
    {v : ℕ → ℤ} {s : ℕ → ℝ}
    (hr : 2 ≤ r) (hG : 1 < G) (hδ : 0 < δ) (hh : 0 < h)
    (hv_pos : ∀ i : ℕ, 0 < v i)
    (hv_mono : Monotone v)
    (hv_lac : ∀ i : ℕ, G * (v i : ℝ) ≤ (v (i + r) : ℝ))
    (hcond : 2 * (δ + h) * (1 + 1 / (G * h)) ≤
      (1 / (r : ℝ)) * (1 - 1 / (r : ℝ)) ^ (r - 1)) :
    ∃ t ∈ Set.Ico (0 : ℝ) 1, ∀ i : ℕ, δ ≤ distInt ((v i : ℝ) * t + s i) := by
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hinv_half : 1 / (r : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hr_ge2
  have hq_pos : 0 < 1 - 1 / (r : ℝ) := by linarith
  have h2δ_plus_h : 2 * δ + h ≤ 1 := (two_delta_add_h_le_one hr hG hδ hh hcond).2.2
  have hstruct := lacunaryPrunedSeq_structural (s := s) hδ hh h2δ_plus_h hv_pos hv_mono
  have hlen := lacunaryPrunedSeq_len_ge (s := s) hr hG hδ hh hv_pos hv_mono hv_lac hcond
  let U : ℕ → Set ℝ := fun n ↦ listClosedUnion (lacunaryPrunedSeq v s δ h n)
  have hU0 : U 0 ⊆ Set.Icc (0 : ℝ) 1 := by
    intro t ht
    simpa [U, lacunaryPrunedSeq, listClosedUnion] using ht
  have hUne : ∀ n : ℕ, (U n).Nonempty := by
    intro n
    by_contra hempty
    have hvol0 : volume (U n) = 0 := by
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, measure_empty]
    have hmin_nn : 0 ≤ (if n = 0 then (1 : ℝ) else h / (v (n - 1) : ℝ)) := by
      split_ifs with hn0
      · norm_num
      · exact div_nonneg (le_of_lt hh) (le_of_lt (Int.cast_pos.mpr (hv_pos (n - 1))))
    rw [volume_listClosedUnion_eq hmin_nn (hstruct n).1] at hvol0
    have hle0 : listTotalLen (lacunaryPrunedSeq v s δ h n) ≤ 0 :=
      ENNReal.ofReal_eq_zero.mp hvol0
    have hpow_pos : 0 < (1 - 1 / (r : ℝ)) ^ n := pow_pos hq_pos n
    linarith [(hlen n).2.2.1]
  rcases nonempty_iInter_decreasing_closed_in_Icc hU0 (fun n ↦ (hstruct n).2.1)
      (fun n ↦ isClosed_listClosedUnion _) hUne with ⟨t₀, ht₀⟩
  refine ⟨Int.fract t₀, ⟨Int.fract_nonneg t₀, Int.fract_lt_one t₀⟩, fun i ↦ ?_⟩
  rw [distInt_int_mul_fract_add]
  exact (hlen (i + 1)).2.1 i (Nat.lt_succ_self i) t₀ (Set.mem_iInter.mp ht₀ (i + 1))

/-! ### Headline Theorem 3b: Closed-Form Perfect-Square `(r, G)`-Lacunary Threshold -/

/-- Closed-form `(r, G)`-lacunary shifted loneliness threshold
`(√(((1 / r) (1 - 1 / r)^{r - 1}) / 2) - 1 / √G)²`. -/
noncomputable def nonDyadicLacunaryThreshold (r : ℕ) (G : ℝ) : ℝ :=
  (Real.sqrt (((1 / (r : ℝ)) * (1 - 1 / (r : ℝ)) ^ (r - 1)) / 2) - 1 / Real.sqrt G) ^ 2

/-- **Headline Theorem 3b (Exact Closed-Form `(r, G)`-Lacunary Good-Times Measure Bound)**:
when `r ≥ 2`, `G > 1`, and `2 / G < (1 / r) (1 - 1 / r)^{r - 1}`, choosing `h = √(δ / G)` factors
`2 (δ + h) (1 + 1 / (G h)) = 2 (√δ + 1 / √G)²`, establishing good-times Lebesgue measure
`≥ (1 - 1 / r)^k` for every `0 < δ ≤ nonDyadicLacunaryThreshold r G` uniformly over all shifts. -/
theorem non_dyadic_lacunary_closed_form_measure_ge {k r : ℕ} {G δ : ℝ}
    {v : Fin k → ℤ} {s : Fin k → ℝ}
    (hr : 2 ≤ r) (hG : 1 < G)
    (hG_large : 2 / G < (1 / (r : ℝ)) * (1 - 1 / (r : ℝ)) ^ (r - 1))
    (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ nonDyadicLacunaryThreshold r G)
    (hv_pos : ∀ i : Fin k, 0 < v i)
    (hv_mono : Monotone v)
    (hv_lac : ∀ i j : Fin k, (i : ℕ) + r = (j : ℕ) → G * (v i : ℝ) ≤ (v j : ℝ)) :
    (1 - 1 / (r : ℝ)) ^ k ≤
      (volume {t ∈ Set.Ico (0 : ℝ) 1 |
        ∀ i : Fin k, δ ≤ distInt ((v i : ℝ) * t + s i)}).toReal := by
  set E : ℝ := (1 / (r : ℝ)) * (1 - 1 / (r : ℝ)) ^ (r - 1)
  change 2 / G < E at hG_large
  have hG_pos : 0 < G := by linarith
  set x : ℝ := Real.sqrt δ
  set y : ℝ := Real.sqrt G
  have hx_pos : 0 < x := Real.sqrt_pos.mpr hδ_pos
  have hy_pos : 0 < y := Real.sqrt_pos.mpr hG_pos
  have hx2 : x ^ 2 = δ := Real.sq_sqrt (le_of_lt hδ_pos)
  have hy2 : y ^ 2 = G := Real.sq_sqrt (le_of_lt hG_pos)
  set h : ℝ := x / y
  have hh_pos : 0 < h := div_pos hx_pos hy_pos
  have hfac : 2 * (δ + h) * (1 + 1 / (G * h)) = 2 * (x + 1 / y) ^ 2 := by
    have halg : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 →
        2 * (a ^ 2 + a / b) * (1 + 1 / (b ^ 2 * (a / b))) = 2 * (a + 1 / b) ^ 2 := by
      intro a b ha hb
      field_simp [ha, hb]
    have hinst := halg x y (ne_of_gt hx_pos) (ne_of_gt hy_pos)
    rwa [hx2, hy2] at hinst
  have hrt_diff_pos : 0 < Real.sqrt (E / 2) - 1 / y := by
    have h1 : (1 / y) ^ 2 < E / 2 := by
      rw [div_pow, one_pow, hy2]
      have hdiv2 : 1 / G = (2 / G) / 2 := by ring
      linarith
    have hE_pos : 0 < E / 2 := lt_trans (by positivity) h1
    have h2 : (1 / y) ^ 2 < Real.sqrt (E / 2) ^ 2 := by
      rw [Real.sq_sqrt (le_of_lt hE_pos)]
      exact h1
    have hrtE_nn : 0 ≤ Real.sqrt (E / 2) := Real.sqrt_nonneg _
    nlinarith [show 0 < 1 / y by positivity]
  have hrtδ_le : x ≤ Real.sqrt (E / 2) - 1 / y := by
    unfold nonDyadicLacunaryThreshold at hδ_le
    change δ ≤ (Real.sqrt (E / 2) - 1 / y) ^ 2 at hδ_le
    rw [← hx2] at hδ_le
    nlinarith
  have hcond : 2 * (δ + h) * (1 + 1 / (G * h)) ≤ E := by
    rw [hfac]
    have hsum_le : x + 1 / y ≤ Real.sqrt (E / 2) := by linarith
    have hsum_nn : 0 ≤ x + 1 / y := by positivity
    have hE_nn : 0 ≤ E / 2 := le_of_lt (by linarith [show 0 < 2 / G by positivity])
    calc
      2 * (x + 1 / y) ^ 2
        ≤ 2 * Real.sqrt (E / 2) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum_nn hsum_le 2) (by norm_num)
      _ = E := by rw [Real.sq_sqrt hE_nn]; ring
  exact non_dyadic_lacunary_good_times_measure_ge hr hG hδ_pos hh_pos hv_pos hv_mono hv_lac hcond

/-! ### Corollary 3c: Superincreasing Positive-Measure Improvement (`1 / 90 > 1 / 97` and `(12 / 13)^k > (14 / 15)^k`) -/

/-- **Corollary 3c (Simultaneous Threshold & Measure-Base Improvement on Superincreasing Speeds)**:
for every strictly superincreasing positive integer tuple `v : Fin k → ℤ` (`0 < v_i` and
`v_i > ∑_{j < i} v_j` for `i > 0`) and arbitrary real phase shifts `s : Fin k → ℝ`, the good-times
set at threshold `δ = 1 / 90` has Lebesgue measure at least `(12 / 13)^k`, simultaneously beating
both the `1 / 97` threshold and the `(14 / 15)^k` exponential measure base of Yi–Gill–Kim–Bu
(`arXiv:2610.40694v3`, Corollary 21.3(a)). -/
theorem superincreasing_positive_measure_one_over_90 {k : ℕ} {v : Fin k → ℤ} {s : Fin k → ℝ}
    (hv_pos : ∀ i : Fin k, 0 < v i)
    (hv_sup : ∀ i : Fin k, 0 < (i : ℕ) →
      (∑ j ∈ Finset.univ.filter (· < i), v j) < v i) :
    (12 / 13 : ℝ) ^ k ≤
      (volume {t ∈ Set.Ico (0 : ℝ) 1 |
        ∀ i : Fin k, (1 / 90 : ℝ) ≤ distInt ((v i : ℝ) * t + s i)}).toReal := by
  have hv_strict : StrictMono v := by
    intro a b hab
    have hb_pos : 0 < (b : ℕ) := lt_of_le_of_lt (Nat.zero_le _) hab
    have ha_mem : a ∈ Finset.univ.filter (· < b) := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩
    have hle_sum : v a ≤ ∑ j ∈ Finset.univ.filter (· < b), v j :=
      Finset.single_le_sum (fun j _ ↦ le_of_lt (hv_pos j)) ha_mem
    exact lt_of_le_of_lt hle_sum (hv_sup b hb_pos)
  let prefSum : ℕ → ℤ := fun b ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < b), v j
  have hpref_eq : ∀ i : Fin k, prefSum (i : ℕ) = ∑ j ∈ Finset.univ.filter (· < i), v j := by
    intro i
    dsimp [prefSum]
    congr 1
  have hpref_succ : ∀ b : ℕ, (hb : b < k) → prefSum (b + 1) = prefSum b + v ⟨b, hb⟩ := by
    intro b hb
    dsimp [prefSum]
    have hset : Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < b + 1) =
        insert (⟨b, hb⟩ : Fin k) (Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < b)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨b, hb⟩ : Fin k) ∉ Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < b) := by
      simp
    rw [hset, Finset.sum_insert hnot, add_comm]
  have hpref_double : ∀ b : ℕ, 1 ≤ b → b < k → 2 * prefSum b < prefSum (b + 1) := by
    intro b hb1 hbk
    rw [hpref_succ b hbk]
    have hlt := hv_sup ⟨b, hbk⟩ (by change 0 < b; omega)
    rw [← hpref_eq ⟨b, hbk⟩] at hlt
    linarith
  have hpref_pow : ∀ (m b : ℕ), 1 ≤ b → b + m ≤ k →
      (2 : ℤ) ^ m * prefSum b ≤ prefSum (b + m) := by
    intro m
    induction m with
    | zero => intro b _ _; simp
    | succ m ih =>
        intro b hb1 hbm
        have h1 := ih b hb1 (by omega)
        have h2 := hpref_double (b + m) (by omega) (by omega)
        rw [pow_succ', show b + (m + 1) = (b + m) + 1 by omega]
        linarith
  have hv_lac13 : ∀ i j : Fin k, (i : ℕ) + 13 = (j : ℕ) →
      (4096 : ℝ) * (v i : ℝ) ≤ (v j : ℝ) := by
    intro i j hij
    have hi1_lt : (i : ℕ) + 1 < k := by omega
    have hvi_le : v i ≤ prefSum ((i : ℕ) + 1) := by
      dsimp [prefSum]
      have hmem : i ∈ Finset.univ.filter (fun l : Fin k ↦ (l : ℕ) < (i : ℕ) + 1) := by simp
      exact Finset.single_le_sum (fun l _ ↦ le_of_lt (hv_pos l)) hmem
    have hpow12 := hpref_pow 12 ((i : ℕ) + 1) (by omega) (by omega)
    have hidx : (i : ℕ) + 1 + 12 = (j : ℕ) := by omega
    rw [hidx] at hpow12
    have hvj_gt : prefSum (j : ℕ) < v j := by
      rw [hpref_eq j]
      exact hv_sup j (by omega)
    have hint : (4096 : ℤ) * v i ≤ v j := by
      have h2_12 : (2 : ℤ) ^ (12 : ℕ) = 4096 := by norm_num
      rw [h2_12] at hpow12
      linarith
    exact_mod_cast hint
  have hG_large : (2 : ℝ) / 4096 < (1 / (13 : ℝ)) * (1 - 1 / (13 : ℝ)) ^ (13 - 1) := by norm_num
  have hδ_le : (1 / 90 : ℝ) ≤ nonDyadicLacunaryThreshold 13 4096 := by
    unfold nonDyadicLacunaryThreshold
    have hrt4096 : Real.sqrt 4096 = 64 := by
      rw [show (4096 : ℝ) = (64 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hrt4096]
    have hrtE : (121035 : ℝ) / 1000000 ≤
        Real.sqrt (((1 / (13 : ℝ)) * (1 - 1 / (13 : ℝ)) ^ (13 - 1)) / 2) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have hrt90 : Real.sqrt (1 / 90 : ℝ) ≤ (105410 : ℝ) / 1000000 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hsq90 : Real.sqrt (1 / 90 : ℝ) ^ 2 = (1 / 90 : ℝ) := Real.sq_sqrt (by norm_num)
    have hdiff : Real.sqrt (1 / 90 : ℝ) ≤
        Real.sqrt (((1 / (13 : ℝ)) * (1 - 1 / (13 : ℝ)) ^ (13 - 1)) / 2) - 1 / 64 := by
      linarith
    nlinarith [Real.sqrt_nonneg (1 / 90 : ℝ)]
  have hres := non_dyadic_lacunary_closed_form_measure_ge (r := 13) (G := 4096) (δ := 1 / 90)
    (s := s) (by norm_num) (by norm_num) hG_large (by norm_num) hδ_le hv_pos hv_strict.monotone
    hv_lac13
  have h12_13 : (1 : ℝ) - 1 / ((13 : ℕ) : ℝ) = 12 / 13 := by norm_num
  rwa [h12_13] at hres

/-! ### Headline Theorem 3d: Shifted Bounded-Dyadic-Multiplicity Bounds (`v_{i + D} ≥ 2 v_i`) -/

private lemma one_sub_inv_pow_pred_ge_exp_neg_one {r : ℕ} (hr : 2 ≤ r) :
    (Real.exp 1)⁻¹ ≤ (1 - 1 / (r : ℝ)) ^ (r - 1) := by
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have h1 : (r : ℝ) / ((r : ℝ) - 1) ≤ Real.exp (1 / ((r : ℝ) - 1)) := by
    have hexp := Real.add_one_le_exp (1 / ((r : ℝ) - 1))
    have hrew : 1 / ((r : ℝ) - 1) + 1 = (r : ℝ) / ((r : ℝ) - 1) := by
      field_simp [ne_of_gt hr1_pos]
      ring
    linarith
  have h2 : ((r : ℝ) / ((r : ℝ) - 1)) ^ (r - 1) ≤ (Real.exp (1 / ((r : ℝ) - 1))) ^ (r - 1) :=
    pow_le_pow_left₀ (by positivity) h1 (r - 1)
  rw [← Real.exp_nat_mul] at h2
  have hnat : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  have hmul_one : ((r - 1 : ℕ) : ℝ) * (1 / ((r : ℝ) - 1)) = 1 := by
    rw [hnat]
    field_simp [ne_of_gt hr1_pos]
  rw [hmul_one] at h2
  have hinv : (Real.exp 1)⁻¹ ≤ (((r : ℝ) / ((r : ℝ) - 1)) ^ (r - 1))⁻¹ :=
    inv_anti₀ (by positivity) h2
  have hbase_inv : (((r : ℝ) / ((r : ℝ) - 1)) ^ (r - 1))⁻¹ = (1 - 1 / (r : ℝ)) ^ (r - 1) := by
    rw [← inv_pow]
    congr 1
    field_simp [ne_of_gt hr1_pos, ne_of_gt hr_pos]
  rwa [hbase_inv] at hinv

private lemma exp_one_le_eleven_fourths : Real.exp 1 ≤ 11 / 4 := by
  have h1 : (63 : ℝ) / 64 ≤ Real.exp (-1 / 64) := by
    have h := Real.add_one_le_exp (-1 / 64 : ℝ)
    linarith
  have h2 : ((63 : ℝ) / 64) ^ (64 : ℕ) ≤ (Real.exp (-1 / 64)) ^ (64 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) h1 64
  rw [← Real.exp_nat_mul] at h2
  have hmul : (64 : ℕ) * (-1 / 64 : ℝ) = -1 := by norm_num
  rw [hmul, Real.exp_neg] at h2
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have h3 : ((63 : ℝ) / 64) ^ (64 : ℕ) * Real.exp 1 ≤ 1 := by
    calc
      ((63 : ℝ) / 64) ^ (64 : ℕ) * Real.exp 1
        ≤ (Real.exp 1)⁻¹ * Real.exp 1 := mul_le_mul_of_nonneg_right h2 (le_of_lt hexp_pos)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hexp_pos)
  have hnum : (4 : ℝ) / 11 ≤ ((63 : ℝ) / 64) ^ (64 : ℕ) := by norm_num
  nlinarith

/-- **Headline Theorem 3d (Asymmetric Parametric Shifted Bounded-Dyadic-Multiplicity Bound)**:
for any `η ∈ (0, 1)`, `D ≥ 1`, `m ≥ 1` with `2 ≤ m * D` and `2 * exp 1 * m * D / η² ≤ 2^m`, any
nondecreasing tuple of positive integer speeds `v : Fin k → ℤ` satisfying `v_{i + D} ≥ 2 v_i`
(at most `D` speeds per dyadic block `[2^a, 2^{a + 1})`), and arbitrary real shifts `s : Fin k → ℝ`,
the good-times set at threshold `δ = (1 - η)² / (2 * exp 1 * m * D)` has Lebesgue measure at least
`(1 - 1 / (m * D))^k`. -/
theorem bounded_dyadic_multiplicity_shifted_measure_ge {k D m : ℕ} {η : ℝ}
    {v : Fin k → ℤ} {s : Fin k → ℝ}
    (_hD : 1 ≤ D) (hm : 1 ≤ m) (hmD : 2 ≤ m * D)
    (hη0 : 0 < η) (hη1 : η < 1)
    (hpow : 2 * Real.exp 1 * (m : ℝ) * (D : ℝ) / η ^ 2 ≤ (2 : ℝ) ^ m)
    (hv_pos : ∀ i : Fin k, 0 < v i)
    (hv_mono : Monotone v)
    (hv_dyad : ∀ i j : Fin k, (i : ℕ) + D = (j : ℕ) → 2 * v i ≤ v j) :
    (1 - 1 / ((m * D : ℕ) : ℝ)) ^ k ≤
      (volume {t ∈ Set.Ico (0 : ℝ) 1 |
        ∀ i : Fin k,
          ((1 - η) ^ 2 / (2 * Real.exp 1 * (m : ℝ) * (D : ℝ))) ≤
            distInt ((v i : ℝ) * t + s i)}).toReal := by
  have hv_iter : ∀ (q : ℕ) (i j : Fin k), (i : ℕ) + q * D = (j : ℕ) →
      (2 : ℤ) ^ q * v i ≤ v j := by
    intro q
    induction q with
    | zero =>
        intro i j hij
        simp only [zero_mul, add_zero] at hij
        have heq : i = j := Fin.ext hij
        subst heq
        simp
    | succ q ih =>
        intro i j hij
        have hmid_lt : (i : ℕ) + q * D < k := by
          have : (i : ℕ) + (q + 1) * D < k := by rw [hij]; exact j.2
          nlinarith
        let mid : Fin k := ⟨(i : ℕ) + q * D, hmid_lt⟩
        have h1 : (2 : ℤ) ^ q * v i ≤ v mid := ih i mid rfl
        have h2 : 2 * v mid ≤ v j := hv_dyad mid j (by dsimp [mid]; nlinarith)
        rw [pow_succ']
        linarith
  set r : ℕ := m * D
  set G : ℝ := (2 : ℝ) ^ m
  have hr_cast : (r : ℝ) = (m : ℝ) * (D : ℝ) := by dsimp [r]; push_cast; ring
  have hG_gt1 : 1 < G := by
    dsimp [G]
    have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    linarith
  have hv_lac : ∀ i j : Fin k, (i : ℕ) + r = (j : ℕ) → G * (v i : ℝ) ≤ (v j : ℝ) := by
    intro i j hij
    dsimp [G]
    exact_mod_cast hv_iter m i j hij
  set E : ℝ := (1 / (r : ℝ)) * (1 - 1 / (r : ℝ)) ^ (r - 1)
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hr_pos : 0 < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hE_ge : 1 / (Real.exp 1 * (r : ℝ)) ≤ E := by
    dsimp [E]
    have h1 := one_sub_inv_pow_pred_ge_exp_neg_one hmD
    have hrew : 1 / (Real.exp 1 * (r : ℝ)) = (1 / (r : ℝ)) * (Real.exp 1)⁻¹ := by
      field_simp [ne_of_gt hexp_pos, ne_of_gt hr_pos]
    rw [hrew]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h2er_pos : 0 < 2 * Real.exp 1 * (r : ℝ) := by positivity
  have hη2_pos : 0 < η ^ 2 := by positivity
  have hG_ge : 2 * Real.exp 1 * (r : ℝ) / η ^ 2 ≤ G := by
    have hrew : 2 * Real.exp 1 * (m : ℝ) * (D : ℝ) = 2 * Real.exp 1 * (r : ℝ) := by
      rw [hr_cast]; ring
    rwa [← hrew]
  have hG_large : 2 / G < E := by
    have hbase_pos : 0 < 2 * Real.exp 1 * (r : ℝ) / η ^ 2 := by positivity
    have h1 : 2 / G ≤ 2 / (2 * Real.exp 1 * (r : ℝ) / η ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) hbase_pos hG_ge
    have hsimp : 2 / (2 * Real.exp 1 * (r : ℝ) / η ^ 2) = η ^ 2 / (Real.exp 1 * (r : ℝ)) := by
      field_simp [ne_of_gt hexp_pos, ne_of_gt hr_pos, ne_of_gt hη2_pos]
    rw [hsimp] at h1
    have hη2_lt1 : η ^ 2 < 1 := by nlinarith
    have h2 : η ^ 2 / (Real.exp 1 * (r : ℝ)) < 1 / (Real.exp 1 * (r : ℝ)) :=
      (div_lt_div_iff_of_pos_right (by positivity)).mpr hη2_lt1
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 hE_ge)
  set δ : ℝ := (1 - η) ^ 2 / (2 * Real.exp 1 * (m : ℝ) * (D : ℝ))
  have hδ_eq : δ = (1 - η) ^ 2 / (2 * Real.exp 1 * (r : ℝ)) := by
    dsimp [δ]
    rw [hr_cast, ← mul_assoc]
  have h1η_pos : 0 < 1 - η := by linarith
  have hδ_pos : 0 < δ := by rw [hδ_eq]; positivity
  have hδ_le : δ ≤ nonDyadicLacunaryThreshold r G := by
    unfold nonDyadicLacunaryThreshold
    change δ ≤ (Real.sqrt (E / 2) - 1 / Real.sqrt G) ^ 2
    set S : ℝ := Real.sqrt (1 / (2 * Real.exp 1 * (r : ℝ)))
    have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
    have hS2 : S ^ 2 = 1 / (2 * Real.exp 1 * (r : ℝ)) := Real.sq_sqrt (by positivity)
    have hS_le_rtE : S ≤ Real.sqrt (E / 2) := by
      apply Real.sqrt_le_sqrt
      have hrew : 1 / (2 * Real.exp 1 * (r : ℝ)) = (1 / (Real.exp 1 * (r : ℝ))) / 2 := by
        field_simp [ne_of_gt hexp_pos, ne_of_gt hr_pos]
      rw [hrew]
      linarith
    have hinvG_le : 1 / Real.sqrt G ≤ η * S := by
      have h1 : 1 / G ≤ η ^ 2 / (2 * Real.exp 1 * (r : ℝ)) := by
        have hinv := one_div_le_one_div_of_le (by positivity) hG_ge
        have hrew : 1 / (2 * Real.exp 1 * (r : ℝ) / η ^ 2) =
            η ^ 2 / (2 * Real.exp 1 * (r : ℝ)) := by
          field_simp [ne_of_gt h2er_pos, ne_of_gt hη2_pos]
        rwa [hrew] at hinv
      have hsq : (1 / Real.sqrt G) ^ 2 ≤ (η * S) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by positivity), mul_pow, hS2]
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1
      nlinarith [show 0 < 1 / Real.sqrt G by positivity, show 0 < η * S by positivity]
    have hδ_sq : δ = ((1 - η) * S) ^ 2 := by
      rw [mul_pow, hS2, hδ_eq]
      ring
    have hdiff_ge : (1 - η) * S ≤ Real.sqrt (E / 2) - 1 / Real.sqrt G := by
      linarith
    rw [hδ_sq]
    exact pow_le_pow_left₀ (by positivity) hdiff_ge 2
  exact non_dyadic_lacunary_closed_form_measure_ge hmD hG_gt1 hG_large hδ_pos hδ_le hv_pos hv_mono
    hv_lac

/-- Infinite-sequence shifted bounded-dyadic-multiplicity loneliness on `[0, 1)` under the
asymmetric parametric condition `2 * exp 1 * m * D / η² ≤ 2^m`. -/
theorem bounded_dyadic_multiplicity_shifted_infinite {D m : ℕ} {η : ℝ}
    {v : ℕ → ℤ} {s : ℕ → ℝ}
    (_hD : 1 ≤ D) (hm : 1 ≤ m) (hmD : 2 ≤ m * D)
    (hη0 : 0 < η) (hη1 : η < 1)
    (hpow : 2 * Real.exp 1 * (m : ℝ) * (D : ℝ) / η ^ 2 ≤ (2 : ℝ) ^ m)
    (hv_pos : ∀ i : ℕ, 0 < v i)
    (hv_mono : Monotone v)
    (hv_dyad : ∀ i : ℕ, 2 * v i ≤ v (i + D)) :
    ∃ t ∈ Set.Ico (0 : ℝ) 1, ∀ i : ℕ,
      ((1 - η) ^ 2 / (2 * Real.exp 1 * (m : ℝ) * (D : ℝ))) ≤
        distInt ((v i : ℝ) * t + s i) := by
  have hv_iter : ∀ (q i : ℕ), (2 : ℤ) ^ q * v i ≤ v (i + q * D) := by
    intro q
    induction q with
    | zero => intro i; simp
    | succ q ih =>
        intro i
        have h1 := ih i
        have h2 := hv_dyad (i + q * D)
        rw [pow_succ', show i + (q + 1) * D = (i + q * D) + D by ring]
        linarith
  set r : ℕ := m * D
  set G : ℝ := (2 : ℝ) ^ m
  have hr_cast : (r : ℝ) = (m : ℝ) * (D : ℝ) := by dsimp [r]; push_cast; ring
  have hG_gt1 : 1 < G := by
    dsimp [G]
    have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    linarith
  have hv_lac : ∀ i : ℕ, G * (v i : ℝ) ≤ (v (i + r) : ℝ) := by
    intro i
    dsimp [G, r]
    exact_mod_cast hv_iter m i
  set E : ℝ := (1 / (r : ℝ)) * (1 - 1 / (r : ℝ)) ^ (r - 1)
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hr_pos : 0 < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hE_ge : 1 / (Real.exp 1 * (r : ℝ)) ≤ E := by
    dsimp [E]
    have h1 := one_sub_inv_pow_pred_ge_exp_neg_one hmD
    have hrew : 1 / (Real.exp 1 * (r : ℝ)) = (1 / (r : ℝ)) * (Real.exp 1)⁻¹ := by
      field_simp [ne_of_gt hexp_pos, ne_of_gt hr_pos]
    rw [hrew]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h2er_pos : 0 < 2 * Real.exp 1 * (r : ℝ) := by positivity
  have hη2_pos : 0 < η ^ 2 := by positivity
  have hG_ge : 2 * Real.exp 1 * (r : ℝ) / η ^ 2 ≤ G := by
    have hrew : 2 * Real.exp 1 * (m : ℝ) * (D : ℝ) = 2 * Real.exp 1 * (r : ℝ) := by
      rw [hr_cast]; ring
    rwa [← hrew]
  set δ : ℝ := (1 - η) ^ 2 / (2 * Real.exp 1 * (m : ℝ) * (D : ℝ))
  have hδ_eq : δ = (1 - η) ^ 2 / (2 * Real.exp 1 * (r : ℝ)) := by
    dsimp [δ]
    rw [hr_cast, ← mul_assoc]
  have h1η_pos : 0 < 1 - η := by linarith
  have hδ_pos : 0 < δ := by rw [hδ_eq]; positivity
  set S : ℝ := Real.sqrt (1 / (2 * Real.exp 1 * (r : ℝ)))
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS2 : S ^ 2 = 1 / (2 * Real.exp 1 * (r : ℝ)) := Real.sq_sqrt (by positivity)
  set x : ℝ := (1 - η) * S
  set y : ℝ := Real.sqrt G
  have hx_pos : 0 < x := by positivity
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (by linarith)
  have hx2 : x ^ 2 = δ := by
    dsimp [x]
    rw [mul_pow, hS2, hδ_eq]
    ring
  have hy2 : y ^ 2 = G := Real.sq_sqrt (by linarith)
  set h : ℝ := x / y
  have hh_pos : 0 < h := div_pos hx_pos hy_pos
  have hfac : 2 * (δ + h) * (1 + 1 / (G * h)) = 2 * (x + 1 / y) ^ 2 := by
    have halg : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 →
        2 * (a ^ 2 + a / b) * (1 + 1 / (b ^ 2 * (a / b))) = 2 * (a + 1 / b) ^ 2 := by
      intro a b ha hb
      field_simp [ha, hb]
    have hinst := halg x y (ne_of_gt hx_pos) (ne_of_gt hy_pos)
    rwa [hx2, hy2] at hinst
  have hinv_y : 1 / y ≤ η * S := by
    have h1 : 1 / G ≤ η ^ 2 / (2 * Real.exp 1 * (r : ℝ)) := by
      have hinv := one_div_le_one_div_of_le (by positivity) hG_ge
      have hrew : 1 / (2 * Real.exp 1 * (r : ℝ) / η ^ 2) =
          η ^ 2 / (2 * Real.exp 1 * (r : ℝ)) := by
        field_simp [ne_of_gt h2er_pos, ne_of_gt hη2_pos]
      rwa [hrew] at hinv
    have hsq : (1 / y) ^ 2 ≤ (η * S) ^ 2 := by
      rw [div_pow, one_pow, hy2, mul_pow, hS2]
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1
    nlinarith [show 0 < 1 / y by positivity, show 0 < η * S by positivity]
  have hcond : 2 * (δ + h) * (1 + 1 / (G * h)) ≤ E := by
    rw [hfac]
    have hsum_le : x + 1 / y ≤ S := by dsimp [x]; linarith
    have h2S2 : 2 * S ^ 2 ≤ E := by
      rw [hS2]
      have hrew : 2 * (1 / (2 * Real.exp 1 * (r : ℝ))) = 1 / (Real.exp 1 * (r : ℝ)) := by
        field_simp [ne_of_gt hexp_pos, ne_of_gt hr_pos]
      rw [hrew]
      exact hE_ge
    calc
      2 * (x + 1 / y) ^ 2 ≤ 2 * S ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum_le 2) (by norm_num)
      _ ≤ E := h2S2
  exact non_dyadic_lacunary_shifted_loneliness_infinite hmD hG_gt1 hδ_pos hh_pos hv_pos hv_mono
    hv_lac hcond

/-- Integer ceiling base-`2` logarithm `⌈log₂ D⌉ = ⌊log₂ (D - 1)⌋ + 1` for `D ≥ 2`. -/
def dyadicCeilLog (D : ℕ) : ℕ :=
  Nat.log 2 (D - 1) + 1

private lemma dyadicCeilLog_bounds {D : ℕ} (hD : 2 ≤ D) :
    2 ^ (dyadicCeilLog D - 1) < D ∧
      D ≤ 2 ^ dyadicCeilLog D ∧
      ((dyadicCeilLog D - 1 : ℕ) : ℝ) < Real.logb 2 (D : ℝ) := by
  have hD1_ne : D - 1 ≠ 0 := by omega
  have hlow_nat : 2 ^ Nat.log 2 (D - 1) ≤ D - 1 := Nat.pow_log_le_self 2 hD1_ne
  have hhigh_nat : D - 1 < 2 ^ (Nat.log 2 (D - 1) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (D - 1)
  have h1 : 2 ^ (dyadicCeilLog D - 1) < D := by
    dsimp [dyadicCeilLog]
    omega
  have h2 : D ≤ 2 ^ dyadicCeilLog D := by
    dsimp [dyadicCeilLog]
    omega
  refine ⟨h1, h2, ?_⟩
  unfold Real.logb
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ hlog2_pos]
  have hcast_lt : ((2 : ℝ) ^ (dyadicCeilLog D - 1)) < (D : ℝ) := by exact_mod_cast h1
  have hlog_lt := Real.log_lt_log (by positivity) hcast_lt
  rwa [Real.log_pow] at hlog_lt

private lemma two_mul_add_one_le_two_pow : ∀ n : ℕ, 3 ≤ n → 2 * n + 1 ≤ 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
      rw [pow_succ']
      omega

private lemma sq_le_two_pow : ∀ n : ℕ, 4 ≤ n → n * n ≤ 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have hlin : 2 * k + 1 ≤ 2 ^ k := two_mul_add_one_le_two_pow k (by omega)
      rw [pow_succ']
      nlinarith

private lemma mul_le_sq_add_two_pow {K n : ℕ} (hK : 4 ≤ K) :
    K * n ≤ K * K + 2 ^ n := by
  by_cases hnK : n ≤ K
  · exact le_trans (Nat.mul_le_mul_left K hnK) (Nat.le_add_right _ _)
  · have hge4 : 4 ≤ n := by omega
    have h1 : K * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
    have h2 : n * n ≤ 2 ^ n := sq_le_two_pow n hge4
    exact le_trans (le_trans h1 h2) (Nat.le_add_left _ _)

private lemma exists_two_e_dyadic_params {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ : ℕ, 2 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
      ∃ (m : ℕ) (η : ℝ),
        1 ≤ m ∧ 2 ≤ m * D ∧ 0 < η ∧ η < 1 ∧
          2 * Real.exp 1 * (m : ℝ) * (D : ℝ) / η ^ 2 ≤ (2 : ℝ) ^ m ∧
          (1 : ℝ) / ((2 * Real.exp 1 + ε) * (D : ℝ) * Real.logb 2 (D : ℝ)) ≤
            (1 - η) ^ 2 / (2 * Real.exp 1 * (m : ℝ) * (D : ℝ)) := by
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp_ub : 2 * Real.exp 1 < 6 := by linarith [exp_one_le_eleven_fourths]
  set η : ℝ := min (1 / 2) (ε / (4 * (2 * Real.exp 1 + ε)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_lt1 : η < 1 := by linarith
  have hη_small : η ≤ ε / (4 * (2 * Real.exp 1 + ε)) := min_le_right _ _
  have h1η_pos : 0 < 1 - η := by linarith
  have h2e_eta : 2 * Real.exp 1 / (1 - η) ^ 2 ≤ 2 * Real.exp 1 + ε / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hsq : 1 - 2 * η ≤ (1 - η) ^ 2 := by nlinarith
    have h1 : 4 * η * (2 * Real.exp 1 + ε) ≤ ε := by
      have hden_pos : 0 < 4 * (2 * Real.exp 1 + ε) := by positivity
      have hmul := (le_div_iff₀ hden_pos).mp hη_small
      linarith
    have h2 : 2 * η * (2 * Real.exp 1 + ε / 2) ≤ ε / 2 := by nlinarith
    have h3 : 2 * Real.exp 1 ≤ (1 - 2 * η) * (2 * Real.exp 1 + ε / 2) := by linarith
    have hpos_rhs : 0 ≤ 2 * Real.exp 1 + ε / 2 := by positivity
    nlinarith
  set A : ℕ := ⌈6 / η ^ 2⌉.toNat + 4
  have hA_ge : 2 * Real.exp 1 / η ^ 2 ≤ (A : ℝ) := by
    have h1 : 2 * Real.exp 1 / η ^ 2 ≤ 6 / η ^ 2 :=
      (div_le_div_iff_of_pos_right (by positivity)).mpr (le_of_lt hexp_ub)
    have h2 : 6 / η ^ 2 ≤ (⌈6 / η ^ 2⌉ : ℝ) := Int.le_ceil _
    have hcast : ((⌈6 / η ^ 2⌉.toNat : ℕ) : ℝ) = (⌈6 / η ^ 2⌉ : ℝ) := by
      have hz : ((⌈6 / η ^ 2⌉.toNat : ℕ) : ℤ) = ⌈6 / η ^ 2⌉ :=
        Int.toNat_of_nonneg (Int.ceil_nonneg (by positivity))
      exact_mod_cast hz
    dsimp [A]
    push_cast
    linarith
  set K : ℕ := ⌈8 * (2 * Real.exp 1 + ε) / ε⌉.toNat + 4
  have hK_ge4 : 4 ≤ K := by dsimp [K]; omega
  have hK_real : 8 * (2 * Real.exp 1 + ε) / ε ≤ (K : ℝ) := by
    have h1 : 8 * (2 * Real.exp 1 + ε) / ε ≤ (⌈8 * (2 * Real.exp 1 + ε) / ε⌉ : ℝ) := Int.le_ceil _
    have hcast :
        ((⌈8 * (2 * Real.exp 1 + ε) / ε⌉.toNat : ℕ) : ℝ) =
          (⌈8 * (2 * Real.exp 1 + ε) / ε⌉ : ℝ) := by
      have hz :
          ((⌈8 * (2 * Real.exp 1 + ε) / ε⌉.toNat : ℕ) : ℤ) =
            ⌈8 * (2 * Real.exp 1 + ε) / ε⌉ :=
        Int.toNat_of_nonneg (Int.ceil_nonneg (by positivity))
      exact_mod_cast hz
    dsimp [K]
    push_cast
    linarith
  obtain ⟨L₀, hL₀_def⟩ : ∃ L₀ : ℕ, L₀ = K * K + K * A + 4 * K + 4 := ⟨_, rfl⟩
  obtain ⟨D₀, hD₀_def⟩ : ∃ D₀ : ℕ, D₀ = 2 ^ L₀ + 1 := ⟨_, rfl⟩
  have hD₀_ge2 : 2 ≤ D₀ := by
    have hpos : 1 ≤ 2 ^ L₀ := Nat.one_le_two_pow
    omega
  refine ⟨D₀, hD₀_ge2, fun D hD ↦ ?_⟩
  rcases dyadicCeilLog_bounds (le_trans hD₀_ge2 hD) with ⟨hlowD, hhighD, hlogD_gt⟩
  set l := dyadicCeilLog D
  have hl_gt_L0 : L₀ < l := by
    by_contra hnot
    have hle : l ≤ L₀ := by omega
    have hpow_le : 2 ^ l ≤ 2 ^ L₀ := Nat.pow_le_pow_right (by norm_num) hle
    have hD_le : D ≤ 2 ^ L₀ := le_trans hhighD hpow_le
    omega
  have hl_ge4 : 4 ≤ l := by nlinarith [hL₀_def, hl_gt_L0]
  rcases dyadicCeilLog_bounds (by omega : 2 ≤ l) with ⟨hlow_l, hhigh_l, _⟩
  set c := dyadicCeilLog l
  have hc_ge1 : 1 ≤ c := by dsimp [c, dyadicCeilLog]; omega
  have hc_le_l : c ≤ l := by
    have h1 : c - 1 < 2 ^ (c - 1) := Nat.lt_two_pow_self
    omega
  set m : ℕ := l + c + A + 2
  refine ⟨m, η, by dsimp [m]; omega, by dsimp [m]; nlinarith, hη_pos, hη_lt1, ?_, ?_⟩
  · have hA_pow : A ≤ 2 ^ A := le_of_lt Nat.lt_two_pow_self
    have hm_le_4l : m ≤ 4 * l := by
      have hA_le_L0 : A + 2 ≤ L₀ := by nlinarith [hL₀_def]
      dsimp [m]
      omega
    have h2m_eq : 2 ^ m = 4 * 2 ^ A * (2 ^ l * 2 ^ c) := by
      dsimp [m]
      rw [pow_add, pow_add, pow_add]
      norm_num
      ring
    have hnat_pow : A * m * D ≤ 2 ^ m := by
      calc
        A * m * D ≤ A * (4 * l) * D := Nat.mul_le_mul_right D (Nat.mul_le_mul_left A hm_le_4l)
        _ = 4 * A * (D * l) := by ring
        _ ≤ 4 * 2 ^ A * (2 ^ l * 2 ^ c) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 hA_pow) (Nat.mul_le_mul hhighD hhigh_l)
        _ = 2 ^ m := h2m_eq.symm
    have hnat_r : (A : ℝ) * (m : ℝ) * (D : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hnat_pow
    calc
      2 * Real.exp 1 * (m : ℝ) * (D : ℝ) / η ^ 2
        = (2 * Real.exp 1 / η ^ 2) * ((m : ℝ) * (D : ℝ)) := by ring
      _ ≤ (A : ℝ) * ((m : ℝ) * (D : ℝ)) :=
          mul_le_mul_of_nonneg_right hA_ge (by positivity)
      _ = (A : ℝ) * (m : ℝ) * (D : ℝ) := by ring
      _ ≤ (2 : ℝ) ^ m := hnat_r
  · have hKc : K * (c - 1) ≤ K * K + l - 1 := by
      have h1 := mul_le_sq_add_two_pow (n := c - 1) hK_ge4
      omega
    have hKm_nat : K * (c + A + 3) ≤ 2 * (l - 1) := by
      have hsplit : K * (c + A + 3) = K * (c - 1) + K * A + 4 * K := by
        have hc1 : c + A + 3 = (c - 1) + A + 4 := by omega
        rw [hc1, Nat.mul_add, Nat.mul_add]
        ring
      have hL0_le : K * K + K * A + 4 * K + 2 ≤ l - 1 := by
        rw [hL₀_def] at hl_gt_L0
        omega
      omega
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hKm_r : (c + A + 3 : ℝ) ≤ (2 / (K : ℝ)) * ((l - 1 : ℕ) : ℝ) := by
      have h1 : (K : ℝ) * ((c + A + 3 : ℕ) : ℝ) ≤ 2 * ((l - 1 : ℕ) : ℝ) := by
        exact_mod_cast hKm_nat
      rw [div_mul_eq_mul_div, le_div_iff₀ hK_pos]
      push_cast at h1
      linarith
    have hm_decomp : (m : ℝ) = ((l - 1 : ℕ) : ℝ) + (c + A + 3 : ℝ) := by
      have hl_sub : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
      dsimp [m]
      push_cast
      linarith
    have h2K_eps : (2 * Real.exp 1 + ε / 2) * (2 / (K : ℝ)) ≤ ε / 4 := by
      rw [mul_div_assoc', div_le_iff₀ hK_pos]
      have h1 : 8 * (2 * Real.exp 1 + ε) ≤ (K : ℝ) * ε := (div_le_iff₀ hε).mp hK_real
      nlinarith
    have hl1_pos : (0 : ℝ) < ((l - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < l - 1)
    have hprod_lt :
        (2 * Real.exp 1 / (1 - η) ^ 2) * (m : ℝ) <
          (2 * Real.exp 1 + ε) * Real.logb 2 (D : ℝ) := by
      have h1 : (2 * Real.exp 1 / (1 - η) ^ 2) * (m : ℝ) ≤
          (2 * Real.exp 1 + ε / 2) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right h2e_eta (by positivity)
      have h2 : (2 * Real.exp 1 + ε / 2) * (m : ℝ) ≤
          (2 * Real.exp 1 + 3 * ε / 4) * ((l - 1 : ℕ) : ℝ) := by
        rw [hm_decomp, mul_add]
        have hstep1 : (2 * Real.exp 1 + ε / 2) * (c + A + 3 : ℝ) ≤
            (2 * Real.exp 1 + ε / 2) * ((2 / (K : ℝ)) * ((l - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hKm_r (by positivity)
        have hstep2 : (2 * Real.exp 1 + ε / 2) * ((2 / (K : ℝ)) * ((l - 1 : ℕ) : ℝ)) ≤
            (ε / 4) * ((l - 1 : ℕ) : ℝ) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right h2K_eps (le_of_lt hl1_pos)
        linarith
      have h3 : (2 * Real.exp 1 + 3 * ε / 4) * ((l - 1 : ℕ) : ℝ) <
          (2 * Real.exp 1 + ε) * ((l - 1 : ℕ) : ℝ) := by nlinarith
      have h4 : (2 * Real.exp 1 + ε) * ((l - 1 : ℕ) : ℝ) <
          (2 * Real.exp 1 + ε) * Real.logb 2 (D : ℝ) :=
        mul_lt_mul_of_pos_left hlogD_gt (by positivity)
      linarith
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hlogD_pos : 0 < Real.logb 2 (D : ℝ) := lt_trans hl1_pos hlogD_gt
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by dsimp [m]; omega : 0 < m)
    have hrew : (1 - η) ^ 2 / (2 * Real.exp 1 * (m : ℝ) * (D : ℝ)) =
        1 / ((2 * Real.exp 1 / (1 - η) ^ 2) * (m : ℝ) * (D : ℝ)) := by
      field_simp [ne_of_gt h1η_pos, ne_of_gt hexp_pos, ne_of_gt hm_pos, ne_of_gt hD_pos]
    rw [hrew]
    apply one_div_le_one_div_of_le (by positivity)
    have hmul_D := mul_lt_mul_of_pos_right hprod_lt hD_pos
    linarith

/-- **Headline Theorem 3e (Asymptotic `2 e` Shifted Bounded-Dyadic-Multiplicity Good-Times Measure)**:
for every `ε > 0`, there exists `D₀ ≥ 2` such that for every `D ≥ D₀`, there exists `m ≥ 1`
(`2 ≤ m * D`) such that every nondecreasing tuple of positive integer speeds `v : Fin k → ℤ`
satisfying `v_{i + D} ≥ 2 v_i` and arbitrary real phase shifts `s : Fin k → ℝ` achieves shifted
good-times Lebesgue measure at least `(1 - 1 / (m * D))^k` on `[0, 1)` at threshold
`δ = 1 / ((2 * exp 1 + ε) * D * log₂ D)`, strictly improving the `1 / ((3 e + o(1)) D log₂ D)`
asymptotic constant of Rosenfeld–Shen (`arXiv:2503.20529v1`, Section 8, Theorem 9) by `1.5×`. -/
theorem bounded_dyadic_multiplicity_asymptotic_two_e {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ : ℕ, 2 ≤ D₀ ∧ ∀ {k D : ℕ}, D₀ ≤ D →
      ∃ m : ℕ, 1 ≤ m ∧ 2 ≤ m * D ∧
        ∀ {v : Fin k → ℤ} {s : Fin k → ℝ},
          (∀ i : Fin k, 0 < v i) →
          Monotone v →
          (∀ i j : Fin k, (i : ℕ) + D = (j : ℕ) → 2 * v i ≤ v j) →
          (1 - 1 / ((m * D : ℕ) : ℝ)) ^ k ≤
            (volume {t ∈ Set.Ico (0 : ℝ) 1 |
              ∀ i : Fin k,
                (1 / ((2 * Real.exp 1 + ε) * (D : ℝ) * Real.logb 2 (D : ℝ))) ≤
                  distInt ((v i : ℝ) * t + s i)}).toReal := by
  rcases exists_two_e_dyadic_params hε with ⟨D₀, hD₀, hparams⟩
  refine ⟨D₀, hD₀, fun {k D} hD ↦ ?_⟩
  rcases hparams D hD with ⟨m, η, hm1, hmD, hη0, hη1, hpow, hδ_cmp⟩
  refine ⟨m, hm1, hmD, fun {v s} hv_pos hv_mono hv_dyad ↦ ?_⟩
  have hD1 : 1 ≤ D := by omega
  have hbase := bounded_dyadic_multiplicity_shifted_measure_ge hD1 hm1 hmD hη0 hη1 hpow hv_pos
    hv_mono hv_dyad (s := s)
  refine le_trans hbase ?_
  have hmono_set :
      {t ∈ Set.Ico (0 : ℝ) 1 |
        ∀ i : Fin k,
          ((1 - η) ^ 2 / (2 * Real.exp 1 * (m : ℝ) * (D : ℝ))) ≤
            distInt ((v i : ℝ) * t + s i)} ⊆
      {t ∈ Set.Ico (0 : ℝ) 1 |
        ∀ i : Fin k,
          (1 / ((2 * Real.exp 1 + ε) * (D : ℝ) * Real.logb 2 (D : ℝ))) ≤
            distInt ((v i : ℝ) * t + s i)} :=
    fun t ⟨ht0, hti⟩ ↦ ⟨ht0, fun i ↦ le_trans hδ_cmp (hti i)⟩
  have hfin :
      volume {t ∈ Set.Ico (0 : ℝ) 1 |
        ∀ i : Fin k,
          (1 / ((2 * Real.exp 1 + ε) * (D : ℝ) * Real.logb 2 (D : ℝ))) ≤
            distInt ((v i : ℝ) * t + s i)} ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono fun _ ht ↦ ht.1) ?_)
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_lt_top
  exact ENNReal.toReal_mono hfin (measure_mono hmono_set)

/-- Infinite-sequence asymptotic `2 e` shifted bounded-dyadic-multiplicity loneliness on `[0, 1)`. -/
theorem bounded_dyadic_multiplicity_infinite_asymptotic_two_e {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ : ℕ, 2 ≤ D₀ ∧ ∀ {D : ℕ}, D₀ ≤ D →
      ∀ {v : ℕ → ℤ} {s : ℕ → ℝ},
        (∀ i : ℕ, 0 < v i) →
        Monotone v →
        (∀ i : ℕ, 2 * v i ≤ v (i + D)) →
        ∃ t ∈ Set.Ico (0 : ℝ) 1, ∀ i : ℕ,
          (1 / ((2 * Real.exp 1 + ε) * (D : ℝ) * Real.logb 2 (D : ℝ))) ≤
            distInt ((v i : ℝ) * t + s i) := by
  rcases exists_two_e_dyadic_params hε with ⟨D₀, hD₀, hparams⟩
  refine ⟨D₀, hD₀, fun {D} hD {v s} hv_pos hv_mono hv_dyad ↦ ?_⟩
  rcases hparams D hD with ⟨m, η, hm1, hmD, hη0, hη1, hpow, hδ_cmp⟩
  have hD1 : 1 ≤ D := by omega
  rcases bounded_dyadic_multiplicity_shifted_infinite hD1 hm1 hmD hη0 hη1 hpow hv_pos hv_mono
      hv_dyad (s := s) with ⟨t, ht0, hti⟩
  exact ⟨t, ht0, fun i ↦ le_trans hδ_cmp (hti i)⟩

end TruthMines.LonelyRunnerShiftedLacunary
