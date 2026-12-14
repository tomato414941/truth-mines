module

public import TruthMines.DiagonalRamsey.Response

/-!
# Summing the two-colour response test

The lower bound from the Gram matrices is incompatible with both clique
moves and three unrestricted column tests. Restriction to good pivots
costs only a first-moment tail, regardless of the row scales.
-/

@[expose] public section

noncomputable section
namespace TruthMines.DiagonalRamsey.Twin

open Finset Real Filter Topology


variable {ι : Type} {X S : Finset ι} {μ : ι → ℝ} {H : ℕ}

private lemma at_most {x : ℝ} (h : 2 ≤ (H : ℝ)) :
    x ≤ 500000 + 0.000008 * response H x := by
  rcases le_total x 0 with hx | hx
  · linarith only [hx, response_nn H x]
  linarith only [hx, response_sq h hx, sq_nonneg (x - 250000)]

/-- Dropping the exceptional rows changes the lower bound on a first moment
by little. The full response bounds the positive tail. -/
theorem restrict_mean (h : 2 ≤ (H : ℝ))
    (hn : ∀ i, 0 ≤ μ i) (hw : ∑ i ∈ X, μ i = 1)
    (hS : S ⊆ X) (hm : 0.9999999999 ≤ ∑ i ∈ S, μ i)
    {t : ι → ℝ} (ha : -0.000001 ≤ ∑ i ∈ X, μ i * t i)
    (hb : ∑ i ∈ X, μ i * response H (t i) ≤ 3) :
    -0.00008 ≤ ∑ i ∈ S, μ i * t i := by
  classical
  have hc : ∑ i ∈ X \ S, μ i ≤ 0.0000000001 := by
    linarith only [hm, hw, sum_sdiff (f := μ) hS]
  have hr : ∑ i ∈ X \ S, μ i * response H (t i) ≤ 3 :=
    (mass_mono (fun i ↦ mul_nonneg (hn i) (response_nn ..)) sdiff_subset).trans hb
  have hd : ∑ i ∈ X \ S, μ i * t i ≤
      (∑ i ∈ X \ S, μ i) * 500000 + 0.000008 * ∑ i ∈ X \ S, μ i * response H (t i) := by
    rw [sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    linarith only [mul_le_mul_of_nonneg_left (at_most (x := t i) h) (hn i)]
  linarith only [hc, hd, hr, sum_sdiff (f := fun i ↦ μ i * t i) hS, ha]

private lemma main_sum (G : SimpleGraph ι) (H : ℕ) {v : ι} (hv : v ∈ S)
    (t u : ι → ℝ) (μ : ι → ℝ) :
    ∑ i ∈ S, μ i * orient G v i (fun x y ↦ both H x (0.4 * y)) (t i) (u i) =
      ∑ i ∈ nb G S v, μ i * both H (t i) (0.4 * u i) +
      ∑ i ∈ nb Gᶜ S v, μ i * both H (u i) (0.4 * t i) +
      μ v * both H (u v) (0.4 * t v) := by
  rw [← sum_nb G hv]
  congr 1
  · congr 1
    · exact sum_congr rfl fun i hi ↦ by simp [orient, (mem_nb.mp hi).2]
    · exact sum_congr rfl fun i hi ↦ by
        have ha := (mem_nb.mp hi).2
        rw [SimpleGraph.compl_adj] at ha
        simp [orient, ha.2]
  · simp [orient]

private lemma orient_combine (G : SimpleGraph ι) (v i : ι) (H : ℕ) (x y : ℝ) :
    orient G v i (combine (both H)) x y =
      orient G v i (fun a b ↦ both H a (0.4 * b)) x y +
        0.0005 * (both H x (-0.75 * y) + both H (-0.75 * x) y) +
        0.000575 * both H (-0.75 * x) (-0.75 * y) := by
  unfold orient
  split
  · rfl
  · unfold combine both; ring

/-- All tests that occur at one pivot. They have been restricted to the same
large subset at both ends of each edge. -/
structure Tests (G : SimpleGraph ι) (H : ℕ) (S : Finset ι) (μ : ι → ℝ)
    (v : ι) (t u : ι → ℝ) : Prop where
  red_mean : -0.00008 ≤ ∑ i ∈ S, μ i * t i
  blue_mean : -0.00008 ≤ ∑ i ∈ S, μ i * u i
  moves : ∑ i ∈ nb G S v, μ i * both H (t i) (0.4 * u i) +
      ∑ i ∈ nb Gᶜ S v, μ i * both H (u i) (0.4 * t i) ≤ 0.8775
  atom : μ v * both H (u v) (0.4 * t v) ≤ 0.00001
  first : ∑ i ∈ S, μ i * both H (t i) (-0.75 * u i) ≤ 5.82
  second : ∑ i ∈ S, μ i * both H (-0.75 * t i) (u i) ≤ 5.82
  last : ∑ i ∈ S, μ i * both H (-0.75 * t i) (-0.75 * u i) ≤ 4.06

private theorem Tests.strict {G : SimpleGraph ι} {t u : ι → ℝ}
    (h : 11000000 ≤ (H : ℝ)) {v : ι} (hv : v ∈ S)
    (hn : ∀ i, 0 ≤ μ i) (hs : 0.9999999999 ≤ ∑ i ∈ S, μ i)
    (ht : Tests G H S μ v t u) :
    ∑ i ∈ S, μ i * orient G v i poly (t i) (u i) <
      0.596 * ∑ i ∈ S, μ i * (t i + u i) := by
  have he : (∑ i ∈ S, μ i) * 0.886 + (∑ i ∈ S, μ i * orient G v i poly (t i) (u i)) ≤
      ∑ i ∈ S, μ i * orient G v i (fun x y ↦ both H x (0.4 * y)) (t i) (u i) +
      0.0005 * (∑ i ∈ S, μ i * both H (t i) (-0.75 * u i) +
        ∑ i ∈ S, μ i * both H (-0.75 * t i) (u i)) +
      0.000575 * ∑ i ∈ S, μ i * both H (-0.75 * t i) (-0.75 * u i) := by
    simp only [sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    have hp : 0.886 + orient G v i poly (t i) (u i) ≤
        orient G v i (combine (both H)) (t i) (u i) := by
      unfold orient
      split <;> exact response_bound h _ _
    rw [orient_combine] at hp
    linarith only [mul_le_mul_of_nonneg_left hp (hn i)]
  rw [main_sum G H hv] at he
  simp only [mul_add, sum_add_distrib]
  linarith only [he, hs, ht.red_mean, ht.blue_mean, ht.moves, ht.atom,
    ht.first, ht.second, ht.last]

/-- At least one row of two scaled Gram matrices must violate the tests. -/
theorem tests_impossible {G : SimpleGraph ι} {R B : ι → ι → ℝ} {r s : ι → ℝ}
    (h : 11000000 ≤ (H : ℝ)) (hR : Kernel S R) (hB : Kernel S B)
    (hn : ∀ i, 0 ≤ μ i) (hp : ∀ i ∈ S, 0 < μ i) (hs : 0.9999999999 ≤ ∑ i ∈ S, μ i)
    (hr : ∀ i ∈ S, 0 < r i) (hb : ∀ i ∈ S, 0 < s i)
    (ht : ∀ v ∈ S, Tests G H S μ v (fun i ↦ R v i * r i) (fun i ↦ B v i * s i)) :
    False := by
  have hne : S.Nonempty := by
    obtain ⟨i, hi, _⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ i ∈ S, μ i) ≠ 0 by linarith)
    exact ⟨i, hi⟩
  have hc := poly_mean G hR hB (fun i _ ↦ hn i) hr hb
  rw [mul_sum] at hc
  apply not_lt_of_ge hc
  refine sum_lt_sum_of_nonempty hne fun v hv ↦ ?_
  rw [mul_left_comm (0.596 : ℝ)]
  exact mul_lt_mul_of_pos_left ((ht v hv).strict h hv hn hs)
    (mul_pos (mul_pos (hp v hv) (hr v hv)) (hb v hv))

/-- Small excess over the tangent forces a small first absolute moment. -/
theorem center_small (h : 2 ≤ (H : ℝ)) (hn : ∀ i, 0 ≤ μ i) (hw : ∑ i ∈ X, μ i = 1)
    {t : ι → ℝ} (ht : 0 ≤ ∑ i ∈ X, μ i * t i)
    (ht' : ∑ i ∈ X, μ i * response H (t i) ≤ 1 + 1e-36) :
    ∑ i ∈ X, μ i * |t i| ≤ 4e-18 := by
  have hp (x : ℝ) : |x| ≤ 2e-18 - x + 2e18 * (response H x - 1 - x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      linarith only [response_sq h hx, sq_nonneg (x - 2e-18)]
    rw [abs_of_nonpos hx]
    linarith only [response_tangent (H := H) (by linarith) x]
  have hb : ∑ i ∈ X, μ i * |t i| ≤ (∑ i ∈ X, μ i) * 2e-18 - (∑ i ∈ X, μ i * t i) +
      2e18 * ((∑ i ∈ X, μ i * response H (t i)) - ∑ i ∈ X, μ i - ∑ i ∈ X, μ i * t i) := by
    simp only [sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    linarith only [mul_le_mul_of_nonneg_left (hp (t i)) (hn i)]
  linarith only [hb, hw, ht, ht']

/-- Keep only active rows where both column corrections are small. -/
theorem good_subset (hn : ∀ i, 0 ≤ μ i) (hw : ∑ i ∈ X, μ i = 1)
    {t u : ι → ℝ} (ht : ∑ i ∈ X, μ i * |t i| ≤ 4e-18)
    (hu : ∑ i ∈ X, μ i * |u i| ≤ 4e-18) :
    ∃ S ⊆ X, 0.9999999999 ≤ ∑ i ∈ S, μ i ∧
      ∀ i ∈ S, 0 < μ i ∧ |t i| ≤ 0.000001 ∧ |u i| ≤ 0.000001 := by
  classical
  let S := X.filter fun i ↦ 0 < μ i ∧ |t i| ≤ 0.000001 ∧ |u i| ≤ 0.000001
  refine ⟨S, filter_subset _ _, ?_, fun _ hi ↦ (mem_filter.mp hi).2⟩
  have hh : (∑ i ∈ X, μ i) * 0.000001 ≤ (∑ i ∈ S, μ i) * 0.000001 +
      (∑ i ∈ X, μ i * |t i|) + ∑ i ∈ X, μ i * |u i| := by
    unfold S
    rw [sum_mul, sum_mul, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    have h₁ := mul_nonneg (hn i) (abs_nonneg (t i))
    have h₂ := mul_nonneg (hn i) (abs_nonneg (u i))
    split
    · linarith only [h₁, h₂]
    next hm =>
      rcases (hn i).eq_or_lt with he | hp
      · simp [← he]
      by_cases ha : |t i| ≤ 0.000001
      · have hb : 0.000001 < |u i| := lt_of_not_ge fun hb ↦ hm ⟨hp, ha, hb⟩
        linarith only [h₁, mul_lt_mul_of_pos_left hb hp]
      linarith only [h₂, mul_lt_mul_of_pos_left (lt_of_not_ge ha) hp]
  linarith only [hh, ht, hu, hw]


end TruthMines.DiagonalRamsey.Twin
