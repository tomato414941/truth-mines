module

public import TruthMines.ZetaMultiplicity.ProbeProduct
public import TruthMines.ZetaMultiplicity.RiemannVonMangoldt
import Mathlib.Tactic.Linarith

/-! # Local zero counts from the logarithmic derivative of the completed zeta function -/

@[expose] public noncomputable section

open Complex Filter Metric Set
open scoped Topology Classical

namespace TruthMines.ZetaMultiplicity

variable (K : Type) [Field K] [NumberField K] {N : ℕ} {s : ℂ}

private lemma centered_probe (N : ℕ) (hs : s.re = 3 / 2) :
    probe N s (centeredZeta K) = probe N s poleFactor + probe N s (completedZeta K) := by
  have hp (z) (hz : z ∈ sites s) : z.re ≠ 0 ∧ z.re ≠ 1 := by
    rcases sites_outside hs hz with h | h <;> constructor <;> linarith
  have hn (z) (hz : z ∈ sites s) : z ≠ 0 ∧ z ≠ 1 := by
    constructor <;> rintro rfl <;> simpa using hp _ hz
  have he : ∀ z ∈ sites s, centeredZeta K =ᶠ[𝓝 z] poleFactor * completedZeta K := by
    intro z hz
    filter_upwards [eventually_ne_nhds (hn z hz).1, eventually_ne_nhds (hn z hz).2] with t ht hu
    exact centered_eq K ht hu
  rw [probe_congr N he]
  exact probe_mul N (fun z hz => ⟨poleFactor_analytic z, poleFactor_ne (hp z hz).1 (hp z hz).2⟩)
    fun z hz => ⟨completed_analytic K (hn z hz).1 (hn z hz).2,
      (sites_outside hs hz).elim (completed_left_ne K) (completed_right_ne K)⟩

private lemma finite_probe (hN : 1 ≤ N) (hs : s.re = 3 / 2)
    (S : Finset ℂ) (hS : ∀ z ∈ S, 0 ≤ z.re ∧ z.re ≤ 1) :
    ∃ T : Finset ℂ, S ⊆ T ∧
      ∑ z ∈ T, (vanish (completedZeta K) z : ℝ) * kernel N s z ≤
        probe N s (completedZeta K) + 2 := by
  have ev : ∀ᶠ R : ℝ in atTop, ∀ z ∈ S, z ∈ closedBall (-1 : ℂ) (2 * R) := by
    apply (eventually_all_finset S).mpr
    intro z _
    filter_upwards [eventually_ge_atTop (dist z (-1) / 2)] with R hR
    rw [mem_closedBall]
    linarith
  obtain ⟨R, hc, hp, hR⟩ := (((centered_strip K).probe_estimate hN hs).and
    ((poleFactor_strip.probe_estimate hN hs).and ev)).exists
  let T := (centered_strip K).zeros R ∪ poleFactor_strip.zeros R ∪ S
  have h (z) (hz : z ∈ T) : z ∈ closedBall (-1 : ℂ) (2 * R) ∧ (0 ≤ z.re ∧ z.re ≤ 1) := by
    simp only [T, Finset.mem_union, (centered_strip K).mem_zeros, poleFactor_strip.mem_zeros] at hz
    rcases hz with ((⟨hu, he⟩ | ⟨hu, he⟩) | hz)
    · exact ⟨by rwa [mem_closedBall, dist_comm, dist_eq_norm_sub], (centered_strip K).strip _ he⟩
    · exact ⟨by rwa [mem_closedBall, dist_comm, dist_eq_norm_sub], poleFactor_strip.strip _ he⟩
    · exact ⟨hR z hz, hS z hz⟩
  refine ⟨T, Finset.subset_union_right, ?_⟩
  specialize hc T (Finset.subset_union_left.trans Finset.subset_union_left) h
  specialize hp T (Finset.subset_union_right.trans Finset.subset_union_left) h
  simp only [centered_probe K N hs, vanish_centered, Int.cast_add, add_mul, Finset.sum_add_distrib] at hc
  linarith [(abs_le.mp hc).1, (abs_le.mp hp).2]

private def correction (z : ℂ) : ℝ :=
  |(multiplicity K z : ℝ) - (vanish (completedZeta K) z : ℝ)|

/-- Only the points zero and one can contribute to the pole correction. -/
private lemma corrected_probe (hN : 1 ≤ N) (hs : s.re = 3 / 2) (ht : 2 ≤ |s.im|)
    (S : Finset ℂ) (hS : ∀ z ∈ S, 0 ≤ z.re ∧ z.re ≤ 1) :
    ∃ T : Finset ℂ, S ⊆ T ∧
      ∑ z ∈ T, (multiplicity K z : ℝ) * kernel N s z ≤
        probe N s (completedZeta K) + 2 + (∑ z ∈ ({0, 1} : Finset ℂ), correction K z) * (500 * N) := by
  let P : Finset ℂ := {0, 1}
  obtain ⟨T, hT, hb⟩ := finite_probe K hN hs (P ∪ S) (by
    intro z hz
    simp only [P, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with (rfl | rfl) | hz
    · norm_num
    · norm_num
    · exact hS z hz)
  refine ⟨T, Finset.subset_union_right.trans hT, ?_⟩
  refine le_trans ?_ (add_le_add_left hb _)
  rw [← sub_le_iff_le_add', ← Finset.sum_sub_distrib, Finset.sum_mul]
  have he : P ⊆ T := Finset.subset_union_left.trans hT
  rw [← Finset.sum_subset he (f := fun z => (multiplicity K z : ℝ) * kernel N s z -
    (vanish (completedZeta K) z : ℝ) * kernel N s z) (by
      intro z _ hz
      simp [P] at hz
      rw [mult_eq K _ hz.1 hz.2, sub_self])]
  refine Finset.sum_le_sum fun z hz => ?_
  rw [← sub_mul]
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (kernel_pole N ht (by simpa [P] using hz)) (abs_nonneg _)

/-- Bound the zero mass of any short interval centered at the test height.
The constant is uniform in the degree of the kernel and the height. -/
theorem local_probe (line : ∀ z, multiplicity K z ≠ 0 → z.re = 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ s : ℂ, s.re = 3 / 2 → 2 ≤ |s.im| →
      ∀ S : Finset ℂ, (∀ z ∈ S, multiplicity K z ≠ 0 ∧ N * |s.im - z.im| ≤ 1 / 2) →
      (∑ z ∈ S, (multiplicity K z : ℝ)) * ((N : ℝ) ^ 2 / 4) ≤
        probe N s (completedZeta K) + C * N := by
  let D := ∑ z ∈ ({0, 1} : Finset ℂ), correction K z
  have hd : 0 ≤ D := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨2 + D * 500, by positivity, ?_⟩
  intro N hN s hs ht S hS
  have hS' : ∀ z ∈ S, 0 ≤ z.re ∧ z.re ≤ 1 := by
    intro z hz
    rw [line z (hS _ hz).1]
    norm_num
  obtain ⟨T, hT, hb⟩ := corrected_probe K hN hs ht S hS'
  rw [Finset.sum_mul]
  refine le_trans (b := ∑ z ∈ S, (multiplicity K z : ℝ) * kernel N s z) ?_ ?_
  · exact Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
      (kernel_near hs (line z (hS z hz).1) (hS z hz).2) (by exact_mod_cast multiplicity_nonneg K z)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hT ?_).trans (hb.trans ?_)
  · intro z _ _
    by_cases hz : multiplicity K z = 0
    · simp [hz]
    exact mul_nonneg (by exact_mod_cast multiplicity_nonneg K z) (kernel_nonneg hN hs (line z hz))
  · have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
    unfold D
    linarith

end TruthMines.ZetaMultiplicity
