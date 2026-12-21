module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace TruthMines.HighGirthEvenCycleInterval

open Finset
open scoped BigOperators

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

def nexts (e : G.Dart) : Finset G.Dart :=
  (univ.filter fun f : G.Dart => f.fst = e.snd).erase e.symm

theorem mem_nexts (e f : G.Dart) :
    f ∈ nexts G e ↔ f.fst = e.snd ∧ f ≠ e.symm := by
  simp [nexts, and_comm]

theorem nexts_card (e : G.Dart) : (nexts G e).card = G.degree e.snd - 1 := by
  unfold nexts
  rw [card_erase_of_mem (by simp), G.dart_fst_fiber_card_eq_degree]

def prevs (f : G.Dart) : Finset G.Dart :=
  (nexts G f.symm).image SimpleGraph.Dart.symm

theorem mem_prevs (e f : G.Dart) : e ∈ prevs G f ↔ f ∈ nexts G e := by
  rw [prevs]
  rw [mem_image]
  constructor
  · rintro ⟨d, hd, rfl⟩
    rw [mem_nexts] at hd ⊢
    simpa [eq_comm, ne_comm] using hd
  · intro h
    refine ⟨e.symm, ?_, by simp⟩
    rw [mem_nexts] at h ⊢
    simpa [eq_comm, ne_comm] using h

theorem prevs_card (f : G.Dart) : (prevs G f).card = G.degree f.fst - 1 := by
  rw [prevs, card_image_of_injective _ SimpleGraph.Dart.symm_involutive.injective, nexts_card]
  rfl

/-- The weight of a single nonbacktracking step, using the middle vertex. -/
def stepWeight (e f : G.Dart) : ℚ :=
  if f ∈ nexts G e then (↑(G.degree f.fst - 1) : ℚ)⁻¹ else 0

theorem step_nonneg (e f : G.Dart) : 0 ≤ stepWeight G e f := by
  unfold stepWeight
  split <;> positivity

theorem step_column_sum_one (hMin : ∀ v, 2 ≤ G.degree v) (f : G.Dart) :
    (∑ e : G.Dart, stepWeight G e f) = 1 := by
  simp only [stepWeight, ← mem_prevs G]
  rw [← sum_filter, filter_univ_mem]
  change (∑ _e ∈ prevs G f, (↑(G.degree f.fst - 1) : ℚ)⁻¹) = 1
  rw [sum_const, nsmul_eq_mul, prevs_card]
  apply mul_inv_cancel₀
  have := hMin f.fst
  exact_mod_cast (by omega : G.degree f.fst - 1 ≠ 0)

theorem step_row_sum_one (hMin : ∀ v, 2 ≤ G.degree v) (e : G.Dart) :
    (∑ f : G.Dart, stepWeight G e f) = 1 := by
  simp only [stepWeight]
  rw [← sum_filter, filter_univ_mem]
  change (∑ f ∈ nexts G e, (↑(G.degree f.fst - 1) : ℚ)⁻¹) = 1
  calc
    _ = ∑ _f ∈ nexts G e, (↑(G.degree e.snd - 1) : ℚ)⁻¹ := by
      apply sum_congr rfl
      intro f hf
      rw [(mem_nexts G e f).mp hf |>.1]
    _ = 1 := by
      rw [sum_const, nsmul_eq_mul, nexts_card]
      apply mul_inv_cancel₀
      have := hMin e.snd
      exact_mod_cast (by omega : G.degree e.snd - 1 ≠ 0)

/-- Probability of seeing the designated bad darts among the next k states,
including the starting state when k is positive. -/
def hitWithin (bad : Finset G.Dart) : ℕ → G.Dart → ℚ
  | 0, _ => 0
  | k + 1, e => if e ∈ bad then 1 else ∑ f : G.Dart, stepWeight G e f * hitWithin bad k f

theorem hit_nonneg (bad : Finset G.Dart) (k : ℕ) (e : G.Dart) :
    0 ≤ hitWithin G bad k e := by
  induction k generalizing e with
  | zero => simp [hitWithin]
  | succ k ih =>
    simp only [hitWithin]
    split
    · positivity
    · exact sum_nonneg fun f _ => mul_nonneg (step_nonneg G e f) (ih f)

/-- A degree-one dart can terminate the walk, but cannot create mass. -/
theorem step_column_sum_le_one (f : G.Dart) :
    (∑ e : G.Dart, stepWeight G e f) ≤ 1 := by
  simp only [stepWeight, ← mem_prevs G]
  rw [← sum_filter, filter_univ_mem]
  rw [sum_const, nsmul_eq_mul, prevs_card]
  by_cases h : G.degree f.fst - 1 = 0
  · simp [h]
  · rw [mul_inv_cancel₀ (by exact_mod_cast h)]

/-- Hitting-mass bound for the walk stopped at dead ends, without a
minimum-degree hypothesis on the extracted induced graph. -/
theorem stopped_hit_total_bound (bad : Finset G.Dart) (k : ℕ) :
    (∑ e : G.Dart, hitWithin G bad k e) ≤ (k : ℚ) * bad.card := by
  induction k with
  | zero => simp [hitWithin]
  | succ k ih =>
    have hs : (∑ e : G.Dart, if e ∈ bad then (1 : ℚ) else 0) = bad.card := by simp
    have hc : (∑ e : G.Dart, ∑ f : G.Dart, stepWeight G e f * hitWithin G bad k f) ≤
        ∑ f : G.Dart, hitWithin G bad k f := by
      rw [sum_comm]
      apply sum_le_sum
      intro f _
      rw [← sum_mul]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (step_column_sum_le_one G f) (hit_nonneg G bad k f)
    calc
      _ ≤ ∑ e : G.Dart,
          ((if e ∈ bad then (1 : ℚ) else 0) + ∑ f : G.Dart, stepWeight G e f * hitWithin G bad k f) := by
        apply sum_le_sum
        intro e _
        by_cases he : e ∈ bad
        · simp only [he, hitWithin, ite_true]
          have hn : 0 ≤ ∑ f : G.Dart, stepWeight G e f * hitWithin G bad k f :=
            sum_nonneg fun f _ => mul_nonneg (step_nonneg G e f) (hit_nonneg G bad k f)
          linarith
        · simp [he, hitWithin]
      _ ≤ _ := by rw [sum_add_distrib, hs, Nat.cast_succ]; linarith


/-- At most four times k times the size of the bad set can have hit
probability above one quarter. -/
theorem high_hit_darts_card (bad : Finset G.Dart) (k : ℕ) :
    (univ.filter fun e => (1 : ℚ) / 4 < hitWithin G bad k e).card ≤ 4 * k * bad.card := by
  let S : Finset G.Dart := univ.filter fun e => (1 : ℚ) / 4 < hitWithin G bad k e
  have hLo : (S.card : ℚ) / 4 ≤ ∑ e ∈ S, hitWithin G bad k e := by
    calc
      _ = ∑ _e ∈ S, (1 : ℚ) / 4 := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := by
        apply sum_le_sum
        intro e he
        exact ((mem_filter.mp he).2 : (1 : ℚ) / 4 < hitWithin G bad k e).le
  have hFull : (∑ e ∈ S, hitWithin G bad k e) ≤ ∑ e : G.Dart, hitWithin G bad k e :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => hit_nonneg G bad k e
  have hUp := stopped_hit_total_bound G bad k
  have h : (S.card : ℚ) ≤ 4 * (k : ℚ) * (bad.card : ℚ) := by linarith
  exact_mod_cast h

end TruthMines.HighGirthEvenCycleInterval
