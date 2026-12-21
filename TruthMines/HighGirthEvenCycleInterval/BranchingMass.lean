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

private theorem two_elements_le_twice_mean {X : Type*} [DecidableEq X]
    (S : Finset X) (F : X → ℚ) (hS : 2 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ F a + F b ≤ 2 * ((∑ x ∈ S, F x) / S.card) := by
  have hSn : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨a, ha, hMinA⟩ := S.exists_min_image F hSn
  have hEr : (S.erase a).card = S.card - 1 := card_erase_of_mem ha
  have hEn : (S.erase a).Nonempty := card_pos.mp (by omega)
  obtain ⟨b, hb, hMinB⟩ := (S.erase a).exists_min_image F hEn
  refine ⟨a, ha, b, mem_of_mem_erase hb, (ne_of_mem_erase hb).symm, ?_⟩
  have hq : 0 < (S.card : ℚ) := by exact_mod_cast card_pos.mpr hSn
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hq).2
  have hLower : ((S.erase a).card : ℚ) * F b ≤ ∑ x ∈ S.erase a, F x := by
    calc
      _ = ∑ _x ∈ S.erase a, F b := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun x hx => hMinB x hx
  have hCount : ((S.erase a).card : ℚ) + 1 = S.card := by exact_mod_cast (show _ from by omega : (S.erase a).card + 1 = S.card)
  have hSplit : (∑ x ∈ S.erase a, F x) + F a = ∑ x ∈ S, F x := sum_erase_add _ _ ha
  have h2 : (2 : ℚ) ≤ S.card := by exact_mod_cast hS
  have hH := mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr (hMinA b (mem_of_mem_erase hb)))
  rw [eq_sub_of_add_eq hCount] at hLower
  nlinarith

theorem expectation_eq_successor_mean (e : G.Dart) (F : G.Dart → ℚ) :
    (∑ f : G.Dart, stepWeight G e f * F f) =
      (∑ f ∈ nexts G e, F f) / (nexts G e).card := by
  simp only [stepWeight, ite_mul, zero_mul, ← sum_filter, filter_univ_mem]
  calc
    _ = ∑ f ∈ nexts G e, (↑(G.degree e.snd - 1) : ℚ)⁻¹ * F f := by
      refine sum_congr rfl fun f hf => ?_
      rw [(mem_nexts G e f).mp hf |>.1]
    _ = _ := by rw [← mul_sum, nexts_card, div_eq_mul_inv, mul_comm]

/-- An edge-indexed binary exploration with a counted number of full
depth leaves. Injectivity as a graph tree is a separate girth argument. -/
inductive BinaryBranches (bad : Finset G.Dart) : ℕ → G.Dart → ℕ → Prop
  | leaf (e) : BinaryBranches bad 0 e 1
  | blocked (k e) (he : e ∈ bad) : BinaryBranches bad (k + 1) e 0
  | fork (k e f g n m)
      (he : e ∉ bad) (hf : f ∈ nexts G e) (hg : g ∈ nexts G e) (hfg : f ≠ g)
      (Tf : BinaryBranches bad k f n) (Tg : BinaryBranches bad k g m) :
      BinaryBranches bad (k + 1) e (n + m)

/-- Choosing the two successors with the least hitting probability
realizes at least the binary leaf count predicted by survival. -/
theorem exists_binary_branches_of_hit (bad : Finset G.Dart)
    (hBad : ∀ e : G.Dart, G.degree e.snd ≤ 2 → e ∈ bad) (k : ℕ) (e : G.Dart) :
    ∃ n : ℕ, BinaryBranches G bad k e n ∧
      (2 : ℚ)^k * (1 - hitWithin G bad k e) ≤ n := by
  induction k generalizing e with
  | zero => exact ⟨1, .leaf e, by simp [hitWithin]⟩
  | succ k ih =>
    by_cases he : e ∈ bad
    · exact ⟨0, .blocked k e he, by simp [hitWithin, he]⟩
    · have hd : 3 ≤ G.degree e.snd := by
        by_contra! hh
        exact he (hBad e (by omega))
      have hS : 2 ≤ (nexts G e).card := by rw [nexts_card]; omega
      obtain ⟨f, hf, g, hg, hfg, hMean⟩ :=
        two_elements_le_twice_mean (nexts G e) (hitWithin G bad k) hS
      obtain ⟨n, hn, hN⟩ := ih f
      obtain ⟨m, hm, hM⟩ := ih g
      refine ⟨n + m, .fork k e f g n m he hf hg hfg hn hm, ?_⟩
      have hs : 2 * (1 - hitWithin G bad (k + 1) e) ≤
          (1 - hitWithin G bad k f) + (1 - hitWithin G bad k g) := by
        simp only [hitWithin, he, ite_false, expectation_eq_successor_mean]
        linarith
      have hPow := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (2 : ℚ)^k)
      rw [pow_succ, Nat.cast_add]
      linarith

theorem binary_branches_three_quarters (bad : Finset G.Dart)
    (hBad : ∀ e : G.Dart, G.degree e.snd ≤ 2 → e ∈ bad) (k : ℕ) (e : G.Dart)
    (hHit : hitWithin G bad k e ≤ 1 / 4) :
    ∃ n : ℕ, BinaryBranches G bad k e n ∧ 3 * 2 ^ k ≤ 4 * n := by
  obtain ⟨n, hn, hN⟩ := exists_binary_branches_of_hit G bad hBad k e
  refine ⟨n, hn, ?_⟩
  have hSurvive : (3 : ℚ) / 4 ≤ 1 - hitWithin G bad k e := by linarith
  have hL := mul_le_mul_of_nonneg_left hSurvive (by positivity : 0 ≤ (2 : ℚ)^k)
  have h : (3 : ℚ) * 2 ^ k ≤ 4 * (n : ℚ) := by linarith
  exact_mod_cast h

end TruthMines.HighGirthEvenCycleInterval
