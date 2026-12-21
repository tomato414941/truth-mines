module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace TruthMines.HighGirthEvenCycleInterval

open Finset
open scoped BigOperators

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

def cutCount (A B : Finset V) : ℕ :=
  ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else 0

omit [Fintype V] [DecidableEq V] in
theorem cutCount_comm (A B : Finset V) : cutCount G A B = cutCount G B A := by
  unfold cutCount
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  by_cases h : G.Adj x y
  · simp [h, h.symm]
  · have hh : ¬ G.Adj y x := fun hh => h hh.symm
    simp [h, hh]

omit [Fintype V] in
theorem cutCount_union_left {A B : Finset V} (h : Disjoint A B) (C : Finset V) :
    cutCount G (A ∪ B) C = cutCount G A C + cutCount G B C := by
  simp only [cutCount, sum_union h]

omit [Fintype V] in
theorem cutCount_union_right {A B : Finset V} (h : Disjoint A B) (C : Finset V) :
    cutCount G C (A ∪ B) = cutCount G C A + cutCount G C B := by
  rw [cutCount_comm G C _, cutCount_union_left G h, cutCount_comm G A C, cutCount_comm G B C]

def boundaryCount (A : Finset V) : ℕ := cutCount G A (univ \ A)

theorem boundaryCount_split {A B : Finset V} (hd : Disjoint A B) :
    boundaryCount G A + boundaryCount G B = boundaryCount G (A ∪ B) + 2 * cutCount G A B := by
  let C := (univ : Finset V) \ (A ∪ B)
  have hA : B ∪ C = (univ : Finset V) \ A := by
    ext x
    have hxy : ¬(x ∈ A ∧ x ∈ B) := fun h => (disjoint_left.mp hd) h.1 h.2
    simp only [C, mem_union, mem_sdiff, mem_univ, true_and]
    grind
  have hB : A ∪ C = (univ : Finset V) \ B := by
    ext x
    have hxy : ¬(x ∈ A ∧ x ∈ B) := fun h => (disjoint_left.mp hd) h.1 h.2
    simp only [C, mem_union, mem_sdiff, mem_univ, true_and]
    grind
  have hdA : Disjoint A C := disjoint_left.mpr fun _ hx hc =>
    (mem_sdiff.mp hc).2 (mem_union.mpr (Or.inl hx))
  have hdB : Disjoint B C := disjoint_left.mpr fun _ hx hc =>
    (mem_sdiff.mp hc).2 (mem_union.mpr (Or.inr hx))
  unfold boundaryCount
  rw [← hA, ← hB, cutCount_union_right G hdB, cutCount_union_right G hdA]
  change _ = cutCount G (A ∪ B) C + _
  rw [cutCount_union_left G hd, cutCount_comm G B A]
  omega

private theorem log2_mono_local {a b : ℕ} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases ha : a = 0
  · simp [ha]
  have hb : b ≠ 0 := by omega
  exact (Nat.le_log2 hb).2 ((Nat.log2_self_le ha).trans h)

private def numerator (α : ℚ) (S : Finset V) : ℚ :=
  (boundaryCount G S : ℚ) + 2 * α * (S.card : ℚ) * (S.card.log2 : ℚ)

/-- Extract a nonempty induced expanding shore with few original crossing edges.
The potential minimizer substitutes for an explicit recursive partition. -/
theorem exists_expanding_shore [Nonempty V] (α : ℚ) (hα : 0 < α) :
    ∃ U : Finset V, U.Nonempty ∧
      (boundaryCount G U : ℚ) ≤ 2 * α * (Fintype.card V).log2 * U.card ∧
      ∀ A : Finset V, A ⊆ U → 2 * A.card ≤ U.card →
        α * A.card ≤ (cutCount G A (U \ A) : ℚ) := by
  let F := (univ : Finset (Finset V)).filter fun S => S.Nonempty
  let val (S : Finset V) : ℚ := numerator G α S / (S.card : ℚ)
  have hF : F.Nonempty := ⟨univ, by simp [F]⟩
  obtain ⟨U, hUF, hMin⟩ := F.exists_min_image val hF
  have hU : U.Nonempty := (mem_filter.mp hUF).2
  have hMin' (S : Finset V) (hS : S.Nonempty) :
      val U * (S.card : ℚ) ≤ numerator G α S := by
    have hc : 0 < (S.card : ℚ) := by exact_mod_cast card_pos.mpr hS
    exact (le_div_iff₀ hc).1 (hMin S (by simp [F, hS]))
  have hUq : 0 < (U.card : ℚ) := by exact_mod_cast card_pos.mpr hU
  have hValU : val U * (U.card : ℚ) = numerator G α U :=
    div_mul_cancel₀ _ (ne_of_gt hUq)
  refine ⟨U, hU, ?_, ?_⟩
  · have hcard : 0 < (Fintype.card V : ℚ) := by exact_mod_cast Fintype.card_pos
    have hc0 : val U ≤ 2 * α * (Fintype.card V).log2 := by
      have hb := hMin' (univ : Finset V) univ_nonempty
      have hzero : boundaryCount G (univ : Finset V) = 0 := by simp [boundaryCount, cutCount]
      simp only [card_univ, numerator, hzero, Nat.cast_zero, zero_add] at hb
      by_contra! hn
      have hn' := mul_lt_mul_of_pos_right hn hcard
      linarith
    have hh := mul_le_mul_of_nonneg_right hc0 hUq.le
    rw [hValU, numerator] at hh
    linarith [show 0 ≤ 2 * α * (U.card : ℚ) * (U.card.log2 : ℚ) by positivity]
  · intro A hAU hAcard
    by_contra! hCross
    have haN : 0 < A.card := by
      by_contra! hn
      have ha0 : A.card = 0 := by omega
      rw [ha0, Nat.cast_zero, mul_zero] at hCross
      exact (not_lt_of_ge (Nat.cast_nonneg _)) hCross
    let B := U \ A
    have hAB : A ∪ B = U := union_sdiff_of_subset hAU
    have hdAB : Disjoint A B := disjoint_sdiff
    have hcard : A.card + B.card = U.card := by rw [← hAB, card_union_of_disjoint hdAB]
    have hbN : 0 < B.card := by omega
    have hlogA : A.card.log2 + 1 ≤ U.card.log2 := by
      rw [← Nat.log2_two_mul (ne_of_gt haN)]
      exact log2_mono_local hAcard
    have hlogB : B.card.log2 ≤ U.card.log2 := log2_mono_local (by omega)
    have hlog : A.card * A.card.log2 + B.card * B.card.log2 + A.card ≤ U.card * U.card.log2 := by
      have hA' := Nat.mul_le_mul_left A.card hlogA
      have hB' := Nat.mul_le_mul_left B.card hlogB
      rw [Nat.mul_add, Nat.mul_one] at hA'
      calc
        _ ≤ A.card * U.card.log2 + B.card * U.card.log2 := by omega
        _ = _ := by rw [← Nat.add_mul, hcard]
    have hcR : (A.card : ℚ) + (B.card : ℚ) = U.card := by exact_mod_cast hcard
    have hlR : (A.card : ℚ) * A.card.log2 + (B.card : ℚ) * B.card.log2 + A.card
         ≤ (U.card : ℚ) * U.card.log2 := by exact_mod_cast hlog
    have hBound : (boundaryCount G A : ℚ) + boundaryCount G B =
        (boundaryCount G U : ℚ) + 2 * cutCount G A B := by
      have he := boundaryCount_split G hdAB
      rw [hAB] at he
      exact_mod_cast he
    have hLo : numerator G α U ≤ numerator G α A + numerator G α B := by
      rw [← hValU, ← hcR, mul_add]
      exact add_le_add (hMin' A (card_pos.mp haN)) (hMin' B (card_pos.mp hbN))
    have hLess : numerator G α A + numerator G α B < numerator G α U := by
      unfold numerator
      have hCost := mul_le_mul_of_nonneg_left hlR (show 0 ≤ 2 * α by positivity)
      change (cutCount G A B : ℚ) < α * A.card at hCross
      linarith
    exact (not_lt_of_ge hLo) hLess

def localDegree (S : Finset V) (v : V) : ℕ :=
  (S.filter fun w => G.Adj v w).card

omit [Fintype V] [DecidableEq V] in
theorem cutCount_eq_sum_localDegree (A B : Finset V) :
    cutCount G A B = ∑ v ∈ A, localDegree G B v := by
  unfold cutCount localDegree
  apply sum_congr rfl
  intro v _
  simpa using (sum_filter (s := B) (fun w => G.Adj v w) (fun _ => (1 : ℕ))).symm

theorem localDegree_complement (S : Finset V) (v : V) :
    localDegree G S v + localDegree G (univ \ S) v = G.degree v := by
  have h := cutCount_union_right G (disjoint_sdiff (s := S) (t := univ)) ({v} : Finset V)
  rw [union_sdiff_of_subset (subset_univ S)] at h
  rw [cutCount_eq_sum_localDegree, cutCount_eq_sum_localDegree, cutCount_eq_sum_localDegree] at h
  simp only [sum_singleton] at h
  have hc : localDegree G univ v = G.degree v := by
    unfold localDegree
    congr 1
    exact G.neighborFinset_eq_filter.symm
  rw [hc] at h
  exact h.symm

theorem three_degree_bad_card_le_boundary (hMin : ∀ v, 3 ≤ G.degree v) (S : Finset V) :
    (S.filter fun v => localDegree G S v < 3).card ≤ boundaryCount G S := by
  have hc := sum_filter (s := S) (fun v => localDegree G S v < 3) (fun _ => (1 : ℕ))
  simp [sum_const] at hc
  rw [hc, boundaryCount, cutCount_eq_sum_localDegree]
  apply sum_le_sum
  intro v _
  have hd := localDegree_complement G S v
  have hv := hMin v
  split <;> omega

theorem three_degree_sum_le_local_plus_boundary (hMin : ∀ v, 3 ≤ G.degree v) (S : Finset V) :
    3 * S.card ≤ cutCount G S S + boundaryCount G S := by
  simp only [boundaryCount, cutCount_eq_sum_localDegree, ← sum_add_distrib,
    localDegree_complement]
  calc
    _ = ∑ _v ∈ S, (3 : ℕ) := by simp [sum_const, mul_comm]
    _ ≤ _ := sum_le_sum fun v _ => hMin v


omit [Fintype V] [DecidableEq V] in
theorem degree_induce_eq_localDegree (S : Finset V) (v : ↥S) :
    (G.induce (S : Set V)).degree v = localDegree G S v.1 := by
  let H : SimpleGraph ↥S := G.induce (S : Set V)
  let e : ↥(H.neighborSet v) ≃ ↥(S.filter fun w => G.Adj v.1 w) :=
    { toFun := fun x => ⟨x.1.1, mem_filter.mpr ⟨x.1.2, x.2⟩⟩
      invFun := fun y => ⟨⟨y.1, (mem_filter.mp y.2).1⟩, (mem_filter.mp y.2).2⟩
      left_inv := fun x => Subtype.ext (Subtype.ext rfl)
      right_inv := fun y => Subtype.ext rfl }
  calc
    _ = Fintype.card ↥(H.neighborSet v) := (H.card_neighborSet_eq_degree v).symm
    _ = Fintype.card ↥(S.filter fun w => G.Adj v.1 w) := Fintype.card_congr e
    _ = _ := Fintype.card_coe _



end TruthMines.HighGirthEvenCycleInterval
