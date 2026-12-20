module

public import TruthMines.FourSquares.Differences

/-! Pair cancellation for cube sums at a fixed leftmost vertex. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.FourSquares

theorem faces_bound {f : ℕ → ℝ} (hf : ∀ i, |f i| ≤ 1) (h : ℤ) :
    ∀ i, |faces h f i| ≤ 1 := by
  intro i
  rw [faces, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hf i)).trans (hf _)

theorem vertex_abs (X r : ℕ) {f : ℕ → ℝ} (x : ℕ) (hf : ∀ i, |f i| ≤ 1) :
    |atVertex X r f x| ≤ (#(directions X) : ℝ) ^ r := by
  induction r generalizing f with
  | zero => simpa [atVertex] using hf x
  | succ r ih =>
    rw [atVertex, pow_succ']
    apply (abs_sum_le_sum_abs _ _).trans
    convert sum_le_sum (s := directions X) (fun h _ ↦ ih (faces_bound hf h)) using 1
    rw [sum_const, nsmul_eq_mul]

/-- Orient the pair containing x the other way. Only steps of absolute value
at most one can obstruct the cancellation, including the zero step. -/
theorem toggle_vertex (X r x : ℕ) {f g : ℕ → ℝ} (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1)
    (hx : g x = -f x) (he : ∀ i, x + 2 ≤ i → g i = f i) :
    (#(directions X) : ℝ) * (atVertex X r f x + atVertex X r g x) ≤
      6 * r * (#(directions X) : ℝ) ^ r := by
  induction r generalizing f g with
  | zero => simp [atVertex, hx]
  | succ r ih =>
    let S := directions X
    let D : ℝ := #S
    have d0 : 0 ≤ D := by unfold D; positivity
    let E := {h ∈ S | h.natAbs ≤ 1}
    have hE : (#E : ℝ) ≤ 3 := by
      have hh : E ⊆ Icc (-1 : ℤ) 1 := fun h hm ↦ by
        have := (mem_filter.mp hm).2
        rw [mem_Icc]
        omega
      exact_mod_cast (show #E ≤ 3 from (card_le_card hh).trans (by decide))
    rw [atVertex, atVertex, ← sum_add_distrib, mul_sum]
    calc
      _ ≤ ∑ h ∈ S, (6 * r * D ^ r + (if h.natAbs ≤ 1 then 1 else 0) * (2 * D * D ^ r)) := by
        apply sum_le_sum
        intro h _
        by_cases hs : h.natAbs ≤ 1
        · rw [ite_eq_left hs, one_mul]
          have h₁ := (le_abs_self _).trans (vertex_abs X r x (faces_bound hf h))
          have h₂ := (le_abs_self _).trans (vertex_abs X r x (faces_bound hg h))
          apply le_add_of_nonneg_of_le (by positivity)
          rw [show 2 * D * D ^ r = D * (D ^ r + D ^ r) by ring]
          exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) d0
        · rw [ite_eq_right hs, zero_mul, add_zero]
          apply ih (faces_bound hf h) (faces_bound hg h)
          · rw [faces, faces, hx, he _ (by omega), neg_mul]
          · intro i hi
            rw [faces, faces, he i hi, he _ (by omega)]
      _ = D * (6 * r * D ^ r) + (#E : ℝ) * (2 * D * D ^ r) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul, sum_boole]
      _ ≤ D * (6 * r * D ^ r) + 3 * (2 * D * D ^ r) := by gcongr
      _ = _ := by
        change _ = 6 * ((↑(r+1) : ℝ)) * D ^ (r + 1)
        rw [Nat.cast_add, Nat.cast_one, pow_succ]
        ring

theorem cancel_pair (X d x : ℕ) {f g : ℕ → ℝ} (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1)
    (hx : g x = -f x) (he : ∀ i, x + 2 ≤ i → g i = f i) :
    atVertex X (d+1) f x + atVertex X (d+1) g x ≤
      6 * (d+1 : ℝ) * (#(directions X) : ℝ) ^ d := by
  have hh := toggle_vertex X (d+1) x hf hg hx he
  rw [Nat.cast_add, Nat.cast_one, pow_succ', mul_left_comm] at hh
  exact le_of_mul_le_mul_left hh (by rw [card_dirs]; positivity)

end TruthMines.FourSquares
