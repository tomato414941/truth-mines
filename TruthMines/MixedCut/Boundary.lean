module

public import TruthMines.MixedCut.Pair

/-!
# Averaging pairs with a fixed total weight detects one boundary layer
-/

@[expose] public section

noncomputable section

namespace TruthMines.MixedCut

open Finset

open scoped BigOperators

variable {n : ℕ} {ω : ℂ}

/-- Squaring the boundary mass allows a character of just one fixed order.
If both accepted weights are at least u and sum to 2u both must equal u. -/
theorem boundary_mass (hw : Fifth ω) (E : Point n → Prop) [DecidablePred E]
    (u : ℕ) (hz : ∀ x, E x → u ≤ x.card) :
    ‖pairs ω u E‖ =
      (((univ.filter fun x => E x ∧ x.card = u).card:ℝ) / 2^n)^2 := by
  let F := fun x => bit (E x ∧ x.card = u)
  have he : ∀ x z, pairTerm ω u E x z = F x * F z * ω^u := by
    intro x z
    by_cases h : E x ∧ E z
    · have hx := hz x h.1
      have hy := hz z h.2
      by_cases ha : x.card + z.card = 2*u
      · have h1 : x.card = u := by omega
        have h2 : z.card = u := by omega
        simp [pairTerm, bit, F, h.1, h.2, h1, h2, two_mul]
      · by_cases h1 : x.card = u
        · have h2 : z.card ≠ u := by omega
          simp only [pairTerm, bit, F, ha, h2, and_false, ↓reduceIte, zero_mul, mul_zero]
        · simp [pairTerm, bit, F, h1, ha]
    · by_cases hx : E x
      · have hy : ¬E z := fun he => h ⟨hx, he⟩
        simp [pairTerm, bit, F, hy]
      · simp [pairTerm, bit, F, hx]
  have hp : pairs ω u E = (𝔼 x, F x)^2 * ω^u := by
    unfold pairs
    simp only [he, ← expect_mul, ← mul_expect, sq]
  rw [hp, norm_mul, norm_pow, norm_pow, hw.unit, one_pow, mul_one]
  unfold F
  rw [mean_bit, norm_div, card_point, Nat.cast_pow, Nat.cast_ofNat, norm_pow,
    Complex.norm_ofNat, Complex.norm_natCast]

def miss (E G : Point n → Prop) [DecidablePred E] [DecidablePred G] (x : Point n) : ℝ :=
  if E x ↔ G x then 0 else 1

theorem miss_le (E G : Point n → Prop) [DecidablePred E] [DecidablePred G]
    (u : ℕ) (hw : Fifth ω) (x z : Point n) :
    ‖pairTerm ω u E x z - pairTerm ω u G x z‖ ≤ miss E G x + miss E G z := by
  unfold pairTerm
  rw [← sub_mul, ← mul_sub, norm_mul, norm_pow, hw.unit, one_pow, mul_one, norm_mul]
  apply (mul_le_mul_of_nonneg_right (bit_bound _) (norm_nonneg _)).trans
  rw [one_mul]
  by_cases e : E x <;> by_cases g : G x <;> by_cases e' : E z <;> by_cases g' : G z <;>
    norm_num [miss, bit, e, g, e', g']

theorem pair_stable (E G : Point n → Prop) [DecidablePred E] [DecidablePred G]
    (u : ℕ) (hw : Fifth ω) :
    ‖pairs ω u E‖ ≤ ‖pairs ω u G‖ + 2 * (𝔼 x, miss E G x) := by
  have he : ‖pairs ω u E - pairs ω u G‖ ≤ 2 * (𝔼 x, miss E G x) := by
    unfold pairs
    simp only [← expect_sub_distrib]
    apply (mean_norm _).trans
    have h : (𝔼 x, 𝔼 z, (miss E G x + miss E G z)) = 2 * (𝔼 x, miss E G x) := by
      simp only [expect_add_distrib, Fintype.expect_const, two_mul]
    rw [← h]
    exact expect_le_expect fun x _ => (mean_norm _).trans
      (expect_le_expect fun z _ => miss_le E G u hw x z)
  calc
    _ = ‖pairs ω u G + (pairs ω u E - pairs ω u G)‖ := by rw [add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl he)


end TruthMines.MixedCut
