module

public import TruthMines.FourSquares.PhaseBound
public import TruthMines.FourSquares.Average

/-! Small cube sums with forced positions and exact half density. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.FourSquares

theorem allowance_le {P Y X : ℕ} (d : ℕ) {δ : ℝ} (hp : 0 < P) (hy : 0 < Y)
    (hX : X = 2 * (P * Y)) (hδ : 3 ^ (d+1) * (d+2 : ℝ) ≤ δ * P) :
    ∑ x ∈ interval X, allowance P X d x ≤ δ * (X : ℝ) ^ (d+2) := by
  have hx : 0 < X := by rw [hX]; positivity
  have hh : (1 : ℝ) ≤ 2 * Y := by exact_mod_cast (show 1 ≤ 2 * Y by omega)
  have he : (X : ℝ) = 2 * (P * Y : ℝ) := by exact_mod_cast hX
  refine (sum_allowance d hp hX).trans ?_
  calc
    _ ≤ (X : ℝ) * (3 * (d+1 : ℝ) * (3 * X : ℝ) ^ d) +
        (2 * Y : ℝ) * (3 * X : ℝ) ^ (d+1) := by
      have := dirs_le hx
      gcongr
    _ = ((d+1 : ℝ) + 2 * Y) * (3 ^ (d+1) * (X : ℝ) ^ (d+1)) := by
      rw [mul_pow, mul_pow, pow_succ 3, pow_succ (X : ℝ)]
      ring
    _ ≤ (2 * Y * (d+2 : ℝ)) * (3 ^ (d+1) * (X : ℝ) ^ (d+1)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ (d : ℝ) from by positivity)]
    _ = 3 ^ (d+1) * (d+2 : ℝ) * (2 * Y * (X : ℝ) ^ (d+1)) := by ring
    _ ≤ δ * P * (2 * Y * (X : ℝ) ^ (d+1)) :=
      mul_le_mul_of_nonneg_right hδ (by positivity)
    _ = _ := by
      rw [pow_succ (X : ℝ) (d+1), he]
      ring

theorem partition (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℕ, ∀ {P Y : ℕ}, K < P → 0 < Y →
      let X := 2 * (P * Y)
      ∃ A ⊆ interval X, 2 * #A = X ∧
        cubes X (d+1) (colour A X) ≤ ε * (X : ℝ) ^ (d+2) ∧
        SmallBias A X d ε ∧ SmallBias (interval X \ A) X d ε ∧
        ∀ x ∈ A, ¬ 2 * P ∣ x := by
  obtain ⟨δ,hd,hde,ht⟩ := threshold d he
  obtain ⟨K,hK⟩ := exists_nat_gt (3 ^ (d+1) * (d+2 : ℝ) / δ)
  refine ⟨K, ?_⟩
  intro P Y hP hy
  let X := 2 * (P * Y)
  have hp : 0 < P := by omega
  have hx : 0 < X := by unfold X; positivity
  have hδ : 3 ^ (d+1) * (d+2 : ℝ) ≤ δ * P := by
    rw [mul_comm δ]
    exact ((div_lt_iff₀ hd).mp (hK.trans (show (K : ℝ) < P by exact_mod_cast hP))).le
  obtain ⟨σ,hs⟩ := cube_choice (P*Y) d P
  have hc : cubes X (d+1) (colour (half P σ) X) ≤ δ * (X : ℝ) ^ (d+2) :=
    hs.trans (allowance_le d hp hy rfl hδ)
  obtain ⟨ha,hb⟩ := ht hx hc
  exact ⟨half P σ, half_subset P σ, by rw [half_size],
    hc.trans (mul_le_mul_of_nonneg_right hde (by positivity)), ha, hb, half_avoids P σ⟩

end TruthMines.FourSquares
