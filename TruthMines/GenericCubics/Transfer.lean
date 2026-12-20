module

public import TruthMines.GenericCubics.Transpose
public import TruthMines.GenericCubics.Shrink

/-! Transfer a common small-box bound to the original system, taking a square root only after selecting the orientation. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open Matrix

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
  {L X T U : ℕ} {d : ℝ}

lemma Contracts.transfer {k : ZMod L} {A : Matrix α β ℤ} (hc : Contracts k A X T U)
    (hu : 0 < U) (hd : (#(shrunk k A X T U) : ℝ) ≤ d^2 * (U:ℝ)^Fintype.card β) :
    (#(near k A X T) : ℝ) ≤ 2^Fintype.card β * d^2 * (X:ℝ)^Fintype.card β := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (U:ℝ)^Fintype.card β by positivity)
  have he : (#(near k A X T) : ℝ) * (U:ℝ)^Fintype.card β ≤
      (#(shrunk k A X T U) : ℝ) * (2*(X:ℝ))^Fintype.card β := by
    unfold Contracts at hc
    exact_mod_cast hc
  apply he.trans
  apply (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (2*(X:ℝ))^Fintype.card β)).trans
  rw [mul_pow]
  exact le_of_eq (by ring)

def score (k : ZMod L) (A : Matrix W J ℤ) (X T : ℕ) :=
  Real.sqrt ((#(near k A X T) : ℝ) / (X:ℝ)^18)

def factor := Real.sqrt ((2:ℝ)^18 + 4 * mass J * 2^28)

lemma factor_nn : 0 ≤ factor := Real.sqrt_nonneg _

lemma score_nn (k : ZMod L) (A : Matrix W J ℤ) (X T : ℕ) :
    0 ≤ score k A X T := Real.sqrt_nonneg _

lemma score_sq (k : ZMod L) (A : Matrix W J ℤ) (X T : ℕ) (hx : 0 < X) :
    score k A X T ^ 2 * (X:ℝ)^18 = #(near k A X T) := by
  rw [score,Real.sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]

lemma score_trivial {k : ZMod L} {A : Matrix W J ℤ} (hx : 0 < X) :
    score k A X T ≤ 3^9 := by
  have hc : #(near k A X T) ≤ (3*X)^18 := by
    apply (card_le_card (show near k A X T ⊆ cube X from filter_subset _ _)).trans
    rw [card_cube]
    exact Nat.pow_le_pow_left (by omega) _
  apply (sq_le_sq₀ (score_nn _ _ _ _) (by positivity)).mp
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (X:ℝ)^18 by positivity)
  rw [score_sq _ _ _ _ hx,← pow_mul,show 9*2=18 by decide,← mul_pow]
  exact_mod_cast hc

lemma score_bound [NeZero L] (p : Period X T L) (hu : 0 < U) (hu' : U ≤ X)
    {k : ZMod L} {A : Matrix W J ℤ} (hd : 0 ≤ d)
    (ha : (#(shrunk k A X T U) : ℝ) ≤ d^2 * (U:ℝ)^18)
    (hb : (#(shrunk k Aᵀ X T U) : ℝ) ≤ d^2 * (U:ℝ)^28) :
    score k A X T ≤ factor * d := by
  have hx := p.x
  have hm := mass_pos J
  apply (sq_le_sq₀ (score_nn _ _ _ _) (mul_nonneg factor_nn hd)).mp
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (X:ℝ)^18 by positivity)
  rw [score_sq _ _ _ _ hx,mul_pow,factor,Real.sq_sqrt (by positivity),add_mul,add_mul]
  rcases shrink_either p (by decide) (by decide) hu hu' k A with h|h
  · exact (h.transfer hu ha).trans (le_add_of_nonneg_right (by positivity))
  apply le_add_of_nonneg_of_le (by positivity)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (X:ℝ)^28 by positivity)
  apply (transpose_bound p (by decide) (by decide) k A).trans
  have hh : (#(near k Aᵀ X T):ℝ) ≤ 2^28 * d^2 * (X:ℝ)^28 := h.transfer hu hb
  change 4 * mass J * (#(near k Aᵀ X T):ℝ) * (X:ℝ)^18 ≤ _
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ 4 * mass J)) (by positivity : 0 ≤ (X:ℝ)^18)).trans
  exact le_of_eq (by ring)

end TruthMines.GenericCubics
