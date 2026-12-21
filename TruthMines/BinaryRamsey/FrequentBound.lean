module

public import TruthMines.BinaryRamsey.Parameters
public import TruthMines.BinaryRamsey.Frequent

/-!
# Closing the frequent-label alternative
-/

@[expose] public section

namespace TruthMines.BinaryRamsey

open Finset


variable {ι : Type*} [Fintype ι] [LinearOrder ι] {M : Matrix ι ι (ZMod 2)}
  {S : Finset ι} {d m a : ℕ} {n c : ℝ}

theorem copy_payment {l : ℕ} (h : Large d m) (e : prefixSize m + l = d + a)
    (hn : 0 ≤ n) :
    n ^ (d + a) ≤ 2 ^ fee d a *
      ((n / 2 ^ prefixCost m) ^ prefixSize m * (threshold d m n / 4) ^ l) := by
  have hc := h.cost_le e
  have h4 : threshold d m n / 4 = n / 2 ^ (copyCost d m + 2) := by
    rw [threshold, pow_add, div_div]
    norm_num
  rw [h4]
  calc
    _ = 2 ^ (prefixCost m * prefixSize m + (copyCost d m+2) * l) *
          ((n / 2 ^ prefixCost m) ^ prefixSize m * (n / 2 ^ (copyCost d m + 2)) ^ l) := by
      rw [← e, pow_add n, pow_add (2:ℝ) (prefixCost m * prefixSize m),
        pow_mul (2:ℝ) (prefixCost m), pow_mul (2:ℝ) (copyCost d m+2),
        div_pow, div_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hc) (by positivity)

theorem frequent_bound (hr : M.rank ≤ d) (hz : ∀ i ∈ S, M i i = 0)
    (h : Large d m) (hc : 0 < c) (hsmall : 2*c ≤ 1) (hn : reserve d a ≤ S.card)
    (hm : slack m ^ 3 * S.card ≤ ((popular M.col S (threshold d m S.card)).card : ℝ)) :
    Bound M S d a c := by
  let n : ℝ := S.card
  have hn0 : 0 ≤ n := by unfold n; positivity
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (h.prefix_range.2.trans (Nat.le_add_right d a))
  have hk : 1 ≤ d+a := by have := h.prefix_range; omega
  have hu : 4 ≤ threshold d m n := by
    have hh : (1 : ℝ) ≤ ((d+a : ℕ) : ℝ) := by exact_mod_cast hk
    exact le_trans (by linarith : 4 ≤ (4:ℝ) * ((d+a : ℕ) : ℝ)) (h.threshold_large hn)
  have hl' : 4 * (l : ℝ) ≤ threshold d m n := by
    refine le_trans ?_ (h.threshold_large hn)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (by norm_num)
  have hf := frequent_count (l := l) hr hz hu hl' h.prefix_range.1 (h.prefix_fits hn)
    ((h.prefix_budget hn0).trans hm)
  have hp := (coeff_bounds hc.le d).2.trans hsmall
  have hh := pow_le_one₀ (coeff_pos hc d).le hp (n := a+1)
  rw [← hl] at hf
  unfold Bound
  calc
    _ ≤ usable n d a ^ (d+a) := mul_le_of_le_one_left (pow_nonneg (usable_nonneg _ _ _) _) hh
    _ ≤ n ^ (d+a) := pow_le_pow_left₀ (usable_nonneg _ _ _) (usable_le hn0 _ _) _
    _ ≤ _ := (copy_payment (n := n) h hl.symm hn0).trans
      (mul_le_mul_of_nonneg_left hf (by positivity))

theorem frequent_rows (hr : M.rank ≤ d) (hz : ∀ i ∈ S, M i i = 0)
    (h : Large d m) (hc : 0 < c) (hsmall : 2*c ≤ 1) (hn : reserve d a ≤ S.card)
    (hm : slack m ^ 3 * S.card ≤ ((popular M.row S (threshold d m S.card)).card : ℝ)) :
    Bound M S d a c := by
  have hr' : M.transpose.rank ≤ d := by rw [Matrix.rank_transpose]; exact hr
  have hw := frequent_bound (ι := ιᵒᵈ) (M := M.transpose) (S := S) hr'
    (fun i hi => hz i hi) h hc hsmall hn hm
  unfold Bound at hw ⊢
  erw [cliques_reverse M] at hw
  exact hw

end TruthMines.BinaryRamsey
