module

public import TruthMines.Results.ProjectiveChordalCompression.SubspacePurity
import Mathlib.Tactic

/-! The exact reciprocal-rank cost of two nonzero orthogonal supports. -/

@[expose] public section
namespace TruthMines.Results.ProjectiveChordalCompression

private theorem balanced_product_le {p q k : ℕ} (h : p + q = k) :
    (p : ℝ) * q ≤ (k / 2 : ℕ) * (((k + 1) / 2 : ℕ) : ℝ) := by
  let a := k / 2
  let b := (k+1) / 2
  change (p : ℝ)*q ≤ (a : ℝ)*b
  have hab : a + b = k := by dsimp [a,b]; omega
  have hsum : (p : ℝ) + q = (a : ℝ) + b := by exact_mod_cast h.trans hab.symm
  have hab' : a ≤ b := by dsimp [a,b]; omega
  rcases le_or_gt p a with hpa|hpa
  · have hp₁ : (p : ℝ) ≤ a := by exact_mod_cast hpa
    have hp₂ : (p : ℝ) ≤ b := by exact_mod_cast hpa.trans hab'
    nlinarith [mul_nonneg (sub_nonneg.mpr hp₁) (sub_nonneg.mpr hp₂),
      congrArg (fun x : ℝ => (p : ℝ)*x) hsum]
  · have hbp : b ≤ p := by dsimp [a,b] at *; omega
    have hp₁ : (a : ℝ) ≤ p := by exact_mod_cast hpa.le
    have hp₂ : (b : ℝ) ≤ p := by exact_mod_cast hbp
    nlinarith [mul_nonneg (sub_nonneg.mpr hp₁) (sub_nonneg.mpr hp₂),
      congrArg (fun x : ℝ => (p : ℝ)*x) hsum]

theorem reciprocal_rank_sum {p q k : ℕ} (hp : 0<p) (hq : 0<q) (hk : p+q ≤ k) :
    (k : ℝ) / (((k/2 : ℕ) : ℝ) * (((k+1)/2 : ℕ) : ℝ)) ≤
        1 / (p : ℝ) + 1 / (q : ℝ) := by
  let r := k - p
  have hqr : q ≤ r := by dsimp [r]; omega
  have hpr : p + r = k := by dsimp [r]; omega
  have ha : 0 < k/2 := by omega
  have hb : 0 < (k+1)/2 := by omega
  have hr : 0 < r := hq.trans_le hqr
  have hpos : (0:ℝ) < (k/2 : ℕ) * (((k+1)/2 : ℕ) : ℝ) := by positivity
  have hprod := balanced_product_le hpr
  have hsum : (k : ℝ) = p + r := by exact_mod_cast hpr.symm
  have hstep : (k : ℝ) / (((k/2 : ℕ) : ℝ) * (((k+1)/2 : ℕ) : ℝ)) ≤
      (k : ℝ) / ((p : ℝ) * r) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hprod
  refine hstep.trans ?_
  rw [hsum,add_div]
  have hp' : (p : ℝ) ≠ 0 := by positivity
  have hr' : (r : ℝ) ≠ 0 := by positivity
  have he : (p : ℝ) / (p*r) + (r : ℝ) / (p*r) = 1/(p:ℝ) + 1/(r:ℝ) := by
    field_simp
    ring
  rw [he]
  have hi : (1:ℝ)/(r:ℝ) ≤ 1/(q:ℝ) :=
    one_div_le_one_div_of_le (show 0<(q:ℝ) by positivity) (by exact_mod_cast hqr)
  linarith

end TruthMines.Results.ProjectiveChordalCompression
