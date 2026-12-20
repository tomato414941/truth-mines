module

public import TruthMines.Green25.Exchange
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing ball radii and combining dyadic scales

With d = t L², a radius of L times the separation absorbs the buffer
at a cost of exp(2tL). Shrinking the radius by a fraction 1/(8L²)
reduces the volume by a factor at least exp(t/8).
-/

@[expose] public section

open Finset Real

namespace TruthMines.Green25
noncomputable section

variable {X : Type} [Fintype X] {t L d : ℕ}

def labels (t L : ℕ) := 2^(4*t*L)

private theorem buffer_cost {R : ℝ} (hR : 0 < R) (hL : (1:ℝ) ≤ L)
    (hd : d = t*L^2) :
    exp ((t:ℝ)/16) * (R + 2*(R/L))^d ≤ (labels t L : ℝ) * R^d := by
  have hp : (0:ℝ) < L := by linarith
  have hu : 1 + 2/(L:ℝ) ≤ exp (2/L) := by linarith [add_one_le_exp (2/(L:ℝ))]
  rw [show R + 2*(R/L) = (1 + 2/(L:ℝ))*R by field_simp, mul_pow, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pow_pos hR _).le
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu d)
    (exp_pos ((t:ℝ)/16)).le).trans
  rw [← exp_nat_mul, ← exp_add, hd]
  apply (Real.le_log_iff_exp_le (by unfold labels; positivity)).mp
  unfold labels
  push_cast
  rw [log_pow]
  push_cast
  rw [show (t:ℝ) * (L:ℝ)^2 * (2/L) = 2*t*L by field_simp]
  nlinarith only [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α := ℝ) t),
    mul_le_mul_of_nonneg_left log_two_gt_d9.le (show 0 ≤ (t:ℝ)*L by positivity),
    Nat.cast_nonneg (α := ℝ) t]

private theorem inner_cost {R : ℝ} (hR : 0 < R) (hL : (1:ℝ) ≤ L)
    (hd : d = t*L^2) :
    ∃ r : ℝ, 0 ≤ r ∧ R^2 ≤ r^2 + (R/L)^2 / 4 ∧
      exp ((t:ℝ)/16)^2 * r^d ≤ R^d := by
  let a := 1/(8*(L:ℝ)^2)
  have hp : (0:ℝ) < L := by linarith
  have ha : 0 ≤ 1 - a := by
    unfold a
    apply sub_nonneg.mpr
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨(1-a)*R, mul_nonneg ha hR.le, ?_, ?_⟩
  · have he : (R/L)^2 / 4 = 2*a*R^2 := by unfold a; field_simp; ring
    rw [he]
    nlinarith only [sq_nonneg (a*R)]
  have he : 1-a ≤ exp (-a) := by linarith [add_one_le_exp (-a)]
  rw [mul_pow, ← mul_assoc]
  have hh : exp ((t:ℝ)/16)^2 * (1-a)^d ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha he d)
      (sq_nonneg (exp ((t:ℝ)/16)))).trans
    rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, hd]
    push_cast
    rw [show 2*((t:ℝ)/16) + t*(L:ℝ)^2 * -a = 0 by unfold a; field_simp; ring, exp_zero]
  exact mul_le_of_le_one_left (pow_pos hR d).le hh

private theorem scale_coloring (f : X → Space d) (hL : 0 < L)
    (hd : d = t*L^2) {s : ℝ} (hs : 0 < s) :
    ∃ (E : Finset X) (c : X → Fin (labels t L)),
      exp ((t:ℝ)/16) * E.card ≤ 3 * Fintype.card X ∧
      ∀ x y z, x ∉ E → y ∉ E → c x = c y →
        s ≤ dist (f x) (f y) → dist (f x) (f y) ≤ 2*s → f x + f y = f z + f z → z ∈ E := by
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hR : 0 < s*L := by positivity
  obtain ⟨r, hr, h, hw⟩ := inner_cost hR hL' hd
  have hb := buffer_cost hR hL' hd
  rw [mul_div_cancel_right₀ _ (by positivity : (L:ℝ) ≠ 0)] at h hb
  exact one_scale f (by unfold labels; positivity) hs (exp_pos _) hR hr h hb hw

/-- All scales share a single exceptional set. Only pairs whose midpoint
is in the point cloud need to be tested. -/
theorem all_scales (f : X → Space d) (hL : 0 < L) (hd : d = t*L^2)
    (hf : ∀ x y, x ≠ y → 1 ≤ dist (f x) (f y) ∧ dist (f x) (f y) < 2^(2*L)) :
    ∃ (E : Finset X) (c : X → Fin (2*L) → Fin (labels t L)),
      exp ((t:ℝ)/16) * E.card ≤ 6 * L * Fintype.card X ∧
      ∀ x y z, x ∉ E → y ∉ E → x ≠ y → c x = c y → f x + f y = f z + f z → z ∈ E := by
  classical
  choose D b hb hc using fun j : Fin (2*L) =>
    scale_coloring f hL hd (pow_pos (by norm_num : (0:ℝ) < 2) j.val)
  let E := univ.biUnion D
  refine ⟨E, fun x j => b j x, ?_, ?_⟩
  · have hu : (E.card : ℝ) ≤ ∑ j, ((D j).card : ℝ) := by
      exact_mod_cast (show E.card ≤ ∑ j, (D j).card from card_biUnion_le)
    apply (mul_le_mul_of_nonneg_left hu (exp_pos ((t:ℝ)/16)).le).trans
    rw [mul_sum]
    apply (sum_le_sum (fun j _ => hb j)).trans
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)
  · intro x y z hx hy hn he hz
    obtain ⟨h₁,h₂⟩ := hf x y hn
    obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near h₁ (by norm_num : (1:ℝ) < 2)
    have hlt : j < 2*L := by
      by_contra! hle
      exact h₂.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hle).trans hj)
    let i : Fin (2*L) := ⟨j,hlt⟩
    have hu : D i ⊆ E := subset_biUnion_of_mem D (mem_univ i)
    rw [pow_succ'] at hj'
    exact hu (hc i x y z (fun h => hx (hu h)) (fun h => hy (hu h)) (congrFun he i) hj hj'.le hz)

end
end TruthMines.Green25
