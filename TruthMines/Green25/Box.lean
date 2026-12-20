module

public import TruthMines.Green25.Scales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integral midpoints in a digit box

One extra parity bit per digit ensures that every same-colored pair has
a coordinatewise integral midpoint. The digit encoding then takes the
midpoint identity to an identity of ordinary integers.
-/

@[expose] public section

open Finset Real

namespace TruthMines.Green25
noncomputable section

abbrev Box (L d : ℕ) := Fin d → Fin (2^L)
abbrev Palette (t L d : ℕ) := (Fin d → Bool) × (Fin (2*L) → Fin (labels t L))

variable {t L d : ℕ}

theorem palette_size (hd : d = t*L^2) :
    Fintype.card (Palette t L d) = 2^(9*d) := by
  unfold Palette
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun]
  rw [Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  unfold labels
  rw [← pow_mul, ← pow_add]
  rw [hd]
  congr 1
  ring

private def point (x : Box L d) : Space d := WithLp.toLp 2 fun i => ((x i).val : ℝ)

private theorem distances (hL : 0 < L) (hd : d ≤ 2^L) (x y : Box L d) (hne : x ≠ y) :
    1 ≤ dist (point x) (point y) ∧ dist (point x) (point y) < 2^(2*L) := by
  constructor
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    refine le_trans ?_ (PiLp.dist_apply_le (point x) (point y) i)
    change 1 ≤ dist ((x i).val : ℝ) ((y i).val : ℝ)
    rw [Real.dist_eq]
    rcases lt_or_gt_of_ne (show (x i).val ≠ (y i).val from fun h => hi (Fin.ext h)) with h | h
    · have h' : ((x i).val : ℝ) + 1 ≤ (y i).val := by exact_mod_cast h
      linarith [neg_le_abs (((x i).val : ℝ) - (y i).val)]
    · have h' : ((y i).val : ℝ) + 1 ≤ (x i).val := by exact_mod_cast h
      linarith [le_abs_self (((x i).val : ℝ) - (y i).val)]
  · have hb (i : Fin d) : dist ((x i).val : ℝ) ((y i).val : ℝ) ≤ (2:ℝ)^L := by
      have hx : ((x i).val : ℝ) < 2^L := by exact_mod_cast (x i).isLt
      have hy : ((y i).val : ℝ) < 2^L := by exact_mod_cast (y i).isLt
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (x i).val,
        Nat.cast_nonneg (α := ℝ) (y i).val]
    have hu : dist (point x) (point y)^2 < ((2:ℝ)^(2*L))^2 := by
      rw [EuclideanSpace.dist_sq_eq]
      apply lt_of_le_of_lt (sum_le_sum (s := univ) (fun i _ =>
        pow_le_pow_left₀ dist_nonneg (hb i) 2))
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm 2 L, pow_mul,
        pow_two (((2:ℝ)^L)^2)]
      apply mul_lt_mul_of_pos_right _ (by positivity)
      have hd' : (d:ℝ) ≤ 2^L := by exact_mod_cast hd
      have hl := one_lt_pow₀ (by norm_num : (1:ℝ) < 2) hL.ne'
      nlinarith
    nlinarith [dist_nonneg (x := point x) (y := point y), pow_pos (by norm_num : (0:ℝ)<2) (2*L)]

private def halfDigit {B : ℕ} (x y : Fin B) : Fin B :=
  ⟨(x.val + y.val) / 2, by omega⟩

theorem box_coloring (hL : 0 < L) (hd : d = t*L^2) (hu : d ≤ 2^L) :
    ∃ (E : Finset (Box L d)) (c : Box L d → Palette t L d),
      exp ((t:ℝ)/16) * E.card ≤ 6 * L * (↑(2^L : ℕ) : ℝ)^d ∧
      ∀ x y, x ∉ E → y ∉ E → x ≠ y → c x = c y →
        ∃ z ∈ E, (finFunctionFinEquiv x).val + (finFunctionFinEquiv y).val =
          2 * (finFunctionFinEquiv z).val := by
  obtain ⟨E, b, hb, hc⟩ := all_scales point hL hd (distances hL hu)
  let c : Box L d → Palette t L d := fun x => (fun i => decide ((x i).val % 2 = 0), b x)
  refine ⟨E, c, by simpa [Box] using hb, ?_⟩
  intro x y hx hy hn he
  let z := fun i => halfDigit (x i) (y i)
  have hz (i) : (x i).val + (y i).val = (z i).val + (z i).val := by
    have hp := congrFun (congrArg Prod.fst he) i
    simp only [c, decide_eq_decide] at hp
    dsimp [z, halfDigit]
    omega
  have hm : point x + point y = point z + point z := by
    ext i
    change ((x i).val : ℝ) + (y i).val = (z i).val + (z i).val
    exact_mod_cast hz i
  refine ⟨z, hc x y z hx hy hn (congrArg Prod.snd he) hm, ?_⟩
  rw [finFunctionFinEquiv_apply, finFunctionFinEquiv_apply, finFunctionFinEquiv_apply,
    ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← add_mul, hz, ← two_mul, mul_assoc]

end
end TruthMines.Green25
