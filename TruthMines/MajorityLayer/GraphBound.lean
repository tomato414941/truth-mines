module

public import TruthMines.MajorityLayer.Gluing

/-!
# Quantitative graph bound

At scale b there are b^322 controls and b^20608 possibilities per register.
In the geometric calculation the exponent saved on the diagonal is one.
-/

@[expose] public section

namespace TruthMines.MajorityLayer

open Fintype

variable {K H X B C : Type} [Field K] [NeZero (2 : K)] [Fintype H] [Fintype X]
  [Fintype B] [Fintype C] [AddCommGroup H] [Module Bit H] [AddCommGroup X] [Module Bit X]
  [AddCommGroup B] [Module Bit B] [AddCommGroup C] [Module Bit C]
  {T : Triangle K} {R : Rectangle K}

private lemma from_copy {g c b s : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b)
    (h : g ^ 322 ≤ c ^ 322 * (b ^ 41538) ^ 32)
    (hu : c ≤ (s ^ 2 + 1) * b ^ 37409) :
    g * b ≤ (s ^ 2 + 1) * b ^ 41538 := by
  have hh : g ≤ c * b ^ 4128 := by
    apply le_of_pow_le_pow_left₀ (by decide : 322 ≠ 0) (by positivity)
    rw [mul_pow, ← pow_mul]
    rw [← pow_mul] at h
    exact h
  calc
    _ ≤ ((s ^ 2 + 1) * b ^ 37409 * b ^ 4128) * b :=
      mul_le_mul_of_nonneg_right
        (hh.trans (mul_le_mul_of_nonneg_right hu (by positivity))) hb
    _ = _ := by rw [mul_assoc (s ^ 2 + 1), ← pow_add, mul_assoc, ← pow_succ]

private lemma sum_cost {b : ℝ} (hb : 1 ≤ b) (s : ℝ) :
    s ^ 2 * b ^ 37409 + (b ^ 322 * b ^ 322) * b ^ 36608 ≤ (s ^ 2 + 1) * b ^ 37409 := by
  rw [add_mul, one_mul, ← pow_add, ← pow_add]
  exact add_le_add_right (pow_le_pow_right₀ hb (by decide)) _

theorem graph_bound (laws : PlanarLaws T R) {s b : ℕ} (hb : 1 ≤ b)
    (hH : card H = b ^ 322) (hX : card X = b ^ 20608)
    (hB : card B = b ^ 20608) (hC : card C = b ^ 41216)
    {p : H × X → B → C} {f : H × X → B → C → K}
    (hp : FiberInjective p) (hl : LeftBound p (b ^ 36064))
    (hf : PhaseSum s (fun v : (H × X) × B × C => f v.1 v.2.1 v.2.2))
    (hs : Supported p f)
    (S : Finset ((H × X) × B)) (hw : ∀ x ∈ S, f x.1 x.2 (p x.1 x.2) ≠ 0) :
    S.card * b ≤ (s ^ 2 + 1) * card ((H × X) × B) := by
  have hb' : 1 ≤ (b : ℝ) := by exact_mod_cast hb
  have hsize : (card (H × X) : ℝ) * card B = (b : ℝ) ^ 41538 := by
    rw [card_prod, hH, hX, hB, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      ← pow_add, ← pow_add]
  have hg : R (glue f f) ≤ (s : ℝ) ^ 2 * (b : ℝ) ^ 37409 := by
    apply glued_phases laws hf (by positivity)
    rw [hsize, hC, Nat.cast_pow, ← pow_mul, ← pow_add, ← pow_mul]
  have hd (i : H × H) : R (subtractPair f i) ≤ (b : ℝ) ^ 36608 := by
    apply le_of_pow_le_pow_left₀ (by decide : 322 ≠ 0) (by positivity)
    refine (subtract_bound laws hs hl i).trans ?_
    rw [hX,hB, Nat.cast_pow, Nat.cast_pow, ← pow_add, ← pow_mul, ← pow_mul,
      ← pow_add, ← pow_mul]
  have ho := rectangle_sum laws _ _ hd
  rw [card_prod, hH, Nat.cast_mul, Nat.cast_pow] at ho
  let w (a : H × X) (y : B) := f a y (p a y)
  have hi : R (crossing w) ≤ ((s : ℝ)^2 + 1) * (b : ℝ) ^ 37409 := by
    unfold w
    rw [glue_crossing hp hs]
    exact (laws.add_le _ _).trans ((add_le_add hg ho).trans (sum_cost hb' _))
  have hlo := crossing_price laws w S hw
  rw [hsize] at hlo
  have hz := from_copy (laws.rectangle_nonneg _) (by positivity) hlo hi
  rw [← hsize] at hz
  rw [card_prod]
  exact_mod_cast hz

end TruthMines.MajorityLayer
