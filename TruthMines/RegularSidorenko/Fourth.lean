module

public import TruthMines.RegularSidorenko.Completion

/-!
# Verifying strict contraction in degree four

The test for the centered kernel uses only integer powers. With the probability
measure μ, its input is a product of an L² and an L⁴ function. Hölder gives
an L^(4/3) input, and every L^(4/3) input factors this way with equality.
-/

@[expose] public section

open Finset
noncomputable section
namespace RegularSidorenko

variable {X : Type} [Fintype X] {μ : X → ℝ} {W : X → X → ℝ}

/-- The fourth power of the centered L^(4/3) to L⁴ operator norm is at most 10⁻⁸. -/
def centeredBound (μ : X → ℝ) (W : X → X → ℝ) : Prop :=
  ∀ u v : X → ℝ,
    100000000 * (∑ x, μ x * (∑ y, μ y * (W x y - 1) * (u y * v y)) ^ 4) ≤
      (∑ y, μ y * u y ^ 2) ^ 2 * ∑ y, μ y * v y ^ 4

private theorem factor (t : ℝ) (ht : 0 ≤ t) :
    (t^2 - 1) * ((t^2 + t + 1)/(t + 1)) = t^3 - 1 ∧
    ((t^2 + t + 1)/(t + 1))^4 ≤ 8*(t^4 + 1) := by
  constructor
  · field_simp
    ring
  calc
    _ ≤ (t + 1)^4 := by
      gcongr
      exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    _ ≤ _ := by
      nlinarith [mul_nonneg (sq_nonneg (t-1)) (show 0 ≤ 7*t^2+10*t+7 by positivity)]

private theorem input_gap (hμ : ∀ x, 0 < μ x) (hprob : ∑ x, μ x = 1)
    {f : X → ℝ} (hf : f ∈ unitSet μ 4) (hne : f ≠ 1) :
    0 < 1 - ∑ y, μ y * f y ^ 3 ∧
    (∑ y, μ y * (f y ^ 2 - 1) ^ 2) ≤ 4 * (1 - ∑ y, μ y * f y ^ 3) := by
  have h : (∑ y, μ y * (f y ^ 2 - 1) ^ 2) ≤ 4 * (1 - ∑ y, μ y * f y ^ 3) := by
    have e : (∑ y, μ y * (f y ^ 2 - 1) ^ 2) + 4 * (∑ y, μ y * f y ^ 3) ≤
        3 * (∑ y, μ y * f y ^ 4) + ∑ y, μ y := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_le_sum
      intro y _
      nlinarith [mul_nonneg (hμ y).le (sq_nonneg (f y ^ 2 - f y))]
    rw [hprob, hf.2] at e
    linarith
  refine ⟨?_, h⟩
  have hh : 0 < ∑ y, μ y * (f y ^ 2 - 1) ^ 2 := by
    apply sum_pos'
    · exact fun y _ => mul_nonneg (hμ y).le (sq_nonneg _)
    · obtain ⟨y,hy⟩ := Function.ne_iff.mp hne
      refine ⟨y, mem_univ _, mul_pos (hμ y) (sq_pos_of_ne_zero ?_)⟩
      change f y ≠ 1 at hy
      intro he
      exact hy (by nlinarith [hf.1 y])
  linarith

private theorem perturbation (hμ : ∀ x, 0 < μ x) (hprob : ∑ x, μ x = 1)
    (hrow : ∀ x, ∑ y, μ y * W x y = 1) (hc : centeredBound μ W)
    {f : X → ℝ} (hf : f ∈ unitSet μ 4) {a : ℝ} (ha : a = ∑ y, μ y * f y ^ 3)
    (hg : (∑ y, μ y * (f y ^ 2 - 1) ^ 2) ≤ 4 * (1-a)) :
    10000 * (∑ x, μ x * (transfer μ W 4 f x - a) ^ 4) ≤ (1-a)^2 := by
  let u := fun y => f y ^ 2 - 1
  let v := fun y => (f y ^ 2 + f y + 1)/(f y + 1)
  have he (x) : (∑ y, μ y * (W x y - 1) * (u y * v y)) = transfer μ W 4 f x - a := by
    unfold transfer
    rw [ha, ← sum_sub_distrib]
    calc
      _ = ∑ y, ((μ y * W x y * f y ^ 3 - μ y * f y ^ 3) + (μ y - μ y * W x y)) := by
        apply sum_congr rfl
        intro y _
        rw [show u y * v y = f y ^ 3 - 1 from (factor _ (hf.1 y)).1]
        ring
      _ = _ := by rw [sum_add_distrib, sum_sub_distrib (f := μ), hrow, hprob]; ring
  have hv : (∑ y, μ y * v y ^ 4) ≤ 16 := by
    calc
      _ ≤ ∑ y, 8 * (μ y * f y ^ 4) + ∑ y, 8 * μ y := by
        rw [← sum_add_distrib]
        apply sum_le_sum
        intro y _
        have hh : v y ^ 4 ≤ 8*(f y ^ 4+1) := (factor _ (hf.1 y)).2
        nlinarith [mul_le_mul_of_nonneg_left hh (hμ y).le]
      _ = _ := by rw [← mul_sum, ← mul_sum, hf.2, hprob]; norm_num
  have h := hc u v
  simp_rw [he] at h
  have hu : 0 ≤ ∑ y, μ y * u y ^ 2 := sum_nonneg fun y _ => mul_nonneg (hμ y).le (sq_nonneg _)
  have hv' : 0 ≤ ∑ y, μ y * v y ^ 4 := sum_nonneg fun y _ => mul_nonneg (hμ y).le (by positivity)
  have he' := h.trans (mul_le_mul (pow_le_pow_left₀ hu hg 2) hv hv' (sq_nonneg _))
  nlinarith [sq_nonneg (1-a)]

private theorem fourth_moment (hμ : ∀ x, 0 < μ x) (hprob : ∑ x, μ x = 1)
    {b : X → ℝ} (hb : ∑ x, μ x * b x = 0)
    {a : ℝ} (ha : 0 ≤ a) (hlt : a < 1)
    (h4 : 10000 * (∑ x, μ x * b x ^ 4) ≤ (1-a)^2) :
    ∑ x, μ x * (a + b x) ^ 4 < 1 := by
  have h2 : (∑ x, μ x * b x ^ 2) ≤ (1-a)/20 := by
    have e : (1-a) * (∑ x, μ x * b x ^ 2) ≤
        20 * (∑ x, μ x * b x ^ 4) + (1-a)^2/80 * ∑ x, μ x := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro x _
      nlinarith [mul_nonneg (hμ x).le (sq_nonneg (40 * b x ^ 2 - (1-a)))]
    rw [hprob] at e
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
    nlinarith [sq_nonneg (1-a)]
  have he : (∑ x, μ x * (a + b x) ^ 4) ≤
      a^4 * (∑ x, μ x) + 4*a^3 * (∑ x, μ x * b x) +
        8 * (∑ x, μ x * b x ^ 2) + 3 * ∑ x, μ x * b x ^ 4 := by
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    have hx : (a + b x) ^ 4 ≤ a ^ 4 + 4*a^3*b x + 8*b x ^ 2 + 3*b x ^ 4 := by
      nlinarith [sq_nonneg (a*b x - b x^2),
        mul_nonneg (show 0 ≤ 1 - a^2 by nlinarith) (sq_nonneg (b x))]
    linarith only [mul_le_mul_of_nonneg_left hx (hμ x).le]
  rw [hprob, hb] at he
  have ha4 : a^4 ≤ a := by
    calc
      _ ≤ a^1 := pow_le_pow_of_le_one ha hlt.le (by norm_num)
      _ = a := pow_one _
  nlinarith

/-- A quantitative sufficient condition which handles tests arbitrarily close
to the constant, with no lower bound on the individual atom masses. -/
theorem strictHC_of_centeredBound (hμ : ∀ x, 0 < μ x) (hprob : ∑ x, μ x = 1)
    (hrow : ∀ x, ∑ y, μ y * W x y = 1) (hcol : ∀ y, ∑ x, μ x * W x y = 1)
    (hc : centeredBound μ W) : strictHC μ W 4 := by
  intro f hf hne
  let a := ∑ y, μ y * f y ^ 3
  have ha : 0 ≤ a := sum_nonneg fun y _ => mul_nonneg (hμ y).le (pow_nonneg (hf.1 y) 3)
  obtain ⟨hl, hg⟩ := input_gap hμ hprob hf hne
  have h4 := perturbation hμ hprob hrow hc hf (show a = _ from rfl) hg
  have hb : ∑ x, μ x * (transfer μ W 4 f x - a) = 0 := by
    have h : ∑ x, μ x * transfer μ W 4 f x = a := by
      simp only [transfer, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      calc
        _ = (μ y * f y ^ 3) * ∑ x, μ x * W x y := by
          rw [mul_sum]
          apply sum_congr rfl
          intro x _
          ring
        _ = _ := by rw [hcol, mul_one]
    simp only [mul_sub, sum_sub_distrib, h, ← sum_mul, hprob, one_mul, sub_self]
  simpa only [add_sub_cancel] using
    fourth_moment hμ hprob (b := fun x => transfer μ W 4 f x - a) hb ha (sub_pos.mp hl) h4

end RegularSidorenko
