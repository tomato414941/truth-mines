module

public import TruthMines.DiagonalRamsey.Graph
public import TruthMines.DiagonalRamsey.Powers

/-!
# Gram kernels for two simultaneous sets of columns

The red and blue common-neighbour matrices are Gram matrices. Their
entrywise products have nonnegative quadratic forms. The row scales need
not agree at the ends of an edge. Pairing the two orientations allows
both mixed cubic terms to retain the sign of a Gram sum.
-/

@[expose] public section

noncomputable section
namespace TruthMines.DiagonalRamsey.Twin

open Finset Real Filter Topology

variable {ι : Type} {S : Finset ι}

/-- Positivity of the quadratic form on a finite set. -/
def Positive (S : Finset ι) (K : ι → ι → ℝ) : Prop :=
  ∀ f : ι → ℝ, 0 ≤ ∑ v ∈ S, ∑ i ∈ S, f v * f i * K v i

/-- A symmetric kernel that preserves positivity under entrywise multiplication. -/
structure Kernel (S : Finset ι) (K : ι → ι → ℝ) : Prop where
  symm : ∀ v i, K v i = K i v
  schur : ∀ {A : ι → ι → ℝ}, Positive S A → Positive S (fun v i ↦ K v i * A v i)

theorem Kernel.positive {K : ι → ι → ℝ} (h : Kernel S K) : Positive S K := by
  have one : Positive S (fun _ _ ↦ 1) := by
    intro f
    simp_rw [mul_one, ← mul_sum, ← sum_mul]
    exact mul_self_nonneg _
  simpa only [mul_one] using h.schur one

theorem kernel_of_gram {κ : Type} (Y : Finset κ) {ν : κ → ℝ}
    (hn : ∀ y, 0 ≤ ν y) (e : ι → κ → ℝ) :
    Kernel S (fun v i ↦ ∑ y ∈ Y, ν y * e v y * e i y) := by
  constructor
  · intro v i
    exact sum_congr rfl fun y _ ↦ by ring
  intro A h f
  simp_rw [sum_mul, mul_sum]
  conv_rhs =>
    arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  apply sum_nonneg
  intro y _
  refine (mul_nonneg (hn y) (h (fun v ↦ f v * e v y))).trans_eq ?_
  simp_rw [mul_sum]
  exact sum_congr rfl fun v _ ↦ sum_congr rfl fun i _ ↦ by ring

/-- The factor on a square term. When the other correlation is negative
we use a lower tangent to the square, with the same parameter at both
orientations of the edge. -/
def sqTest (c x y : ℝ) : ℝ :=
  if 0 ≤ y then x ^ 2 else 2 * c * |x| - c ^ 2

theorem sqTest_pair {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (x y c : ℝ) :
    2 * (r * sqrt r * (s * sqrt s) * x ^ 2 * y) ≤
      r * sqTest c (x * s) y * y + s * sqTest c (x * r) y * y := by
  have am : 2 * (sqrt r * sqrt s) ≤ r + s := by
    nlinarith [sq_sqrt hr, sq_sqrt hs, sq_nonneg (sqrt r - sqrt s)]
  by_cases hy : 0 ≤ y
  · simp only [sqTest, hy, ↓reduceIte]
    linarith only [mul_le_mul_of_nonneg_right am
      (show 0 ≤ r * s * x ^ 2 * y by positivity)]
  simp only [sqTest, hy, ↓reduceIte, abs_mul, abs_of_nonneg hr, abs_of_nonneg hs]
  have h : r * (2 * c * (|x| * s) - c ^ 2) + s * (2 * c * (|x| * r) - c ^ 2) ≤
      2 * (r * sqrt r * (s * sqrt s) * x ^ 2) := by
    have hu := mul_nonneg (show 0 ≤ 2 * (sqrt r * sqrt s) by positivity)
      (sq_nonneg (sqrt r * sqrt s * |x| - c))
    rw [sub_sq, mul_pow, mul_pow, sq_sqrt hr, sq_sqrt hs, sq_abs] at hu
    have hm : (sqrt r * sqrt s) ^ 2 = r * s := by rw [mul_pow, sq_sqrt hr, sq_sqrt hs]
    linarith only [congrArg (fun z ↦ z * |x| * c) hm, hu, mul_le_mul_of_nonneg_right am (sq_nonneg c)]
  linarith only [mul_le_mul_of_nonpos_right h (le_of_not_ge hy)]

variable {R B : ι → ι → ℝ} {μ r s : ι → ℝ}

/-- The scaled product of the two correlations has nonnegative mean
when we weight pivots by both row factors. -/
theorem mixed_two (hR : Kernel S R) (hB : Kernel S B) (μ r s : ι → ℝ) :
    0 ≤ ∑ v ∈ S, ∑ i ∈ S, μ v * r v * s v * μ i *
      (R v i * r i * (B v i * s i)) := by
  refine (hR.schur hB.positive (fun v ↦ μ v * r v * s v)).trans_eq ?_
  exact sum_congr rfl fun v _ ↦ sum_congr rfl fun i _ ↦ by ring

/-- The same argument for a mixed cubic. In each pair the tangent
parameter can depend on the edge, including its colour. -/
theorem mixed_three (hR : Kernel S R) (hB : Kernel S B)
    (hm : ∀ i ∈ S, 0 ≤ μ i) (hr : ∀ i ∈ S, 0 ≤ r i) (hs : ∀ i ∈ S, 0 < s i)
    {c : ι → ι → ℝ} (hc : ∀ v i, c v i = c i v) :
    0 ≤ ∑ v ∈ S, ∑ i ∈ S, μ v * r v * s v * μ i *
      (sqTest (c v i) (R v i * r i) (B v i * s i) * (B v i * s i)) := by
  let f v := μ v * s v * (r v * sqrt (r v))
  let t v i := μ v * r v * s v * μ i *
    (sqTest (c v i) (R v i * r i) (B v i * s i) * (B v i * s i))
  have he (v i : ι) (hi : i ∈ S) :
      sqTest (c v i) (R v i * r i) (B v i * s i) = sqTest (c v i) (R v i * r i) (B v i) := by
    simp only [sqTest, mul_nonneg_iff_of_pos_right (hs i hi)]
  have hp : (∑ v ∈ S, ∑ i ∈ S, 2 * (f v * f i * (R v i * (R v i * B v i)))) ≤
      ∑ v ∈ S, ∑ i ∈ S, (t v i + t i v) := by
    refine sum_le_sum fun v hv ↦ sum_le_sum fun i hi ↦ ?_
    have hni := (hs i hi).le
    have hnv := (hs v hv).le
    have hmul := mul_le_mul_of_nonneg_right
      (sqTest_pair (hr v hv) (hr i hi) (R v i) (B v i) (c v i))
      (mul_nonneg (mul_nonneg (hm v hv) (hm i hi)) (mul_nonneg hnv hni))
    unfold t f
    rw [he v i hi, he i v hv, hR.symm i v, hB.symm i v, hc i v]
    linarith only [hmul]
  simp_rw [← mul_sum, sum_add_distrib] at hp
  have heq : ∑ v ∈ S, ∑ i ∈ S, t i v = ∑ v ∈ S, ∑ i ∈ S, t v i := sum_comm
  rw [heq] at hp
  change 0 ≤ ∑ v ∈ S, ∑ i ∈ S, t v i
  linarith only [hp, hR.schur (hR.schur hB.positive) f]

/-- Polynomial that is charged to a red ordered edge. Interchange the
arguments for a blue edge. -/
def poly (x y : ℝ) : ℝ :=
  0.596 * (x + y) + 0.674 * (x * y) +
    0.126 * (sqTest 1.5 x y * y + sqTest 0.5 y x * x)

open scoped Classical

/-- The orientation of each edge selects which test to use. -/
def orient (G : SimpleGraph ι) (v i : ι) (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  if G.Adj v i then f x y else f y x

theorem poly_mean (G : SimpleGraph ι) (hR : Kernel S R) (hB : Kernel S B)
    (hm : ∀ i ∈ S, 0 ≤ μ i) (hr : ∀ i ∈ S, 0 < r i) (hs : ∀ i ∈ S, 0 < s i) :
    0.596 * ∑ v ∈ S, μ v * r v * s v *
      ∑ i ∈ S, μ i * (R v i * r i + B v i * s i) ≤
    ∑ v ∈ S, μ v * r v * s v *
      ∑ i ∈ S, μ i * orient G v i poly (R v i * r i) (B v i * s i) := by
  let a v i : ℝ := if G.Adj v i then 1.5 else 0.5
  let b v i : ℝ := if G.Adj v i then 0.5 else 1.5
  have ha (v i : ι) : a v i = a i v := by unfold a; rw [G.adj_comm]
  have hb (v i : ι) : b v i = b i v := by unfold b; rw [G.adj_comm]
  have h₀ := mixed_two hR hB μ r s
  have h₁ := mixed_three hR hB hm (fun i hi ↦ (hr i hi).le) hs ha
  have h₂ := mixed_three hB hR hm (fun i hi ↦ (hs i hi).le) hr hb
  refine (le_add_of_nonneg_right (a := 0.596 * ∑ v ∈ S, μ v * r v * s v *
    ∑ i ∈ S, μ i * (R v i * r i + B v i * s i)) (add_nonneg
      (mul_nonneg (show (0 : ℝ) ≤ 0.674 by norm_num) h₀)
      (mul_nonneg (show (0 : ℝ) ≤ 0.126 by norm_num) (add_nonneg h₁ h₂)))).trans_eq ?_
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun v _ ↦ ?_
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hv : G.Adj v i <;> simp only [orient, a, b, hv, ↓reduceIte, poly] <;> ring

end TruthMines.DiagonalRamsey.Twin
