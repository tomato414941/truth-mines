module

public import TruthMines.DiagonalRamsey.Graph
public import TruthMines.DiagonalRamsey.Powers

/-!
# Gram kernels for two simultaneous sets of columns

The red and blue common-neighbour matrices are Gram matrices. Their
entrywise products have nonnegative quadratic forms. We use mixed products
up to degree four after bringing each layer to a common row scale.
-/

@[expose] public section

noncomputable section
namespace TruthMines.DiagonalRamsey.Twin

open Finset Real Filter Topology

variable {ι : Type} {S : Finset ι}

/-- Positivity of the quadratic form on a finite set. -/
def Positive (S : Finset ι) (K : ι → ι → ℝ) : Prop :=
  ∀ f : ι → ℝ, 0 ≤ ∑ v ∈ S, ∑ i ∈ S, f v * f i * K v i

/-- A kernel that preserves positivity under entrywise multiplication. -/
structure Kernel (S : Finset ι) (K : ι → ι → ℝ) : Prop where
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

theorem Kernel.scale {K : ι → ι → ℝ} (h : Kernel S K) {c : ℝ} (hc : 0 ≤ c) :
    Kernel S (fun v i ↦ K v i * c) := by
  constructor
  intro A hA f
  refine (mul_nonneg (h.schur hA f) hc).trans_eq ?_
  simp only [sum_mul]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- All seven monomials have nonnegative mean for a pair of Gram kernels. -/
def poly (x y : ℝ) : ℝ :=
  0.570855 * (x + y) + 0.71058 * (x * y) + 0.14385 * (x ^ 2 * y + y ^ 2 * x) +
    0.0044 * (x ^ 3 * y + y ^ 3 * x)

theorem poly_swap (x y : ℝ) : poly x y = poly y x := by unfold poly; ring

theorem poly_mean {R B : ι → ι → ℝ} (hR : Kernel S R) (hB : Kernel S B) (μ : ι → ℝ) :
    0 ≤ ∑ v ∈ S, μ v * ∑ i ∈ S, μ i * poly (R v i) (B v i) := by
  have h₀ := add_nonneg (hR.positive μ) (hB.positive μ)
  have h₁ := hR.schur hB.positive μ
  have h₂ := add_nonneg (hR.schur (hR.schur hB.positive) μ) (hB.schur (hB.schur hR.positive) μ)
  have h₃ := add_nonneg (hR.schur (hR.schur (hR.schur hB.positive)) μ)
    (hB.schur (hB.schur (hB.schur hR.positive)) μ)
  refine (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (show (0 : ℝ) ≤ 0.570855 by norm_num) h₀)
    (mul_nonneg (show (0 : ℝ) ≤ 0.71058 by norm_num) h₁))
    (mul_nonneg (show (0 : ℝ) ≤ 0.14385 by norm_num) h₂))
    (mul_nonneg (show (0 : ℝ) ≤ 0.0044 by norm_num) h₃)).trans_eq ?_
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun v _ ↦ sum_congr rfl fun i _ ↦ by unfold poly; ring

end TruthMines.DiagonalRamsey.Twin
