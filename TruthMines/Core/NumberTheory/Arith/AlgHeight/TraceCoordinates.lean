module

public import TruthMines.Core.NumberTheory.Arith.AlgHeight.Operations
public import TruthMines.Core.NumberTheory.Transcendence.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.RingTheory.Trace.Basic

/-!
# Heights of trace coordinates and common integral denominators

The absolute logarithmic height bounds the field trace via the sum of
embeddings. In a fixed number field the rational integral-basis coordinates
are controlled by the trace-dual basis. Their denominator product gives an
explicit common integral multiple with logarithmic cost bounded linearly by
height. These budgets compose under products, conjugation and bounded powers.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Arith

open Filter Real Finset Module TruthMines.Core.NumberTheory.Transcendence
open scoped Classical NumberField

/-- Absolute logarithmic height bounds both parts of a reduced rational coordinate. -/
theorem height_rat_num_den_bounds (q : ℚ) :
    (q.num.natAbs : ℝ) ≤ exp (height q) ∧ (q.den : ℝ) ≤ exp (height q) := by
  rw [height_eq, finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max,
    exp_log (by have := q.den_pos; positivity), Nat.cast_max]
  exact ⟨le_max_left .., le_max_right ..⟩

/-- At most linear growth of absolute logarithmic height. -/
def LinearHeight {K : Type} [Field K] [CharZero K] (u : ℕ → K) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, height (u n) ≤ B * n

section Trace

variable {K : Type} [Field K] [NumberField K] {u : ℕ → K}

theorem height_trace_le (x : K) :
    height (Algebra.trace ℚ K x) ≤ Real.log (Fintype.card (K →ₐ[ℚ] qbar)) +
      Fintype.card (K →ₐ[ℚ] qbar) * height x := by
  rw [← height_map (algebraMap ℚ qbar), trace_eq_sum_embeddings]
  simpa only [height_map, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    height_sum_le Finset.univ (fun σ : K →ₐ[ℚ] qbar => σ x)

theorem LinearHeight.trace_mul (h : LinearHeight u) (b : K) :
    LinearHeight (fun n => Algebra.trace ℚ K (u n * b)) := by
  obtain ⟨B, hB, h⟩ := h
  let d := Fintype.card (K →ₐ[ℚ] qbar)
  have hc : 0 ≤ Real.log d + d * height b :=
    add_nonneg (Real.log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (height_nonneg _))
  refine ⟨Real.log d + d * height b + d * B,
    add_nonneg hc (mul_nonneg (Nat.cast_nonneg _) hB), ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with n hn h1
  refine (height_trace_le _).trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((height_mul_le _ _).trans (add_le_add hn le_rfl)) (Nat.cast_nonneg _))).trans ?_)
  have h1' : (1 : ℝ) ≤ n := by exact_mod_cast h1
  calc
    _ = (Real.log d + d * height b) + d * B * n := by dsimp [d]; ring
    _ ≤ _ := by rw [add_mul]; exact add_le_add (le_mul_of_one_le_right hc h1') le_rfl

end Trace

namespace IntegralBasisHeight

variable {K : Type} [Field K] [NumberField K]

theorem coord_trace (x : K) (i : Free.ChooseBasisIndex ℤ (𝓞 K)) :
    (NumberField.integralBasis K).repr x i = Algebra.trace ℚ K (x * (NumberField.integralBasis K).traceDual i) := by
  let b := NumberField.integralBasis K
  change b.repr x i = _
  rw [← b.traceDual_traceDual, Basis.traceDual_repr_apply, Algebra.traceForm_apply]

/-- Product of the reduced denominators of the actual integral-basis coordinates. -/
def denominator (x : K) : ℕ := ∏ i, ((NumberField.integralBasis K).repr x i).den

theorem denominator_pos (x : K) : 0 < denominator x :=
  prod_pos fun _ _ => Rat.den_pos _

theorem integral_denominator (x : K) : IsIntegral ℤ ((denominator x : K) * x) := by
  have h : (denominator x : K) * x =
      ∑ i, ((denominator x : ℚ) * (NumberField.integralBasis K).repr x i) • NumberField.integralBasis K i := by
    conv_lhs => rhs; rw [← (NumberField.integralBasis K).sum_repr x]
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by simp [Rat.smul_def, mul_assoc]
  rw [h]
  apply IsIntegral.sum
  intro i hi
  obtain ⟨k, hk⟩ := dvd_prod_of_mem (fun j => ((NumberField.integralBasis K).repr x j).den) hi
  rw [show denominator x = _ from hk, Nat.cast_mul, mul_comm _ (k : ℚ), mul_assoc,
    Rat.den_mul_eq_num, Rat.smul_def, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast,
    NumberField.integralBasis_apply]
  exact ((isIntegral_natCast _).mul (isIntegral_intCast _)).mul
    (NumberField.RingOfIntegers.isIntegral_coe ((NumberField.RingOfIntegers.basis K) i))

theorem integral_coord (x : K) (d : ℕ) (h : IsIntegral ℤ ((d : K) * x)) (i : Free.ChooseBasisIndex ℤ (𝓞 K)) :
    ∃ p : ℤ, (p : ℚ) = d * (NumberField.integralBasis K).repr x i := by
  let a : 𝓞 K := ⟨_, h⟩
  refine ⟨(NumberField.RingOfIntegers.basis K).repr a i, ?_⟩
  have he := NumberField.integralBasis_repr_apply K a i
  refine he.symm.trans ?_
  change ((NumberField.integralBasis K).repr ((d : K) * x)) i = _
  rw [← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul]
  rfl

theorem rat_bounds (q : ℚ) :
    (q.den : ℝ) ≤ exp (height q) ∧ ‖q‖ ≤ exp (height q) := by
  refine ⟨(height_rat_num_den_bounds q).2, le_trans ?_ (height_rat_num_den_bounds q).1⟩
  rw [← Rat.norm_cast_real, Rat.cast_def, norm_div, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]
  exact div_le_self (abs_nonneg _) (by exact_mod_cast q.den_pos)

theorem coord_height (K : Type) [Field K] [NumberField K] :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (x : K) i, height ((NumberField.integralBasis K).repr x i) ≤ H * (1 + height x) := by
  let D := Fintype.card (K →ₐ[ℚ] qbar)
  let A (i : Free.ChooseBasisIndex ℤ (𝓞 K)) := height ((NumberField.integralBasis K).traceDual i)
  have hA (i : Free.ChooseBasisIndex ℤ (𝓞 K)) : 0 ≤ A i := height_nonneg _
  have hB := sum_nonneg (s := univ) (fun i _ => hA i)
  have hc : 0 ≤ log D + D * ∑ i, A i :=
    add_nonneg (log_natCast_nonneg _) (by positivity)
  refine ⟨log D + D * ∑ i, A i + D, by positivity, fun x i => ?_⟩
  rw [coord_trace]
  refine (height_trace_le _).trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((height_mul_le _ _).trans (add_le_add le_rfl
      (single_le_sum (f := A) (fun j _ => hA j) (mem_univ i)))) (Nat.cast_nonneg _))).trans ?_)
  change log D + D * (height x + ∑ j, A j) ≤ _
  nlinarith [height_nonneg x, mul_nonneg hc (height_nonneg x), (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]

/-- Height budget for an element used as a factor, including a common
denominator for its coordinates. -/
def cost (x : K) : ℝ := height x + log (denominator x : ℝ)

theorem height_le_cost (x : K) : height x ≤ cost x :=
  le_add_of_nonneg_right (log_natCast_nonneg _)

theorem cost_nonneg (x : K) : 0 ≤ cost x :=
  (height_nonneg x).trans (height_le_cost x)

theorem log_denominator_le (x : K) : log (denominator x : ℝ) ≤ cost x :=
  le_add_of_nonneg_left (height_nonneg x)

theorem cost_bound (K : Type) [Field K] [NumberField K] :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ x : K, cost x ≤ H * (1 + height x) := by
  obtain ⟨C, hC, hc⟩ := coord_height K
  refine ⟨1 + Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 K)) * C, by positivity, fun x => ?_⟩
  rw [cost, denominator, Nat.cast_prod, log_prod
    (fun i _ => by exact_mod_cast ((NumberField.integralBasis K).repr x i).den_pos.ne' : ∀ i ∈ univ, (((NumberField.integralBasis K).repr x i).den : ℝ) ≠ 0)]
  have he : ∀ i : Free.ChooseBasisIndex ℤ (𝓞 K), log (((NumberField.integralBasis K).repr x i).den : ℝ) ≤ C * (1 + height x) := fun i =>
    (log_le_iff_le_exp (by exact_mod_cast ((NumberField.integralBasis K).repr x i).den_pos)).mpr
      ((rat_bounds _).1.trans (exp_le_exp.mpr (hc _ _)))
  refine (add_le_add le_rfl (sum_le_sum (fun i _ => he i))).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  linarith

variable {d e : ℕ} {H G : ℝ} {x y : K}

/-- A common integral multiple and an absolute height sharing one logarithmic budget. -/
structure Covers (d : ℕ) (H : ℝ) (x : K) : Prop where
  pos : 0 < d
  small : log d ≤ H
  integral : IsIntegral ℤ ((d : K) * x)
  ht : height x ≤ H

namespace Covers

theorem mono (h : Covers d H x) (hg : H ≤ G) : Covers d G x :=
  ⟨h.pos, h.small.trans hg, h.integral, h.ht.trans hg⟩

theorem mul (h : Covers d H x) (g : Covers e G y) : Covers (d*e) (H+G) (x*y) := by
  refine ⟨Nat.mul_pos h.pos g.pos, ?_, ?_, (height_mul_le ..).trans (add_le_add h.ht g.ht)⟩
  · rw [Nat.cast_mul, log_mul (by exact_mod_cast h.pos.ne') (by exact_mod_cast g.pos.ne')]
    exact add_le_add h.small g.small
  · rw [Nat.cast_mul, mul_mul_mul_comm]
    exact h.integral.mul g.integral

theorem conjugate (h : Covers d H x) (τ : K ≃ₐ[ℚ] K) : Covers d H (τ x) := by
  refine ⟨h.pos, h.small, ?_, by rw [height_map]; exact h.ht⟩
  simpa only [map_mul, map_natCast] using h.integral.map τ

theorem power (x : K) {p q : ℕ} (h : p ≤ q) :
    Covers (denominator x ^ q) (q * cost x) (x ^ p) := by
  refine ⟨pow_pos (denominator_pos x) _, ?_, ?_, ?_⟩
  · rw [Nat.cast_pow, log_pow]
    exact mul_le_mul_of_nonneg_left (log_denominator_le _) (Nat.cast_nonneg _)
  · rw [Nat.cast_pow, ← Nat.sub_add_cancel h, pow_add, mul_assoc, ← mul_pow]
    exact (isIntegral_natCast _).pow _ |>.mul ((integral_denominator _).pow _)
  · rw [height_pow]
    exact mul_le_mul (Nat.cast_le.mpr h) (height_le_cost _) (height_nonneg _) (Nat.cast_nonneg _)

theorem product {ι : Type} [Fintype ι] {d : ι → ℕ} {H : ι → ℝ} {x : ι → K}
    (h : ∀ i, Covers (d i) (H i) (x i)) :
    Covers (∏ i, d i) (∑ i, H i) (∏ i, x i) := by
  refine ⟨prod_pos fun i _ => (h i).pos, ?_, ?_,
    (height_prod_le ..).trans (sum_le_sum fun i _ => (h i).ht)⟩
  · rw [Nat.cast_prod, log_prod
      (show ∀ i ∈ univ, (d i : ℝ) ≠ 0 from fun i _ => by exact_mod_cast (h i).pos.ne')]
    exact sum_le_sum fun i _ => (h i).small
  · rw [Nat.cast_prod, ← prod_mul_distrib]
    exact IsIntegral.prod _ fun i _ => (h i).integral

end Covers

/-- All rational coordinates can be bounded after a common scaling
chosen before the list of products is given. -/
theorem coordinate_scale (K : Type) [Field K] [NumberField K] (H : ℝ) :
    ∃ B : ℕ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → ∀ x : K, height x ≤ H * n →
      ∀ i, ‖(NumberField.integralBasis K).repr x i‖ ≤ (B : ℝ) ^ n := by
  obtain ⟨A,hA,h⟩ := coord_height K
  obtain ⟨B,hB⟩ := exists_nat_gt (exp (A * (1 + H)))
  refine ⟨B, by exact_mod_cast ((exp_pos _).trans hB), fun n hn x hx i => ?_⟩
  refine (rat_bounds _).2.trans ((exp_le_exp.mpr ((h x i).trans ?_)).trans
    ((exp_nat_mul _ n).le.trans (pow_le_pow_left₀ (exp_pos _).le hB.le n)))
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]) hA

end IntegralBasisHeight

end TruthMines.Core.NumberTheory.Arith
