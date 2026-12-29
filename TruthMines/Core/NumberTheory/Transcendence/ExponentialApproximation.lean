module

public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Order.Filter.Germ.Basic
public import TruthMines.Core.Combinatorics.Words.SubwordComplexity
import Mathlib.Tactic.Linarith

/-!
# Exponential approximation and rational coordinate growth

The existing free-ultrafilter sampling scales support complex sequence
submodules bounded by an exponential, their quotient observations at
fixed precision, and rational sequences with exponentially bounded
numerators and denominators. The rational arithmetic closure uses only
integer representatives and the exponential scale, independently of
any Mahler function or transcendence hypothesis.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

open Filter Topology TruthMines.Core.Combinatorics.Words

/-- Exponential scale with real exponent. -/
def scale (a : ℝ) (n : ℕ) := Real.exp (a * n)

theorem scale_pos (a : ℝ) (n : ℕ) : 0 < scale a n := Real.exp_pos _

@[simp] theorem scale_zero (n : ℕ) : scale 0 n = 1 := by simp [scale]

theorem scale_mono {a b : ℝ} (h : a ≤ b) (n : ℕ) : scale a n ≤ scale b n :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n))

theorem scale_add (a b : ℝ) (n : ℕ) : scale (a + b) n = scale a n * scale b n := by
  rw [scale, add_mul, Real.exp_add, scale, scale]

theorem scale_pow (a : ℝ) (n k : ℕ) : scale a n ^ k = scale (k * a) n := by
  rw [scale, scale, mul_assoc, Real.exp_nat_mul]

theorem eventually_le_scale {a : ℝ} (h : 0 < a) (c : ℝ) :
    ∀ᶠ n in atTop, c ≤ scale a n := by
  have ht : Tendsto (fun n : ℕ => a * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop h
  exact (Real.tendsto_exp_atTop.comp ht).eventually (eventually_ge_atTop c)

theorem absorb {a b : ℝ} (h : a < b) (c : ℝ) :
    ∀ᶠ n in atTop, c * scale a n ≤ scale b n := by
  filter_upwards [eventually_le_scale (sub_pos.mpr h) c] with n hn
  exact (mul_le_mul_of_nonneg_right hn (scale_pos _ n).le).trans_eq
    (by rw [← scale_add, sub_add_cancel])

section Sampled

variable [Sampling]

/-- Complex sequences of size at most a constant times `exp (a * n)`. -/
def growth (a : ℝ) : Submodule ℂ (ℕ → ℂ) where
  carrier := {u | ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ n in along, ‖u n‖ ≤ c * scale a n}
  zero_mem' := ⟨0, le_rfl, by simp⟩
  add_mem' := by
    rintro u v ⟨c, hc, hu⟩ ⟨d, hd, hv⟩
    refine ⟨c + d, add_nonneg hc hd, ?_⟩
    filter_upwards [hu, hv] with n hn hm
    rw [Pi.add_apply, add_mul]
    exact (norm_add_le ..).trans (add_le_add hn hm)
  smul_mem' := by
    rintro z u ⟨c, hc, hu⟩
    refine ⟨‖z‖ * c, mul_nonneg (norm_nonneg _) hc, ?_⟩
    filter_upwards [hu] with n hn
    rw [Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)

variable {a b : ℝ} {u v : ℕ → ℂ}

theorem mem_growth (h : ∀ᶠ n in along, ‖u n‖ ≤ scale a n) : u ∈ growth a :=
  ⟨1, zero_le_one, by simpa using h⟩

theorem growth.bound (h : u ∈ growth a) (hab : a < b) :
    ∀ᶠ n in along, ‖u n‖ ≤ scale b n := by
  obtain ⟨c, _, hc⟩ := h
  filter_upwards [hc, (absorb hab c).filter_mono along_le] with n hn hm
  exact hn.trans hm

theorem growth.mono (h : a ≤ b) : growth a ≤ growth b := by
  rintro u ⟨c, hc, hu⟩
  refine ⟨c, hc, ?_⟩
  filter_upwards [hu] with n hn
  exact hn.trans (mul_le_mul_of_nonneg_left (scale_mono h n) hc)

theorem growth.const (z : ℂ) : (fun _ : ℕ => z) ∈ growth 0 :=
  ⟨‖z‖, norm_nonneg _, by simp⟩

theorem growth.one : (1 : ℕ → ℂ) ∈ growth 0 := growth.const _

theorem growth.mul (hu : u ∈ growth a) (hv : v ∈ growth b) : u * v ∈ growth (a + b) := by
  obtain ⟨c, hc, hu⟩ := hu
  obtain ⟨d, hd, hv⟩ := hv
  refine ⟨c * d, mul_nonneg hc hd, ?_⟩
  filter_upwards [hu, hv] with n hn hm
  rw [Pi.mul_apply, norm_mul, scale_add, mul_mul_mul_comm]
  exact mul_le_mul hn hm (norm_nonneg _) (mul_nonneg hc (scale_pos _ _).le)

theorem growth.pow (hu : u ∈ growth a) (k : ℕ) : u ^ k ∈ growth (k * a) := by
  induction k with
  | zero => simpa using growth.one
  | succ k ih => simpa [pow_succ, add_mul] using growth.mul ih hu

/-- Observations modulo exponentially small error of order `w`. -/
abbrev Sample (w : ℝ) := (ℕ → ℂ) ⧸ growth (-w)

def sample (w : ℝ) : (ℕ → ℂ) →ₗ[ℂ] Sample w := (growth (-w)).mkQ

theorem sample_eq_zero {w : ℝ} : sample w u = 0 ↔ u ∈ growth (-w) :=
  Submodule.Quotient.mk_eq_zero _

theorem sample_eq {w : ℝ} : sample w u = sample w v ↔ u - v ∈ growth (-w) := by
  rw [← sub_eq_zero, ← map_sub, sample_eq_zero]

end Sampled

variable {t : ℕ → ℂ} in
theorem growth.tendsto_zero [Sampling] (ht : t ∈ growth (-1)) : Tendsto t along (𝓝 0) := by
  obtain ⟨c, _, hc⟩ := ht
  have he : Tendsto (scale (-1)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by norm_num))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ((he.mono_left along_le).const_mul c))
    (Eventually.of_forall fun _ => norm_nonneg _) hc

/-- Pointwise embedding into the complex numbers. -/
def complexify : (ℕ → ℚ) →ₐ[ℚ] (ℕ → ℂ) :=
  (RingHom.pi (fun i => (algebraMap ℚ ℂ).comp (Pi.evalRingHom _ i))).toRatAlgHom

@[simp] theorem complexify_apply (x : ℕ → ℚ) (n : ℕ) : complexify x n = (x n : ℂ) := rfl

/-- A rational sequence with numerator and denominator of at most
exponential size. It suffices to give representatives for large indices. -/
def Controlled (u : ℕ → ℚ) : Prop :=
  ∃ (B : ℝ), 0 ≤ B ∧ ∃ (p d : ℕ → ℤ), ∀ᶠ n in atTop,
    d n ≠ 0 ∧ (p n : ℚ) = d n * u n ∧ ‖p n‖ ≤ scale B n ∧ ‖d n‖ ≤ scale B n

namespace Controlled

open Filter

variable {u v : ℕ → ℚ}

theorem of_int {p : ℕ → ℤ} {B : ℝ} (hB : 0 ≤ B)
    (hp : ∀ᶠ n in atTop, ‖p n‖ ≤ scale B n) : Controlled fun n => (p n : ℚ) := by
  refine ⟨B, hB, p, fun _ => 1, ?_⟩
  filter_upwards [hp] with n hn
  simpa [hn] using scale_mono hB n

theorem const (a : ℚ) : Controlled fun _ => a := by
  refine ⟨1, zero_le_one, fun _ => a.num, fun _ => a.den, ?_⟩
  filter_upwards [eventually_le_scale zero_lt_one ‖a.num‖,
    eventually_le_scale zero_lt_one ‖(a.den : ℤ)‖] with n hp hd
  refine ⟨by exact_mod_cast a.den_ne_zero, ?_, hp, hd⟩
  rw [Int.cast_natCast, Rat.den_mul_eq_num]

theorem neg (hu : Controlled u) : Controlled fun n => -u n := by
  obtain ⟨B, hB, p, d, h⟩ := hu
  refine ⟨B, hB, fun n => -p n, d, ?_⟩
  filter_upwards [h] with n hn
  simpa using hn

theorem inv (hu : Controlled u) : Controlled fun n => (u n)⁻¹ := by
  obtain ⟨B, hB, p, d, h⟩ := hu
  refine ⟨B, hB, fun n => if p n = 0 then 0 else d n,
    fun n => if p n = 0 then d n else p n, ?_⟩
  filter_upwards [h] with n hn
  obtain ⟨hd, he, hp, hg⟩ := hn
  by_cases h₀ : p n = 0
  · have hv : u n = 0 := (mul_eq_zero.mp (he.symm.trans (by simp [h₀]))).resolve_left
      (by exact_mod_cast hd)
    simp only [h₀, ite_true, hv, inv_zero, Int.cast_zero, mul_zero]
    exact ⟨hd, trivial, by simpa [h₀] using hp, hg⟩
  have hv : u n ≠ 0 := fun h => h₀ (by simpa [h] using he)
  simp only [ite_eq_right h₀]
  exact ⟨h₀, by rw [he, mul_inv_cancel_right₀ hv], hg, hp⟩

theorem mul (hu : Controlled u) (hv : Controlled v) : Controlled fun n => u n * v n := by
  obtain ⟨B, hB, p, d, h⟩ := hu
  obtain ⟨C, hC, q, e, g⟩ := hv
  refine ⟨B+C, add_nonneg hB hC, fun n => p n*q n, fun n => d n*e n, ?_⟩
  filter_upwards [h, g] with n hn gn
  obtain ⟨hd, he, hp, hg⟩ := hn
  obtain ⟨hf, hi, hq, hj⟩ := gn
  rw [Int.cast_mul, Int.cast_mul, he, hi, norm_mul, norm_mul, scale_add]
  exact ⟨mul_ne_zero hd hf, by ring, mul_le_mul hp hq (norm_nonneg _) (scale_pos ..).le,
    mul_le_mul hg hj (norm_nonneg _) (scale_pos ..).le⟩

theorem add (hu : Controlled u) (hv : Controlled v) : Controlled fun n => u n + v n := by
  obtain ⟨B, hB, p, d, h⟩ := hu
  obtain ⟨C, hC, q, e, g⟩ := hv
  refine ⟨B+C+1, by positivity, fun n => p n*e n+d n*q n, fun n => d n*e n, ?_⟩
  filter_upwards [h, g, absorb (lt_add_one (B+C)) 2] with n hn gn hs
  obtain ⟨hd, he, hp, hg⟩ := hn
  obtain ⟨hf, hi, hq, hj⟩ := gn
  rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_mul, he, hi, norm_mul]
  refine ⟨mul_ne_zero hd hf, by ring, (norm_add_le ..).trans ?_, ?_⟩
  · rw [norm_mul, norm_mul]
    rw [scale_add, two_mul] at hs
    exact (add_le_add (mul_le_mul hp hj (norm_nonneg _) (scale_pos ..).le)
      (mul_le_mul hg hq (norm_nonneg _) (scale_pos ..).le)).trans hs
  · apply le_trans _ (scale_mono (le_add_of_nonneg_right zero_le_one) n)
    rw [scale_add]
    exact mul_le_mul hg hj (norm_nonneg _) (scale_pos ..).le

theorem sub (hu : Controlled u) (hv : Controlled v) : Controlled fun n => u n - v n := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

theorem div (hu : Controlled u) (hv : Controlled v) : Controlled fun n => u n / v n := by
  simpa only [div_eq_mul_inv] using hu.mul hv.inv

theorem square (hu : Controlled u) : Controlled fun n => (u n)^2 := by
  simpa only [sq] using hu.mul hu

end Controlled

end TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation
