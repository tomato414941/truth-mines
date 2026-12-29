module

public import TruthMines.Core.InformationTheory.BinaryAdder
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Information concentration in independent Bernoulli words

The original finite real product weights are interpreted in the existing
finite probability-law type. The centered log probability has mean zero
and its exact variance is the word length times the single-letter
information variance. For a prescribed tolerance the typical set has the
usual exponential cardinality bound and a Chebyshev bound for its
complement's probability.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.InformationTheory.BernoulliWord

open Finset Function Real Filter
open TruthMines.Core.InformationTheory.BinaryAdder (Word)
open scoped Classical

variable {p : ℝ} {n : ℕ}

def law (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

/-- Real product weight of the native binary word. For a valid parameter this
is its finite Bernoulli probability. -/
def prob (p : ℝ) {n : ℕ} (x : Word n) : ℝ := ∏ i, law p (x i)

theorem law_pos (hp : p ∈ Set.Ioo (0:ℝ) 1) (b : Bool) : 0 < law p b := by
  unfold law
  split
  · exact hp.1
  · exact sub_pos.mpr hp.2

theorem prob_pos (hp : p ∈ Set.Ioo (0:ℝ) 1) (x : Word n) : 0 < prob p x :=
  by unfold prob; exact prod_pos fun _ _ ↦ law_pos hp _

theorem prob_reindex (p : ℝ) (σ : Equiv.Perm (Fin n)) (x : Word n) :
    prob p (fun i ↦ x (σ i)) = prob p x :=
  Equiv.prod_comp σ (fun i ↦ law p (x i))

theorem prob_cons (p : ℝ) (b : Bool) (x : Word n) :
    prob p (Fin.cons b x) = law p b * prob p x :=
  by simp [prob, Fin.prod_univ_succ]

theorem prob_total (p : ℝ) (n : ℕ) : ∑ x : Word n, prob p x = 1 := by
  have he : ∑ b, law p b = 1 := by simp [law]
  simpa only [prob, he, prod_const_one] using
    (Fintype.prod_sum (fun (_ : Fin n) (b : Bool) ↦ law p b)).symm

/-- The existing finite probability law on independent Bernoulli words. -/
def wordLaw (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) : Law (Word n) where
  w := prob p
  nonneg x := by
    unfold prob
    apply prod_nonneg
    intro i _
    cases x i <;> simp [law, hp.1, sub_nonneg.mpr hp.2]
  total := prob_total p n

def centered (p : ℝ) {n : ℕ} (x : Word n) : ℝ := log (prob p x) + n * binEntropy p

def noise (p : ℝ) (b : Bool) : ℝ := log (law p b) + binEntropy p

def variance (p : ℝ) : ℝ := ∑ b, law p b * noise p b ^ 2

theorem noise_mean (p : ℝ) : ∑ b, law p b * noise p b = 0 := by
  simp [law, noise, binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
  ring

theorem centered_cons (hp : p ∈ Set.Ioo (0:ℝ) 1) (b : Bool) (x : Word n) :
    centered p (Fin.cons b x) = noise p b + centered p x := by
  rw [centered, prob_cons, log_mul (law_pos hp _).ne' (prob_pos hp _).ne', centered, noise]
  push_cast
  ring

theorem centered_mean (hp : p ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) :
    ∑ x : Word n, prob p x * centered p x = 0 := by
  induction n with
  | zero => simp [centered, prob]
  | succ n ih =>
    rw [Core.InformationTheory.BinaryAdder.sum_cons]
    have h (b : Bool) : ∑ x : Word n, prob p (Fin.cons b x) * centered p (Fin.cons b x) =
        law p b * noise p b := by
      simp only [prob_cons, centered_cons hp, mul_add, sum_add_distrib, mul_assoc,
        ← mul_sum, ← sum_mul, prob_total, ih]
      ring
    simp only [h, noise_mean]

theorem centered_square (hp : p ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) :
    ∑ x : Word n, prob p x * centered p x ^ 2 = n * variance p := by
  induction n with
  | zero => simp [centered, prob]
  | succ n ih =>
    rw [Core.InformationTheory.BinaryAdder.sum_cons]
    have h (b : Bool) :
        ∑ x : Word n, prob p (Fin.cons b x) * centered p (Fin.cons b x) ^ 2 =
        law p b * noise p b ^ 2 + law p b * (n * variance p) := by
      calc
        _ = law p b * noise p b ^ 2 * (∑ x : Word n, prob p x) +
            2 * law p b * noise p b * (∑ x : Word n, prob p x * centered p x) +
            law p b * (∑ x : Word n, prob p x * centered p x ^ 2) := by
              simp only [prob_cons, centered_cons hp, mul_sum, ← sum_add_distrib]
              exact sum_congr rfl fun x _ ↦ by ring
        _ = _ := by rw [prob_total, centered_mean hp, ih]; ring
    have he : ∑ b, law p b = 1 := by simp [law]
    simp only [h, sum_add_distrib, ← sum_mul, he]
    rw [← variance]
    push_cast
    ring

/-- The information-typical words with a prescribed per-coordinate tolerance. -/
def typical (p ε : ℝ) {n : ℕ} (x : Word n) : Prop := |centered p x| ≤ n * ε

def loss (p : ℝ) {n : ℕ} (f : Word n → Prop) : ℝ :=
  ∑ x, if f x then 0 else prob p x

theorem typical_reindex (p ε : ℝ) (σ : Equiv.Perm (Fin n)) (x : Word n) :
    typical p ε (fun i ↦ x (σ i)) ↔ typical p ε x := by
  simp [typical, centered, prob_reindex]

theorem typical_bounds {ε : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) {x : Word n} (hx : typical p ε x) :
    exp (-(n:ℝ) * (binEntropy p + ε)) ≤ prob p x ∧
    prob p x ≤ exp (-(n:ℝ) * (binEntropy p - ε)) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  unfold centered at hl hu
  rw [← Real.le_log_iff_exp_le (prob_pos hp x), ← Real.log_le_iff_le_exp (prob_pos hp x)]
  constructor <;> linarith

theorem typical_count (hp : p ∈ Set.Ioo (0:ℝ) 1) (ε : ℝ) (n : ℕ) :
    ((univ.filter (typical p ε : Word n → Prop)).card : ℝ) ≤
      exp (n * (binEntropy p + ε)) := by
  let S := univ.filter (typical p ε : Word n → Prop)
  have he : (S.card : ℝ) * exp (-(n:ℝ) * (binEntropy p + ε)) ≤ 1 := by
    calc
      _ = ∑ _x ∈ S, exp (-(n:ℝ) * (binEntropy p + ε)) := by simp
      _ ≤ ∑ x ∈ S, prob p x := sum_le_sum fun _ hx ↦ (typical_bounds hp (mem_filter.mp hx).2).1
      _ ≤ ∑ x : Word n, prob p x := sum_le_sum_of_subset_of_nonneg
        (subset_univ _) (fun x _ _ ↦ (wordLaw p ⟨hp.1.le, hp.2.le⟩ n).nonneg x)
      _ = _ := (wordLaw p ⟨hp.1.le, hp.2.le⟩ n).total
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul] at he
  exact he

theorem loss_bound {ε : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (hε : 0 ≤ ε) (n : ℕ) :
    loss p (typical p ε : Word n → Prop) * (n * ε)^2 ≤ n * variance p := by
  rw [loss, sum_mul, ← centered_square hp]
  apply sum_le_sum
  intro x _
  split
  · rw [zero_mul]
    exact mul_nonneg (prob_pos hp x).le (sq_nonneg _)
  · rename_i h
    apply mul_le_mul_of_nonneg_left _ (prob_pos hp x).le
    have hu : (n:ℝ) * ε ≤ |centered p x| := (lt_of_not_ge h).le
    simpa using pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hε) hu 2

theorem loss_small {ε a : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (hε : 0 < ε) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, loss p (typical p ε : Word n → Prop) ≤ a := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (variance p / (a * ε^2))), eventually_gt_atTop 0] with n hn hn'
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn'
  have he := (div_le_iff₀ (by positivity : 0 < a * ε^2)).mp hn
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (mul_pos hn0 hε))
  refine (loss_bound hp hε.le n).trans ?_
  exact (mul_le_mul_of_nonneg_left he hn0.le).trans_eq (by ring)

end TruthMines.Core.InformationTheory.BernoulliWord
