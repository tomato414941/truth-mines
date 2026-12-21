module

public import TruthMines.MixedCut.Shrink
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.RCLike.Basic

/-!
# Complex averages and expansions of systems over two fields
-/

@[expose] public section

noncomputable section

namespace TruthMines.MixedCut

open Finset

open scoped BigOperators ComplexConjugate

variable {n k p : ℕ}

def bit (A : Prop) [Decidable A] : ℂ := if A then 1 else 0

theorem bit_mul (A B : Prop) [Decidable A] [Decidable B] :
    bit (A ∧ B) = bit A * bit B := by
  by_cases ha : A <;> simp [bit, ha]

theorem bit_bound (A : Prop) [Decidable A] : ‖bit A‖ ≤ 1 := by
  by_cases ha : A <;> simp [bit, ha]

@[simp] theorem conj_bit (A : Prop) [Decidable A] : conj (bit A) = bit A := by
  by_cases ha : A <;> simp [bit, ha]

variable {α : Type} [Fintype α]

theorem mean_norm (f : α → ℂ) : ‖𝔼 i, f i‖ ≤ 𝔼 i, ‖f i‖ :=
  RCLike.norm_expect_le (K := ℂ)

theorem mean_bound [Nonempty α] {f : α → ℂ} {a : ℝ} (h : ∀ i, ‖f i‖ ≤ a) :
    ‖𝔼 i, f i‖ ≤ a :=
  (mean_norm _).trans (expect_le univ_nonempty fun i _ => h i)

theorem conj_mean (f : α → ℂ) : conj (𝔼 i, f i) = 𝔼 i, conj (f i) := by
  simp [Fintype.expect_eq_sum_div_card]

theorem mean_bit (A : α → Prop) [DecidablePred A] :
    (𝔼 i, bit (A i)) = ((univ.filter A).card : ℂ) / Fintype.card α := by
  rw [Fintype.expect_eq_sum_div_card]
  simp only [bit, sum_boole]

theorem mean_combo [Fact p.Prime] (y : Fin k → ZMod p) :
    ((p:ℂ)-1) * bit (y = 0) =
      p * (𝔼 a, bit (comb a y = 0)) - 1 := by
  by_cases h : y = 0
  · simp [h, comb, bit]
  · have hh := comb_fiber h
    rw [← card_filter] at hh
    rw [mean_bit]
    have hc : (↑(univ.filter fun a => comb a y = 0).card : ℂ) * p =
        Fintype.card (Fin k → ZMod p) := by exact_mod_cast hh
    have hn : (Fintype.card (Fin k → ZMod p) : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    rw [← mul_div_assoc, mul_comm (p:ℂ), hc, div_self hn]
    simp [bit, h]

theorem mean_ternary (y : Fin k → ZMod 3) :
    2 * bit (y = 0) = 3 * (𝔼 a, bit (comb a y = 0)) - 1 := by
  have h := mean_combo y
  norm_num at h
  exact h

def sign (y : ZMod 2) : ℂ := if y = 0 then 1 else -1

@[simp] theorem sign_zero : sign 0 = 1 := by simp [sign]

theorem sign_norm (y : ZMod 2) : ‖sign y‖ = 1 := by
  by_cases h : y = 0 <;> simp [sign, h]

@[simp] theorem conj_sign (y : ZMod 2) : conj (sign y) = sign y := by
  by_cases h : y = 0 <;> simp [sign, h]

theorem sign_add (y z : ZMod 2) : sign (y+z) = sign y * sign z := by
  have val : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases val y with rfl|rfl <;> rcases val z with rfl|rfl <;>
    simp only [show (1:ZMod 2) + 1 = 0 by decide, zero_add, add_zero] <;> simp [sign]

theorem mean_binary (y : Fin k → ZMod 2) :
    bit (y = 0) = 𝔼 a, sign (comb a y) := by
  have h := mean_combo y
  norm_num at h
  rw [h, mul_expect, ← Fintype.expect_const (ι := Fin k → ZMod 2) (1:ℂ),
    ← expect_sub_distrib]
  apply expect_congr rfl
  intro a _
  by_cases hz : comb a y = 0 <;> norm_num [sign, bit, hz]


end TruthMines.MixedCut
