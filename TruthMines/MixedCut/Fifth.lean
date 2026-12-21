module

public import TruthMines.MixedCut.Averages
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# A fifth root survives every squaring step
-/

@[expose] public section

noncomputable section

namespace TruthMines.MixedCut

open Finset

open scoped BigOperators ComplexConjugate

variable {ω : ℂ} {n d : ℕ}

structure Fifth (ω : ℂ) : Prop where
  pow : ω^5 = 1
  ne : ω ≠ 1

theorem exists_fifth : ∃ ω, Fifth ω := by
  have h := Complex.isPrimitiveRoot_exp 5 (by decide)
  exact ⟨_, h.pow_eq_one, h.ne_one (by decide)⟩

theorem Fifth.unit (h : Fifth ω) : ‖ω‖ = 1 := by
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : (5:ℕ) ≠ 0)).mp
  rw [← norm_pow, h.pow, norm_one]

theorem Fifth.squared (h : Fifth ω) : Fifth (ω^2) := by
  constructor
  · rw [← pow_mul, Nat.mul_comm, pow_mul, h.pow, one_pow]
  · intro e
    apply h.ne
    exact (show ω^5 = ω by rw [show (5:ℕ) = 2*2+1 by rfl, pow_succ, pow_mul,
      e, one_pow, one_mul]).symm.trans h.pow

theorem Fifth.cancel (h : Fifth ω) (i : ℕ) : ω^i * conj (ω^i) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, h.unit, one_pow, one_pow,
    Complex.ofReal_one]

theorem Fifth.cast (h : Fifth ω) (a : ℕ) : ω^(a : ZMod 5).val = ω^a := by
  rw [ZMod.val_natCast]
  calc
    _ = ω^(a % 5 + 5*(a/5)) := by rw [pow_add, pow_mul, h.pow, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

theorem Fifth.zero_sum (h : Fifth ω) : ∑ a : ZMod 5, ω^a.val = 0 := by
  have he : (∑ a : ZMod 5, ω^a.val) * ω = ∑ a : ZMod 5, ω^a.val := by
    rw [sum_mul]
    apply Fintype.sum_equiv (Equiv.addRight (1:ZMod 5))
    intro a
    change ω^a.val * ω = ω^(a+1).val
    simpa only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, pow_succ] using
      (h.cast (a.val+1)).symm
  exact (mul_eq_zero.mp (show (∑ a : ZMod 5, ω^a.val) * (ω-1) = 0 by
    rw [mul_sub, he, mul_one, sub_self])).resolve_right (sub_ne_zero.mpr h.ne)

theorem fifth_estimate (hc : TernaryBound) (hw : Fifth ω) (hd : 1 ≤ d)
    {P : Poly n 3} (hP : P.totalDegree ≤ d) :
    ‖𝔼 x, bit (value P x = 0) * ω^x.card‖ ≤
      4 * (31/32:ℝ)^(n / (2*(16*5*(2*d))^2)) := by
  have h := hc (m := 5) (by decide) (by decide) hd P hP
    (fun a => bit (a = 0)) (fun a => ω^a.val) (fun _ => bit_bound _)
    (fun a => by simp [norm_pow, hw.unit]) hw.zero_sum
  simp only [hw.cast, Nat.cast_ofNat, show (5:ℝ)-1 = 4 by norm_num] at h
  rw [Fintype.expect_eq_sum_div_card, norm_div, card_point, Nat.cast_pow, Nat.cast_ofNat,
    norm_pow, Complex.norm_ofNat, div_le_iff₀ (by positivity), mul_comm]
  exact h


end TruthMines.MixedCut
