module

public import TruthMines.MixedCut.Fifth
public import TruthMines.MixedCut.Rate

/-!
# The ternary base case for the mixed exponential sum
-/

@[expose] public section

noncomputable section

namespace TruthMines.MixedCut

open Finset

open scoped BigOperators ComplexConjugate

variable {n r d q : ℕ} {ω : ℂ}

theorem ternary_estimate (hc : TernaryBound) (hw : Fifth ω) (hd : 1 ≤ d)
    {Q : Fin q → Poly n 3} (hQ : ∀ i, (Q i).totalDegree ≤ d) :
    ‖𝔼 x, bit (vals Q x = 0) * ω^x.card‖ ≤ 16 * rate 0 d ^ n := by
  let F := fun a x => bit (value (linPoly a Q) x = 0) * ω^x.card
  have hf : ‖𝔼 a, 𝔼 x, F a x‖ ≤ 8 * rate 0 d ^ n := by
    apply mean_bound
    intro a
    apply (fifth_estimate hc hw hd (linPoly_degree a hQ)).trans
    linarith [block_floor hd n]
  have hg : ‖𝔼 x : Point n, ω^x.card‖ ≤ 8 * rate 0 d ^ n := by
    have h := fifth_estimate hc hw hd (P := (0 : Poly n 3)) (by simp)
    simp only [value, map_zero, bit, ↓reduceIte, one_mul] at h
    exact h.trans (by linarith [block_floor hd n])
  have he : 2 * (𝔼 x, bit (vals Q x = 0) * ω^x.card) =
      3 * (𝔼 a, 𝔼 x, F a x) - 𝔼 x : Point n, ω^x.card := by
    rw [expect_comm _ _ F, mul_expect, mul_expect, ← expect_sub_distrib]
    apply expect_congr rfl
    intro x _
    rw [← mul_assoc, mean_ternary, sub_mul, one_mul, mul_assoc, expect_mul]
    simp only [F, linPoly_value]
    rfl
  have hh := norm_sub_le (3 * (𝔼 a, 𝔼 x, F a x)) (𝔼 x : Point n, ω^x.card)
  rw [← he, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_ofNat] at hh
  linarith

def weighted (P : Poly n 2) (Q : Fin q → Poly n 3) (ω : ℂ) (x : Point n) : ℂ :=
  sign (value P x) * bit (vals Q x = 0) * ω^x.card

theorem binary_base (hc : TernaryBound) (hw : Fifth ω) (hd : 1 ≤ d)
    {P : Poly n 2} (hP : P.totalDegree ≤ 0)
    {Q : Fin q → Poly n 3} (hQ : ∀ i, (Q i).totalDegree ≤ d) :
    ‖𝔼 x, weighted P Q ω x‖ ≤ 16 * rate 0 d ^ n := by
  have he : ∀ x, weighted P Q ω x =
      sign (P.coeff 0) * (bit (vals Q x = 0) * ω^x.card) := by
    intro x
    have hv : value P x = P.coeff 0 := by
      calc
        _ = value (MvPolynomial.C (P.coeff 0)) x :=
          congrArg (fun U => value U x)
            (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hP))
        _ = _ := by simp [value]
    rw [weighted, hv, mul_assoc]
  simp only [he, ← mul_expect, norm_mul, sign_norm, one_mul]
  exact ternary_estimate hc hw hd hQ


end TruthMines.MixedCut
