module

public import TruthMines.MixedCut.Estimate

/-!
# Two accepted points on the same cut
-/

@[expose] public section

noncomputable section

namespace TruthMines.MixedCut

open Finset

open scoped BigOperators ComplexConjugate

variable {n r d k q : ℕ} {ω : ℂ}

def pairTerm (ω : ℂ) (u : ℕ) (E : Point n → Prop) [DecidablePred E]
    (x z : Point n) : ℂ :=
  bit (x.card + z.card = 2*u) * bit (E x ∧ E z) * ω^x.card

def exactSystem (P : Fin k → Poly n 2) (Q : Fin q → Poly n 3) (x : Point n) : Prop :=
  vals P x = 0 ∧ vals Q x = 0

open scoped Classical

theorem exact_fixed (hc : TernaryBound) (hw : Fifth ω) (hd : 1 ≤ d)
    {P : Fin k → Poly n 2} (hP : ∀ i, (P i).totalDegree ≤ r)
    {Q : Fin q → Poly n 3} (hQ : ∀ i, (Q i).totalDegree ≤ d)
    (u : ℕ) (y : Point n) :
    ‖𝔼 x, pairTerm ω u (exactSystem P Q) x (symmDiff x y)‖ ≤
      16 * rate r d ^ y.card := by
  obtain ⟨e, he⟩ := split_shift y
  rw [join_mean e]
  apply mean_bound
  intro B
  obtain ⟨k', R, hr, hR⟩ := pair_restriction e B hP
  obtain ⟨q', S, hs, hS⟩ := pair_restriction e B hQ
  have hn (A : Point y.card) : A.card + B.card + (Aᶜ.card + B.card) = y.card + 2*B.card := by
    have hh : A.card + Aᶜ.card = y.card := by simp
    omega
  have heq (A : Point y.card) :
      (exactSystem P Q (join e A B) ∧ exactSystem P Q (join e Aᶜ B)) ↔
        vals R A = 0 ∧ vals S A = 0 := by
    rw [hR, hS]
    exact and_and_and_comm
  have hf (A : Point y.card) :
      pairTerm ω u (exactSystem P Q) (join e A B) (symmDiff (join e A B) y) =
        (bit (y.card + 2*B.card = 2*u) * ω^B.card) *
        (bit (vals R A = 0 ∧ vals S A = 0) * ω^A.card) := by
    rw [he, pairTerm, join_size, join_size, hn]
    simp only [bit, heq, pow_add]
    ring
  simp only [hf, ← mul_expect, norm_mul, norm_pow, hw.unit, one_pow, mul_one]
  apply (mul_le_mul_of_nonneg_right (bit_bound _) (norm_nonneg _)).trans
  rw [one_mul]
  exact joint_estimate hc hd hw hr hs

def pairs (ω : ℂ) (u : ℕ) (E : Point n → Prop) [DecidablePred E] : ℂ :=
  𝔼 x, 𝔼 z, pairTerm ω u E x z

theorem exact_pairs (hc : TernaryBound) (hw : Fifth ω) (hd : 1 ≤ d)
    {P : Fin k → Poly n 2} (hP : ∀ i, (P i).totalDegree ≤ r)
    {Q : Fin q → Poly n 3} (hQ : ∀ i, (Q i).totalDegree ≤ d)
    (u : ℕ) :
    ‖pairs ω u (exactSystem P Q)‖ ≤ 16 * ((rate r d + 1)/2)^n := by
  have he : pairs ω u (exactSystem P Q) =
      𝔼 y, 𝔼 x, pairTerm ω u (exactSystem P Q) x (symmDiff x y) := by
    unfold pairs
    rw [expect_comm _ _ (fun y x => pairTerm ω u (exactSystem P Q) x (symmDiff x y))]
    apply expect_congr rfl
    intro x _
    symm
    exact Fintype.expect_bijective (symmDiff x)
      (Function.Involutive.bijective (symmDiff_symmDiff_cancel_left x)) _ _ fun _ => rfl
  rw [he, ← size_mean, mul_expect]
  exact (mean_norm _).trans (expect_le_expect fun y _ => exact_fixed hc hw hd hP hQ u y)


end TruthMines.MixedCut
