module

public import TruthMines.MixedCut.Base
public import TruthMines.MixedCut.Restrict

/-!
# Reducing the binary degree in the mixed exponential sum
-/

@[expose] public section

noncomputable section

namespace TruthMines.MixedCut

open Finset

open scoped BigOperators ComplexConjugate

variable {n k l q r d : ℕ} {ω : ℂ}

theorem Fifth.twist (h : Fifth ω) (a b c z : ℕ) (hz : a+c = z) :
    ω^(a+b) * conj (ω^(c+b)) = conj (ω^z) * (ω^2)^a := by
  subst z
  rw [pow_add, pow_add, pow_add, map_mul, map_mul, ← pow_mul, mul_comm 2 a, pow_mul]
  calc
    _ = ω^a * conj (ω^c) * (ω^b * conj (ω^b)) := by ring
    _ = ω^a * conj (ω^c) * (ω^a * conj (ω^a)) := by rw [h.cancel, h.cancel]
    _ = _ := by ring

theorem reduce_degree (e : Split k l n) (B : Point l) (hw : Fifth ω)
    {P : Poly n 2} (hP : P.totalDegree ≤ r+1)
    {Q : Fin q → Poly n 3} (hQ : ∀ i, (Q i).totalDegree ≤ d) :
    ∃ (R : Poly k 2) (q' : ℕ) (S : Fin q' → Poly k 3),
      R.totalDegree ≤ r ∧ (∀ j, (S j).totalDegree ≤ d) ∧
      ∀ A, weighted P Q ω (join e A B) * conj (weighted P Q ω (join e Aᶜ B)) =
        conj (ω^k) * weighted R S (ω^2) A := by
  obtain ⟨R, hr, hval⟩ := binary_restriction e B hP
  obtain ⟨q', S, hs, hsys⟩ := pair_restriction e B hQ
  refine ⟨R, q', S, hr, hs, ?_⟩
  intro A
  have hsize : A.card + Aᶜ.card = k := by simp
  have he : bit (vals S A = 0) =
      bit (vals Q (join e A B) = 0) * bit (vals Q (join e Aᶜ B) = 0) := by
    rw [← bit_mul]
    simp only [bit, hsys A]
  simp only [weighted, join_size, hval, he, sign_add, map_mul, conj_sign, conj_bit]
  have hx := hw.twist _ B.card _ _ hsize
  rw [show ∀ (a b c d e f : ℂ), a*b*c*(d*e*f) = a*d*(b*e)*(c*f) by intros; ring, hx]
  ring

/-- The ternary side can have any number of equations, since it
will be doubled at each binary difference. -/
def MixedEstimate (r d : ℕ) : Prop :=
  ∀ {n q : ℕ} {ω : ℂ}, Fifth ω →
    ∀ {P : Poly n 2}, P.totalDegree ≤ r →
    ∀ {Q : Fin q → Poly n 3}, (∀ i, (Q i).totalDegree ≤ d) →
    ‖𝔼 x, weighted P Q ω x‖ ≤ 16 * rate r d ^ n

theorem step_fixed (ih : MixedEstimate r d) (hw : Fifth ω)
    {P : Poly n 2} (hP : P.totalDegree ≤ r+1)
    {Q : Fin q → Poly n 3} (hQ : ∀ i, (Q i).totalDegree ≤ d)
    (y : Point n) :
    ‖𝔼 x, weighted P Q ω x * conj (weighted P Q ω (symmDiff x y))‖ ≤
      16 * rate r d ^ y.card := by
  obtain ⟨e, he⟩ := split_shift y
  rw [join_mean e]
  apply mean_bound
  intro B
  obtain ⟨R, q', S, hr, hs, hf⟩ := reduce_degree e B hw hP hQ
  simp only [he, hf, ← mul_expect, norm_mul, Complex.norm_conj, norm_pow, hw.unit,
    one_pow, one_mul]
  exact ih hw.squared hr hs


end TruthMines.MixedCut
