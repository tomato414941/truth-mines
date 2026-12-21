module

public import TruthMines.MixedCut.Boundary
public import TruthMines.MixedCut.Formula
public import TruthMines.MixedCut.Decay

/-!
# Combining ternary approximation and binary systems at the boundary
-/

@[expose] public section

noncomputable section

namespace TruthMines.MixedCut

open Finset

open scoped BigOperators Classical

variable {n k r t h s b : ℕ} {ω : ℂ}

theorem small_miss {E : Point n → Prop} [DecidablePred E]
    {P : Fin k → Poly n 2} {g : Point n → ZMod 3} {R : Poly n 3}
    (he : ∀ x, E x ↔ (∀ j, value (P j) x = 0) ∧ g x = 0)
    (hbad : (univ.filter fun x => value R x ≠ g x).card * 3^t ≤ s*2^n)
    (hs : s * 2^(2*b+2) ≤ 3^t) :
    (𝔼 x, miss E (exactSystem P (fun _ : Fin 1 => R)) x) ≤ 1/2^(2*b+2) := by
  let D := univ.filter fun x => value R x ≠ g x
  have h : D.card * 2^(2*b+2) ≤ 2^n := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 3^t)
    calc
      _ = (D.card * 3^t) * 2^(2*b+2) := by ring
      _ ≤ (s*2^n) * 2^(2*b+2) := Nat.mul_le_mul_right _ hbad
      _ = 2^n * (s * 2^(2*b+2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hs
  have h' : (D.card:ℝ) * 2^(2*b+2) ≤ 2^n := by exact_mod_cast h
  have hle (x : Point n) : miss E (exactSystem P (fun _ : Fin 1 => R)) x ≤
      if value R x ≠ g x then (1:ℝ) else 0 := by
    by_cases hf : value R x = g x
    · have heq : E x ↔ exactSystem P (fun _ : Fin 1 => R) x := by
        simp [exactSystem, vals_zero, hf, he]
      simp [miss, heq, hf]
    · simp only [miss, hf, ne_eq, not_false_eq_true, ↓reduceIte]
      split <;> norm_num
  apply (expect_le_expect fun x _ => hle x).trans
  rw [Fintype.expect_eq_sum_div_card, sum_boole, card_point, Nat.cast_pow, Nat.cast_ofNat]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by rw [one_mul]; exact h')

theorem mixed_pairs (hc : TernaryBound) (hw : Fifth ω) (ht : 1 ≤ t)
    (hs : s * 2^(2*b+2) ≤ 3^t) (hp : Regime n r ((2*t)^h) b)
    {E : Point n → Prop} [DecidablePred E] (he : Mixed n h s r E) (u : ℕ) :
    ‖pairs ω u E‖ ≤ 1/2^(2*b) := by
  obtain ⟨k, P, g, hP, hg, he⟩ := he
  obtain ⟨R, hR, hbad⟩ := approximate hg ht
  let Q := fun _ : Fin 1 => R
  have h1 := (exact_pairs hc hw hp.hd hP (Q := Q) (fun _ => hR) u).trans (averaged_decay hp)
  have h2 := small_miss he hbad hs
  apply (pair_stable E (exactSystem P Q) u hw).trans
  apply (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 2))).trans
  rw [pow_add, pow_add]
  exact le_of_eq (by ring)

theorem mass_to_card {a b n : ℕ} (h : ((a:ℝ)/2^n)^2 ≤ 1/2^(2*b)) :
    2^b * a ≤ 2^n := by
  have h' : (a:ℝ)/2^n ≤ 1/2^b := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow (1:ℝ), one_pow, ← pow_mul, Nat.mul_comm b]
    exact h
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm] at h'
  exact_mod_cast h'


end TruthMines.MixedCut
