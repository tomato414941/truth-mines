import TruthMines.UniformSquarefree.Linear

/-! # Short squarefree gaps along every admissible progression -/

open Real Finset SquarefreeBoxes Polynomial PolynomialPowerFree
open scoped Classical
noncomputable section
namespace UniformSquarefree

/-- Allows a non-coprime progression. The gcd condition is necessary. -/
theorem first_squarefree {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (a q : ℕ) (H : ℝ), 0 < q → (a : ℝ) ≤ H → (q : ℝ) ≤ H →
      Squarefree (a.gcd q) → ∃ n : ℕ, (n : ℝ) ≤ B * H^ε ∧ Squarefree (a + q*n) := by
  obtain ⟨B,hB,h⟩ := first_power_free 1 (le_refl 2) he
  refine ⟨B,hB,?_⟩
  intro a q H hq ha hq' hg
  have hh : 1 ≤ H := le_trans (by exact_mod_cast hq : (1 : ℝ) ≤ q) hq'
  simpa only [value_affine,free_two] using
    h (affine a q) H (affine_degree a hq) (affine_simple a hq) (affine_bounded ha hq') hh
      (affine_admissible ((free_two _).mpr hg))

/-- The gap immediately after any positive integer is subpolynomial. -/
theorem squarefree_gaps {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℕ, 0 < x →
      ∃ y : ℕ, x < y ∧ (y : ℝ) ≤ x + B * (x : ℝ)^ε ∧ Squarefree y := by
  obtain ⟨B,hB,h⟩ := first_squarefree he
  refine ⟨1 + B * 2^ε,by positivity,?_⟩
  intro x hx
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  obtain ⟨n,hn,hs⟩ := h (x+1) 1 (2 * x) Nat.one_pos
    (by push_cast; linarith) (by push_cast; linarith) (by simp)
  rw [one_mul] at hs
  refine ⟨x+1+n,by omega,?_,hs⟩
  rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)] at hn
  push_cast
  linarith [one_le_rpow hx' he.le]

/-- Every reduced residue class has a positive squarefree representative of
size at most q^(1+ε) times a constant depending only on ε. -/
theorem least_in_progression {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ a q : ℕ, 0 < q → a.Coprime q →
      ∃ y : ℕ, 0 < y ∧ y ≡ a [MOD q] ∧ (y : ℝ) ≤ B * (q : ℝ)^(1+ε) ∧ Squarefree y := by
  obtain ⟨B,hB,h⟩ := first_squarefree he
  refine ⟨1+B,by positivity,?_⟩
  intro a q hq hc
  have hg : (a % q).gcd q = 1 := by
    rw [← Nat.gcd_rec q a, Nat.gcd_comm]
    exact hc
  have hr := Nat.cast_le (α := ℝ) |>.mpr (Nat.mod_lt a hq).le
  obtain ⟨n,hn,hs⟩ := h (a % q) q q hq hr le_rfl (by rw [hg]; simp)
  have heq : a%q + q*n ≡ a%q [MOD q] := by simp [Nat.ModEq,Nat.add_mod]
  refine ⟨_,Nat.pos_of_ne_zero hs.ne_zero,heq.trans (Nat.mod_modEq _ _),?_,hs⟩
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  rw [Real.rpow_add (zero_lt_one.trans_le hq'),Real.rpow_one,Nat.cast_add,Nat.cast_mul]
  linarith [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) q),
    le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) q) (one_le_rpow hq' he.le)]

end UniformSquarefree
