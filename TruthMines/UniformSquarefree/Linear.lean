import TruthMines.UniformSquarefree.First

/-! # Affine polynomials and the fixed-divisor obstruction -/

open Real Finset SquarefreeBoxes Polynomial PolynomialPowerFree
open scoped Classical
noncomputable section
namespace UniformSquarefree

def affine (a q : ℕ) : ℤ[X] := C (q : ℤ) * X + C (a : ℤ)

lemma value_affine (a q n : ℕ) : value (affine a q) n = a + q*n := by
  rw [PolynomialPowerFree.value,affine,eval_add,eval_mul,eval_C,eval_X,eval_C,
    ← Nat.cast_mul,← Nat.cast_add,Int.natAbs_natCast,add_comm]

variable {q a : ℕ} {H : ℝ}

lemma affine_degree (a : ℕ) (hq : 0 < q) : (affine a q).natDegree ≤ 1 :=
  (natDegree_linear (Nat.cast_ne_zero.mpr hq.ne')).le

lemma affine_simple (a : ℕ) (hq : 0 < q) : Simple (affine a q) := by
  have hn : (q : ℚ) ≠ 0 := by positivity
  rw [Simple,affine,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_C,
    Polynomial.map_X,map_natCast (algebraMap ℤ ℚ),separable_def,derivative_add,derivative_C_mul,derivative_X,derivative_C,mul_one,add_zero]
  exact ⟨0,C (q : ℚ)⁻¹,by rw [zero_mul,zero_add,← C_mul,inv_mul_cancel₀ hn,C_1]⟩

lemma affine_bounded (ha : (a : ℝ) ≤ H) (hq : (q : ℝ) ≤ H) : Bounded (affine a q) H := by
  have hH := (Nat.cast_nonneg (α := ℝ) _).trans ha
  intro i
  simp only [affine,coeff_add,coeff_C_mul_X,coeff_C]
  split_ifs with h₁ h₂ <;> first | omega | simpa using ha | simpa using hq | simpa using hH

lemma affine_admissible {k : ℕ} (h : Free k (a.gcd q)) :
    Admissible (affine a q) k := by
  intro p
  by_contra! hfix
  have h₀ : p.val^k ∣ a := by simpa [value_affine] using hfix 0
  have h₁ : p.val^k ∣ a + q := by simpa [value_affine] using hfix 1
  exact h p (Nat.dvd_gcd h₀ ((Nat.dvd_add_right h₀).mp h₁))

end UniformSquarefree
