import TruthMines.PlaneValueSemigroup.Minimum
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The zero-Jacobian case in the outer-degree filtration

For positive `m = deg P`, put `N = m * deg Q`. In the rectangular space of
expressions of bidegree at most `(N,m)` there are more coefficients than
possible leading positions on one ray. Projecting to those positions produces
a nonzero relation of outer degree at most `m`.
-/

noncomputable section

namespace TruthMines.PlaneValueSemigroup

open TruthMines.JacobianConjecture MonomialOrder Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {m N : ℕ}

private abbrev Box (N m : ℕ) := Fin (N+1) × Fin (m+1)

private def expression (c : Box N m → K) : Expr K :=
  ∑ w, C (C (c w) * X ^ w.1.val) * X ^ w.2.val

private theorem expression_ne {c : Box N m → K} (hc : c ≠ 0) : expression c ≠ 0 := by
  intro he
  apply hc
  funext w
  have h := congrArg (fun q : Expr K => (q.coeff w.2.val).coeff w.1.val) he
  simp only [expression, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at h
  rw [Finset.sum_eq_single w] at h
  · simpa using h
  · intro u _ hu
    by_cases e : w.2.val = u.2.val
    · have hne : w.1.val ≠ u.1.val := fun e' => hu (Prod.ext (Fin.ext e') (Fin.ext e)).symm
      simp [e, hne]
    · simp [e]
  · simp

private theorem expression_bound (c : Box N m → K) : (expression c).natDegree ≤ m := by
  apply natDegree_sum_le_of_forall_le
  intro w _
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow _).le.trans (Nat.le_of_lt_succ w.2.isLt))

private theorem expression_eval (P Q : Plane K) (c : Box N m → K) :
    sub P Q (expression c) =
      ∑ w, MvPolynomial.C (c w) * (P ^ w.1.val * Q ^ w.2.val) := by
  simp only [expression, map_sum, map_mul, sub_C, map_pow, sub_X, eval_const, aeval_X, mul_assoc]

private theorem expression_degree (P Q : Plane K) (c : Box N m → K) :
    (sub P Q (expression c)).totalDegree ≤ N * P.totalDegree + m * Q.totalDegree := by
  rw [expression_eval]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro w _
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_C, zero_add]
  apply (MvPolynomial.totalDegree_mul _ _).trans
  exact Nat.add_le_add ((MvPolynomial.totalDegree_pow _ _).trans
    (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ w.1.isLt)))
    ((MvPolynomial.totalDegree_pow _ _).trans
      (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ w.2.isLt)))

private def projectRay (P Q : Plane K) (a : Exp) (N m L : ℕ) :
    (Box N m → K) →ₗ[K] (Fin L → K) where
  toFun c i := ∑ w, c w * (P ^ w.1.val * Q ^ w.2.val).coeff (i.val • a)
  map_add' c d := by ext; simp [add_mul, Finset.sum_add_distrib]
  map_smul' x c := by ext; simp [Finset.mul_sum, mul_assoc]

private theorem dependence [CharZero K] (hj : jacobianBracket P Q = 0)
    (hp : P.totalDegree ≠ 0) : ∃ H : Expr K, H ≠ 0 ∧ H.natDegree ≤ P.totalDegree ∧
      sub P Q H = 0 := by
  let m := P.totalDegree
  let N := m * Q.totalDegree
  let L := N * m + N + 1
  have hn : degLex.degree P ≠ 0 := mt degLex.degree_eq_zero_iff_totalDegree_eq_zero.mp hp
  obtain ⟨d, a, hr⟩ := exists_ray hn
  let proj := projectRay P Q a N m L
  have hf : ¬Function.Injective proj := by
    intro h
    have he := LinearMap.finrank_le_finrank_of_injective h
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin] at he
    have hm : 0 < m := Nat.pos_of_ne_zero hp
    unfold L at he
    rw [Nat.add_mul, one_mul, Nat.mul_add, Nat.mul_one] at he
    omega
  unfold Function.Injective at hf
  push Not at hf
  obtain ⟨c, b, he, hne⟩ := hf
  have hz : proj (c-b) = 0 := by rw [map_sub, he, sub_self]
  refine ⟨expression (c-b), expression_ne (sub_ne_zero.mpr hne), expression_bound _, ?_⟩
  let F := sub P Q (expression (c-b))
  have hpar : degLex.degree P 0 * degLex.degree F 1 =
      degLex.degree P 1 * degLex.degree F 0 := by
    by_contra h
    exact (logJ_top degLex h).1 (logJ_vanish (logJ_self _) (logJ_eq_zero_iff.mpr hj) _)
  obtain ⟨t, ht⟩ := hr.parallel hpar
  have htl : t < L := by
    have hle : F.totalDegree ≤ N * m + N := expression_degree P Q (c-b)
    rw [total_eq, ht, map_nsmul, smul_eq_mul] at hle
    have hpos := Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff _).mp hr.ne)
    exact Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right _ hpos).trans hle)
  change F = 0
  by_contra h
  apply degLex.coeff_degree_ne_zero_iff.mpr h
  rw [ht]
  unfold F
  rw [expression_eval, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_C_mul]
  exact congrFun hz ⟨t, htl⟩

/-- Padding a relation before adding one gives a competitor of exactly the
prescribed degree and nonzero constant output. -/
theorem zero_minimum [CharZero K] (hj : jacobianBracket P Q = 0) :
    minDegree P Q P.totalDegree = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold minDegree
  apply Nat.sInf_le
  by_cases hp : P.totalDegree = 0
  · exact ⟨1, by simp [hp], by simp, by simp⟩
  obtain ⟨H, hn, hle, he⟩ := dependence hj hp
  let T : Expr K := H * X ^ (P.totalDegree - H.natDegree)
  have ht : T.natDegree = P.totalDegree := by
    unfold T
    rw [natDegree_mul hn (pow_ne_zero _ X_ne_zero), natDegree_X_pow,
      Nat.add_sub_of_le hle]
  have heval : sub P Q (1 + T) = 1 := by
    unfold T
    rw [map_add, map_mul, he, zero_mul, map_one, add_zero]
  refine ⟨1 + T, ?_, by rw [heval]; exact one_ne_zero, by rw [heval]; simp⟩
  have hlt : (1 : Expr K).natDegree < T.natDegree := by
    rw [natDegree_one, ht]
    exact Nat.pos_of_ne_zero hp
  exact (natDegree_add_eq_right_of_natDegree_lt hlt).trans ht

end TruthMines.PlaneValueSemigroup
