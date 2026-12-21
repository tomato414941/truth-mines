import TruthMines.PlaneValueSemigroup.Leading

/-!
# Brackets under substitution and cancellation of a leading term
-/

noncomputable section

namespace TruthMines.PlaneValueSemigroup

open Polynomial
open scoped MonomialOrder

variable {K : Type*} [Field K] {P Q R : Plane K}

@[simp] theorem sub_C (P Q : Plane K) (c : Polynomial K) :
    sub P Q (C c) = aeval P c :=
  eval₂_C (aeval P).toRingHom Q

@[simp] theorem sub_X (P Q : Plane K) : sub P Q X = Q :=
  eval₂_X (aeval P).toRingHom Q

@[simp] theorem eval_const (P : Plane K) (c : K) :
    aeval P (C c) = MvPolynomial.C c :=
  aeval_C P c

theorem logJ_flip (P Q : Plane K) : logJ P Q = -logJ Q P := by
  unfold logJ TruthMines.JacobianConjecture.jacobianBracket
  ring

theorem logJ_eval (h : logJ R P = 0) (c : Polynomial K) :
    logJ R (aeval P c) = 0 := by
  induction c using Polynomial.induction_on with
  | C a => rw [eval_const, logJ_C_right]
  | add f g hf hg => rw [map_add, logJ_add, hf, hg, zero_add]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, logJ_mul, ih, h, zero_mul, mul_zero, zero_add]

theorem logJ_vanish (hp : logJ R P = 0) (hq : logJ R Q = 0) (H : Expr K) :
    logJ R (sub P Q H) = 0 := by
  induction H using Polynomial.induction_on with
  | C c => rw [sub_C, logJ_eval hp]
  | add f g hf hg => rw [map_add, logJ_add, hf, hg, zero_add]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, sub_X, logJ_mul, ih, hq, zero_mul, mul_zero, zero_add]

theorem logJ_dependent (h : logJ P Q = 0) (F G : Expr K) :
    logJ (sub P Q F) (sub P Q G) = 0 := by
  apply logJ_vanish _ _ G
  · rw [logJ_flip, logJ_vanish (logJ_self _) h, neg_zero]
  · have h' : logJ Q P = 0 := by rw [logJ_flip, h, neg_zero]
    rw [logJ_flip, logJ_vanish h' (logJ_self _), neg_zero]

variable (o : MonomialOrder (Fin 2)) {F G : Plane K}

theorem keep_lead (hf : F ≠ 0) (h : G ≠ 0 → o.degree G ≺[o] o.degree F) :
    F - G ≠ 0 ∧ o.degree (F - G) = o.degree F := by
  by_cases hg : G = 0
  · simpa [hg] using hf
  have lt := h hg
  exact ⟨fun he => lt.ne (congrArg (fun t => o.toSyn (o.degree t))
    (sub_eq_zero.mp he).symm), o.degree_sub_of_lt lt⟩

theorem keep_sum (hf : F ≠ 0) (h : G ≠ 0 → o.degree G ≺[o] o.degree F) :
    G + F ≠ 0 ∧ o.degree (G + F) = o.degree F := by
  by_cases hg : G = 0
  · simpa [hg] using hf
  have lt := h hg
  have hd := o.degree_add_eq_right_of_lt lt
  refine ⟨o.ne_zero_of_degree_ne_zero ?_, hd⟩
  rw [hd]
  intro he
  rw [he, map_zero] at lt
  apply lt.not_ge
  simp

theorem cancel_lead (hf : F ≠ 0) (hg : G ≠ 0) (he : o.degree G = o.degree F) :
    ∃ c : K, c ≠ 0 ∧ (F - MvPolynomial.C c * G ≠ 0 →
      o.degree (F - MvPolynomial.C c * G) ≺[o] o.degree F) := by
  let c := o.leadingCoeff F / o.leadingCoeff G
  have hc : c ≠ 0 := div_ne_zero (o.leadingCoeff_ne_zero_iff.mpr hf)
    (o.leadingCoeff_ne_zero_iff.mpr hg)
  refine ⟨c, hc, ?_⟩
  intro hn
  have hd : o.degree (MvPolynomial.C c * G) = o.degree F := by
    rw [o.degree_mul (MvPolynomial.C_ne_zero.mpr hc) hg, o.degree_C, zero_add, he]
  refine lt_of_le_of_ne (o.degree_sub_le.trans ?_) ?_
  · rw [hd, max_self]
  intro eq
  apply o.coeff_degree_ne_zero_iff.mpr hn
  rw [o.toSyn.injective eq, MvPolynomial.coeff_sub]
  have eqc : (MvPolynomial.C c * G).coeff (o.degree F) = o.leadingCoeff F := by
    rw [← hd]
    change o.leadingCoeff _ = _
    rw [o.leadingCoeff_mul, o.leadingCoeff_C]
    exact div_mul_cancel₀ _ (o.leadingCoeff_ne_zero_iff.mpr hg)
  rw [eqc]
  exact sub_self _

end TruthMines.PlaneValueSemigroup
