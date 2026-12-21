import TruthMines.PlaneValueSemigroup.Columns

/-!
# Removing radial terms without changing the bracket

A correction is polynomial in the first generator. The degree bound on the
bracket and the residue calculation together guarantee this, even when the
second generator has already undergone a long chain of cancellations.
-/

noncomputable section

namespace TruthMines.PlaneValueSemigroup

open Polynomial
open scoped MonomialOrder

variable {K : Type*} [Field K] {o : MonomialOrder (Fin 2)} {P Q : Plane K}
  {U V : Expr K} {a b e : Exp} {d g r i k : ℕ} {s : ℕ → ℕ} {W : ℕ → Expr K}

/-- Subtract one scalar multiple of a lower row times a nonnegative power of `P`. -/
theorem Candidate.reduce (h : Candidate o P Q r U b) (hp : P ≠ 0)
    (hc : Column o P Q V i e) (hi : i < r) (hs : Slower o P Q U b V e)
    (he : o.degree (sub P Q U) = e + k • o.degree P) :
    ∃ T, Candidate o P Q r T b ∧ o.degree (sub P Q T) ≺[o] o.degree (sub P Q U) := by
  have hk := pow_ne_zero k hp
  have hn := mul_ne_zero hk hc.ne
  have hd : o.degree (P ^ k * sub P Q V) = o.degree (sub P Q U) := by
    rw [o.degree_mul hk hc.ne, o.degree_pow, hc.lead, he, add_comm]
  obtain ⟨c, hcn, hlt⟩ := cancel_lead o h.ne hn hd
  let A : Expr K := C (C c * X ^ k) * V
  have ha : A.natDegree < U.natDegree := by
    apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
    rw [hc.index, h.index]
    exact hi
  have hsub : sub P Q A = MvPolynomial.C c * (P ^ k * sub P Q V) := by
    unfold A
    rw [map_mul, sub_C, map_mul, eval_const, map_pow, aeval_X, mul_assoc]
  have hlow : logJ P (sub P Q A) ≠ 0 →
      o.degree (logJ P (sub P Q A)) ≺[o] o.degree (logJ P (sub P Q U)) := by
    have hbr : logJ P (sub P Q A) = MvPolynomial.C c * P ^ k * logJ P (sub P Q V) := by
      unfold A
      rw [map_mul, sub_C, logJ_mul, logJ_eval (logJ_self _), zero_mul, zero_add,
        map_mul, eval_const, map_pow, aeval_X]
    rw [hbr]
    intro hne
    have hl := right_ne_zero_of_mul hne
    have ht := hs hl
    rw [he, ← add_assoc, add_right_comm, map_add, map_add o.toSyn b e] at ht
    have hcc : (MvPolynomial.C c : Plane K) ≠ 0 := MvPolynomial.C_ne_zero.mpr hcn
    rw [o.degree_mul (mul_ne_zero hcc hk) hl, o.degree_mul hcc hk, o.degree_C,
      zero_add, o.degree_pow, h.bracket, add_comm]
    exact (add_lt_add_iff_right _).mp ht
  obtain ⟨hnz, hdeg⟩ := keep_lead o h.live hlow
  have hnew : Candidate o P Q r (U - A) b := by
    refine ⟨h.monic.sub_of_left (degree_lt_degree ha),
      (natDegree_sub_eq_left_of_natDegree_lt ha).trans h.index, ?_, ?_⟩
    · rw [map_sub, logJ_sub]
      exact hnz
    · rw [map_sub, logJ_sub, hdeg, h.bracket]
  refine ⟨U - A, hnew, ?_⟩
  have hnv := hnew.ne
  rw [map_sub, hsub] at hnv ⊢
  exact hlt hnv

/-- Exhaust the current subgroup. Every step lowers the actual monomial order. -/
theorem Rows.exhaust (rows : Rows o P Q a d g r s W)
    (hp : Ray (o.degree P) d a) (hj : logJ P Q ≠ 0)
    (h : Candidate o P Q r U (o.degree (logJ P Q) + s (r-1) • a))
    (slow : ∀ i < r, Slower o P Q U (o.degree (logJ P Q) + s (r-1) • a) (W i) (s i • a)) :
    ∃ T, Candidate o P Q r T (o.degree (logJ P Q) + s (r-1) • a) ∧
      (∀ i < r, Slower o P Q T (o.degree (logJ P Q) + s (r-1) • a) (W i) (s i • a)) ∧
      ∀ t : ℕ, o.degree (sub P Q T) = t • a → ¬g ∣ t := by
  have wf := InvImage.wf (fun T : Expr K => o.toSyn (o.degree (sub P Q T))) o.wellFoundedLT_syn
  induction U using wf.induction with
  | h U ih =>
  by_cases done : ∀ t : ℕ, o.degree (sub P Q U) = t • a → ¬g ∣ t
  · exact ⟨U, h, slow, done⟩
  push Not at done
  obtain ⟨t, ht, dv⟩ := done
  obtain ⟨i, hi, k, hk⟩ := rows.correction dv (h.radial_bound hp hj ht)
  have hn : P ≠ 0 := by
    intro he
    exact hj (by rw [he, logJ_flip, logJ_zero_right, neg_zero])
  have he : o.degree (sub P Q U) = s i • a + k • o.degree P := by
    rw [ht, hk, hp.eq, add_smul, mul_smul]
  obtain ⟨T, hT, hlt⟩ := h.reduce hn (rows.col _ hi) hi (slow _ hi) he
  exact ih T hlt hT (fun j hj' => (slow _ hj').decrease hlt)

end TruthMines.PlaneValueSemigroup
