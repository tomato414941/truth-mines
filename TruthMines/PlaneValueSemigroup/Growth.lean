import TruthMines.PlaneValueSemigroup.Reduction

/-!
# Raising a key expression to the order of its residue

The leading bracket of a positive power is a single product. In a mixed row
the summand obtained by differentiating the power dominates. This gives a
weak comparison for every enlarged row, which becomes strict after just one
cancellation against an old row.
-/

noncomputable section

namespace TruthMines.PlaneValueSemigroup

open Polynomial
open scoped MonomialOrder

variable {K : Type*} [Field K] [CharZero K] {o : MonomialOrder (Fin 2)}
  {P Q : Plane K} {U A V : Expr K} {a b e : Exp}
  {d g i r : ℕ} {s : ℕ → ℕ} {W : ℕ → Expr K}

theorem Candidate.pow_succ (h : Candidate o P Q r U b) (k : ℕ) :
    Candidate o P Q ((k+1) * r) (U ^ (k+1)) (b + k • o.degree (sub P Q U)) := by
  have hc : (MvPolynomial.C ((k+1 : ℕ) : K) : Plane K) ≠ 0 :=
    MvPolynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
  have hm := mul_ne_zero hc (pow_ne_zero k h.ne)
  have hcol := h.column.pow (k+1)
  refine ⟨hcol.monic, hcol.index, ?_, ?_⟩
  · rw [map_pow, logJ_pow_succ]
    exact mul_ne_zero hm h.live
  · rw [map_pow, logJ_pow_succ, o.degree_mul hm h.live, o.degree_mul hc (pow_ne_zero _ h.ne),
      o.degree_C, zero_add, o.degree_pow, h.bracket, add_comm]

omit [CharZero K] in
theorem Slower.pow_succ (hs : Slower o P Q U b A e) (k : ℕ) :
    Slower o P Q (U ^ (k+1)) (b + k • o.degree (sub P Q U)) A e := by
  intro ha
  rw [map_pow, o.degree_pow, succ_nsmul, add_comm (k • _), ← add_assoc, add_right_comm b,
    map_add, map_add o.toSyn (b + e)]
  exact add_lt_add_left (hs ha) _

theorem Slower.mixed (hs : Slower o P Q U b A e) (h : Candidate o P Q r U b)
    (hc : Column o P Q A i e) (j : ℕ) (ha : logJ P (sub P Q (A * U ^ j)) ≠ 0) :
    o.degree (logJ P (sub P Q (A * U ^ j))) + o.degree (sub P Q U) ≼[o]
      b + (e + j • o.degree (sub P Q U)) := by
  cases j with
  | zero =>
    simp only [pow_zero, mul_one, zero_smul, add_zero] at ha ⊢
    exact (hs ha).le
  | succ j =>
    have hp := h.pow_succ j
    have hn := mul_ne_zero hc.ne hp.live
    have hl : logJ P (sub P Q A) * sub P Q (U ^ (j + 1)) ≠ 0 →
        o.degree (logJ P (sub P Q A) * sub P Q (U ^ (j + 1))) ≺[o]
          o.degree (sub P Q A * logJ P (sub P Q (U ^ (j + 1)))) := by
      intro he
      have hd := left_ne_zero_of_mul he
      rw [o.degree_mul hd hp.ne, o.degree_mul hc.ne hp.live, hc.lead, hp.bracket, add_comm e]
      exact hs.pow_succ j hd
    rw [map_mul, logJ_mul, (keep_sum o hn hl).2, o.degree_mul hc.ne hp.live, hc.lead,
      hp.bracket, succ_nsmul, add_left_comm e, add_assoc, add_assoc]

theorem Slower.after (hs : Slower o P Q U b A e) (h : Candidate o P Q r U b)
    (hc : Column o P Q A i e) (j k : ℕ)
    (hV : o.degree (sub P Q V) ≺[o] o.degree (sub P Q (U ^ (k+1)))) :
    Slower o P Q V (b + k • o.degree (sub P Q U))
      (A * U ^ j) (e + j • o.degree (sub P Q U)) := by
  intro ha
  have hm := hs.mixed h hc j ha
  rw [map_add]
  refine (add_lt_add_right hV _).trans_le ?_
  · rw [← map_add, map_pow, o.degree_pow, succ_nsmul, add_comm (k • _),
      ← add_assoc, add_right_comm b, map_add, map_add o.toSyn (b + _)]
    exact add_le_add_left hm _

end TruthMines.PlaneValueSemigroup
