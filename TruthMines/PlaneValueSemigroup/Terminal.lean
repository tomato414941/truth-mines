import TruthMines.PlaneValueSemigroup.Expansion

/-!
# Termination at a transverse leading exponent

There are two descents. Cancellations within a subgroup use the well-order on
monomials. When a new residue is found, the index of the subgroup decreases.
-/

noncomputable section

namespace TruthMines.PlaneValueSemigroup

open TruthMines.JacobianConjecture Polynomial
open scoped MonomialOrder

variable {K : Type*} [Field K]

/-- Data of the final monic rows and the first transverse monic expression. -/
structure Terminal (o : MonomialOrder (Fin 2)) (P Q : Plane K) where
  a : Exp
  d : ℕ
  g : ℕ
  r : ℕ
  s : ℕ → ℕ
  W : ℕ → Expr K
  U : Expr K
  v : Exp
  ray : Ray (o.degree P) d a
  rows : Rows o P Q a d g r s W
  last : Column o P Q U r v
  transverse : o.degree P 0 * v 1 ≠ o.degree P 1 * v 0
  shift : s (r-1) • a + o.degree (jacobianBracket P Q) + xyExp 1 1 = o.degree P + v

variable [CharZero K] {o : MonomialOrder (Fin 2)} {P Q : Plane K}
  {U : Expr K} {a : Exp} {d g r : ℕ} {s : ℕ → ℕ} {W : ℕ → Expr K}

theorem Rows.finish (rows : Rows o P Q a d g r s W)
    (hp : Ray (o.degree P) d a) (hj : logJ P Q ≠ 0)
    (h : Candidate o P Q r U (o.degree (logJ P Q) + s (r-1) • a))
    (slow : ∀ i < r, Slower o P Q U (o.degree (logJ P Q) + s (r-1) • a) (W i) (s i • a)) :
    Nonempty (Terminal o P Q) := by
  induction g using Nat.strong_induction_on generalizing r s W U with
  | h g ih =>
    obtain ⟨T, hc, hs, hstop⟩ := rows.exhaust hp hj h slow
    by_cases he : o.degree P 0 * o.degree (sub P Q T) 1 =
        o.degree P 1 * o.degree (sub P Q T) 0
    · obtain ⟨t, ht⟩ := hp.parallel he
      have hnt := hstop t ht
      obtain ⟨r', s', W', V, big, hV, slower⟩ := rows.expand hp hj hc hs ht hnt
      exact ih _ (rows.smaller hnt) big hV slower
    · refine ⟨⟨a, d, g, r, s, W, T, _, hp, rows, hc.column, he, ?_⟩⟩
      rw [add_assoc, ← logJ_degree o (logJ_ne_iff.mp hj), add_comm, ← hc.bracket]
      exact (logJ_top o he).2

theorem exists_terminal (o : MonomialOrder (Fin 2)) (hj : jacobianBracket P Q ≠ 0) :
    Nonempty (Terminal o P Q) := by
  have hn := logJ_ne_iff.mpr hj
  have hp : o.degree P ≠ 0 := by
    intro he
    apply hn
    rw [logJ_flip, o.eq_C_of_degree_eq_zero he, logJ_C_right, neg_zero]
  obtain ⟨d, a, ray⟩ := exists_ray hp
  have rows : Rows o P Q a d d 1 (fun _ => 0) (fun _ => 1) := by
    refine ⟨Block.initial ray.pos, ?_⟩
    intro i hi
    have hi' : i = 0 := by omega
    exact ⟨monic_one, by simp [hi'], by simp, by simp⟩
  have h : Candidate o P Q 1 X (o.degree (logJ P Q) + (0 : ℕ) • a) :=
    ⟨monic_X, natDegree_X, by rw [sub_X]; exact hn, by simp⟩
  apply rows.finish ray hn h
  intro _ _ hz
  simp at hz

end TruthMines.PlaneValueSemigroup
