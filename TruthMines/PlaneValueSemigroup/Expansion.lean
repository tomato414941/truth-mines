import TruthMines.PlaneValueSemigroup.Growth

/-!
# Enlarging the subgroup of radial residues
-/

noncomputable section

namespace TruthMines.PlaneValueSemigroup

open Polynomial
open scoped MonomialOrder

variable {K : Type*} [Field K] {o : MonomialOrder (Fin 2)}
  {P Q : Plane K} {U : Expr K} {a : Exp}
  {d g r t : ℕ} {s : ℕ → ℕ} {W : ℕ → Expr K}

/-- Products triangular in the outer variable. The first block uses power zero. -/
def productRow (r : ℕ) (W : ℕ → Expr K) (U : Expr K) (i : ℕ) : Expr K :=
  W (i % r) * U ^ (i / r)

theorem Rows.product (rows : Rows o P Q a d g r s W) {v : Exp}
    (h : Column o P Q U r v) (i : ℕ) :
    Column o P Q (productRow r W U i) i (s (i%r) • a + (i/r) • v) := by
  have hc := (rows.col _ (Nat.mod_lt i rows.rpos)).mul (h.pow (i/r))
  rw [Nat.mod_add_div'] at hc
  exact hc

theorem Rows.enlarge (rows : Rows o P Q a d g r s W)
    (h : Column o P Q U r (t • a)) (ht : ¬g ∣ t) :
    Rows o P Q a d (g.gcd t) (g / g.gcd t * r) (Block.join r t s)
      (productRow r W U) := by
  refine ⟨rows.grow ht, ?_⟩
  intro i _
  rw [Block.join, add_smul, mul_smul]
  exact rows.product h i

/-- On returning to the old subgroup, the very first cancellation can use an
old row. The new rows will only be needed after this strict decrease. -/
theorem Rows.expand [CharZero K] (rows : Rows o P Q a d g r s W)
    (hp : Ray (o.degree P) d a) (hj : logJ P Q ≠ 0)
    (h : Candidate o P Q r U (o.degree (logJ P Q) + s (r-1) • a))
    (slow : ∀ i < r, Slower o P Q U (o.degree (logJ P Q) + s (r-1) • a) (W i) (s i • a))
    (he : o.degree (sub P Q U) = t • a) (ht : ¬g ∣ t) :
    ∃ r' s' W' V, Rows o P Q a d (g.gcd t) r' s' W' ∧
      Candidate o P Q r' V (o.degree (logJ P Q) + s' (r'-1) • a) ∧
      ∀ i < r', Slower o P Q V (o.degree (logJ P Q) + s' (r'-1) • a) (W' i) (s' i • a) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by
    exact (Nat.lt_trans Nat.zero_lt_one (rows.step_size ht)).ne' : g / g.gcd t ≠ 0)
  have col := h.column
  rw [he] at col
  have big := rows.enlarge col ht
  have hdv := Block.return_dvd g t
  rw [hk] at big hdv
  have hu := h.pow_succ k
  have hval : o.degree (sub P Q (U ^ (k+1))) = ((k+1)*t) • a := by
    rw [map_pow, o.degree_pow, he, mul_smul]
  have hbound : s (r-1) < (k+1)*t + d := by
    have hu' := hu
    rw [he, add_assoc, ← mul_smul, ← add_smul] at hu'
    exact (Nat.le_add_right _ _).trans_lt (hu'.radial_bound hp hj hval)
  obtain ⟨i, hi, l, hl⟩ := rows.correction hdv hbound
  have hn : P ≠ 0 := by
    intro hz
    exact hj (by rw [hz, logJ_flip, logJ_zero_right, neg_zero])
  have hsize : i < (k+1)*r :=
    hi.trans_le (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hrepr : o.degree (sub P Q (U ^ (k+1))) = s i • a + l • o.degree P := by
    rw [hval, hl, hp.eq, add_smul, mul_smul]
  obtain ⟨V, hV, hlt⟩ := hu.reduce hn (rows.col i hi) hsize ((slow i hi).pow_succ k) hrepr
  refine ⟨_, _, _, V, big, ?_, ?_⟩
  · rw [Block.last_join rows.rpos (Nat.succ_pos k), Nat.succ_sub_one, add_smul,
      mul_smul, ← add_assoc, ← he]
    exact hV
  intro j _
  have hj' := Nat.mod_lt j rows.rpos
  have hslow := (slow _ hj').after h (rows.col _ hj') (j/r) k hlt
  rw [Block.last_join rows.rpos (Nat.succ_pos k), Nat.succ_sub_one,
    Block.join, add_smul, add_smul, mul_smul, mul_smul, ← add_assoc, ← he]
  exact hslow

end TruthMines.PlaneValueSemigroup
