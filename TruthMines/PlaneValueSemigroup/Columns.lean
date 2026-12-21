import TruthMines.PlaneValueSemigroup.Substitution
import TruthMines.PlaneValueSemigroup.Residues
import TruthMines.PlaneValueSemigroup.Ray

/-!
# Triangular rows and the invariant for the next monic expression

The strict comparison of losses is written by adding exponents on opposite sides.
It makes sense for every monomial order even when the coordinate differences
would have different signs.
-/

noncomputable section

namespace TruthMines.PlaneValueSemigroup

open Polynomial
open scoped MonomialOrder

variable {K : Type*} [Field K]

/-- A monic expression of outer degree `n` and leading exponent `e` after substitution. -/
structure Column (o : MonomialOrder (Fin 2)) (P Q : Plane K) (W : Expr K)
    (n : ℕ) (e : Exp) : Prop where
  monic : W.Monic
  index : W.natDegree = n
  ne : sub P Q W ≠ 0
  lead : o.degree (sub P Q W) = e

/-- Monic representatives of a complete subgroup of the radial residues. -/
structure Rows (o : MonomialOrder (Fin 2)) (P Q : Plane K) (a : Exp)
    (d g r : ℕ) (s : ℕ → ℕ) (W : ℕ → Expr K) : Prop extends Block d g r s where
  col : ∀ i < r, Column o P Q (W i) i (s i • a)

/-- The next monic expression, tracked by the leading term of its bracket with `P`. -/
structure Candidate (o : MonomialOrder (Fin 2)) (P Q : Plane K) (r : ℕ)
    (U : Expr K) (b : Exp) : Prop where
  monic : U.Monic
  index : U.natDegree = r
  live : logJ P (sub P Q U) ≠ 0
  bracket : o.degree (logJ P (sub P Q U)) = b

/-- The bracket of a row is strictly smaller relative to its value than the
bracket of the candidate is relative to the candidate's value. -/
def Slower (o : MonomialOrder (Fin 2)) (P Q : Plane K) (U : Expr K) (b : Exp)
    (W : Expr K) (e : Exp) : Prop :=
  logJ P (sub P Q W) ≠ 0 →
    o.degree (logJ P (sub P Q W)) + o.degree (sub P Q U) ≺[o] b + e

variable {o : MonomialOrder (Fin 2)} {P Q : Plane K} {U V : Expr K}
  {a b e f : Exp} {d g r n m : ℕ} {s : ℕ → ℕ} {W : ℕ → Expr K}

theorem Column.mul (h : Column o P Q U n e) (h' : Column o P Q V m f) :
    Column o P Q (U * V) (n + m) (e + f) where
  monic := h.monic.mul h'.monic
  index := by rw [natDegree_mul h.monic.ne_zero h'.monic.ne_zero, h.index, h'.index]
  ne := by rw [map_mul]; exact mul_ne_zero h.ne h'.ne
  lead := by rw [map_mul, o.degree_mul h.ne h'.ne, h.lead, h'.lead]

theorem Column.pow (h : Column o P Q U n e) (j : ℕ) :
    Column o P Q (U ^ j) (j * n) (j • e) where
  monic := h.monic.pow _
  index := by rw [natDegree_pow, h.index]
  ne := by rw [map_pow]; exact pow_ne_zero _ h.ne
  lead := by rw [map_pow, o.degree_pow, h.lead]

theorem Candidate.ne (h : Candidate o P Q r U b) : sub P Q U ≠ 0 := by
  intro hz
  exact h.live (by rw [hz, logJ_zero_right])

theorem Candidate.column (h : Candidate o P Q r U b) :
    Column o P Q U r (o.degree (sub P Q U)) :=
  ⟨h.monic, h.index, h.ne, rfl⟩

theorem Candidate.radial_bound {t S : ℕ}
    (hp : Ray (o.degree P) d a) (hj : logJ P Q ≠ 0)
    (h : Candidate o P Q r U (o.degree (logJ P Q) + S • a))
    (ht : o.degree (sub P Q U) = t • a) : S < t + d := by
  have hle := logJ_le o P (sub P Q U)
  rw [h.bracket, hp.eq, ht, add_comm (d • a), ← add_smul, map_add] at hle
  have hpos := o.toSyn_lt_iff_ne_zero.mpr
    (mt (o.toSyn_eq_zero_iff _).mp (logJ_degree_ne o hj))
  exact (ray_strict o hp.ne).lt_iff_lt.mp ((lt_add_of_pos_left _ hpos).trans_le hle)

theorem Slower.decrease (hv : o.degree (sub P Q V) ≺[o] o.degree (sub P Q U))
    {A : Expr K} (h : Slower o P Q U b A e) : Slower o P Q V b A e := by
  intro ha
  apply lt_trans _ (h ha)
  rw [map_add, map_add]
  exact add_lt_add_right hv _

end TruthMines.PlaneValueSemigroup
