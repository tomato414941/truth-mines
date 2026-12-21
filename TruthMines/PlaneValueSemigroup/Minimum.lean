import TruthMines.PlaneValueSemigroup.Triangular
import Mathlib.Data.Finsupp.MonomialOrder.DegLex

/-!
# The exact minimum with arbitrary leading coefficient

Graded lexicographic order turns the lower bound on the leading exponent of
each row into an attained minimum of total degree. The last step in each block
has a size determined by the Jacobian.
-/

noncomputable section

namespace TruthMines.PlaneValueSemigroup

open TruthMines.JacobianConjecture
open scoped MonomialOrder

variable {K : Type*} [Field K] {o : MonomialOrder (Fin 2)} {P Q : Plane K}

theorem Terminal.pivot_zero (D : Terminal o P Q) : D.s 0 • D.a = 0 := by
  have h := (D.triangular one_ne_zero).2.1
  simp only [Polynomial.natDegree_one, map_one, MonomialOrder.degree_one, map_zero,
    Terminal.pivot, Nat.zero_mod, Nat.zero_div, zero_smul, add_zero] at h
  exact (o.toSyn_eq_zero_iff _).mp (le_antisymm h (by simp))

theorem Terminal.pivot_shift (D : Terminal o P Q) {k : ℕ} (hk : 0 < k) :
    D.pivot (k*D.r) + o.degree P =
      D.pivot (k*D.r-1) + o.degree (jacobianBracket P Q) + xyExp 1 1 := by
  obtain ⟨hr, hd⟩ := Block.last_index D.rows.rpos hk
  rw [pivot, pivot, Nat.mul_mod_left, Nat.mul_div_cancel _ D.rows.rpos, D.pivot_zero,
    zero_add, hr, hd]
  calc
    k • D.v + o.degree P = (k-1) • D.v + (o.degree P + D.v) := by
      rw [add_comm (o.degree P), ← add_assoc, ← succ_nsmul, Nat.sub_add_cancel hk]
    _ = _ := by rw [← D.shift]; ac_rfl

open MonomialOrder

theorem degLex_mono {e f : Exp} (h : e ≼[degLex] f) :
    Finsupp.degree e ≤ Finsupp.degree f :=
  Finsupp.DegLex.monotone_degree (degLex_le_iff.mp h)

theorem total_eq (F : Plane K) : F.totalDegree = Finsupp.degree (degLex.degree F) := by
  by_cases hf : F = 0
  · simp [hf]
  apply le_antisymm
  · apply Finset.sup_le
    intro e he
    exact degLex_mono (degLex.le_degree he)
  · exact MvPolynomial.le_totalDegree (degLex.degree_mem_support hf)

/-- Exact minimum at every index. Attainment comes from a monic product,
but no restriction on the leading coefficient enters the lower bound. -/
theorem Terminal.minimum (D : Terminal degLex P Q) (n : ℕ) :
    minDegree P Q n = Finsupp.degree (D.pivot n) := by
  unfold minDegree
  apply IsLeast.csInf_eq
  constructor
  · have h := D.column n
    exact ⟨_, h.index, h.ne, by rw [total_eq, h.lead]⟩
  · rintro _ ⟨H, he, hn, rfl⟩
    have hh : H ≠ 0 := fun e => hn (by rw [e, map_zero])
    rw [total_eq, ← he]
    exact degLex_mono (D.triangular hh).2.1

theorem Terminal.blocks_count (D : Terminal degLex P Q) :
    P.totalDegree = D.g * Finsupp.degree D.a * D.r := by
  rw [total_eq, D.ray.eq, map_nsmul, smul_eq_mul, ← D.rows.size]
  ac_rfl

theorem Terminal.degree_jump (D : Terminal degLex P Q) :
    minDegree P Q P.totalDegree + P.totalDegree =
      minDegree P Q (P.totalDegree - 1) + (jacobianBracket P Q).totalDegree + 2 := by
  have he := D.blocks_count
  have hp : P.totalDegree ≠ 0 :=
    mt degLex.degree_eq_zero_iff_totalDegree_eq_zero.mpr D.p_ne
  have hk : 0 < D.g * Finsupp.degree D.a :=
    Nat.pos_of_ne_zero (fun h => hp (by rw [he, h, zero_mul]))
  have h := D.pivot_shift hk
  rw [← he] at h
  have h' := congrArg Finsupp.degree h
  have hxy : Finsupp.degree (xyExp 1 1) = 2 := by
    simp [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  simp only [map_add, hxy, ← total_eq] at h'
  rw [D.minimum, D.minimum]
  exact h'

end TruthMines.PlaneValueSemigroup
