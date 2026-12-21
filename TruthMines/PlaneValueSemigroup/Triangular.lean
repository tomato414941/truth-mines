import TruthMines.PlaneValueSemigroup.Pivots

/-!
# Optimality at every outer degree

The leading exponent after substitution is one of the occupied positions.
The last row cannot disappear, since every smaller row has disjoint positions.
This proves optimality even for competitors with nonconstant leading coefficient.
-/

noncomputable section

namespace TruthMines.PlaneValueSemigroup

open Polynomial
open scoped MonomialOrder

variable {K : Type*} [Field K] {o : MonomialOrder (Fin 2)} {P Q : Plane K}

namespace Terminal

variable (D : Terminal o P Q)

/-- No polynomial interaction between rows can cancel the top position. -/
theorem triangular {H : Expr K} (hh : H ≠ 0) :
    sub P Q H ≠ 0 ∧ D.pivot H.natDegree ≼[o] o.degree (sub P Q H) ∧
    ∃ i ≤ H.natDegree, ∃ x : ℕ, o.degree (sub P Q H) = D.pivot i + x • o.degree P := by
  induction H using (measure (fun q : Expr K => q.natDegree)).wf.induction with
  | h H ih =>
    let n := H.natDegree
    let F := C H.leadingCoeff * productRow D.r D.W D.U n
    let T := H - F
    obtain ⟨hf, he⟩ := D.multiple (leadingCoeff_ne_zero.mpr hh) n
    have hd : o.degree (sub P Q F) = D.pivot n + H.leadingCoeff.natDegree • o.degree P := he
    have hle : D.pivot n ≼[o] o.degree (sub P Q F) := by
      rw [hd, map_add]
      exact o.le_add_right _ _
    have heq : sub P Q T + sub P Q F = sub P Q H := by
      rw [← map_add, sub_add_cancel]
    by_cases ht : T = 0
    · rw [ht, map_zero, zero_add] at heq
      rw [← heq]
      exact ⟨hf, hle, n, le_rfl, _, hd⟩
    have hz := D.column n
    have hlt : T.natDegree < n := peel hh hz.monic hz.index ht
    obtain ⟨hn, _, i, hi, x, hx⟩ := ih T hlt ht
    have hin := hi.trans_lt hlt
    have hne : o.toSyn (o.degree (sub P Q T)) ≠ o.toSyn (o.degree (sub P Q F)) := by
      intro eq
      have e := o.toSyn.injective eq
      rw [hd, hx] at e
      exact hin.ne (D.distinguish e).1
    rcases lt_or_gt_of_ne hne with h₁ | h₂
    · obtain ⟨hnz, hv⟩ := keep_sum o hf (fun _ => h₁)
      rw [heq] at hnz hv
      exact ⟨hnz, hv.symm ▸ hle, n, le_rfl, _, hv.trans hd⟩
    · obtain ⟨hnz, hv⟩ := keep_sum o hn (fun _ => h₂)
      rw [add_comm, heq] at hnz hv
      refine ⟨hnz, ?_, i, hin.le, x, hv.trans hx⟩
      rw [hv]
      exact hle.trans h₂.le

end Terminal

end TruthMines.PlaneValueSemigroup
