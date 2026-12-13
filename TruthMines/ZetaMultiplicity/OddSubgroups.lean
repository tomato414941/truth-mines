module

public import TruthMines.ZetaMultiplicity.CentralSize
import TruthMines.ZetaMultiplicity.CommutingClasses

/-!
# Large odd-order subgroups in even characteristic

On the nonidentity elements commutation is transitive. Two commuting
conjugates agree or are inverses, and inversion is excluded by odd
order. The conjugation action on commuting classes gives commutativity,
so the trace-coordinate bound applies.
-/

@[expose] public noncomputable section

open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2] {K : Subgroup SL(2,F)}

omit [Fintype F] [CharP F 2] in
theorem tr_conj (g x : SL(2,F)) : tr (MulAut.conj g x) = tr x := by
  rw [MulAut.conj_apply, tr, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
    trace_mul_cycle, ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one,
    Matrix.one_mul]

theorem commute_odd (ho : ∀ y ∈ K, y ≠ 1 → tr y ≠ 0) (a : SL(2,F)) (ha : a ∈ K)
    (b : SL(2,F)) (hb : b ∈ K) : Commute a b := by
  have hn (x : K) (hx : x ≠ 1) : tr x.val ≠ 0 :=
    ho _ x.prop (fun e => hx (Subtype.ext e))
  refine Commute.map (commuting_classes ?_ ?_ (⟨a,ha⟩ : K) ⟨b,hb⟩) K.subtype
  · intro x hx y z hy hz
    exact Subtype.ext (comm_trans (hn x hx) (hy.map K.subtype) (hz.map K.subtype))
  · intro x hx g hc
    by_cases hg : g = 1
    · rw [hg]; exact Commute.one_right _
    have hs : Commute x.val (MulAut.conj g.val x.val) := hc.map K.subtype
    rcases tr_eq_of_comm (hn x hx) hs (tr_conj _ _) with he|he
    · rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at he
      exact Subtype.ext he.symm
    have hu : Commute (g.val*g.val) x.val := by
      have hh : MulAut.conj (g.val*g.val) x.val = x.val := by
        rw [map_mul]
        change MulAut.conj g.val (MulAut.conj g.val x.val) = _
        rw [he,map_inv,he,inv_inv]
      rwa [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at hh
    have hh := ho _ (K.mul_mem g.prop g.prop) (mt (tr_zero g.val).mpr (hn g hg))
    exact Subtype.ext (comm_trans hh hu ((Commute.refl g.val).mul_left (Commute.refl g.val)))

theorem large_odd (hq : Fintype.card F ≤ Nat.card K)
    (ho : ∀ y ∈ K, y ≠ 1 → tr y ≠ 0) : Reflected K :=
  reflected_odd hq ho (commute_odd ho)

end TruthMines.ZetaMultiplicity.Split
