module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.Algebra.Group.Commute.Hom

/-!
# A criterion for commutativity from conjugation on commuting classes

Suppose commutation is transitive away from the identity. If conjugating
an element to one commuting with it always fixes it, the group is
abelian. Indeed each nonidentity element has a unique fixed point in
its action on the commuting classes. Counting fixed points gives the
number of classes modulo the group order.
-/

@[expose] public noncomputable section

open Finset MulAction
open scoped Classical

namespace TruthMines.ZetaMultiplicity

variable {G : Type} [Group G] [Fintype G]

private theorem at_most_one (X : Type) [MulAction G X] [Fintype X]
    (hs : Fintype.card X ≤ Fintype.card G)
    (hu : ∀ g : G, g ≠ 1 → ∃ a : X, g • a = a ∧ ∀ b : X, g • b = b → b = a) :
    Subsingleton X := by
  let Ω := Quotient (orbitRel G X)
  let := Fintype.ofFinite Ω
  have he := sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  have h₁ : Fintype.card (fixedBy X (1 : G)) = Fintype.card X := by
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ => mem_fixedBy.mpr (one_smul ..))
  have h₂ : ∑ g ∈ univ.erase (1 : G), Fintype.card (fixedBy X g) = Fintype.card G - 1 := by
    calc
      _ = ∑ _g ∈ univ.erase (1 : G), (1:ℕ) := by
        refine sum_congr rfl fun g hg => ?_
        obtain ⟨a,ha,ha'⟩ := hu g (mem_erase.mp hg).1
        exact Fintype.card_eq_one_iff.mpr ⟨⟨a,mem_fixedBy.mpr ha⟩,
          fun b => Subtype.ext (ha' b (mem_fixedBy.mp b.prop))⟩
      _ = _ := by simp
  rw [← add_sum_erase _ _ (mem_univ (1 : G)), h₁, h₂] at he
  apply Fintype.card_le_one_iff_subsingleton.mp
  change _ = Fintype.card Ω * Fintype.card G at he
  by_cases hn : Fintype.card Ω ≤ 1
  · have := Nat.mul_le_mul_right (Fintype.card G) hn
    omega
  · have := Nat.mul_le_mul_right (Fintype.card G) (show 2 ≤ Fintype.card Ω by omega)
    omega

omit [Fintype G] in
private def conjNonunit (g : G) (x : {x : G // x ≠ 1}) : {x : G // x ≠ 1} :=
  ⟨MulAut.conj g x, (map_ne_one_iff (MulAut.conj g) (MulAut.conj g).injective).mpr x.prop⟩

theorem commuting_classes
    (ht : ∀ x : G, x ≠ 1 → ∀ y z : G, Commute x y → Commute x z → Commute y z)
    (hc : ∀ x : G, x ≠ 1 → ∀ g : G, Commute x (MulAut.conj g x) → Commute x g)
    (a b : G) : Commute a b := by
  let X := {x : G // x ≠ 1}
  let s : Setoid X :=
    { r := fun x y => Commute x.val y.val
      iseqv := ⟨fun _ => Commute.refl _, fun h => h.symm,
        fun {x y z} h k => ht y y.prop x z h.symm k⟩ }
  let Y := Quotient s
  let q := Quotient.mk s
  let act (g : G) : Y → Y := Quotient.map (conjNonunit g)
    (fun _ _ h => Commute.map h (MulAut.conj g))
  let : MulAction G Y :=
    { smul := act
      one_smul := by
        intro y
        induction y using Quotient.inductionOn with | _ x =>
        exact congrArg q (Subtype.ext (show MulAut.conj (1:G) x.val = x.val by simp))
      mul_smul := by
        intro g h y
        induction y using Quotient.inductionOn with | _ x =>
        exact congrArg q (Subtype.ext (show MulAut.conj (g*h) x.val =
          MulAut.conj g (MulAut.conj h x.val) by rw [map_mul]; rfl)) }
  have hs : Fintype.card Y ≤ Fintype.card G :=
    (Fintype.card_le_of_surjective q Quotient.mk_surjective).trans (Fintype.card_subtype_le _)
  have he : Subsingleton Y := by
    refine at_most_one Y hs fun g hg => ⟨q ⟨g,hg⟩, ?_, ?_⟩
    · exact congrArg q (Subtype.ext (show MulAut.conj g g = g by simp [MulAut.conj_apply]))
    intro y hy
    induction y using Quotient.inductionOn with | _ x =>
    exact Quotient.sound (hc x x.prop g (Commute.symm (Quotient.exact hy)))
  by_cases ha : a = 1
  · rw [ha]; exact Commute.one_left _
  by_cases hb : b = 1
  · rw [hb]; exact Commute.one_right _
  exact Quotient.exact (Subsingleton.elim (q ⟨a,ha⟩) (q ⟨b,hb⟩))

end TruthMines.ZetaMultiplicity
