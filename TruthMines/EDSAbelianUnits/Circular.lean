module

public import TruthMines.EDSAbelianUnits.Main
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! Circular automata are covered when the full cycle occurs as an
original word. No cycle letter is adjoined. -/

@[expose] public section

namespace TruthMines.EDSAbelianUnits

open TruthMines.Core.Automata
open TruthMines.EDSFixedAlphabet

variable {Q α : Type*} [Fintype Q] (M : Automaton Q α)

theorem abelian_units_of_cycle (g : Equiv.Perm Q)
    (hg : ((fun x : Q => g x) : Function.End Q) ∈ transitionMonoid M)
    (hc : g.IsCycleOn (Set.univ : Set Q)) : HasAbelianTransitiveUnits M := by
  let G := Subgroup.zpowers g
  let endPerm : Equiv.Perm Q →* Function.End Q := {
    toFun := fun s x => s x
    map_one' := rfl
    map_mul' _ _ := rfl
  }
  refine ⟨G,?_,?_,?_⟩
  · intro x y
    obtain ⟨a,ha⟩ := x.property
    obtain ⟨b,hb⟩ := y.property
    apply Subtype.ext
    change x.val*y.val = y.val*x.val
    rw [← ha,← hb,← zpow_add,← zpow_add,add_comm a b]
  · intro x
    have h : x.val ∈ (Submonoid.powers g : Set (Equiv.Perm Q)) := by
      rw [(isOfFinOrder_of_finite g).powers_eq_zpowers]
      exact x.property
    obtain ⟨k,hk⟩ := h
    change endPerm x.val ∈ transitionMonoid M
    rw [← hk,map_pow]
    exact pow_mem (show endPerm g ∈ transitionMonoid M from hg) k
  · intro x y
    obtain ⟨k,hk⟩ := hc.2 (Set.mem_univ x) (Set.mem_univ y)
    exact ⟨⟨g^k,⟨k,rfl⟩⟩,hk⟩

theorem circular_eds_reset_bound [DecidableEq Q] [Nonempty Q] [Fintype α]
    (he : IsEDS ↥(transitionMonoid M)) (hr : M.IsSynchronizing)
    (g : Equiv.Perm Q) (hg : ((fun x : Q => g x) : Function.End Q) ∈ transitionMonoid M)
    (hc : g.IsCycleOn (Set.univ : Set Q)) :
    M.resetThreshold ≤ 2 * Fintype.card Q - 3 :=
  abelian_units_reset_bound Q α M he (abelian_units_of_cycle M g hg hc) hr

end TruthMines.EDSAbelianUnits
