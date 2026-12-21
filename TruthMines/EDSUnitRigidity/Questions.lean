module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import TruthMines.EDSFixedAlphabet.Questions

/-! Specifications for minimum nonconstant rank in primitive EDS actions.
The target propositions are proved in Colouring and Main. -/

@[expose] public section

namespace TruthMines.EDSUnitRigidity

open TruthMines.Core.Automata
open TruthMines.EDSFixedAlphabet

universe u v

def mapRank {Q : Type u} [Fintype Q] [DecidableEq Q] (f : Function.End Q) : ℕ :=
  (Finset.univ.image f).card

def MinNonconstantRank {Q : Type u} [Fintype Q] [DecidableEq Q]
    (M : Submonoid (Function.End Q)) (r : ℕ) : Prop :=
  2 ≤ r ∧ (∃ f : M, mapRank f.val = r) ∧
    ∀ f : M, 2 ≤ mapRank f.val → r ≤ mapRank f.val

def groupMaps {Q : Type u} (G : Subgroup (Equiv.Perm Q)) : Set (Function.End Q) :=
  Set.range (fun g : G => (g.val : Q → Q))

def Inside {Q : Type u} (G : Subgroup (Equiv.Perm Q))
    (M : Submonoid (Function.End Q)) : Prop :=
  groupMaps G ⊆ M

def Transitive {Q : Type u} (G : Subgroup (Equiv.Perm Q)) : Prop :=
  ∀ x y : Q, ∃ g : G, g.val x = y

def Preserves {Q : Type u} (G : Subgroup (Equiv.Perm Q)) (E : Setoid Q) : Prop :=
  ∀ (g : G) (x y : Q), E.r x y → E.r (g.val x) (g.val y)

def Primitive {Q : Type u} (G : Subgroup (Equiv.Perm Q)) : Prop :=
  Transitive G ∧
    ∀ E : Setoid Q, Preserves G E →
      (∀ x y, E.r x y → x = y) ∨ (∀ x y, E.r x y)

/-- The action on states has only equality and indiscriminate congruences. -/
def CongruenceFree {Q : Type u} (M : Submonoid (Function.End Q)) : Prop :=
  ∀ E : Setoid Q,
    (∀ (m : M) (x y : Q), E.r x y → E.r (m.val x) (m.val y)) →
      (∀ x y, E.r x y → x = y) ∨ (∀ x y, E.r x y)

def SynchronizingGroup {Q : Type u} (G : Subgroup (Equiv.Perm Q)) : Prop :=
  Transitive G ∧
    ∀ f : Function.End Q, ¬ Function.Bijective f →
      ∃ c : Q, (fun _ => c) ∈ Submonoid.closure (groupMaps G ∪ {f})

/-- Graph of the pairs co-occurring in minimum nonconstant images. -/
noncomputable def minImageGraph {Q : Type u} [Fintype Q] [DecidableEq Q]
    (M : Submonoid (Function.End Q)) (r : ℕ) : SimpleGraph Q where
  Adj x y := x ≠ y ∧ ∃ f : M, mapRank f.val = r ∧
    (∃ p, f.val p = x) ∧ (∃ q, f.val q = y)
  symm := ⟨by
    rintro x y ⟨hne,f,hr,hx,hy⟩
    exact ⟨hne.symm,f,hr,hy,hx⟩⟩
  loopless := ⟨by intro x hx; exact hx.1 rfl⟩

def PrimitiveEDSMinimumRankGraph : Prop :=
  ∀ (Q : Type u) [Fintype Q] [DecidableEq Q]
    (M : Submonoid (Function.End Q)) (G : Subgroup (Equiv.Perm Q)) (r : ℕ),
    IsEDS M → Inside G M → CongruenceFree M → MinNonconstantRank M r →
      let Γ := minImageGraph M r
      (∀ (g : G) (x y : Q), Γ.Adj x y → Γ.Adj (g.val x) (g.val y)) ∧
      (∃ C : Finset Q, C.card = r ∧ (C : Set Q).Pairwise Γ.Adj) ∧
      (∃ f : Q → Fin r, ∀ x y, Γ.Adj x y → f x ≠ f y)

def SynchronizingGroupRigidity : Prop :=
  ∀ (Q : Type u) [Fintype Q] [DecidableEq Q]
    (M : Submonoid (Function.End Q)) (G : Subgroup (Equiv.Perm Q)),
    IsEDS M → Inside G M → SynchronizingGroup G →
      ∀ f : M, Function.Bijective f.val ∨ ∃ c : Q, ∀ x : Q, f.val x = c

def SynchronizingUnitResetBound : Prop :=
  ∀ (Q : Type u) (α : Type v) [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α) (G : Subgroup (Equiv.Perm Q)),
    IsEDS ↥(transitionMonoid A) → Inside G (transitionMonoid A) →
    SynchronizingGroup G → A.IsSynchronizing → A.resetThreshold ≤ 1

end TruthMines.EDSUnitRigidity
