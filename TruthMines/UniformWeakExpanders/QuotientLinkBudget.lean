module

public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Nodup
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card

public section

namespace TruthMines.UniformWeakExpanders

open scoped BigOperators
open Relation

private theorem simple_directed_chain {U : Type*} {r : U → U → Prop} {x y : U}
    (h : ReflTransGen r x y) :
    ∃ l : List U, (x :: l).IsChain r ∧ (x :: l).Nodup ∧
      (x :: l).getLast (by simp) = y := by
  classical
  refine ReflTransGen.head_induction_on h ?_ ?_
  · exact ⟨[], by simp⟩
  · intro a b hxy _ ih
    obtain ⟨l, hc, hn, he⟩ := ih
    by_cases hm : a ∈ b :: l
    · obtain ⟨p, q, eq⟩ := List.append_of_mem hm
      have hc' : (p ++ a :: q).IsChain r := eq ▸ hc
      have hn' : (p ++ a :: q).Nodup := eq ▸ hn
      refine ⟨q, hc'.right_of_append, hn'.of_append_right, ?_⟩
      have opt : (b :: l).getLast? = some y := by
        rw [List.getLast?_eq_some_getLast (by simp), he]
      rw [eq, List.getLast?_append_of_ne_nil p (by simp),
        List.getLast?_eq_some_getLast (by simp)] at opt
      exact Option.some.inj opt
    · exact ⟨b :: l, hc.cons_cons hxy, List.nodup_cons.mpr ⟨hm, hn⟩, by simpa using he⟩

/-- A length-indexed walk in an arbitrary directed relation. -/
inductive DWalk {U : Type*} (r : U → U → Prop) : ℕ → U → U → Prop
  | nil (x : U) : DWalk r 0 x x
  | cons {n : ℕ} {x y z : U} : r x y → DWalk r n y z → DWalk r (n+1) x z

private theorem DWalk.append {U : Type*} {r : U → U → Prop} {n k : ℕ} {x y z : U}
    (p : DWalk r n x y) (q : DWalk r k y z) : DWalk r (n+k) x z := by
  induction p with
  | nil => simpa using q
  | cons h _ ih =>
      simpa [Nat.add_right_comm] using DWalk.cons h (ih q)

def QuotientStep {U V : Type*} (r : U → U → Prop) (own : U → V) (a b : V) : Prop :=
  ∃ x y, own x = a ∧ own y = b ∧ r x y

private theorem lift_chain_budget {U V : Type*} {r : U → U → Prop}
    (own : U → V) (cost : V → ℕ)
    (inner : ∀ x y, own x = own y → ∃ k ≤ cost (own x), DWalk r k x y)
    {a : V} {l : List V} (h : (a :: l).IsChain (QuotientStep r own)) :
    ∀ x y : U, own x = a → own y = (a :: l).getLast (by simp) →
      ∃ k ≤ ((a :: l).map cost).sum + l.length, DWalk r k x y := by
  induction l generalizing a with
  | nil =>
      intro x y hx hy
      have hxy : own x = own y := by simpa using hx.trans hy.symm
      obtain ⟨k, hk, hp⟩ := inner x y hxy
      simpa [← hx] using (show ∃ k ≤ cost (own x), DWalk r k x y from ⟨k,hk,hp⟩)
  | cons b l ih =>
      intro x y hx hy
      obtain ⟨v,w,hv,hw,hr⟩ := h.rel
      obtain ⟨i, hi, pi⟩ := inner x v (hx.trans hv.symm)
      obtain ⟨j, hj, pj⟩ := ih h.tail w y hw (by simpa using hy)
      refine ⟨i + (j + 1), ?_, pi.append (DWalk.cons hr pj)⟩
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [hx] at hi
      simp only [List.map_cons, List.sum_cons] at hj
      omega

private theorem sum_nodup_charges {V : Type*} [DecidableEq V] (cost : V → ℕ)
    (l : List V) (h : l.Nodup) :
    (l.map cost).sum = ∑ v ∈ l.toFinset, cost v := by
  induction l with
  | nil => simp
  | cons a l ih =>
      obtain ⟨ha, hl⟩ := List.nodup_cons.mp h
      simp [ih hl, Finset.sum_insert, ha]

/-- A directed quotient reachability witness lifts with each component
charged at most once, plus one physical arc for each quotient step.
The charge is a within-component diameter bound supplied by the caller. -/
theorem quotient_link_sum_budget {U V : Type*} [DecidableEq V] [Fintype V]
    {r : U → U → Prop} (own : U → V) (cost : V → ℕ)
    (inner : ∀ x y, own x = own y → ∃ k ≤ cost (own x), DWalk r k x y)
    {x y : U} (h : ReflTransGen (QuotientStep r own) (own x) (own y)) :
    ∃ k ≤ (∑ v, cost v) + Fintype.card V, DWalk r k x y := by
  obtain ⟨l, hc, hn, hy⟩ := simple_directed_chain h
  obtain ⟨k, hk, hp⟩ := lift_chain_budget own cost inner hc x y rfl hy.symm
  refine ⟨k, hk.trans (Nat.add_le_add ?_ ?_), hp⟩
  · rw [sum_nodup_charges _ _ hn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; exact Nat.zero_le _)
  · have hcard : ((own x :: l).toFinset).card = (own x :: l).length :=
      List.toFinset_card_of_nodup hn
    have := Finset.card_le_univ ((own x :: l).toFinset)
    rw [hcard] at this
    simp only [List.length_cons] at this
    omega

/-- Charge each small ordinary component to its own external boundary. -/
theorem sum_small_component_charges {V : Type*}
    (A : Finset V) (size boundary diameter : V → ℕ) (T D X : ℕ)
    (h₁ : ∀ a ∈ A, diameter a ≤ size a)
    (h₂ : ∀ a ∈ A, size a ≤ T * boundary a)
    (h₃ : (∑ a ∈ A, boundary a) ≤ D*X) :
    (∑ a ∈ A, diameter a) ≤ T * (D*X) := by
  calc
    (∑ a ∈ A, diameter a) ≤ ∑ a ∈ A, size a := Finset.sum_le_sum h₁
    _ ≤ ∑ a ∈ A, T * boundary a := Finset.sum_le_sum h₂
    _ = T * (∑ a ∈ A, boundary a) := (Finset.mul_sum ..).symm
    _ ≤ T * (D*X) := Nat.mul_le_mul_left T h₃


/-- Transit out of a target is never needed in a shortcut certificate.
Restricting physical transitions out of any target preserves a prefix
to a possibly earlier target, including its length bound. -/
theorem DWalk.take_first_terminal {U : Type*} {r q : U → U → Prop}
    (terminal : U → Prop) (allowed : ∀ ⦃a b⦄, r a b → ¬terminal a → q a b)
    {n : ℕ} {x y : U} (p : DWalk r n x y) (hy : terminal y) :
    ∃ z, terminal z ∧ ∃ k ≤ n, DWalk (fun a b => q a b ∧ ¬terminal a) k x z := by
  classical
  induction p with
  | nil => exact ⟨_, hy, 0, le_rfl, .nil _⟩
  | @cons m a b c h _ ih =>
      by_cases hx : terminal a
      · exact ⟨a, hx, 0, Nat.zero_le _, .nil _⟩
      · obtain ⟨z, hz, k, hk, hp⟩ := ih hy
        exact ⟨z, hz, k+1, Nat.succ_le_succ hk, .cons ⟨allowed h hx,hx⟩ hp⟩

end TruthMines.UniformWeakExpanders
