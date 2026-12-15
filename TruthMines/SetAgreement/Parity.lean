module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.ZMod.Defs

/-!
# A parity obstruction on a fixed set of distinct inputs

For a set Q of processes, take chains indexed by the subsets D of Q
with s elements left over. A coefficient counts a set O of |D| outputs
modulo two. There are two boundary identities. One relates the boundary
in the output simplex to removing a process from both Q and D. The other
asks that the sum over ways to remove a process just from D vanish.

The trace, which counts the occurrences of D in its own chain, is one.
In particular at least one of the output sets of size |Q| - s occurs.
The proof is finite and uses no topological characterization of progress.
Constructing such chains supported on actual executions is a separate task.
-/

@[expose] public section

namespace TruthMines.SetAgreement

open Finset

abbrev Chain (Y : Type) := Finset Y → ZMod 2

/-- Take the augmented boundary in the full simplex of possible outputs.
Before validity has been used, even an output outside Q is possible. -/
def boundary {Y : Type} [DecidableEq Y] [Fintype Y] (z : Chain Y) (R : Finset Y) :
    ZMod 2 := ∑ i ∈ univ \ R, z (insert i R)

abbrev Counts (P : Type) := Finset P → Finset P → Chain P

variable {P : Type} [DecidableEq P]

/-- The diagonal of a family of chains indexed by D ⊆ Q. -/
def diagonal (f : Counts P) (Q : Finset P) : ZMod 2 :=
  ∑ D ∈ Q.powerset, f Q D D

variable [Fintype P]

structure Compatible (s : ℕ) (f : Counts P) : Prop where
  degree : ∀ {Q D O}, D ⊆ Q → f Q D O ≠ 0 → D.card + s = Q.card ∧ O.card = D.card
  unit : ∀ Q : Finset P, Q.card = s → f Q ∅ ∅ = 1
  boundary : ∀ Q D R : Finset P, s < Q.card → D ⊆ Q →
    boundary (f Q D) R = ∑ i ∈ D, f (Q.erase i) (D.erase i) R
  exchange : ∀ Q E O : Finset P, s < Q.card → E ⊆ Q →
    (∑ i ∈ E, f Q (E.erase i) O) = 0

structure Coherent (s : ℕ) (f : Counts P) : Prop extends Compatible s f where
  carried : ∀ {Q D O}, D ⊆ Q → f Q D O ≠ 0 → O ⊆ Q

namespace Coherent

variable {s : ℕ} {f : Counts P}

private theorem cancel (a b : ZMod 2) (h : a + b = 0) : a = b := by
  have e : ∀ c : ZMod 2, c + c = 0 := by decide
  exact add_right_cancel (h.trans (e b).symm)

omit [Fintype P] in
/-- Count incident pairs from either side of one layer of the subset lattice. -/
theorem sum_incidence (U : Finset P) (g : Finset P → Finset P → ZMod 2) :
    (∑ D ∈ U.powerset, ∑ i ∈ D, g (D.erase i) D) =
      ∑ R ∈ U.powerset, ∑ i ∈ U \ R, g R (insert i R) := by
  rw [sum_sigma' (σ := fun _ => P), sum_sigma' (σ := fun _ => P)]
  refine sum_nbij' (fun x => ⟨x.1.erase x.2, x.2⟩) (fun x => ⟨insert x.2 x.1, x.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨D, i⟩ h
    obtain ⟨hD, hi⟩ := mem_sigma.mp h
    have hu := mem_powerset.mp hD
    exact mem_sigma.mpr ⟨mem_powerset.mpr ((erase_subset i D).trans hu),
      mem_sdiff.mpr ⟨hu hi, notMem_erase i D⟩⟩
  · rintro ⟨R, i⟩ h
    obtain ⟨hR, hi⟩ := mem_sigma.mp h
    exact mem_sigma.mpr ⟨mem_powerset.mpr (insert_subset (mem_sdiff.mp hi).1
      (mem_powerset.mp hR)), mem_insert_self _ _⟩
  · rintro ⟨D, i⟩ h
    simp only [insert_erase (mem_sigma.mp h).2]
  · rintro ⟨R, i⟩ h
    simp only [erase_insert (mem_sdiff.mp (mem_sigma.mp h).2).2]
  · rintro ⟨D, i⟩ h
    simp only [insert_erase (mem_sigma.mp h).2]

/-- Terms which do not contain the new process in their index are expressed
using exchanges that move that process into the index. -/
theorem off (h : Coherent s f) {U : Finset P} {p : P} (hu : s ≤ U.card)
    (hp : p ∉ U) {D : Finset P} (hd : D ⊆ U) :
    f (insert p U) D D =
      ∑ i ∈ D, f (insert p U) (insert p (D.erase i)) D := by
  have hn := notMem_mono hd hp
  have e := h.exchange (insert p U) (insert p D) D
    (by rw [card_insert_of_notMem hp]; omega) (insert_subset_insert p hd)
  rw [sum_insert hn, erase_insert hn] at e
  apply (cancel _ _ e).trans
  refine sum_congr rfl fun i hi => ?_
  have hne : i ≠ p := fun w => hn (w ▸ hi)
  rw [erase_insert_of_ne hne.symm]

/-- In the boundary evaluated at R only one summand can survive. For i in R,
the omitted process i cannot be the source of a decision in the smaller set. -/
theorem face (h : Coherent s f) {U : Finset P} {p : P} (hu : s ≤ U.card)
    (hp : p ∉ U) {R : Finset P} (hr : R ⊆ U) :
    f (insert p U) (insert p R) (insert p R) +
        (∑ i ∈ U \ R, f (insert p U) (insert p R) (insert i R)) = f U R R := by
  have hn := notMem_mono hr hp
  have hd := insert_subset_insert p hr
  have e := (sum_subset (f := fun i => f (insert p U) (insert p R) (insert i R))
    (sdiff_subset_sdiff_left R (subset_univ (insert p U)))
    (fun i hi hn => by
      by_contra hb
      exact hn (mem_sdiff.mpr ⟨h.carried hd hb (mem_insert_self _ _),
        (mem_sdiff.mp hi).2⟩))).trans
      (h.boundary _ _ _ (by rw [card_insert_of_notMem hp]; omega) hd)
  have hs : insert p U \ R = insert p (U \ R) := by
    ext i
    by_cases hi : i = p
    · simp [hi, hn]
    · simp [hi]
  rw [hs, sum_insert (by simp [hp]), sum_insert hn, erase_insert hp, erase_insert hn] at e
  refine e.trans ?_
  rw [sum_eq_zero (fun i hi => ?_), add_zero]
  by_contra hb
  exact notMem_erase i (insert p U)
    (h.carried (erase_subset_erase _ (insert_subset_insert p hr)) hb hi)

/-- Passing from U to U ∪ {p} preserves the parity of the diagonal. -/
theorem insert_eq (h : Coherent s f) {U : Finset P} {p : P}
    (hu : s ≤ U.card) (hp : p ∉ U) : diagonal f (insert p U) = diagonal f U := by
  let g := fun R D => f (insert p U) (insert p R) D
  have a : (∑ D ∈ U.powerset, f (insert p U) D D) =
      ∑ R ∈ U.powerset, ∑ i ∈ U \ R, g R (insert i R) := by
    rw [← sum_incidence]
    exact sum_congr rfl fun _ hd => h.off hu hp (mem_powerset.mp hd)
  unfold diagonal
  rw [sum_powerset_insert hp, a, add_comm, ← sum_add_distrib]
  exact sum_congr rfl fun _ hr => h.face hu hp (mem_powerset.mp hr)

theorem diagonal_eq_one (h : Coherent s f) (Q : Finset P) (hq : s ≤ Q.card) :
    diagonal f Q = 1 := by
  by_cases e : Q.card = s
  · unfold diagonal
    rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
    · exact h.unit _ e
    · intro D hd hne
      by_contra hf
      have ha := (h.degree (mem_powerset.mp hd) hf).1
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
      omega
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < Q.card by omega)
  have hc := card_erase_of_mem hp
  have hg : s ≤ (Q.erase p).card := by omega
  have a := h.insert_eq hg (notMem_erase p Q)
  rw [insert_erase hp] at a
  exact a.trans (h.diagonal_eq_one _ hg)
termination_by Q.card
decreasing_by omega

theorem occurs (h : Coherent s f) (Q : Finset P) (hq : s ≤ Q.card) :
    ∃ D ⊆ Q, D.card + s = Q.card ∧ f Q D D ≠ 0 := by
  have hne : diagonal f Q ≠ 0 := by rw [h.diagonal_eq_one Q hq]; decide
  obtain ⟨D, hd, hn⟩ := exists_ne_zero_of_sum_ne_zero hne
  exact ⟨D, mem_powerset.mp hd, (h.degree (mem_powerset.mp hd) hn).1, hn⟩

end Coherent

end TruthMines.SetAgreement
