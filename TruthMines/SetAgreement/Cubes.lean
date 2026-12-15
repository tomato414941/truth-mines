module

public import TruthMines.SetAgreement.Reduction

/-!
# Optional participants as coordinates of a cube

In a cube (Q,E), processes in Q ∖ E are available throughout. Each i in E
gives a coordinate. On its two faces we either drop i from Q or make it
available throughout. The only cubes needed have at least s + 1 processes
available throughout.

For D ⊆ Q leaving s processes over, sum the cubes (Q,D − i) over i in D.
The faces making a process available cancel in pairs. The faces dropping a
process give exactly the required boundary, and exchanges cancel in pairs
too. Thus a construction on these cubes need not separately track either
the spare processes or the exchange law.
-/

@[expose] public section

namespace TruthMines.SetAgreement

open Finset

variable {P : Type} [DecidableEq P]

/-- The contribution of a vertex to the augmented boundary. -/
def augmentation {Y : Type} [DecidableEq Y] (E : Finset P) (R : Finset Y) : ZMod 2 :=
  if E = ∅ ∧ R = ∅ then 1 else 0

/-- Only cubes of the indicated codimension contribute to a given D. -/
def facets (s : ℕ) (g : Counts P) : Counts P := fun Q D O =>
  if D.card + s = Q.card then augmentation D O + ∑ i ∈ D, g Q (D.erase i) O
  else 0

private theorem flip_mem {D : Finset P} {i j : P} (hi : i ∈ D) (hj : j ∈ D.erase i) :
    j ∈ D ∧ i ∈ D.erase j :=
  ⟨(mem_erase.mp hj).2, mem_erase.mpr ⟨(mem_erase.mp hj).1.symm, hi⟩⟩

private theorem erase_flip (D : Finset P) (i j : P) :
    (D.erase i).erase j = (D.erase j).erase i := by
  ext
  simp only [mem_erase, and_left_comm]

private theorem pairs_swap (D : Finset P) (f : P → P → ZMod 2) :
    (∑ i ∈ D, ∑ j ∈ D.erase i, f i j) = ∑ j ∈ D, ∑ i ∈ D.erase j, f i j := by
  rw [sum_sigma' (σ := fun _ => P), sum_sigma' (σ := fun _ => P)]
  refine sum_nbij' (fun x => ⟨x.2, x.1⟩) (fun x => ⟨x.2, x.1⟩) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  all_goals
    rintro ⟨i,j⟩ h
    exact mem_sigma.mpr (flip_mem (mem_sigma.mp h).1 (mem_sigma.mp h).2)

/-- Removing two different processes without recording their order gives zero. -/
theorem pairs_cancel (D : Finset P) (f : Finset P → ZMod 2) :
    (∑ i ∈ D, ∑ j ∈ D.erase i, f ((D.erase i).erase j)) = 0 := by
  rw [sum_sigma' (σ := fun _ => P)]
  refine sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i,j⟩ _
    dsimp
    rw [erase_flip D i j]
    exact (by decide : ∀ a : ZMod 2, a + a = 0) _
  · rintro ⟨i,j⟩ h _ e
    exact (mem_erase.mp (mem_sigma.mp h).2).1 (congrArg Sigma.fst e)
  · rintro ⟨i,j⟩ h
    exact mem_sigma.mpr (flip_mem (mem_sigma.mp h).1 (mem_sigma.mp h).2)

variable [Fintype P]

/-- A cubical chain map. A zero-dimensional cube has odd augmentation. -/
structure Cubes (s : ℕ) (g : Counts P) : Prop where
  degree : ∀ {Q E O}, E ⊆ Q → E.card + s < Q.card → g Q E O ≠ 0 → O.card = E.card + 1
  faces : ∀ Q E R : Finset P, E ⊆ Q → E.card + s < Q.card →
    boundary (g Q E) R = augmentation E R +
      ∑ i ∈ E, (g (Q.erase i) (E.erase i) R + g Q (E.erase i) R)

namespace Cubes

variable {s : ℕ} {g : Counts P} (h : Cubes s g)

include h in
theorem compatible : Compatible s (facets s g) := by
  constructor
  · intro Q D O hd hn
    unfold facets at hn
    split at hn
    · rename_i he
      refine ⟨he, ?_⟩
      by_cases h0 : D = ∅ ∧ O = ∅
      · simp [h0.1, h0.2]
      simp only [augmentation, ite_eq_right h0, zero_add] at hn
      obtain ⟨i,hi,hi'⟩ := exists_ne_zero_of_sum_ne_zero hn
      have ha := card_erase_add_one hi
      exact (h.degree ((erase_subset i D).trans hd) (by omega) hi').trans ha
    · exact False.elim (hn rfl)
  · intro Q he
    simp [facets, he, augmentation]
  · intro Q D R hq hd
    by_cases he : D.card + s = Q.card
    · have hne : D ≠ ∅ := by intro e; subst D; simp at he; omega
      unfold boundary
      simp only [facets, ite_eq_left he, augmentation, hne, false_and, ite_false, zero_add]
      rw [sum_comm]
      have e (i : P) (hi : i ∈ D) :=
        h.faces Q (D.erase i) R ((erase_subset i D).trans hd)
          (by have := card_erase_add_one hi; omega)
      have ee := sum_congr (s₁ := D) rfl e
      unfold boundary at ee
      rw [ee]
      simp only [sum_add_distrib, pairs_cancel D (fun E => g Q E R), add_zero]
      rw [pairs_swap D (fun i j => g (Q.erase j) ((D.erase i).erase j) R),
        ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have hd' := card_erase_add_one hj
      have hq' := card_erase_add_one (hd hj)
      rw [ite_eq_left (show (D.erase j).card + s = (Q.erase j).card by omega)]
      unfold augmentation
      congr 1
      exact sum_congr rfl fun i _ => by rw [erase_flip D i j]
    · unfold boundary
      rw [sum_eq_zero (fun i _ => by simp [facets, he])]
      symm
      refine sum_eq_zero fun i hi => ?_
      have hd' := card_erase_add_one hi
      have hq' := card_erase_add_one (hd hi)
      simp [facets, show (D.erase i).card + s ≠ (Q.erase i).card by omega]
  · intro Q E O hq _
    by_cases he : E.card + s = Q.card + 1
    · refine Eq.trans ?_ (pairs_cancel E (fun D => g Q D O))
      refine sum_congr rfl fun i hi => ?_
      have hc := card_erase_add_one hi
      have hn : E.erase i ≠ ∅ := by
        intro hx
        rw [hx, card_empty] at hc
        omega
      simp [facets, show (E.erase i).card + s = Q.card by omega, augmentation, hn]
    · refine sum_eq_zero fun i hi => ?_
      have hc := card_erase_add_one hi
      simp [facets, show (E.erase i).card + s ≠ Q.card by omega]

end Cubes

variable {A V S : Type} [DecidableEq A]

/-- Each nonzero term comes from one execution using only processes in Q. -/
def Protocol.OnCubes (M : Protocol P A V S P) (s : ℕ) (g : Counts P) : Prop :=
  ∀ {Q E O}, E ⊆ Q → E.card + s < Q.card → g Q E O ≠ 0 → M.Attains (M.init id) Q O

omit [Fintype P] in
theorem Protocol.OnCubes.supported {M : Protocol P A V S P} {s : ℕ} {g : Counts P}
    (hw : M.OnCubes s g) : M.Supported (facets s g) := by
  intro Q D O hd hn
  by_cases hem : O = ∅
  · exact ⟨[], by simp [Only], by simp [hem]⟩
  simp only [facets, augmentation, hem, and_false, ite_false, zero_add] at hn
  split at hn
  · obtain ⟨i,hi,hi'⟩ := exists_ne_zero_of_sum_ne_zero hn
    have := card_erase_add_one hi
    exact hw ((erase_subset i D).trans hd) (by omega) hi'
  · exact False.elim (hn rfl)

def CubeConstruction : Prop :=
  ∀ {n r : ℕ} (_ : r < n) {V S : Type} (M : Protocol (Fin n) (Fin r) V S (Fin n)),
    M.ObstructionFree → ∃ g, Cubes (r - 1) g ∧ M.OnCubes (r - 1) g

theorem chains_of_cubes (build : CubeConstruction) : ChainConstruction := by
  intro n r hr V S M ho
  obtain ⟨g, hg, hw⟩ := build hr M ho
  exact ⟨_, hg.compatible, hw.supported⟩

end TruthMines.SetAgreement
