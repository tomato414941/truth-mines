module

public import TruthMines.ModularCorrelation.Short
public import TruthMines.ModularCorrelation.Pair
public import TruthMines.ModularCorrelation.Walk

/-!
# Common monomials for all residue classes
-/

@[expose] public section

noncomputable section

namespace TruthMines.ModularCorrelation

open Finset

variable {L m M b : ℕ} {K : Type} [Field K]

/-- Monomial evaluation on a Boolean support. -/
def mono (K : Type) [Field K] {I : Type} [DecidableEq I] (A X : Finset I) : K :=
  if A ⊆ X then 1 else 0

/-- A single family of supports used on every residue class. -/
def family (L M b : ℕ) : Finset (Finset (Fin L)) := by
  classical
  exact univ.filter fun A => A.card ≤ M ∧ Fair univ A b

lemma mem_family {A : Finset (Fin L)} :
    A ∈ family L M b ↔ A.card ≤ M ∧ Fair univ A b := by
  classical
  simp [family]

variable [NeZero m]

private lemma incompatible (hm : 2 ≤ m) (hunit : (m : K) ≠ 0)
    {c : Finset (Fin L) → K} {T A : Finset (Fin L)} {r : ZMod m}
    (ht : 2 * A.card + m*(b+1) ≤ T.card) (hc : Leading c T A) (hf : Fair T A b)
    (hz : Vanishes c T r) : False := by
  induction ha : A.card using Nat.strong_induction_on generalizing T A c r with
  | h a ih =>
    by_cases hb : b < A.card
    · obtain ⟨i,hi,j,hj,hn,hji,hf'⟩ := hf.remove_pair hc.subset hb
      have he := card_erase_of_mem hi
      have hp := card_pos.mpr ⟨i,hi⟩
      refine ih (A.erase i).card (by omega) ?_ (hc.turn hi hj hn hji) hf'
        (hz.turn (hc.subset hi) hj) rfl
      rw [card_erase_of_mem (mem_erase.mpr ⟨ne_of_gt hji,hc.subset hi⟩),
        card_erase_of_mem hj]
      omega
    have hl := Nat.mul_le_mul_left m (show A.card+1 ≤ b+1 by omega)
    exact hc.nonzero (small_vanishing hm hunit (by omega) hc.bound hz A hc.subset)

private lemma covered_eval (z : ↥(family L M b) → K) (X : Finset (Fin L)) :
    cubeEval (fun A => if h : A ∈ family L M b then z ⟨A,h⟩ else 0) X =
      ∑ A : ↥(family L M b), z A * mono K A.val X := by
  classical
  let c (A : Finset (Fin L)) : K := if h : A ∈ family L M b then z ⟨A,h⟩ else 0
  have he : cubeEval c X = ∑ A ∈ family L M b, c A * mono K A X := by
    calc
      _ = ∑ A ∈ (family L M b ∩ X.powerset), c A := by
        symm
        apply sum_subset inter_subset_right
        intro A hA hn
        have hh : A ∉ family L M b := fun h => hn (mem_inter.mpr ⟨h,hA⟩)
        simp [c,hh]
      _ = _ := by
        rw [show family L M b ∩ X.powerset =
            (family L M b).filter (fun A => A ⊆ X) by ext; simp, sum_filter]
        simp [mono]
  change cubeEval c X = _
  rw [he,← sum_attach]
  apply sum_congr
  · rfl
  intro A _
  simp [c,A.property]

/-- Even when the class sizes differ, the same list is independent
on each of the m classes. -/
theorem common_independent (hm : 2 ≤ m) (hunit : (m : K) ≠ 0)
    (hL : 2*M + m*(b+1) ≤ L) (r : ZMod m) (z : ↥(family L M b) → K)
    (hz : ∀ X : Finset (Fin L), (X.card : ZMod m) = r →
      ∑ A : ↥(family L M b), z A * mono K A.val X = 0) :
    ∀ A, z A = 0 := by
  classical
  let c (A : Finset (Fin L)) : K := if h : A ∈ family L M b then z ⟨A,h⟩ else 0
  have hv : Vanishes c univ r := by
    intro X _ hx
    exact (covered_eval z X).trans (hz X hx)
  intro U
  by_contra hu
  let F := univ.filter (fun A : Finset (Fin L) => c A ≠ 0)
  have hF : F.Nonempty := ⟨U.val,by simp [F,c,U.property,hu]⟩
  obtain ⟨B,hB,hmax⟩ := exists_max_image F card hF
  obtain ⟨A,hA,hmin⟩ := exists_min_image (F.filter fun A => A.card = B.card) cost
    ⟨B,mem_filter.mpr ⟨hB,rfl⟩⟩
  obtain ⟨hA,ha⟩ := mem_filter.mp hA
  have hn : c A ≠ 0 := (mem_filter.mp hA).2
  have hmem : A ∈ family L M b := by
    by_contra h
    exact hn (by simp [c,h])
  obtain ⟨hsize,hfair⟩ := mem_family.mp hmem
  have lead : Leading c univ A := by
    refine ⟨subset_univ A,hn,?_,?_⟩
    · intro S _ hs
      by_contra hne
      have h := hmax _ (mem_filter.mpr ⟨mem_univ S,hne⟩)
      omega
    · intro S _ hs hne
      exact hmin _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ S,hne⟩,hs.trans ha⟩)
  exact incompatible hm hunit (by simp; omega) lead hfair hv

end TruthMines.ModularCorrelation
