module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Ordered cliques in binary pairing constructions

An entry above the diagonal records whether the edge is blue. The lower triangle is
free completion data. Bradač's pairing construction has a completion of rank at
most `s - 1` with all diagonal entries one.
-/

@[expose] public section

namespace TruthMines.BinaryRamsey

open Finset

variable {ι : Type*} [LinearOrder ι]

/-- All entries strictly above the diagonal of the indicated principal submatrix are `b`. -/
def ConstantAbove (M : Matrix ι ι (ZMod 2)) (b : ZMod 2) (T : Finset ι) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, i < j → M i j = b

/-- Each clique is counted once. Its vertices are distinct even if their labels agree. -/
noncomputable def cliques (M : Matrix ι ι (ZMod 2)) (b : ZMod 2) (S : Finset ι)
    (k : ℕ) : Finset (Finset ι) := by
  classical
  exact (S.powersetCard k).filter (ConstantAbove M b)


variable {M N : Matrix ι ι (ZMod 2)} {S T U : Finset ι} {b : ZMod 2} {k : ℕ}

theorem mem_cliques : T ∈ cliques M b S k ↔ T ⊆ S ∧ T.card = k ∧ ConstantAbove M b T := by
  classical
  simp only [cliques, mem_filter, mem_powersetCard, and_assoc]

theorem ConstantAbove.mono (ht : ConstantAbove M b T) (h : U ⊆ T) :
    ConstantAbove M b U :=
  fun i hi j hj => ht i (h hi) j (h hj)

theorem ConstantAbove.congr (ht : ConstantAbove M b T) (h : ∀ i ∈ T, ∀ j ∈ T, M i j = N i j) :
    ConstantAbove N b T :=
  fun i hi j hj hij => (h i hi j hj).symm.trans (ht i hi j hj hij)

theorem cliques_mono (h : S ⊆ U) : cliques M b S k ⊆ cliques M b U k := by
  intro T hT
  rw [mem_cliques] at hT ⊢
  exact ⟨hT.1.trans h, hT.2⟩

theorem cliques_congr (h : ∀ i ∈ S, ∀ j ∈ S, M i j = N i j) :
    cliques M b S k = cliques N b S k := by
  ext T
  simp only [mem_cliques]
  exact ⟨fun ⟨hs, hc, ht⟩ => ⟨hs, hc, ht.congr fun i hi j hj => h i (hs hi) j (hs hj)⟩,
    fun ⟨hs, hc, ht⟩ => ⟨hs, hc, ht.congr fun i hi j hj => (h i (hs hi) j (hs hj)).symm⟩⟩

theorem cliques_reverse (M : Matrix ι ι (ZMod 2)) (b : ZMod 2) (S : Finset ι) (k : ℕ) :
    cliques (ι := ιᵒᵈ) M.transpose b S k = cliques M b S k := by
  ext T
  erw [mem_cliques (ι := ιᵒᵈ), mem_cliques (ι := ι)]
  exact ⟨fun ⟨hs, hc, ht⟩ => ⟨hs, hc, fun i hi j hj hij => ht j hj i hi hij⟩,
    fun ⟨hs, hc, ht⟩ => ⟨hs, hc, fun i hi j hj hij => ht j hj i hi hij⟩⟩

/-- All positions of the first set occur before those of the second. -/
def Before (S T : Finset ι) : Prop := ∀ i ∈ S, ∀ j ∈ T, i < j

theorem Before.disjoint (h : Before S T) : Disjoint S T :=
  disjoint_left.mpr fun i hi hi' => (lt_irrefl i) (h i hi i hi')

theorem Before.mono {A B : Finset ι} (h : Before S T) (hA : A ⊆ S) (hB : B ⊆ T) :
    Before A B := fun i hi j hj => h i (hA hi) j (hB hj)

theorem ConstantAbove.union (h : Before S T) (hs : ConstantAbove M b S)
    (ht : ConstantAbove M b T) (hx : ∀ i ∈ S, ∀ j ∈ T, M i j = b) :
    ConstantAbove M b (S ∪ T) := by
  intro i hi j hj hij
  rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
  · exact hs i hi j hj hij
  · exact hx i hi j hj
  · exact False.elim (lt_asymm hij (h j hj i hi))
  · exact ht i hi j hj hij

theorem split_at (S : Finset ι) (m : ℕ) (hm : m ≤ S.card) :
    ∃ A B : Finset ι, A ∪ B = S ∧ Before A B ∧ A.card = m := by
  induction m generalizing S with
  | zero => exact ⟨∅, S, by simp, by simp [Before], rfl⟩
  | succ m ih =>
    have hne : S.Nonempty := card_pos.mp (by omega)
    let i := S.min' hne
    have hi : i ∈ S := min'_mem _ _
    obtain ⟨A,B,e,h,c⟩ := ih (S.erase i) (by rw [card_erase_of_mem hi]; omega)
    have hu : i ∉ A ∪ B := by rw [e]; simp
    refine ⟨insert i A, B, ?_, ?_, ?_⟩
    · rw [insert_union, e, insert_erase hi]
    · intro x hx y hy
      rcases mem_insert.mp hx with rfl | hx
      · have hy' := mem_erase.mp (e ▸ mem_union_right A hy : y ∈ S.erase i)
        exact lt_of_le_of_ne (S.min'_le _ hy'.2) hy'.1.symm
      · exact h x hx y hy
    · rw [card_insert_of_notMem (fun ha => hu (mem_union_left _ ha)), c]

theorem pow_card_le (n r : ℕ) :
    (max 0 ((n : ℝ) - r)) ^ r ≤ (r.factorial : ℝ) * n.choose r := by
  have h : max 0 ((n : ℝ) - r) ≤ ((n + 1 - r : ℕ) : ℝ) := by
    refine max_le (by positivity) ?_
    rw [sub_le_iff_le_add]
    exact_mod_cast (show n ≤ n + 1 - r + r by omega)
  refine (pow_le_pow_left₀ (by positivity) h r).trans ?_
  exact_mod_cast ((Nat.pow_sub_le_descFactorial n r).trans_eq (Nat.descFactorial_eq_factorial_mul_choose n r))

theorem power_of_clique (ht : ConstantAbove M b T) (hu : T ⊆ S) (r : ℕ) :
    (max 0 ((T.card : ℝ) - r)) ^ r ≤ (r.factorial : ℝ) * (cliques M b S r).card := by
  refine (pow_card_le T.card r).trans ?_
  have inc : T.powersetCard r ⊆ cliques M b S r := by
    intro X hX
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hX
    exact mem_cliques.mpr ⟨hs.trans hu, hc, ht.mono hs⟩
  have h := card_le_card inc
  rw [card_powersetCard] at h
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)

end TruthMines.BinaryRamsey
