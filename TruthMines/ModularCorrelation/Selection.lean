module

public import TruthMines.ModularCorrelation.Local

/-!
# Selecting a low block and comparing the total scores
-/

@[expose] public section

noncomputable section

namespace TruthMines.ModularCorrelation

open Finset

variable {L M b m D k : ℕ} {E : Type}

/-- Product basis labels on the k full blocks. -/
abbrev Rows (k L M b m : ℕ) (E : Type) := Fin k → Label L M b m E

def lows (D : ℕ) (a : Rows k L M b m E) : Finset (Fin k) :=
  univ.filter fun i => ¬high D (gap (a i))

@[simp] lemma mem_lows {a : Rows k L M b m E} {i : Fin k} :
    i ∈ lows D a ↔ ¬ high D (gap (a i)) := by simp [lows]

def Picks (D : ℕ) (a : Rows k L M b m E) (j : Fin k) : Prop :=
  j ∈ lows D a ∧ ∀ i ∈ lows D a, j ≤ i

lemma Picks.unique {a : Rows k L M b m E} {i j : Fin k}
    (h : Picks D a i) (h' : Picks D a j) : i = j :=
  le_antisymm (h.2 _ h'.1) (h'.2 _ h.1)

lemma pick_exists {a : Rows k L M b m E} (h : (lows D a).Nonempty) :
    ∃ j, Picks D a j := ⟨_,min'_mem _ h,fun i hi => min'_le _ i hi⟩

def Keep (D : ℕ) (a : Rows k L M b m E) : Prop :=
  ∀ j, Picks D a j → mark (a j) = 0

def total (D : ℕ) (a : Rows k L M b m E) : ℕ :=
  ∑ i, score D (gap (a i))

lemma move_total {a a' : Rows k L M b m E} {s : Fin k → ℕ} (hs : ∑ i, s i ≤ D)
    (h : ∀ i, Move (s i) (gap (a i)) (gap (a' i))) (hne : lows D a ≠ lows D a') :
    total D a < total D a' := by
  let p (i : Fin k) := high D (gap (a i)) ↔ high D (gap (a' i))
  have ha : ∃ i, ¬p i := by
    by_contra! hp
    apply hne
    ext i
    exact mem_lows.trans ((not_congr (hp i)).trans mem_lows.symm)
  obtain ⟨i,hi⟩ := ha
  let c (i : Fin k) := if high D (gap (a i)) ↔ high D (gap (a' i)) then 0 else 2*D+1
  have hle := single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hci : c i = 2*D+1 := ite_eq_right hi
  have he : total D a + ∑ i, c i ≤ total D a' + 2*∑ i, s i := by
    unfold total
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_le_sum fun j _ => (h j).control D
  omega

lemma keep_or_larger {a a' : Rows k L M b m E} {s : Fin k → ℕ} {j : Fin k}
    (hsel : Picks D a j) (hs : ∑ i, s i ≤ D)
    (h : ∀ i, Move (s i) (gap (a i)) (gap (a' i))) (h0 : mark (a' j) = 0) :
    Keep D a' ∨ total D a < total D a' := by
  by_cases he : lows D a = lows D a'
  · left
    unfold Picks at hsel
    rw [he] at hsel
    intro i hi
    rwa [hi.unique hsel]
  exact Or.inr (move_total hs h he)

end TruthMines.ModularCorrelation
