module

public import TruthMines.Results.ProjectiveChordalCompression.LabelCochains
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! The top cochain vanishes on any simplex whose labels occupy a face of the
target cross-polytope: a compatible set contains at most one sign per axis. -/

@[expose] public section

namespace TruthMines.Results.ProjectiveChordalCompression.Antipodal

private theorem code_perm {m : ℕ} {l r : List (Label m)} (h : l.Perm r) :
    code l = code r := by
  have e : l.toFinset = r.toFinset := by ext a; simpa using (h.mem_iff (a := a))
  simp [code, e]

theorem flag_symm (n m : ℕ) : SymmetricForm (@flag n m) := by
  induction n with
  | zero =>
    intro l r h
    cases l with
    | nil => have := h.length_eq; cases r <;> simp_all
    | cons a t => cases r <;> simp_all [flag]
  | succ n ih =>
    intro l r h
    have e : positive l ↔ positive r := by
      simp only [positive, code_perm h, code_perm (h.map flip)]
    rw [flag_succ, flag_succ]
    by_cases hp : positive l
    · rw [ite_eq_left hp, ite_eq_left (e.mp hp)]
      exact symmetric_faces ih h
    · rw [ite_eq_right hp, ite_eq_right (fun hh => hp (e.mpr hh))]

theorem flag_repeat (n : ℕ) {m : ℕ} (a : Label m) (s : List (Label m)) :
    flag n (a :: a :: s) = 0 := by
  induction n generalizing a s with
  | zero => simp [flag]
  | succ n ih =>
    rw [flag_succ]
    split
    · exact faces_repeat (flag n) ih a s
    · rfl

private theorem duplicate_front {α : Type*} [DecidableEq α] {s : List α} (h : ¬s.Nodup) :
    ∃ a u, s.Perm (a :: a :: u) := by
  induction s with
  | nil => simp at h
  | cons a t ih =>
    by_cases e : a ∈ t
    · exact ⟨a, _, (List.perm_cons_erase e).cons a⟩
    · obtain ⟨b,u,he⟩ := ih (fun ht => h (List.nodup_cons.mpr ⟨e,ht⟩))
      exact ⟨b,a::u, (he.cons a).trans ((List.Perm.swap b a (b :: u)).trans
        ((List.Perm.swap b a u).cons b))⟩

theorem flag_vanishes {m : ℕ} (n : ℕ) (s : List (Label m)) (hs : compatible s)
    (hl : m < s.length) : flag n s = 0 := by
  by_cases hd : s.Nodup
  · have inj : Set.InjOn Prod.fst (s.toFinset : Set (Label m)) := by
      rintro ⟨i,b⟩ hb ⟨j,c⟩ hc (h : i = j)
      subst j
      have ha := hs (i,b) (List.mem_toFinset.mp hb)
      have hx := List.mem_toFinset.mp hc
      cases b <;> cases c <;> simp_all [flip]
    have le : s.toFinset.card ≤ m := by
      simpa using (Finset.card_le_card_of_injOn (s := s.toFinset) (t := Finset.univ)
        Prod.fst (fun _ _ => Finset.mem_univ _) inj)
    rw [List.toFinset_card_of_nodup hd] at le
    omega
  · obtain ⟨a,t,h⟩ := duplicate_front hd
    rw [flag_symm n m h, flag_repeat]

end TruthMines.Results.ProjectiveChordalCompression.Antipodal
