module

public import TruthMines.SetAgreement.Protocol

/-!
# Restricting the processes that may take steps

All invocations at the start are allowed to be known to the validity
specification. An execution by Q can nonetheless yield only Q's inputs
at processes of Q. The other proposals can be changed without affecting
anything the participating processes observe.
-/

@[expose] public section

namespace TruthMines.SetAgreement

variable {P A V S D : Type} [DecidableEq P] [DecidableEq A]

def Only (Q : Finset P) (w : List P) : Prop := ∀ i ∈ w, i ∈ Q

/-- State visible to a set of processes. -/
structure Same (Q : Finset P) (c b : State P A V S) : Prop where
  mem : c.mem = b.mem
  local_eq : ∀ i ∈ Q, c.pc i = b.pc i

namespace Same

variable {Q : Finset P} {c b : State P A V S} (M : Protocol P A V S D)

theorem tick (h : Same Q c b) {i : P} (hi : i ∈ Q) :
    Same Q (M.tick c i) (M.tick b i) := by
  constructor
  · unfold Protocol.tick
    rw [h.local_eq i hi, h.mem]
    cases M.next (b.pc i) <;> simp [h.mem]
  · intro j hj
    by_cases e : j = i
    · subst j
      unfold Protocol.tick
      rw [h.local_eq i hi]
      cases M.next (b.pc i) <;> simp [h.mem, h.local_eq i hi]
    · rw [Protocol.tick_other e, Protocol.tick_other e, h.local_eq j hj]

theorem run (h : Same Q c b) {w : List P} (hw : Only Q w) :
    Same Q (M.run c w) (M.run b w) := by
  induction w generalizing c b with
  | nil => exact h
  | cons i w ih =>
    exact ih (h.tick M (hw _ List.mem_cons_self)) (fun j hj => hw j (List.mem_cons_of_mem _ hj))

end Same

namespace Protocol

variable (M : Protocol P A V S D)

/-- One common finite schedule realizes all the indicated decisions, at
members of Q. This does not impose any progress requirement on outsiders. -/
def Attains (c : State P A V S) (Q : Finset P) (O : Finset D) : Prop :=
  ∃ w, Only Q w ∧ ∀ d ∈ O, ∃ i ∈ Q, M.next ((M.run c w).pc i) = .decided d

variable {M} {k : ℕ} {Q : Finset P} {O : Finset D}

theorem Attains.same {c b : State P A V S} (h : M.Attains c Q O)
    (e : Same Q c b) : M.Attains b Q O := by
  obtain ⟨w, hw, h⟩ := h
  refine ⟨w, hw, fun d hd => ?_⟩
  obtain ⟨i, hi, hi'⟩ := h d hd
  exact ⟨i, hi, by rw [← (e.run M hw).local_eq i hi, hi']⟩

theorem Attains.input {x y : P → D} (h : M.Attains (M.init x) Q O)
    (e : ∀ i ∈ Q, x i = y i) : M.Attains (M.init y) Q O :=
  h.same ⟨rfl, fun i hi => by simp [init, e i hi]⟩

theorem Safe.card {x : P → D} (hs : M.Safe k) (h : M.Attains (M.init x) Q O) :
    O.card ≤ k := by
  obtain ⟨w, _, h⟩ := h
  obtain ⟨out, hc, hout⟩ := hs x w
  apply (Finset.card_le_card (t := out) ?_).trans hc
  intro d hd
  obtain ⟨i, _, hi⟩ := h d hd
  exact (hout d ⟨i, hi⟩).1

theorem Safe.source {x : P → D} (hs : M.Safe k) (h : M.Attains (M.init x) Q O) :
    ∀ d ∈ O, ∃ i ∈ Q, x i = d := by
  intro d hd
  obtain ⟨j, hj⟩ : Q.Nonempty := by
    obtain ⟨w, hw, h'⟩ := h
    obtain ⟨j, hj, _⟩ := h' d hd
    exact ⟨j, hj⟩
  let y (i : P) := if i ∈ Q then x i else x j
  obtain ⟨w, _, h'⟩ := h.input (y := y) fun i hi => by simp [y, hi]
  obtain ⟨out, _, hout⟩ := hs y w
  obtain ⟨i, _, hi⟩ := h' d hd
  obtain ⟨u, hu⟩ := (hout d ⟨i, hi⟩).2
  by_cases e : u ∈ Q
  · exact ⟨u, e, by simpa [y, e] using hu⟩
  · exact ⟨j, hj, by simpa [y, e] using hu⟩

theorem Safe.subset {N : Protocol P A V S P} {T : Finset P} (hs : N.Safe k)
    (h : N.Attains (N.init id) Q T) : T ⊆ Q := by
  intro d hd
  obtain ⟨i, hi, e⟩ := hs.source h _ hd
  exact (show i = d from e) ▸ hi

end Protocol

end TruthMines.SetAgreement
