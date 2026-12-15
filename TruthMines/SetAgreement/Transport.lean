module

public import Mathlib.Algebra.Group.Basic
public import TruthMines.SetAgreement.Valency

/-!
# Transporting paths through blind writes

For each possible bank before a block, suppose we know the weight of
a path from the group's subsequent decision to the outside process's
solo decision after the block. The weight may depend on the outside
process's local state. Follow its solo execution before the block,
joining successive group decisions through a common outside decision.

If the continuation after a second block forgets the bank before the
first, the two transports compose to transport through the union of
the footprints. The blocks may overwrite the same registers.
-/

@[expose] public section

namespace TruthMines.SetAgreement.Protocol

open Function Finset

variable {P A V S D Y : Type} [DecidableEq A] [Fintype A] [AddGroup Y]
  (M : Protocol P A V S D) (J : Finset A) (F : (A → V) → S → Y)

/-- Sum the paths in order along the outside solo execution. On a
covered write, join at the continuation of the pending writer. -/
inductive Cost : (A → V) → S → Y → Prop where
  | done {m s d} : M.next s = .decided d → Cost m s (F m s)
  | read {m s h y} : M.next s = .inspect h → Cost m (h m) y → Cost m s y
  | write {m s a v t y} : M.next s = .write a v t →
      Cost (update m a v) t y →
      Cost m s (F m (if a ∈ J then t else s) - F (update m a v) t + y)

variable {M J F} {m : A → V} {s t : S} {d : D} {a : A} {v : V}

omit [Fintype A] in
private theorem Cost.unique {x y : Y} (h : M.Cost J F m s x) (g : M.Cost J F m s y) :
    x = y := by
  induction h generalizing y with
  | done e =>
    cases g with
    | done => rfl
    | read f _ | write f _ => simp [e] at f
  | read e _ ih =>
    cases g with
    | done f | write f _ => simp [e] at f
    | read f h =>
      rw [e] at f
      cases f
      exact ih h
  | write e _ ih =>
    cases g with
    | done f | read f _ => simp [e] at f
    | write f h =>
      rw [e] at f
      cases f
      rw [ih h]

private theorem Verdict.cost (h : M.Verdict m s d) (J : Finset A) (F : (A → V) → S → Y) :
    ∃ y, M.Cost J F m s y := by
  obtain ⟨t,ht⟩ := h
  generalize eq : Intent.done d = q at ht
  induction ht with
  | stop he _ =>
    cases eq
    exact ⟨_,.done he⟩
  | read he _ ih =>
    obtain ⟨_,hy⟩ := ih eq
    exact ⟨_,.read he hy⟩
  | write he _ _ ih =>
    obtain ⟨_,hy⟩ := ih eq
    exact ⟨_,.write he hy⟩

/-- Transport through a block. Only values on terminating solo runs
are used. -/
noncomputable def transport (M : Protocol P A V S D) (J : Finset A)
    (F : (A → V) → S → Y) (m : A → V) (s : S) : Y := by
  classical
  exact if h : ∃ y, M.Cost J F m s y then h.choose else 0

omit [Fintype A] in
private theorem Cost.eq {y : Y} (h : M.Cost J F m s y) : M.transport J F m s = y := by
  unfold transport
  rw [dite_eq_left (show ∃ x, M.Cost J F m s x from ⟨_,h⟩)]
  exact Cost.unique (Classical.choose_spec (show ∃ x, M.Cost J F m s x from ⟨_,h⟩)) h

omit [Fintype A] in
theorem transport_done (he : M.next s = .decided d) :
    M.transport J F m s = F m s :=
  (Cost.done he).eq

theorem transport_read {h : (A → V) → S} (he : M.next s = .inspect h)
    (hd : M.Verdict m (h m) d) :
    M.transport J F m s = M.transport J F m (h m) := by
  obtain ⟨_,hy⟩ := hd.cost J F
  exact (Cost.read he hy).eq.trans hy.eq.symm

theorem transport_write (he : M.next s = .write a v t)
    (hd : M.Verdict (update m a v) t d) :
    M.transport J F m s =
      F m (if a ∈ J then t else s) - F (update m a v) t + M.transport J F (update m a v) t := by
  obtain ⟨_,hy⟩ := hd.cost J F
  rw [hy.eq]
  exact (Cost.write he hy).eq

variable [DecidableEq P] {K : Finset A} {c : State P A V S} {Q T : Finset P}
  {i j : P} {L : Options P S} {f : P → S} {w : List P}

/-- Two successive transports agree with a single transport through
both blocks, provided the second transport uses only the bank after
the first block and the outside state. -/
theorem Match.transport_union (h : M.Match c Q T i m L s) (ho : M.ObstructionFree)
    (hc : M.Reachable c) (hj : j ∈ T) (hf : ∀ p ∈ T, L p (f p)) (hw : Only T w)
    (hb : M.Block ⟨m,f⟩ w J) (K : Finset A) (F : (A → V) → S → Y) :
    M.transport J (fun b => M.transport K F (M.run ⟨b,f⟩ w).mem) m s =
      M.transport (J ∪ K) (fun b => F (M.run ⟨b,f⟩ w).mem) m s := by
  obtain ⟨d,t,ht⟩ := h.verdict ho hc
  generalize eq : Intent.done d = q at ht
  induction ht with
  | stop he _ =>
    cases eq
    have e : M.next _ = .decided _ := he
    rw [transport_done e,transport_done e,transport_done e]
  | read he _ ih =>
    obtain ⟨_,hd⟩ := (h.read he).verdict ho hc
    rw [transport_read he hd,transport_read he hd]
    exact ih (h.read he) hb eq
  | @write b s t q a v z he _ _ ih =>
    have h' := h.write he
    have hb' : M.Block ⟨update b a v,f⟩ w J := hb.change (fun _ _ => rfl)
    obtain ⟨_,hd⟩ := h'.verdict ho hc
    rw [transport_write he hd,transport_write he hd,ih h' hb' eq]
    by_cases ha : a ∈ J
    · have hbm (p : A) (hp : p ∉ J) : update b a v p = b p :=
        update_of_ne (show p ≠ a from fun e => hp (e.symm ▸ ha)) _ _
      simp [ha,hb.erase hbm]
    · obtain ⟨_,hx⟩ := (h'.send hj hf hw hb' (.inl rfl)).verdict ho hc
      rw [hb.commute ha v] at hx
      simp only [mem_union,ha,false_or,ite_false,hb.commute ha v]
      rw [transport_write he hx,add_sub_cancel_right]

end TruthMines.SetAgreement.Protocol
