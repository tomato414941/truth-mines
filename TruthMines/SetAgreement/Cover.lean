module

public import TruthMines.SetAgreement.Anchor

/-!
# Changing the writers in a full cover

Choose one pending writer for each register. To compare two different
choices, execute the first cover and then just those writers of the second
which were absent from the first. The resulting bank and every writer of
the second cover agree with executing the second cover alone. This
provides a common solo outcome, even though the losing writers may have
advanced in only one execution.
-/

@[expose] public section

namespace TruthMines.SetAgreement.Protocol

open Function Finset

variable {P A V S D Y : Type} [DecidableEq P] [DecidableEq A] [Fintype A]
  [AddGroup Y] (M : Protocol P A V S D)

/-- The state b results from assigning one writer per address, starting
from the displayed local states. -/
structure Cover (T : Finset P) (f : P → S) (b : State P A V S) where
  writer : A → P
  inside : ∀ a, writer a ∈ T
  post : ∀ a, M.next (f (writer a)) = .write a (b.mem a) (b.pc (writer a))
  idle : ∀ i, (∀ a, i ≠ writer a) → b.pc i = f i

variable {M} {T Q : Finset P} {c b z : State P A V S} {x y d e : D}
  {χ : D → D → Y} {i : P} {m : A → V} {s : S}
  {L : Options P S} {f : P → S}

namespace Cover

omit [DecidableEq P] [DecidableEq A] [Fintype A] in
theorem injective (C : M.Cover T f b) : Injective C.writer := by
  intro a u h
  have he := C.post a
  rw [h,C.post] at he
  exact (Instruction.write.inj he).1.symm

omit [Fintype A] in
private theorem perform (C : M.Cover T f b) (J : Finset A)
    (hj : ∀ a ∈ J, c.pc (C.writer a) = f (C.writer a)) :
    ∃ w, Only T w ∧ M.Block c w J ∧
      (∀ a ∈ J, (M.run c w).mem a = b.mem a ∧
        (M.run c w).pc (C.writer a) = b.pc (C.writer a)) ∧
      (∀ a ∉ J, (M.run c w).mem a = c.mem a) ∧
      (∀ j, (∀ a ∈ J, j ≠ C.writer a) → (M.run c w).pc j = c.pc j) := by
  induction J using Finset.induction_on generalizing c with
  | empty => exact ⟨[],by simp [Only],.nil,by simp,fun _ _ => rfl,fun _ _ => rfl⟩
  | @insert a J ha ih =>
    have he : M.next (c.pc (C.writer a)) =
        .write a (b.mem a) (b.pc (C.writer a)) := by
      rw [hj _ (mem_insert_self ..),C.post]
    have hn (u : A) (hu : u ∈ J) : C.writer u ≠ C.writer a :=
      fun h => ha (C.injective h ▸ hu)
    obtain ⟨w,hw,hb,hp,hm,hi⟩ := ih (c := M.tick c (C.writer a))
      (fun u hu => (tick_other (hn _ hu)).trans (hj u (mem_insert_of_mem hu)))
    refine ⟨C.writer a :: w,?_,.cons he hb,?_,?_,?_⟩
    · intro p h
      rcases List.mem_cons.mp h with rfl | h
      · exact C.inside a
      · exact hw _ h
    · intro u hu
      rcases mem_insert.mp hu with rfl | h
      · rw [run,hm _ ha,hi _ (fun u h => (hn _ h).symm)]
        simp [tick,he]
      · exact hp u h
    · intro u hu
      rw [mem_insert,not_or] at hu
      rw [run,hm _ hu.2]
      simp [tick,he,hu.1]
    · intro j h
      rw [run,hi _ (fun u hu => h _ (mem_insert_of_mem hu)),tick_other (h _ (mem_insert_self ..))]

theorem execute (C : M.Cover T f b) (m : A → V) :
    ∃ w, Only T w ∧ M.Block ⟨m,f⟩ w univ ∧ M.run ⟨m,f⟩ w = b := by
  obtain ⟨w,hw,hb,hp,_,hi⟩ := C.perform (c := ⟨m,f⟩) univ (fun _ _ => rfl)
  have hm := funext (fun a => (hp a (mem_univ _)).1)
  have hl : (M.run ⟨m,f⟩ w).pc = b.pc := by
    funext j
    by_cases h : ∃ a, j = C.writer a
    · obtain ⟨a,rfl⟩ := h
      exact (hp a (mem_univ _)).2
    have h' (a) : j ≠ C.writer a := fun e => h ⟨a,e⟩
    exact (hi j (fun a _ => h' a)).trans (C.idle j h').symm
  exact ⟨w,hw,hb,congrArg₂ State.mk hm hl⟩

theorem anchor (C : M.Cover T f b) (h : M.Match c Q T i m L s) (hc : M.Reachable c)
    (hx : M.Verdict m s x) (hf : ∀ j ∈ T, L j (f j)) :
    M.Anchor T b x := by
  obtain ⟨w,hw,hb,rfl⟩ := C.execute m
  exact h.anchor hc hx hf hw hb

/-- Only writers missing from the first cover need to be executed. -/
theorem follow (C : M.Cover T f b) (E : M.Cover T f z) :
    ∃ a, M.From b T a ∧ a.mem = z.mem ∧
      ∀ u, a.pc (E.writer u) = z.pc (E.writer u) := by
  let J := univ.filter (fun a => E.writer a ≠ C.writer a)
  have he (a : A) (ha : a ∈ J) : b.pc (E.writer a) = f (E.writer a) := by
    refine C.idle _ (fun u eq => ?_)
    have h := E.post a
    rw [eq,C.post] at h
    have e := (Instruction.write.inj h).1
    exact (mem_filter.mp ha).2 (e ▸ eq)
  obtain ⟨w,hw,_,hp,hm,hi⟩ := E.perform J he
  have hk (a : A) (ha : a ∉ J) :
      b.mem a = z.mem a ∧ b.pc (E.writer a) = z.pc (E.writer a) := by
    have hag : E.writer a = C.writer a := by simpa [J] using ha
    have h := C.post a
    rw [← hag,E.post] at h
    exact ⟨(Instruction.write.inj h).2.1.symm,(Instruction.write.inj h).2.2.symm⟩
  refine ⟨_,⟨w,hw,rfl⟩,funext (fun a => ?_),fun a => ?_⟩
  · by_cases ha : a ∈ J
    · exact (hp a ha).1
    · exact (hm a ha).trans (hk a ha).1
  · by_cases ha : a ∈ J
    · exact (hp a ha).2
    · exact (hi (E.writer a) (fun _ hu e => ha ((E.injective e).symm ▸ hu))).trans (hk a ha).2

/-- The weight difference is independent of every writer choice and
of the schedules used after the two covers. -/
theorem compare [Nonempty A] (C : M.Cover T f b) (E : M.Cover T f z)
    (t : M.Closed χ) (ho : M.ObstructionFree) (hn : Fintype.card A < T.card)
    (hb : M.Anchor T b x) (hb' : M.Anchor T b y)
    (hz : M.Anchor T z x) (hz' : M.Anchor T z y)
    (hd : M.Outcome T b d) (he : M.Outcome T z e) :
    via χ x y d = via χ x y e := by
  obtain ⟨a,hr,hm,hp⟩ := C.follow E
  obtain ⟨u⟩ := ‹Nonempty A›
  obtain ⟨g,hg⟩ := hz.verdict ho (E.inside u)
  have h : M.Verdict a.mem (a.pc (E.writer u)) g := by rwa [hm,hp]
  exact (hb.compare hb' t ho hn hd ((h.outcome (E.inside u)).before hr)).trans
    (hz.compare hz' t ho hn (hg.outcome (E.inside u)) he)

end Cover
end TruthMines.SetAgreement.Protocol
