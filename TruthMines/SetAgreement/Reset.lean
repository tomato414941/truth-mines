module

public import TruthMines.SetAgreement.Residue

/-!
# Restarting a solo prefix after other preparations

Give each process its own name as its proposal. First perform read-only
preparations at the initial bank. If the next instruction of i is a
write to x, then changes to x alone cannot affect the rest of i's solo
execution. Thus many processes can be brought to their first writes
outside x, in any chosen subset, before any such write is issued.

The process that will make a hidden decision needs no restriction on
its writes after its first one. A full cover will remove all of them.
-/

@[expose] public section

namespace TruthMines.SetAgreement.Protocol

open Finset Function

variable {P A V S : Type} [DecidableEq P] [DecidableEq A]
  (M : Protocol P A V S P)

def Opening (g : P → S) : Prop :=
  ∀ i, ∃ q, M.Prepare M.initial (M.start i i) (g i) q

def Poised (s : S) (x : A) : Prop :=
  ∃ v t, M.next s = .write x v t

/-- Each prefix can follow the others without changing unmasked addresses. -/
def Reset (J : Finset A) (s t : S) : Prop :=
  ∀ (c : State P A V S) (i : P), c.pc i = s →
    (∀ a ∉ J, c.mem a = M.initial a) →
    ∃ n b, M.run c (List.replicate n i) = ⟨b,update c.pc i t⟩ ∧
      ∀ a ∉ J, b a = M.initial a

def Stable [Fintype A] (J : Finset A) (s : S) (i : P) : Prop :=
  ∀ m : A → V, (∀ a ∉ J, m a = M.initial a) → M.Verdict m s i

variable {M} {g f : P → S} {c : State P A V S} {T Q Z : Finset P}
  {i j : P} {k : ℕ} {x : A} {s t : S} {J : Finset A} {q : Intent A V S P}

theorem opening (ho : M.ObstructionFree) : ∃ g, M.Opening g := by
  classical
  have H (i : P) : ∃ t q, M.Prepare M.initial (M.start i i) t q :=
    (ho _ M.init_reachable i).prepare
  choose g hg using H
  exact ⟨g,hg⟩

theorem Opening.run (h : M.Opening g) (Q : Finset P) :
    M.From (M.init id) Q ⟨M.initial,fun i => if i ∈ Q then g i else M.start i i⟩ := by
  induction Q using Finset.induction_on with
  | empty => simpa [init] using From.refl M (M.init id) ∅
  | @insert i Q hi ih =>
    let c : State P A V S := ⟨M.initial,fun j => if j ∈ Q then g j else M.start j j⟩
    obtain ⟨q,hq⟩ := h i
    have hp : M.Prepare c.mem (c.pc i) (g i) q := by simpa [c,hi] using hq
    obtain ⟨n,he⟩ := hp.exec
    obtain ⟨w,hw,hw'⟩ := ih
    refine ⟨_,(hw.weaken (subset_insert i Q)).append (Only.solo (mem_insert_self ..) n),?_⟩
    rw [run_append,hw']
    refine he.trans (congrArg (State.mk M.initial) ?_)
    funext j
    by_cases hj : j = i <;> simp [hj,c]

theorem Reset.refl (M : Protocol P A V S P) (J : Finset A) (s : S) :
    M.Reset J s s := by
  intro c i e he
  exact ⟨0,c.mem,by simp [run,← e],he⟩

omit [DecidableEq P] in
theorem Poised.agree (hp : M.Poised s x) (h : M.Through J M.initial s t q)
    {m : A → V} (hm : ∀ a ∉ ({x} : Finset A), m a = M.initial a) :
    M.Through J m s t q := by
  obtain ⟨v,u,he⟩ := hp
  cases h with
  | stop hw hx => exact .stop hw hx
  | read hw _ => simp [he] at hw
  | write hw hj ht =>
    rw [he] at hw
    cases hw
    have eq : update m x v = update M.initial x v := by
      funext a
      by_cases e : a = x <;> simp [e,hm a]
    exact .write he hj (by rw [eq]; exact ht)

theorem Poised.reset (hp : M.Poised s x) (h : M.Through {x} M.initial s t q) :
    M.Reset {x} s t := by
  intro c i e he
  have hh : M.Through {x} c.mem (c.pc i) t q := by rw [e]; exact hp.agree h he
  obtain ⟨n,b,hb,hm⟩ := hh.exec
  exact ⟨n,b,hb,fun a ha => (hm a ha).trans (he a ha)⟩

/-- No process needs to know which other preparations were made. -/
theorem Opening.stage (h : M.Opening g)
    (hr : ∀ i ∈ T, M.Reset J (g i) (f i)) (hT : T ⊆ Q) :
    ∃ b, M.From (M.init id) Q b ∧ (∀ a ∉ J, b.mem a = M.initial a) ∧
      (∀ i ∈ T, b.pc i = f i) ∧ (∀ i ∈ Q, i ∉ T → b.pc i = g i) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨_,h.run Q,fun _ _ => rfl,by simp,by intro j hj _; simp [hj]⟩
  | @insert i T hi ih =>
    rw [insert_subset_iff] at hT
    obtain ⟨c,hc,hm,hf,hg⟩ := ih (fun j hj => hr _ (mem_insert_of_mem hj)) hT.2
    obtain ⟨n,b,hb,hm'⟩ := hr _ (mem_insert_self ..) c i (hg i hT.1 hi) hm
    have he := hc.extend (Only.solo hT.1 n)
    rw [hb] at he
    refine ⟨_,he,hm',fun j hj => ?_,fun j hj he => ?_⟩
    · rcases mem_insert.mp hj with rfl | hj
      · simp
      simp [show j ≠ i by rintro rfl; contradiction,hf _ hj]
    · rw [mem_insert,not_or] at he
      simp [he.1,hg j hj he.2]

variable [Fintype A]

omit [DecidableEq P] in
theorem Through.done_verdict {D : Type} {N : Protocol P A V S D} {m : A → V} {d : D}
    (h : N.Through J m s t (.done d)) : N.Verdict m s d := by
  generalize he : Intent.done d = q at h
  induction h with
  | stop hw _ => cases he; exact Verdict.decided hw _
  | read hw _ ih => obtain ⟨u,hu⟩ := ih he; exact ⟨_,.read hw hu⟩
  | write hw _ _ ih => obtain ⟨u,hu⟩ := ih he; exact ⟨_,.write hw (mem_univ _) hu⟩

theorem Opening.prepared (h : M.Opening g)
    (hr : ∀ i ∈ T, M.Reset J (g i) (f i)) (hi : i ∉ T)
    (hv : M.Stable J (g i) i) : M.Prepared T {i} f := by
  refine ⟨fun L hl => ?_,?_,disjoint_singleton_right.mpr hi⟩
  · obtain ⟨b,hb,_,hf,_⟩ := h.stage (T := L) (fun j hj => hr j (hl hj)) Subset.rfl
    exact ⟨b,hb,hf⟩
  obtain ⟨b,hb,hm,hf,hg⟩ := h.stage hr (subset_insert i T)
  obtain ⟨t,ht⟩ := hv _ hm
  rw [← hg _ (mem_insert_self ..) hi] at ht
  obtain ⟨n,u,he,_⟩ := ht.exec
  have hu := (hb.reachable M.init_reachable).run (List.replicate n i)
  rw [he] at hu
  refine ⟨_,hu,fun j hj => ?_,fun z hz => ?_⟩
  · simp [show j ≠ i by rintro rfl; contradiction,hf j hj]
  · rw [mem_singleton.mp hz]
    exact ⟨i,by simpa [Intent.instruction] using ht.at_end.1⟩

theorem Opening.own (h : M.Opening g) (hs : M.Safe k) (ho : M.ObstructionFree) (i : P) :
    M.Verdict M.initial (g i) i := by
  have hr := h.run {i}
  obtain ⟨d,hd⟩ := (ho _ (hr.reachable M.init_reachable) i).verdict
  have he := mem_singleton.mp (hr.source hs (hd.outcome (mem_singleton_self _)))
  simpa [he] using hd

theorem Opening.stable (h : M.Opening g) (hs : M.Safe k) (ho : M.ObstructionFree)
    (hp : M.Poised (g i) x) : M.Stable {x} (g i) i := by
  obtain ⟨t,ht⟩ := h.own hs ho i
  exact fun _ hm => ⟨t,hp.agree ht hm⟩

theorem Opening.stable_empty (h : M.Opening g) (hs : M.Safe k) (ho : M.ObstructionFree)
    (i : P) : M.Stable ∅ (g i) i := by
  intro m hm
  rw [show m = M.initial from funext (fun a => hm a (notMem_empty _))]
  exact h.own hs ho i

/-- Any number of the short returning prefixes can precede one further
solo execution, whose return may use all addresses. -/
theorem Opening.count (h : M.Opening g) (hs : M.Safe k)
    (hr : ∀ j ∈ T, ∃ t, M.Reset J (g j) t ∧ M.next t = .decided j)
    (hi : i ∉ T) (hv : M.Stable J (g i) i) : T.card + 1 ≤ k := by
  classical
  have hall (j : P) : ∃ t, j ∈ T → M.Reset J (g j) t ∧ M.next t = .decided j := by
    by_cases hj : j ∈ T
    · obtain ⟨t,ht⟩ := hr _ hj
      exact ⟨t,fun _ => ht⟩
    exact ⟨g j,fun h => False.elim (hj h)⟩
  choose f hf using hall
  have hc := h.prepared (f := f) (fun j hj => (hf j hj).1) hi hv
  obtain ⟨b,⟨x,w,rfl⟩,hp,hz⟩ := hc.hidden
  obtain ⟨O,hO,ho⟩ := hs x w
  have sub : insert i T ⊆ O := by
    intro j hj
    apply (ho j ?_).1
    rcases mem_insert.mp hj with rfl | hj
    · exact hz _ (mem_singleton_self _)
    exact ⟨j,by rw [hp j hj,(hf j hj).2]⟩
  rw [← card_insert_of_notMem hi]
  exact (card_le_card sub).trans hO

end TruthMines.SetAgreement.Protocol
