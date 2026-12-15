module

public import TruthMines.SetAgreement.Cover

/-!
# Decisions retained across a change of history

Use distinct proposals. A team has a common view in two executions. In
one, nobody outside the team has moved. In the other, a prescribed set
of outside proposals has already been returned. Every subsequent set of
decisions by the team has sources in the team, so the outside proposals
can all be charged to the agreement bound.

If this leaves room for just one further value and the team is larger
than the bank, connectedness forces all its outcomes to coincide. This
also compares different ways to cover the bank before seeking an outcome.
-/

@[expose] public section

namespace TruthMines.SetAgreement.Protocol

open Finset Function

variable {P A V S : Type} [DecidableEq P] [DecidableEq A]
  (M : Protocol P A V S P)

/-- The displayed bank and private states at T have two realizations.
Nothing is required of the private states outside T in the displayed state. -/
structure Residue (T Z : Finset P) (c : State P A V S) : Prop where
  clean : ∃ b, M.From (M.init id) T b ∧ Same T b c
  hidden : ∃ b, M.Reachable b ∧ Same T b c ∧ ∀ z ∈ Z, M.Has b z
  outside : Disjoint T Z

/-- Only the team states have to agree before a full overwrite. A smaller
team may prepare its own writers in yet another execution. -/
structure Prepared (T Z : Finset P) (f : P → S) : Prop where
  clean : ∀ L ⊆ T, ∃ b, M.From (M.init id) L b ∧ ∀ i ∈ L, b.pc i = f i
  hidden : ∃ b, M.Reachable b ∧ (∀ i ∈ T, b.pc i = f i) ∧ ∀ z ∈ Z, M.Has b z
  outside : Disjoint T Z

/-- The processes in L collectively have a pending write to every address. -/
def Supplies (L : Finset P) (f : P → S) : Prop :=
  ∀ a : A, ∃ i ∈ L, ∃ v t, M.next (f i) = .write a v t

variable {M} {T Q Z Y L : Finset P} {c b : State P A V S} {k : ℕ} {d e : P}
  {f : P → S}

theorem init_reachable (M : Protocol P A V S P) : M.Reachable (M.init id) :=
  ⟨id,[],rfl⟩

theorem From.source (h : M.From (M.init id) T b) (hs : M.Safe k)
    (hd : M.Outcome T b d) : d ∈ T := by
  obtain ⟨_,⟨w,hw,rfl⟩,i,hi,he⟩ := hd.before h
  have ht : M.Attains (M.init id) T {d} :=
    ⟨w,hw,fun x hx => (mem_singleton.mp hx).symm ▸ ⟨i,hi,he⟩⟩
  exact hs.subset ht (mem_singleton_self _)

theorem Residue.size (h : M.Residue T Z c) (hs : M.Safe k)
    (ha : M.Attains c T Y) : Y.card + Z.card ≤ k := by
  obtain ⟨b,⟨v,hv,rfl⟩,hb⟩ := h.clean
  obtain ⟨w,hw,hy⟩ := ha.same ⟨hb.mem.symm,fun i hi => (hb.local_eq i hi).symm⟩
  have src : Y ⊆ T :=
    hs.subset ⟨v ++ w,hv.append hw,by rw [run_append]; exact hy⟩
  obtain ⟨a,⟨x,u,rfl⟩,he,hz⟩ := h.hidden
  obtain ⟨q,_,hq⟩ := ha.same ⟨he.mem.symm,fun i hi => (he.local_eq i hi).symm⟩
  obtain ⟨O,hc,ho⟩ := hs x (u ++ q)
  rw [run_append] at ho
  have sub : Y ∪ Z ⊆ O := by
    intro i hi
    apply (ho i ?_).1
    rcases mem_union.mp hi with hi | hi
    · obtain ⟨j,_,hj⟩ := hq i hi
      exact ⟨j,hj⟩
    exact (hz _ hi).after_run _
  rw [← card_union_of_disjoint (disjoint_of_subset_left src h.outside)]
  exact (card_le_card sub).trans hc

theorem Residue.flat (h : M.Residue T Z c) (hs : M.Safe (Z.card + 1)) :
    M.Flat c T id := by
  intro b hb i hi j hj d e hd he
  obtain ⟨w,hw,rfl⟩ := hb
  have ha : M.Attains c T {d,e} := by
    refine ⟨w,hw,fun x hx => ?_⟩
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨i,hi,hd⟩
    rw [mem_singleton.mp hx]
    exact ⟨j,hj,he⟩
  have hc := h.size hs ha
  exact card_le_one_iff.mp (by omega : (insert d {e} : Finset P).card ≤ 1)
    (mem_insert_self ..) (mem_insert_of_mem (mem_singleton_self _))

theorem Residue.move (h : M.Residue T Z c) (hb : M.From c T b) : M.Residue T Z b := by
  obtain ⟨w,hw,rfl⟩ := hb
  obtain ⟨a,ha,he⟩ := h.clean
  obtain ⟨u,hu,hu',hz⟩ := h.hidden
  exact ⟨⟨_,ha.extend hw,he.run M hw⟩,
    ⟨_,hu.run w,hu'.run M hw,fun z h => (hz z h).after_run w⟩,h.outside⟩

variable [Fintype A]

theorem Residue.verdict (h : M.Residue T Z c) (ho : M.ObstructionFree) {i : P}
    (hi : i ∈ T) : ∃ d, M.Verdict c.mem (c.pc i) d := by
  obtain ⟨b,hb,he,_⟩ := h.hidden
  rw [← he.mem,← he.local_eq _ hi]
  exact (ho _ hb _).verdict

theorem Residue.one (h : M.Residue T Z c) (hs : M.Safe (Z.card + 1))
    (ho : M.ObstructionFree) (hn : Fintype.card A < T.card)
    (hd : M.Outcome T c d) (he : M.Outcome T c e) : d = e := by
  obtain ⟨b,hb,hsame,hz⟩ := h.hidden
  have h' : M.Residue T Z b := by
    obtain ⟨a,ha,he⟩ := h.clean
    exact ⟨⟨a,ha,⟨he.mem.trans hsame.mem.symm,
      fun i hi => (he.local_eq i hi).trans (hsame.local_eq i hi).symm⟩⟩,
      ⟨b,hb,⟨rfl,fun _ _ => rfl⟩,hz⟩,h.outside⟩
  obtain ⟨_,hu⟩ := (h'.flat hs).constant ho hb hn
  obtain ⟨_,hx,i,hi,hi'⟩ := hd.change hsame
  obtain ⟨_,hy,j,hj,hj'⟩ := he.change hsame
  exact (hu _ hx _ hi _ hi').trans (hu _ hy _ hj _ hj').symm

def Cover.weaken (h : M.Cover L f b) (hl : L ⊆ T) : M.Cover T f b :=
  ⟨h.writer,fun a => hl (h.inside a),h.post,h.idle⟩

omit [Fintype A] [DecidableEq P] [DecidableEq A] in
theorem Supplies.cover (h : M.Supplies L f) : ∃ b, Nonempty (M.Cover L f b) := by
  classical
  unfold Supplies at h
  choose i hi v t ew using h
  let pc (j : P) := if ∃ a, i a = j then
    match M.next (f j) with
    | .write _ _ s => s
    | _ => f j
    else f j
  refine ⟨⟨v,pc⟩,⟨i,hi,fun a => ?_,fun j hj => ?_⟩⟩
  · have e : ∃ u, i u = i a := ⟨a,rfl⟩
    simp [pc,e,ew]
  · have e : ¬∃ a, i a = j := by rintro ⟨a,he⟩; exact hj a he.symm
    simp [pc,e]

theorem Prepared.residue (h : M.Prepared T Z f) (C : M.Cover T f c) :
    M.Residue T Z c := by
  obtain ⟨b,hb,hp⟩ := h.clean T Subset.rfl
  obtain ⟨v,hv,ht,hz⟩ := h.hidden
  obtain ⟨w,hw,_,hw'⟩ := C.execute b.mem
  obtain ⟨u,hu,_,hu'⟩ := C.execute v.mem
  have es : Same T b ⟨b.mem,f⟩ := ⟨rfl,hp⟩
  have et : Same T v ⟨v.mem,f⟩ := ⟨rfl,ht⟩
  refine ⟨⟨_,hb.extend hw,?_⟩,⟨_,hv.run u,?_,fun z hz' => (hz _ hz').after_run _⟩,h.outside⟩
  · simpa only [hw'] using es.run M hw
  · simpa only [hu'] using et.run M hu

/-- Once there is only one decision slot left, a change of writers
cannot change the team's verdict. -/
theorem Prepared.compare [Nonempty A] (h : M.Prepared T Z f) (hs : M.Safe (Z.card + 1))
    (ho : M.ObstructionFree) (hn : Fintype.card A < T.card)
    (C : M.Cover T f c) (E : M.Cover T f b)
    (hd : M.Outcome T c d) (he : M.Outcome T b e) : d = e := by
  have hc := h.residue C
  have hb := h.residue E
  obtain ⟨a,hr,hm,hp⟩ := C.follow E
  obtain ⟨u⟩ := ‹Nonempty A›
  obtain ⟨g,hg⟩ := hb.verdict ho (E.inside u)
  have hg' : M.Verdict a.mem (a.pc (E.writer u)) g := by rwa [hm,hp]
  exact (hc.one hs ho hn hd ((hg'.outcome (E.inside u)).before hr)).trans
    (hb.one hs ho hn (hg.outcome (E.inside u)) he)

/-- In particular, even if the outcome came from a large team, it must
be proposed by every subset that can cover the bank. -/
theorem Prepared.required [Nonempty A] (h : M.Prepared T Z f) (hs : M.Safe (Z.card + 1))
    (ho : M.ObstructionFree) (hn : Fintype.card A < T.card)
    (C : M.Cover T f c) (hd : M.Outcome T c d) (hl : L ⊆ T) (s : M.Supplies L f) :
    d ∈ L := by
  obtain ⟨b,⟨E⟩⟩ := s.cover
  obtain ⟨j⟩ := ‹Nonempty A›
  obtain ⟨g,hg⟩ := (h.residue (E.weaken hl)).verdict ho (hl (E.inside j))
  rw [h.compare hs ho hn C (E.weaken hl) hd (hg.outcome (hl (E.inside j)))]
  obtain ⟨u,hu,hp⟩ := h.clean L hl
  obtain ⟨w,hw,_,hw'⟩ := E.execute u.mem
  have he : Same L u ⟨u.mem,f⟩ := ⟨rfl,hp⟩
  have he' : Same L (M.run u w) b := hw' ▸ he.run M hw
  exact (hu.extend hw).source hs ((hg.outcome (E.inside j)).change he')

/-- A common cover gives a common indispensable actor, even if the hidden
decisions in the two histories differ. -/
theorem Prepared.overlap [Nonempty A] {U R : Finset P}
    (h : M.Prepared T Z f) (g : M.Prepared Q Y f)
    (hs : M.Safe (Z.card + 1)) (he : Y.card = Z.card) (ho : M.ObstructionFree)
    (ht : Fintype.card A < T.card) (hq : Fintype.card A < Q.card)
    (hr : M.Supplies R f) (hrt : R ⊆ T) (hrq : R ⊆ Q)
    (hl : L ⊆ T) (sl : M.Supplies L f)
    (hu : U ⊆ Q) (su : M.Supplies U f) : (L ∩ U).Nonempty := by
  obtain ⟨b,⟨C⟩⟩ := hr.cover
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨d,hd⟩ := (h.residue (C.weaken hrt)).verdict ho (hrt (C.inside a))
  have hs' : M.Safe (Y.card + 1) := by rwa [he]
  exact ⟨d,mem_inter.mpr
    ⟨h.required hs ho ht (C.weaken hrt) (hd.outcome (hrt (C.inside a))) hl sl,
     g.required hs' ho hq (C.weaken hrq) (hd.outcome (hrq (C.inside a))) hu su⟩⟩

end TruthMines.SetAgreement.Protocol
