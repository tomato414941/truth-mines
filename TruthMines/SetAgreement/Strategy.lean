module

public import Mathlib.Data.Fintype.Powerset
public import TruthMines.SetAgreement.Reservation

/-!
# Strategies of a group against interference

A group chooses a block of blind writes. Between its choice and the
execution of the block, the bank can change. At the actual bank the
group can use one solo segment hidden by this block. A strategy is a
well-founded tree making provision for every such change. Its label is
the decision along the branch with no interference.

This is a game for constructing executions. The hidden segment is licensed
by the actual overwrites, without adding an instruction to the protocol.

The covering argument below follows the repeated-footprint idea in
Ellen, Gelashvili and Zhu, "Revisionist Simulations", Section 4.
-/

@[expose] public section

namespace TruthMines.SetAgreement.Protocol

open Finset Function

variable {P A V S D : Type} [DecidableEq P] [DecidableEq A]
  (M : Protocol P A V S D)

/-- Each choice at the group occurs at this bank in some reachable
configuration. We do not prescribe the state of any outsider. -/
def Room (T : Finset P) (m : A → V) (L : Options P S) : Prop :=
  ∀ f, (∀ i ∈ T, L i (f i)) →
    ∃ c, M.Reachable c ∧ Same T c ⟨m,f⟩

def resume (b : A → V) (f : P → S) (w : List P) (J : Finset A) (p : P)
    (L : Options P S) : Options P S :=
  M.after ⟨b,f⟩ w (M.advance b J p L)

/-- A full block can be saved and executed after the interfering process
finishes. Other blocks must offer a continuation at every possible bank. -/
inductive Plan [Fintype A] (T : Finset P) : (A → V) → Options P S → D → Prop where
  | impossible {m L d} : ¬ M.Room T m L → Plan T m L d
  | done {m L d i s} : i ∈ T → L i s → M.next s = .decided d → Plan T m L d
  | inspect {m L d i s h} : i ∈ T → L i s → M.next s = .inspect h →
      Plan T m (update L i (fun t => t = h m)) d → Plan T m L d
  | full {m L f w i u d} :
      (∀ j ∈ T, L j (f j)) → Only T w → M.Block ⟨m,f⟩ w univ →
      Only T u → i ∈ T → M.next ((M.run ⟨m,f⟩ (w ++ u)).pc i) = .decided d →
      Plan T m L d
  | send {m L f w J p} (z : (A → V) → D) :
      p ∈ T → (∀ j ∈ T, L j (f j)) → Only T w → M.Block ⟨m,f⟩ w J →
      (∀ b, M.Room T b L →
        Plan T (M.run ⟨b,f⟩ w).mem (M.resume b f w J p L) (z b)) →
      Plan T m L (z m)

namespace Plan

variable [Fintype A] {M} {T Q : Finset P} {m : A → V} {L R : Options P S}
  {i : P} {s : S} {d : D} {J : Finset A} {w : List P} {f : P → S}

private def Lost (M : Protocol P A V S D) (T : Finset P) (m : A → V)
    (L : Options P S) : Prop :=
  ¬ ∃ d, M.Plan T m L d

private theorem Lost.room [Nonempty D] (h : Lost M T m L) : M.Room T m L := by
  by_contra hn
  exact h ⟨Classical.arbitrary D,.impossible hn⟩

/-- At a losing position, every proposed block admits some reply leaving
another losing position. -/
private theorem Lost.reply [Nonempty D] (h : Lost M T m L)
    (hi : i ∈ T) (hf : ∀ j ∈ T, L j (f j)) (hw : Only T w)
    (hb : M.Block ⟨m,f⟩ w J) :
    ∃ b, M.Room T b L ∧ Lost M T (M.run ⟨b,f⟩ w).mem (M.resume b f w J i L) := by
  classical
  by_contra hn
  have H (b : A → V) : ∃ d, M.Room T b L →
      M.Plan T (M.run ⟨b,f⟩ w).mem (M.resume b f w J i L) d := by
    by_cases hr : M.Room T b L
    · have he : ¬ Lost M T (M.run ⟨b,f⟩ w).mem (M.resume b f w J i L) :=
        fun e => hn ⟨b,hr,e⟩
      obtain ⟨d,hd⟩ := not_not.mp he
      exact ⟨d,fun _ => hd⟩
    exact ⟨Classical.arbitrary D,fun e => False.elim (hr e)⟩
  choose z hz using H
  exact h ⟨z m,.send z hi hf hw hb hz⟩

/-- A block by members of Q, with as many distinct addresses as members.
All options outside Q are preserved. -/
private def Find (M : Protocol P A V S D) (T Q : Finset P) (L : Options P S) : Prop :=
  ∃ (m : A → V) (R : Options P S) (f : P → S) (w : List P) (J : Finset A),
    Lost M T m R ∧ (∀ j ∈ T, R j (f j)) ∧ Only Q w ∧ M.Block ⟨m,f⟩ w J ∧
    J.card = Q.card ∧ ∀ j ∉ Q, ∀ s, L j s → R j s

private def Spare (M : Protocol P A V S D) (L : Options P S) (i : P)
    (J : Finset A) : Prop :=
  ∃ s a v t, L i s ∧ M.next s = .write a v t ∧ a ∉ J

omit [DecidableEq P] [DecidableEq A] [Fintype A] in
private theorem Spare.mono (h : Spare M L i J) (e : ∀ s, L i s → R i s) :
    Spare M R i J := by
  obtain ⟨s,a,v,t,hs,hq,ha⟩ := h
  exact ⟨s,a,v,t,e s hs,hq,ha⟩

/-- If the footprint already has a spare, prepend the extra blind write. -/
private theorem add_spare (h : Lost M T m R) (hi : i ∉ Q) (hf : ∀ j ∈ T, R j (f j))
    (hw : Only Q w) (hb : M.Block ⟨m,f⟩ w J) (hc : J.card = Q.card)
    (hk : ∀ j ∉ Q, ∀ s, L j s → R j s) (hs : Spare M R i J) :
    Find M T (insert i Q) L := by
  obtain ⟨s,a,v,t,hs,he,ha⟩ := hs
  let c : State P A V S := ⟨m,update f i s⟩
  have hp : M.next (c.pc i) = .write a v t := by simp [c,he]
  refine ⟨m,R,c.pc,i :: w,insert a J,h,?_,?_,.cons hp (hb.change ?_),?_,?_⟩
  · intro j hj
    by_cases e : j = i
    · simp [c,e,hs]
    · simpa [c,e] using hf j hj
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact mem_insert_self ..
    · exact mem_insert_of_mem (hw j hj)
  · intro j hj
    have e : j ≠ i := fun e => hi (e ▸ hw j hj)
    change (M.tick c i).pc j = f j
    rw [tick_other e]
    simp [c,e]
  · rw [card_insert_of_notMem ha,card_insert_of_notMem hi,hc]
  · exact fun j hj => hk j (fun e => hj (mem_insert_of_mem e))

private theorem learn [Nonempty D] (ho : M.ObstructionFree) (h : Lost M T m L)
    (hi : i ∈ T) (hiw : i ∉ w) (hf : ∀ j ∈ T, L j (f j))
    (hw : Only T w) (hb : M.Block ⟨m,f⟩ w J) :
    ∃ b R, ∃ g : P → S, Lost M T b R ∧ (∀ j ∈ T, R j (g j)) ∧
      (∀ j ∉ w, ∀ s, L j s → R j s) ∧ Spare M R i J := by
  obtain ⟨b,hr,hl⟩ := h.reply hi hf hw hb
  obtain ⟨c,hc,he⟩ := hr f hf
  obtain ⟨t,q,hq⟩ := (ho c hc i).through J
  rw [he.mem,he.local_eq i hi] at hq
  let R := M.resume b f w J i L
  have ht : R i t := by
    simp only [R,resume,after,ite_eq_right hiw]
    exact .inr ⟨rfl,_,_,_,hf i hi,Subset.rfl,hq⟩
  let z := M.run ⟨b,f⟩ w
  have hk (j : P) (hj : j ∉ w) (s : S) (hs : L j s) : R j s := by
    simp only [R,resume,after,ite_eq_right hj]
    exact .inl hs
  refine ⟨z.mem,R,z.pc,hl,?_,hk,?_⟩
  · intro j hj
    by_cases h : j ∈ w
    · simp [R,resume,after,h,z]
    · rw [show z.pc j = f j from M.run_idle _ h]
      exact hk j h _ (hf j hj)
  · cases q with
    | done d => exact False.elim (hl ⟨d,.done hi ht hq.at_end.1⟩)
    | post a v s => exact ⟨_,_,_,_,ht,hq.at_end⟩

private theorem enlarge [Nonempty D] (ho : M.ObstructionFree)
    (hs : Q ⊆ T) (hi : i ∈ T) (hn : i ∉ Q)
    (ih : ∀ {m L} {f : P → S}, Lost M T m L → (∀ j ∈ T, L j (f j)) → Find M T Q L)
    (todo : Finset (Finset A)) (h : Lost M T m L) (hf : ∀ j ∈ T, L j (f j))
    (ht : ∀ J ∉ todo, Spare M L i J) :
    Find M T (insert i Q) L := by
  induction todo using Finset.strongInductionOn generalizing m L f with
  | _ todo less =>
    obtain ⟨b,R,g,w,J,hb,hg,hw,hr,hc,hk⟩ := ih h hf
    by_cases hj : J ∈ todo
    · have he : i ∉ w := fun e => hn (hw i e)
      obtain ⟨z,U,u,hz,hu,hk',hp⟩ := learn ho hb hi he hg (fun j e => hs (hw j e)) hr
      have keep (j : P) (e : j ∉ Q) (t : S) (v : L j t) : U j t :=
        hk' j (fun h => e (hw _ h)) t (hk j e t v)
      have ht' (K : Finset A) (e : K ∉ todo.erase J) : Spare M U i K := by
        by_cases eq : K = J
        · exact eq.symm ▸ hp
        · exact (ht K (fun hm => e (mem_erase.mpr ⟨eq,hm⟩))).mono (keep i hn)
      obtain ⟨m',L',f',w',J',h',hf',hw',hb',hc',hl'⟩ :=
        less _ (erase_ssubset hj) hz hu ht'
      exact ⟨m',L',f',w',J',h',hf',hw',hb',hc',fun j hj t v =>
        hl' j hj t (keep j (fun h => hj (mem_insert_of_mem h)) t v)⟩
    · exact add_spare hb hn hg hw hr hc hk ((ht J hj).mono (hk i hn))

private theorem build [Nonempty D] (ho : M.ObstructionFree) (hs : Q ⊆ T)
    (h : Lost M T m L) (hf : ∀ j ∈ T, L j (f j)) : Find M T Q L := by
  induction Q using Finset.induction_on generalizing m L f with
  | empty => exact ⟨m,L,f,[],∅,h,hf,by simp [Only],.nil,rfl,fun _ _ _ e => e⟩
  | @insert i Q hn ih =>
    rw [insert_subset_iff] at hs
    exact enlarge ho hs.2 hs.1 hn (fun h hf => ih hs.2 h hf) univ h hf
      (fun _ e => False.elim (e (mem_univ _)))

/-- A nonempty group with at least as many members as registers has a
strategy, from arbitrary nonempty options. Impossible branches are vacuous.
The other branches have to produce a real decision. -/
theorem exists_plan [Nonempty D] (ho : M.ObstructionFree) (ht : T.Nonempty)
    (hc : Fintype.card A ≤ T.card) (m : A → V) (hf : ∀ i ∈ T, L i (f i)) :
    ∃ d, M.Plan T m L d := by
  by_contra hl
  obtain ⟨b,R,g,w,J,hb,hg,hw,hr,hc',_⟩ :=
    build ho (Subset.refl T) (show Lost M T m L from hl) hf
  have he : J = univ := eq_univ_of_card J (Nat.le_antisymm (card_le_univ J) (hc'.symm ▸ hc))
  subst J
  obtain ⟨i,hi⟩ := ht
  obtain ⟨c,hc,he⟩ := hb.room g hg
  obtain ⟨n,d,hd⟩ := ho _ (hc.run w) i
  have hon : Only T (List.replicate n i) :=
    fun _ e => (List.eq_of_mem_replicate e).symm ▸ hi
  refine hb ⟨d,.full hg hw hr hon hi ?_⟩
  rw [run_append,← ((he.run M hw).run M hon).local_eq i hi,hd]

/-- Along the branch with no interference the group can insist on any
given finite execution of its own. On the other branches it may use the
covering strategy and obtain a different decision. -/
theorem prescribe (ho : M.ObstructionFree) (hc : Fintype.card A ≤ T.card)
    (hf : ∀ j ∈ T, L j (f j)) (hw : Only T w) (hi : i ∈ T)
    (hd : M.next ((M.run ⟨m,f⟩ w).pc i) = .decided d) :
    M.Plan T m L d := by
  classical
  have : Nonempty D := ⟨d⟩
  induction w generalizing m L f with
  | nil => exact .done hi (hf i hi) hd
  | cons j w ih =>
    have hj := hw j List.mem_cons_self
    have hu : Only T w := fun p e => hw p (List.mem_cons_of_mem _ e)
    rw [run] at hd
    cases he : M.next (f j) with
    | decided y =>
      simp only [tick,he] at hd
      exact ih hf hu hd
    | inspect z =>
      simp only [tick,he] at hd
      refine .inspect hj (hf j hj) he (ih ?_ hu hd)
      intro k hk
      by_cases e : k = j
      · simp [e]
      · simpa [e] using hf k hk
    | write a v t =>
      let N (b : A → V) := M.resume b f [j] {a} j L
      let g := update f j t
      have hg (b : A → V) (k) (hk : k ∈ T) : N b k (g k) := by
        by_cases e : k = j
        · simp [N,resume,after,run,tick,he,e,g]
        · simp only [N,resume,after,List.mem_singleton,ite_eq_right e,g,update_of_ne e]
          exact .inl (hf k hk)
      simp only [tick,he] at hd
      have planned : M.Plan T (update m a v) (N m) d := ih (hg m) hu hd
      have some_plan (b : A → V) : ∃ y, M.Plan T (update b a v) (N b) y :=
        exists_plan ho ⟨i,hi⟩ hc _ (hg b)
      choose z hz using some_plan
      have branch (b : A → V) (_ : M.Room T b L) :
          M.Plan T (M.run ⟨b,f⟩ [j]).mem (N b) (update z m d b) := by
        simp only [run,tick,he]
        by_cases e : b = m
        · simpa [e]
        · simpa [e] using hz b
      have send := Plan.send (m := m) (update z m d) hj hf
        (show Only T [j] by simpa [Only]) (.cons he .nil) branch
      simpa using send

end Plan

end TruthMines.SetAgreement.Protocol
