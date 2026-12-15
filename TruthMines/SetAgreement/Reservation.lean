module

public import TruthMines.SetAgreement.Replay

/-!
# Growing a block of pending writes

A process can stop just before its first write outside the current footprint.
Its earlier writes may affect the next process that tries to extend the block.
We retain that intermediate bank exactly, so that later processes can run
against it. When we discharge the block, the effect of the extension on the
old result is just the new blind write. Choices of private states outside
the block remain jointly realizable throughout.
-/

@[expose] public section

namespace TruthMines.SetAgreement.Protocol

open Function Finset

variable {P A V S D : Type} [DecidableEq P] [DecidableEq A]

/-- The selected private states are one jointly possible choice and include
all the states needed for the writes in the block. -/
structure Reservation (M : Protocol P A V S D) (x : P → D)
    (c : State P A V S) (L : Options P S) (w : List P) (J : Finset A) : Prop where
  possible : M.Possible x c.mem ∅ L
  selected : ∀ i, L i (c.pc i)
  block : M.Block c w J

variable {M : Protocol P A V S D} {x : P → D} {m : A → V} {c : State P A V S}
  {L : Options P S} {w : List P} {J : Finset A} {i : P} {n : ℕ}
  {s t : S} {q : Intent A V S D}

theorem Possible.fix_solo (h : M.Possible x c.mem ∅ L) (hs : L i (c.pc i))
    (hr : M.run c (List.replicate n i) = ⟨m,update c.pc i t⟩) :
    M.Possible x m ∅ (update L i (fun v => v = t)) := by
  intro f hf
  let g := update f i (c.pc i)
  have hg (j : P) : L j (g j) := by
    by_cases e : j = i
    · simpa [e,g] using hs
    · simpa [e,g] using hf j
  obtain ⟨u,hu⟩ := h.exact_run hg
  have honly : Only {i} (List.replicate n i) := by
    intro j hj
    exact mem_singleton.mpr (List.eq_of_mem_replicate hj)
  have same : Same {i} (⟨c.mem,g⟩ : State P A V S) c :=
    ⟨rfl, by simp [g]⟩
  have he := same.run M honly
  rw [hr] at he
  have ep : (M.run ⟨c.mem,g⟩ (List.replicate n i)).pc = f := by
    funext j
    by_cases e : j = i
    · subst j
      rw [he.local_eq i (mem_singleton_self _)]
      simpa using (show f i = t by simpa using hf i).symm
    · rw [run_idle _ _ (fun h => e (List.eq_of_mem_replicate h))]
      simp [g,e]
  refine ⟨u ++ List.replicate n i,m,?_,fun _ _ => rfl⟩
  rw [run_append,hu]
  exact congrArg₂ State.mk he.mem ep

/-- Replaying one pending block at an arbitrary bank and with other private
states changed preserves its footprint. -/
theorem Block.change (h : M.Block c w J) {b : State P A V S}
    (hs : ∀ j ∈ w, b.pc j = c.pc j) : M.Block b w J := by
  induction h generalizing b with
  | nil => exact .nil
  | @cons c p a v u w J he _ ih =>
    have hp := hs p List.mem_cons_self
    refine .cons (by rw [hp,he]) (ih ?_)
    intro j hj
    by_cases e : j = p
    · simp [tick,hp,he,e]
    · rw [tick_other e, tick_other e, hs _ (List.mem_cons_of_mem _ hj)]

/-- A write to an address outside the footprint commutes past the block. -/
theorem Block.commute (h : M.Block c w J) {a : A} (ha : a ∉ J) (v : V) :
    M.run ⟨update c.mem a v,c.pc⟩ w =
      ⟨update (M.run c w).mem a v,(M.run c w).pc⟩ := by
  induction h with
  | nil => rfl
  | @cons c p b z t w J he _ ih =>
    simp only [mem_insert,not_or] at ha
    rw [run,run,← ih ha.2]
    simp [tick,he,update_comm ha.1]

namespace Reservation

theorem empty (h : M.Possible x c.mem ∅ L) (hs : ∀ i, L i (c.pc i)) :
    M.Reservation x c L [] ∅ := ⟨h,hs,.nil⟩

theorem reachable (h : M.Reservation x c L w J) : M.Reachable c := by
  obtain ⟨u,hu⟩ := h.possible.exact_run h.selected
  exact ⟨x,u,hu⟩

/-- Prepending the new pending write does not affect the results of the
other writes. Even the intermediate bank, before discharging the new block,
is the same for every choice of the remaining private states. -/
theorem grow (h : M.Reservation x c L w J) (hi : i ∉ w)
    {a : A} {v : V} (hp : M.Through J c.mem (c.pc i) t (.post a v s)) :
    a ∉ J ∧ ∃ b, M.Reservation x b (update L i (fun u => u = t)) (i :: w) (insert a J) ∧
      M.run b (i :: w) = ⟨update (M.run c w).mem a v,update (M.run c w).pc i s⟩ := by
  obtain ⟨he,ha⟩ := hp.at_end
  change M.next t = .write a v s at he
  change a ∉ J at ha
  obtain ⟨n,m,hr,hm⟩ := hp.exec
  let b : State P A V S := ⟨m,update c.pc i t⟩
  have hb : M.next (b.pc i) = .write a v s := by simp [b,he]
  have hw : M.tick b i = ⟨update m a v, update c.pc i s⟩ := by simp [tick,b,he]
  refine ⟨ha,b,⟨h.possible.fix_solo (h.selected i) hr,?_,.cons hb (h.block.change ?_)⟩,?_⟩
  · intro j
    by_cases e : j = i
    · simp [e,b]
    · simpa [e,b] using h.selected j
  · intro j hj
    have e : j ≠ i := fun e => hi (e ▸ hj)
    rw [hw]
    simp [e]
  · have h' : M.Block (⟨update c.mem a v,c.pc⟩ : State P A V S) w J :=
      h.block.change (fun _ _ => rfl)
    have he' : M.run ⟨update m a v,c.pc⟩ w = M.run ⟨update c.mem a v,c.pc⟩ w :=
      h'.erase (fun z hz => by by_cases e : z = a <;> simp [e,hm z hz])
    rw [run,hw,run_replace M ⟨update m a v,c.pc⟩ s hi,he',h.block.commute ha]

/-- With more available processes than remaining addresses, a decision
can be inserted before the block is discharged. The bank outside the
footprint of the enlarged block is undisturbed. All original writers get
exactly their continuations. All unused processes keep their options. -/
theorem insert_decision [Fintype P] [Fintype A]
    (h : M.Reservation x c L w J) (ho : M.ObstructionFree)
    (Q : Finset P) (hd : ∀ i ∈ Q, i ∉ w) (hc : Fintype.card A < J.card + Q.card) :
    ∃ (i : P) (t : S) (d : D) (b : State P A V S) (R : Options P S) (K : Finset A),
      i ∈ Q ∧ M.next t = .decided d ∧ R i t ∧
      M.Possible x b.mem ∅ R ∧ (∀ j, R j (b.pc j)) ∧
      (∀ j ∈ w, b.pc j = (M.run c w).pc j) ∧
      (∀ j ∉ w, j ∉ Q → ∀ u, L j u → R j u) ∧
      J ⊆ K ∧ K.card < J.card + Q.card ∧
      (∀ a ∈ J, b.mem a = (M.run c w).mem a) ∧ (∀ a ∉ K, b.mem a = (M.run c w).mem a) := by
  induction Q using Finset.induction_on generalizing c L w J with
  | empty => simp only [card_empty, Nat.add_zero] at hc; exact False.elim ((card_le_univ J).not_gt hc)
  | @insert p Q hp ih =>
    rw [card_insert_of_notMem hp] at hc ⊢
    have hwp := hd p (mem_insert_self ..)
    obtain ⟨t,q,hq⟩ := (ho c h.reachable p).through J
    cases q with
    | done d =>
      let R := M.after c w (M.hide J (M.advance c.mem J p L))
      refine ⟨p,t,d,M.run c w,R,J,mem_insert_self ..,hq.at_end.1,?_,
        h.possible.block h.block (fun j _ => h.selected j) p,?_,
        fun _ _ => rfl,?_,Subset.rfl,by omega,fun _ _ => rfl,fun _ _ => rfl⟩
      · simp only [R,after,ite_eq_right hwp]
        exact .inl (.inr ⟨rfl,_,_,_,h.selected p,Subset.rfl,hq⟩)
      · intro j
        simp only [R,after]
        split
        · trivial
        · rename_i hj
          rw [run_idle _ _ hj]
          exact .inl (.inl (h.selected j))
      · intro j hj _ u hu
        simp only [R,after,ite_eq_right hj]
        exact .inl (.inl hu)
    | post a v s =>
      obtain ⟨ha,z,hz,he⟩ := h.grow hwp hq
      have hd' (j : P) (hj : j ∈ Q) : j ∉ p :: w := by
        simpa [List.mem_cons] using
          And.intro (show j ≠ p from fun e => hp (e ▸ hj)) (hd j (mem_insert_of_mem hj))
      have hc' : Fintype.card A < (insert a J).card + Q.card := by
        rw [card_insert_of_notMem ha]
        omega
      obtain ⟨i,u,d,b,R,K,hi,hu,hr,hb,hs,hj,hl,hk,hk',hm,hn⟩ := ih hz hd' hc'
      rw [he] at hj hm hn
      rw [card_insert_of_notMem ha] at hk'
      refine ⟨i,u,d,b,R,K,mem_insert_of_mem hi,hu,hr,hb,hs,?_,?_,
        Subset.trans (subset_insert ..) hk,by omega,?_,?_⟩
      · intro j hw
        have hne : j ≠ p := fun e => hwp (e ▸ hw)
        simpa [hne] using hj j (List.mem_cons_of_mem _ hw)
      · intro j hw hq u h
        rw [mem_insert,not_or] at hq
        exact hl j (by simp [hq.1,hw]) hq.2 u (by simpa [hq.1])
      · intro y hy
        have hne : y ≠ a := fun e => ha (e ▸ hy)
        simpa [hne] using hm y (mem_insert_of_mem hy)
      · intro y hy
        have hne : y ≠ a := fun e => hy (e.symm ▸ hk (mem_insert_self a J))
        simpa [hne] using hn y hy

end Reservation

end TruthMines.SetAgreement.Protocol
