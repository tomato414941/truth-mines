module

public import TruthMines.SetAgreement.Overwrite
public import TruthMines.SetAgreement.Projection

/-!
# Simultaneous realization of choices of private states

At a fixed input, keep a set of possible private states for each process.
Every combination must come from a single execution. Between a solo segment
and the block erasing its writes, the bank need only agree outside the
footprint. In this interval any number of other, independently chosen
processes may each execute a pending blind write into the footprint.

After the block, the choices for processes outside the block are again
independent, now at one exact bank. This permits iteration without assuming
that separately attainable states of different processes can be combined.
-/

@[expose] public section

namespace TruthMines.SetAgreement.Protocol

open Function Finset

variable {P A V S D : Type} [DecidableEq P] [DecidableEq A]

abbrev Options (P S : Type) := P → S → Prop

def Possible (M : Protocol P A V S D) (x : P → D) (m : A → V) (J : Finset A)
    (L : Options P S) : Prop :=
  ∀ f : P → S, (∀ i, L i (f i)) →
    ∃ w b, M.run (M.init x) w = ⟨b, f⟩ ∧ ∀ a ∉ J, b a = m a

variable {M : Protocol P A V S D} {x : P → D} {m : A → V}
  {L R : Options P S} {J : Finset A}

theorem Possible.start (M : Protocol P A V S D) (x : P → D) :
    M.Possible x M.initial ∅ (fun i s => s = M.start i (x i)) := by
  intro f hf
  have he : f = fun i => M.start i (x i) := funext hf
  exact ⟨[], M.initial, by rw [he]; rfl, fun _ _ => rfl⟩

theorem Possible.exact_run (h : M.Possible x m ∅ L) {f : P → S}
    (hf : ∀ i, L i (f i)) : ∃ w, M.run (M.init x) w = ⟨m, f⟩ := by
  obtain ⟨w,b,hw,hb⟩ := h f hf
  have he : b = m := funext fun a => hb a (notMem_empty _)
  exact ⟨w, by rw [hw, he]⟩

theorem Possible.mono (h : M.Possible x m J L) (hs : ∀ i s, R i s → L i s) :
    M.Possible x m J R :=
  fun f hf => h f (fun i => hs _ _ (hf i))

/-- One process may have advanced through any subset of the footprint.
The subset can have been selected before all the writes were known. -/
def advance (M : Protocol P A V S D) (m : A → V) (J : Finset A)
    (p : P) (L : Options P S) : Options P S :=
  fun i t => L i t ∨ (i = p ∧ ∃ s K q, L i s ∧ K ⊆ J ∧ M.Through K m s t q)

theorem Possible.advance (h : M.Possible x m ∅ L) (J : Finset A) (p : P) :
    M.Possible x m J (M.advance m J p L) := by
  intro f hf
  by_cases hp : L p (f p)
  · obtain ⟨w,hw⟩ := h.exact_run (f := f) fun i => by
      rcases hf i with e | ⟨rfl,_⟩
      · exact e
      · exact hp
    exact ⟨w,m,hw,fun _ _ => rfl⟩
  obtain ⟨_,s,K,q,hs,hK,hq⟩ := (hf p).resolve_left hp
  have hi : ∀ i, L i (update f p s i) := by
    intro i
    by_cases e : i = p
    · simpa [e]
    · rw [update_of_ne e]
      exact (hf i).resolve_right (fun k => e k.1)
  obtain ⟨w,hw⟩ := h.exact_run hi
  let c : State P A V S := ⟨m, update f p s⟩
  have ht : M.Through K c.mem (c.pc p) (f p) q := by simpa [c]
  obtain ⟨n,b,hb,he⟩ := ht.exec
  exact ⟨w ++ List.replicate n p,b,by rw [run_append,hw,hb]; simp [c],
    fun a ha => he a (fun e => ha (hK e))⟩

/-- All other processes may independently choose to execute a blind write
inside the footprint. -/
def hide (M : Protocol P A V S D) (J : Finset A) (L : Options P S) : Options P S :=
  fun i t => L i t ∨ ∃ s a v, L i s ∧ M.next s = .write a v t ∧ a ∈ J

/-- Local options that work at every allowed bank can be added independently. -/
theorem Possible.independent [Fintype P] (h : M.Possible x m J L)
    (step : ∀ i t, R i t → L i t ∨ ∃ s, L i s ∧
      ∀ (b : A → V) (f : P → S), (∀ a ∉ J, b a = m a) → f i = s →
        ∃ w b', M.run ⟨b,f⟩ w = ⟨b', update f i t⟩ ∧ ∀ a ∉ J, b' a = m a) :
    M.Possible x m J R := by
  suffices hh : ∀ Q : Finset P,
      M.Possible x m J (fun i t => if i ∈ Q then R i t else L i t) by
    simpa using hh univ
  intro Q
  induction Q using Finset.induction_on with
  | empty => simpa
  | @insert p Q hp ih =>
    intro f hf
    have hq (s : S) (hs : L p s) : ∀ i,
        if i ∈ Q then R i (update f p s i) else L i (update f p s i) := by
      intro i
      by_cases e : i = p
      · simp [e,hp,hs]
      · simpa [e] using hf i
    rcases step p (f p) (by simpa using hf p) with h0 | ⟨s,hs,hw⟩
    · simpa using ih _ (hq _ h0)
    obtain ⟨w,b,hb,hb'⟩ := ih _ (hq s hs)
    obtain ⟨v,a,he,ha⟩ := hw b (update f p s) hb' (update_self ..)
    exact ⟨w ++ v, a, by rw [run_append,hb,he]; simp, ha⟩

theorem Possible.hide [Fintype P] (h : M.Possible x m J L) :
    M.Possible x m J (M.hide J L) := by
  apply h.independent
  rintro i t (hl | ⟨s,a,v,hs,hw,ha⟩)
  · exact .inl hl
  refine .inr ⟨s,hs,fun b f hb he => ⟨[i],update b a v,?_,fun y hy => ?_⟩⟩
  · simp [run,tick,he,hw]
  · rw [update_of_ne (show y ≠ a from fun e => hy (e.symm ▸ ha)), hb y hy]

variable {c : State P A V S} {w : List P}

/-- Post-block choices at the writers are the actual continuations. -/
def after (M : Protocol P A V S D) (c : State P A V S) (w : List P) (L : Options P S) :
    Options P S :=
  fun i s => if i ∈ w then (M.run c w).pc i = s else L i s

theorem Possible.finish (h : M.Possible x c.mem J L)
    (hb : M.Block c w J) (hw : ∀ i ∈ w, L i (c.pc i)) :
    M.Possible x (M.run c w).mem ∅ (M.after c w L) := by
  intro f hf
  let g (i : P) := if i ∈ w then c.pc i else f i
  have hg (i : P) : L i (g i) := by
    by_cases hi : i ∈ w
    · simpa [g,hi] using hw _ hi
    · simpa [after,g,hi] using hf i
  obtain ⟨u,b,he,hm⟩ := h g hg
  have hr : M.run ⟨b,g⟩ w = ⟨(M.run c w).mem, f⟩ := by
    have hs : Same w.toFinset (⟨b,g⟩ : State P A V S) ⟨b,c.pc⟩ :=
      ⟨rfl, fun i hi => by simp [g,List.mem_toFinset.mp hi]⟩
    obtain ⟨hbank,hstate⟩ := hs.run M (w := w) (fun _ => List.mem_toFinset.mpr)
    rw [hb.erase hm] at hbank hstate
    have ep : (M.run ⟨b,g⟩ w).pc = f := by
      funext i
      by_cases hi : i ∈ w
      · rw [hstate _ (List.mem_toFinset.mpr hi)]
        simpa [after,hi] using hf i
      · rw [run_idle _ _ hi]
        simp [g,hi]
    rw [← hbank, ← ep]
  exact ⟨u ++ w,_,by rw [run_append,he,hr],fun _ _ => rfl⟩

/-- Each of the local choices on the right can be combined with all the
other choices. Only the designated process p gets the general solo segment,
even if several different processes are idle during the block. -/
theorem Possible.block [Fintype P] (h : M.Possible x c.mem ∅ L)
    (hb : M.Block c w J) (hw : ∀ i ∈ w, L i (c.pc i)) (p : P) :
    M.Possible x (M.run c w).mem ∅
      (M.after c w (M.hide J (M.advance c.mem J p L))) :=
  ((h.advance J p).hide).finish hb (fun i hi => .inl (.inl (hw i hi)))

/-- Recording an observation requires no exclusive window. -/
def observe (M : Protocol P A V S D) (m : A → V) (L : Options P S) : Options P S :=
  fun i t => L i t ∨ ∃ s q, L i s ∧ M.Prepare m s t q

theorem Possible.observe [Fintype P] (h : M.Possible x m ∅ L) :
    M.Possible x m ∅ (M.observe m L) := by
  apply h.independent
  rintro i t (hl | ⟨s,q,hs,hw⟩)
  · exact .inl hl
  refine .inr ⟨s,hs,fun b f hb he => ?_⟩
  have hm : b = m := funext fun a => hb a (notMem_empty _)
  have ht : M.Prepare (State.mem (⟨b,f⟩ : State P A V S)) (f i) t q := by
    simpa [he,hm]
  obtain ⟨n,hn⟩ := Prepare.exec (c := ⟨b,f⟩) (i := i) ht
  exact ⟨List.replicate n i,b,hn,hb⟩

end TruthMines.SetAgreement.Protocol
