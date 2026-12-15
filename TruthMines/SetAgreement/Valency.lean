module

public import TruthMines.SetAgreement.Match

/-!
# Comparing solo decisions across a block

Color the decisions in any way which is constant on decisions that occur
together in some allowed execution. Consider one outside process and a
group with a strategy. Their two separate solo runs yield the same color.

In the key step, move an outside write across a block. For a disjoint
write use commutation. For a write into the footprint the two banks agree
after the block, and we can insert the outside write at the last moment
before that block on the original branch. The continuation of the outside
process is then identical for both comparisons.
-/

@[expose] public section

namespace TruthMines.SetAgreement.Protocol

open Function Finset

variable {P A V S D Y : Type} [DecidableEq P] [DecidableEq A] [Fintype A]
  (M : Protocol P A V S D)

/-- The decision of one process, by itself, starting at the displayed bank
and local state. -/
def Verdict (m : A → V) (s : S) (d : D) : Prop :=
  ∃ t, M.Through univ m s t (.done d)

/-- Color is constant on each jointly attainable set of outputs. -/
def Flat (c : State P A V S) (Q : Finset P) (χ : D → Y) : Prop :=
  ∀ b, M.From c Q b → ∀ i ∈ Q, ∀ j ∈ Q, ∀ d e,
    M.next (b.pc i) = .decided d → M.next (b.pc j) = .decided e → χ d = χ e

variable {M} {Q T : Finset P} {i j : P} {s t : S} {c b : State P A V S}
  {m : A → V} {χ : D → Y} {d e : D} {J : Finset A} {w u : List P}
  {f : P → S} {L : Options P S}

omit [DecidableEq P] in
theorem Verdict.unique (hd : M.Verdict m s d) (he : M.Verdict m s e) : d = e := by
  obtain ⟨_,h⟩ := hd
  obtain ⟨_,g⟩ := he
  exact Intent.done.inj (h.unique g).2

omit [DecidableEq P] in
theorem Verdict.decided (hd : M.next s = .decided d) (m : A → V) : M.Verdict m s d :=
  ⟨s,.stop hd trivial⟩

theorem Solo.verdict (h : M.Solo c i) : ∃ d, M.Verdict c.mem (c.pc i) d := by
  obtain ⟨t,q,hq⟩ := h.through univ
  cases q with
  | done d => exact ⟨d,t,hq⟩
  | post a v s => exact False.elim (hq.at_end.2 (mem_univ _))

theorem Match.verdict (h : M.Match c Q T i m L s) (ho : M.ObstructionFree)
    (hc : M.Reachable c) : ∃ d, M.Verdict m s d := by
  obtain ⟨b,hb,rfl,rfl⟩ := h.example_state
  exact (ho b (hb.reachable hc) i).verdict

/-- After the outside process finishes, the group's choices are still
available. Only the bank may have changed. -/
theorem Match.wait (h : M.Match c Q T i m L s) (he : M.Verdict m s e)
    (hf : ∀ j ∈ T, L j (f j)) :
    ∃ b, M.From c Q b ∧ (∀ j ∈ T, b.pc j = f j) ∧ M.next (b.pc i) = .decided e := by
  obtain ⟨b,hb,hs,hi⟩ := h.realize _ hf
  obtain ⟨t,ht⟩ := he
  rw [← hi,← (show b.mem = m from hs.mem)] at ht
  obtain ⟨n,m',hr,_⟩ := ht.exec
  have ha := hb.extend (Only.solo h.direct n)
  rw [hr] at ha
  refine ⟨_,ha,fun p hp => ?_,?_⟩
  · have hne : p ≠ i := fun e => h.outside (e ▸ hp)
    simpa [hne] using hs.local_eq p hp
  · simpa [Intent.instruction] using ht.at_end.1

theorem Match.full (h : M.Match c Q T i m L s) (he : M.Verdict m s e)
    (hf : ∀ j ∈ T, L j (f j)) (hw : Only T w) (hb : M.Block ⟨m,f⟩ w univ)
    (hu : Only T u) (hj : j ∈ T) (hd : M.next ((M.run ⟨m,f⟩ (w ++ u)).pc j) = .decided d)
    (hc : M.Flat c Q χ) : χ d = χ e := by
  obtain ⟨b,hr,ht,hi⟩ := h.wait he hf
  have hs : Same T b ⟨b.mem,f⟩ := ⟨rfl,ht⟩
  have hn := (hs.run M (hw.append hu)).local_eq j hj
  rw [run_append,run_append,hb.erase (fun a ha => False.elim (ha (mem_univ _)))] at hn
  refine hc _ (hr.extend ((hw.append hu).weaken h.group)) _ (h.group hj) _ h.direct d e ?_
    (decided_run hi _)
  rw [run_append,hn,← run_append,hd]

/-- Track the label of the planned block as the outside process runs.
The hypothesis is the comparison for each of the group's subsequent
strategies, instantiated at either permitted outside state. -/
private theorem track (ho : M.ObstructionFree) (hc : M.Reachable c) (hj : j ∈ T)
    (hf : ∀ k ∈ T, L k (f k)) (hw : Only T w) (hb : M.Block ⟨m,f⟩ w J)
    (z : (A → V) → D)
    (compare : ∀ b s, M.Match c Q T i b L s → ∀ t,
      (t = s ∨ ∃ a v, M.next s = .write a v t ∧ a ∈ J) →
      ∀ e, M.Verdict (M.run ⟨b,f⟩ w).mem t e → χ (z b) = χ e)
    (h : M.Match c Q T i m L s) (he : M.Verdict m s e) : χ (z m) = χ e := by
  obtain ⟨t,ht⟩ := he
  generalize eq : Intent.done e = q at ht
  induction ht with
  | stop he _ =>
    cases eq
    exact compare _ _ h _ (.inl rfl) _ (.decided he _)
  | read he _ ih =>
    exact ih hb (h.read he) eq
  | @write b s t q a v u he _ _ ih =>
    have hb' : M.Block ⟨update b a v,f⟩ w J := hb.change (fun _ _ => rfl)
    have h' := h.write he
    have last := ih hb' h' eq
    obtain ⟨x,hx⟩ := (h'.send hj hf hw hb' (.inl rfl)).verdict ho hc
    have right := compare _ _ h' _ (.inl rfl) _ hx
    refine Eq.trans ?_ (right.symm.trans last)
    by_cases ha : a ∈ J
    · have hbm (p : A) (hp : p ∉ J) : update b a v p = b p :=
        update_of_ne (show p ≠ a from fun e => hp (e.symm ▸ ha)) _ _
      rw [hb.erase hbm] at hx
      exact compare _ _ h _ (.inr ⟨a,v,he,ha⟩) _ hx
    · rw [hb.commute ha v] at hx
      obtain ⟨y,hy⟩ := hx
      exact compare _ _ h _ (.inl rfl) _ ⟨y,.write he (mem_univ _) hy⟩

theorem Plan.color (ho : M.ObstructionFree) (hc : M.Reachable c) (flat : M.Flat c Q χ)
    (plan : M.Plan T m L d) (h : M.Match c Q T i m L s) (he : M.Verdict m s e) :
    χ d = χ e := by
  induction plan generalizing e s with
  | impossible hn => exact False.elim (hn (h.room hc))
  | @done m L d j t hj ht hd =>
    obtain ⟨f,hf⟩ := h.seed
    have hg (p : P) (hp : p ∈ T) : L p (update f j t p) := by
      by_cases ep : p = j
      · simp [ep,ht]
      · simpa [ep] using hf p hp
    obtain ⟨b,hb,hs,hi⟩ := h.wait he hg
    refine flat _ hb _ (h.group hj) _ h.direct _ _ ?_ hi
    rw [hs _ hj,update_self,hd]
  | inspect hj ht hz _ ih => exact ih (h.inspect hj ht hz) he
  | full hf hw hb hu hj hd => exact h.full he hf hw hb hu hj hd flat
  | send z hj hf hw hb _ ih =>
    refine track ho hc hj hf hw hb z (fun b s h t ht e he => ?_) h he
    have hb' : M.Block ⟨b,_⟩ _ _ := hb.change (fun _ _ => rfl)
    exact ih b (h.room hc) (h.send hj hf hw hb' ht) he

end TruthMines.SetAgreement.Protocol
