module

public import TruthMines.SetAgreement.Strategy

/-!
# A strategy in the presence of another process

Fix a starting configuration and a set of allowed processes. Keep all
options of a group simultaneously realizable alongside the displayed
state of a process outside it. In particular, if this process has a
pending blind write into the footprint of a group block, we can execute
the write *after* the inserted solo segment but *before* the block.
This gives the process its continuation while preserving the original
branch of the group's strategy.
-/

@[expose] public section

namespace TruthMines.SetAgreement

open Function Finset

variable {P A V S D : Type} [DecidableEq P] [DecidableEq A]
  {Q T : Finset P} {i j : P} {w u : List P}

omit [DecidableEq P] in
theorem Only.append (hw : Only Q w) (hu : Only Q u) : Only Q (w ++ u) := by
  intro j hj
  exact (List.mem_append.mp hj).elim (hw j) (hu j)

omit [DecidableEq P] in
theorem Only.weaken (hw : Only T w) (hs : T ⊆ Q) : Only Q w :=
  fun _ e => hs (hw _ e)

omit [DecidableEq P] in
theorem Only.solo (hi : i ∈ Q) (n : ℕ) : Only Q (List.replicate n i) :=
  fun _ e => (List.eq_of_mem_replicate e).symm ▸ hi

namespace Protocol

variable (M : Protocol P A V S D) (c : State P A V S)

def From (Q : Finset P) (b : State P A V S) : Prop :=
  ∃ w, Only Q w ∧ M.run c w = b

variable {M c} {b : State P A V S} {m : A → V} {s t : S}
  {L : Options P S} {J : Finset A} {f : P → S}

theorem From.extend (h : M.From c Q b) (hw : Only Q w) : M.From c Q (M.run b w) := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨_,hu.append hw,M.run_append ..⟩

theorem From.step (h : M.From c Q b) (hi : i ∈ Q) : M.From c Q (M.tick b i) :=
  h.extend (w := [i]) (by simpa [Only])

theorem From.reachable (h : M.From c Q b) (hc : M.Reachable c) : M.Reachable b := by
  obtain ⟨_,_,rfl⟩ := h
  exact hc.run _

structure Match (M : Protocol P A V S D) (c : State P A V S) (Q T : Finset P)
    (i : P) (m : A → V) (L : Options P S) (s : S) : Prop where
  group : T ⊆ Q
  direct : i ∈ Q
  outside : i ∉ T
  seed : ∃ f : P → S, ∀ j ∈ T, L j (f j)
  realize : ∀ f, (∀ j ∈ T, L j (f j)) →
    ∃ b, M.From c Q b ∧ Same T b ⟨m,f⟩ ∧ b.pc i = s

namespace Match

theorem room (h : M.Match c Q T i m L s) (hc : M.Reachable c) : M.Room T m L := by
  intro f hf
  obtain ⟨b,hb,hs,_⟩ := h.realize f hf
  exact ⟨b,hb.reachable hc,hs⟩

theorem example_state (h : M.Match c Q T i m L s) :
    ∃ b, M.From c Q b ∧ b.mem = m ∧ b.pc i = s := by
  obtain ⟨f,hf⟩ := h.seed
  obtain ⟨b,hb,he,hs⟩ := h.realize f hf
  exact ⟨b,hb,he.mem,hs⟩

theorem inspect (h : M.Match c Q T i m L s) (hj : j ∈ T)
    (ht : L j t) {z : (A → V) → S} (he : M.next t = .inspect z) :
    M.Match c Q T i m (update L j (fun u => u = z m)) s := by
  obtain ⟨f,hf⟩ := h.seed
  refine ⟨h.group,h.direct,h.outside,⟨update f j (z m),?_⟩,?_⟩
  · intro p hp
    by_cases ep : p = j
    · simp [ep]
    · simpa [ep] using hf p hp
  intro g hg
  have hg' (p : P) (hp : p ∈ T) : L p (update g j t p) := by
    by_cases e : p = j
    · simp [e,ht]
    · simpa [e] using hg p hp
  obtain ⟨b,hb,hs,hi⟩ := h.realize _ hg'
  have hj' : b.pc j = t := by simpa using hs.local_eq _ hj
  refine ⟨_,hb.step (h.group hj),⟨?_,?_⟩,?_⟩
  · simp [tick,hj',he,hs.mem]
  · intro p hp
    by_cases ep : p = j
    · subst p
      simp only [tick,hj',he,update_self,hs.mem]
      exact (show g j = z m by simpa using hg j hj).symm
    rw [tick_other ep,hs.local_eq _ hp]
    exact update_of_ne ep _ _
  · rw [tick_other (show i ≠ j from fun e => h.outside (e.symm ▸ hj)),hi]

private theorem direct_step (h : M.Match c Q T i m L s) {b' : A → V}
    (he : ∀ u, u i = s → M.tick ⟨m,u⟩ i = ⟨b',update u i t⟩) :
    M.Match c Q T i b' L t := by
  refine ⟨h.group,h.direct,h.outside,h.seed,fun f hf => ?_⟩
  obtain ⟨b,hb,hs,hi⟩ := h.realize f hf
  have e : M.tick b i = ⟨b',update b.pc i t⟩ := by
    simpa [← (show b.mem = m from hs.mem)] using he _ hi
  refine ⟨_,hb.step h.direct,?_⟩
  rw [e]
  refine ⟨⟨rfl,fun j hj => ?_⟩,update_self ..⟩
  have hj' : j ≠ i := fun e => h.outside (e ▸ hj)
  exact (update_of_ne hj' _ _).trans (hs.local_eq _ hj)

theorem read (h : M.Match c Q T i m L s) {z : (A → V) → S}
    (he : M.next s = .inspect z) : M.Match c Q T i m L (z m) :=
  h.direct_step (fun u hu => by simp [tick,hu,he])

theorem write (h : M.Match c Q T i m L s) {a : A} {v : V}
    (he : M.next s = .write a v t) : M.Match c Q T i (update m a v) L t :=
  h.direct_step (fun u hu => by simp [tick,hu,he])

/-- First insert the hidden solo segment. The bank may now differ on J. -/
private theorem before (h : M.Match c Q T i m L s) (hj : j ∈ T)
    (hf : ∀ p ∈ T, M.advance m J j L p (f p)) :
    ∃ b, M.From c Q b ∧ (∀ a ∉ J, b.mem a = m a) ∧ (∀ p ∈ T, b.pc p = f p) ∧ b.pc i = s := by
  by_cases e : L j (f j)
  · obtain ⟨b,hb,hs,hi⟩ := h.realize f (fun p hp => by
      rcases hf p hp with h | ⟨rfl,_⟩
      · exact h
      · exact e)
    exact ⟨b,hb,fun a _ => congrFun hs.mem a,hs.local_eq,hi⟩
  obtain ⟨_,u,K,z,hu,hK,hz⟩ := (hf _ hj).resolve_left e
  have he (p : P) (hp : p ∈ T) : L p (update f j u p) := by
    by_cases he : p = j
    · simp [he,hu]
    rw [update_of_ne he]
    exact (hf p hp).resolve_right (fun k => he k.1)
  obtain ⟨b,hb,hs,hi⟩ := h.realize _ he
  have hz' : M.Through K b.mem (b.pc j) (f j) z := by
    rw [hs.mem,hs.local_eq _ hj]
    simpa
  obtain ⟨n,b',hr,hm⟩ := hz'.exec
  have ha := hb.extend (Only.solo (h.group hj) n)
  rw [hr] at ha
  refine ⟨_,ha,fun a hJ => ?_,fun p hp => ?_,?_⟩
  · exact (hm a (fun e => hJ (hK e))).trans (congrFun hs.mem a)
  · by_cases ep : p = j
    · simp [ep]
    · simpa [ep] using hs.local_eq p hp
  · have hne : i ≠ j := fun e => h.outside (e.symm ▸ hj)
    simp [hne,hi]

/-- The extra write can be placed after the solo insertion, since it is blind. -/
private theorem covered (h : M.Match c Q T i m L s) (hj : j ∈ T)
    (hf : ∀ p ∈ T, M.advance m J j L p (f p))
    (e : t = s ∨ ∃ a v, M.next s = .write a v t ∧ a ∈ J) :
    ∃ b, M.From c Q b ∧ (∀ a ∉ J, b.mem a = m a) ∧ (∀ p ∈ T, b.pc p = f p) ∧ b.pc i = t := by
  obtain ⟨b,hb,hm,ht,hi⟩ := h.before hj hf
  rcases e with rfl | ⟨a,v,he,ha⟩
  · exact ⟨b,hb,hm,ht,hi⟩
  refine ⟨_,hb.step h.direct,fun k hk => ?_,fun p hp => ?_,?_⟩
  · have hne : k ≠ a := fun e => hk (e.symm ▸ ha)
    simp [tick,hi,he,hne,hm k hk]
  · rw [tick_other (show p ≠ i from fun e => h.outside (e ▸ hp)),ht p hp]
  · simp [tick,hi,he]

/-- At the bank just after a block we can match either the outside process
itself, or its continuation if its next write was overwritten. -/
theorem send (h : M.Match c Q T i m L s) (hj : j ∈ T)
    (hf : ∀ k ∈ T, L k (f k)) (hw : Only T w) (hb : M.Block ⟨m,f⟩ w J)
    (e : t = s ∨ ∃ a v, M.next s = .write a v t ∧ a ∈ J) :
    M.Match c Q T i (M.run ⟨m,f⟩ w).mem (M.resume m f w J j L) t := by
  refine ⟨h.group,h.direct,h.outside,⟨(M.run ⟨m,f⟩ w).pc,?_⟩,fun g hg => ?_⟩
  · intro p hp
    by_cases ep : p ∈ w
    · simp [resume,after,ep]
    simp only [resume,after,ite_eq_right ep,run_idle _ _ ep]
    exact .inl (hf p hp)
  let u (p : P) := if p ∈ w then f p else g p
  have hu (p : P) (hp : p ∈ T) : M.advance m J j L p (u p) := by
    by_cases ep : p ∈ w
    · simp [u,ep,advance,hf p hp]
    · simpa [resume,after,u,ep] using hg p hp
  obtain ⟨b,hr,hm,ht,hi⟩ := h.covered hj hu e
  have hs : Same w.toFinset b ⟨b.mem,f⟩ := by
    refine ⟨rfl,fun p hp => ?_⟩
    have ep := List.mem_toFinset.mp hp
    rw [ht p (hw p ep)]
    simp [u,ep]
  obtain ⟨hbank,hstate⟩ := hs.run M (w := w) (fun _ => List.mem_toFinset.mpr)
  rw [hb.erase hm] at hbank hstate
  refine ⟨_,hr.extend (hw.weaken h.group),⟨hbank,fun p hp => ?_⟩,?_⟩
  · by_cases ep : p ∈ w
    · rw [hstate _ (List.mem_toFinset.mpr ep)]
      simpa [resume,after,ep] using hg p hp
    rw [run_idle _ _ ep,ht p hp]
    simp [u,ep]
  · rw [run_idle _ _ (show i ∉ w from fun hi => h.outside (hw i hi)),hi]

end Match

end Protocol
end TruthMines.SetAgreement
