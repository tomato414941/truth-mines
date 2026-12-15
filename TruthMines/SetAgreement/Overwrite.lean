module

public import TruthMines.SetAgreement.Frontier

/-!
# Solo work before a block of writes

A process can follow its solo execution up to a decision or its first
write outside a chosen set of addresses. If other processes next blindly
overwrite that set, the entire solo segment can be inserted just before
the block without affecting the subsequent execution of the other processes.
-/

@[expose] public section

namespace TruthMines.SetAgreement

open Function Finset

variable {P A V S D : Type} [DecidableEq P] [DecidableEq A]

def Intent.outside (J : Finset A) : Intent A V S D → Prop
  | .post a _ _ => a ∉ J
  | .done _ => True

namespace Protocol

variable (M : Protocol P A V S D)

/-- Follow the unique solo path, allowing writes only inside J. -/
inductive Through (J : Finset A) : (A → V) → S → S → Intent A V S D → Prop where
  | stop {m s q} : M.next s = q.instruction → q.outside J → Through J m s s q
  | read {m s t q f} :
      M.next s = .inspect f → Through J m (f m) t q → Through J m s t q
  | write {m s t q a v z} :
      M.next s = .write a v z → a ∈ J →
      Through J (update m a v) z t q → Through J m s t q

/-- Each step is a blind write. The footprint includes each address
written at least once. No distinctness assumption on the writers is needed. -/
inductive Block : State P A V S → List P → Finset A → Prop where
  | nil {c} : Block c [] ∅
  | cons {c i a v s w J} : M.next (c.pc i) = .write a v s →
      Block (M.tick c i) w J → Block c (i :: w) (insert a J)

variable {M} {m : A → V} {s t u : S} {q z : Intent A V S D}
  {c b : State P A V S} {J : Finset A} {w : List P} {i : P}

omit [DecidableEq P] in
theorem Through.at_end (h : M.Through J m s t q) :
    M.next t = q.instruction ∧ q.outside J := by
  induction h with
  | stop e ho => exact ⟨e, ho⟩
  | read _ _ ih => exact ih
  | write _ _ _ ih => exact ih

omit [DecidableEq P] in
theorem Through.unique (h : M.Through J m s t q) (g : M.Through J m s u z) :
    t = u ∧ q = z := by
  induction h generalizing u with
  | @stop _ _ q e ho =>
    cases g with
    | stop f _ => cases q <;> cases z <;> simp_all [Intent.instruction]
    | read f _ => cases q <;> simp_all [Intent.instruction]
    | write f h _ => cases q <;> simp_all [Intent.instruction, Intent.outside]
  | read e _ ih =>
    cases g with
    | stop f _ => cases z <;> simp_all [Intent.instruction]
    | read f h =>
      rw [e] at f
      cases f
      exact ih h
    | write f _ _ => simp [e] at f
  | write e ha _ ih =>
    cases g with
    | stop f _ => cases z <;> simp_all [Intent.instruction, Intent.outside]
    | read f _ => simp [e] at f
    | write f _ h =>
      rw [e] at f
      cases f
      exact ih h

theorem Solo.through (h : M.Solo c i) (J : Finset A) :
    ∃ t q, M.Through J c.mem (c.pc i) t q := by
  obtain ⟨n,d,h⟩ := h
  induction n generalizing c with
  | zero => exact ⟨_, .done d, .stop h trivial⟩
  | succ n ih =>
    rw [List.replicate_succ, run] at h
    cases e : M.next (c.pc i) with
    | decided y => exact ⟨_, .done y, .stop e trivial⟩
    | inspect f =>
      obtain ⟨t,q,ht⟩ := ih h
      simp only [tick, e, update_self] at ht
      exact ⟨t,q,.read e ht⟩
    | write a v w =>
      by_cases ha : a ∈ J
      · obtain ⟨t,q,ht⟩ := ih h
        simp only [tick, e, update_self] at ht
        exact ⟨t,q,.write e ha ht⟩
      · exact ⟨_, .post a v w, .stop e ha⟩

theorem Through.exec (h : M.Through J c.mem (c.pc i) t q) :
    ∃ n b, M.run c (List.replicate n i) = ⟨b, update c.pc i t⟩ ∧
      ∀ a ∉ J, b a = c.mem a := by
  generalize hm : c.mem = m at h
  generalize hs : c.pc i = s at h
  induction h generalizing c with
  | stop e ho => exact ⟨0,c.mem, by simp [run, ← hs], fun _ _ => by rw [hm]⟩
  | read e _ ih =>
    obtain ⟨n,b,hb,he⟩ := ih (c := M.tick c i)
      (by simp [tick, e, hs, hm]) (by simp [tick, e, hs, hm])
    refine ⟨n+1,b,?_,?_⟩
    · rw [List.replicate_succ, run, hb]
      simp [tick, hs, e]
    · simpa only [tick, hs, e] using he
  | @write m s t q a v z e ha _ ih =>
    obtain ⟨n,b,hb,he⟩ := ih (c := M.tick c i)
      (by simp [tick, e, hs, hm]) (by simp [tick, e, hs, hm])
    refine ⟨n+1,b,?_,fun j hj => ?_⟩
    · rw [List.replicate_succ, run, hb]
      simp [tick, hs, e]
    · have hne : j ≠ a := fun e => hj (e.symm ▸ ha)
      simpa [tick, hs, e, hne] using he j hj

/-- A private change commutes with every step not taken by that process. -/
theorem tick_replace (M : Protocol P A V S D) (c : State P A V S) (t : S)
    {i j : P} (hne : j ≠ i) :
    M.tick ⟨c.mem, update c.pc i t⟩ j =
      ⟨(M.tick c j).mem, update (M.tick c j).pc i t⟩ := by
  simp only [tick, update_of_ne hne]
  cases M.next (c.pc j) <;> simp [update_comm hne]

theorem run_replace (M : Protocol P A V S D) (c : State P A V S) (t : S)
    (hi : i ∉ w) :
    M.run ⟨c.mem, update c.pc i t⟩ w =
      ⟨(M.run c w).mem, update (M.run c w).pc i t⟩ := by
  induction w generalizing c with
  | nil => rfl
  | cons j w ih =>
    rw [List.mem_cons, not_or] at hi
    rw [run, tick_replace M _ t (Ne.symm hi.1), ih _ hi.2, run]

theorem run_idle (M : Protocol P A V S D) (c : State P A V S) (hi : i ∉ w) :
    (M.run c w).pc i = c.pc i := by
  induction w generalizing c with
  | nil => rfl
  | cons j w ih =>
    rw [List.mem_cons, not_or] at hi
    rw [run, ih _ hi.2, tick_other hi.1]

/-- Every change to the starting bank within the footprint disappears. -/
theorem Block.erase (h : M.Block c w J) (e : ∀ a ∉ J, m a = c.mem a) :
    M.run ⟨m, c.pc⟩ w = M.run c w := by
  induction h generalizing m with
  | @nil c =>
    have : m = c.mem := funext (fun a => e a (notMem_empty _))
    simp [this]
  | @cons c i a v s w J h _ ih =>
    rw [run, run]
    have he : M.tick ⟨m, c.pc⟩ i = ⟨update m a v, (M.tick c i).pc⟩ := by
      simp [tick,h]
    rw [he]
    apply ih
    intro b hb
    by_cases hba : b = a
    · simp [tick,h,hba]
    · simp [tick,h,hba,e b (by simp [hba,hb])]

/-- The window may cover a larger set than the solo process uses. -/
theorem Block.replay {K : Finset A} {u : List P} (h : M.Block c w K)
    (hs : J ⊆ K) (hi : i ∉ w ++ u) (hp : M.Through J c.mem (c.pc i) t q) :
    ∃ n, M.run c (List.replicate n i ++ w ++ u) =
      let z := M.run c (w ++ u)
      ⟨z.mem, update z.pc i t⟩ := by
  obtain ⟨n,m,he,hm⟩ := hp.exec
  have hw : M.run ⟨m,c.pc⟩ (w ++ u) = M.run c (w ++ u) := by
    rw [run_append, h.erase (fun a ha => hm a (fun e => ha (hs e))), run_append]
  refine ⟨n, ?_⟩
  rw [List.append_assoc, run_append, he]
  exact (M.run_replace ⟨m,c.pc⟩ t hi).trans (by rw [hw])

/-- An idle process can either decide or supply a write to a fresh address
after the rest of the execution. -/
theorem Block.extend {u : List P} (h : M.Block c w J)
    (hi : i ∉ w ++ u) (ho : M.Solo c i) :
    ∃ n t, ∃ (q : Intent A V S D), M.next t = q.instruction ∧ q.outside J ∧
      M.run c (List.replicate n i ++ w ++ u) =
      let z := M.run c (w ++ u)
      ⟨z.mem, update z.pc i t⟩ := by
  obtain ⟨t,q,hp⟩ := ho.through J
  obtain ⟨n,hn⟩ := h.replay (Subset.refl _) hi hp
  exact ⟨n,t,q,hp.at_end.1,hp.at_end.2,hn⟩

end Protocol
end TruthMines.SetAgreement
