module

public import TruthMines.SetAgreement.Protocol

/-!
# Stopping at the next write

Run a single process until it is poised to perform a blind write or has
already decided. Obstruction freedom guarantees that the intervening
read-only computation is finite in every reachable state. Its result
depends only on the process's own state and the current bank. In
particular, the process can be left poised while the bank is changed.
-/

@[expose] public section

namespace TruthMines.SetAgreement

variable {P A V S D : Type}

/-- What is fixed at the end of the read-only segment. -/
inductive Intent (A V S D : Type) where
  | post (address : A) (value : V) (resume : S)
  | done (value : D)

def Intent.instruction : Intent A V S D → Instruction A V S D
  | .post a v s => .write a v s
  | .done d => .decided d

namespace Protocol

variable (M : Protocol P A V S D)

/-- The local state t includes the fixed intent q. -/
inductive Prepare (m : A → V) : S → S → Intent A V S D → Prop where
  | ready {s q} : M.next s = q.instruction → Prepare m s s q
  | read {s t q f} : M.next s = .inspect f → Prepare m (f m) t q → Prepare m s t q

variable {M} {m : A → V} {s t u : S} {q z : Intent A V S D}

theorem Prepare.at_end (h : M.Prepare m s t q) : M.next t = q.instruction := by
  induction h with
  | ready e => exact e
  | read _ _ ih => exact ih

theorem Prepare.unique (h : M.Prepare m s t q) (g : M.Prepare m s u z) : t = u ∧ q = z := by
  induction h with
  | @ready s q e =>
    cases g with
    | ready f => cases q <;> cases z <;> simp_all [Intent.instruction]
    | read f _ => cases q <;> simp_all [Intent.instruction]
  | read e _ ih =>
    cases g with
    | ready f => cases z <;> simp_all [Intent.instruction]
    | read f h =>
      rw [e] at f
      cases f
      exact ih h

variable [DecidableEq P] [DecidableEq A] {c : State P A V S} {i : P}

theorem Solo.prepare (h : M.Solo c i) : ∃ t q, M.Prepare c.mem (c.pc i) t q := by
  obtain ⟨n, d, h⟩ := h
  induction n generalizing c with
  | zero =>
    exact ⟨_, .done d, .ready h⟩
  | succ n ih =>
    rw [List.replicate_succ, run] at h
    cases e : M.next (c.pc i) with
    | write a v w => exact ⟨_, .post a v w, .ready e⟩
    | decided y => exact ⟨_, .done y, .ready e⟩
    | inspect f =>
      obtain ⟨t, q, ht⟩ := ih h
      simp only [tick, e, Function.update_self] at ht
      exact ⟨t, q, .read e ht⟩

/-- Only the chosen process moves, and the bank stays fixed. -/
theorem Prepare.exec (h : M.Prepare c.mem (c.pc i) t q) :
    ∃ n, M.run c (List.replicate n i) =
      ⟨c.mem, Function.update c.pc i t⟩ := by
  generalize hmem : c.mem = b at h
  generalize hpc : c.pc i = a at h
  induction h generalizing c with
  | ready e =>
    exact ⟨0, by simp [run, ← hpc, ← hmem]⟩
  | read e _ ih =>
    obtain ⟨n, hn⟩ := ih (c := M.tick c i)
      (by simp [tick, hpc, e, hmem]) (by simp [tick, hpc, e, hmem])
    refine ⟨n + 1, ?_⟩
    rw [List.replicate_succ, run, hn]
    simp [tick, hpc, e]

end Protocol

end TruthMines.SetAgreement
