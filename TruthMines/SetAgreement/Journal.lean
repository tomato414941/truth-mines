module

public import TruthMines.SetAgreement.Replay

/-!
# Replay of delayed operations

An entry records a possible private state together with the versions of the
registers when the state became available. If the state is poised to write
to a register whose version has since increased, its continuation is also
available. We can put the write immediately before an overwriting block.

Each block also permits a longer solo segment at one process. Its owner
can be selected later. We index the entries by assignments of processes to
block numbers. Fixing an owner specializes the whole family, including
later entries that depend on the older choice.

The invariant is simultaneous reachability at the exact displayed bank for
*every* assignment. Independent choices of private states in this statement
all use the same assignment.
-/

@[expose] public section

namespace TruthMines.SetAgreement.Protocol

open Finset Function

variable {P A V S D : Type}

structure Journal (P A V S : Type) where
  bank : A → V
  version : A → ℕ
  entry : (ℕ → P) → P → S → (A → ℕ) → Prop

namespace Journal

variable (M : Protocol P A V S D) (F : Journal P A V S)

/-- Besides the recorded state itself one can use the continuation of an
already overwritten write. -/
def choices (g : ℕ → P) : Options P S :=
  fun i u => ∃ s τ, F.entry g i s τ ∧
    (s = u ∨ ∃ a v, M.next s = .write a v u ∧ τ a < F.version a)

def initial (x : P → D) : Journal P A V S :=
  ⟨M.initial, fun _ => 0, fun _ i s τ => s = M.start i (x i) ∧ τ = fun _ => 0⟩

def observe : Journal P A V S :=
  ⟨F.bank, F.version, fun g i t τ => F.entry g i t τ ∨
    (τ = F.version ∧ ∃ s q, F.choices M g i s ∧ M.Prepare F.bank s t q)⟩

def assign (n : ℕ) (p : P) : Journal P A V S :=
  ⟨F.bank, F.version, fun g => F.entry (update g n p)⟩

variable [DecidableEq P] [DecidableEq A]

/-- At the writers replace all entries by their actual continuations.
At the remaining processes keep the entries and admit a solo segment
before the block at the designated process. -/
def flush (f : P → S) (w : List P) (J : Finset A) (n : ℕ) (σ : A → ℕ) :
    Journal P A V S :=
  let c := M.run ⟨F.bank,f⟩ w
  ⟨c.mem, σ, fun g i t τ =>
    if i ∈ w then c.pc i = t ∧ τ = σ
    else F.entry g i t τ ∨
      (i = g n ∧ τ = F.version ∧ ∃ s K q,
        F.choices M g i s ∧ K ⊆ J ∧ M.Through K F.bank s t q)⟩

/-- Block numbers can be used to address individual replay windows.
A number can also be reused to give several blocks the same owner. -/
inductive History (x : P → D) : Journal P A V S → Prop where
  | start : History x (initial M x)
  | read {F : Journal P A V S} : History x F → History x (F.observe M)
  | reserve {F : Journal P A V S} (n : ℕ) (p : P) : History x F → History x (F.assign n p)
  | write {F : Journal P A V S} {f w J} (n : ℕ) (σ : A → ℕ) : History x F →
      M.Block ⟨F.bank,f⟩ w J →
      (∀ i ∈ w, ∀ g, F.choices M g i (f i)) →
      (∀ a ∈ J, F.version a < σ a) → (∀ a ∉ J, σ a = F.version a) →
      History x (F.flush M f w J n σ)

variable {M F} {x : P → D} {g : ℕ → P} {i : P} {s t : S} {τ : A → ℕ}
  {a : A} {v : V} {f : P → S} {w : List P} {J : Finset A} {n : ℕ} {σ : A → ℕ}

omit [DecidableEq P] [DecidableEq A] in
theorem ready (h : F.entry g i s τ) : F.choices M g i s :=
  ⟨_,_,h,.inl rfl⟩

omit [DecidableEq P] [DecidableEq A] in
theorem delayed (h : F.entry g i s τ) (he : M.next s = .write a v t)
    {z : ℕ} (ht : τ a < z) (hz : z ≤ F.version a) :
    F.choices M g i t :=
  ⟨_,_,h,.inr ⟨_,_,he,ht.trans_le hz⟩⟩

private theorem initial_possible (M : Protocol P A V S D) (x : P → D) (g : ℕ → P) :
    M.Possible x M.initial ∅ ((initial M x).choices M g) := by
  apply (Possible.start M x).mono
  rintro i t ⟨s,τ,⟨hs,rfl⟩,rfl | ⟨a,v,_,ha⟩⟩
  · exact hs
  · exact False.elim ((lt_irrefl 0) ha)

omit [DecidableEq P] [DecidableEq A] in
private theorem observe_choices (h : (F.observe M).choices M g i t) :
    M.observe F.bank (F.choices M g) i t := by
  obtain ⟨s,τ,he,hh⟩ := h
  rcases he with he | ⟨rfl,u,q,hu,hp⟩
  · exact .inl ⟨_,_,he,hh⟩
  rcases hh with rfl | ⟨a,_,_,ha⟩
  · exact .inr ⟨u,q,hu,hp⟩
  · exact False.elim ((lt_irrefl _) ha)

private theorem flush_choices (hv : ∀ a ∉ J, σ a = F.version a)
    (h : (F.flush M f w J n σ).choices M g i t) :
    M.after ⟨F.bank,f⟩ w (M.hide J (M.advance F.bank J (g n) (F.choices M g))) i t := by
  obtain ⟨s,τ,he,hh⟩ := h
  simp only [flush] at he hh
  unfold after
  split
  · rename_i hi
    obtain ⟨hs,rfl⟩ := ite_eq_left hi ▸ he
    rcases hh with rfl | ⟨a,_,_,ha⟩
    · exact hs
    · exact False.elim ((lt_irrefl _) ha)
  rename_i hi
  rw [ite_eq_right hi] at he
  have ha : M.advance F.bank J (g n) (F.choices M g) i s := by
    rcases he with he | ⟨hi,_,hs⟩
    · exact .inl (ready he)
    · exact .inr ⟨hi,hs⟩
  rcases hh with rfl | ⟨a,v,hw,ht⟩
  · exact .inl ha
  by_cases hj : a ∈ J
  · exact .inr ⟨_,_,_,ha,hw,hj⟩
  rw [hv a hj] at ht
  rcases he with he | ⟨_,rfl,_⟩
  · exact .inl (.inl ⟨_,_,he,.inr ⟨_,_,hw,ht⟩⟩)
  · exact False.elim ((lt_irrefl _) ht)

theorem History.possible [Fintype P] (h : History M x F) (g : ℕ → P) :
    M.Possible x F.bank ∅ (F.choices M g) := by
  induction h generalizing g with
  | start => exact initial_possible M x g
  | read _ ih => exact (ih g).observe.mono fun _ _ => observe_choices
  | reserve n p _ ih => exact ih (update g n p)
  | write n σ _ hb hw _ hv ih =>
    exact ((ih g).block hb (fun i hi => hw i hi g) (g n)).mono fun _ _ =>
      flush_choices hv

/-- No branch of the invariant is vacuous. Each process has at least one
entry that survives any future allocation of the unassigned windows. -/
theorem History.inhabited (h : History M x F) (i : P) :
    ∃ t τ, ∀ g, F.entry g i t τ := by
  induction h with
  | start => exact ⟨_,_,fun _ => ⟨rfl,rfl⟩⟩
  | read _ ih =>
    obtain ⟨t,τ,ht⟩ := ih
    exact ⟨_,_,fun g => .inl (ht g)⟩
  | reserve n p _ ih =>
    obtain ⟨t,τ,ht⟩ := ih
    exact ⟨_,_,fun g => ht (update g n p)⟩
  | @write F f w J n σ _ _ _ _ _ ih =>
    by_cases hi : i ∈ w
    · exact ⟨(M.run ⟨F.bank,f⟩ w).pc i,σ,fun _ => by simp [flush,hi]⟩
    obtain ⟨t,τ,ht⟩ := ih
    exact ⟨t,τ,fun g => by simp [flush,hi,ht g]⟩

theorem History.solo [Fintype P] (h : History M x F) (ho : M.ObstructionFree)
    (hi : F.choices M g i s) (K : Finset A) : ∃ t q, M.Through K F.bank s t q := by
  choose f τ hf using h.inhabited
  let c : State P A V S := ⟨F.bank,update f i s⟩
  have hc : ∀ j, F.choices M g j (c.pc j) := by
    intro j
    by_cases e : j = i
    · simpa [c,e]
    · simpa [c,e] using ready (M := M) (hf j g)
  obtain ⟨w,hw⟩ := (h.possible g).exact_run hc
  simpa [c] using (ho c ⟨x,w,hw⟩ i).through K

/-- All the specified decisions have one witness, including decisions
whose local states were prepared at different earlier blocks. -/
theorem History.decisions [Fintype P] (h : History M x F) (g : ℕ → P) (O : Finset D)
    (p : D → P) (hp : Set.InjOn p O)
    (hO : ∀ d ∈ O, ∃ t, F.choices M g (p d) t ∧ M.next t = .decided d) :
    ∃ w, (M.run (M.init x) w).mem = F.bank ∧ ∀ d ∈ O, M.Has (M.run (M.init x) w) d := by
  classical
  have select (i : P) : ∃ s, F.choices M g i s ∧
      ∀ d ∈ O, p d = i → M.next s = .decided d := by
    by_cases he : ∃ d ∈ O, p d = i
    · obtain ⟨d,hd,rfl⟩ := he
      obtain ⟨t,ht,ht'⟩ := hO d hd
      exact ⟨t,ht,fun e he h => by rw [hp he hd h,ht']⟩
    obtain ⟨t,τ,ht⟩ := h.inhabited i
    exact ⟨t,ready (ht g),fun e he' h => False.elim (he ⟨e,he',h⟩)⟩
  choose f hf hf' using select
  obtain ⟨w,hw⟩ := (h.possible g).exact_run hf
  exact ⟨w,by rw [hw],fun d hd => ⟨p d,by rw [hw]; exact hf' (p d) d hd rfl⟩⟩

/-- Process i announces the write prepared at s, with proposed version z.
When a version at least as large is already present, the bank and the
journal need no change. -/
def post (M : Protocol P A V S D) (F : Journal P A V S) (i : P) (s : S)
    (a : A) (z n : ℕ) : Journal P A V S :=
  if F.version a < z then
    F.flush M (fun _ => s) [i] {a} n (update F.version a z)
  else F

theorem History.post (h : History M x F) (n : ℕ) {z : ℕ}
    (hs : ∀ g, F.entry g i s τ) (he : M.next s = .write a v t) (ht : τ a < z) :
    History M x (F.post M i s a z n) ∧
    (F.post M i s a z n).bank = (if F.version a < z then update F.bank a v else F.bank) ∧
    (F.post M i s a z n).version = update F.version a (max (F.version a) z) ∧
    (∀ g, (F.post M i s a z n).choices M g i t) ∧
    (∀ g j u π, j ≠ i → F.entry g j u π → (F.post M i s a z n).entry g j u π) := by
  unfold Journal.post
  split
  · rename_i hz
    refine ⟨.write n _ h ?_ ?_ ?_ ?_,?_,?_,?_,?_⟩
    · exact .cons he .nil
    · intro j hj g
      have : j = i := by simpa using hj
      exact this.symm ▸ ready (hs g)
    · simpa using hz
    · intro b hb
      exact update_of_ne (show b ≠ a by simpa using hb) _ _
    · simp [flush,run,tick,he]
    · simp [flush,max_eq_right hz.le]
    · intro g
      refine ready (τ := update F.version a z) ?_
      simp [flush,run,tick,he]
    · intro g j u π hj h'
      simp [flush,hj,h']
  · rename_i hz
    exact ⟨h,rfl,by rw [max_eq_left (le_of_not_gt hz), update_eq_self],
      fun g => delayed (hs g) he ht (le_of_not_gt hz), fun _ _ _ _ _ e => e⟩

/-- A conditional entry. The window need not have an owner yet. -/
def Window (F : Journal P A V S) (n : ℕ) (i : P) (t : S) (τ : A → ℕ) : Prop :=
  ∀ g, g n = i → F.entry g i t τ

/-- At each block, any process outside its list of writers can obtain a
conditional stop at a decision or a new address, using any known subset
of the block's addresses. The actual choice of process can come later. -/
theorem History.open_window [Fintype P] (h : History M x F)
    (ho : M.ObstructionFree) (n : ℕ) (σ : A → ℕ) (f : P → S)
    (hi : i ∉ w) {K : Finset A} (hk : K ⊆ J) (hs : ∀ g, F.choices M g i s) :
    ∃ t q, M.Through K F.bank s t q ∧
      (F.flush M f w J n σ).Window n i t F.version := by
  obtain ⟨t,q,hq⟩ := h.solo ho (hs (fun _ => i)) K
  refine ⟨t,q,hq,fun g hg => ?_⟩
  simp only [flush,ite_eq_right hi]
  exact .inr ⟨hg.symm,trivial,_,_,_,hs g,hk,hq⟩

omit [DecidableEq P] [DecidableEq A] in
theorem Window.observe (h : F.Window n i s τ) (M : Protocol P A V S D) :
    (F.observe M).Window n i s τ :=
  fun g hg => .inl (h g hg)

omit [DecidableEq P] [DecidableEq A] in
theorem Window.assign (h : F.Window n i s τ) (p : P) {m : ℕ} (hm : n ≠ m) :
    (F.assign m p).Window n i s τ :=
  fun g hg => h (update g m p) (by rwa [update_of_ne hm])

theorem Window.flush (h : F.Window n i s τ) (hi : i ∉ w)
    (M : Protocol P A V S D) (f : P → S) (J : Finset A) (m : ℕ) (σ : A → ℕ) :
    (F.flush M f w J m σ).Window n i s τ := by
  intro g hg
  simp only [Journal.flush,ite_eq_right hi]
  exact .inl (h g hg)

omit [DecidableEq P] [DecidableEq A] in
theorem Window.use (h : F.Window n i s τ) (g : ℕ → P) :
    (F.assign n i).entry g i s τ :=
  h (update g n i) (update_self ..)

end Journal

end TruthMines.SetAgreement.Protocol
