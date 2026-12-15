module

public import TruthMines.SetAgreement.Transport

/-!
# Paths from strategies

Assign a weight to each oriented edge between decisions. One strategy
gives a single function on outside local states. Its value at any
compatible state is the integral of a walk to the outside solo decision.
Every edge of that walk has a witness execution from the specified
starting configuration with just the allowed participants.
-/

@[expose] public section

namespace TruthMines.SetAgreement.Protocol

open Function Finset

variable {P A V S D Y : Type} [DecidableEq P] [DecidableEq A] [Fintype A]
  [AddGroup Y] (M : Protocol P A V S D) (χ : D → D → Y)

/-- Paths in the graph of jointly attainable decisions. -/
inductive Walk (c : State P A V S) (Q : Finset P) : D → D → Y → Prop where
  | edge {b i j d e} : M.From c Q b → i ∈ Q → j ∈ Q →
      M.next (b.pc i) = .decided d → M.next (b.pc j) = .decided e →
      Walk c Q d e (χ d e)
  | reverse {d e x} : Walk c Q d e x → Walk c Q e d (-x)
  | join {d e g x y} : Walk c Q d e x → Walk c Q e g y → Walk c Q d g (x + y)

/-- The path for a fixed decision uses a single edge. -/
noncomputable def direct (m : A → V) (d : D) (s : S) : Y := by
  classical
  exact if h : ∃ e, M.Verdict m s e then χ d h.choose else 0

/-- A strategy equipped with a weight function on outside states.
All branches use the same test on the decision graph. -/
inductive Route (T : Finset P) : (A → V) → Options P S → D → (S → Y) → Prop where
  | impossible {m L d F} : ¬ M.Room T m L → Route T m L d F
  | done {m L d i s} : i ∈ T → L i s → M.next s = .decided d →
      Route T m L d (M.direct χ m d)
  | inspect {m L d i s h F} : i ∈ T → L i s → M.next s = .inspect h →
      Route T m (update L i (fun t => t = h m)) d F → Route T m L d F
  | full {m L f w i u d} :
      (∀ j ∈ T, L j (f j)) → Only T w → M.Block ⟨m,f⟩ w univ →
      Only T u → i ∈ T → M.next ((M.run ⟨m,f⟩ (w ++ u)).pc i) = .decided d →
      Route T m L d (M.direct χ m d)
  | send {m L f w J p} (z : (A → V) → D) (F : (A → V) → S → Y) :
      p ∈ T → (∀ j ∈ T, L j (f j)) → Only T w → M.Block ⟨m,f⟩ w J →
      (∀ b, M.Room T b L →
        Route T (M.run ⟨b,f⟩ w).mem (M.resume b f w J p L) (z b) (F b)) →
      Route T m L (z m) (M.transport J F m)

variable {M χ} {c : State P A V S} {Q T : Finset P} {d e g : D} {m : A → V}
  {i j : P} {s : S} {L : Options P S} {f : P → S} {J : Finset A} {w : List P}
  {G : S → Y}

omit [DecidableEq P] in
theorem Verdict.direct (he : M.Verdict m s e) (χ : D → D → Y) (d : D) :
    M.direct χ m d s = χ d e := by
  unfold Protocol.direct
  have H : ∃ e, M.Verdict m s e := ⟨_,he⟩
  rw [dite_eq_left H,H.choose_spec.unique he]

theorem Plan.route (plan : M.Plan T m L d) (χ : D → D → Y) :
    ∃ G, M.Route χ T m L d G := by
  induction plan with
  | impossible h => exact ⟨fun _ => 0,.impossible h⟩
  | done hj ht hd => exact ⟨_,.done hj ht hd⟩
  | inspect hj ht hz _ ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,.inspect hj ht hz h⟩
  | full hf hw hb hu hj hd => exact ⟨_,.full hf hw hb hu hj hd⟩
  | @send m L f w J p z hj hf hw hb _ ih =>
    classical
    have H (b : A → V) : ∃ F, M.Room T b L →
        M.Route χ T (M.run ⟨b,f⟩ w).mem (M.resume b f w J p L) (z b) F := by
      by_cases h : M.Room T b L
      · obtain ⟨F,hF⟩ := ih b h
        exact ⟨F,fun _ => hF⟩
      exact ⟨fun _ => 0,fun e => False.elim (h e)⟩
    choose F hF using H
    exact ⟨_,.send z F hj hf hw hb hF⟩

private theorem walk_transport (ho : M.ObstructionFree) (hc : M.Reachable c) (hj : j ∈ T)
    (hf : ∀ k ∈ T, L k (f k)) (hw : Only T w) (hb : M.Block ⟨m,f⟩ w J)
    (z : (A → V) → D) (F : (A → V) → S → Y)
    (sub : ∀ b s, M.Match c Q T i b L s → ∀ t,
      (t = s ∨ ∃ a v, M.next s = .write a v t ∧ a ∈ J) →
      ∀ e, M.Verdict (M.run ⟨b,f⟩ w).mem t e → M.Walk χ c Q (z b) e (F b t))
    (h : M.Match c Q T i m L s) (he : M.Verdict m s e) :
    M.Walk χ c Q (z m) e (M.transport J F m s) := by
  obtain ⟨t,ht⟩ := he
  generalize eq : Intent.done e = q at ht
  induction ht with
  | stop he _ =>
    cases eq
    have hd : M.next _ = .decided _ := he
    rw [transport_done hd]
    exact sub _ _ h _ (.inl rfl) _ (.decided hd _)
  | read he _ ih =>
    obtain ⟨_,hd⟩ := (h.read he).verdict ho hc
    rw [transport_read he hd]
    exact ih hb (h.read he) eq
  | @write b s t q a v u he _ _ ih =>
    have hb' : M.Block ⟨update b a v,f⟩ w J := hb.change (fun _ _ => rfl)
    have h' := h.write he
    obtain ⟨_,hd⟩ := h'.verdict ho hc
    rw [transport_write he hd,sub_eq_add_neg]
    have last := ih hb' h' eq
    obtain ⟨x,hx⟩ := (h'.send hj hf hw hb' (.inl rfl)).verdict ho hc
    have right := sub _ _ h' _ (.inl rfl) _ hx
    refine .join (.join ?_ right.reverse) last
    by_cases ha : a ∈ J
    · have hbm (p : A) (hp : p ∉ J) : update b a v p = b p :=
        update_of_ne (show p ≠ a from fun e => hp (e.symm ▸ ha)) _ _
      rw [hb.erase hbm] at hx
      rw [ite_eq_left ha]
      exact sub _ _ h _ (.inr ⟨a,v,he,ha⟩) _ hx
    · rw [hb.commute ha v] at hx
      obtain ⟨y,hy⟩ := hx
      rw [ite_eq_right ha]
      exact sub _ _ h _ (.inl rfl) _ ⟨y,.write he (mem_univ _) hy⟩

theorem Route.walk (ho : M.ObstructionFree) (hc : M.Reachable c)
    (r : M.Route χ T m L d G) (h : M.Match c Q T i m L s) (he : M.Verdict m s e) :
    M.Walk χ c Q d e (G s) := by
  induction r generalizing e s with
  | impossible hn => exact False.elim (hn (h.room hc))
  | @done m L d j t hj ht hd =>
    obtain ⟨f,hf⟩ := h.seed
    have hg (p : P) (hp : p ∈ T) : L p (update f j t p) := by
      by_cases ep : p = j
      · simp [ep,ht]
      · simpa [ep] using hf p hp
    obtain ⟨b,hb,hs,hi⟩ := h.wait he hg
    rw [he.direct]
    refine .edge hb (h.group hj) h.direct ?_ hi
    rw [hs _ hj,update_self,hd]
  | inspect hj ht hz _ ih => exact ih (h.inspect hj ht hz) he
  | @full m L f w j u d hf hw hb hu hj hd =>
    obtain ⟨b,hr,ht,hi⟩ := h.wait he hf
    have hs : Same T b ⟨b.mem,f⟩ := ⟨rfl,ht⟩
    have hn := (hs.run M (hw.append hu)).local_eq j hj
    rw [run_append,run_append,hb.erase (fun a ha => False.elim (ha (mem_univ _)))] at hn
    rw [he.direct]
    refine .edge (hr.extend ((hw.append hu).weaken h.group)) (h.group hj) h.direct ?_
      (decided_run hi _)
    rw [run_append,hn,← run_append,hd]
  | send z F hj hf hw hb _ ih =>
    refine walk_transport ho hc hj hf hw hb z F (fun b s h t ht e he => ?_) h he
    have hb' : M.Block ⟨b,_⟩ _ _ := hb.change (fun _ _ => rfl)
    exact ih b (h.room hc) (h.send hj hf hw hb' ht) he

end TruthMines.SetAgreement.Protocol
