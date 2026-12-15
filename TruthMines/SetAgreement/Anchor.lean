module

public import TruthMines.SetAgreement.Connectivity
public import TruthMines.SetAgreement.Route

/-!
# Comparing paths with a common bank

For a test additive on attainable triples, compare two paths by taking
their difference at the same starting decision. If the team has identical
local states and bank after either outside decision, the difference is
constant on each attainable pair of team decisions. Connectedness then
makes it independent of the team's whole continuation.

In particular, a block covering all registers allows this comparison
even if waiting for the two outside decisions produced different banks.
-/

@[expose] public section

namespace TruthMines.SetAgreement.Protocol

open Function Finset

variable {P A V S D Y : Type} [DecidableEq P] [DecidableEq A] [Fintype A]
  [AddGroup Y] (M : Protocol P A V S D)

/-- The test need only be additive on triples seen together in some execution. -/
def Closed (χ : D → D → Y) : Prop :=
  ∀ c, M.Reachable c → ∀ d e g, M.Has c d → M.Has c e → M.Has c g →
    χ d e + χ e g = χ d g

/-- Weight from x to y through the common endpoint d. -/
def via (χ : D → D → Y) (x y d : D) : Y := -χ d x + χ d y

/-- The state of the team and the displayed decision can coexist. -/
def Anchor (T : Finset P) (c : State P A V S) (x : D) : Prop :=
  ∃ b, M.Reachable b ∧ Same T b c ∧ M.Has b x

/-- A decision reachable by the team alone. -/
def Outcome (T : Finset P) (c : State P A V S) (d : D) : Prop :=
  ∃ b, M.From c T b ∧ ∃ i ∈ T, M.next (b.pc i) = .decided d

variable {M} {T Q : Finset P} {c b : State P A V S} {x y d e : D}
  {χ : D → D → Y} {i : P} {m : A → V} {s : S}
  {L : Options P S} {f : P → S} {w : List P}

omit [Fintype A] in
theorem Has.after_run (h : M.Has c x) (w : List P) : M.Has (M.run c w) x := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,decided_run hi _⟩

omit [Fintype A] in
theorem Anchor.extend (h : M.Anchor T c x) (hb : M.From c T b) : M.Anchor T b x := by
  obtain ⟨a,ha,hs,hx⟩ := h
  obtain ⟨w,hw,rfl⟩ := hb
  exact ⟨_,ha.run w,hs.run M hw,hx.after_run w⟩

omit [Fintype A] in
theorem Anchor.test (h : M.Anchor T c x) (t : M.Closed χ)
    (hd : ∃ i ∈ T, M.next (c.pc i) = .decided d)
    (he : ∃ j ∈ T, M.next (c.pc j) = .decided e) :
    χ d e + χ e x = χ d x := by
  obtain ⟨b,hb,hs,hx⟩ := h
  obtain ⟨i,hi,hd⟩ := hd
  obtain ⟨j,hj,he⟩ := he
  exact t _ hb _ _ _ ⟨i,by rw [hs.local_eq _ hi,hd]⟩ ⟨j,by rw [hs.local_eq _ hj,he]⟩ hx

omit [Fintype A] in
theorem Anchor.flat (h : M.Anchor T c x) (g : M.Anchor T c y) (t : M.Closed χ) :
    M.Flat c T (via χ x y) := by
  intro b hb i hi j hj d e hd he
  have H := (h.extend hb).test t ⟨i,hi,hd⟩ ⟨j,hj,he⟩
  have G := (g.extend hb).test t ⟨i,hi,hd⟩ ⟨j,hj,he⟩
  unfold via
  rw [← H,← G,neg_add_rev,add_assoc,neg_add_cancel_left]

omit [Fintype A] in
theorem Outcome.change (h : M.Outcome T c d) (hs : Same T b c) :
    M.Outcome T b d := by
  obtain ⟨_,⟨w,hw,rfl⟩,i,hi,hd⟩ := h
  exact ⟨_,⟨w,hw,rfl⟩,i,hi,by rw [(hs.run M hw).local_eq i hi,hd]⟩

omit [Fintype A] in
theorem Outcome.before (h : M.Outcome T b d) (hb : M.From c T b) :
    M.Outcome T c d := by
  obtain ⟨_,⟨w,hw,rfl⟩,i,hi,hd⟩ := h
  exact ⟨_,hb.extend hw,i,hi,hd⟩

theorem Verdict.outcome (h : M.Verdict c.mem (c.pc i) d) (hi : i ∈ T) :
    M.Outcome T c d := by
  obtain ⟨_,ht⟩ := h
  obtain ⟨n,_,hr,_⟩ := ht.exec
  exact ⟨_,⟨_,Only.solo hi n,hr⟩,i,hi,by simpa [Intent.instruction] using ht.at_end.1⟩

theorem Anchor.verdict (h : M.Anchor T c x) (ho : M.ObstructionFree) (hi : i ∈ T) :
    ∃ d, M.Verdict c.mem (c.pc i) d := by
  obtain ⟨b,hb,hs,_⟩ := h
  rw [← hs.mem,← hs.local_eq _ hi]
  exact (ho _ hb _).verdict

/-- The two anchored decisions can be tested against any team continuation. -/
theorem Anchor.compare (h : M.Anchor T c x) (g : M.Anchor T c y)
    (t : M.Closed χ) (ho : M.ObstructionFree) (hn : Fintype.card A < T.card)
    (hd : M.Outcome T c d) (he : M.Outcome T c e) :
    via χ x y d = via χ x y e := by
  obtain ⟨b,hb,hs,hx⟩ := h
  obtain ⟨a,ha,hu,hy⟩ := g
  have X : M.Anchor T b x := ⟨_,hb,⟨rfl,fun _ _ => rfl⟩,hx⟩
  have Y : M.Anchor T b y := ⟨_,ha,⟨hu.mem.trans hs.mem.symm,
    fun j hj => (hu.local_eq j hj).trans (hs.local_eq j hj).symm⟩,hy⟩
  obtain ⟨_,hv⟩ := (X.flat Y t).constant ho hb hn
  obtain ⟨_,hr,_,hi,hd⟩ := hd.change hs
  obtain ⟨_,hr',_,hj,he⟩ := he.change hs
  exact (hv _ hr _ hi _ hd).trans (hv _ hr' _ hj _ he).symm

/-- A complete cover can be executed after waiting for the outside
verdict. The team still sees the originally planned post-state. -/
theorem Match.anchor (h : M.Match c Q T i m L s) (hc : M.Reachable c) (hx : M.Verdict m s x)
    (hf : ∀ j ∈ T, L j (f j)) (hw : Only T w) (hb : M.Block ⟨m,f⟩ w univ) :
    M.Anchor T (M.run ⟨m,f⟩ w) x := by
  obtain ⟨b,hr,ht,hi⟩ := h.wait hx hf
  have hs : Same T b ⟨b.mem,f⟩ := ⟨rfl,ht⟩
  have hu := hs.run M hw
  rw [hb.erase (fun a ha => False.elim (ha (mem_univ _)))] at hu
  exact ⟨_,(hr.reachable hc).run w,hu,i,decided_run hi w⟩

end TruthMines.SetAgreement.Protocol
