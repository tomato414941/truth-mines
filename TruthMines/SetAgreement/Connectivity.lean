module

public import TruthMines.SetAgreement.Valency

/-!
# Connectedness above the register threshold

Once there are more processes than registers, every coloring constant on
each attainable set of decisions is constant across all those sets.
This holds starting at every reachable state, even for an arbitrary
restriction of the participating processes above the threshold.

The proof compares two solo decisions by reserving all but one process
for a group strategy. It then uses the solo decision of the process that
takes a step to compare the two ends of that step.
-/

@[expose] public section

namespace TruthMines.SetAgreement.Protocol

open Function Finset

variable {P A V S D Y : Type} [DecidableEq P] [DecidableEq A] [Fintype A]
  {M : Protocol P A V S D} {Q T : Finset P} {i j : P} {c b : State P A V S}
  {χ : D → Y} {d e : D}

omit [Fintype A] in
theorem From.refl (M : Protocol P A V S D) (c : State P A V S) (Q : Finset P) :
    M.From c Q c := ⟨[],by simp [Only],rfl⟩

omit [Fintype A] in
theorem From.matching (h : M.From c Q b) (hs : T ⊆ Q) (hi : i ∈ Q) (he : i ∉ T) :
    M.Match c Q T i b.mem (fun j t => t = b.pc j) (b.pc i) :=
  ⟨hs,hi,he,⟨b.pc,fun _ _ => rfl⟩,
    fun _ hf => ⟨b,h,⟨rfl,fun _ hp => (hf _ hp).symm⟩,rfl⟩⟩

theorem Verdict.plan (h : M.Verdict b.mem (b.pc j) d) (ho : M.ObstructionFree)
    (hj : j ∈ T) (hk : Fintype.card A ≤ T.card) :
    M.Plan T b.mem (fun p t => t = b.pc p) d := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨n,m',hr,_⟩ := ht.exec
  refine Plan.prescribe ho hk (f := b.pc) (fun _ _ => rfl) (Only.solo hj n) hj ?_
  rw [hr]
  simpa [Intent.instruction] using ht.at_end.1

theorem Flat.solo (h : M.Flat c Q χ) (ho : M.ObstructionFree) (hc : M.Reachable c)
    (hn : Fintype.card A < Q.card) (hb : M.From c Q b) (hi : i ∈ Q) (hj : j ∈ Q)
    (hd : M.Verdict b.mem (b.pc i) d) (he : M.Verdict b.mem (b.pc j) e) :
    χ d = χ e := by
  by_cases eq : j = i
  · subst j
    rw [hd.unique he]
  have hk : Fintype.card A ≤ (Q.erase i).card := by
    rw [card_erase_of_mem hi]
    omega
  have plan := he.plan ho (mem_erase.mpr ⟨eq,hj⟩) hk
  exact (plan.color ho hc h (hb.matching (erase_subset ..) hi (notMem_erase _ _)) hd).symm

/-- A solo run after the process's own step determines its original verdict. -/
theorem Verdict.prepend (h : M.Verdict (M.tick b i).mem ((M.tick b i).pc i) d) :
    M.Verdict b.mem (b.pc i) d := by
  cases hq : M.next (b.pc i) with
  | decided y => simpa [tick,hq] using h
  | inspect z =>
    obtain ⟨t,ht⟩ := h
    exact ⟨t,.read hq (by simpa [tick,hq] using ht)⟩
  | write a v u =>
    obtain ⟨t,ht⟩ := h
    exact ⟨t,.write hq (mem_univ _) (by simpa [tick,hq] using ht)⟩

theorem Flat.along (h : M.Flat c Q χ) (ho : M.ObstructionFree) (hc : M.Reachable c)
    (hn : Fintype.card A < Q.card)
    (hi : i ∈ Q) (hd : M.Verdict c.mem (c.pc i) d) (hb : M.From c Q b)
    (hj : j ∈ Q) (he : M.Verdict b.mem (b.pc j) e) : χ d = χ e := by
  obtain ⟨w,hw,rfl⟩ := hb
  induction w using List.reverseRecOn generalizing e j with
  | nil => exact h.solo ho hc hn (From.refl ..) hi hj hd he
  | append_singleton w p ih =>
    have hp := hw p (by simp)
    have hw' : Only Q w := fun a ha => hw a (by simp [ha])
    have hr : M.From c Q (M.run c w) := ⟨w,hw',rfl⟩
    obtain ⟨y,hy⟩ := (ho _ ((hc.run w).tick p) p).verdict
    rw [run_append] at he
    exact (ih hp hw' hy.prepend).trans (h.solo ho hc hn (hr.step hp) hp hj hy he)

/-- The decision complex for Q is connected. Equivalently, no map to a
discrete set separates two attainable decisions while respecting every
jointly attainable pair. -/
theorem Flat.constant (h : M.Flat c Q χ) (ho : M.ObstructionFree) (hc : M.Reachable c)
    (hn : Fintype.card A < Q.card) :
    ∃ y, ∀ b, M.From c Q b → ∀ i ∈ Q, ∀ d, M.next (b.pc i) = .decided d → χ d = y := by
  obtain ⟨i,hi⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hn)
  obtain ⟨d,hd⟩ := (ho c hc i).verdict
  exact ⟨χ d,fun b hb j hj e he =>
    (h.along ho hc hn hi hd hb hj (Verdict.decided he _)).symm⟩

end TruthMines.SetAgreement.Protocol
