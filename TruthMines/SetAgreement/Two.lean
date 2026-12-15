module

public import TruthMines.SetAgreement.Reset

/-!
# The two-register case of 2-set agreement

Choose a first address x with at least two writers. Set aside two of
them, a and c, including any exceptional process that can finish by
writing only x. Two other processes b and d can get to their first
writes to y, the other address.

The cover by a and b is common to two teams. In the first team c can
replace a, while in the second d can replace b. A hidden outside
decision would therefore force the two disjoint pairs c,b and a,d
to have a common proposal. The order of b and d matters. If d cannot
reset x before its hidden run, choose b to be an immediate writer of y.
-/

@[expose] public section

namespace TruthMines.SetAgreement.Protocol

open Finset Function

variable {P A V S : Type} [DecidableEq P] [DecidableEq A] [Fintype A]
  {M : Protocol P A V S P} {g f : P → S} {i a b c d : P}
  {x y : A} {k : ℕ}

namespace Opening

/-- A decision without any write would leave a consensus problem for
all other processes at the initial bank. -/
theorem first [Fintype P] (h : M.Opening g) (hs : M.Safe 2) (ho : M.ObstructionFree)
    (hp : 3 ≤ Fintype.card P) (hn : Fintype.card A + 1 < Fintype.card P)
    (i : P) : ∃ x, M.Poised (g i) x := by
  obtain ⟨t,ht⟩ := h i
  cases t with
  | post x v t => exact ⟨x,v,t,ht.at_end⟩
  | done z =>
    have hd : M.next (g i) = .decided i := by
      have he := (h.own hs ho i).unique (Verdict.decided (d := z) ht.at_end _)
      subst z
      exact ht.at_end
    let T := (univ : Finset P).erase i
    have hc : T.card = Fintype.card P - 1 := by simp [T]
    have hr : M.Residue T {i} (M.init id) := by
      refine ⟨⟨_,From.refl ..,⟨rfl,fun _ _ => rfl⟩⟩,?_,disjoint_singleton_right.mpr
        (notMem_erase i _)⟩
      have hb := h.run {i}
      refine ⟨_,hb.reachable M.init_reachable,⟨rfl,fun j hj => ?_⟩,fun p he => ?_⟩
      · simp [init,(mem_erase.mp hj).1]
      · exact ⟨i,by simp [hd,mem_singleton.mp he]⟩
    obtain ⟨p,hp',q,hq,hne⟩ := one_lt_card.mp (show 1 < T.card by omega)
    have own (j : P) (hj : j ∈ T) : M.Outcome T (M.init id) j := by
      obtain ⟨e,he⟩ := (ho _ M.init_reachable j).verdict
      have hv := mem_singleton.mp ((From.refl M (M.init id) {j}).source hs
        (he.outcome (mem_singleton_self _)))
      exact hv ▸ he.outcome hj
    exact False.elim (hne (hr.one (by simpa) ho (by omega) (own _ hp') (own _ hq)))

private def Short (M : Protocol P A V S P) (g : P → S) (x : A) (i : P) : Prop :=
  ∃ t, M.Reset {x} (g i) t ∧ M.next t = .decided i

/-- Once two starting writers are set aside, all others must have an
exit if one of the two can finish without ever leaving x. -/
private theorem short (h : M.Opening g) (hs : M.Safe 2) (ho : M.ObstructionFree)
    (hc : M.Poised (g c) x) (hac : a ≠ c)
    (hh : Short M g x a) (hi : i ∉ ({a,c} : Finset P)) : ¬Short M g x i := by
  intro hh'
  simp only [mem_insert,mem_singleton,not_or] at hi
  have hn : c ∉ ({a,i} : Finset P) := by simp [hac.symm,(Ne.symm hi.2)]
  have he := h.count hs (T := {a,i}) (J := {x}) (fun j hj => by
    rcases mem_insert.mp hj with rfl | hj
    · exact hh
    rw [mem_singleton.mp hj]
    exact hh') hn (h.stable hs ho hc)
  rw [card_pair (Ne.symm hi.1)] at he
  omega

private theorem reserve (h : M.Opening g) (hs : M.Safe 2) (ho : M.ObstructionFree)
    (hm : ∃ a c, a ≠ c ∧ M.Poised (g a) x ∧ M.Poised (g c) x) :
    ∃ a c, a ≠ c ∧ M.Poised (g a) x ∧ M.Poised (g c) x ∧
      ∀ i ∉ ({a,c} : Finset P), M.Poised (g i) x → ¬Short M g x i := by
  obtain ⟨p,q,hpq,hp,hq⟩ := hm
  by_cases e : ∃ a, M.Poised (g a) x ∧ Short M g x a
  · obtain ⟨a,ha,hh⟩ := e
    by_cases hne : a = p
    · subst a
      exact ⟨p,q,hpq,hp,hq,fun i hi _ => h.short hs ho hq hpq hh hi⟩
    exact ⟨a,p,hne,ha,hp,fun i hi _ => h.short hs ho hp hne hh hi⟩
  exact ⟨p,q,hpq,hp,hq,fun i _ hi hh => e ⟨i,hi,hh⟩⟩

private theorem escape (h : M.Opening g) (hs : M.Safe k) (ho : M.ObstructionFree)
    (hxy : ∀ u, u = x ∨ u = y)
    (hw : M.Poised (g i) x ∨ M.Poised (g i) y)
    (hn : M.Poised (g i) x → ¬Short M g x i) :
    ∃ t, M.Poised t y ∧ M.Reset {x} (g i) t ∧ (M.Poised (g i) x ∨ t = g i) := by
  rcases hw with hw|hw
  · have hb := h.run {i}
    obtain ⟨t,q,hq⟩ := (ho _ (hb.reachable M.init_reachable) i).through {x}
    simp only [mem_singleton_self,ite_true] at hq
    cases q with
    | done d =>
      have hd := hq.done_verdict
      have he := hd.unique (h.own hs ho i)
      exact False.elim (hn hw ⟨t,hw.reset hq,by rw [← he]; exact hq.at_end.1⟩)
    | post a v s =>
      have ha : a ∉ ({x} : Finset A) := hq.at_end.2
      have he := (hxy a).resolve_left (by simpa using ha)
      exact ⟨t,⟨v,s,by rw [← he]; exact hq.at_end.1⟩,hw.reset hq,.inl hw⟩
  exact ⟨_,hw,Reset.refl _ _ _,.inr rfl⟩

end Opening

omit [DecidableEq A] [Fintype A] in
private theorem pair_supply (h : ∀ u, u = x ∨ u = y)
    (ha : M.Poised (f a) x) (hb : M.Poised (f b) y) :
    M.Supplies {a,b} f := by
  intro u
  rcases h u with rfl | rfl
  · exact ⟨_,mem_insert_self ..,ha⟩
  exact ⟨_,mem_insert_of_mem (mem_singleton_self _),hb⟩

private theorem opposed [Nonempty A] (hs : M.Safe 2) (ho : M.ObstructionFree)
    (hn : Fintype.card A ≤ 2) (hxy : ∀ u, u = x ∨ u = y)
    (hac : a ≠ c) (hb : b ∉ ({a,c} : Finset P))
    (hd : d ∉ ({a,c} : Finset P)) (hbd : b ≠ d)
    (ha : M.Poised (f a) x) (hc : M.Poised (f c) x)
    (hb' : M.Poised (f b) y) (hd' : M.Poised (f d) y)
    (h : M.Prepared {a,b,c} {d} f) (g : M.Prepared {a,b,d} {c} f) : False := by
  simp only [mem_insert,mem_singleton,not_or] at hb hd
  have ht : Fintype.card A < ({a,b,c} : Finset P).card := by
    rw [card_insert_of_notMem (by simp [(Ne.symm hb.1),hac]),card_pair hb.2]
    omega
  have hq : Fintype.card A < ({a,b,d} : Finset P).card := by
    rw [card_insert_of_notMem (by simp [(Ne.symm hb.1),(Ne.symm hd.1)]),card_pair hbd]
    omega
  obtain ⟨z,hz⟩ := h.overlap g (by simpa) (by simp) ho ht hq
    (pair_supply hxy ha hb') (by simp) (by simp)
    (show ({c,b} : Finset P) ⊆ {a,b,c} by simp [insert_subset_iff]) (pair_supply hxy hc hb')
    (show ({a,d} : Finset P) ⊆ {a,b,d} by simp) (pair_supply hxy ha hd')
  simp only [mem_inter,mem_insert,mem_singleton] at hz
  rcases hz with ⟨rfl|rfl,rfl|rfl⟩ <;> simp_all

private theorem Opening.clash [Nonempty A] (h : M.Opening g)
    (hs : M.Safe 2) (ho : M.ObstructionFree)
    (hn : Fintype.card A ≤ 2) (hxy : ∀ u, u = x ∨ u = y)
    (hac : a ≠ c) (hb : b ∉ ({a,c} : Finset P))
    (hd : d ∉ ({a,c} : Finset P)) (hbd : b ≠ d)
    (ha : M.Poised (g a) x) (hc : M.Poised (g c) x)
    {s t : S} (hb' : M.Poised s y) (hd' : M.Poised t y)
    (hs' : M.Reset {x} (g b) s) (ht' : M.Reset {x} (g d) t)
    (he : M.Poised (g d) x ∨ s = g b) : False := by
  let f := update (update g b s) d t
  have hh (i : P) : M.Reset {x} (g i) (f i) := by
    by_cases eid : i = d
    · simpa [f,eid] using ht'
    by_cases eib : i = b
    · simpa [f,eib,hbd] using hs'
    simp [f,eid,eib,Reset.refl]
  have eb := hb
  have ed := hd
  simp only [mem_insert,mem_singleton,not_or] at eb ed
  have h1 : M.Prepared {a,b,c} {d} f := by
    have hdn : d ∉ ({a,b,c} : Finset P) := by simp [ed.1,hbd.symm,ed.2]
    rcases he with he | rfl
    · exact h.prepared (fun j _ => hh j) hdn (h.stable hs ho he)
    apply h.prepared _ hdn (h.stable_empty hs ho d)
    intro i hi
    have ei : i ≠ d := by rintro rfl; contradiction
    simp [f,ei,Reset.refl]
  have h2 : M.Prepared {a,b,d} {c} f :=
    h.prepared (fun j _ => hh j) (by simp [hac.symm,(Ne.symm eb.2),(Ne.symm ed.2)]) (h.stable hs ho hc)
  refine opposed hs ho hn hxy hac hb hd hbd ?_ ?_ ?_ ?_ h1 h2
  · simpa [f,(Ne.symm ed.1),(Ne.symm eb.1)] using ha
  · simpa [f,(Ne.symm ed.2),(Ne.symm eb.2)] using hc
  · simpa [f,hbd] using hb'
  simpa [f] using hd'

/-- At least three registers are necessary for 2-set agreement on four
or more processes. -/
theorem two_registers [Fintype P] (hs : M.Safe 2) (ho : M.ObstructionFree)
    (hn : Fintype.card A ≤ 2) (hp : 4 ≤ Fintype.card P) : False := by
  classical
  obtain ⟨g,hg⟩ := opening ho
  choose α hα using hg.first hs ho (by omega) (by omega)
  obtain ⟨i,_,j,_,hne,hij⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := (univ : Finset P)) (t := (univ : Finset A)) (by simp; omega)
    (f := α) (fun _ _ => mem_univ _)
  let x := α j
  have : Nonempty A := ⟨x⟩
  obtain ⟨a,c,hac,ha,hc,rest⟩ :=
    hg.reserve (x := x) hs ho ⟨i,j,hne,show M.Poised (g i) (α j) from hij ▸ hα i,hα j⟩
  have covers : ∃ y, ∀ u, u = x ∨ u = y := by
    let B := (univ : Finset A).erase x
    have hs : B.card ≤ 1 := by simp [B]; omega
    by_cases h : B.Nonempty
    · obtain ⟨y,hy⟩ := h
      exact ⟨y,fun u => or_iff_not_imp_left.mpr fun hu =>
        card_le_one_iff.mp hs (mem_erase.mpr ⟨hu,mem_univ _⟩) hy⟩
    exact ⟨x,fun u => or_iff_not_imp_left.mpr fun hu =>
      False.elim (h ⟨u,mem_erase.mpr ⟨hu,mem_univ _⟩⟩)⟩
  obtain ⟨y,hxy⟩ := covers
  have he (j : P) (hj : j ∉ ({a,c} : Finset P)) :=
    hg.escape (i := j) hs ho hxy (by
      rcases hxy (α j) with ej | ej
      · exact .inl (ej ▸ hα j)
      · exact .inr (ej ▸ hα j)) (rest _ hj)
  have hk : 1 < ((univ : Finset P) \ {a,c}).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,card_pair hac]; omega
  obtain ⟨b,hb,d,hd,hbd⟩ := one_lt_card.mp hk
  obtain ⟨s,hb',hs',eb⟩ := he _ (mem_sdiff.mp hb).2
  obtain ⟨t,hd',ht',ed⟩ := he _ (mem_sdiff.mp hd).2
  by_cases h : M.Poised (g d) x ∨ s = g b
  · exact hg.clash hs ho hn hxy hac (mem_sdiff.mp hb).2 (mem_sdiff.mp hd).2 hbd ha hc
      hb' hd' hs' ht' h
  exact hg.clash hs ho hn hxy hac (mem_sdiff.mp hd).2 (mem_sdiff.mp hb).2 hbd.symm ha hc
    hd' hb' ht' hs' (.inl (eb.resolve_right (not_or.mp h).2))

end TruthMines.SetAgreement.Protocol
