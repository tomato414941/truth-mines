-- SPDX-License-Identifier: MIT
module

public import TruthMines.OneQuery.Strict
public import TruthMines.OneQuery.Parallel

/-!
# The logarithmic advice criterion

At a fixed scale all advice labels that certify even one false negative
can be discarded by parallel NP questions. A surviving complete label
then suffices for an arbitrary projection of the negative test.
-/

@[expose] public section
namespace TruthMines.OneQuery
noncomputable section

open Classical

variable {A : Oracle} {X Y Z : Shape} {p : Bound}

theorem Split.log {L : Lang X} (s : Split A X L)
    (h : ∀ {Y : Shape} {K : Lang Y}, CoRP A Y K → LogAdvice A Y K) :
    LogAdvice A X L := by
  obtain ⟨N,C,D,U,hn,hc,hd,_,e,f⟩ := s
  obtain ⟨p,V,hv,g⟩ := h hc
  let b := p + Bound.one
  let Y := X ⊗ₛ .idx b
  let B : Lang Y := fun n t => t.2 = Fin.natAdd (p.val n) (first .one n)
  have hb : P A Y B := .eq (.snd .arg) (.right p .start)
  let W : Lang Y := fun n t => ∃ i : Ix p n,
    t.2 = Fin.castAdd 1 i ∧ V n (t.1,i)
  have hw : NP A Y W := by
    have cmp : P A (Y ⊗ₛ .idx p) (fun _ t => t.1.2 = Fin.castAdd 1 t.2) :=
      .eq (.snd (.fst .arg)) (.left .one (.snd .arg))
    exact (cmp.np.both (hv.comp (.pair (.fst (.fst .arg)) (.snd .arg)))).ex
  refine ⟨b,_,NP.branch hb hd.np.lift (hn.lift.either hw),fun n => ?_⟩
  by_cases u : U n ()
  · refine ⟨Fin.natAdd (p.val n) (first .one n),fun x => ?_⟩
    rw [ite_eq_left (show B n (x,Fin.natAdd (p.val n) (first .one n)) from rfl)]
    exact (f n u x).symm
  · obtain ⟨i,hi⟩ := g n
    refine ⟨Fin.castAdd 1 i,fun x => ?_⟩
    have a : ¬B n (x,Fin.castAdd 1 i) := by
      intro j
      have k : i.val = p.val n + 0 := congrArg Fin.val j
      exact i.isLt.ne (by simpa using k)
    rw [ite_eq_right a,e n x]
    have w : W n (x,Fin.castAdd 1 i) ↔ C n x := by
      constructor
      · rintro ⟨j,k,l⟩
        have eq : i = j := Fin.ext (congrArg (fun a : Ix b n => a.val) k)
        exact (hi x).mpr (eq.symm ▸ l)
      · exact fun l => ⟨i,rfl,(hi x).mp l⟩
    simp only [u,false_and,or_false]
    exact or_congr Iff.rfl w.symm

theorem flat_log (H : TwoToOne A) (T : AllTrials A)
    (h : ∀ {Y : Shape} {K : Lang Y}, CoRP A Y K → LogAdvice A Y K) : Flat A := by
  apply flat_of_level
  rintro X L ⟨Y,K,hk,rfl⟩
  let Z := X ⊗ₛ Y
  have no : CoNP A Z (compl K) := by unfold CoNP; rw [compl_compl]; exact hk
  obtain ⟨p,V,hv,g⟩ := (strict H T no).log h
  let bad : Lang (.idx p) := fun n i => ∃ z, K n z ∧ V n (z,i)
  have hb : NP A _ bad := (hk.pull.both (hv.comp (X := .idx p ⊗ₛ Z)
    (.pair (.snd .arg) (.fst .arg)))).ex
  let Q : Lang (X ⊗ₛ .idx p) := fun n t => bad n t.2
  have hq : NP A _ Q := hb.pull
  let U := X ⊗ₛ bits p
  let G : Lang U := fun n t => ∃ y : El Y n, ∃ i : Ix p n,
    ¬t.2 i ∧ V n ((t.1,y),i)
  have hg : NP A U G := by
    let S := (U ⊗ₛ Y) ⊗ₛ .idx p
    have good : P A S (fun _ t => ¬t.1.1.2 t.2) :=
      .neg (.get (.snd (.fst (.fst .arg))) (.snd .arg))
    exact (good.np.both (hv.comp (.pair (.pair (.fst (.fst (.fst .arg)))
      (.snd (.fst .arg))) (.snd .arg)))).ex.ex
  refine (parallel_np H hq hg).congr ?_
  intro n x
  constructor
  · rintro ⟨y,i,hi,w⟩
    exact ⟨y,fun b => hi ⟨(x,y),b,w⟩⟩
  · rintro ⟨y,k⟩
    obtain ⟨i,hi⟩ := g n
    exact ⟨y,i,fun ⟨z,b,w⟩ => (hi z).mpr w b,(hi (x,y)).mp k⟩

theorem CoRP.coNP {L : Lang X} (h : CoRP A X L) : CoNP A X L := by
  obtain ⟨R,_,M,f,a,b⟩ := h
  exact f.neg.project.congr (fun n x =>
    ⟨fun ⟨r,g⟩ hx => g (a n x hx r),fun hx => (b n x hx).avoid (by decide)⟩)

/-- Under flat collapse the only required label is the binary choice
between a complete negative verifier and a fixed deterministic test. -/
theorem log_of_flat (H : TwoToOne A) (h : Flat A) {L : Lang X} (t : CoRP A X L) :
    LogAdvice A X L := by
  let K := compl L
  have hk : NP A X K := t.coNP
  obtain ⟨R,rfl,⟨a⟩⟩ := alternative H hk (fun R => R = .unit)
    (fun b => ⟨.unit,rfl,(h b).perfect⟩)
  let p := Bound.one + Bound.one
  let V := X ⊗ₛ .idx p
  have flag : P A V (fun n t => t.2 = first p n) := .eq (.snd .arg) .start
  have e : P A V (fun n t => ¬a.test n ((),t.1)) :=
    (a.fast.comp (.pair .unit (.fst .arg))).neg
  refine ⟨p,_,NP.branch flag a.short.lift e.np,fun n => ?_⟩
  by_cases b : a.ready n ()
  · refine ⟨first p n,fun x => ?_⟩
    rw [ite_eq_left rfl]
    exact ⟨fun l => a.complete n b x (not_not_intro l),fun w => not_not.mp (a.sound n x w)⟩
  · let i : Ix p n := ⟨1,Nat.lt_succ_self 1⟩
    have hi : i ≠ first p n := fun z => Nat.one_ne_zero (congrArg Fin.val z)
    refine ⟨i,fun x => ?_⟩
    erw [ite_eq_right hi]
    obtain ⟨r,u⟩ := (a.works n b).avoid (by decide)
    cases r
    exact ⟨fun l y => a.checked n () x y l,
      fun w => byContradiction fun k => u ⟨x,k,w⟩⟩

end
end TruthMines.OneQuery
