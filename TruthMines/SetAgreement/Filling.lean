module

public import TruthMines.SetAgreement.Cell

/-!
# Filling cells by one-process expansions

An expansion at B adds a local state at one process. Its facets consist
of B and a collection of cells of the same dimension as B. If the other
facets have already been filled, sum their chains. The boundary of this
sum is the required boundary at B. The expanded cell itself can always
be assigned zero, provided its face obtained by deleting the new state
really uses this expansion.

At a terminal cell a common persistent decision gives a cone on the
boundary. All coefficients are taken modulo two.
-/

@[expose] public section

namespace TruthMines.SetAgreement

open Finset Box

variable {P X D : Type} [Fintype P] [DecidableEq P] [DecidableEq X]

/-- Instructions for evaluating a cell. -/
inductive Rule (P X D : Type)
  | cap (d : D)
  | expand (a : Place P X)
  | paired

/-- All other facets of the expansion are possible next cells. -/
def others (B : Box P X) (a : Place P X) : Finset (Place P X) :=
  (cuts (grow B a)).erase a

structure Filling (P X D : Type) [Fintype P] [DecidableEq P] [DecidableEq X] [DecidableEq D] where
  live : Box P X → Prop
  carries : Box P X → Finset D → Prop
  rule : Box P X → Rule P X D
  full : ∀ {B}, live B → B.full
  empty : ∀ {B}, live B → carries B ∅
  face : ∀ {B a}, live B → a ∈ cuts B →
    live (cut B a) ∧ ∀ O, carries (cut B a) O → carries B O
  cap : ∀ {B d}, live B → rule B = .cap d →
    ∀ O, carries B O → carries B (insert d O)
  fresh : ∀ {B a}, live B → rule B = .expand a → a.2 ∉ B a.1
  step : ∀ {B a b}, live B → rule B = .expand a → b ∈ others B a →
    live (cut (grow B a) b) ∧ ∀ O, carries (cut (grow B a) b) O → carries B O
  pair : ∀ {B}, live B → rule B = .paired →
    ∃ a ∈ cuts B, rule (cut B a) = .expand a

namespace Filling

variable [DecidableEq D] (G : Filling P X D)

/-- This is the scheduling relation for which termination is needed.
A paired cell has no successors. -/
def Next (C B : Box P X) : Prop :=
  G.live B ∧ ∃ a b, G.rule B = .expand a ∧ b ∈ others B a ∧ cut (grow B a) b = C

theorem same_dim {C B : Box P X} (h : G.Next C B) : C.dim = B.dim := by
  obtain ⟨hl, a,b,hr,hb,rfl⟩ := h
  have hn := G.fresh hl hr
  have he := dim_cut ((G.full hl).new hn)
  rw [cut_grow hn] at he
  exact Nat.add_right_cancel ((dim_cut (mem_erase.mp hb).2).trans he.symm)

private def Before (C B : Box P X) : Prop := C.dim < B.dim ∨ G.Next C B

private theorem wf (h : WellFounded G.Next) : WellFounded G.Before := by
  constructor
  intro B
  induction B using (measure (fun C : Box P X => C.dim)).wf.induction with
  | h B ih =>
    induction B using h.induction with
    | h B jh =>
      constructor
      intro C hc
      rcases hc with hlt | hnext
      · exact ih C hlt
      · refine jh C hnext fun A ha => ih A ?_
        change A.dim < B.dim
        change A.dim < C.dim at ha
        rwa [G.same_dim hnext] at ha

private theorem solution {I Y : Type} [Inhabited Y] {r : I → I → Prop}
    (h : WellFounded r) (F : I → (I → Y) → Y)
    (locality : ∀ i g f, (∀ j, r j i → g j = f j) → F i g = F i f) :
    ∃ f : I → Y, ∀ i, f i = F i f := by
  classical
  let L (i : I) (f : ∀ j, r j i → Y) : Y :=
    F i (fun j => if hj : r j i then f j hj else default)
  refine ⟨h.fix L, fun i => ?_⟩
  rw [WellFounded.fix_eq]
  exact locality _ _ _ (by intro j hj; simp [hj])


def cone (d : D) (z : Chain D) (O : Finset D) : ZMod 2 :=
  if d ∈ O then z (O.erase d) else 0

def rim (B : Box P X) (f : Box P X → Chain D) (R : Finset D) : ZMod 2 :=
  unitTerm B.dim R + ∑ a ∈ cuts B, f (cut B a) R

private noncomputable def formula (B : Box P X) (f : Box P X → Chain D) : Chain D := by
  classical
  exact if G.live B then
    match G.rule B with
    | .cap d => cone d (rim B f)
    | .expand a => fun O => ∑ b ∈ others B a, f (cut (grow B a) b) O
    | .paired => 0
  else 0

private theorem solve (hw : WellFounded G.Next) :
    ∃ f : Box P X → Chain D, ∀ B, f B = G.formula B f := by
  refine solution (G.wf hw) G.formula ?_
  intro B f g h
  unfold formula
  split
  · rename_i hl
    split
    · congr 1
      funext R
      refine congrArg (_ + ·) (sum_congr rfl fun a ha => ?_)
      rw [h _ (.inl (by have := dim_cut ha; omega))]
    · rename_i a ha
      funext O
      refine sum_congr rfl fun b hb => ?_
      rw [h _ (.inr ⟨hl,a,b,ha,hb,rfl⟩)]
    · rfl
  · rfl

variable [Fintype D]

theorem cone_boundary {z : Chain D} (d : D) (h : ∀ R, boundary z R = 0) :
    ∀ R, boundary (cone d z) R = z R := by
  intro R
  by_cases hd : d ∈ R
  · have hset : univ \ R.erase d = insert d (univ \ R) := by
      ext i
      by_cases e : i = d <;> simp [e]
    have he := h (R.erase d)
    rw [boundary, hset, sum_insert (by simp [hd]), insert_erase hd] at he
    have hc : ∀ a : ZMod 2, a + a = 0 := by decide
    refine Eq.trans ?_ (add_left_cancel (he.trans (hc _).symm))
    refine sum_congr rfl fun i hi => ?_
    have hn : i ≠ d := fun ep => (mem_sdiff.mp hi).2 (ep ▸ hd)
    simp [cone, hd, erase_insert_of_ne hn]
  · unfold boundary
    rw [sum_eq_single_of_mem d (mem_sdiff.mpr ⟨mem_univ _,hd⟩)]
    · simp [cone,hd]
    · intro i _ hi
      simp [cone, hd, Ne.symm hi]

private theorem boundary_sum {I : Type} (s : Finset I) (f : I → Chain D) (R : Finset D) :
    boundary (fun O => ∑ i ∈ s, f i O) R = ∑ i ∈ s, boundary (f i) R := by
  unfold boundary
  rw [sum_comm]

omit [Fintype D] in
private theorem rim_sum (B : Box P X) (f : Box P X → Chain D) (R : Finset D) :
    (∑ a ∈ cuts B, rim (cut B a) f R) = 0 := by
  unfold rim
  rw [sum_add_distrib, cuts_unit, cuts_twice B (fun C => f C R), zero_add]

private theorem rim_cycle {B : Box P X} {f : Box P X → Chain D}
    (h : ∀ a ∈ cuts B, ∀ R, boundary (f (cut B a)) R = rim (cut B a) f R) :
    ∀ R, boundary (rim B f) R = 0 := by
  intro R
  have e : (∑ i ∈ univ \ R, unitTerm B.dim (insert i R)) = 0 := by
    refine sum_eq_zero fun _ _ => ?_
    simp [unitTerm]
  unfold boundary rim
  rw [sum_add_distrib, e, zero_add, sum_comm]
  exact (sum_congr rfl (fun a ha => h a ha R)).trans (rim_sum B f R)

omit [Fintype D] in
private theorem expand_rim {B : Box P X} (h : B.full) {a : Place P X} (ha : a.2 ∉ B a.1)
    (f : Box P X → Chain D) (R : Finset D) :
    (∑ b ∈ others B a, rim (cut (grow B a) b) f R) = rim B f R := by
  have e := rim_sum (grow B a) f R
  rw [← sum_erase_add _ _ (h.new ha), cut_grow ha] at e
  exact add_right_cancel (e.trans ((by decide : ∀ a : ZMod 2, a + a = 0) _).symm)

omit [Fintype D] in
private theorem paired_sum {B : Box P X} (hl : G.live B) (hr : G.rule B = .paired)
    {f : Box P X → Chain D} (he : ∀ C, f C = G.formula C f) (R : Finset D) :
    rim B f R = 0 := by
  obtain ⟨a,ha,ha'⟩ := G.pair hl hr
  have hc := (G.face hl ha).1
  have hm := grow_cut (mem_cuts.mp ha).2
  have eq := he (cut B a)
  simp only [formula, hc, ite_true, ha', others, hm] at eq
  have hd := dim_cut ha
  have hz : unitTerm B.dim R = 0 := by simp [unitTerm, show B.dim ≠ 0 by omega]
  rw [rim, hz, zero_add, ← sum_erase_add _ _ ha, eq]
  exact (by decide : ∀ a : ZMod 2, a + a = 0) _

omit [Fintype D] in
private theorem rim_carries {B : Box P X} (hl : G.live B) {f : Box P X → Chain D}
    (h : ∀ a ∈ cuts B, ∀ O, f (cut B a) O ≠ 0 → G.carries (cut B a) O)
    {R : Finset D} (hr : rim B f R ≠ 0) : G.carries B R := by
  by_cases e : R = ∅
  · subst R
    exact G.empty hl
  simp only [rim, unitTerm, e, and_false, ite_false, zero_add] at hr
  obtain ⟨a,ha,hn⟩ := exists_ne_zero_of_sum_ne_zero hr
  exact (G.face hl ha).2 R (h a ha R hn)

structure Chains (f : Box P X → Chain D) : Prop where
  support : ∀ {B O}, G.live B → f B O ≠ 0 → G.carries B O
  faces : ∀ {B}, G.live B → ∀ R, boundary (f B) R = rim B f R

/-- A well-founded scheduling rule produces the required chains. -/
theorem fill (hw : WellFounded G.Next) : ∃ f, G.Chains f := by
  obtain ⟨f,he⟩ := G.solve hw
  suffices hh : ∀ B, G.live B →
      (∀ O, f B O ≠ 0 → G.carries B O) ∧ (∀ R, boundary (f B) R = rim B f R) from
    ⟨f, fun hl => (hh _ hl).1 _, fun hl => (hh _ hl).2⟩
  intro B
  induction B using (G.wf hw).induction with
  | h B ih =>
    intro hl
    have eq := he B
    simp only [formula, hl, ite_true] at eq
    cases hr : G.rule B with
    | paired =>
      simp only [hr] at eq
      constructor
      · intro O hn
        exact False.elim (hn (by rw [eq]; rfl))
      · intro R
        rw [G.paired_sum hl hr he, eq]
        simp [boundary]
    | cap d =>
      simp only [hr] at eq
      have hh (a) (ha : a ∈ cuts B) :=
        ih _ (.inl (by have := dim_cut ha; omega)) (G.face hl ha).1
      constructor
      · intro O hn
        rw [eq, cone] at hn
        split at hn
        · rename_i hd
          have hc := G.rim_carries hl (fun a ha => (hh a ha).1) hn
          simpa only [insert_erase hd] using G.cap hl hr _ hc
        · exact False.elim (hn rfl)
      · intro R
        rw [eq]
        exact cone_boundary d (rim_cycle (fun a ha => (hh a ha).2)) R
    | expand a =>
      simp only [hr] at eq
      have hh (b) (hb : b ∈ others B a) :=
        ih _ (.inr ⟨hl, a, b, hr, hb, rfl⟩) (G.step hl hr hb).1
      constructor
      · intro O hn
        rw [eq] at hn
        obtain ⟨b,hb,hb'⟩ := exists_ne_zero_of_sum_ne_zero hn
        exact (G.step hl hr hb).2 O ((hh b hb).1 O hb')
      · intro R
        rw [eq, boundary_sum _ (fun b => f (cut (grow B a) b))]
        exact (sum_congr rfl fun b hb => (hh b hb).2 R).trans
          (expand_rim (G.full hl) (G.fresh hl hr) f R)

end Filling

end TruthMines.SetAgreement
