-- SPDX-License-Identifier: MIT
module

public import TruthMines.BooleanOracle.Payload
public import TruthMines.BooleanOracle.Search

/-!
# A computable oracle from computable finite tests

The input consists of individual decision procedures on finite bit lists.
The selector is obtained by minimization, and totality is proved using the
prefix extension theorem. No effective size estimate is needed. The gap test
may err in the interval between 1/3 and 5/12.
-/

@[expose] public section
namespace TruthMines.BooleanOracle.Oracle
open Filter
noncomputable section

abbrev Data := ℕ × List Bool

def Admissible (P : Library) (X : Data) := Prefix P X.1 (table X.2)

/-- An address is given by the length of its room and its binary index.
Locations past capacity are rejected directly. -/
def RecursiveTable (A : Table) : Prop :=
  ∃ g : ℕ × ℕ → Bool, Computable g ∧ ∀ p : Point,
    A p = if p.2 < capacity p.1 then g (height p.1, number p) else false

/-- The four effective tests only concern finite inputs. In particular no
field gives an extension or a bound on where one can be found. -/
structure Tests (P : Library) (M : ℕ → Observer) where
  legal : Data → Bool
  compat : Data → Data → Bool
  gap : ℕ × ℕ → List Bool → Bool
  legal_ok : ∀ X, legal X = true ↔ Admissible P X
  compat_ok : ∀ X Y, compat X Y = true ↔ Agree X.1 (table X.2) (table Y.2)
  high : ∀ i n l, 5/12 < error P (schedule M i) (table l) n → gap (i,n) l = true
  low : ∀ i n l, gap (i,n) l = true → 1/3 < error P (schedule M i) (table l) n
  legal_comp : Computable legal
  compat_comp : Computable₂ compat
  clock_comp : Computable₂ (fun i n ↦ (schedule M i).clock n)
  gap_comp : Computable₂ gap

namespace Tests
variable {P : Library} {M : ℕ → Observer} (E : Tests P M)

def test (x : ℕ × Data) (y : ℕ × Data) : Bool :=
  bif E.legal x.2 then
    bif E.legal y.2 then
      bif E.compat x.2 y.2 then
        bif decide (x.2.1 < y.1) then
          bif decide ((schedule M x.1).clock y.1 ≤ y.2.1) then
            E.gap (x.1,y.1) y.2.2
          else false
        else false
      else false
    else false
  else true

theorem computable_test : Computable₂ E.test := by
  apply Computable₂.mk
  have hx : Computable (fun z : (ℕ × Data) × (ℕ × Data) ↦ z.1.2) :=
    Computable.snd.comp Computable.fst
  have hy : Computable (fun z : (ℕ × Data) × (ℕ × Data) ↦ z.2.2) :=
    Computable.snd.comp Computable.snd
  have hi : Computable (fun z : (ℕ × Data) × (ℕ × Data) ↦ z.1.1) :=
    Computable.fst.comp Computable.fst
  have hn : Computable (fun z : (ℕ × Data) × (ℕ × Data) ↦ z.2.1) :=
    Computable.fst.comp Computable.snd
  refine (E.legal_comp.comp hx).cond ?_ (.const true)
  refine (E.legal_comp.comp hy).cond ?_ (.const false)
  refine (E.compat_comp.comp hx hy).cond ?_ (.const false)
  refine (Primrec.nat_lt.decide.to_comp.comp (Computable.fst.comp hx) hn).cond ?_ (.const false)
  refine (Primrec.nat_le.decide.to_comp.comp (E.clock_comp.comp hi hn)
    (Computable.fst.comp hy)).cond ?_ (.const false)
  exact E.gap_comp.comp (hi.pair hn) (Computable.snd.comp hy)

lemma passes {i n : ℕ} {X Y : Data} (hx : Admissible P X) :
    E.test (i,X) (n,Y) = true ↔
      Admissible P Y ∧ Agree X.1 (table X.2) (table Y.2) ∧ X.1 < n ∧
      (schedule M i).clock n ≤ Y.1 ∧ E.gap (i,n) Y.2 = true := by
  simp [test,(E.legal_ok X).mpr hx,E.legal_ok,E.compat_ok]

theorem exists_pass (x : ℕ × Data) : ∃ y, E.test x y = true := by
  rcases x with ⟨i,X⟩
  by_cases hx : Admissible P X
  · let T := schedule M i
    obtain ⟨n,hn,B,hB,he,u,hu,hg⟩ := (T.extension hx).exists
    obtain ⟨l,hl⟩ := finite_payload hB
    have ht := T.covers n
    refine ⟨(n,T.clock n,l),(E.passes hx).mpr
      ⟨hl.prefix hB,he.trans (hl.down (by omega)),hn,le_rfl,E.high _ _ _ ?_⟩⟩
    change 5/12 < error P T (table l) n
    rw [← error_agree P T hl le_rfl,error,target_eq hu (by omega)]
    exact hg
  · have hh : E.legal X = false := by
      cases he : E.legal X
      · rfl
      · exact False.elim (hx ((E.legal_ok X).mp he))
    exact ⟨(0,0,[]),by simp [test,hh]⟩

theorem selector :
    ∃ g : ℕ × Data → ℕ × Data, Computable g ∧ ∀ x, E.test x (g x) = true :=
  Search.select E.test E.computable_test E.exists_pass

end Tests

/-- The resulting table has a computable characteristic function. All the
prescribed observers still make infinitely many errors above one third. -/
theorem recursive_diagonal {P : Library} {M : ℕ → Observer} (E : Tests P M) :
    ∃ A, RecursiveTable A ∧ Valid P A ∧
      ∀ i m, ∃ n, m < n ∧ 1/3 < error P (M i) A n := by
  obtain ⟨g,hg,hpass⟩ := E.selector
  let step (x : ℕ × Data) := (g x).2
  let d := Search.iterate (0,([] : List Bool)) step
  have hd : Computable d := Search.computable_iterate _ (Computable.snd.comp hg)
  have ht (i : ℕ) : E.test (i,d i) ((g (i,d i)).1,d (i+1)) = true := hpass _
  have hv (i : ℕ) : Admissible P (d i) := by
    induction i with
    | zero => exact Prefix.zero _ _
    | succ i ih => exact ((E.passes ih).mp (ht i)).1
  let x (i : ℕ) : Node P := ⟨(d i).1,table (d i).2,hv i⟩
  have hs (i : ℕ) : Follows (schedule M i) (1/3) (x i) (x (i+1)) := by
    obtain ⟨_,he,hn,hb,ha⟩ := (E.passes (hv i)).mp (ht i)
    have h := (schedule M i).covers (g (i,d i)).1
    exact ⟨show (d i).1 < (d (i+1)).1 by omega,he,(g (i,d i)).1,hn,hb,E.low _ _ _ ha⟩
  let C : Chain P M (1/3) := ⟨x,hs⟩
  refine ⟨C.result,?_,C.valid,C.defeats⟩
  let out (z : ℕ × ℕ) := (d z.1).2.getD z.2 false
  have hc : Computable out :=
    (Primrec.list_getD false).to_comp.comp (Computable.snd.comp (hd.comp Computable.fst))
      Computable.snd
  exact ⟨out,hc,fun _ ↦ rfl⟩

end
end TruthMines.BooleanOracle.Oracle
