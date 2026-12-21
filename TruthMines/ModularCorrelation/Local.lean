module

public import TruthMines.ModularCorrelation.Block
public import TruthMines.ModularCorrelation.Parts

/-!
# Multiplication within the controlled part of a block basis
-/

@[expose] public section

noncomputable section

namespace TruthMines.ModularCorrelation

open Finset

variable {L M b m D : ℕ} {E K : Type} [Field K]

def gap : Label L M b m E → ℕ
  | .inl (A,_) => room M b A.val
  | .inr _ => 0

def mark : Label L M b m E → ZMod m
  | .inl (_,t) => t
  | .inr _ => 0

def paint (i : Label L M b m E) (t : ZMod m) : Label L M b m E :=
  match i with
  | .inl (A,_) => .inl (A,t)
  | .inr e => .inr e

@[simp] lemma gap_paint (i : Label L M b m E) (t : ZMod m) :
    gap (paint i t) = gap i := by cases i <;> rfl

@[simp] lemma paint_mark (i : Label L M b m E) : paint i (mark i) = i := by
  cases i <;> rfl

@[simp] lemma paint_twice (i : Label L M b m E) (t u : ZMod m) :
    paint (paint i t) u = paint i u := by cases i <;> rfl

lemma mark_paint {i : Label L M b m E} (h : ¬ high D (gap i)) (t : ZMod m) :
    mark (paint i t) = t := by
  cases i with
  | inl => rfl
  | inr => exact (h (Nat.zero_le _)).elim

lemma mono_union {I : Type} [DecidableEq I] (A B X : Finset I) :
    mono K (A ∪ B) X = mono K A X * mono K B X := by
  simp only [mono,union_subset_iff]
  split_ifs <;> simp_all

lemma vec_flag (v : E → Word L → K) (i : Label L M b m E) (x : Word L) :
    vec v i x = vec v (paint i 0) x * flag K (mark i) x.card := by
  have h0 : flag K (0 : ZMod m) x.card = 1 := by simp [flag]
  cases i <;> simp only [vec, Sum.elim_inl, Sum.elim_inr, paint, core, mark, h0, mul_one]

variable [NeZero m]

lemma table_parts (v : E → Word L → K) (p : Label L M b m E → Prop)
    (A : ↥(family L M b)) (g : ZMod m → K) (h : ∀ t, p (.inl (A,t))) :
    (fun x : Word L => mono K A.val x * g x.card) ∈ parts (vec v) p := by
  let c (t : ZMod m) := if t = 0 then g 0 else g t - g 0
  have he : (fun x : Word L => mono K A.val x * g x.card) =
      ∑ t : ZMod m, c t • (vec v (.inl (A,t)) : Word L → K) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,vec,Sum.elim_inl,core]
    simp_rw [mul_left_comm _ (mono K A.val x), ← mul_sum, sum_flag]
    by_cases hx : (x.card : ZMod m) = 0 <;> simp [c,hx]
  rw [he]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (part_mem (h t))

lemma tagged_product (v : E → Word L → K)
    (hs : ∀ f, f ∈ Submodule.span K (Set.range (vec (M:=M) (b:=b) (m:=m) v)))
    (i : Label L M b m E) (S : Word L) (g : ZMod m → K) :
    (fun x => vec v i x * mono K S x * g x.card) ∈
      parts (vec v) (fun j : Label L M b m E => Move S.card (gap i) (gap j)) := by
  by_cases h : gap i ≤ S.card
  · exact parts_all hs (fun _ => Or.inl h) _
  cases i with
  | inr => exact (h (Nat.zero_le _)).elim
  | inl it =>
    obtain ⟨A,t⟩ := it
    obtain ⟨ha,h1,h2⟩ := room_grow A.property (B:=S) (le_of_not_ge h)
    have he : (fun x => vec v (.inl (A,t)) x * mono K S x * g x.card) =
        fun x => mono K (A.val ∪ S) x * (flag K t x.card * g x.card) := by
      funext x
      simp only [vec, Sum.elim_inl, core, mono_union]
      ring
    rw [he]
    exact table_parts v _ ⟨_,ha⟩ (fun r => flag K t r * g r)
      (fun _ => Or.inr ⟨h1,h2⟩)

omit [NeZero m] in
lemma plain_product (v : E → Word L → K) (i : Label L M b m E) (S : Word L)
    (hi : ¬ high D (gap i)) (hs : S.card ≤ D) :
    (fun x => vec v (paint i 0) x * mono K S x) ∈
      parts (vec v) (fun j : Label L M b m E => Move S.card (gap i) (gap j) ∧ mark j = 0) := by
  have hg : S.card ≤ gap i := by unfold high at hi; omega
  cases i with
  | inr => exact (hi (Nat.zero_le _)).elim
  | inl it =>
    obtain ⟨A,t⟩ := it
    obtain ⟨ha,h1,h2⟩ := room_grow A.property (B:=S) hg
    let j : Label L M b m E := .inl (⟨_,ha⟩,0)
    have he : (fun x => vec v (paint (.inl (A,t)) 0) x * mono K S x) = vec v j := by
      funext x
      simp [vec, j, paint, core, mono_union,flag]
    rw [he]
    exact part_mem ⟨Or.inr ⟨h1,h2⟩,rfl⟩

end TruthMines.ModularCorrelation
