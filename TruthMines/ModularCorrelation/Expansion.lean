module

public import TruthMines.ModularCorrelation.Selection

/-!
# Products on a subset of the cube and their expansion by score
-/

@[expose] public section

noncomputable section

namespace TruthMines.ModularCorrelation

open Finset

variable {L M b m k D : ℕ} {K E Y : Type} [Field K]

abbrev Blocks (k L : ℕ) := Fin k → Word L

def pattern (K : Type) [Field K] (x : Y → Blocks k L) (S : Blocks k L) (y : Y) : K :=
  ∏ i, mono K (S i) (x y i)

def blockDegree (S : Blocks k L) : ℕ := ∑ i, (S i).card

def polySpace (K : Type) [Field K] (x : Y → Blocks k L) (D : ℕ) :=
  parts (pattern K x) (fun S => blockDegree S ≤ D)

def row (v : E → Word L → K) (x : Y → Blocks k L) (a : Rows k L M b m E) (y : Y) : K :=
  ∏ i, vec v (a i) (x y i)

/-- Leave one block plain and put an arbitrary weight table on each other block. -/
def factor (v : E → Word L → K) (a : Rows k L M b m E) (j : Fin k)
    (g : Fin k → ZMod m → K) (i : Fin k) (w : Word L) : K :=
  if i = j then vec v (paint (a i) 0) w else vec v (a i) w * g i w.card

def multiplier (v : E → Word L → K) (x : Y → Blocks k L)
    (a : Rows k L M b m E) (j : Fin k) (g : Fin k → ZMod m → K) (y : Y) : K :=
  ∏ i, factor v a j g i (x y i)

lemma parts_mono {T X : Type} {v : T → X → K} {p q : T → Prop}
    (h : ∀ t, p t → q t) : parts v p ≤ parts v q := by
  apply Submodule.span_mono
  rintro _ ⟨t,rfl⟩
  exact ⟨⟨_,h t.val t.property⟩,rfl⟩

variable [NeZero m] [Fintype E]

lemma expand_pattern (v : E → Word L → K)
    (hs : ∀ f, f ∈ Submodule.span K (Set.range (vec (M:=M) (b:=b) (m:=m) v)))
    (x : Y → Blocks k L) {a : Rows k L M b m E} {j : Fin k} (hj : Picks D a j)
    (g : Fin k → ZMod m → K) (W : Submodule K (Y → K))
    (hw : ∀ a' : Rows k L M b m E, Keep D a' ∨ total D a < total D a' → row v x a' ∈ W)
    (S : Blocks k L) (hS : blockDegree S ≤ D) :
    (fun y => multiplier v x a j g y * pattern K x S y) ∈ W := by
  let p (i : Fin k) (z : Label L M b m E) := Move (S i).card (gap (a i)) (gap z) ∧
    (i = j → mark z = 0)
  let f (i : Fin k) (w : Word L) := factor v a j g i w * mono K (S i) w
  have hf (i : Fin k) : f i ∈ parts (vec v) (p i) := by
    by_cases hi : i = j
    · subst i
      have hle : (S j).card ≤ D :=
        le_trans (single_le_sum (f:=fun i => (S i).card) (fun _ _ => Nat.zero_le _)
          (mem_univ j)) hS
      simp only [p,f,factor,ite_true,true_implies]
      exact plain_product v (a j) (S j) (mem_lows.mp hj.1) hle
    have he : f i = (fun w => vec v (a i) w * mono K (S i) w * g i w.card) := by
      funext w
      simp only [f,factor,ite_eq_right hi]
      ring
    rw [he]
    exact parts_mono (fun _ h => ⟨h,fun heq => (hi heq).elim⟩)
      (tagged_product v hs (a i) (S i) (g i))
  have hm : (fun y => multiplier v x a j g y * pattern K x S y) =
      (fun y => ∏ i, f i (x y i)) := by
    funext y
    simp only [multiplier,pattern,f,prod_mul_distrib]
  rw [hm]
  refine parts_product x W hf (fun a' ha' => hw a' ?_)
  exact keep_or_larger (s:=fun i => (S i).card) hj hS
    (fun i => (ha' i).1) ((ha' j).2 rfl)

lemma expand_poly (v : E → Word L → K)
    (hs : ∀ f, f ∈ Submodule.span K (Set.range (vec (M:=M) (b:=b) (m:=m) v)))
    (x : Y → Blocks k L) {a : Rows k L M b m E} {j : Fin k} (hj : Picks D a j)
    (g : Fin k → ZMod m → K) (W : Submodule K (Y → K))
    (hw : ∀ a' : Rows k L M b m E, Keep D a' ∨ total D a < total D a' → row v x a' ∈ W)
    {F : Y → K} (hF : F ∈ polySpace K x D) :
    (fun y => multiplier v x a j g y * F y) ∈ W := by
  classical
  unfold polySpace parts at hF
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hF
  have he : (fun y => multiplier v x a j g y * F y) =
      ∑ S : {S : Blocks k L // blockDegree S ≤ D}, c S •
        (fun y => multiplier v x a j g y * pattern K x S.val y) := by
    funext y
    rw [← hc]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  exact W.sum_mem fun S _ => W.smul_mem _
    (expand_pattern v hs x hj g W hw S.val S.property)


end TruthMines.ModularCorrelation
