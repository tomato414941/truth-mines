module

public import TruthMines.ModularCorrelation.Selection

/-!
# Counting the retained product labels
-/

@[expose] public section

noncomputable section

namespace TruthMines.ModularCorrelation

open Finset

open scoped Classical

variable {k L M b m D : ℕ} {E : Type}

def tint (a : Rows k L M b m E) (j : Fin k) (t : ZMod m) :=
  Function.update a j (paint (a j) t)

lemma lows_tint (a : Rows k L M b m E) (j : Fin k) (t : ZMod m) :
    lows D (tint a j t) = lows D a := by
  ext i
  by_cases h : i = j
  · subst i
    simp [tint]
  simp [tint,Function.update_of_ne h]

lemma tint_inj {a a' : Rows k L M b m E} {j j' : Fin k} {t t' : ZMod m}
    (ha : Keep D a) (ha' : Keep D a') (hj : Picks D a j) (hj' : Picks D a' j')
    (he : tint a j t = tint a' j' t') : a = a' ∧ t = t' := by
  have h1 : Picks D (tint a j t) j := by simpa only [Picks,lows_tint] using hj
  have h2 : Picks D (tint a' j' t') j' := by simpa only [Picks,lows_tint] using hj'
  rw [he] at h1
  obtain rfl := h1.unique h2
  have ht : paint (a j) t = paint (a' j) t' := by
    simpa only [tint, Function.update_self] using congrFun he j
  constructor
  · funext i
    by_cases hi : i = j
    · subst i
      have hp := congrArg (fun z => paint z 0) ht
      simp only [paint_twice] at hp
      calc
        a j = paint (a j) 0 := by rw [←ha j hj,paint_mark]
        _ = paint (a' j) 0 := hp
        _ = a' j := by rw [←ha' j hj',paint_mark]
    simpa only [tint,Function.update_of_ne hi] using congrFun he i
  have hs := congrArg mark ht
  rwa [mark_paint (mem_lows.mp hj.1), mark_paint (mem_lows.mp hj'.1)] at hs

lemma tinted_count (D k L M b m : ℕ) [NeZero m] (E : Type) [Fintype E] :
    m * Fintype.card {a : Rows k L M b m E // Keep D a ∧ (lows D a).Nonempty} ≤
      Fintype.card {a : Rows k L M b m E // (lows D a).Nonempty} := by
  let A := {a : Rows k L M b m E // Keep D a ∧ (lows D a).Nonempty}
  have hj (a : A) : ∃ j, Picks D a.val j := pick_exists a.property.2
  choose j h using hj
  let f : ZMod m × A → {a : Rows k L M b m E // (lows D a).Nonempty} :=
    fun z => ⟨tint z.2.val (j z.2) z.1, by rw [lows_tint]; exact z.2.property.2⟩
  have hf : Function.Injective f := by
    rintro ⟨t,a⟩ ⟨u,c⟩ he
    obtain ⟨h1,h2⟩ := tint_inj a.property.1 c.property.1 (h a) (h c)
      (t:=t) (t':=u) (congrArg Subtype.val he)
    exact Prod.ext h2 (Subtype.ext h1)
  simpa only [Fintype.card_prod,ZMod.card,A] using Fintype.card_le_of_injective f hf

lemma all_high_count (D k L M b m : ℕ) [NeZero m] (E : Type) [Fintype E] :
    Fintype.card {a : Rows k L M b m E // ¬ (lows D a).Nonempty} ≤
      Fintype.card {i : Label L M b m E // high D (gap i)} ^ k := by
  let A := {a : Rows k L M b m E // ¬ (lows D a).Nonempty}
  let f : A → Fin k → {i : Label L M b m E // high D (gap i)} :=
    fun a j => ⟨a.val j,by
      by_contra h
      exact a.property ⟨j, mem_lows.mpr h⟩⟩
  have hf : Function.Injective f := by
    intro a c he
    exact Subtype.ext (funext fun j => congrArg Subtype.val (congrFun he j))
  simpa only [Fintype.card_fun,Fintype.card_fin,A] using Fintype.card_le_of_injective f hf

lemma split_count {T : Type} [Fintype T] (p q : T → Prop)
    [DecidablePred p] [DecidablePred q] :
    Fintype.card {a // p a} ≤ Fintype.card {a // p a ∧ q a} + Fintype.card {a // ¬ q a} := by
  simp only [Fintype.card_subtype]
  rw [← card_filter_add_card_filter_not (s:=univ.filter p) q,filter_filter,filter_filter]
  exact Nat.add_le_add_left (card_le_card (monotone_filter_right _ (fun _ _ h => h.2))) _

theorem kept_count (D k L M b m : ℕ) [NeZero m] (E : Type) [Fintype E] :
    m * Fintype.card {a : Rows k L M b m E // Keep D a} ≤
      Fintype.card (Label L M b m E) ^ k +
        (m-1) * Fintype.card {i : Label L M b m E // high D (gap i)} ^ k := by
  let q (a : Rows k L M b m E) := (lows D a).Nonempty
  have h := split_count (Keep D) q
  have h1 := tinted_count D k L M b m E
  have h2 := all_high_count D k L M b m E
  have he : Fintype.card {a // q a} + Fintype.card {a // ¬q a} =
      Fintype.card (Label L M b m E) ^ k := by
    rw [Fintype.card_subtype_compl,Nat.add_sub_of_le (Fintype.card_subtype_le q)]
    simp [Rows]
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  calc
    _ ≤ m * (Fintype.card {a // Keep D a ∧ q a} + Fintype.card {a // ¬q a}) :=
        Nat.mul_le_mul_left m h
    _ = m * Fintype.card {a // Keep D a ∧ q a} + Fintype.card {a // ¬q a} +
        (m-1) * Fintype.card {a // ¬q a} := by
          rw [Nat.mul_add,add_assoc,← one_add_mul,Nat.add_sub_cancel' hm]
    _ ≤ Fintype.card {a // q a} + Fintype.card {a // ¬q a} +
        (m-1) * Fintype.card {i : Label L M b m E // high D (gap i)} ^ k :=
          Nat.add_le_add (Nat.add_le_add_right h1 _) (Nat.mul_le_mul_left _ h2)
    _ = _ := by rw [he]


end TruthMines.ModularCorrelation
