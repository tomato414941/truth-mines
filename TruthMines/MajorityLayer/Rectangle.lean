module

public import TruthMines.MajorityLayer.Prices
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The two rectangle estimates

Opposite corners having the same labels give a diagonal after two copies.
A sparse set of left index pairs allows a tree with a short horizontal label.
Both estimates tolerate arbitrary coefficients.
-/

@[expose] public section

namespace TruthMines.MajorityLayer

open Fintype

variable {K A B X H E : Type} [Field K]
  [Fintype A] [Fintype B] [Fintype X] [Fintype H] [Fintype E]
  {T : Triangle K} {R : Rectangle K}

noncomputable def crossing (w : A → B → K) (a : A) (b : B) (d : A) (e : B) : K := by
  classical
  exact if a = d ∧ b = e then w a b ^ 2 else 0

omit [Fintype A] [Fintype B] in
lemma crossing_ne (w : A → B → K) (a : A) (b : B) (d : A) (e : B) :
    crossing w a b d e ≠ 0 ↔ (a = d ∧ b = e) ∧ w a b ≠ 0 := by
  classical
  by_cases h : a = d ∧ b = e <;> simp [crossing, h]

omit [Fintype A] [Fintype B] in
private lemma copied_ne (w : A → B → K) (i j l m : A × B) :
    copyEven Prod.fst (copyOdd id (crossing w))
      i j.swap l m.swap ≠ 0 ↔ (i = j ∧ i = l ∧ i = m) ∧ w i.1 i.2 ≠ 0 := by
  classical
  rcases i with ⟨a,b⟩
  rcases j with ⟨a',b'⟩
  rcases l with ⟨a'',b''⟩
  rcases m with ⟨a''',b'''⟩
  simp only [copyEven, copyOdd, Prod.swap_prod_mk, id_eq, Prod.mk.injEq]
  by_cases h : b = b' ∧ b'' = b'
  · rcases h with ⟨rfl,rfl⟩
    by_cases h' : a' = a ∧ a''' = a
    · rcases h' with ⟨rfl,rfl⟩
      simp [crossing_ne]
    · simp [eq_comm]
      grind
  · simp [h]
    grind

theorem crossing_price (laws : PlanarLaws T R) (w : A → B → K)
    (S : Finset (A × B)) (hw : ∀ x ∈ S, w x.1 x.2 ≠ 0) :
    (S.card : ℝ) ^ 322 ≤ R (crossing w) ^ 322 * ((card A : ℝ) * card B) ^ 32 := by
  classical
  let f := crossing w
  let g := copyOdd id f
  let k := copyEven Prod.fst g
  have ho : R g ^ 322 ≤ R f ^ 322 * (card A : ℝ) ^ 32 := by
    apply laws.copy_odd_le id id
    intro a b d e h
    exact ((crossing_ne w a b d e).mp h).1.1
  have he : R k ^ 322 ≤ R g ^ 322 * (card B : ℝ) ^ 32 := by
    apply laws.copy_even_le Prod.fst Prod.fst
    intro a b d e h
    have hf : crossing w a b.1 d e.1 ≠ 0 := by
      intro hn
      apply h
      simp [g, f, copyOdd, hn]
    exact ((crossing_ne w a b.1 d e.1).mp hf).1.2
  have hd : (S.card : ℝ) ≤ R k := by
    rw [← card_coe]
    refine laws.diagonal_le k (fun i : ↥S => i.val) (fun i => i.val.swap)
      (fun i => i.val) (fun i => i.val.swap) ?_
    intro i j l m
    exact (copied_ne w i.val j.val l.val m.val).trans (by
      rw [and_iff_left (hw i.val i.property)]
      simp only [Subtype.ext_iff])
  calc
    _ ≤ R k ^ 322 := pow_le_pow_left₀ (by positivity) hd _
    _ ≤ _ := he.trans (by
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ho (by positivity))

theorem left_price (laws : PlanarLaws T R) (u : H)
    (S : Finset (B × X)) (f : A → B → H × X → E → K)
    (hs : ∀ a b d e, f a b d e ≠ 0 → d.1 = u ∧ (b,d.2) ∈ S) :
    R f ^ 322 ≤ (S.card : ℝ) ^ 288 * ((card X : ℝ) * card E) ^ 34 := by
  classical
  let x (i : ↥S) (l : E) (a : A) := f a i.val.1 (u,i.val.2) l
  let y (i : ↥S) (j : X) (b : B) : K := if (b,j) = i.val then 1 else 0
  let z (j : X) (d : H × X) : K := if d.1 = u then if d.2 = j then 1 else 0 else 0
  let v (l : E) (e : E) : K := if e = l then 1 else 0
  have hnet : f = treeNet x y z v := by
    funext a b d e
    by_cases hu : d.1 = u
    · simp only [treeNet, v, z, ite_eq_left hu, mul_ite, mul_one, mul_zero,
        Fintype.sum_ite_eq]
      by_cases hb : (b,d.2) ∈ S
      · let i : ↥S := ⟨(b,d.2),hb⟩
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
        · simp [x,y,i,← hu]
        · intro j _ hj
          have hn : (b,d.2) ≠ j.val := fun h => hj (Subtype.ext h.symm)
          simp [y, hn]
      · have hf : f a b d e = 0 := by
          by_contra h
          exact hb (hs a b d e h).2
        have hn (j : ↥S) : (b,d.2) ≠ j.val := fun h => hb (h.symm ▸ j.property)
        simp [hf,y,hn]
    · have hf : f a b d e = 0 := by
        by_contra h
        exact hu (hs a b d e h).1
      simp [hf, treeNet, z, hu]
  rw [hnet, ← card_coe S]
  exact laws.tree_le x y z v

end TruthMines.MajorityLayer
