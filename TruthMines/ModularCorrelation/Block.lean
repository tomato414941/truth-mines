module

public import TruthMines.ModularCorrelation.Room
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# A block basis with m labels for each common monomial
-/

@[expose] public section

noncomputable section

namespace TruthMines.ModularCorrelation

open Finset

open Module

abbrev Word (L : ℕ) := Finset (Fin L)
abbrev CoreLabel (L M b m : ℕ) := ↥(family L M b) × ZMod m
abbrev Label (L M b m : ℕ) (E : Type) := CoreLabel L M b m ⊕ E

variable {L M b m : ℕ} {E K : Type} [Field K] [NeZero m]

/-- Label zero denotes the constant function, the rest singletons. -/
def flag (K : Type) [Field K] (t r : ZMod m) : K :=
  if t = 0 ∨ t = r then 1 else 0

lemma sum_flag (c : ZMod m → K) (r : ZMod m) :
    ∑ t, c t * flag K t r = c 0 + if r = 0 then 0 else c r := by
  by_cases hr : r = 0
  · subst r
    simp [flag]
  have h (t : ZMod m) :
      c t * flag K t r = (if t = 0 then c t else 0) + (if t = r then c t else 0) := by
    unfold flag
    split_ifs <;> simp_all
  simp [h,hr,sum_add_distrib]

def core (K : Type) [Field K] (i : CoreLabel L M b m) (x : Word L) : K :=
  mono K i.1.val x * flag K i.2 x.card

def vec (v : E → Word L → K) : Label L M b m E → Word L → K :=
  Sum.elim (core K) v

lemma core_independent (hm : 2 ≤ m) (hunit : (m : K) ≠ 0)
    (hL : 2*M + m*(b+1) ≤ L) :
    LinearIndependent K (core K : CoreLabel L M b m → Word L → K) := by
  rw [Fintype.linearIndependent_iff]
  intro c hz
  have eq (r : ZMod m) := common_independent hm hunit hL r
    (fun A => ∑ t, c (A,t) * flag K t r) (by
      intro X hX
      have hh := congrFun hz X
      simp only [Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        core,hX,Pi.zero_apply] at hh
      rw [← hh]
      apply sum_congr rfl
      intro A _
      rw [sum_mul]
      exact sum_congr rfl fun t _ => by ring)
  rintro ⟨A,t⟩
  have h0 := eq 0 A
  rw [sum_flag] at h0
  simp only [ite_true,add_zero] at h0
  by_cases ht : t = 0
  · rwa [ht]
  have h := eq t A
  rwa [sum_flag, h0, zero_add,ite_eq_right ht] at h

lemma extend_block (hm : 2 ≤ m) (hunit : (m : K) ≠ 0)
    (hL : 2*M + m*(b+1) ≤ L) :
    ∃ (E : Type) (_ : Fintype E) (v : E → Word L → K),
      ∃ B : Basis (Label L M b m E) K (Word L → K), ∀ i, B i = vec v i := by
  classical
  let h := core_independent hm hunit hL
  let B := Basis.sumExtend h
  let E := ↥(Basis.sumExtendIndex h)
  have : Finite (CoreLabel L M b m ⊕ E) := Module.Finite.finite_basis B
  have : Finite E := Finite.of_injective
    (Sum.inr : E → CoreLabel L M b m ⊕ E) Sum.inr_injective
  refine ⟨E,Fintype.ofFinite E,fun e => B (.inr e),B,?_⟩
  rintro (i | e)
  · unfold B Basis.sumExtend
    rw [Basis.reindex_apply,Basis.extend_apply_self]
    rfl
  · rfl

end TruthMines.ModularCorrelation
