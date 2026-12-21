module

public import TruthMines.MajorityLayer.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-!
# The two-copy expansion over fields in which two is invertible

Fix the difference u of the two inputs. The product of the signs is now
a linear character in the first input up to a constant. On a translate
of W the possible frequencies form a translate of its annihilator.
-/

@[expose] public section

namespace TruthMines.MajorityLayer

open Fintype Module

variable {K V : Type} [Field K] [AddCommGroup V] [Module Bit V]

lemma bit_cases (t : Bit) : t = 0 ∨ t = 1 :=
  (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) t

lemma double_zero (x : V) : x + x = 0 := by
  have h := congrArg (fun a : Bit => a • x) (CharTwo.add_self_eq_zero (1 : Bit))
  simpa only [add_smul, one_smul, zero_smul] using h

lemma sign_add (K : Type) [Field K] (a b : Bit) :
    sign K (a + b) = sign K a * sign K b := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    simp [sign, CharTwo.add_self_eq_zero]

@[simp] lemma sign_sq (K : Type) [Field K] (a : Bit) : sign K a * sign K a = 1 := by
  rw [← sign_add, CharTwo.add_self_eq_zero]
  simp [sign]

def originShift {p : V → Prop} (hp : Flat p) (a : V) (ha : p a) : Submodule Bit V where
  carrier := {x | p (a + x)}
  zero_mem' := by simpa using ha
  add_mem' := by
    intro x y hx hy
    change p (a + (x + y))
    have h := hp (a+x) a (a+y) hx ha hy
    rw [add_right_comm a x a, double_zero, zero_add, add_left_comm x a y] at h
    exact h
  smul_mem' := by
    intro t x hx
    rcases bit_cases t with rfl | rfl
    · change p (a + (0 : Bit) • x)
      simpa using ha
    · simpa only [one_smul] using hx

lemma mem_originShift {p : V → Prop} (hp : Flat p) (a : V) (ha : p a) (v : V) :
    v + a ∈ originShift hp a ha ↔ p v := by
  change p (a + (v + a)) ↔ p v
  rw [add_left_comm, double_zero, add_zero]

@[instance_reducible] noncomputable def dualFin (V : Type) [AddCommGroup V] [Module Bit V] [Fintype V] :
    Fintype (Dual Bit V) := by
  classical
  exact Fintype.ofInjective (fun l : Dual Bit V => (l : V → Bit)) DFunLike.coe_injective

lemma card_dual [Fintype V] [Fintype (Dual Bit V)] :
    card (Dual Bit V) = card V := by
  rw [Module.card_eq_pow_finrank (K := Bit), Subspace.dual_finrank_eq,
    ← Module.card_eq_pow_finrank (K := Bit)]

abbrev Labels (W : Submodule Bit V) := W × W.dualAnnihilator

lemma card_labels [Fintype V] (W : Submodule Bit V) [Fintype W] [Fintype W.dualAnnihilator] :
    card (Labels W) = card V := by
  rw [card_prod, Module.card_eq_pow_finrank (K := Bit) (V := W),
    Module.card_eq_pow_finrank (K := Bit) (V := W.dualAnnihilator), ← pow_add,
    Subspace.finrank_add_finrank_dualAnnihilator_eq W,
    ← Module.card_eq_pow_finrank (K := Bit) (V := V)]

variable [NeZero (2 : K)]

private lemma size_ne_zero (K : Type) [Field K] [NeZero (2 : K)]
    (V : Type) [AddCommGroup V] [Module Bit V] [Fintype V] : (card V : K) ≠ 0 := by
  rw [Module.card_eq_pow_finrank (K := Bit), ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
  exact pow_ne_zero _ (NeZero.ne _)

lemma annihilator_sum (K : Type) [Field K] [NeZero (2 : K)]
    (W : Submodule Bit V) [Fintype W.dualAnnihilator] (v : V) [Decidable (v ∈ W)] :
    (∑ l : W.dualAnnihilator, sign K (l.val v)) =
      if v ∈ W then (card W.dualAnnihilator : K) else 0 := by
  classical
  split
  next hv =>
    have h (l : W.dualAnnihilator) : l.val v = 0 :=
      (Submodule.mem_dualAnnihilator l.val).mp l.property _ hv
    simp [h, sign]
  next hv =>
    have hn : ¬ ∀ l ∈ W.dualAnnihilator, l v = 0 := by
      rw [← Submodule.mem_dualCoannihilator, Subspace.dualAnnihilator_dualCoannihilator_eq]
      exact hv
    obtain ⟨l,hl⟩ := not_forall.mp hn
    obtain ⟨hl,hne⟩ := not_imp.mp hl
    have e := Equiv.sum_comp (Equiv.addLeft (⟨l,hl⟩ : W.dualAnnihilator))
      (fun j => sign K (j.val v))
    have hsign : sign K (l v) = -1 := ite_eq_right hne
    simp only [Equiv.coe_addLeft, Submodule.coe_add, LinearMap.add_apply, sign_add, hsign,
      neg_one_mul, Finset.sum_neg_distrib] at e
    apply (mul_eq_zero.mp (show (2 : K) * (∑ j : W.dualAnnihilator, sign K (j.val v)) = 0 from
      by rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp e )).resolve_left (NeZero.ne _)

def freq {W : Submodule Bit V} (B : V →ₗ[Bit] Dual Bit V)
    (d : Labels W) : Dual Bit V := B d.1.val + d.2.val

def coeff (W : Submodule Bit V) [Fintype W.dualAnnihilator]
    (a : V) (q : V → Bit) (c : K) (d : Labels W) : K :=
  c^2 * (card W.dualAnnihilator : K)⁻¹ *
    sign K (q d.1.val + q 0 + d.2.val a)

def localEntry (K : Type) [Field K] [DecidableEq V]
    (u : V) (l : Dual Bit V) (v w : V) : K :=
  if w = u + v then sign K (l v) else 0

private theorem sum_fixed {p : V → Prop} (hp : Flat p) {a : V} (ha : p a)
    (W : Submodule Bit V) (he : W = originShift hp a ha)
    [Fintype W.dualAnnihilator] (q : V → Bit) (B : V →ₗ[Bit] Dual Bit V)
    (hB : ∀ x y, q (x + y) = q x + q y + q 0 + B x y)
    (c : K) (u : W) (v : V) :
    (∑ l : W.dualAnnihilator, sign K ((freq B (W := W) (u,l)) v) * coeff W a q c (u,l)) =
      (c * mask K p v * sign K (q v)) * (c * mask K p (u.val + v) * sign K (q (u.val + v))) := by
  classical
  have hm : p (u.val + v) ↔ p v := by
    rw [← mem_originShift hp a ha, ← mem_originShift hp a ha v, ← he, add_assoc,
      W.add_mem_iff_right u.property]
  have hu : v + a ∈ W ↔ p v := by rw [he, mem_originShift hp a ha]
  have hc : (card W.dualAnnihilator : K) ≠ 0 := size_ne_zero K _
  calc
    _ = (c^2 * (card W.dualAnnihilator : K)⁻¹ * sign K (q v) * sign K (q (u.val + v))) *
          ∑ l : W.dualAnnihilator, sign K (l.val (v + a)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [freq, coeff, LinearMap.add_apply, hB, map_add, sign_add]
        have hh := sign_sq K (q v)
        linear_combination -c^2 * (card W.dualAnnihilator : K)⁻¹ * sign K (B u.val v) *
          sign K (l.val v) * sign K (q u.val) * sign K (q 0) * sign K (l.val a) * hh
    _ = _ := by
        rw [annihilator_sum K W]
        by_cases h : p v
        · simp only [ite_eq_left (hu.mpr h), mask, ite_eq_left h, ite_eq_left (hm.mpr h), mul_one]
          field_simp
        · simp [mask, h, hm, hu]

theorem expand_phase [DecidableEq V] {p : V → Prop} (hp : Flat p) {a : V} (ha : p a)
    (W : Submodule Bit V) (he : W = originShift hp a ha)
    [Fintype W] [Fintype W.dualAnnihilator] (q : V → Bit) (B : V →ₗ[Bit] Dual Bit V)
    (hB : ∀ x y, q (x + y) = q x + q y + q 0 + B x y)
    (c : K) (v w : V) :
    (c * mask K p v * sign K (q v)) * (c * mask K p w * sign K (q w)) =
    ∑ d : Labels W, localEntry K d.1.val (freq B d) v w * coeff W a q c d := by
  classical
  rw [Fintype.sum_prod_type]
  by_cases h : w + v ∈ W
  · let u : W := ⟨w + v, h⟩
    have e : w = u.val + v := by change w = w + v + v; rw [add_assoc, double_zero, add_zero]
    rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
    · simp only [localEntry, ite_eq_left e]
      rw [sum_fixed hp ha W he q B hB c u v, ← e]
    · intro i _ hi
      have hn : w ≠ i.val + v := by
        intro eq
        apply hi
        exact Subtype.ext (show i.val = w + v by rw [eq, add_assoc, double_zero, add_zero])
      simp [localEntry, hn]
  · have hz : ¬ (p v ∧ p w) := by
      rintro ⟨hv,hw⟩
      apply h
      rw [he]
      change p (a + (w + v))
      rw [← add_assoc]
      exact hp a w v ha hw hv
    have hn (i : W) : w ≠ i.val + v := by
      intro e
      apply h
      rw [e, add_assoc, double_zero, add_zero]
      exact i.property
    simp only [localEntry, ite_eq_right (hn _), zero_mul, Finset.sum_const_zero]
    by_cases hv : p v
    · have hw : ¬p w := fun e => hz ⟨hv,e⟩
      simp [mask, hw]
    · simp [mask, hv]

end TruthMines.MajorityLayer
