module

public import TruthMines.ZetaMultiplicity.MappedCosets
public import TruthMines.ZetaMultiplicity.ProjectiveSubgroups
import all TruthMines.ZetaMultiplicity.SplitTorus

/-!
# A permutation identity for every subgroup of the split torus

Adjoin translations to a subgroup C of the projective diagonal group.
In each nonidentity coset of the translations every element is conjugate
to its diagonal part. The identity coset gives the entire correction,
independently of C.
-/

@[expose] public noncomputable section

open Matrix Finset
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type*} [Field F]

theorem proj_eq_iff {a b : SL(2,F)} :
    proj F a = proj F b ↔ a = b ∨ a = -b := by
  constructor
  · intro h
    have hh : a * b⁻¹ ∈ (proj F).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
    rcases proj_ker.mp hh with he | he
    · exact .inl (mul_inv_eq_one.mp he)
    · exact .inr (by simpa using (mul_inv_eq_iff_eq_mul.mp he))
  · rintro (rfl | rfl)
    · rfl
    · exact proj_neg _

def diagHom (F : Type*) [Field F] : Fˣ →* PSL(2,F) where
  toFun a := proj F (upper a 0)
  map_one' := by rw [upper_one, map_one]
  map_mul' := by
    intro x y
    rw [← map_mul, upper_mul, mul_zero, zero_mul, add_zero]

theorem diag_range (F : Type*) [Field F] : (diagHom F).range = T F := by
  ext g
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨upper a 0, ⟨a, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩

def tr (x : F) : PSL(2,F) := proj F (upper 1 x)

theorem tr_zero : tr (0 : F) = 1 := by rw [tr, upper_one, map_one]

theorem tr_mul (x y : F) : tr x * tr y = tr (x+y) := by
  simp [tr, ← map_mul, upper_mul, add_comm]

theorem tr_mem_torus {x : F} (h : tr x ∈ T F) : x = 0 := by
  obtain ⟨_, ⟨a, rfl⟩, he⟩ := h
  rcases proj_eq_iff.mp he.symm with hh | hh
  · exact (upper_inj hh).2
  · rw [← upper_neg, neg_zero] at hh
    exact (upper_inj hh).2

theorem tr_injective : Function.Injective (tr (F := F)) := by
  intro x y h
  apply sub_eq_zero.mp
  apply tr_mem_torus
  rw [sub_eq_add_neg, ← tr_mul, h, tr_mul, add_neg_cancel, tr_zero]
  exact (T F).one_mem

def trEquiv (F : Type*) [Field F] : F ≃ U F :=
  Equiv.ofBijective (fun x => ⟨tr x, upper 1 x, ⟨x, rfl⟩, rfl⟩) (by
    constructor
    · exact fun _ _ he => tr_injective (congrArg Subtype.val he)
    · rintro ⟨_, _, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩)

def affine (C : Subgroup PSL(2,F)) : Subgroup PSL(2,F) where
  carrier := {g | ∃ a b, diagHom F a ∈ C ∧ proj F (upper a b) = g}
  one_mem' := ⟨1, 0, by rw [map_one]; exact C.one_mem, by rw [upper_one, map_one]⟩
  mul_mem' := by
    rintro _ _ ⟨a, b, ha, rfl⟩ ⟨c, d, hc, rfl⟩
    rw [← map_mul, upper_mul]
    exact ⟨_, _, by rw [map_mul]; exact C.mul_mem ha hc, rfl⟩
  inv_mem' := by
    rintro _ ⟨a, b, ha, rfl⟩
    rw [← map_inv, upper_inv]
    exact ⟨_, _, by rw [map_inv]; exact C.inv_mem ha, rfl⟩

theorem diag_tr (a : Fˣ) (b : F) :
    diagHom F a * tr b = proj F (upper a (a*b)) := by
  change proj F (upper a 0) * proj F (upper 1 b) = _
  rw [← map_mul, upper_mul, mul_one, zero_mul, add_zero]

variable {C : Subgroup PSL(2,F)} (hc : C ≤ T F)

private def affineEquiv : C × F ≃ affine C :=
  Equiv.ofBijective (fun x => ⟨x.1.val * tr x.2, by
    obtain ⟨c, b⟩ := x
    obtain ⟨a, ha⟩ : c.val ∈ (diagHom F).range := (diag_range F).symm ▸ hc c.property
    change c.val * tr b ∈ affine C
    rw [← ha, diag_tr]
    exact ⟨a, _, ha.symm ▸ c.property, rfl⟩⟩) (by
      constructor
      · rintro ⟨a, b⟩ ⟨c, d⟩ he
        replace he : a.val * tr b = c.val * tr d := congrArg Subtype.val he
        have h : tr (b + -d) ∈ T F := by
          have h' := congrArg (· * tr (-d)) he
          rw [mul_assoc, mul_assoc, tr_mul, tr_mul, add_neg_cancel, tr_zero, mul_one] at h'
          rw [← inv_mul_eq_iff_eq_mul.mpr h'.symm]
          exact (T F).mul_mem ((T F).inv_mem (hc a.property)) (hc c.property)
        obtain rfl : b = d := sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact tr_mem_torus h)
        exact Prod.ext (Subtype.ext (mul_right_cancel he)) rfl
      · rintro ⟨_, a, b, ha, rfl⟩
        refine ⟨(⟨diagHom F a, ha⟩, ↑a⁻¹*b), Subtype.ext ?_⟩
        change diagHom F a * tr _ = _
        rw [diag_tr, ← mul_assoc, Units.mul_inv, one_mul])

private theorem diag_conj {g : PSL(2,F)} (hg : g ∈ T F) (hn : g ≠ 1) (x : F) :
    IsConj (g * tr x) g := by
  rw [← diag_range] at hg
  obtain ⟨a, rfl⟩ := hg
  rw [diag_tr]
  apply (proj F).map_isConj
  apply conj_upper
  · exact fun e => hn (by rw [e, map_one])
  · rintro rfl
    exact hn (by change proj F (upper (-1) 0) = _; rw [upper_neg_one, proj_neg_one])

variable [Fintype F]

theorem card_translations_image (F : Type*) [Field F] [Fintype F] :
    Nat.card (U F) = Fintype.card F :=
  (Nat.card_congr (trEquiv F).symm).trans Nat.card_eq_fintype_card

include hc in
theorem affine_relation (x : PSL(2,F)) :
    Nat.card C * fixed x C + fixed x (U F) =
      1 * fixed x ⊥ + Nat.card C * fixed x (affine C) := by
  have he := sum_transporters x (affine C)
  rw [← Nat.card_congr (affineEquiv hc), Nat.card_prod, Nat.card_eq_fintype_card (α := F),
    ← Equiv.sum_comp (affineEquiv hc), Fintype.sum_prod_type] at he
  change (∑ c : C, ∑ b : F, transporters x (c.val * tr b)) = _ at he
  have ht := sum_transporters x (U F)
  rw [card_translations_image, ← Equiv.sum_comp (trEquiv F)] at ht
  change (∑ b : F, transporters x (tr b)) = _ at ht
  apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := F))
  rw [mul_add, mul_add, mul_left_comm (Fintype.card F) (Nat.card C) (fixed x (affine C)),
    ← mul_assoc (Nat.card C), ← he, ← ht,
    ← sum_transporters, mul_sum, ← add_sum_erase _ _ (mem_univ (1 : C)),
    ← add_sum_erase _ (fun c : C => ∑ b : F, transporters x (c.val * tr b))
      (mem_univ (1 : C)), Subgroup.coe_one, transporters_one, one_mul]
  have hs : ∑ c ∈ univ.erase (1 : C), ∑ b : F, transporters x (c.val * tr b) =
      ∑ c ∈ univ.erase (1 : C), Fintype.card F * transporters x c.val := by
    refine sum_congr rfl fun c hc' => ?_
    have hn : c.val ≠ 1 := fun h => (mem_erase.mp hc').1 (Subtype.ext h)
    simp [fun b => transporters_conj x (diag_conj (hc c.property) hn b)]
  simp only [hs, one_mul]
  omega

end TruthMines.ZetaMultiplicity.Odd
