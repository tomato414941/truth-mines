module

public import TruthMines.ZetaMultiplicity.Projection
public import TruthMines.ZetaMultiplicity.SplitTorus
import all TruthMines.ZetaMultiplicity.SplitTorus

/-! # The translation, Borel, split torus and dihedral subgroups of PSL₂ -/

@[expose] public noncomputable section

open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type*} [Field F]

variable (F) in
def translations : Subgroup SL(2,F) where
  carrier := {g | ∃ b, upper 1 b = g}
  one_mem' := ⟨0, upper_one⟩
  mul_mem' := by
    rintro _ _ ⟨b, rfl⟩ ⟨d, rfl⟩
    exact ⟨_, by rw [upper_mul, one_mul]⟩
  inv_mem' := by
    rintro _ ⟨b, rfl⟩
    exact ⟨-b, by rw [upper_inv, inv_one]⟩

def translationsEquiv : F ≃ translations F :=
  Equiv.ofBijective (fun b => ⟨upper 1 b, b, rfl⟩) (by
    constructor
    · intro a b h
      exact (upper_inj (congrArg Subtype.val h)).2
    · rintro ⟨_, a, rfl⟩
      exact ⟨a, rfl⟩)

theorem upper_neg (a : Fˣ) (b : F) : upper (-a) (-b) = -upper a b := by
  apply Subtype.ext
  change (upper (-a) (-b)).val = -(upper a b).val
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper]

theorem upper_neg_one : upper (-1 : Fˣ) 0 = -1 := by
  simpa only [neg_zero, upper_one] using upper_neg (1 : Fˣ) 0

variable (F) in
def U := (translations F).map (proj F)

variable (F) in
def B := (borel F).map (proj F)

variable (F) in
def T := (torus F).map (proj F)

variable (F) in
def D := (dihedral F).map (proj F)

variable [Fintype F]

theorem card_translations (F : Type*) [Field F] [Fintype F] :
    Nat.card (translations F) = Fintype.card F := by
  rw [← Nat.card_congr translationsEquiv, Nat.card_eq_fintype_card]

theorem card_U (hq : Fintype.card F % 4 = 3) : Nat.card (U F) = Fintype.card F := by
  unfold U
  rw [proj_card, card_translations]
  rintro ⟨b, hb⟩
  have he := (upper_inj (hb.trans upper_neg_one.symm)).1
  exact signs_ne hq (congrArg Units.val he.symm)

theorem card_B (hq : Fintype.card F % 4 = 3) :
    2 * Nat.card (B F) = Fintype.card Fˣ * Fintype.card F :=
  (proj_card_double (signs_ne hq) (borel F) ⟨-1, 0, upper_neg_one⟩).trans (card_borel F)

theorem card_D (hq : Fintype.card F % 4 = 3) : Nat.card (D F) = Fintype.card Fˣ := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  exact (proj_card_double (signs_ne hq) (dihedral F) (.inl ⟨-1, upper_neg_one⟩)).trans (card_dihedral F)

end TruthMines.ZetaMultiplicity.Odd
