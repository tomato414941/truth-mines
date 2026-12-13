module

public import TruthMines.ZetaMultiplicity.Cosets
public import TruthMines.ZetaMultiplicity.TraceZero
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# An involution class in the projective special linear group

The projective images of three trace-zero matrices form the three
nonidentity elements of a Klein four subgroup. This gives an integral
relation between the regular permutation character and the conjugacy
class of an involution.
-/

@[expose] public noncomputable section

open Matrix Finset
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

variable {G : Type*} [Group G] [Finite G]

theorem four_group {x y : G} (hx : x ≠ 1) (hs : x * x = 1)
    (hy : IsConj x y) (hz : IsConj x (x*y)) :
    ∃ V : Subgroup G, (∀ a, a ∈ V ↔ a = 1 ∨ a = x ∨ a = y ∨ a = x*y) ∧
      Nat.card V = 4 ∧ ∀ g : G, transporters g 1 + 3 * transporters g x = 4 * fixed g V := by
  have inv {a : G} (h : IsConj x a) : a⁻¹ = a := by
    have hh := IsConj.pow 2 h
    rw [sq, sq, hs, isConj_one_right] at hh
    exact inv_eq_of_mul_eq_one_right hh
  have ix : x⁻¹ = x := inv (.refl _)
  have iy := inv hy
  have iz := inv hz
  have comm : y*x = x*y := by simpa only [_root_.mul_inv_rev, ix, iy] using iz
  have sy := inv_mul_cancel y
  rw [iy] at sy
  have sz := inv_mul_cancel (x*y)
  rw [iz] at sz
  have xz : x*(x*y) = y := by rw [← mul_assoc, hs, one_mul]
  have zy : x*y*y = x := by rw [mul_assoc, sy, mul_one]
  have yz : y*(x*y) = x := by rw [← mul_assoc, comm, zy]
  have zx : x*y*x = y := by rw [mul_assoc, comm, xz]
  let V : Subgroup G :=
    { carrier := {a | a = 1 ∨ a = x ∨ a = y ∨ a = x*y}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro _ _ (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
          simp [hs, sy, sz, comm, xz, zy, yz, zx]
      inv_mem' := by
        rintro _ (rfl | rfl | rfl | rfl) <;> simp [ix, iy, iz] }
  have ny : y ≠ 1 := fun h => hx (isConj_one_left.mp (h ▸ hy))
  have nz : x*y ≠ 1 := fun h => hx (isConj_one_left.mp (h ▸ hz))
  have ne : x ≠ y := by rintro rfl; exact nz hs
  have nxz : x ≠ x*y := by simpa using ny
  have nyz : y ≠ x*y := by simpa using hx
  let e : Fin 4 ≃ V :=
    Equiv.ofBijective ![⟨1, V.one_mem⟩, ⟨x, Or.inr (Or.inl rfl)⟩,
      ⟨y, Or.inr (Or.inr (Or.inl rfl))⟩, ⟨x*y, Or.inr (Or.inr (Or.inr rfl))⟩] (by
        constructor
        · intro i j h
          replace h := congrArg Subtype.val h
          fin_cases i <;> fin_cases j <;>
            first | rfl | exact (hx h).elim | exact (ny h).elim | exact (nz h).elim
                  | exact (ne h).elim | exact (nxz h).elim | exact (nyz h).elim
                  | exact (hx h.symm).elim | exact (ny h.symm).elim | exact (nz h.symm).elim
                  | exact (ne h.symm).elim | exact (nxz h.symm).elim | exact (nyz h.symm).elim
        · rintro ⟨a, ha⟩
          rcases ha with rfl | rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩)
  let : Fintype V := Fintype.ofFinite V
  refine ⟨V, fun a => Iff.rfl, (Nat.card_congr e.symm).trans (Nat.card_fin 4), fun g => ?_⟩
  have hh := sum_transporters g V
  rw [← Nat.card_congr e, Nat.card_fin, ← Equiv.sum_comp e, Fin.sum_univ_four] at hh
  change transporters g 1 + transporters g x + transporters g y + transporters g (x*y) = _ at hh
  rw [← transporters_conj g hy, ← transporters_conj g hz] at hh
  rw [← hh]
  ring

variable {F : Type*} [Field F]

variable (F) in
def proj : SL(2, F) →* PSL(2, F) := QuotientGroup.mk' _

theorem proj_neg_one : proj F (-1) = 1 := by
  apply (QuotientGroup.eq_one_iff _).mpr
  exact Subgroup.mem_center_iff.mpr (fun x => by simp)

theorem proj_neg (g : SL(2, F)) : proj F (-g) = proj F g := by
  rw [← neg_one_mul, map_mul, proj_neg_one, one_mul]

theorem proj_J_ne_one : proj F (J F) ≠ 1 := by
  intro h
  have hz : J F ∈ Subgroup.center SL(2, F) := (QuotientGroup.eq_one_iff _).mp h
  have he := SpecialLinearGroup.scalar_eq_self_of_mem_center hz 0
  have := congrArg (fun m : Matrix (Fin 2) (Fin 2) F => m 0 1) he
  simp [J, form] at this

theorem proj_J_mul : proj F (J F) * proj F (J F) = 1 := by
  have hs : J F * J F = -1 := by
    apply Subtype.ext
    change (J F).val * (J F).val = (-1 : SL(2,F)).val
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, form]
  rw [← map_mul, hs, proj_neg_one]

theorem klein [Fintype F] (hq : Fintype.card F % 4 = 3) :
    ∃ V : Subgroup PSL(2, F), ∀ g : PSL(2, F),
      transporters g 1 + 3 * transporters g (proj F (J F)) = 4 * fixed g V := by
  obtain ⟨a, b, hab⟩ := squares hq (-1)
  have he : a^2 + b*b = -1 := by rwa [← sq]
  have hw : b^2 + (-a)*(-a) = -1 := by rw [neg_mul_neg, ← sq, add_comm, hab]
  have hh : J F * form a b b he = form b (-a) (-a) hw := by
    apply Subtype.ext
    change (J F).val * (form a b b he).val = (form b (-a) (-a) hw).val
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, form]
  obtain ⟨V, _, _, hV⟩ := four_group proj_J_ne_one proj_J_mul
    ((proj F).map_isConj (form_conj hq he)) (by
      rw [← map_mul, hh]
      exact (proj F).map_isConj (form_conj hq hw))
  exact ⟨V, hV⟩

end TruthMines.ZetaMultiplicity.Odd
