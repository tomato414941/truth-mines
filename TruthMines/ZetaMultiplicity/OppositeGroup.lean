module

public import TruthMines.ZetaMultiplicity.Opposite
import TruthMines.ZetaMultiplicity.Transvections
import all TruthMines.ZetaMultiplicity.SplitTorus
import Mathlib.Tactic.FieldSimp

/-!
# Recovery of the subfield subgroup

If the field of translations has more than two elements, a nontrivial
diagonal isolates the square of the Weyl parameter in the trace quotient.
This gives the standard Weyl element and hence the whole subfield group.
-/

@[expose] public noncomputable section

open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    {K : Subgroup SL(2,F)} {t : Fˣ} (hu : upper 1 1 ∈ K) (hw : anti t ∈ K)
    {r : F} (hr : upper 1 r ∈ K) (hn : r ≠ 0) (ho : r ≠ 1)

include hu hw hr hn ho

theorem standard_weyl : anti 1 ∈ K := by
  let k := oppositeField hu hw
  let a := Units.mk0 r hn
  have ha := opposite_diag hu hw (a := a) hr
  let g := upper a 0 * (anti t * upper 1 1 * anti t)
  have hg : g ∈ K := K.mul_mem ha (K.mul_mem (K.mul_mem hw hu) hw)
  have he : g.val 1 0 ≠ 0 := by
    simp only [g,SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
    simp [upper,anti]
  have hs : upper 1 ((r^2+1)*(t:F)^2) ∈ K := by
    have hh := trace_ratio hu hg he
    have hu' : (g.val 0 0 + g.val 1 1) / g.val 1 0 = (r^2+1)*(t:F)^2 := by
      simp only [g,SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
      simp [a, upper, anti, CharTwo.neg_eq]
      field_simp
    rwa [hu'] at hh
  have hz : r^2+1 ≠ 0 := by
    intro h
    rw [add_eq_zero_iff_eq_neg,CharTwo.neg_eq] at h
    exact ho ((eq_or_eq_neg_of_sq_eq_sq r 1 (by simpa using h)).elim id
      (fun e => e.trans (CharTwo.neg_eq _)))
  have ht := k.mul_mem (k.inv_mem (k.add_mem (k.pow_mem (show r ∈ k from hr) 2) k.one_mem))
    (show (r^2+1)*(t:F)^2 ∈ k from hs)
  rw [inv_mul_cancel_left₀ hz] at ht
  have hh := K.mul_mem hw (diag_of_square hu hw t ht)
  rwa [anti_upper, mul_inv_cancel] at hh

theorem opposite_card : 2 < Nat.card (oppositeField hu hw) := by
  let k := oppositeField hu hw
  let a : k := ⟨r,hr⟩
  have h₀ : a ≠ 0 := fun h => hn (congrArg Subtype.val h)
  have h₁ : a ≠ 1 := fun h => ho (congrArg Subtype.val h)
  let : Fintype k := Fintype.ofFinite k
  have hh := Finset.card_le_univ ({a,0,1} : Finset k)
  change 2 < Nat.card k
  rw [Nat.card_eq_fintype_card]
  simp [h₀,h₁] at hh
  omega

theorem opposite_group : K = subfieldGroup (oppositeField hu hw) F := by
  let k := oppositeField hu hw
  let : Fintype k := Fintype.ofFinite k
  have hq : 2 < Fintype.card k := by
    rw [← Nat.card_eq_fintype_card]
    exact opposite_card hu hw hr hn ho
  have hle : subfieldGroup k F ≤ K := by
    let i := SpecialLinearGroup.map (n := Fin 2) (algebraMap k F)
    have ht (x : k) : upper 1 x ∈ K.comap i := by
      have hh : i (upper 1 x) = upper 1 (x:F) := by
        apply Subtype.ext
        simp only [i, SpecialLinearGroup.map_apply_coe]
        ext m n
        fin_cases m <;> fin_cases n <;> simp [upper] ; rfl
      rw [Subgroup.mem_comap, hh]
      exact x.prop
    have hh : anti 1 ∈ K.comap i := by
      have he : i (anti 1) = anti 1 := by
        apply Subtype.ext
        simp only [i, SpecialLinearGroup.map_apply_coe]
        ext m n
        fin_cases m <;> fin_cases n <;> simp [anti]
      rw [Subgroup.mem_comap, he]
      exact standard_weyl hu hw hr hn ho
    have he := Odd.generated_by_translations ht hh (by simp [anti])
    rintro _ ⟨g,rfl⟩
    change g ∈ K.comap i
    rw [he]; trivial
  apply le_antisymm _ hle
  apply overgroup_le hle le_rfl hq
  intro b hb
  exact ground_trans (le_refl (subfieldGroup k F)) ⟨b,hb⟩

end TruthMines.ZetaMultiplicity.Split
