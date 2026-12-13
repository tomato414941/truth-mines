module

public import TruthMines.ZetaMultiplicity.BorelSize
public import TruthMines.ZetaMultiplicity.TwoTranslations
import all TruthMines.ZetaMultiplicity.StronglyReal
import all TruthMines.ZetaMultiplicity.SplitTorus

/-!
# Large stabilizers in SL₂ in characteristic two

A subgroup of order at least q is either multiplicity-free on cosets
or conjugate to a subgroup containing all translations, strictly
inside the Borel. This uses only trace equations, the action on the
affine line and counting commuting classes.
-/

@[expose] public noncomputable section

open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2] {K : Subgroup SL(2,F)}

omit [Fintype F] in
theorem reflected_borel : Reflected (borel F) := by
  intro g
  by_cases hc : g.val 1 0 = 0
  · obtain ⟨a,ha⟩ := Odd.upper_of_zero hc
    exact ⟨g⁻¹,(borel F).inv_mem ⟨a,_,ha.symm⟩,by simp⟩
  let t := (g.val 0 0 + g.val 1 1) / g.val 1 0
  refine ⟨upper 1 t,⟨1,t,rfl⟩,(involution_iff _).mpr ?_⟩
  simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  simp [upper,t,mul_div_cancel₀ _ hc,add_assoc,CharTwo.add_self_eq_zero]

omit [Fintype F] in
theorem cent_translation {g : SL(2,F)} (hc : Commute (upper 1 1) g) :
    g = upper 1 (g.val 0 1) := by
  have hh (i : Fin 2) := congrArg (fun z : SL(2,F) => z.val 0 i) hc.eq
  simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at hh
  have h₀ : g.val 1 0 = 0 := by simpa [upper] using hh 0
  have h₁ : g.val 1 1 = g.val 0 0 := by
    have he := hh 1
    simp [upper] at he
    rw [add_comm (g.val 0 0)] at he
    exact add_left_cancel he
  have he := Odd.det_entries g
  rw [h₀,mul_zero,sub_zero,h₁,← sq] at he
  have ha : g.val 0 0 = 1 :=
    (eq_or_eq_neg_of_sq_eq_sq _ (1:F) (by simpa using he)).elim id
      (fun h => h.trans (CharTwo.neg_eq _))
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper, h₀, h₁, ha]

private theorem large_moving (hq : Fintype.card F ≤ Nat.card K)
    (hu : upper 1 1 ∈ K) (hn : ¬K ≤ borel F) : Reflected K := by
  obtain ⟨g,hg,hb⟩ := Set.not_subset.mp hn
  have hc : g.val 1 0 ≠ 0 := fun h =>
    let ⟨a,ha⟩ := Odd.upper_of_zero h
    hb ⟨a,_,ha.symm⟩
  let u : K := ⟨upper 1 1,hu⟩
  have he : u ≠ 1 := by
    intro he
    have hh := congrArg (fun z : K => z.val.val 0 1) he
    simp [u, upper] at hh
  have hh : 2 < Nat.card K := by
    let x : K := ⟨g,hg⟩
    have h₁ : x ≠ 1 := fun h => hb ((show g = 1 from congrArg Subtype.val h).symm ▸ (borel F).one_mem)
    have h₂ : x ≠ u := fun h => hb ⟨1,1,congrArg Subtype.val h.symm⟩
    have h := Finset.card_le_univ ({x,u,1} : Finset K)
    simp [h₁,h₂,he] at h
    rw [Nat.card_eq_fintype_card]
    omega
  by_cases hr : ∃ r : F, upper 1 r ∈ K ∧ r ≠ 0 ∧ r ≠ 1
  · obtain ⟨r,hr,h₀,h₁⟩ := hr
    exact two_translations hq hu hr h₀ h₁ hg hc
  apply small_cent_case hq hh (Subtype.ext ((involution_iff _).mpr rfl)) he
  intro a ha
  have ht : a.val = upper 1 (a.val 0 1) := cent_translation (ha.map K.subtype)
  by_cases h₀ : a.val 0 1 = 0
  · exact Or.inl (Subtype.ext (ht.trans (by rw [h₀,upper_one]; rfl)))
  right
  have h₁ : a.val 0 1 = 1 := by
    by_contra h₁
    exact hr ⟨_,ht ▸ a.prop,h₀,h₁⟩
  exact Subtype.ext (ht.trans (by rw [h₁]))

theorem large_subgroups (hq : Fintype.card F ≤ Nat.card K) (hn : ¬ Reflected K) :
    ∃ e : MulAut SL(2,F), Odd.translations F ≤ K.map e.toMonoidHom ∧
      K.map e.toMonoidHom < borel F := by
  have he : ∃ x ∈ K, x ≠ 1 ∧ tr x = 0 := by
    by_contra! h
    exact hn (large_odd hq h)
  obtain ⟨x,hx,h₀,he⟩ := he
  obtain ⟨g,hg⟩ := isConj_iff.mp (single h₀ ((tr_zero _).mp he)).symm
  let e := MulAut.conj g
  let L := K.map e.toMonoidHom
  have hL : ¬ Reflected L := fun h => hn (h.of_map e.injective)
  have hc : Fintype.card F ≤ Nat.card L := by
    rw [show L = K.map e.toMonoidHom from rfl, Subgroup.card_map_of_injective e.injective]
    exact hq
  have hu : upper 1 1 ∈ L := ⟨x,hx,hg⟩
  have hb : L ≤ borel F := by
    by_contra h
    exact hL (large_moving hc hu h)
  exact ⟨e, large_borel hb hc, lt_of_le_of_ne hb (fun h => hL (by change L = borel F at h; rw [h]; exact reflected_borel))⟩

end TruthMines.ZetaMultiplicity.Split
