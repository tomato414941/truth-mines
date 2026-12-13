module

public import TruthMines.ZetaMultiplicity.DihedralCase
public import TruthMines.ZetaMultiplicity.OppositeGroup
public import TruthMines.ZetaMultiplicity.QuadraticCase
import all TruthMines.ZetaMultiplicity.StronglyReal
import all TruthMines.ZetaMultiplicity.SplitTorus

/-!
# Large subgroups with two independent translations

A subgroup containing two independent translations and moving infinity
becomes a subfield group after changing the origin. A large subgroup
of this form has multiplicity one by the quadratic trace equation.
-/

@[expose] public noncomputable section

open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

theorem Reflected.of_map {G : Type} [Group G] {K : Subgroup G} {e : G →* G}
    (h : Reflected (K.map e)) (hi : Function.Injective e) : Reflected K := by
  intro g
  obtain ⟨_,⟨a,ha,rfl⟩,he⟩ := h (e g)
  exact ⟨a,ha,hi (by simpa only [map_mul,map_one] using he)⟩

namespace Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2] {K : Subgroup SL(2,F)}

private theorem opposite_of_zero (hu : upper 1 1 ∈ K) {g : SL(2,F)} (hg : g ∈ K)
    (hz : g.val 0 0 = 0) (hc : g.val 1 0 ≠ 0) : ∃ t, anti t ∈ K := by
  let v := upper 1 ((g.val 0 0 + g.val 1 1)/g.val 1 0)
  have hv : v ∈ K := trace_ratio hu hg hc
  let j := g*v
  have he : j.val 0 0 = 0 := by
    simp only [j,SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
    simp [v,hz,upper]
  have hf : j.val 1 1 = 0 := by
    simp only [j,SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
    simp [v,upper,hz,mul_div_cancel₀ _ hc,CharTwo.add_self_eq_zero]
  have hh := Odd.det_entries j
  rw [he,zero_mul,zero_sub,CharTwo.neg_eq] at hh
  let t : Fˣ := ⟨j.val 0 1,j.val 1 0,hh,(mul_comm ..).trans hh⟩
  have ht : anti t = j := by
    apply Subtype.ext
    ext a b
    fin_cases a <;> fin_cases b <;> simp [anti, he, hf, t, CharTwo.neg_eq]
  exact ⟨t,ht.symm ▸ (show j ∈ K from K.mul_mem hg hv)⟩

theorem two_translations (hq : Fintype.card F ≤ Nat.card K)
    (hu : upper 1 1 ∈ K) {r : F} (hr : upper 1 r ∈ K) (hn : r ≠ 0) (ho : r ≠ 1)
    {g : SL(2,F)} (hg : g ∈ K) (hc : g 1 0 ≠ 0) : Reflected K := by
  let s := g.val 0 0 / g.val 1 0
  let e := (MulAut.conj (upper (1:Fˣ) s)).toMonoidHom
  have hi : Function.Injective e := (MulAut.conj (upper (1:Fˣ) s)).injective
  let L := K.map e
  have hu' (x : F) (hx : upper 1 x ∈ K) : upper 1 x ∈ L := by
    refine ⟨_,hx,?_⟩
    change upper (1:Fˣ) s * upper 1 x * (upper 1 s)⁻¹ = _
    have hh : upper (1:Fˣ) s * upper 1 x = upper 1 x * upper 1 s := by
      simp [upper_mul,add_comm]
    rw [hh,mul_inv_cancel_right]
  have hz : (e g).val 0 0 = 0 := by
    change (upper (1:Fˣ) s * g * (upper 1 s)⁻¹).val 0 0 = 0
    simp only [upper_inv,SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
    simp [upper,s,div_mul_cancel₀ _ hc,CharTwo.add_self_eq_zero]
  have he : (e g).val 1 0 ≠ 0 := by
    change (upper (1:Fˣ) s * g * (upper 1 s)⁻¹).val 1 0 ≠ 0
    simp only [upper_inv,SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
    simp [upper,hc]
  obtain ⟨t,ht⟩ := opposite_of_zero (hu' 1 hu) (Subgroup.mem_map_of_mem e hg) hz he
  let k := oppositeField (hu' 1 hu) ht
  let : Fintype k := Fintype.ofFinite k
  have hL : L = subfieldGroup k F := opposite_group (hu' 1 hu) ht (hu' _ hr) hn ho
  have hh : Reflected L := by
    rcases subfield_cases k F with h|h
    · rw [← hL,show L = K.map e from rfl, Subgroup.card_map_of_injective hi] at h
      exact False.elim (hq.not_gt h)
    · rwa [hL]
  exact hh.of_map hi

end Split

end TruthMines.ZetaMultiplicity
