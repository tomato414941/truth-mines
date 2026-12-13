module

public import TruthMines.ZetaMultiplicity.CentralSize
import all TruthMines.ZetaMultiplicity.SplitTorus
import Mathlib.Tactic.FieldSimp

/-!
# Large subgroups of the Borel

On the affine line, an element other than a translation has one fixed
point. For a subgroup K the fixed point sum is q + |K| − |K ∩ U|.
If |K| ≥ q this is less than 2|K|, so the orbit count forces U ≤ K.
-/

@[expose] public noncomputable section

open Finset MulAction
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2] {K : Subgroup SL(2,F)}

omit [Fintype F] [CharP F 2] in
private def aff (g : SL(2,F)) (x : F) := (g 0 0)^2*x + g 0 0*g 0 1

@[instance_reducible]
private def affineAction (hb : K ≤ borel F) : MulAction K F where
  smul g := aff g.val
  one_smul x := by change aff 1 x = x; simp [aff]
  mul_smul := by
    rintro ⟨g,hg⟩ ⟨u,hu⟩ x
    obtain ⟨a,b,rfl⟩ := hb hg
    obtain ⟨c,d,rfl⟩ := hb hu
    change aff (upper a b * upper c d) x = aff (upper a b) (aff (upper c d) x)
    rw [upper_mul]
    simp [aff, upper]
    field_simp
    ring

private theorem fixed_affine (hb : K ≤ borel F) (g : K) :
    let := affineAction hb
    Fintype.card (fixedBy F g) + (if g.val ∈ Odd.translations F then 1 else 0) =
      (if g = 1 then Fintype.card F else 0) + 1 := by
  intro this
  by_cases hn : g = 1
  · subst g
    simp only [Subgroup.coe_one, Subgroup.one_mem, ↓reduceIte]
    exact congrArg (· + 1) (Fintype.card_congr
       (Equiv.subtypeUnivEquiv fun _ => mem_fixedBy.mpr (one_smul ..)))
  rw [ite_eq_right hn, zero_add]
  obtain ⟨a,b,hg⟩ := hb g.prop
  have he (x : F) : x ∈ fixedBy F g ↔ (a:F)^2*x+(a:F)*b=x := by
    rw [mem_fixedBy]
    change (g.val 0 0)^2*x + g.val 0 0*g.val 0 1 = x ↔ _
    rw [← hg]
    rfl
  by_cases ha : a = 1
  · subst a
    rw [ite_eq_left (show g.val ∈ Odd.translations F from ⟨b,hg⟩), add_eq_right]
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun x => hn ?_⟩
    have hu := (he x).mp x.prop
    have hz : b = 0 := by simpa using hu
    exact Subtype.ext (hg.symm.trans (by rw [hz,upper_one]; rfl))
  have hna : g.val ∉ Odd.translations F := by
    rintro ⟨c,hc⟩
    exact ha (upper_inj (hg.trans hc.symm)).1
  rw [ite_eq_right hna, add_zero, Fintype.card_eq_one_iff]
  have hd : 1 - (a:F)^2 ≠ 0 := by
    intro e
    obtain h|h := eq_or_eq_neg_of_sq_eq_sq (a:F) 1 (by simpa using (sub_eq_zero.mp e).symm)
    · exact ha (Units.ext h)
    · exact ha (Units.ext (h.trans (CharTwo.neg_eq _)))
  refine ⟨⟨a*b/(1-(a:F)^2),(he _).mpr ?_⟩,?_⟩
  · field_simp
    ring
  intro x
  apply Subtype.ext
  exact (eq_div_iff hd).mpr (by
    have hx := (he x).mp x.prop
    linear_combination -hx)

theorem large_borel (hb : K ≤ borel F) (hq : Fintype.card F ≤ Nat.card K) :
    Odd.translations F ≤ K := by
  let := affineAction hb
  let Ω := Quotient (orbitRel K F)
  let := Fintype.ofFinite Ω
  let S := {g : K // g.val ∈ Odd.translations F}
  have hh : Fintype.card Ω * Fintype.card K + Fintype.card S =
      Fintype.card F + Fintype.card K := by
    have he := sum_congr (s₁ := (univ : Finset K)) rfl (fun g _ => fixed_affine hb g)
    rw [sum_add_distrib, sum_add_distrib, sum_card_fixedBy_eq_card_orbits_mul_card_group,
      sum_boole] at he
    simpa [S, Ω, Fintype.card_subtype] using he
  have hn : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨⟨1,Subgroup.one_mem _⟩⟩
  rw [Nat.card_eq_fintype_card] at hq
  have ho : Fintype.card Ω ≤ 1 := by
    by_contra! h
    have := Nat.mul_le_mul_right (Fintype.card K) (show 2 ≤ Fintype.card Ω by omega)
    omega
  let f : S → Odd.translations F := fun g => ⟨g.val.val, g.prop⟩
  have hi : Function.Injective f := fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun t : Odd.translations F => t.val) he))
  have hs : Function.Surjective f := by
    refine ((Fintype.bijective_iff_injective_and_card f).mpr ?_).2
    have h := Nat.mul_le_mul_right (Fintype.card K) ho
    have hc : Fintype.card (Odd.translations F) = Fintype.card F := by
      rw [← Nat.card_eq_fintype_card, Odd.card_translations]
    have := Fintype.card_le_of_injective f hi
    exact ⟨hi,by omega⟩
  intro g hg
  obtain ⟨y,hy⟩ := hs ⟨g,hg⟩
  exact (show y.val.val = g from congrArg Subtype.val hy) ▸ y.val.prop

end TruthMines.ZetaMultiplicity.Split
