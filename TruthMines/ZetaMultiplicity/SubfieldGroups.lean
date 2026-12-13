module

public import TruthMines.ZetaMultiplicity.TraceExtraction
public import TruthMines.ZetaMultiplicity.RankTwo
import all TruthMines.ZetaMultiplicity.SplitTorus

/-!
# Subfield subgroups in characteristic two

The translations in an overgroup of a subfield subgroup are closed
under scaling by the ground field. If the ground field has more than
two elements, trace extraction therefore recovers the ratio of each
diagonal entry to the lower left entry.
-/

@[expose] public noncomputable section

open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def subfieldGroup (k F : Type) [Field k] [Field F] [Algebra k F] : Subgroup SL(2,F) :=
  (SpecialLinearGroup.map (n := Fin 2) (algebraMap k F)).range

theorem mem_subfieldGroup {g : SL(2,F)} :
    g ∈ subfieldGroup k F ↔ ∀ i j, ∃ t : k, algebraMap k F t = g i j := by
  constructor
  · rintro ⟨a,rfl⟩ i j
    exact ⟨a i j,rfl⟩
  intro h
  choose a ha using h
  let A : Matrix (Fin 2) (Fin 2) k := a
  have he : (algebraMap k F).mapMatrix A = g.val := Matrix.ext ha
  have hd : A.det = 1 := by
    apply (algebraMap k F).injective
    rw [RingHom.map_det, map_one]
    change ((algebraMap k F).mapMatrix A).det = 1
    rw [he, g.property]
  exact ⟨⟨A,hd⟩, Subtype.ext he⟩

theorem card_subfieldGroup [Fintype k] :
    Nat.card (subfieldGroup k F) =
      Fintype.card k * (Fintype.card k - 1) * (Fintype.card k + 1) := by
  have he : Function.Injective (SpecialLinearGroup.map (n := Fin 2) (algebraMap k F)) := by
    intro g h he
    exact Subtype.ext (Matrix.ext (fun i j => (algebraMap k F).injective
      (congrArg (fun x : SL(2,F) => x.val i j) he)))
  rw [subfieldGroup, ← Nat.card_congr (MonoidHom.ofInjective he).toEquiv, card_SL₂]

variable {K : Subgroup SL(2,F)} (hk : subfieldGroup k F ≤ K)

include hk

theorem ground_upper (a : kˣ) (b : k) :
    upper (Units.map (algebraMap k F).toMonoidHom a) (algebraMap k F b) ∈ K := by
  apply hk
  refine ⟨upper a b, ?_⟩
  apply Subtype.ext
  rw [SpecialLinearGroup.map_apply_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper]

theorem ground_trans (b : k) : upper 1 (algebraMap k F b) ∈ K := by
  simpa using ground_upper hk 1 b

theorem ground_weyl : anti 1 ∈ K := by
  apply hk
  refine ⟨anti 1, ?_⟩
  apply Subtype.ext
  rw [SpecialLinearGroup.map_apply_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [anti]

omit hk in
theorem trans_scale {a : Fˣ} (ha : upper a 0 ∈ K) {b : F} (hb : upper 1 b ∈ K) :
    upper 1 ((a : F)^2 * b) ∈ K := by
  have he := K.mul_mem (K.mul_mem ha hb) (K.inv_mem ha)
  rw [upper_inv, upper_mul, upper_mul, inv_inv, mul_one, mul_inv_cancel] at he
  simpa [sq, mul_assoc, mul_comm, mul_left_comm] using he

variable [Fintype k] [CharP k 2]

theorem ground_scale (a : k) {b : F} (hb : upper 1 b ∈ K) :
    upper 1 (algebraMap k F a * b) ∈ K := by
  by_cases ha : a = 0
  · simp [ha,upper_one]
  have hs : Function.Surjective (fun t : k => t^2) := by
    apply Finite.surjective_of_injective
    intro x y he
    exact (eq_or_eq_neg_of_sq_eq_sq x y he).elim id (fun e => e.trans (CharTwo.neg_eq _))
  obtain ⟨r, hr⟩ := hs a
  change r^2 = a at hr
  have hn : r ≠ 0 := fun h => ha (by rw [← hr, h, zero_pow (by decide : 2 ≠ 0)])
  have ht := ground_upper hk (Units.mk0 r hn) 0
  rw [map_zero] at ht
  rw [← hr, map_pow]
  exact trans_scale ht hb

variable [Fintype F] [CharP F 2] (hq : 2 < Fintype.card k)

include hq

theorem left_ratio {g : SL(2,F)} (hg : g ∈ K) (hc : g 1 0 ≠ 0) :
    upper 1 (g 0 0 / g 1 0) ∈ K := by
  have hu : 1 < Fintype.card kˣ := by rw [Fintype.card_units]; omega
  let : Nontrivial kˣ := Fintype.one_lt_card_iff_nontrivial.mp hu
  obtain ⟨r, hr⟩ := exists_ne (1 : kˣ) (α := kˣ)
  let a := Units.map (algebraMap k F).toMonoidHom r
  have hd : upper a 0 ∈ K := by simpa [a] using ground_upper hk r 0
  have ht : upper (1 : Fˣ) 1 ∈ K := by simpa using ground_trans hk 1
  have hv := trace_ratio ht hg hc
  have hl (j : Fin 2) : (upper a 0 * g).val 1 j = (a : F)⁻¹ * g 1 j := by
    change ((upper a 0).val * g.val) 1 j = _
    simp [Matrix.mul_apply, Fin.sum_univ_two, upper]
  have hu : (upper a 0 * g).val 0 0 = (a : F) * g 0 0 := by
    change ((upper a 0).val * g.val) 0 0 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two, upper]
  have he := trace_ratio ht (K.mul_mem hd hg) (by rw [hl]; exact mul_ne_zero (by simp) hc)
  rw [hl, hl, hu] at he
  have hs : upper 1 (algebraMap k F ((r : k)^2 - 1) * (g 0 0 / g 1 0)) ∈ K := by
    have hm := K.mul_mem he (K.inv_mem hv)
    rw [upper_inv, upper_mul, inv_one, mul_one, inv_one, Units.val_one, one_mul, mul_one] at hm
    rw [map_sub, map_pow, map_one]
    change upper 1 (((a : F)^2 - 1) * _) ∈ K
    have hcalc : ((a : F)^2 - 1) * (g 0 0 / g 1 0) =
        -((g 0 0 + g 1 1) / g 1 0) +
        ((a : F)*g 0 0 + (a : F)⁻¹ * g 1 1) / ((a : F)⁻¹ * g 1 0) := by
      field_simp
      ring
    rwa [hcalc]
  have hn : (r : k)^2 - 1 ≠ 0 := by
    intro hz
    obtain hr'|hr' := eq_or_eq_neg_of_sq_eq_sq (r : k) 1 (by simpa using sub_eq_zero.mp hz)
    · exact hr (Units.ext hr')
    · exact hr (Units.ext (hr'.trans (CharTwo.neg_eq _)))
  have hh := ground_scale hk (((r : k)^2-1)⁻¹) hs
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul] at hh

end TruthMines.ZetaMultiplicity.Split
