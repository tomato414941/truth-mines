-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.LocalOrderLatticeClassification4
public import Mathlib.GroupTheory.Index

/-! # Finite-index ideals and the actual admissible lattice family -/

@[expose] public noncomputable section
set_option autoImplicit false

open Polynomial Set
open scoped Classical Polynomial
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local

namespace TruthMines.Results.GL4BeyondEndoscopy

section Local

variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)] (v : FinPlace ℚ)

local notation "E₀" => monogenicRationalAlgebra4 P
local notation "F" => Place.Completion (Place.fin v)
local notation "W" => Place.Above (algebraMap ℚ E₀) (Place.fin v)
local notation "Z" => (monogenicLocalProductIntegers4 P v)
local notation "R" => AdjoinRoot (monogenicLocalIntegralPoly4 P v)
local notation "e" => (monogenicLocalOrderIntoIntegers4 P v)

@[reducible] local instance localAboveNormedAlgebra4 (w : W) : NormedAlgebra F w.val.Completion :=
  Place.Above.algebra w

/-- Each principal ideal of the maximal product with full support contains
a nonzero scalar ideal from the base valuation ring. -/
theorem exists_scalarIntegralProduct4_dvd (z : Z) (hz : ∀ w : W, z.val w ≠ 0) :
    ∃ b : F, ∃ hb : ‖b‖ ≤ 1, b ≠ 0 ∧ z ∣ scalarIntegralProduct4 P v b hb 1 := by
  have hπ : ‖(v.uniformizer : F)‖ < 1 := by
    rw [v.norm_eq,v.ord_uniformizer,zpow_neg_one]
    exact inv_lt_one_of_one_lt₀ v.one_lt_step
  choose n hn using fun w : W =>
    exists_pow_lt_of_lt_one (norm_pos_iff.mpr (hz w)) hπ
  let N := Finset.univ.sup n
  let b : F := (v.uniformizer : F)^N
  have hb : ‖b‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hπ.le
  have hsmall (w : W) : ‖b‖ < ‖z.val w‖ := by
    rw [norm_pow]
    exact (pow_le_pow_of_le_one (norm_nonneg _) hπ.le
      (Finset.le_sup (f := n) (Finset.mem_univ w))).trans_lt (hn w)
  let y : (w : W) → w.val.Completion := fun w => algebraMap F w.val.Completion b / z.val w
  have hy : y ∈ Z := by
    intro w
    apply (w.val.mem_subring _).mpr
    intro hw
    change ‖algebraMap F w.val.Completion b / z.val w‖ ≤ 1
    rw [norm_div,norm_algebraMap']
    exact (div_le_one (norm_pos_iff.mpr (hz w))).mpr (hsmall w).le
  refine ⟨b,hb,pow_ne_zero _ v.uniformizer.ne_zero,⟨⟨y,hy⟩,?_⟩⟩
  apply Subtype.ext
  funext w
  change algebraMap F w.val.Completion b * 1 =
    z.val w * (algebraMap F w.val.Completion b / z.val w)
  rw [mul_one,mul_comm,div_mul_cancel₀ _ (hz w)]

theorem scalarIntegralProduct4_range_le_of_dvd (a b : F) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (z : Z) (hd : z * scalarIntegralProduct4 P v a ha 1 ∣ scalarIntegralProduct4 P v b hb 1) :
    (scalarIntegralProduct4 P v b hb).range ≤
      (scalarIntegralProduct4 P v a ha).range.map
        ({ toFun := fun x => z*x, map_zero' := mul_zero _,
           map_add' := fun x y => mul_add z x y } : Z →+ Z) := by
  obtain ⟨d,hd⟩ := hd
  rintro _ ⟨x,rfl⟩
  refine ⟨scalarIntegralProduct4 P v a ha (d*x),⟨d*x,rfl⟩,?_⟩
  change z * scalarIntegralProduct4 P v a ha (d*x) = scalarIntegralProduct4 P v b hb x
  rw [scalarIntegralProduct4_mul,←mul_assoc,←scalarIntegralProduct4_mul]
  have hA := scalarIntegralProduct4_mul P v a ha 1 d
  have hB := scalarIntegralProduct4_mul P v b hb 1 x
  rw [one_mul] at hA hB
  rw [hA,←mul_assoc,←hd,←hB]

/-- The actual integral stable lattices all have finite additive index,
without imposing finite index as a separate condition. -/
theorem integralLocalOrderLattice4_finiteQuotient (hP : P.Monic)
    (M : IntegralLocalOrderLattice4 P v hP) : Finite (Z ⧸ M.carrier) := by
  obtain ⟨⟨N,k⟩,rfl⟩ := (integralLocalOrderLatticeEquiv4 P v hP).surjective M
  obtain ⟨a,ha0,ha,hC⟩ := monogenicLocalOrder_hasConductorScalar4 P v hP
  let A := scalarIntegralProduct4 P v a ha
  let z := localProductValuationGenerator4 P v k
  have hz (w : W) : (z*A 1).val w ≠ 0 := by
    apply mul_ne_zero (localProductValuationGenerator4_ne_zero P v k w)
    change (algebraMap F w.val.Completion a)*1 ≠ 0
    rw [mul_one]
    exact map_ne_zero ha0
  obtain ⟨b,hb,hb0,hd⟩ := exists_scalarIntegralProduct4_dvd P v (z*A 1) hz
  let H := (scalarIntegralProduct4 P v b hb).range
  let : Finite (Z ⧸ H) := scalarIntegralProduct4_finiteQuotient P v b hb0 hb
  have hc := normalizedLocalOrderLattice4_containsConductor P v hP a ha hC N
  have hle : H ≤ (valuationMultiplyNormalized4 P v hP N k).carrier :=
    (scalarIntegralProduct4_range_le_of_dvd P v a b ha hb z hd).trans
      (AddSubgroup.map_mono hc)
  let K := (valuationMultiplyNormalized4 P v hP N k).carrier
  have hsub : H ≤ K.comap (AddMonoidHom.id Z) := hle
  exact Finite.of_surjective (QuotientAddGroup.map H K (AddMonoidHom.id Z) hsub)
    (QuotientAddGroup.map_surjective_of_surjective H K (AddMonoidHom.id Z)
      QuotientAddGroup.mk_surjective hsub)

end Local

end TruthMines.Results.GL4BeyondEndoscopy
