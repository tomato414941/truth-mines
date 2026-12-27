-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.LocalOrderIdealClassification4
public import TruthMines.Core.NumberTheory.Arith.Place.Residue
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-! # Local index contribution of the actual uniformizer valuations -/

@[expose] public noncomputable section
set_option autoImplicit false

open Polynomial Set
open scoped Classical Polynomial BigOperators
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

local instance localProductDVRIndex4 (w : W) : IsDiscreteValuationRing w.val.subring := by
  obtain ⟨z,rfl⟩ := (FinPlace.aboveEquiv (algebraMap ℚ E₀) v).surjective w
  change IsDiscreteValuationRing (integers (Place.fin z.val).Completion)
  infer_instance

local notation "q" => v.asIdeal.absNorm

/-- The true relative inertia degree of the corresponding prime. -/
def localProductInertiaDegree4 (w : W) : ℕ :=
  ((FinPlace.aboveEquiv (algebraMap ℚ E₀) v).symm w).val.relF (algebraMap ℚ E₀)

theorem localProductInertiaDegree4_pos (w : W) :
    0 < localProductInertiaDegree4 P v w :=
  FinPlace.relF_pos _ _

theorem localProductResidueCard_eq4 (w : W) :
    Nat.card (IsLocalRing.ResidueField w.val.subring) =
      q ^ localProductInertiaDegree4 P v w := by
  obtain ⟨u,rfl⟩ := (FinPlace.aboveEquiv (algebraMap ℚ E₀) v).surjective w
  unfold localProductInertiaDegree4
  rw [Equiv.symm_apply_apply]
  change Nat.card (res u.val.place.Completion) = q ^ u.val.relF (algebraMap ℚ E₀)
  rw [u.val.card_res]
  exact FinPlace.absNorm_relF (i := algebraMap ℚ E₀) (v := v) (w := u.val) u.property

/-- The length of a genuine component DVR quotient at a prescribed
uniformizer power gives the exact prime-power index. -/
theorem localProductComponent_quotient_card4 (w : W) (n : ℕ) :
    Nat.card (w.val.subring ⧸ Ideal.span {(localProductUniformizer4 P v w)^n}) =
      q^(localProductInertiaDegree4 P v w*n) := by
  let D := w.val.subring
  let π := localProductUniformizer4 P v w
  let m := IsLocalRing.maximalIdeal D
  have hπ := localProductUniformizer4_irreducible P v w
  have hmax : m = Ideal.span {π} := hπ.maximalIdeal_eq
  have hm : m ≠ ⊥ := by
    rw [hmax]
    exact Ideal.span_singleton_eq_bot.not.mpr hπ.ne_zero
  have hpow : Ideal.span {π^n} = m^n := by
    rw [hmax,Ideal.span_singleton_pow]
  rw [hpow]
  change Submodule.cardQuot (m^n) = _
  rw [cardQuot_pow_of_prime hm,Submodule.cardQuot_apply]
  change (Nat.card (IsLocalRing.ResidueField D))^n = _
  rw [localProductResidueCard_eq4, pow_mul]

/-- Quotient by multiplication by a true uniformizer tuple is the product
of the component DVR quotients. The norm exponents are the actual
inertia degrees, not auxiliary weight parameters. -/
theorem valuationGeneratorMul4_range_index (k : W → ℕ) :
    (valuationGeneratorMul4 P v k).toAddMonoidHom.range.index =
      q ^ (∑ w : W, localProductInertiaDegree4 P v w * k w) := by
  let e := localProductIntegerEquiv4 P v
  let I (w : W) : Ideal w.val.subring := Ideal.span {(localProductUniformizer4 P v w)^k w}
  let f : Z →+ ((w : W) → w.val.subring ⧸ I w) :=
    { toFun := fun x w => Ideal.Quotient.mk (I w) (e x w)
      map_zero' := funext fun w => by simp
      map_add' x y := funext fun w => by simp }
  have hsur : Function.Surjective f := by
    intro y
    choose x hx using fun w : W => Ideal.Quotient.mk_surjective (y w)
    refine ⟨e.symm x,?_⟩
    funext w
    change Ideal.Quotient.mk (I w) (e (e.symm x) w) = y w
    rw [e.apply_symm_apply]
    exact hx w
  let L := (valuationGeneratorMul4 P v k).toAddMonoidHom
  have hker : f.ker = L.range := by
    ext x
    change f x = 0 ↔ x ∈ L.range
    constructor
    · intro hx
      have hm (w : W) : e x w ∈ I w := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        exact congrFun hx w
      choose a ha using fun w : W => Ideal.mem_span_singleton'.mp (hm w)
      refine ⟨e.symm a,?_⟩
      apply e.injective
      change e (localProductValuationGenerator4 P v k * e.symm a) = e x
      rw [map_mul,e.apply_symm_apply]
      funext w
      change (localProductUniformizer4 P v w)^k w * a w = e x w
      rw [mul_comm]
      exact ha w
    · rintro ⟨a,rfl⟩
      funext w
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      change e (localProductValuationGenerator4 P v k * a) w ∈ I w
      rw [map_mul]
      apply Ideal.mem_span_singleton'.mpr
      exact ⟨e a w,mul_comm _ _⟩
  calc
    L.range.index = Nat.card (Z ⧸ f.ker) := by rw [hker]; rfl
    _ = Nat.card ((w : W) → w.val.subring ⧸ I w) :=
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hsur).toEquiv
    _ = ∏ w : W, q^(localProductInertiaDegree4 P v w*k w) := by
      rw [Nat.card_pi]
      apply Finset.prod_congr rfl
      intro w _
      exact localProductComponent_quotient_card4 P v w (k w)
    _ = _ := (Finset.prod_pow_eq_pow_sum _ _ _).symm

end Local

end TruthMines.Results.GL4BeyondEndoscopy
