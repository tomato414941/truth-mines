-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.LocalOrderCoefficientSeries4

/-! # Cofinite equality with the actual maximal local order

A single nonzero integer clears the genuinely integral global basis
in the monogenic power basis. At every finite prime outside its
support, the completed monogenic order contains the dense global
integer image and is the entire product of local integer rings. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Polynomial Set NumberField
open scoped Classical Polynomial BigOperators Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local

namespace TruthMines.Results.GL4BeyondEndoscopy

section Global

variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)]

local notation "E₀" => monogenicRationalAlgebra4 P
local notation "A" => 𝓞 E₀

private theorem finiteRatFamily_clearDenominators4 {ι : Type*} [Fintype ι]
    (r : ι → ℚ) : ∃ D : ℕ, 0 < D ∧
      ∀ i, (D : ℚ)*r i ∈ Set.range (algebraMap ℤ ℚ) := by
  let D := ∏ i, (r i).den
  refine ⟨D,Finset.prod_pos (fun i _ => (r i).den_pos),?_⟩
  intro i
  obtain ⟨t,ht⟩ := Finset.dvd_prod_of_mem (fun j => (r j).den) (Finset.mem_univ i)
  let x := r i
  have he : (x.den : ℚ)*x = x.num := by rw [mul_comm,x.mul_den_eq_num]
  refine ⟨(t : ℤ)*x.num,?_⟩
  calc
    _ = (t : ℚ)*(x.num : ℚ) := by simp
    _ = (t : ℚ)*((x.den : ℚ)*x) := by rw [he]
    _ = (D : ℚ)*r i := by
      rw [show D = x.den*t from ht,Nat.cast_mul]
      change _ = (x.den : ℚ)*t*x
      ring

/-- A global denominator works for every integer of the actual
number field, not just for the chosen field generator. -/
theorem monogenicGlobalIntegerDenominator4 (hP : P.Monic) :
    ∃ D : ℕ, 0 < D ∧ ∀ x : A,
      (D : ℚ) • (algebraMap A E₀ x) ∈ Set.range (monogenicRatEmbed4 P) := by
  let b := monogenicMappedBasis4 (algebraMap ℤ ℚ) P hP
  let d := RingOfIntegers.basis E₀
  let I := Module.Free.ChooseBasisIndex ℤ A
  let : Fintype I := Fintype.ofFinite I
  let r (i : I) (j : Fin P.natDegree) := b.repr (algebraMap A E₀ (d i)) j
  obtain ⟨D,hD,hcoord⟩ := finiteRatFamily_clearDenominators4
    (fun u : I × Fin P.natDegree => r u.1 u.2)
  have hmem (i : I) :
      (D : ℚ) • (algebraMap A E₀ (d i)) ∈ Set.range (monogenicRatEmbed4 P) := by
    apply (monogenicBaseMap4_mem_range_iff (algebraMap ℤ ℚ) P hP _).mpr
    intro j
    rw [map_smul,Finsupp.smul_apply,smul_eq_mul]
    exact hcoord (i,j)
  choose u hu using hmem
  refine ⟨D,hD,fun x => ?_⟩
  have hx : ∑ i : I, (d.repr x i) • algebraMap A E₀ (d i) = algebraMap A E₀ x := by
    simpa only [map_sum,map_zsmul] using
      (congrArg (algebraMap A E₀) (d.sum_repr x))
  refine ⟨∑ i : I, (d.repr x i) • u i,?_⟩
  rw [map_sum]
  simp_rw [map_zsmul,hu]
  rw [←hx,smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact smul_comm _ _ _

end Global

section Local

variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)] (v : FinPlace ℚ)

local notation "E₀" => monogenicRationalAlgebra4 P
local notation "A" => 𝓞 E₀
local notation "F" => Place.Completion (Place.fin v)
local notation "O" => integers F
local notation "W" => Place.Above (algebraMap ℚ E₀) (Place.fin v)
local notation "Z" => monogenicLocalProductIntegers4 P v

@[reducible] local instance localGoodAboveNormedAlgebra4 (w : W) :
    NormedAlgebra F w.val.Completion := Place.Above.algebra w
@[reducible] local instance localGoodProductAlgebra4 :
    Algebra F (monogenicLocalProduct4 P v) :=
  inferInstanceAs (Algebra F ((w : W) → w.val.Completion))

/-- The actual diagonal into the completed étale product. -/
def monogenicGlobalToLocalProduct4 : E₀ →+* monogenicLocalProduct4 P v :=
  RingHom.pi fun w => algebraMap E₀ w.val.Completion

/-- The relevant diagonal polynomial-order map agrees with its
canonical completed-order extension on the root and on all scalars. -/
theorem monogenicGlobalToLocalProduct4_comp :
    (monogenicGlobalToLocalProduct4 P v).comp (monogenicRatEmbed4 P) =
      (monogenicLocalOrderEmbed4 P v).comp
        (monogenicBaseMap4 (algebraMap ℤ O) P) := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro r
    funext w
    change algebraMap E₀ w.val.Completion (monogenicRatEmbed4 P (AdjoinRoot.of P r)) =
      monogenicLocalOrderEmbed4 P v (monogenicBaseMap4 (algebraMap ℤ O) P (AdjoinRoot.of P r)) w
    simp only [monogenicBaseMap4,AdjoinRoot.map_of]
    change _ = monogenicLocalOrderEmbed4 P v
      (AdjoinRoot.of (monogenicLocalIntegralPoly4 P v) (algebraMap ℤ O r)) w
    rw [monogenicLocalOrderEmbed4_coeff]
    simp
  · funext w
    change algebraMap E₀ w.val.Completion (monogenicRatEmbed4 P (AdjoinRoot.root P)) =
      monogenicLocalOrderEmbed4 P v (monogenicBaseMap4 (algebraMap ℤ O) P (AdjoinRoot.root P)) w
    simp only [monogenicBaseMap4,AdjoinRoot.map_root]
    change _ = monogenicLocalOrderEmbed4 P v
      (AdjoinRoot.root (monogenicLocalIntegralPoly4 P v)) w
    rw [monogenicLocalOrderEmbed4_root]

/-- The simultaneous actual global integer image is dense in the
product of the integer rings at the true places lying over v. -/
theorem monogenicLocalProductIntegers4_le_closure_diagonal :
    (Z : Set (monogenicLocalProduct4 P v)) ⊆
      closure (Set.range fun x : A => monogenicGlobalToLocalProduct4 P v (algebraMap A E₀ x)) := by
  intro x hx
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let S : Set (FinPlace E₀) := {w | w.comap (algebraMap ℚ E₀) = v}
  have hS : S.Finite := FinPlace.finite_comap (algebraMap ℚ E₀) v
  let e := FinPlace.aboveEquiv (algebraMap ℚ E₀) v
  let idx (w : FinPlace E₀) (h : w ∈ S) : W := ⟨Place.fin w,FinPlace.over h⟩
  let a (w : FinPlace E₀) : w.place.Completion :=
    if h : w ∈ S then x (idx w h) else 0
  have ha (w : FinPlace E₀) (hw : w ∈ S) : ‖a w‖ ≤ 1 := by
    dsimp only [a]
    rw [dif_pos hw]
    have hh : x (idx w hw) ∈ integers w.place.Completion := hx (idx w hw)
    exact mem_integers.mp hh
  obtain ⟨y,hy⟩ := FinPlace.approx_integer_set hS a ha (ε := fun _ => ε) (fun _ _ => hε)
  refine ⟨monogenicGlobalToLocalProduct4 P v (algebraMap A E₀ y),⟨y,rfl⟩,?_⟩
  rw [dist_comm,dist_eq_norm,pi_norm_lt_iff hε]
  intro w
  obtain ⟨u,rfl⟩ := e.surjective w
  have hu : u.val ∈ S := u.property
  change ‖algebraMap E₀ u.val.place.Completion (algebraMap A E₀ y)-x (idx u.val hu)‖ < ε
  simpa [a,hu] using hy u.val hu

/-- The monogenic order image is closed in the actual completed
product because its integral power-basis coordinates are closed. -/
theorem monogenicLocalOrderRange4_isClosed (hP : P.Monic) :
    IsClosed (Set.range (monogenicLocalOrderEmbed4 P v)) := by
  have he : Set.range (monogenicLocalOrderEmbed4 P v) =
      ⋂ j : Fin (monogenicLocalIntegralPoly4 P v).natDegree,
        {x : monogenicLocalProduct4 P v |
          ‖(monogenicLocalPowerBasis4 P v hP).repr x j‖ ≤ 1} := by
    ext x
    rw [monogenicLocalOrderRange4_iff P v hP]
    simp
  rw [he]
  exact isClosed_iInter fun j => isClosed_le
    (monogenicLocalPowerBasis4_coord_continuous P v hP j).norm continuous_const

end Local

end TruthMines.Results.GL4BeyondEndoscopy
