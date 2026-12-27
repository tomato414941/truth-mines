-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.MonogenicTraceDual4
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.PrimaryTensor
public import TruthMines.Core.NumberTheory.Arith.Place.LocalGlobal

/-! # The actual finite étale completed algebra of the monogenic order

The genuine completed characteristic algebra is identified with the
product of the completions at the primes of its rational number field
above the specified prime. The natural integral polynomial quotient
embeds into that product. This is the algebra to which Yun's local
lattice argument applies, not a choice of independent local factors. -/

@[expose] public noncomputable section
set_option autoImplicit false

open scoped Classical Polynomial TensorProduct
open Polynomial Set Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.TensorNorm

namespace TruthMines.Results.GL4BeyondEndoscopy

section Local

variable (P : ℤ[X])
variable [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)]
variable (v : FinPlace ℚ)

local notation "E₀" => monogenicRationalAlgebra4 P
local notation "F" => Place.Completion (Place.fin v)
local notation "Pq" => Polynomial.map (algebraMap ℤ ℚ) P
local notation "Q" => Polynomial.map (algebraMap ℚ F) Pq
local notation "O" => integers F
local notation "W" => Place.Above (algebraMap ℚ E₀) (Place.fin v)

@[reducible] local instance localAboveNormedAlgebra4 (w : W) : NormedAlgebra F w.val.Completion :=
  Place.Above.algebra w

abbrev monogenicLocalProduct4 := (w : W) → w.val.Completion

@[reducible] local instance localProductAlgebra4 : Algebra F (monogenicLocalProduct4 P v) :=
  inferInstanceAs (Algebra F ((w : W) → w.val.Completion))

/-- The natural local base change followed by the existing local-global
tensor decomposition at actual primes above v. -/
def monogenicLocalToProduct4 : AdjoinRoot Q ≃ₐ[F] monogenicLocalProduct4 P v :=
  (rootBaseChangeLeft (E := F) Pq).symm.trans
    (Place.tensorEquiv E₀ (Place.fin v))

omit [Fact (Irreducible Pq)] [NumberField E₀] in
theorem rootBaseChangeLeft_root4 :
    rootBaseChangeLeft (E := F) Pq ((1 : F) ⊗ₜ[ℚ] AdjoinRoot.root Pq) = AdjoinRoot.root Q := by
  exact rootBaseChange_root (E := F) Pq

theorem monogenicLocalToProduct4_root (w : W) :
    monogenicLocalToProduct4 P v (AdjoinRoot.root Q) w =
      algebraMap E₀ w.val.Completion (AdjoinRoot.root Pq) := by
  change Place.tensorEquiv E₀ (Place.fin v)
    ((rootBaseChangeLeft (E := F) Pq).symm (AdjoinRoot.root Q)) w = _
  have he := (rootBaseChangeLeft (E := F) Pq).symm_apply_apply
    ((1 : F) ⊗ₜ[ℚ] AdjoinRoot.root Pq)
  rw [rootBaseChangeLeft_root4 P v] at he
  rw [he,Place.tensorEquiv_tmul,map_one,one_mul]

/-- The actual integral complete order polynomial and its scalar
extension to the same local characteristic algebra. -/
def monogenicLocalIntegralPoly4 : (O)[X] := P.map (algebraMap ℤ O)

omit [Fact (Irreducible Pq)] [NumberField E₀] in
theorem monogenicLocalIntegralPoly4_map :
    (monogenicLocalIntegralPoly4 P v).map (O).toSubring.subtype = Q := by
  rw [monogenicLocalIntegralPoly4,Polynomial.map_map,Polynomial.map_map]
  congr 1
  exact Subsingleton.elim _ _

private theorem adjoinRoot_map_injective_of_eq4 {R S : Type*} [CommRing R] [CommRing S]
    (i : R →+* S) (hi : Function.Injective i) (p : R[X]) (q : S[X])
    (hp : p.Monic) (hq : q = p.map i) :
    Function.Injective (AdjoinRoot.map i p q (by rw [hq])) := by
  subst q
  exact monogenicBaseMap4_injective i hi p hp

/-- The actual complete monogenic order embedded in the product of the
completion fields, including its behavior at all bad primes. -/
def monogenicLocalOrderEmbed4 :
    AdjoinRoot (monogenicLocalIntegralPoly4 P v) →+* monogenicLocalProduct4 P v :=
  (monogenicLocalToProduct4 P v).toRingHom.comp
    (AdjoinRoot.map (O).toSubring.subtype (monogenicLocalIntegralPoly4 P v) Q
      (by rw [monogenicLocalIntegralPoly4_map]))

theorem monogenicLocalOrderEmbed4_injective (hP : P.Monic) :
    Function.Injective (monogenicLocalOrderEmbed4 P v) :=
  (monogenicLocalToProduct4 P v).injective.comp
    (adjoinRoot_map_injective_of_eq4 (O).toSubring.subtype Subtype.val_injective _ _
      (hP.map _) (monogenicLocalIntegralPoly4_map P v).symm)

theorem monogenicLocalOrderEmbed4_root (w : W) :
    monogenicLocalOrderEmbed4 P v (AdjoinRoot.root (monogenicLocalIntegralPoly4 P v)) w =
      algebraMap E₀ w.val.Completion (AdjoinRoot.root Pq) := by
  unfold monogenicLocalOrderEmbed4
  rw [RingHom.comp_apply,AdjoinRoot.map_root]
  exact monogenicLocalToProduct4_root P v w

theorem monogenicLocalOrderEmbed4_coeff (x : O) (w : W) :
    monogenicLocalOrderEmbed4 P v (AdjoinRoot.of (monogenicLocalIntegralPoly4 P v) x) w =
      algebraMap F w.val.Completion (x : F) := by
  unfold monogenicLocalOrderEmbed4
  rw [RingHom.comp_apply,AdjoinRoot.map_of]
  have he := (monogenicLocalToProduct4 P v).commutes (x : F)
  exact congrFun he w

/-- Product of the actual local integer rings; at a finite base prime
all places above it are finite. -/
def monogenicLocalProductIntegers4 : Subring (monogenicLocalProduct4 P v) where
  carrier := {f | ∀ w : W, f w ∈ w.val.subring}
  zero_mem' w := (w.val.subring).zero_mem
  one_mem' w := (w.val.subring).one_mem
  add_mem' h₁ h₂ w := (w.val.subring).add_mem (h₁ w) (h₂ w)
  neg_mem' h w := (w.val.subring).neg_mem (h w)
  mul_mem' h₁ h₂ w := (w.val.subring).mul_mem (h₁ w) (h₂ w)

theorem monogenicLocalProductIntegers4_isCompact :
    IsCompact (monogenicLocalProductIntegers4 P v : Set (monogenicLocalProduct4 P v)) := by
  have hw (w : W) : ¬w.val.IsInf := by
    obtain ⟨z,rfl⟩ := (FinPlace.aboveEquiv (algebraMap ℚ E₀) v).surjective w
    change ¬ (Place.fin z.val).IsInf
    simp
  have he : (monogenicLocalProductIntegers4 P v : Set (monogenicLocalProduct4 P v)) =
      Set.pi Set.univ (fun w : W => (w.val.subring : Set w.val.Completion)) := by
    ext f
    change (∀ w : W, f w ∈ w.val.subring) ↔ _
    rw [Set.mem_pi]
    simp
  rw [he]
  exact isCompact_univ_pi fun w => w.val.isCompact_subring (hw w)

theorem monogenicLocalProductIntegers4_isOpen :
    IsOpen (monogenicLocalProductIntegers4 P v : Set (monogenicLocalProduct4 P v)) := by
  have he : (monogenicLocalProductIntegers4 P v : Set (monogenicLocalProduct4 P v)) =
      Set.pi Set.univ (fun w : W => (w.val.subring : Set w.val.Completion)) := by
    ext f
    change (∀ w : W, f w ∈ w.val.subring) ↔ _
    rw [Set.mem_pi]
    simp
  rw [he]
  exact isOpen_set_pi Set.finite_univ fun w _ => w.val.isOpen_subring

private theorem monogenicRationalRoot4_integralAtPlace (hP : P.Monic) (w : Place E₀) :
    algebraMap E₀ w.Completion (AdjoinRoot.root Pq) ∈ w.subring := by
  cases w with
  | inf w => simp
  | fin w =>
    apply (Place.mem_subring_fin w _).mpr
    exact (Place.norm_algebraMap (Place.fin w) (AdjoinRoot.root Pq)).trans_le
      (w.abv_le_one ⟨AdjoinRoot.root Pq,monogenicRationalRoot4_isIntegral P hP⟩)

/-- The embedded complete order really lies in the product of the
integer rings. -/
theorem monogenicLocalOrderEmbed4_integral (hP : P.Monic)
    (x : AdjoinRoot (monogenicLocalIntegralPoly4 P v)) :
    monogenicLocalOrderEmbed4 P v x ∈ monogenicLocalProductIntegers4 P v := by
  obtain ⟨q,rfl⟩ := AdjoinRoot.mk_surjective x
  change ∀ w : W, monogenicLocalOrderEmbed4 P v (AdjoinRoot.mk (monogenicLocalIntegralPoly4 P v) q) w ∈ w.val.subring
  intro w
  let T := w.val.subring
  let φ := (monogenicLocalOrderEmbed4 P v).comp (AdjoinRoot.mk (monogenicLocalIntegralPoly4 P v))
  change φ q w ∈ T
  have hroot : φ X w ∈ T := by
    change monogenicLocalOrderEmbed4 P v (AdjoinRoot.root (monogenicLocalIntegralPoly4 P v)) w ∈ T
    rw [monogenicLocalOrderEmbed4_root]
    exact monogenicRationalRoot4_integralAtPlace P hP w.val
  have hcoeff (a : O) : φ (C a) w ∈ T := by
    change monogenicLocalOrderEmbed4 P v (AdjoinRoot.mk (monogenicLocalIntegralPoly4 P v) (C a)) w ∈ T
    rw [AdjoinRoot.mk_C,monogenicLocalOrderEmbed4_coeff]
    apply (w.val.mem_subring _).mpr
    intro _
    rw [norm_algebraMap']
    exact a.property
  induction q using Polynomial.induction_on with
  | C a => exact hcoeff a
  | add p q hp hq =>
    rw [map_add,Pi.add_apply]
    exact T.add_mem hp hq
  | monomial n a _ =>
    rw [map_mul,map_pow,Pi.mul_apply,Pi.pow_apply]
    exact T.mul_mem (hcoeff a) (T.pow_mem hroot _)

end Local

end TruthMines.Results.GL4BeyondEndoscopy
