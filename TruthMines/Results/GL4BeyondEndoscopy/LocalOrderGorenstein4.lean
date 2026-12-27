-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.LocalOrderProduct4
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice

/-! # The actual monogenic local Gorenstein pairing

The pairing is the top power-basis coordinate of the actual product in
the completed characteristic algebra. Its antidiagonal is one and the
entries below the antidiagonal vanish. These facts prove integral
self-duality directly, even for a split completion. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Polynomial Set Module
open scoped Classical Polynomial BigOperators
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local

namespace TruthMines.Results.GL4BeyondEndoscopy

section Local

variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)] (v : FinPlace ℚ)

local notation "E₀" => monogenicRationalAlgebra4 P
local notation "F" => Place.Completion (Place.fin v)
local notation "O" => integers F
local notation "W" => Place.Above (algebraMap ℚ E₀) (Place.fin v)
local notation "B" => monogenicLocalProduct4 P v
local notation "R₀" => (RingHom.range (monogenicLocalOrderEmbed4 P v))
local notation "d" => (Polynomial.natDegree (monogenicLocalIntegralPoly4 P v))

@[reducible] local instance localAboveNormedAlgebraGor4 (w : W) : NormedAlgebra F w.val.Completion :=
  Place.Above.algebra w

@[reducible] local instance localProductAlgebraGor4 : Algebra F B :=
  inferInstanceAs (Algebra F ((w : W) → w.val.Completion))

attribute [local instance] Place.Above.finite

/-- The embedded root in the actual completed characteristic algebra. -/
def localGorensteinRoot4 : B :=
  monogenicLocalOrderEmbed4 P v (AdjoinRoot.root (monogenicLocalIntegralPoly4 P v))

theorem localGorensteinRoot4_mem_order : localGorensteinRoot4 P v ∈ R₀ :=
  ⟨_,rfl⟩

theorem localGorensteinDegree4_pos (hP : P.Monic) : 0 < d := by
  unfold monogenicLocalIntegralPoly4
  rw [hP.natDegree_map]
  exact (hP.natDegree_map (algebraMap ℤ ℚ)) ▸
    (Fact.out : Irreducible (P.map (algebraMap ℤ ℚ))).natDegree_pos

/-- Powers use the actual transported basis, not a new basis with
independent multiplication rules. -/
theorem localGorensteinBasis4_pow (hP : P.Monic) (i : Fin d) :
    monogenicLocalPowerBasis4 P v hP i = (localGorensteinRoot4 P v)^i.val := by
  let Q₀ : (O).toSubring[X] := monogenicLocalIntegralPoly4 P v
  have hQ₀ : Q₀.Monic := hP.map (algebraMap ℤ O)
  have hb := monogenicMappedBasis4_apply (O).toSubring.subtype Q₀ hQ₀ i
  calc
    _ = monogenicIntegralPresentation4 P v
        ((AdjoinRoot.root (Q₀.map (O).toSubring.subtype)) ^ i.val) :=
      congrArg (monogenicIntegralPresentation4 P v) hb
    _ = _ := ?_
  change monogenicIntegralPresentation4 P v
    ((AdjoinRoot.root ((monogenicLocalIntegralPoly4 P v).map (O).toSubring.subtype)) ^ i.val) = _
  rw [map_pow]
  congr 1
  unfold localGorensteinRoot4
  rw [monogenicLocalOrderEmbed4_eq_comp,RingHom.comp_apply,monogenicBaseMap4,AdjoinRoot.map_root]
  rfl

def localGorensteinTop4 (hP : P.Monic) : Fin d :=
  ⟨d-1,by have := localGorensteinDegree4_pos P v hP; omega⟩

/-- The coefficient functional in the actual top power-basis coordinate. -/
def localGorensteinLinear4 (hP : P.Monic) : B →ₗ[F] F :=
  (monogenicLocalPowerBasis4 P v hP).coord (localGorensteinTop4 P v hP)

/-- The symmetric associative Gorenstein bilinear form. -/
def localGorensteinPair4 (hP : P.Monic) : LinearMap.BilinForm F B :=
  LinearMap.mk₂ F (fun x y => localGorensteinLinear4 P v hP (x*y))
    (by intros; rw [add_mul,map_add])
    (by intros; rw [smul_mul_assoc,map_smul])
    (by intros; rw [mul_add,map_add])
    (by intros; rw [mul_smul_comm,map_smul])

theorem localGorensteinPair4_apply (hP : P.Monic) (x y : B) :
    localGorensteinPair4 P v hP x y = localGorensteinLinear4 P v hP (x*y) := rfl

theorem localGorensteinPair4_comm (hP : P.Monic) (x y : B) :
    localGorensteinPair4 P v hP x y = localGorensteinPair4 P v hP y x := by
  simp only [localGorensteinPair4_apply,mul_comm x y]

theorem localGorensteinPair4_assoc (hP : P.Monic) (x y z : B) :
    localGorensteinPair4 P v hP (x*y) z = localGorensteinPair4 P v hP x (y*z) := by
  simp only [localGorensteinPair4_apply,mul_assoc]

theorem localGorensteinBasis4_mem_order (hP : P.Monic) (i : Fin d) :
    monogenicLocalPowerBasis4 P v hP i ∈ R₀ := by
  rw [localGorensteinBasis4_pow]
  exact (R₀).pow_mem (localGorensteinRoot4_mem_order P v) _

theorem localGorensteinLinear4_integral (hP : P.Monic) {x : B} (hx : x ∈ R₀) :
    localGorensteinLinear4 P v hP x ∈ O := by
  exact (monogenicLocalOrderRange4_iff P v hP x).mp hx (localGorensteinTop4 P v hP)

theorem localGorensteinPair4_integral (hP : P.Monic) {x y : B} (hx : x ∈ R₀) (hy : y ∈ R₀) :
    localGorensteinPair4 P v hP x y ∈ O :=
  localGorensteinLinear4_integral P v hP ((R₀).mul_mem hx hy)

theorem localGorensteinPair4_antidiagonal (hP : P.Monic) (i j : Fin d)
    (hij : i.val+j.val < d) :
    localGorensteinPair4 P v hP
      (monogenicLocalPowerBasis4 P v hP i) (monogenicLocalPowerBasis4 P v hP j) =
      if i.val+j.val = d-1 then 1 else 0 := by
  let b := monogenicLocalPowerBasis4 P v hP
  let t := localGorensteinTop4 P v hP
  let k : Fin d := ⟨i.val+j.val,hij⟩
  have hprod : b i * b j = b k := by
    simp only [b,localGorensteinBasis4_pow,← pow_add,k]
  rw [localGorensteinPair4_apply]
  change b.coord t (b i*b j) = _
  rw [hprod, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  by_cases h : i.val+j.val = d-1
  · have hk : k = t := Fin.ext h
    simp [h,hk]
  · have hk : k ≠ t := fun e => h (congrArg Fin.val e)
    simp [h,hk]

end Local

end TruthMines.Results.GL4BeyondEndoscopy
