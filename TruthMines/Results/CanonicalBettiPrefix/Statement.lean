module

public import TruthMines.Results.LocalBettiGrowth.Statement
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public noncomputable section

namespace TruthMines.Results.CanonicalBettiPrefix

open LocalBettiGrowth

/-- Multiplication on the vector-space dual of a finite-dimensional
commutative algebra, by transposing multiplication on the algebra. -/
def dualAction (R : Type) [CommRing R] [Algebra ℚ R] :
    R →+* Module.End ℚ (Module.Dual ℚ R) where
  toFun r := (LinearMap.mulLeft ℚ r).dualMap
  map_one' := by ext f x; simp [LinearMap.dualMap, Module.Dual.transpose_apply]
  map_mul' r s := by
    ext f x
    simp [LinearMap.dualMap, Module.Dual.transpose_apply, mul_assoc, mul_left_comm]
  map_zero' := by ext f x; simp [LinearMap.dualMap, Module.Dual.transpose_apply]
  map_add' r s := by
    ext f x
    simp [LinearMap.dualMap, Module.Dual.transpose_apply, add_mul]

/-- For an Artinian local algebra with residue field ℚ, the dual vector
space, with this canonical module action, is its canonical module. Here
`betti` is the native Tor length over the actual residue field. -/
def canonicalBetti (R : Type) [CommRing R] [Algebra ℚ R] [IsLocalRing R]
    (n : ℕ) : ℕ :=
  letI : Module R (Module.Dual ℚ R) := Module.compHom _ (dualAction R)
  betti R (Module.Dual ℚ R) n

/-- At every positive index, the preceding canonical-module Betti numbers
fail to determine the next one, even among finite-dimensional local
commutative ℚ-algebras with residue field ℚ. This answers the determination
part of Asgharzadeh's Problem 1.1 (arXiv:1912.10864v2). -/
def Claim.noDetermination : Prop :=
  ∀ N : ℕ, ∃ (R S : Type) (_ : CommRing R) (_ : CommRing S)
    (_ : Algebra ℚ R) (_ : Algebra ℚ S)
    (_ : FiniteDimensional ℚ R) (_ : FiniteDimensional ℚ S)
    (_ : IsLocalRing R) (_ : IsLocalRing S)
    (ε : R →ₐ[ℚ] ℚ) (η : S →ₐ[ℚ] ℚ),
    RingHom.ker ε.toRingHom = IsLocalRing.maximalIdeal R ∧
    RingHom.ker η.toRingHom = IsLocalRing.maximalIdeal S ∧
    1 < canonicalBetti R 0 ∧ 1 < canonicalBetti S 0 ∧
    (∀ i ≤ N, canonicalBetti R i = canonicalBetti S i) ∧
    canonicalBetti R (N+1) ≠ canonicalBetti S (N+1)

end TruthMines.Results.CanonicalBettiPrefix
