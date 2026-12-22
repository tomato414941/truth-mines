module

public import TruthMines.Core.Geometry.Hodge.ComplexTori.PrimitiveDecomposition
public import TruthMines.Core.Geometry.Hodge.ComplexTori.TopIntegration
public import Mathlib.LinearAlgebra.Alternating.DomCoprod

/-!
# Hodge–Riemann pairing for flat compact complex tori

The pairing integrates the actual wedge product of invariant smooth
representatives with the flat Kähler power. The draft records the geometric
target for the primitive positivity and orthogonality clauses of
Arapura, Theorem 13.1.3.
-/

@[expose] public section

namespace TruthMines.Core.Geometry.Hodge.TorusHodgeRiemann

open TruthMines.Core.Geometry.Hodge.TorusHodge
open TorusLefschetz TorusLefschetzFrame TorusIntegration
open Module

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

/-- The algebraic shuffle product of two continuous alternating covectors. -/
def wedgeAlt {k l : ℕ} (a : Alt k E) (b : Alt l E) :
    E [⋀^Fin (k+l)]→ₗ[ℝ] ℂ :=
  (LinearMap.mul' ℝ ℂ).compAlternatingMap
    ((a.toAlternatingMap.domCoprod b.toAlternatingMap).domDomCongr finSumFinEquiv)

/-- The ordinary exterior product of covectors, using the Mathlib shuffle product. -/
def wedgeCovector {k l : ℕ} (a : Alt k E) (b : Alt l E) : Alt (k+l) E :=
  { (wedgeAlt a b) with
    cont := by
      classical
      change Continuous (fun v => wedgeAlt a b v)
      simp only [wedgeAlt, LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply,
        AlternatingMap.domCoprod_apply, MultilinearMap.sum_apply, map_sum]
      apply continuous_finset_sum
      intro q _
      induction q using Quotient.inductionOn' with
      | _ σ =>
        simp only [AlternatingMap.domCoprod.summand_mk'', MultilinearMap.smul_apply,
          MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply, map_zsmul_unit,
          LinearMap.mul'_apply, Function.comp_apply, ContinuousAlternatingMap.coe_toAlternatingMap]
        refine Continuous.const_smul ?_ _
        apply Continuous.mul
        · exact a.cont.comp (continuous_pi fun _ => continuous_apply _)
        · exact b.cont.comp (continuous_pi fun _ => continuous_apply _) }

variable [FiniteDimensional ℝ E]
variable {n : ℕ} (B : Basis (Fin n) ℂ E)
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
variable (v : Basis (Fin (n*2)) ℤ L)

/-- The actual invariant top form representing a ∧ b ∧ ω^(n-k). -/
def pairingTopForm (k : ℕ) (hk : k ≤ n) (a b : TorusDeRhamCohomology L k) :
    TorusSmoothForm L (n*2) :=
  let a₀ := (torusDeRhamEquiv L k).symm a
  let b₀ := (torusDeRhamEquiv L k).symm b
  let c := wedgeCovector a₀ (iterCov B k (n-k) b₀)
  TorusSmoothForm.constant L (n*2) (cast (congrArg (fun j => Alt j E)
    (by omega : k+(k+2*(n-k))=n*2)) c)

/-- The signed oriented integral defining the Hodge–Riemann pairing. -/
def torusHodgePairing (k : ℕ) (hk : k ≤ n) (a b : TorusDeRhamCohomology L k) : ℂ :=
  (-1 : ℂ)^(k*(k-1)/2) * topIntegral L B v (pairingTopForm B L k hk a b)

/-- The Weil-corrected square of a pure class of type (p,k-p). -/
def torusHodgeSquare (k : ℕ) (hk : k ≤ n) (p : Fin (k+1))
    (a : TorusDeRhamCohomology L k) : ℂ :=
  Complex.I ^ (2 * (p.val : ℤ) - (k : ℤ)) * torusHodgePairing B L v k hk a (torusConjCohom L a)

/-- Unproved draft target: geometric Hodge–Riemann orthogonality and primitive positivity. -/
def TorusHodgeRiemannStatement : Prop :=
  (∀ (k : ℕ) (hk : k ≤ n) (p r : Fin (k+1)) (a b : TorusDeRhamCohomology L k),
    a ∈ torusPureClasses L p.val → b ∈ torusPureClasses L r.val → p.val+r.val ≠ k →
      torusHodgePairing B L v k hk a b = 0) ∧
  (∀ (k : ℕ) (hk : k ≤ n) (p : Fin (k+1)) (a : TorusDeRhamCohomology L k),
    a ∈ torusPureClasses L p.val → a ∈ torusPrimitiveSubmodule L B k → a ≠ 0 →
      (torusHodgeSquare B L v k hk p a).im = 0 ∧ 0 < (torusHodgeSquare B L v k hk p a).re)

end

end TruthMines.Core.Geometry.Hodge.TorusHodgeRiemann

end
