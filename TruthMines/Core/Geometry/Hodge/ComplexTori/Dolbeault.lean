module

public import TruthMines.Core.Geometry.Hodge.ComplexTori.DolbeaultDifferential
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Smooth Dolbeault cohomology of a compact complex torus

For a full discrete lattice the classical theorem, e.g. Mumford, *Abelian
Varieties*, Ch. I §1(E), computes the cohomology of the native smooth
Dolbeault complex by invariant forms. This module defines the actual
quotient and the map from constant pure covectors. The final proposition
states the still-unproved classical computation; the native differential
and its square-zero identity are already proved in `DolbeaultDifferential`.
-/

namespace TruthMines.Core.Geometry.Hodge

open TorusHodge TorusHodge.Spectral

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E]
variable (L : Submodule ℤ E) [DiscreteTopology L]

/-- Smooth Dolbeault cycles: actual pure forms annihilated by the projected derivative.
The intersection lives directly in the smooth forms, as does the de Rham kernel. -/
@[expose]
public def torusDolbeaultClosed (p q : ℕ) : Submodule ℂ (TorusSmoothForm L (p+q)) :=
  torusPureForms L p ⊓ (TorusDolbeault.differentialOnForms p).ker

/-- The natural additive group of cycles, using the group of actual smooth forms. -/
public instance torusDolbeaultClosedAddCommGroup (p q : ℕ) :
    AddCommGroup (torusDolbeaultClosed L p q) := by
  letI : AddCommGroup (TorusSmoothForm L (p+q)) := (torusSmoothForms L (p+q)).addCommGroup
  exact Submodule.addCommGroup (torusDolbeaultClosed L p q)

/-- Native characterization of a closed form in the smooth Dolbeault complex. -/
public theorem mem_torusDolbeaultClosed_iff (p q : ℕ) (a : TorusSmoothForm L (p+q)) :
    a ∈ torusDolbeaultClosed L p q ↔ a ∈ torusPureForms L p ∧ TorusDolbeault.dTypeMinus p a = 0 := by
  unfold torusDolbeaultClosed
  rw [Submodule.mem_inf, LinearMap.mem_ker, TorusDolbeault.differentialOnForms_apply]

private def dolbeaultIncoming (p q : ℕ) :
    torusPureForms (k := p+q) L p →ₗ[ℂ] torusDolbeaultClosed L p (q+1) :=
  ((torusPureForms L p).subtype.comp (TorusDolbeault.differential p q)).codRestrict _
    (fun a => (mem_torusDolbeaultClosed_iff L p (q+1) _).2
      ⟨(TorusDolbeault.differential p q a).property, by
        have h := congrArg Subtype.val (TorusDolbeault.differential_squared p q a)
        rw [TorusDolbeault.differential_val] at h
        exact h⟩)

/-- Smooth Dolbeault boundaries: zero in antiholomorphic degree zero and
the image of the preceding differential in positive antiholomorphic degree. -/
public def torusDolbeaultExact (p : ℕ) : (q : ℕ) → Submodule ℂ (torusDolbeaultClosed L p q)
  | 0 => ⊥
  | q+1 => LinearMap.range (dolbeaultIncoming L p q)

/-- The genuine smooth Dolbeault cohomology of the complex torus quotient. -/
public abbrev TorusDolbeaultCohomology (p q : ℕ) :=
  (↥(torusDolbeaultClosed L p q)) ⧸ (torusDolbeaultExact L p q)

/-- Pure translation-invariant alternating covectors in bidegree `(p,q)`. -/
public def torusPureCovectors (p q : ℕ) : Submodule ℂ (Alt (p+q) E) :=
  (K - weight (p+q) p • LinearMap.id).ker

/-- The constant covector condition uses the previously defined Hodge weight. -/
public theorem mem_torusPureCovectors_iff (p q : ℕ) (c : Alt (p+q) E) :
    c ∈ torusPureCovectors p q ↔ K c = weight (p+q) p • c := by
  rw [torusPureCovectors, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]

private def dolbeaultConstantClosed (p q : ℕ) :
    torusPureCovectors (E := E) p q →ₗ[ℂ] torusDolbeaultClosed L p q where
  toFun c := ⟨TorusSmoothForm.constant L (p+q) c.val, (mem_torusDolbeaultClosed_iff L p q _).2
    ⟨(mem_torusPureForms_iff L p _).2 (by
      intro x
      rw [TorusSmoothForm.lift_constant]
      exact (mem_torusPureCovectors_iff p q c.val).1 c.property),
    TorusDolbeault.dTypeMinus_constant p c.val⟩⟩
  map_add' a b := by
    apply Subtype.ext
    change TorusSmoothForm.constant L _ (a.val + b.val) =
      TorusSmoothForm.constant L _ a.val + TorusSmoothForm.constant L _ b.val
    exact map_add _ _ _
  map_smul' z a := by
    apply Subtype.ext
    change TorusSmoothForm.constant L _ (z • a.val) = z • TorusSmoothForm.constant L _ a.val
    exact map_smul _ _ _

/-- Include a constant pure covector and then pass to its Dolbeault class. -/
public def torusDolbeaultClass (p q : ℕ) :
    torusPureCovectors (E := E) p q →ₗ[ℂ] TorusDolbeaultCohomology L p q :=
  (torusDolbeaultExact L p q).mkQ.comp (dolbeaultConstantClosed L p q)

/-- The classical constant-form computation, stated but not yet proved in this draft.
The linear map is induced by genuine constant forms, not by an abstract isomorphism. -/
public def TorusDolbeaultConstantFormsTheorem : Prop :=
  FiniteDimensional ℝ E → IsZLattice ℝ L →
    ∀ p q : ℕ, Function.Bijective (torusDolbeaultClass L p q)

end
end TruthMines.Core.Geometry.Hodge
