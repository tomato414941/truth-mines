module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.LocallyConstant.Basic
public import TruthMines.Core.NumberTheory.Arith.Place.Relative
public import TruthMines.Core.NumberTheory.Automorphic.Spherical

/-!
# Normalized unramified principal series of the local general linear group

This uses the locally constant vectors of Mathlib coinduction along the upper Borel.
The normalized inducing character uses the square root of the standard upper-Borel
modulus. The exact target is evaluation at the identity on the hyperspecial fixed line.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic

open Matrix NumberField
open TruthMines.Core.NumberTheory.Arith

variable {F : Type*} [Field F] {n : ℕ}

private theorem upperBorel_upper (b : upperBorel (F := F) n) {i j : Fin n}
    (h : j < i) : b.val i j = 0 :=
  b.property.1 h

private theorem upperBorel_mul_entry (b c : upperBorel (F := F) n) (i : Fin n) :
    (b * c).val i i = b.val i i * c.val i i := by
  change ((b.val : Matrix (Fin n) (Fin n) F) * (c.val : Matrix (Fin n) (Fin n) F)) i i = _
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hj | hj
    · rw [upperBorel_upper b hj, zero_mul]
    · rw [upperBorel_upper c hj, mul_zero]
  · simp

/-- Projection of an upper Borel matrix onto its diagonal torus. -/
def upperBorelDiagonal (n : ℕ) : upperBorel (F := F) n →* (Fin n → Fˣ) where
  toFun b i :=
    ⟨b.val i i, (b⁻¹).val i i, by rw [← upperBorel_mul_entry, mul_inv_cancel]; simp,
      by rw [← upperBorel_mul_entry, inv_mul_cancel]; simp⟩
  map_one' := by
    funext i
    apply Units.ext
    exact Matrix.one_apply_eq i
  map_mul' b c := by
    funext i
    apply Units.ext
    exact upperBorel_mul_entry b c i

@[simp] theorem upperBorelDiagonal_val (b : upperBorel (F := F) n) (i : Fin n) :
    (upperBorelDiagonal n b i : F) = b.val i i := rfl

variable {K : Type*} [Field K] [NumberField K]

/-- An unramified torus character, pulled back to the Borel.
The entries of `α` are its values on the individual uniformizer coordinates. -/
def unramifiedBorelCharacter (v : FinPlace K) (α : Fin n → ℂˣ) :
    upperBorel (F := (Place.fin v).Completion) n →* ℂˣ where
  toFun b := ∏ i, α i ^ v.ord (upperBorelDiagonal n b i)
  map_one' := by simp
  map_mul' b c := by
    simp only [map_mul, Pi.mul_apply, FinPlace.ord_mul, zpow_add, Finset.prod_mul_distrib]

private theorem finitePlace_residueCard_pos (v : FinPlace K) :
    0 < (v.asIdeal.absNorm : ℝ) := by
  exact_mod_cast (show 0 < v.asIdeal.absNorm by
    rw [v.absNorm_eq]; exact pow_pos v.resPrime.property.pos _)

/-- The positive square root of the residue cardinality, as a complex unit. -/
def residueCardSqrt (v : FinPlace K) : ℂˣ :=
  Units.mk0 (Real.sqrt (v.asIdeal.absNorm : ℝ) : ℂ)
    (by exact_mod_cast (Real.sqrt_pos.2 (finitePlace_residueCard_pos v)).ne')

/-- The positive square root of the standard upper-Borel modulus.
Each positive root contributes `|b_ii / b_jj|_v^(1/2)`. -/
def borelHalfModulus (v : FinPlace K) (n : ℕ) :
    upperBorel (F := (Place.fin v).Completion) n →* ℂˣ where
  toFun b := ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
    residueCardSqrt v ^ (v.ord (upperBorelDiagonal n b p.2) -
      v.ord (upperBorelDiagonal n b p.1))
  map_one' := by simp
  map_mul' b c := by
    simp only [map_mul, Pi.mul_apply, FinPlace.ord_mul]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rw [← zpow_add]
    congr 1
    abel

/-- The character `χ δ_B^(1/2)` in normalized induction. -/
def normalizedUnramifiedCharacter (v : FinPlace K) (α : Fin n → ℂˣ) :
    upperBorel (F := (Place.fin v).Completion) n →* ℂˣ :=
  unramifiedBorelCharacter v α * borelHalfModulus v n

section Coinduction

variable {G V : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
  [AddCommGroup V] [Module ℂ V]

/-- The locally constant vectors in Mathlib coinduction. -/
def locallyConstantCoindV (B : Subgroup G) (σ : Representation ℂ B V) :
    Submodule ℂ (Representation.coindV B.subtype σ) where
  carrier := {f | IsLocallyConstant f.val}
  zero_mem' := IsLocallyConstant.const 0
  add_mem' hf hg := hf.comp₂ hg (· + ·)
  smul_mem' a _ hf := hf.comp (a • ·)

/-- Right translation on the locally constant vectors in Mathlib coinduction. -/
def locallyConstantCoind (B : Subgroup G) (σ : Representation ℂ B V) :
    Representation ℂ G (locallyConstantCoindV B σ) :=
  (Representation.coind B.subtype σ).subrepresentation _ fun g _f hf =>
    hf.comp_continuous (continuous_id.mul_const g)

end Coinduction

/-- The one-dimensional representation afforded by a complex character. -/
def characterRepresentation {G : Type*} [Group G] (χ : G →* ℂˣ) :
    Representation ℂ G ℂ :=
  (Algebra.lsmul ℂ ℂ ℂ).toMonoidHom.comp ((Units.coeHom ℂ).comp χ)

/-- The space of locally constant functions in the normalized induced representation. -/
abbrev UnramifiedPrincipalSeriesSpace (v : FinPlace K) (α : Fin n → ℂˣ) :=
  ↥(locallyConstantCoindV (upperBorel n) (characterRepresentation
      (normalizedUnramifiedCharacter v α)))

/-- The standard normalized unramified principal series. -/
def unramifiedPrincipalSeries (v : FinPlace K) (α : Fin n → ℂˣ) :
    Representation ℂ (FinitePlaceGL n v)
      (UnramifiedPrincipalSeriesSpace v α) :=
  locallyConstantCoind _ _

/-- Evaluation at the identity on the integer-subgroup invariants. -/
def sphericalEvaluation (v : FinPlace K) (α : Fin n → ℂˣ) :
    sphericalInvariants (n := n) (V := UnramifiedPrincipalSeriesSpace v α) v
      (unramifiedPrincipalSeries v α) →ₗ[ℂ] ℂ where
  toFun f := f.val.val.val 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Target of Casselman (1980), Corollary 2.2, for the standard local general linear group. -/
def SphericalPrincipalSeriesStatement (v : FinPlace K) (α : Fin n → ℂˣ) : Prop :=
  Function.Bijective (sphericalEvaluation v α)

end TruthMines.Core.NumberTheory.Automorphic
