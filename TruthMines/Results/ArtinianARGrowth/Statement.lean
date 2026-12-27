module

public import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Artinian.Ring

@[expose] public section

universe u

namespace TruthMines.Results.ArtinianARGrowth

open CategoryTheory CategoryTheory.Abelian IsLocalRing

/-- The Betti numbers computed by the native module-category Tor functor with the
residue field.  Its values on finite modules over an Artinian local ring have
finite length (and are annihilated by the maximal ideal). -/
noncomputable def betti (R : Type u) [CommRing R] [IsLocalRing R]
    (M : Type u) [AddCommGroup M] [Module R M] (n : ℕ) : ℕ :=
  (Module.length R
    (((CategoryTheory.Tor (ModuleCat.{u} R) n).obj
      (ModuleCat.of R (ResidueField R))).obj (ModuleCat.of R M))).toNat

/-- Avramov curvature, the upper limit of the n-th roots of the Betti numbers. -/
noncomputable def curvature (R : Type u) [CommRing R] [IsLocalRing R]
    (M : Type u) [AddCommGroup M] [Module R M] : ℝ :=
  Filter.limsup (fun n : ℕ => (betti R M n : ℝ) ^ (1 / (n : ℝ))) Filter.atTop

/-- The p-th multiplicity test: the normalized Betti sequence is not bounded
by a polynomial of degree p-2, with the first test unconditional. -/
def multiplicityTest (β : ℕ → ℕ) (r : ℝ) (p : ℕ) : Prop :=
  p = 1 ∨ ¬ ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, (β n : ℝ) ≤ C * ((n + 1 : ℕ) : ℝ) ^ (p - 2) * r ^ n

/-- The quantitative radical-filtration obstruction to a nonfree commutative
Auslander–Reiten module over any Artinian local ring.  In particular the
normalized polynomial multiplicity cannot be infinite. -/
def Claim.radicalFiltration : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsArtinianRing R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
    ¬ Module.Projective R M →
    (∀ n : ℕ, 0 < n → Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R R) n)) →
    (∀ n : ℕ, 0 < n → Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R M) n)) →
    let r := curvature R M
    let L := ((Module.length R R).toNat : ℝ)
    1 ≤ r ∧
    (∀ p : ℕ, 0 < p → multiplicityTest (betti R M) r p →
      ∀ a b : ℕ, a ≤ p → b ≤ p →
        (1 + r) ^ a * (1 + r⁻¹) ^ b ≤ L ∧
        L * r ^ a / (1 + r) ^ (a + b) ≤
          ((Module.length R (((maximalIdeal R) ^ (a + b) : Ideal R))).toNat : ℝ)) ∧
    ∃ p : ℕ, 0 < p ∧ ¬ multiplicityTest (betti R M) r p

end TruthMines.Results.ArtinianARGrowth
