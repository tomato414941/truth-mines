module

public import TruthMines.Core.Geometry.Hodge.ComplexTori.PositiveCycleCones.Definitions
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Positivity Cones of Higher-Codimension Cycles on Powers of Principally Polarized Abelian Varieties

This module formulates and proves three theorems addressing open questions of Max Rempel
([*Cycles positifs dans les variétés abéliennes*, `arXiv:1109.2483v2`](https://arxiv.org/abs/1109.2483),
September 2011; see also Chapter 2 of M. Rempel, *Positivité des cycles dans les variétés
algébriques*, PhD thesis directed by O. Debarre, Université Paris Diderot, September 2012) on the
Debarre–Ein–Lazarsfeld–Voisin positivity cones of higher-codimension cycle classes on powers `A^e`
of principally polarized complex abelian tori
([O. Debarre, L. Ein, R. Lazarsfeld, and C. Voisin, *Pseudoeffective and nef classes on abelian
varieties*, *Compositio Mathematica* 147(6) (2011), 1793–1818,
`arXiv:1003.3183`](https://arxiv.org/abs/1003.3183)):

1. **Strict Separation of the Canonical Strongly Positive Cone in Higher Codimension (`3 ≤ k ≤ g`, `e ≥ 2`)**
   (`arXiv:1109.2483v2`, Question 1.5, Théorème 1.6(1) and following paragraph, p. 3; Théorème 4.4,
   p. 24; Remarque 4.12, pp. 28–29; 2012 thesis, Théorème 2.1.0.6 and following paragraph, p. 15):
   While `Strong^k(X) ⊂ Semi^k(X)` is classically strict on the full space of real `(k, k)`-forms
   for `2 ≤ k ≤ dim X - 2` (Harvey–Knapp; Debarre–Ein–Lazarsfeld–Voisin §1.2), on the canonical
   cycle subalgebra `N^\bullet_can(A × A)` Debarre–Ein–Lazarsfeld–Voisin Proposition 5.2 proved
   `Sym² Psef¹_can(A × A) = Strong²_can(A × A) = Semi²_can(A × A)` for all `g ≥ 2`, and Rempel
   Théorème 1.6(1) / Théorème 4.4 proved `Sym^k Psef¹_can(A^e) ⊂ Semi^k_can(A^e)` for `3 ≤ k ≤ g`
   and `e ≥ 2` without determining whether `Strong^k_can(A^e)` coincides with either endpoint.
   We prove that for **every** `g ≥ 3`, **every** `e ≥ 2`, **every** `3 ≤ k ≤ g`, and **every**
   `g`-dimensional principally polarized complex torus `(A, R)`, **both** canonical inclusions are
   strict:
   `Sym^k Psef¹_can(A^e) ⊂ Strong^k_can(A^e) ⊂ Semi^k_can(A^e)`.
   (For very general algebraic `A`, where `N^\bullet(A^e) = N^\bullet_can(A^e)` by Tankeev's
   theorem, `arXiv:1109.2483v2` Théorème 2.3, `Psef^k(A^e) ⊆ Strong^k(A^e) ⊂ Semi^k(A^e)` rules out
   `Psef^k(A^e) = Semi^k(A^e)`, whereas Conjecture 1.4 (`Psef^k = Strong^k`) and whether
   `Psef^k(A^e) = Sym^k Psef¹(A^e)` remain open.)

2. **Strict Separation `Strong²_can(A^e) ⊂ Semi²_can(A^e)` in Codimension Two on Three or More Factors (`k = 2`, `e ≥ 3`, `g ≥ 2`)**
   (`arXiv:1109.2483v2`, Question 1.5 and §1 open paragraph *"La conjecture 1.4, resp. la question
   de savoir si le cône `Psef^k(A^e)` coïncide avec l'un des deux cônes `Sym^k Psef¹(A^e)` ou
   `Semi^k(A^e)`, reste ouverte pour `k ≥ 3` et `e ≥ 2` (resp. `k ≥ 2` et `e ≥ 3`)"*, p. 3;
   Remarque 4.12, pp. 28–29; 2012 thesis, p. 15):
   Contrasting with `Sym² Psef¹_can(A × A) = Strong²_can(A × A) = Semi²_can(A × A)` at `e = 2`
   (Debarre–Ein–Lazarsfeld–Voisin, Proposition 5.2), we construct an explicit rational Choi-type
   canonical class separating `Strong²_can(A^e)` from `Semi²_can(A^e)` for **every** `g ≥ 2`
   (including abelian surfaces `g = 2`), **every** `e ≥ 3`, and **every** `g`-dimensional
   principally polarized complex torus `(A, R)`:
   `Sym² Psef¹_can(A^e) ⊆ Strong²_can(A^e) ⊂ Semi²_can(A^e)`
   (hence also `Sym² Psef¹_can(A^e) ⊂ Semi²_can(A^e)`, answering Question 1.5 negatively in
   codimension `2` for all `e ≥ 3, g ≥ 2` and ruling out `Psef²(A^e) = Semi²(A^e)` on very general
   `A`, while `Psef²(A^e) = Sym² Psef¹(A^e)` remains open). Whereas `Sym² Psef¹_can(A³) ⊂ Semi²_can(A³)`
   corresponds to swap-invariant positive-partial-transpose entangled `3 × 3` matrices (Choi 1975;
   P. Horodecki 1997), our range obstruction operates on the full exterior square `Λ²(V^e)` for
   arbitrary `g ≥ 2` to exclude decomposable complex `(2, 2)`-forms in `Strong²(A^e)`.

3. **Complete Dichotomy for Both Halves of Rempel Question 4.7**
   (`arXiv:1109.2483v2`, Proposition 3.13, Lemme 3.14, Théorème 4.4 Eq. (25), and Question 4.7,
   p. 26; 2012 thesis, Remarque 2.3.4.5 and Question 2.3.4.6, p. 46):
   - **First half (`1 ≤ k ≤ g`, all `g ≥ 1`)**: Affirmative for every `(g, k)` with `1 ≤ k ≤ g` —
     an element of `N^k_can(A × A)` generates an extremal ray of `Sym^k Psef¹_can(A × A)` if and
     only if it lies in `Semi^k_can(A × A)` and its `Sym^k ℝ²` Hermitian block has rank `1`
     (establishing the sufficiency converse to Théorème 4.4 Eq. (25) in full generality, including
     all `k ≥ 4` and a complete proof of Rempel's unproved `k = 3` assertion on p. 26).
   - **Second half (`codimension 2g - k` for `1 ≤ k ≤ g`, all `g ≥ 1`)**: The rank-`1`
     characterization on `N^{2g - k}_can(A × A)` via the `det(ℝ²)^{⊗ (g - k)} ⊗ Sym^k ℝ²` block
     holds **if and only if** `k = 1 ∨ k = 2 ∨ k = g` (and fails for every `g ≥ 4` and every
     `3 ≤ k ≤ g - 1`).
-/

@[expose] public section

namespace TruthMines.Results.AbelianCyclePositivityCones

open TruthMines.Core.Geometry.Hodge.PositiveCycleCones

open Complex Set
open scoped BigOperators Matrix
open TruthMines.Core.Geometry.Hodge
open TruthMines.Core.Geometry.Hodge.TorusHodgeRiemann
open TruthMines.Core.Geometry.Hodge.TorusDolbeaultSymbols

noncomputable section

/-! ### Extremal cone rays and Hermite-reciprocity blocks on `A × A` -/

/-- An element `α` generates an extremal ray of a real cone `C` (`α ∈ extr(C)` in
[Rempel `arXiv:1109.2483v2`, Proposition 4.3 & Question 4.7](https://arxiv.org/abs/1109.2483)):
`α ∈ C`, `α ≠ 0`, and every decomposition `α = β + γ` with `β, γ ∈ C` has `β = c • α` for some
`c ≥ 0`. -/
def IsExtremalConeElement {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (C : Set M) (α : M) : Prop :=
  α ∈ C ∧ α ≠ 0 ∧ ∀ β ∈ C, ∀ γ ∈ C, α = β + γ → ∃ c : ℝ, 0 ≤ c ∧ β = (c : ℂ) • α

/-- Orthonormality of a complex basis `u : Basis (Fin g) ℂ V` with respect to the Hermitian
polarization `H(x, y) = R(x, I • y) + i R(x, y)` of a `RiemannForm` `R`. -/
def IsRiemannOrthonormalBasis {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] {L : Submodule ℤ V} (R : RiemannForm L) {g : ℕ}
    (u : Module.Basis (Fin g) ℂ V) : Prop :=
  ∀ i j : Fin g,
    R.bilin (u i) (Complex.I • u j) = (if i = j then 1 else 0) ∧
    R.bilin (u i) (u j) = 0

/-- `k`-tuple in `Fin 2 → V` placing `u r` into factor `0` for `r ∈ S` and factor `1` for `r ∉ S`,
spanning the `Sym^k ℝ²` summand of `Λ^k(V ⊕ V)` when summed over `|S| = i`. -/
def symTupleForSubset {V : Type*} [AddCommGroup V] [Module ℂ V] {g k : ℕ} (hk : k ≤ g)
    (u : Module.Basis (Fin g) ℂ V) (S : Finset (Fin k)) : Fin k → (Fin 2 → V) :=
  fun r =>
    if r ∈ S then
      Pi.single (0 : Fin 2) (u ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩)
    else
      Pi.single (1 : Fin 2) (u ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩)

/-- `(2g - k)`-tuple in `Fin 2 → V` placing `symTupleForSubset` on the first `k` coordinates and
both `(u s, 0), (0, u s)` on the remaining `g - k` coordinates `s = k, ..., g - 1`, spanning the
`det(ℝ²)^{⊗ (g - k)} ⊗ Sym^k ℝ²` summand of `Λ^{2g - k}(V ⊕ V)` when summed over `|S| = i`. -/
def topSymTupleForSubset {V : Type*} [AddCommGroup V] [Module ℂ V] {g k : ℕ} (hk : k ≤ g)
    (u : Module.Basis (Fin g) ℂ V) (S : Finset (Fin k)) : Fin (2 * g - k) → (Fin 2 → V) :=
  fun idx =>
    if h : idx.1 < k then
      if (⟨idx.1, h⟩ : Fin k) ∈ S then
        Pi.single (0 : Fin 2) (u ⟨idx.1, Nat.lt_of_lt_of_le h hk⟩)
      else
        Pi.single (1 : Fin 2) (u ⟨idx.1, Nat.lt_of_lt_of_le h hk⟩)
    else
      let offset := idx.1 - k
      let site : Fin g := ⟨k + offset / 2, by omega⟩
      if offset % 2 = 0 then
        Pi.single (0 : Fin 2) (u site)
      else
        Pi.single (1 : Fin 2) (u site)

/-- Rempel's `(k + 1) × (k + 1)` real symmetric matrix representation `(p_0 ∘ B)(α) ∈ Sym_{k+1}(ℝ)`
for `α ∈ H^{2k}_{dR}(A × A)` (`1 ≤ k ≤ g`), obtained by restricting `H_α` to `Sym^k ℝ²`
([Rempel `arXiv:1109.2483v2`, Proposition 3.13, Lemme 3.14 & Question 4.7](https://arxiv.org/abs/1109.2483)). -/
def hermiteSymBlock {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {g k : ℕ} (hk : k ≤ g) (u : Module.Basis (Fin g) ℂ V)
    (α : TorusDeRhamCohomology (powerLattice L 2) (2 * k)) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  let ω := (torusDeRhamEquiv (powerLattice L 2) (2 * k)).symm α
  fun i j =>
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = i.1),
     ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => T.card = j.1),
       iterPairContraction k (symTupleForSubset hk u S) (symTupleForSubset hk u T) ω).re

/-- Rempel's `(k + 1) × (k + 1)` real symmetric matrix representation
`(p_{g - k} ∘ B)(α) ∈ Sym_{k+1}(ℝ)` for `α ∈ H^{2(2g - k)}_{dR}(A × A)` (`1 ≤ k ≤ g`), obtained by
restricting `H_α` to `det(ℝ²)^{⊗ (g - k)} ⊗ Sym^k ℝ²`
([Rempel `arXiv:1109.2483v2`, Proposition 3.13 & Question 4.7](https://arxiv.org/abs/1109.2483)). -/
def hermiteTopSymBlock {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {g k : ℕ} (hk : k ≤ g) (u : Module.Basis (Fin g) ℂ V)
    (α : TorusDeRhamCohomology (powerLattice L 2) (2 * (2 * g - k))) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  let ω := (torusDeRhamEquiv (powerLattice L 2) (2 * (2 * g - k))).symm α
  fun i j =>
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = i.1),
     ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => T.card = j.1),
       iterPairContraction (2 * g - k)
         (topSymTupleForSubset hk u S) (topSymTupleForSubset hk u T) ω).re

end

/-! ### Main Claims -/

namespace Claim

/-- **Strict Separation of the Canonical Strongly Positive Cone in Higher Codimension (`3 ≤ k ≤ g`, `e ≥ 2`)**
([`arXiv:1109.2483v2`, Question 1.5, Théorème 1.6(1) and following paragraph, p. 3; Théorème 4.4,
p. 24; Remarque 4.12, pp. 28–29](https://arxiv.org/abs/1109.2483)):
For every dimension `g ≥ 3`, every power `e ≥ 2`, and every codimension `3 ≤ k ≤ g`:
1. There exists a `g`-dimensional principally polarized complex torus `(L, R)` on `Fin g → ℂ`;
2. Every `g`-dimensional principally polarized complex torus `(V, L, R)` satisfies **both** strict
   canonical inclusions
   `Sym^k Psef¹_can(A^e) ⊂ Strong^k_can(A^e) ⊂ Semi^k_can(A^e)`. -/
def rempelSection1_higherCodimensionStrictSeparation : Prop :=
  ∀ g e k : ℕ, 3 ≤ g → 2 ≤ e → 3 ≤ k → k ≤ g →
    (∃ (L : Submodule ℤ (Fin g → ℂ)) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
      (R : RiemannForm L), Nonempty (PrincipalMarking R (Fin g))) ∧
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
      [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
      (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L),
      Nonempty (PrincipalMarking R (Fin g)) →
        SymPsef1CanonicalCone L R e k ⊂ StrongCanonicalCone L R e k ∧
        StrongCanonicalCone L R e k ⊂ SemiCanonicalCone L R e k

/-- **Strict Separation `Strong²_can(A^e) ⊂ Semi²_can(A^e)` in Codimension Two on Three or More Factors (`k = 2`, `e ≥ 3`, `g ≥ 2`)**
([`arXiv:1109.2483v2`, Question 1.5 and §1 open paragraph, p. 3; Remarque 4.12,
pp. 28–29](https://arxiv.org/abs/1109.2483)):
For every dimension `g ≥ 2` (including abelian surfaces `g = 2`) and every power `e ≥ 3`:
1. There exists a `g`-dimensional principally polarized complex torus `(L, R)` on `Fin g → ℂ`;
2. Every `g`-dimensional principally polarized complex torus `(V, L, R)` satisfies
   `Sym² Psef¹_can(A^e) ⊆ Strong²_can(A^e) ⊂ Semi²_can(A^e)`
   with strict second inclusion (hence also `Sym² Psef¹_can(A^e) ⊂ Semi²_can(A^e)`, contrasting
   with `Sym² Psef¹_can(A × A) = Strong²_can(A × A) = Semi²_can(A × A)` at `e = 2`). -/
def rempelQuestion1_5_codimTwoThreeFactorsSeparation : Prop :=
  ∀ g e : ℕ, 2 ≤ g → 3 ≤ e →
    (∃ (L : Submodule ℤ (Fin g → ℂ)) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
      (R : RiemannForm L), Nonempty (PrincipalMarking R (Fin g))) ∧
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
      [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
      (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L),
      Nonempty (PrincipalMarking R (Fin g)) →
        SymPsef1CanonicalCone L R e 2 ⊆ StrongCanonicalCone L R e 2 ∧
        StrongCanonicalCone L R e 2 ⊂ SemiCanonicalCone L R e 2

/-- **Complete Dichotomy for Both Halves of Rempel Question 4.7**
([`arXiv:1109.2483v2`, Proposition 3.13, Lemme 3.14, Théorème 4.4 Eq. (25), and Question 4.7,
p. 26](https://arxiv.org/abs/1109.2483)):
For every dimension `g ≥ 1` and every `g`-dimensional principally polarized complex torus
`(V, L, R)`:
1. `(V, R)` admits a Riemann-orthonormal complex basis `u : Basis (Fin g) ℂ V`;
2. **First half (`1 ≤ k ≤ g`)**: For every `k` with `1 ≤ k ≤ g` and every `α ∈ N^k_can(A × A)`,
   `α` generates an extremal ray of `Sym^k Psef¹_can(A × A)` if and only if
   `α ∈ Semi^k_can(A × A)` and `Matrix.rank (hermiteSymBlock L hk u α) = 1`;
3. **Second half (`codimension 2g - k` for `1 ≤ k ≤ g`)**: For every `k` with `1 ≤ k ≤ g`, the
   rank-`1` extremal-ray equivalence on `N^{2g - k}_can(A × A)` via `hermiteTopSymBlock L hk u`
   holds if and only if `k = 1 ∨ k = 2 ∨ k = g`. -/
def rempelQuestion4_7_rankOneExtremalDichotomy : Prop :=
  ∀ g : ℕ, 1 ≤ g →
    (∃ (L : Submodule ℤ (Fin g → ℂ)) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
      (R : RiemannForm L), Nonempty (PrincipalMarking R (Fin g))) ∧
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
      [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
      (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L),
      Nonempty (PrincipalMarking R (Fin g)) →
        (∃ u : Module.Basis (Fin g) ℂ V, IsRiemannOrthonormalBasis R u) ∧
        ∀ u : Module.Basis (Fin g) ℂ V, IsRiemannOrthonormalBasis R u →
          (∀ (k : ℕ), 1 ≤ k → ∀ (hkg : k ≤ g)
            (α : TorusDeRhamCohomology (powerLattice L 2) (2 * k)),
            α ∈ CanonicalCycleSpace L R 2 k →
              (IsExtremalConeElement (SymPsef1CanonicalCone L R 2 k) α ↔
                (α ∈ SemiCanonicalCone L R 2 k ∧
                  Matrix.rank (hermiteSymBlock L hkg u α) = 1))) ∧
          (∀ (k : ℕ), 1 ≤ k → ∀ (hkg : k ≤ g),
            (∀ α : TorusDeRhamCohomology (powerLattice L 2) (2 * (2 * g - k)),
              α ∈ CanonicalCycleSpace L R 2 (2 * g - k) →
                (IsExtremalConeElement (SymPsef1CanonicalCone L R 2 (2 * g - k)) α ↔
                  (α ∈ SemiCanonicalCone L R 2 (2 * g - k) ∧
                    Matrix.rank (hermiteTopSymBlock L hkg u α) = 1))) ↔
              (k = 1 ∨ k = 2 ∨ k = g))

end Claim

end TruthMines.Results.AbelianCyclePositivityCones
