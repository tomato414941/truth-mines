-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.Basic
public import TruthMines.Core.NumberTheory.Arith.Place.Residue
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! # Global index ideals and reduced monogenic ideal coefficients -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

open NumberField
open scoped Classical
open TruthMines.Core.NumberTheory.Arith

/-- An ideal `I ◁ (𝓞 K)[X] ⧸ (P_{a,c}(X))` has `(𝓞 K)`-Jordan–Hölder index ideal `𝔪` (`𝔪 ≠ ⊥`) if
`𝔪 ≠ ⊥`, `𝔪 · R_{a,c} ⊆ I`, and at every finite place `v : FinPlace K` its `v`-primary quotient
`R_{a,c} ⧸ (I + 𝔭_v^{v(𝔪)} R_{a,c})` has cardinality `(Nm 𝔭_v)^{v(𝔪)}`. -/
def HasIndexIdeal {K : Type*} [Field K] [NumberField K] {n : ℕ}
    {a : Fin (n - 1) → 𝓞 K} {c : 𝓞 K}
    (I : Ideal (MonogenicOrder (𝓞 K) n a c)) (𝔪 : Ideal (𝓞 K)) : Prop :=
  𝔪 ≠ ⊥ ∧
    Ideal.map (algebraMap (𝓞 K) (MonogenicOrder (𝓞 K) n a c)) 𝔪 ≤ I ∧
    ∀ v : FinPlace K,
      Nat.card (MonogenicOrder (𝓞 K) n a c ⧸
        (I ⊔ Ideal.map (algebraMap (𝓞 K) (MonogenicOrder (𝓞 K) n a c))
          (v.asIdeal ^ multiplicity v.asIdeal 𝔪))) =
        v.asIdeal.absNorm ^ multiplicity v.asIdeal 𝔪

/-- Global count `N_{n,K}(a, c; 𝔪)` of ideals `I ◁ (𝓞 K)[X] ⧸ (P_{a,c}(X))` with index ideal `𝔪`. -/
def globalIdealCount (K : Type*) [Field K] [NumberField K]
    (n : ℕ) (a : Fin (n - 1) → 𝓞 K) (c : 𝓞 K) (𝔪 : Ideal (𝓞 K)) : ℕ :=
  Nat.card {I : Ideal (MonogenicOrder (𝓞 K) n a c) // HasIndexIdeal I 𝔪}

/-- Arithmetic Möbius function `μ(𝔞) ∈ {-1, 0, 1}` on integral ideals of `𝓞 K`. -/
def idealMoebius {K : Type*} [Field K] [NumberField K] (𝔞 : Ideal (𝓞 K)) : ℤ :=
  if 𝔞 = ⊥ then 0
  else if ∃ v : FinPlace K, v.asIdeal ^ 2 ∣ 𝔞 then 0
  else (-1 : ℤ) ^ Nat.card {v : FinPlace K // v.asIdeal ∣ 𝔞}

/-- Global reduced ideal coefficient `C_{n,K}(a, c; 𝔪) = ∑_{𝔞 · 𝔡 = 𝔪} μ(𝔞) N_{n,K}(a, c; 𝔡)`
obtained by Dedekind-zeta Möbius deconvolution. -/
def globalReducedIdealCoeff (K : Type*) [Field K] [NumberField K]
    (n : ℕ) (a : Fin (n - 1) → 𝓞 K) (c : 𝓞 K) (𝔪 : Ideal (𝓞 K)) : ℤ :=
  ∑' p : {p : Ideal (𝓞 K) × Ideal (𝓞 K) // p.1 ≠ ⊥ ∧ p.2 ≠ ⊥ ∧ p.1 * p.2 = 𝔪},
    idealMoebius p.1.1 * (globalIdealCount K n a c p.1.2 : ℤ)

end TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta
