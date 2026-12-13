/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0
Adapted from anthropics/formal-math (commit 6bb031d7) for TruthMines.Core.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod

/-!
# Crossing-equality piece families and the Degen-Graves eight-square decomposition

Pure-Mathlib definitions for integer decompositions of two crossing bit-string equalities
`[x = v][y = u]` (`cross`) into families of low-communication pieces across the row cut
`(x, y) | (u, v)` (`rowwise`) and column cut `(x, u) | (y, v)` (`colwise`), together with the
3-bit octonion block definitions for the `(11/12, c)` eight-square piece family.

Adapted to Lean 4.35.0 under `TruthMines.Core.Combinatorics.CrossingPieces` from
`eth/proof/statements/PiecesStatement.lean` and `eth/proof/statements/EightSquareStatement.lean`
in `anthropics/formal-math` (omitting unused label/parity block definitions).
-/

@[expose] public section

namespace TruthMines.Core.Combinatorics.CrossingPieces

open Finset Polynomial

/-- A string of `n` bits. -/
abbrev Bits (n : ℕ) : Type := Fin n → Bool

/-- An integer-valued function of four `n`-bit strings `x, y, u, v`. -/
abbrev Four (n : ℕ) : Type := Bits n → Bits n → Bits n → Bits n → ℤ

/-- The crossing-equality kernel `[x = v][y = u]`. -/
def cross {n : ℕ} : Four n := fun x y u v => if x = v ∧ y = u then 1 else 0

/-- Strict bounded communication factorization through `c` bits:
`F(z, z') = ∑ θ : Bits c, f(z, θ) * f'(z', θ)` with `|f|, |f'| < b`. -/
def FactorsThrough {X X' : Type*} (F : X → X' → ℤ) (c : ℕ) (b : ℤ) : Prop :=
  ∃ (f : X → Bits c → ℤ) (f' : X' → Bits c → ℤ),
    (∀ z z', F z z' = ∑ θ, f z θ * f' z' θ) ∧ (∀ z θ, |f z θ| < b) ∧ ∀ z' θ, |f' z' θ| < b

/-- Weak bounded communication factorization through `c` bits:
`F(z, z') = ∑ θ : Bits c, f(z, θ) * f'(z', θ)` with `|f|, |f'| ≤ b`. -/
def FactorsLe {X X' : Type*} (F : X → X' → ℤ) (c : ℕ) (b : ℤ) : Prop :=
  ∃ (f : X → Bits c → ℤ) (f' : X' → Bits c → ℤ),
    (∀ z z', F z z' = ∑ θ, f z θ * f' z' θ) ∧ (∀ z θ, |f z θ| ≤ b) ∧ ∀ z' θ, |f' z' θ| ≤ b

/-- Row-wise bipartition `(x, y) | (u, v)` of a four-string kernel `A`. -/
def rowwise {n : ℕ} (A : Four n) : Bits n × Bits n → Bits n × Bits n → ℤ :=
  fun p q => A p.1 p.2 q.1 q.2

/-- Column-wise bipartition `(x, u) | (y, v)` of a four-string kernel `A`. -/
def colwise {n : ℕ} (A : Four n) : Bits n × Bits n → Bits n × Bits n → ℤ :=
  fun p q => A p.1 q.1 p.2 q.2

/-- Data of a crossing-equality piece family at string length `lam`. -/
structure Family (lam : ℕ) where
  d : ℤ
  I : Finset ℤ
  A : ℤ → Four lam
  crow : ℤ → ℕ
  ccol : ℤ → ℕ

/-- Validity of a crossing-equality piece family with parameters `(ρ, c)` at string length `lam`. -/
structure Family.Is {lam : ℕ} (P : Family lam) (ρ : ℝ) (c : ℕ) : Prop where
  d_pos : 1 ≤ P.d
  sum_eq : ∀ x y u v, ∑ i ∈ P.I, P.A i x y u v = P.d * cross x y u v
  row : ∀ i ∈ P.I, FactorsThrough (rowwise (P.A i)) (P.crow i) (2 ^ (2 * lam) ^ c)
  col : ∀ i ∈ P.I, FactorsThrough (colwise (P.A i)) (P.ccol i) (2 ^ (2 * lam) ^ c)
  caps : ∀ i ∈ P.I, ((P.crow i + P.ccol i : ℕ) : ℝ) ≤ 4 * ρ * lam + c * Real.logb 2 (2 * lam)
  card_I : #P.I ≤ (2 * lam) ^ c
  abs_d : P.d < 2 ^ (2 * lam) ^ c
  abs_I : ∀ i ∈ P.I, |i| < 2 ^ (2 * lam) ^ c
  abs_A : ∀ i ∈ P.I, ∀ x y u v, |P.A i x y u v| < 2 ^ (2 * lam) ^ c

namespace Eight

/-- A block of three bits `p = (p₁, p₂, p₃)`. -/
abbrev Block : Type := Bool × Bool × Bool

/-- Bitwise XOR `p ⊕ q` on 3-bit blocks. -/
def bxor (p q : Block) : Block := (p.1 ^^ q.1, p.2.1 ^^ q.2.1, p.2.2 ^^ q.2.2)

/-- Octonion sign exponent
`φ(p, q) = ∑_{1 ≤ i ≤ j ≤ 3} p_i q_j + q₁p₂p₃ + p₁q₂p₃ + p₁p₂q₃`. -/
def phi (p q : Block) : ℕ :=
  p.1.toNat * q.1.toNat + p.1.toNat * q.2.1.toNat + p.1.toNat * q.2.2.toNat +
    p.2.1.toNat * q.2.1.toNat + p.2.1.toNat * q.2.2.toNat + p.2.2.toNat * q.2.2.toNat +
    q.1.toNat * p.2.1.toNat * p.2.2.toNat + p.1.toNat * q.2.1.toNat * p.2.2.toNat +
    p.1.toNat * p.2.1.toNat * q.2.2.toNat

/-- Octonion multiplication sign `σ(p, q) = (-1)^{φ(p, q)}`. -/
def sigma (p q : Block) : ℤ := (-1) ^ phi p q

/-- First form of the Degen-Graves eight-square sign rule: whenever `p ⊕ q = p' ⊕ q'` and `q ≠ q'`,
`σ(p, q)σ(p', q') + σ(p, q')σ(p', q) = 0`. -/
def Signs : Prop :=
  ∀ p q p' q' : Block, bxor p q = bxor p' q' → q ≠ q' →
    sigma p q * sigma p' q' + sigma p q' * sigma p' q = 0

/-- Signed XOR-fiber factor `ψ_k(p, q) = [p ⊕ q = k] · σ(p, q)`. -/
def psi (k p q : Block) : ℤ := if bxor p q = k then sigma p q else 0

/-- Row-factored 3-bit block kernel `R(x, y, u, v) = ∑_k ψ_k(x, y) · ψ_k(v, u)`. -/
def Rb (x y u v : Block) : ℤ := ∑ k, psi k x y * psi k v u

/-- Column-factored 3-bit block kernel `C(x, y, u, v) = ∑_k ψ_k(x, u) · ψ_k(v, y)`. -/
def Cb (x y u v : Block) : ℤ := ∑ k, psi k x u * psi k v y

/-- Number of 3-bit blocks `t = ⌈lam / 3⌉`. -/
def tOf (lam : ℕ) : ℕ := (lam + 2) / 3

/-- Zero-padded `j`-th bit of `x : Bits lam`. -/
def bitAt {lam : ℕ} (x : Bits lam) (j : ℕ) : Bool :=
  if h : j < lam then x ⟨j, h⟩ else false

/-- `s`-th 3-bit block of `x : Bits lam` after zero padding. -/
def blockAt {lam : ℕ} (x : Bits lam) (s : ℕ) : Block :=
  (bitAt x (3 * s), bitAt x (3 * s + 1), bitAt x (3 * s + 2))

/-- Generating polynomial `∏_{s < t} (R(x_s, y_s, u_s, v_s) + T · C(x_s, y_s, u_s, v_s))`. -/
noncomputable def prodRC {lam : ℕ} (x y u v : Bits lam) : ℤ[X] :=
  ∏ s ∈ range (tOf lam),
    (C (Rb (blockAt x s) (blockAt y s) (blockAt u s) (blockAt v s)) +
      X * C (Cb (blockAt x s) (blockAt y s) (blockAt u s) (blockAt v s)))

/-- `i`-th eight-square piece `A_i`: coefficient of `T^i` in `prodRC`. -/
noncomputable def A (lam i : ℕ) : Four lam := fun x y u v => (prodRC x y u v).coeff i

/-- Row communication budget `c_i^row = min(2·lam, 4t + 3i)`. -/
def crow (lam i : ℕ) : ℕ := min (2 * lam) (4 * tOf lam + 3 * i)

/-- Column communication budget `c_i^col = min(2·lam, 7t - 3i)`. -/
def ccol (lam i : ℕ) : ℕ := min (2 * lam) (7 * tOf lam - 3 * i)

/-- Eight-square per-level communication saving rate `ρ = 11 / 12`. -/
noncomputable def rho : ℝ := 11 / 12

/-- Full pure-Mathlib statement of the eight-square crossing-piece decomposition. -/
structure LemPieces : Prop where
  a_sum : ∀ lam : ℕ, 1 ≤ lam → ∀ x y u v : Bits lam,
    ∑ i ∈ range (tOf lam + 1), A lam i x y u v = 2 ^ tOf lam * cross x y u v
  a_abs : ∀ lam i : ℕ, 1 ≤ lam → i ≤ tOf lam → ∀ x y u v : Bits lam,
    |A lam i x y u v| ≤ 2 ^ tOf lam
  b_row : ∀ lam i : ℕ, 1 ≤ lam → i ≤ tOf lam → FactorsLe (rowwise (A lam i)) (crow lam i) (2 ^ tOf lam)
  b_col : ∀ lam i : ℕ, 1 ≤ lam → i ≤ tOf lam → FactorsLe (colwise (A lam i)) (ccol lam i) (2 ^ tOf lam)
  c_row : ∀ lam i : ℕ, 1 ≤ lam → i ≤ tOf lam → crow lam i ≤ 2 * lam
  c_col : ∀ lam i : ℕ, 1 ≤ lam → i ≤ tOf lam → ccol lam i ≤ 2 * lam
  c_sum_t : ∀ lam i : ℕ, 1 ≤ lam → i ≤ tOf lam → crow lam i + ccol lam i ≤ 11 * tOf lam
  c_sum : ∀ lam i : ℕ, 1 ≤ lam → i ≤ tOf lam →
    ((crow lam i + ccol lam i : ℕ) : ℝ) ≤ 4 * rho * lam + 8

/-- Packaging of the `t + 1` eight-square pieces as a `CrossingPieces.Family lam`. -/
noncomputable def eightFamily (lam : ℕ) : Family lam where
  d := 2 ^ tOf lam
  I := (range (tOf lam + 1)).image Nat.cast
  A := fun z => if 0 ≤ z then A lam z.toNat else fun _ _ _ _ => 0
  crow := fun z => if 0 ≤ z then crow lam z.toNat else 0
  ccol := fun z => if 0 ≤ z then ccol lam z.toNat else 0

end Eight

end TruthMines.Core.Combinatorics.CrossingPieces
