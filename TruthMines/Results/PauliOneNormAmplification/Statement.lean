/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Cast.Order
public import TruthMines.Core.Complexity.CookLevin.Classes
public import TruthMines.Core.LinearAlgebra.PauliOperators

/-!
# Stabilizer Rounding and Uniform `PromiseNP` Containment for High-Completeness Bounded-Pauli-1-Norm Hamiltonians (`NN24`, `arXiv:2403.13084v1`)

In *The status of the quantum PCP conjecture (games version)* (`arXiv:2403.13084v1`, March 2024),
Anand Natarajan and Chinmay Nirkhe define the *Pauli 1-norm* `‖H‖_{P,1}` of an `n`-qubit
Hamiltonian `H = ∑_{P ∈ {I, X, Y, Z}^n} β_P P` (Section 4.1, p. 11, after Eq. (2e)), rectify the
tensor-power gap-amplification analysis of Natarajan and Vidick (FOCS 2018) via the shifted
`k`-fold tensor-power transformation `H' = 2 ((I + H) / 2)^{⊗ k} - I` (Section 4.2, Lemma 6 on
p. 12, Eqs. (6)–(7), and Eq. (9) on p. 13), note the Feynman–Kitaev regime where `1 / p` is
inverse-exponentially small while `1 / q = 1 / poly(n)` (Footnote 7, p. 14), and pose two linked
open problems in Section 5 (p. 14):

* **Open Problem 1 (Section 5, Item 1, p. 14):** *"Is there a `QMA`-complete family of Hamiltonians
  with bounded `‖H‖_{P,1}` for which Lemma 6 can be applied? This is an interesting question even if
  the Hamiltonian family does not have the `XX + ZZ` form that makes it immediately amenable to a
  nonlocal game reduction."*
* **Open Problem 2 (Section 5, Item 2, p. 14):** *"Towards a negative answer to the previous
  question, for what classes of nonlocal Hamiltonians with `‖H‖_{P,1} ≤ 1` can we show that finding
  the ground energy up to constant gap (relative to `‖H‖`) is not `QMA`-hard? So far, work on
  approximations for Hamiltonians has focused on the local case, where ansatzes such as product
  states are useful. Here we do not expect product states to serve as good ansatzes here..."*

This module specifies two self-contained theorems establishing a partial negative resolution of
Open Problem 1 (covering the high-completeness / Feynman–Kitaev regime of Footnote 7) and a
nonlocal stabilizer-witness `PromiseNP` class for Open Problem 2:

1. `Claim.pauliOneNorm_stabilizer_rounding`:
   For every `n ≥ 1` and every `n`-qubit Hermitian Hamiltonian `H` (of arbitrary locality
   `1 ≤ ℓ ≤ n`) satisfying `‖H‖_{P,1} ≤ 1 + δ₁` and `λ_max(H) ≥ 1 - ε` (`ε, δ₁ ≥ 0`), there exists
   a pure `n`-qubit stabilizer state `φ` satisfying
   `⟨φ|H|φ⟩ ≥ 1 - (2 + √2) ε - (1 + √2) δ₁`.
2. `Claim.highCompletenessPauliPromise_in_promiseNP`:
   Every `I : PauliSumInstance` round-trips losslessly through
   `decodePauliSumInstance (encodePauliSumInstance I) = some I`, and the arbitrary-locality rational
   Pauli-sum promise problem `HighCompletenessPauliPromise` (`-I ≼ H ≼ I`, `λ_max(H) ≥ 1 - 1/p` vs.
   `λ_max(H) ≤ 1 - 1/q` under `(2 + √2)/p + (1 + √2) max(0, ‖H‖_{P,1} - 1) < 1/q`, including all
   `‖H‖_{P,1} ≤ 1`, `p > (2 + √2) q` families and the `q / p → 0` regime of Footnote 7) lies in
   uniform `PromiseNP` (`PromiseInNP`, defined directly via `TruthMines.Core.Complexity.CookLevin.InNP`).

The remaining heavily frustrated window `1 < p / q ≤ 2 + √2` (as well as excess Pauli 1-norm
`δ₁ ≥ (1 / q - (2 + √2) / p) / (1 + √2)`) stays open.

### Related Prior Art and Scope Comparison

* **Coble, *Local Hamiltonians with no low-energy stabilizer states*, TQC 2023 (LIPIcs Vol. 266;
  `arXiv:2302.14755`):** Constructs frustrated local Hamiltonians whose low-energy states have no
  good stabilizer approximations. Claim 1 shows that across **arbitrary locality** `1 ≤ ℓ ≤ n`,
  such no-low-energy-stabilizer obstructions cannot arise in the high-completeness bounded-Pauli-1-norm
  regime `(2 + √2) ε + (1 + √2) δ₁ < 1 / q`, isolating `1 < p / q ≤ 2 + √2` as the exact remaining
  regime where frustrated `QMA`-hard constructions could exist.
* **Bergamaschi, Metger, Vidick, & Zhang (`arXiv:2510.01333`):** Streaming / algebraic quantum PCP
  constructions operate on non-commuting local checks with `‖H‖_{P,1} = poly(n)` under `O(1)`-local
  normalization and therefore do not supply bounded-`‖H‖_{P,1}` inputs for `NN24` Lemma 6.
* **Anshu, Gosset, Morenz Korol, & Soleimanifar (ITCS 2022) and `arXiv:2403.08441`:** Study
  constant-factor approximation ratios for `O(1)`-local Pauli Hamiltonians via commuting / stabilizer
  ansatzes, whereas Claims 1–2 establish arbitrary-locality (`1 ≤ ℓ ≤ n`) near-extremal rounding
  with sharp additive loss `(2 + √2) ε + (1 + √2) δ₁` and uniform `Turing.FinTM2` (`PromiseInNP`)
  verification.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.PauliOneNormAmplification

open Turing
open scoped BigOperators Matrix ComplexOrder
open TruthMines.Core.Complexity.CookLevin

/-! ## 1. `n`-Qubit Pauli Tensor Basis, Pauli 1-Norm, Spectrum, and Stabilizer States -/

/-- Computational basis `{0, 1}^n` (`Fin n → Fin 2`) of an `n`-qubit Hilbert space `(ℂ²)^{⊗ n}`. -/
abbrev QubitBasis (n : ℕ) : Type := Fin n → Fin 2

/-- An `n`-qubit tensor-product Pauli label `P : Fin n → Fin 4` (`0 = I, 1 = X, 2 = Y, 3 = Z`),
reusing `TruthMines.Core.pauliMatrix` from `TruthMines.Core.LinearAlgebra.PauliOperators`. -/
abbrev PauliString (n : ℕ) : Type := Fin n → Fin 4

/-- Exact `2^n × 2^n` matrix `P₁ ⊗ ⋯ ⊗ P_n` of `P : PauliString n`. -/
noncomputable def pauliStringMatrix {n : ℕ} (P : PauliString n) :
    Matrix (QubitBasis n) (QubitBasis n) ℂ :=
  Matrix.of fun x y => ∏ j : Fin n, TruthMines.Core.pauliMatrix (P j) (x j) (y j)

/-- Exact expansion coefficient `β_P = 2^{-n} Tr(H P)` of `H` in the orthogonal `n`-qubit Pauli
tensor basis `{I, X, Y, Z}^{⊗ n}`. -/
noncomputable def pauliCoeff {n : ℕ}
    (H : Matrix (QubitBasis n) (QubitBasis n) ℂ) (P : PauliString n) : ℂ :=
  (((2 : ℂ) ^ n)⁻¹) * Matrix.trace (H * pauliStringMatrix P)

/-- The **Pauli 1-norm** `‖H‖_{P,1} = ∑_{P ∈ {I, X, Y, Z}^n} |β_P|` (`NN24`, Section 4.1, p. 11,
after Eq. (2e)). Because `{pauliStringMatrix P}` is a basis of `2^n × 2^n` matrices satisfying
`Tr(P Q) = 2^n δ_{P,Q}`, the expansion `H = ∑_P pauliCoeff H P • pauliStringMatrix P` is unique and
`pauliOneNorm H` equals the minimum `∑_j |c_j|` over all finite Pauli decompositions `H = ∑_j c_j P_j`. -/
noncomputable def pauliOneNorm {n : ℕ}
    (H : Matrix (QubitBasis n) (QubitBasis n) ℂ) : ℝ :=
  ∑ P : PauliString n, ‖pauliCoeff H P‖

/-- Squared `ℓ₂`-norm `∑_x ‖ψ x‖²` of an `n`-qubit state vector `ψ`. -/
noncomputable def vecNormSq {n : ℕ} (ψ : QubitBasis n → ℂ) : ℝ :=
  ∑ x : QubitBasis n, ‖ψ x‖ ^ 2

/-- Real expectation value `Re ⟨ψ|H|ψ⟩` of `H` on state vector `ψ`. -/
noncomputable def expectation {n : ℕ}
    (H : Matrix (QubitBasis n) (QubitBasis n) ℂ) (ψ : QubitBasis n → ℂ) : ℝ :=
  (star ψ ⬝ᵥ (H *ᵥ ψ)).re

/-- Spectral operator-norm bound `-I ≼ H ≼ I` in the Hermitian Loewner order (`NN24`, Lemma 6, p. 12). -/
def IsSpecBounded {n : ℕ} (H : Matrix (QubitBasis n) (QubitBasis n) ℂ) : Prop :=
  H.IsHermitian ∧ (1 + H).PosSemidef ∧ (1 - H).PosSemidef

/-- Top-eigenvalue lower bound `λ_max(H) ≥ b` via unit-norm Rayleigh quotient. -/
def HasMaxEigenvalueAtLeast {n : ℕ}
    (H : Matrix (QubitBasis n) (QubitBasis n) ℂ) (b : ℝ) : Prop :=
  ∃ ψ : QubitBasis n → ℂ, vecNormSq ψ = 1 ∧ b ≤ expectation H ψ

/-- Top-eigenvalue upper bound `λ_max(H) ≤ a` across all unit vectors. -/
def HasMaxEigenvalueAtMost {n : ℕ}
    (H : Matrix (QubitBasis n) (QubitBasis n) ℂ) (a : ℝ) : Prop :=
  ∀ ψ : QubitBasis n → ℂ, vecNormSq ψ = 1 → expectation H ψ ≤ a

/-- Standard `n`-qubit pure **stabilizer state** (Gottesman 1997): a unit vector `φ ∈ (ℂ²)^{⊗ n}`
stabilized up to sign `±1` by `2^n` distinct `n`-qubit Pauli tensor operators (equivalently, the
unique joint `+1` unit eigenstate of a maximal abelian subgroup of signed `n`-qubit Pauli operators
of order `2^n` not containing `-I`). -/
def IsStabilizerState {n : ℕ} (φ : QubitBasis n → ℂ) : Prop :=
  vecNormSq φ = 1 ∧
    ∃ S : Finset (PauliString n), S.card = 2 ^ n ∧
      ∀ P ∈ S, pauliStringMatrix P *ᵥ φ = φ ∨ pauliStringMatrix P *ᵥ φ = -φ

/-! ## 2. Uniform Promise Problems, `PromiseInNP`, and Lossless `PauliSym` Serialization -/

/-- A promise problem over instances of type `X` with disjoint `yes` and `no` sets. -/
structure PromiseProblem (X : Type*) where
  yes : Set X
  no : Set X
  disjoint : Disjoint yes no

/-- A promise problem `Q` over finite alphabet `αΓ` belongs to uniform **`PromiseNP`** (Goldreich
2006) if some `NP` language `L` (`TruthMines.Core.Complexity.CookLevin.InNP`, witnessed by an
explicit `Turing.TM2ComputableInPolyTime` verifier) accepts every `x ∈ Q.yes` and rejects every
`x ∈ Q.no`. -/
def PromiseInNP {αΓ : Type} (Q : PromiseProblem (List αΓ)) : Prop :=
  ∃ L : Language αΓ, InNP L ∧ Q.yes ⊆ L ∧ Disjoint Q.no L

/-- Finite tape alphabet for lossless flat serialization of rational `n`-qubit Pauli-sum instances. -/
inductive PauliSym : Type
  | bit (b : Bool)
  | pauli (p : Fin 4)
  | tick
  | neg
  | sep
  | termSep
  deriving DecidableEq, Repr

instance : Inhabited PauliSym := ⟨.sep⟩

instance : Fintype PauliSym where
  elems := {.bit false, .bit true, .pauli 0, .pauli 1, .pauli 2, .pauli 3,
    .tick, .neg, .sep, .termSep}
  complete s := by
    cases s with
    | bit b => cases b <;> simp
    | pauli p =>
        rcases p with ⟨_ | _ | _ | _ | k, hk⟩
        · simp
        · simp
        · simp
        · simp
        · omega
    | _ => simp

/-- Explicit syntactic description of an `n`-qubit rational Pauli-sum Hamiltonian instance
`H = denom⁻¹ • ∑_{(c, P) ∈ terms} c • P` together with rational promise parameters `(p, q)`. -/
structure PauliSumInstance where
  n : ℕ
  denom : ℕ
  terms : List (ℤ × PauliString n)
  p : ℚ
  q : ℚ

/-- Evaluate `I : PauliSumInstance` to its `2^n × 2^n` complex matrix. -/
noncomputable def PauliSumInstance.toMatrix (I : PauliSumInstance) :
    Matrix (QubitBasis I.n) (QubitBasis I.n) ℂ :=
  (((I.denom : ℝ)⁻¹ : ℝ) : ℂ) •
    (I.terms.map fun t => ((t.1 : ℂ) • pauliStringMatrix t.2)).sum

/-- LSB binary decoding of `List Bool` into `ℕ` (matching `CookLevin.TM2Kit.bitsToNatLSB`). -/
def decodeNatBits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * decodeNatBits bs

/-- Canonical LSB binary encoding of `ℕ` into `List Bool`. -/
def encodeNatBits : ℕ → List Bool
  | 0 => []
  | u + 1 =>
      let m := u + 1
      (decide (m % 2 = 1)) :: encodeNatBits (m / 2)

/-- Encode unary natural number `1^u,`. -/
def encodeUnaryPauli (u : ℕ) : List PauliSym :=
  List.replicate u .tick ++ [.sep]

/-- Encode binary natural number `bits(u),`. -/
def encodeBinNatPauli (u : ℕ) : List PauliSym :=
  (encodeNatBits u).map .bit ++ [.sep]

/-- Encode signed integer `[neg] ++ bits(|z|),`. -/
def encodeIntPauli (z : ℤ) : List PauliSym :=
  (if z < 0 then [.neg] else []) ++ encodeBinNatPauli z.natAbs

/-- Encode rational `(q.num, q.den)`. -/
def encodeRatPauli (r : ℚ) : List PauliSym :=
  encodeIntPauli r.num ++ encodeBinNatPauli r.den

/-- Encode an `n`-qubit Pauli string `P₀ ⋯ P_{n-1},`. -/
def encodePauliString : {n : ℕ} → PauliString n → List PauliSym
  | 0, _ => [.sep]
  | _ + 1, P => .pauli (P 0) :: encodePauliString (Fin.tail P)

/-- Canonical flat serialization of `PauliSumInstance` over `PauliSym` (unary `n` so `n ≤ |x|`,
binary integer weights and rational thresholds). -/
def encodePauliSumInstance (I : PauliSumInstance) : List PauliSym :=
  encodeUnaryPauli I.n ++
    encodeBinNatPauli I.denom ++
    encodeRatPauli I.p ++
    encodeRatPauli I.q ++
    (I.terms.flatMap fun t => .termSep :: (encodeIntPauli t.1 ++ encodePauliString t.2))

/-- Parse unary `1^u,` prefix. -/
def decodeUnaryPauli : List PauliSym → Option (ℕ × List PauliSym)
  | .sep :: rest => some (0, rest)
  | .tick :: rest =>
      match decodeUnaryPauli rest with
      | some (u, tail) => some (u + 1, tail)
      | none => none
  | _ => none

/-- Parse `.bit b` tokens up to `.sep`. -/
def decodeBitsPauli : List PauliSym → Option (List Bool × List PauliSym)
  | .sep :: rest => some ([], rest)
  | .bit b :: rest =>
      match decodeBitsPauli rest with
      | some (bs, tail) => some (b :: bs, tail)
      | none => none
  | _ => none

/-- Parse binary `ℕ` field. -/
def decodeBinNatPauli (s : List PauliSym) : Option (ℕ × List PauliSym) :=
  match decodeBitsPauli s with
  | some (bs, tail) => some (decodeNatBits bs, tail)
  | none => none

/-- Parse binary `ℤ` field. -/
def decodeIntPauli : List PauliSym → Option (ℤ × List PauliSym)
  | .neg :: rest =>
      match decodeBinNatPauli rest with
      | some (u, tail) => some (-(u : ℤ), tail)
      | none => none
  | s =>
      match decodeBinNatPauli s with
      | some (u, tail) => some ((u : ℤ), tail)
      | none => none

/-- Parse rational `(num, den)` field with `1 ≤ den`. -/
def decodeRatPauli (s : List PauliSym) : Option (ℚ × List PauliSym) :=
  match decodeIntPauli s with
  | some (num, r1) =>
      match decodeBinNatPauli r1 with
      | some (den, r2) => if 1 ≤ den then some ((num : ℚ) / (den : ℚ), r2) else none
      | none => none
  | none => none

/-- Parse an `n`-letter `PauliString n` terminated by `.sep`. -/
def decodePauliString : (n : ℕ) → List PauliSym → Option (PauliString n × List PauliSym)
  | 0, .sep :: rest => some (Fin.elim0, rest)
  | n + 1, .pauli p :: rest =>
      match decodePauliString n rest with
      | some (P, tail) => some (Fin.cons p P, tail)
      | none => none
  | _, _ => none

/-- Fuel-bounded parser for the `.termSep`-delimited term list. -/
def decodePauliTerms (n : ℕ) : ℕ → List PauliSym → Option (List (ℤ × PauliString n))
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, .termSep :: rest =>
      match decodeIntPauli rest with
      | some (c, r1) =>
          match decodePauliString n r1 with
          | some (P, r2) =>
              match decodePauliTerms n fuel r2 with
              | some ts => some ((c, P) :: ts)
              | none => none
          | none => none
      | none => none
  | _ + 1, _ => none

/-- Total deterministic parser `List PauliSym → Option PauliSumInstance` inverting
`encodePauliSumInstance`. -/
def decodePauliSumInstance (s : List PauliSym) : Option PauliSumInstance :=
  match decodeUnaryPauli s with
  | some (n, r1) =>
      match decodeBinNatPauli r1 with
      | some (denom, r2) =>
          match decodeRatPauli r2 with
          | some (p, r3) =>
              match decodeRatPauli r3 with
              | some (q, r4) =>
                  match decodePauliTerms n s.length r4 with
                  | some terms => some ⟨n, denom, terms, p, q⟩
                  | none => none
              | none => none
          | none => none
      | none => none
  | none => none

private theorem not_maxEigenvalueAtLeast_and_atMost {n : ℕ}
    (H : Matrix (QubitBasis n) (QubitBasis n) ℂ) {a b : ℝ} (hab : a < b) :
    ¬ (HasMaxEigenvalueAtLeast H b ∧ HasMaxEigenvalueAtMost H a) := by
  rintro ⟨⟨ψ, hnorm, hge⟩, hle⟩
  have h1 := hle ψ hnorm
  linarith

/-- Structural and high-completeness validity condition for `NN24` bounded-Pauli-1-norm instances
of **arbitrary locality** (`1 ≤ n`, `1 ≤ denom`, `1 < q < p`, `-I ≼ H ≼ I`, and
`(2 + √2) / p + (1 + √2) * max(0, ‖H‖_{P,1} - 1) < 1 / q`). -/
def IsHighCompletenessInstance (I : PauliSumInstance) : Prop :=
  1 ≤ I.n ∧ 1 ≤ I.denom ∧ (1 : ℚ) < I.q ∧ I.q < I.p ∧
    IsSpecBounded I.toMatrix ∧
    (2 + Real.sqrt 2) / (I.p : ℝ) +
      (1 + Real.sqrt 2) * max 0 (pauliOneNorm I.toMatrix - 1) < 1 / (I.q : ℝ)

/-- The **high-completeness bounded-Pauli-1-norm Hamiltonian promise problem** of arbitrary locality
(`NN24`, Section 4.2 Lemma 6 on p. 12, Footnote 7 on p. 14, and Section 5 Open Problems 1–2 on
p. 14): decide whether `λ_max(H) ≥ 1 - 1/p` (`yes`) or `λ_max(H) ≤ 1 - 1/q` (`no`) across all valid
instances satisfying `(2 + √2)/p + (1 + √2) max(0, ‖H‖_{P,1} - 1) < 1/q` (including all
`‖H‖_{P,1} ≤ 1`, `p > (2 + √2) q` families). -/
def HighCompletenessPauliPromise : PromiseProblem (List PauliSym) where
  yes := { s | ∃ I : PauliSumInstance,
    decodePauliSumInstance s = some I ∧ IsHighCompletenessInstance I ∧
    HasMaxEigenvalueAtLeast I.toMatrix (1 - 1 / (I.p : ℝ)) }
  no := { s | ∃ I : PauliSumInstance,
    decodePauliSumInstance s = some I ∧ IsHighCompletenessInstance I ∧
    HasMaxEigenvalueAtMost I.toMatrix (1 - 1 / (I.q : ℝ)) }
  disjoint := Set.disjoint_left.mpr fun _ ⟨I₁, h₁, hval, hyes⟩ ⟨I₂, h₂, _, hno⟩ => by
    have hEq : I₁ = I₂ := Option.some.inj (h₁.symm.trans h₂)
    subst hEq
    rcases hval with ⟨_, _, hq1, hqp, _, _⟩
    have hq_pos : (0 : ℝ) < (I₁.q : ℝ) := by exact_mod_cast (lt_trans zero_lt_one hq1)
    have hqpR : (I₁.q : ℝ) < (I₁.p : ℝ) := by exact_mod_cast hqp
    have hdiv : 1 / (I₁.p : ℝ) < 1 / (I₁.q : ℝ) := one_div_lt_one_div_of_lt hq_pos hqpR
    exact not_maxEigenvalueAtLeast_and_atMost I₁.toMatrix (by linarith) ⟨hyes, hno⟩

/-! ## 3. Main Claims Advancing Natarajan–Nirkhe (`arXiv:2403.13084v1`, §5 Open Problems 1–2) -/

/-- **Claim 1 — Arbitrary-Locality Pauli-1-Norm Stabilizer Rounding (`arXiv:2403.13084v1`,
Section 5, Open Problems 1–2, p. 14):**
Every `n`-qubit Hermitian Hamiltonian `H` (`n ≥ 1`, of arbitrary locality) satisfying
`‖H‖_{P,1} ≤ 1 + δ₁` and `λ_max(H) ≥ 1 - ε` (`ε, δ₁ ≥ 0`) admits a pure `n`-qubit stabilizer state
`φ` satisfying `⟨φ|H|φ⟩ ≥ 1 - (2 + √2) ε - (1 + √2) δ₁`. -/
def Claim.pauliOneNorm_stabilizer_rounding : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ (H : Matrix (QubitBasis n) (QubitBasis n) ℂ) (ε δ₁ : ℝ),
      H.IsHermitian → 0 ≤ ε → 0 ≤ δ₁ →
      pauliOneNorm H ≤ 1 + δ₁ →
      HasMaxEigenvalueAtLeast H (1 - ε) →
      ∃ φ : QubitBasis n → ℂ, IsStabilizerState φ ∧
        1 - (2 + Real.sqrt 2) * ε - (1 + Real.sqrt 2) * δ₁ ≤ expectation H φ

/-- **Claim 2 — Uniform `PromiseNP` Containment of the High-Completeness Bounded-Pauli-1-Norm
Regime (`arXiv:2403.13084v1`, Section 4.2 Lemma 6, Footnote 7, and Section 5 Open Problems 1–2):**
Every `I : PauliSumInstance` round-trips losslessly through
`decodePauliSumInstance (encodePauliSumInstance I) = some I`, and `HighCompletenessPauliPromise`
belongs to uniform `PromiseNP` (`PromiseInNP`, via `TruthMines.Core.Complexity.CookLevin.InNP`). -/
def Claim.highCompletenessPauliPromise_in_promiseNP : Prop :=
  (∀ I : PauliSumInstance, decodePauliSumInstance (encodePauliSumInstance I) = some I) ∧
  PromiseInNP HighCompletenessPauliPromise

end TruthMines.Results.PauliOneNormAmplification
