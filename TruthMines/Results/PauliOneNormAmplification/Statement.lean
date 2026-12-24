/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Cast.Order
public import TruthMines.Core.Complexity.CookLevin.Classes

/-!
# Stabilizer Rounding, `PromiseNP` Containment, and Amplification Thresholds for Bounded-Pauli-1-Norm Hamiltonians (`NN24`, `arXiv:2403.13084`)

In *The status of the quantum PCP conjecture (games version)* (`arXiv:2403.13084v1`, March 2024,
Sections 4.1–4.2, Lemma 6 & Footnote 5, and Section 5, Open Problems 1–2, pp. 9–12), Anand
Natarajan and Chinmay Nirkhe introduce the *Pauli 1-norm* `‖H‖_{P,1}` of an `n`-qubit Hamiltonian
`H = ∑_{P ∈ {I, X, Y, Z}^n} β_P P` (Equations (8)–(9)), rectify the tensor-power gap amplification
analysis of Natarajan and Vidick (FOCS 2018) via the shifted `k`-fold tensor-power transformation
`H' = 2 ((I + H) / 2)^{⊗ k} - I` (Lemma 6, Equation (16)), and pose two linked stepping-stone open
problems toward the quantum games PCP conjecture:

* **Open Problem 1 (Section 5, Item 1, p. 11):** *"Is there a `QMA`-complete family of Hamiltonians
  with bounded `‖H‖_{P,1}` for which Lemma 6 can be applied? This is an interesting question even if
  the Hamiltonian family does not have the `XX + ZZ` form that makes it immediately amenable to a
  nonlocal game reduction."* (Footnote 5 on p. 11 notes that in Feynman–Kitaev circuit-to-Hamiltonian
  constructions `1 / p` is inverse-exponentially small while `1 / q = 1 / poly(n)`.)
* **Open Problem 2 (Section 5, Item 2, p. 12):** *"Towards a negative answer to the previous
  question, for what classes of nonlocal Hamiltonians with `‖H‖_{P,1} ≤ 1` can we show that finding
  the ground energy up to constant gap (relative to `‖H‖`) is not `QMA`-hard? So far, work on
  approximations for Hamiltonians has focused on the local case, where ansatzes such as product
  states are useful. Here we do not expect product states to serve as good ansatzes here..."*

This module specifies two self-contained theorems directly advancing Open Problems 1 and 2:

1. `Claim.pauliOneNorm_stabilizer_rounding_dichotomy`:
   * **Universal arbitrary-locality stabilizer rounding:** For every `n ≥ 1` and every `n`-qubit
     Hermitian Hamiltonian `H` (of arbitrary locality `1 ≤ ℓ ≤ n`) with `‖H‖_{P,1} ≤ 1 + δ₁` and
     `λ_max(H) ≥ 1 - ε`, there exists a pure `n`-qubit stabilizer state `φ` satisfying
     `⟨φ|H|φ⟩ ≥ 1 - (2 + √2) ε - (1 + √2) δ₁`.
   * **Exponential failure of product-state ansatzes (Open Problem 2 separation):** For every
     `m ≥ 1`, there exists a `(2m)`-qubit Hermitian Hamiltonian `H_m` with `-I ≼ H_m ≼ I`,
     `‖H_m‖_{P,1} = 1`, and `λ_max(H_m) = 1` (`ε = 0`, `δ₁ = 0`) on which every `(2m)`-qubit product
     state has expectation at most `(1 / 3)^m`.
   * **Sharp `1 + 1/√2` anti-commuting bound and 2-local traceless lower-bound family:** When the
     non-identity Pauli support of `H` pairwise anti-commutes, stabilizer rounding achieves the
     sharp constant `1 - (1 + 1/√2) ε - (1/√2) δ₁`; conversely, for every `n ≥ 2` and every
     `ε ∈ (0, 1 - 1/√2]`, there exists a 2-local traceless `n`-qubit Hamiltonian `H` with
     `-I ≼ H ≼ I`, `‖H‖_{P,1} = 1`, and `λ_max(H) = 1 - ε` on which every `n`-qubit stabilizer state
     has expectation at most `1 - (1 + 1/√2) ε`.
2. `Claim.natarajanNirkhe_amplification_np_and_thresholds`:
   * **Uniform `PromiseNP` containment of the high-completeness bounded-Pauli-1-norm regime:** The
     arbitrary-locality rational Pauli-sum promise problem `HighCompletenessPauliPromise` (`-I ≼ H ≼ I`,
     `λ_max(H) ≥ 1 - 1/p` vs. `λ_max(H) ≤ 1 - 1/q` under `(2 + √2)/p + (1 + √2) max(0, ‖H‖_{P,1} - 1) < 1/q`,
     covering all `‖H‖_{P,1} ≤ 1`, `p > (2 + √2) q` families, Lemma 6's linearized `p > 2 q` regime
     above `2 + √2`, and Footnote 5's `q / p → 0` regime) lies in uniform `PromiseNP` (via
     `TruthMines.Core.Complexity.CookLevin.InNP`), and therefore cannot be `QMA`-hard under
     polynomial-time reductions unless `PromiseQMA ⊆ PromiseNP`.
   * **Tight spectral-ratio ceiling and Pauli-1-norm growth lower bound for Lemma 6:** For all
     `n ≥ 1`, `k ≥ 1`, and `1 ≤ q ≤ p`, `natarajanNirkheAmplify k` (`2 ((I + H)/2)^{⊗ k} - I`) has
     worst-case amplified eigenvalue gap at most `2 (1 - q / p)` (vanishing whenever `p / q → 1`, as
     in Pauli-1-norm-normalized perturbative `XX + ZZ` reductions) and, whenever `Tr(H) ≥ 0`,
     amplified Pauli 1-norm at least `2 ((1 + ‖H‖_{P,1}) / 2)^k - 1` (matching Lemma 6's upper bound
     `2 ((1 + ‖H‖_{P,1}) / 2)^k + 1` up to an additive `2` and forcing `‖H‖_{P,1} ≤ 1 + O(1 / k)`
     when `k = Θ(q) → ∞`).
   * **Polynomial-time reduction into the remaining constant-ratio window (`1 < r ≤ 2 + √2`):** For
     every locality `ℓ ≥ 1` and every rational ratio `r > 1`, the constant-promise-gap `ℓ`-local
     unit-Pauli-1-norm problem (`λ_max ≥ 1 - 1/r` vs. `λ_max ≤ 0`, `‖H̃‖_{P,1} ≤ 1`) reduces in
     deterministic polynomial time (`TM2ComputableInPolyTime`) to the growing-`q` (`q ≥ n`)
     `ℓ`-local unit-Pauli-1-norm `NN24` Lemma 6 regime (`λ_max ≥ 1 - 1/(r q)` vs. `≤ 1 - 1/q`),
     showing that resolving the remaining constant-ratio window `1 < r ≤ 2 + √2` requires resolving
     constant-gap unit-Pauli-1-norm `ℓ`-local Hamiltonians.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.PauliOneNormAmplification

open Turing
open scoped BigOperators Matrix ComplexOrder
open TruthMines.Core.Complexity.CookLevin

/-! ## 1. `n`-Qubit Pauli Tensor Basis, Pauli 1-Norm, Spectrum, and Stabilizer / Product States -/

/-- Computational basis `{0, 1}^n` of an `n`-qubit Hilbert space `(ℂ²)^{⊗ n}`. -/
abbrev QubitBasis (n : ℕ) : Type := Fin n → Bool

/-- Single-qubit Hermitian Pauli labels `{I, X, Y, Z}`. -/
inductive SinglePauli : Type
  | I
  | X
  | Y
  | Z
  deriving DecidableEq, Repr

instance : Fintype SinglePauli where
  elems := {.I, .X, .Y, .Z}
  complete p := by cases p <;> simp

/-- Standard `2 × 2` matrix entries of `{I, X, Y, Z}` in the `{false = |0⟩, true = |1⟩}` basis. -/
noncomputable def singlePauliEntry (p : SinglePauli) (x y : Bool) : ℂ :=
  match p with
  | .I => if x = y then 1 else 0
  | .X => if x ≠ y then 1 else 0
  | .Y => if !x && y then -Complex.I else if x && !y then Complex.I else 0
  | .Z => if x = y then (if x then -1 else 1) else 0

/-- An `n`-qubit tensor-product Pauli operator `P ∈ {I, X, Y, Z}^n` (`NN24` Section 4.1, Eq. (8)). -/
abbrev PauliString (n : ℕ) : Type := Fin n → SinglePauli

/-- Exact `2^n × 2^n` matrix `P₁ ⊗ ⋯ ⊗ P_n` of `P : PauliString n`. -/
noncomputable def pauliMatrix {n : ℕ} (P : PauliString n) :
    Matrix (QubitBasis n) (QubitBasis n) ℂ :=
  Matrix.of fun x y => ∏ j : Fin n, singlePauliEntry (P j) (x j) (y j)

/-- Qubit support `{j ∈ Fin n | P j ≠ I}` of an `n`-qubit Pauli tensor `P`. -/
def pauliSupport {n : ℕ} (P : PauliString n) : Finset (Fin n) :=
  Finset.univ.filter fun j => P j ≠ .I

/-- Exact expansion coefficient `β_P = 2^{-n} Tr(H P)` of `H` in the orthogonal `n`-qubit Pauli
tensor basis `{I, X, Y, Z}^{⊗ n}`. -/
noncomputable def pauliCoeff {n : ℕ}
    (H : Matrix (QubitBasis n) (QubitBasis n) ℂ) (P : PauliString n) : ℂ :=
  (((2 : ℂ) ^ n)⁻¹) * Matrix.trace (H * pauliMatrix P)

/-- The **Pauli 1-norm** `‖H‖_{P,1} = ∑_{P ∈ {I, X, Y, Z}^n} |β_P|` (`NN24` Section 4.1, Eq. (9)).
Because `{pauliMatrix P}` is a basis of `2^n × 2^n` matrices satisfying `Tr(P Q) = 2^n δ_{P,Q}`, the
expansion `H = ∑_P pauliCoeff H P • pauliMatrix P` is unique and `pauliOneNorm H` equals the minimum
`∑_j |c_j|` over all finite Pauli decompositions `H = ∑_j c_j P_j`. -/
noncomputable def pauliOneNorm {n : ℕ}
    (H : Matrix (QubitBasis n) (QubitBasis n) ℂ) : ℝ :=
  ∑ P : PauliString n, ‖pauliCoeff H P‖

/-- `H` is `ℓ`-local in the Pauli tensor basis if every nonzero Pauli term acts non-trivially on at
most `ℓ` qubits. -/
def IsLocalPauliHamiltonian {n : ℕ} (ℓ : ℕ)
    (H : Matrix (QubitBasis n) (QubitBasis n) ℂ) : Prop :=
  ∀ P : PauliString n, pauliCoeff H P ≠ 0 → (pauliSupport P).card ≤ ℓ

/-- The non-identity Pauli support of `H` is traceless and pairwise anti-commuting. -/
def HasAntiCommutingSupport {n : ℕ}
    (H : Matrix (QubitBasis n) (QubitBasis n) ℂ) : Prop :=
  pauliCoeff H (fun _ => .I) = 0 ∧
    ∀ P Q : PauliString n,
      pauliCoeff H P ≠ 0 → pauliCoeff H Q ≠ 0 → P ≠ Q →
      pauliMatrix P * pauliMatrix Q = -(pauliMatrix Q * pauliMatrix P)

/-- Squared `ℓ₂`-norm `∑_x ‖ψ x‖²` of an `n`-qubit state vector `ψ`. -/
noncomputable def vecNormSq {n : ℕ} (ψ : QubitBasis n → ℂ) : ℝ :=
  ∑ x : QubitBasis n, ‖ψ x‖ ^ 2

/-- Real expectation value `Re ⟨ψ|H|ψ⟩` of `H` on state vector `ψ`. -/
noncomputable def expectation {n : ℕ}
    (H : Matrix (QubitBasis n) (QubitBasis n) ℂ) (ψ : QubitBasis n → ℂ) : ℝ :=
  (star ψ ⬝ᵥ (H *ᵥ ψ)).re

/-- Spectral operator-norm bound `-I ≼ H ≼ I` in the Hermitian Loewner order (`NN24` Lemma 6). -/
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

/-- Exact top eigenvalue `λ_max(H) = lam`. -/
def HasExactMaxEigenvalue {n : ℕ}
    (H : Matrix (QubitBasis n) (QubitBasis n) ℂ) (lam : ℝ) : Prop :=
  HasMaxEigenvalueAtLeast H lam ∧ HasMaxEigenvalueAtMost H lam

/-- Standard `n`-qubit pure **stabilizer state** (Gottesman 1997): a unit vector `φ ∈ (ℂ²)^{⊗ n}`
stabilized up to sign `±1` by `2^n` distinct `n`-qubit Pauli tensor operators (equivalently, the
unique joint `+1` unit eigenstate of a maximal abelian subgroup of signed `n`-qubit Pauli operators
of order `2^n` not containing `-I`). -/
def IsStabilizerState {n : ℕ} (φ : QubitBasis n → ℂ) : Prop :=
  vecNormSq φ = 1 ∧
    ∃ S : Finset (PauliString n), S.card = 2 ^ n ∧
      ∀ P ∈ S, pauliMatrix P *ᵥ φ = φ ∨ pauliMatrix P *ᵥ φ = -φ

/-- Fully separable `n`-qubit pure **product state** `|ψ₁⟩ ⊗ ⋯ ⊗ |ψ_n⟩` (`NN24` Section 5, Item 2). -/
def IsProductState {n : ℕ} (ψ : QubitBasis n → ℂ) : Prop :=
  ∃ f : Fin n → (Bool → ℂ),
    (∀ j : Fin n, ‖f j false‖ ^ 2 + ‖f j true‖ ^ 2 = 1) ∧
    ∀ x : QubitBasis n, ψ x = ∏ j : Fin n, f j (x j)

/-! ## 2. Natarajan–Nirkhe Shifted Tensor-Power Amplification (`NN24` Lemma 6, Eq. (16)) -/

/-- `k`-fold tensor power `M^{⊗ k}` of an `n`-qubit operator `M` acting on `k * n` qubits. -/
noncomputable def tensorPower {n : ℕ} (k : ℕ)
    (M : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    Matrix (QubitBasis (k * n)) (QubitBasis (k * n)) ℂ :=
  Matrix.of fun x y =>
    ∏ r : Fin k,
      M (fun j : Fin n => x ⟨r.val * n + j.val, by nlinarith [r.isLt, j.isLt]⟩)
        (fun j : Fin n => y ⟨r.val * n + j.val, by nlinarith [r.isLt, j.isLt]⟩)

/-- The Natarajan–Nirkhe gap-amplified Hamiltonian `H' = 2 ((I + H) / 2)^{⊗ k} - I` on `k * n`
qubits (`NN24`, Section 4.2, Lemma 6 and Equation (16)). -/
noncomputable def natarajanNirkheAmplify {n : ℕ} (k : ℕ)
    (H : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    Matrix (QubitBasis (k * n)) (QubitBasis (k * n)) ℂ :=
  (2 : ℂ) • tensorPower k (((2 : ℂ)⁻¹) • (1 + H)) - 1

/-! ## 3. Uniform Promise Problems, `PromiseInNP`, and Polynomial-Time Promise Reductions -/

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

/-- Uniform deterministic polynomial-time promise reduction (Karp promise reduction) mapping
`yes ↦ yes` and `no ↦ no` via a `Turing.TM2ComputableInPolyTime` transducer. -/
def PolyTimePromiseReducible {αΓ βΓ : Type}
    (P : PromiseProblem (List αΓ)) (Q : PromiseProblem (List βΓ)) : Prop :=
  ∃ f : List αΓ → List βΓ,
    (∀ x ∈ P.yes, f x ∈ Q.yes) ∧
    (∀ x ∈ P.no, f x ∈ Q.no) ∧
    Nonempty (TM2ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) f)

/-- Finite tape alphabet for lossless flat serialization of rational `n`-qubit Pauli-sum instances. -/
inductive PauliSym : Type
  | bit (b : Bool)
  | pauli (p : SinglePauli)
  | tick
  | neg
  | sep
  | termSep
  deriving DecidableEq, Repr

instance : Inhabited PauliSym := ⟨.sep⟩

instance : Fintype PauliSym where
  elems := {.bit false, .bit true, .pauli .I, .pauli .X, .pauli .Y, .pauli .Z,
    .tick, .neg, .sep, .termSep}
  complete s := by
    cases s with
    | bit b => cases b <;> simp
    | pauli p => cases p <;> simp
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
    (I.terms.map fun t => ((t.1 : ℂ) • pauliMatrix t.2)).sum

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

private theorem not_maxEigenvalueAtLeast_and_atMost {n : ℕ} (hn : 1 ≤ n)
    (H : Matrix (QubitBasis n) (QubitBasis n) ℂ) {a b : ℝ} (hab : a < b) :
    ¬ (HasMaxEigenvalueAtLeast H b ∧ HasMaxEigenvalueAtMost H a) := by
  let _ := hn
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
(`NN24` Section 4.2 Lemma 6, Footnote 5, and Section 5 Open Problems 1–2): decide whether
`λ_max(H) ≥ 1 - 1/p` (`yes`) or `λ_max(H) ≤ 1 - 1/q` (`no`) across all valid instances satisfying
`(2 + √2)/p + (1 + √2) max(0, ‖H‖_{P,1} - 1) < 1/q` (including all `‖H‖_{P,1} ≤ 1`,
`p > (2 + √2) q` families). -/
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
    rcases hval with ⟨hn, _, hq1, hqp, _, _⟩
    have hp_pos : (0 : ℝ) < (I₁.p : ℝ) := by exact_mod_cast (lt_trans zero_lt_one (lt_trans hq1 hqp))
    have hq_pos : (0 : ℝ) < (I₁.q : ℝ) := by exact_mod_cast (lt_trans zero_lt_one hq1)
    have hqpR : (I₁.q : ℝ) < (I₁.p : ℝ) := by exact_mod_cast hqp
    have hdiv : 1 / (I₁.p : ℝ) < 1 / (I₁.q : ℝ) := one_div_lt_one_div_of_lt hq_pos hqpR
    exact not_maxEigenvalueAtLeast_and_atMost hn I₁.toMatrix (by linarith) ⟨hyes, hno⟩

/-- Constant-promise-gap `ℓ`-local unit-Pauli-1-norm Hamiltonian promise problem (`-I ≼ H ≼ I`,
`‖H‖_{P,1} ≤ 1`, `λ_max(H) ≥ b₀` vs. `λ_max(H) ≤ 0` for fixed rational `0 < b₀ < 1`). -/
def ConstGapUnitPauliLocalPromise (ℓ : ℕ) (b₀ : ℚ) (hb₀ : 0 < b₀) :
    PromiseProblem (List PauliSym) where
  yes := { s | ∃ I : PauliSumInstance,
    decodePauliSumInstance s = some I ∧ 1 ≤ I.n ∧ 1 ≤ I.denom ∧
    IsLocalPauliHamiltonian ℓ I.toMatrix ∧ IsSpecBounded I.toMatrix ∧
    pauliOneNorm I.toMatrix ≤ 1 ∧ HasMaxEigenvalueAtLeast I.toMatrix (b₀ : ℝ) }
  no := { s | ∃ I : PauliSumInstance,
    decodePauliSumInstance s = some I ∧ 1 ≤ I.n ∧ 1 ≤ I.denom ∧
    IsLocalPauliHamiltonian ℓ I.toMatrix ∧ IsSpecBounded I.toMatrix ∧
    pauliOneNorm I.toMatrix ≤ 1 ∧ HasMaxEigenvalueAtMost I.toMatrix 0 }
  disjoint := Set.disjoint_left.mpr fun _ ⟨I₁, h₁, hn, _, _, _, _, hyes⟩ ⟨I₂, h₂, _, _, _, _, _, hno⟩ => by
    have hEq : I₁ = I₂ := Option.some.inj (h₁.symm.trans h₂)
    subst hEq
    exact not_maxEigenvalueAtLeast_and_atMost hn I₁.toMatrix (by exact_mod_cast hb₀) ⟨hyes, hno⟩

/-- Growing-`q` (`I.n ≤ I.q`, inverse-polynomial promise gap `1/q - 1/(r q)`) `ℓ`-local
unit-Pauli-1-norm promise problem at fixed rational ratio `r > 1` (`NN24` Section 5 Open Problem 1's
remaining constant-ratio window, e.g. `1 < r ≤ 2 + √2`). -/
def GrowingQUnitPauliLocalPromise (ℓ : ℕ) (r : ℚ) (hr : 1 < r) :
    PromiseProblem (List PauliSym) where
  yes := { s | ∃ I : PauliSumInstance,
    decodePauliSumInstance s = some I ∧ 1 ≤ I.n ∧ 1 ≤ I.denom ∧
    (I.n : ℚ) ≤ I.q ∧ I.p = r * I.q ∧
    IsLocalPauliHamiltonian ℓ I.toMatrix ∧ IsSpecBounded I.toMatrix ∧
    pauliOneNorm I.toMatrix ≤ 1 ∧
    HasMaxEigenvalueAtLeast I.toMatrix (1 - 1 / (I.p : ℝ)) }
  no := { s | ∃ I : PauliSumInstance,
    decodePauliSumInstance s = some I ∧ 1 ≤ I.n ∧ 1 ≤ I.denom ∧
    (I.n : ℚ) ≤ I.q ∧ I.p = r * I.q ∧
    IsLocalPauliHamiltonian ℓ I.toMatrix ∧ IsSpecBounded I.toMatrix ∧
    pauliOneNorm I.toMatrix ≤ 1 ∧
    HasMaxEigenvalueAtMost I.toMatrix (1 - 1 / (I.q : ℝ)) }
  disjoint := Set.disjoint_left.mpr fun _
      ⟨I₁, h₁, hn, _, hnq, hpq, _, _, _, hyes⟩ ⟨I₂, h₂, _, _, _, _, _, _, _, hno⟩ => by
    have hEq : I₁ = I₂ := Option.some.inj (h₁.symm.trans h₂)
    subst hEq
    have hq_ge1 : (1 : ℚ) ≤ I₁.q := le_trans (by exact_mod_cast hn) hnq
    have hq_pos : (0 : ℝ) < (I₁.q : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hq_ge1)
    have hqp : I₁.q < I₁.p := by
      rw [hpq]; exact lt_mul_of_one_lt_left (lt_of_lt_of_le zero_lt_one hq_ge1) hr
    have hdiv : 1 / (I₁.p : ℝ) < 1 / (I₁.q : ℝ) :=
      one_div_lt_one_div_of_lt hq_pos (by exact_mod_cast hqp)
    exact not_maxEigenvalueAtLeast_and_atMost hn I₁.toMatrix (by linarith) ⟨hyes, hno⟩

/-! ## 4. Main Claims Advancing Natarajan–Nirkhe (`arXiv:2403.13084`, §4.2 Lemma 6 & §5 Open Problems 1–2) -/

/-- **Claim 1 — Arbitrary-Locality Pauli-1-Norm Stabilizer Rounding, Exponential Product-State
Failure, and the Sharp `1 + 1/√2` Threshold (`arXiv:2403.13084`, Section 5, Open Problems 1–2):**
1. *(Universal all-`n`, arbitrary-locality stabilizer rounding)*: Every `n`-qubit Hermitian
   Hamiltonian `H` (`n ≥ 1`) with `‖H‖_{P,1} ≤ 1 + δ₁` and `λ_max(H) ≥ 1 - ε` admits a pure
   `n`-qubit stabilizer state `φ` satisfying `⟨φ|H|φ⟩ ≥ 1 - (2 + √2) ε - (1 + √2) δ₁`.
2. *(Exponential failure of product states on nonlocal `‖H‖_{P,1} = 1` Hamiltonians)*: For every
   `m ≥ 1`, there exists a `(2m)`-qubit Hermitian Hamiltonian `H` with `-I ≼ H ≼ I`,
   `‖H‖_{P,1} = 1`, and `λ_max(H) = 1` (`ε = 0`, `δ₁ = 0`) on which every `(2m)`-qubit product state
   `ψ` satisfies `⟨ψ|H|ψ⟩ ≤ (1 / 3)^m`.
3. *(Sharp `1 + 1/√2` anti-commuting rounding and 2-local traceless lower-bound family)*: Whenever
   `HasAntiCommutingSupport H` holds (`n ≥ 1`), stabilizer rounding achieves the sharp bound
   `⟨φ|H|φ⟩ ≥ 1 - (1 + 1 / √2) ε - (1 / √2) δ₁`; conversely, for every `n ≥ 2` and every
   `ε ∈ (0, 1 - 1 / √2]`, there exists a 2-local traceless `n`-qubit Hamiltonian `H` with
   `-I ≼ H ≼ I`, `‖H‖_{P,1} = 1`, and `λ_max(H) = 1 - ε` on which every `n`-qubit stabilizer state
   `φ` has `⟨φ|H|φ⟩ ≤ 1 - (1 + 1 / √2) ε`. -/
def Claim.pauliOneNorm_stabilizer_rounding_dichotomy : Prop :=
  (∀ (n : ℕ), 1 ≤ n →
    ∀ (H : Matrix (QubitBasis n) (QubitBasis n) ℂ) (ε δ₁ : ℝ),
      H.IsHermitian → 0 ≤ ε → 0 ≤ δ₁ →
      pauliOneNorm H ≤ 1 + δ₁ →
      HasMaxEigenvalueAtLeast H (1 - ε) →
      ∃ φ : QubitBasis n → ℂ, IsStabilizerState φ ∧
        1 - (2 + Real.sqrt 2) * ε - (1 + Real.sqrt 2) * δ₁ ≤ expectation H φ) ∧
  (∀ m : ℕ, 1 ≤ m →
    ∃ H : Matrix (QubitBasis (2 * m)) (QubitBasis (2 * m)) ℂ,
      IsSpecBounded H ∧ pauliOneNorm H = 1 ∧ HasExactMaxEigenvalue H 1 ∧
      ∀ ψ : QubitBasis (2 * m) → ℂ, IsProductState ψ →
        expectation H ψ ≤ ((1 : ℝ) / 3) ^ m) ∧
  (∀ (n : ℕ), 1 ≤ n →
    ∀ (H : Matrix (QubitBasis n) (QubitBasis n) ℂ) (ε δ₁ : ℝ),
      H.IsHermitian → HasAntiCommutingSupport H → 0 ≤ ε → 0 ≤ δ₁ →
      pauliOneNorm H ≤ 1 + δ₁ →
      HasMaxEigenvalueAtLeast H (1 - ε) →
      ∃ φ : QubitBasis n → ℂ, IsStabilizerState φ ∧
        1 - (1 + 1 / Real.sqrt 2) * ε - (1 / Real.sqrt 2) * δ₁ ≤ expectation H φ) ∧
  (∀ (n : ℕ), 2 ≤ n →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 - 1 / Real.sqrt 2 →
      ∃ H : Matrix (QubitBasis n) (QubitBasis n) ℂ,
        IsLocalPauliHamiltonian 2 H ∧ Matrix.trace H = 0 ∧
        IsSpecBounded H ∧ pauliOneNorm H = 1 ∧ HasExactMaxEigenvalue H (1 - ε) ∧
        ∀ φ : QubitBasis n → ℂ, IsStabilizerState φ →
          expectation H φ ≤ 1 - (1 + 1 / Real.sqrt 2) * ε)

/-- **Claim 2 — Uniform `PromiseNP` Containment, Tight Lemma 6 Amplification Ceilings, and
Constant-Gap Reduction for `NN24` Open Problem 1 (`arXiv:2403.13084`, Section 4.2 Lemma 6 &
Section 5 Open Problems 1–2):**
1. *(Encoding non-vacuity and uniform `PromiseNP` containment)*: Every `I : PauliSumInstance`
   round-trips losslessly through `decodePauliSumInstance (encodePauliSumInstance I) = some I`, and
   `HighCompletenessPauliPromise` lies in uniform `PromiseInNP` (`TruthMines.Core.Complexity.CookLevin.InNP`).
2. *(Exact ratio ceiling and Pauli-1-norm lower bound for `natarajanNirkheAmplify k`)*: For every
   `n ≥ 1`, `k ≥ 1`, `1 ≤ q ≤ p`, and spectrally bounded `n`-qubit Hamiltonians `H_yes, H_no`
   saturating Lemma 6's promise boundaries `λ_max(H_yes) = 1 - 1/p` and `λ_max(H_no) = 1 - 1/q`,
   the amplified Hamiltonians `H'_yes = natarajanNirkheAmplify k H_yes` and
   `H'_no = natarajanNirkheAmplify k H_no` satisfy
   `λ_max(H'_yes) - λ_max(H'_no) ≤ 2 * (1 - q / p)` for all `k ≥ 1`, and whenever
   `0 ≤ Re Tr(H_yes)`, `pauliOneNorm H'_yes ≥ 2 * ((1 + pauliOneNorm H_yes) / 2)^k - 1`.
3. *(Polynomial-time reduction into the remaining constant-ratio `NN24` Open Problem 1 window)*: For
   every locality `ℓ ≥ 1` and every rational ratio `r > 1`, `ConstGapUnitPauliLocalPromise ℓ (1 - 1 / r)`
   reduces in deterministic polynomial time (`PolyTimePromiseReducible`) to the growing-`q`
   (`I.n ≤ I.q`) `ℓ`-local unit-Pauli-1-norm problem `GrowingQUnitPauliLocalPromise ℓ r`. -/
def Claim.natarajanNirkhe_amplification_np_and_thresholds : Prop :=
  ((∀ I : PauliSumInstance, decodePauliSumInstance (encodePauliSumInstance I) = some I) ∧
    PromiseInNP HighCompletenessPauliPromise) ∧
  (∀ (n k : ℕ), 1 ≤ n → 1 ≤ k →
    ∀ (p q : ℝ), 1 ≤ q → q ≤ p →
      ∀ H_yes H_no : Matrix (QubitBasis n) (QubitBasis n) ℂ,
        IsSpecBounded H_yes → IsSpecBounded H_no →
        HasExactMaxEigenvalue H_yes (1 - 1 / p) →
        HasExactMaxEigenvalue H_no (1 - 1 / q) →
        (∃ lam_yes lam_no : ℝ,
          HasExactMaxEigenvalue (natarajanNirkheAmplify k H_yes) lam_yes ∧
          HasExactMaxEigenvalue (natarajanNirkheAmplify k H_no) lam_no ∧
          lam_yes - lam_no ≤ 2 * (1 - q / p)) ∧
        (0 ≤ (Matrix.trace H_yes).re →
          2 * ((1 + pauliOneNorm H_yes) / 2) ^ k - 1 ≤
            pauliOneNorm (natarajanNirkheAmplify k H_yes))) ∧
  (∀ (ℓ : ℕ), 1 ≤ ℓ →
    ∀ (r : ℚ) (hr : 1 < r),
      PolyTimePromiseReducible
        (ConstGapUnitPauliLocalPromise ℓ (1 - 1 / r)
          (by have hr0 : (0 : ℚ) < r := lt_trans zero_lt_one hr
              have hdiv : 1 / r < 1 := (div_lt_one hr0).mpr hr
              linarith))
        (GrowingQUnitPauliLocalPromise ℓ r hr))

end TruthMines.Results.PauliOneNormAmplification
