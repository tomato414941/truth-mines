# Stabilizer Rounding and Uniform `PromiseNP` Containment for High-Completeness Bounded-Pauli-1-Norm Hamiltonians

## Overview

In *The status of the quantum PCP conjecture (games version)* ([`arXiv:2403.13084v1`](https://arxiv.org/abs/2403.13084), March 2024), Anand Natarajan and Chinmay Nirkhe define the Pauli 1-norm `‖H‖_{P,1} = ∑_{P ∈ {I, X, Y, Z}^n} |β_P|` of an `n`-qubit Hamiltonian `H = ∑_P β_P P` (Section 4.1, p. 11, after Eq. (2e)), establish tensor-power promise gap amplification via `H' = 2 ((I + H) / 2)^{⊗ k} - I` for `-I ≼ H ≼ I` with bounded `‖H‖_{P,1}` (Section 4.2, Lemma 6 on p. 12, Eqs. (6)–(7), and Eq. (9) on p. 13), note the Feynman–Kitaev high-completeness regime `1 / p = negl(n)`, `1 / q = 1 / poly(n)` (Footnote 7, p. 14), and pose two linked open problems in Section 5 (p. 14):

1. **Open Problem 1 (Section 5, Item 1, p. 14):** Does there exist a `QMA`-complete family of Hamiltonians with bounded `‖H‖_{P,1}` to which Lemma 6 applies (even without `XX + ZZ` form)?
2. **Open Problem 2 (Section 5, Item 2, p. 14):** Towards a negative answer, for what classes of nonlocal Hamiltonians with `‖H‖_{P,1} ≤ 1` is ground-energy estimation up to constant gap (relative to `‖H‖`) not `QMA`-hard, given that product states fail as an ansatz for nonlocal terms?

This package proves two self-contained theorems (`Statement.lean` / `Solution.lean`):

- `pauliOneNorm_stabilizer_rounding` (`Claim.pauliOneNorm_stabilizer_rounding`): For every `n ≥ 1` and every `n`-qubit Hermitian Hamiltonian `H` (of arbitrary locality `1 ≤ ℓ ≤ n`) satisfying `‖H‖_{P,1} ≤ 1 + δ₁` and `λ_max(H) ≥ 1 - ε` (`ε, δ₁ ≥ 0`), there exists a pure `n`-qubit stabilizer state `φ` satisfying
  `⟨φ|H|φ⟩ ≥ 1 - (2 + √2) ε - (1 + √2) δ₁`.
- `highCompletenessPauliPromise_in_promiseNP` (`Claim.highCompletenessPauliPromise_in_promiseNP`): Every `I : PauliSumInstance` round-trips losslessly through `decodePauliSumInstance (encodePauliSumInstance I) = some I`, and the arbitrary-locality rational Pauli-sum promise problem `HighCompletenessPauliPromise` (`λ_max(H) ≥ 1 - 1/p` vs. `λ_max(H) ≤ 1 - 1/q` under `-I ≼ H ≼ I` and `(2 + √2)/p + (1 + √2) max(0, ‖H‖_{P,1} - 1) < 1/q`) lies in uniform `PromiseNP` (`PromiseInNP`, via an explicit polynomial-time `Turing.FinTM2` verifier).

## Scope and Relationship to Prior Work

- **Partial Negative Resolution of `NN24` Open Problem 1 & Nonlocal Class for Open Problem 2:** Covers all arbitrary-locality Hamiltonians with `‖H‖_{P,1} ≤ 1` and `p > (2 + √2) q` (including the `q / p → 0` Feynman–Kitaev regime of Footnote 7), placing them in uniform `PromiseNP` so they cannot be `QMA`-hard unless `PromiseQMA ⊆ PromiseNP`. The heavily frustrated regime `1 < p / q ≤ 2 + √2` (and excess Pauli 1-norm `δ₁ ≥ (1 / q - (2 + √2) / p) / (1 + √2)`) remains open.
- **Coble (*Local Hamiltonians with no low-energy stabilizer states*, TQC 2023, [`arXiv:2302.14755`](https://arxiv.org/abs/2302.14755)):** Coble constructs frustrated local Hamiltonians whose low-energy states admit no stabilizer approximations. Our rounding bound proves that such non-stabilizer obstructions cannot occur in the near-extremal high-completeness bounded-Pauli-1-norm window `(2 + √2) ε + (1 + √2) δ₁ < 1 / q`, even for completely nonlocal (`ℓ = n`) Pauli terms.
- **Bergamaschi, Metger, Vidick, & Zhang ([`arXiv:2510.01333`](https://arxiv.org/abs/2510.01333)):** Streaming / algebraic quantum PCP reductions rely on local checks with `‖H‖_{P,1} = poly(n)` under `O(1)`-local normalization, and thus lie outside the bounded-`‖H‖_{P,1}` hypothesis of `NN24` Lemma 6.
- **Anshu, Gosset, Morenz Korol, & Soleimanifar (ITCS 2022) and [`arXiv:2403.08441`](https://arxiv.org/abs/2403.08441):** Prior stabilizer and commuting-Pauli approximation bounds target constant-fraction ratios relative to `∑_j |c_j|` on `O(1)`-local interaction graphs, whereas our greedy centralizer / anticommuting Bloch-circle (`⟨P⟩² + ⟨Q⟩² ≤ 1`) argument applies to arbitrary locality `1 ≤ ℓ ≤ n` with sharp near-unit additive loss `(2 + √2) ε + (1 + √2) δ₁` and compiles witness verification down to `TruthMines.Core.Complexity.CookLevin.InNP`.

## Module Structure

- `Statement.lean`: Self-contained definitions of `pauliStringMatrix`, `pauliCoeff`, `pauliOneNorm`, `IsStabilizerState`, `PromiseInNP`, `PauliSumInstance`, `encodePauliSumInstance`, `decodePauliSumInstance`, `HighCompletenessPauliPromise`, `Claim.pauliOneNorm_stabilizer_rounding`, and `Claim.highCompletenessPauliPromise_in_promiseNP`.
- `PauliAlgebra.lean`: `n`-qubit Pauli tensor algebra, symplectic centralizer and destabilizer duality (`4^n ≤ 2^r |C(G)|`), rank-1 stabilizer projector decomposition (`∑_{s ∈ {0,1}^n} Π_s = I`), anticommuting expectation circle inequality `⟨P⟩² + ⟨Q⟩² ≤ 1`, greedy maximal abelian subgroup rounding `exists_stabilizer_tableau_rounding`, and `pauliOneNorm_stabilizer_rounding_proof`.
- `VerifierTM.lean`: Generic 10-stack quadratic-time `Turing.FinTM2` compiler (`wireStreamComputableInPolyTime`) for finite-state record-to-record streaming verifiers over `(encodingProd (encodingList PauliSym) (encodingList Bool)).encode`.
- `CodecAndCert.lean`: Lossless `PauliSym` round-trip proof (`decodePauliSumInstance_encodePauliSumInstance`), parser inversion lemmas, `Fin 4` stabilizer eigenvalue phase step (`pauliEigen_mul_step`), concrete streaming verifier `pauliWireSpec`, and Phase 3 exact cross-multiplied threshold verification (`phase3_exact`).
- `Phase1Proof.lean`: Soundness, completeness, and quartic witness-length bound for Phase 1 (`1^n` header parsing, `n × n` stabilizer-destabilizer tableau construction, `n²`-pair symplectic commutation and destabilizer orthogonality verification, and `1 ≤ denom`, `1 ≤ q_den < q_num` checks).
- `Phase2Proof.lean`: Soundness, completeness, and witness-length bound for Phase 2 (term-by-term anticommuting zero-expectation certificates and commuting generator-product `Fin 4` phase accumulation with LSB ripple-carry rational accumulation), assembling `highCompletenessPauliPromise_in_promiseNP_proof`.
- `Solution.lean`: Exports `pauliOneNorm_stabilizer_rounding` and `highCompletenessPauliPromise_in_promiseNP`.
