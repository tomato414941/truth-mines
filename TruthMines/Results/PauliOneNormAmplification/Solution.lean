module

public import TruthMines.Results.PauliOneNormAmplification.Statement
import TruthMines.Results.PauliOneNormAmplification.PauliAlgebra
import TruthMines.Results.PauliOneNormAmplification.Phase2Proof

/-!
# Headline Solutions for `TruthMines.Results.PauliOneNormAmplification`

Proves the two public theorems matching `Statement.lean`:
* `pauliOneNorm_stabilizer_rounding` (`Claim.pauliOneNorm_stabilizer_rounding`)
* `highCompletenessPauliPromise_in_promiseNP` (`Claim.highCompletenessPauliPromise_in_promiseNP`)

## Scope Relationship to Natarajan–Nirkhe (`arXiv:2403.13084v1`) and Related Literature

* **Natarajan & Nirkhe (`arXiv:2403.13084v1`, March 2024):**
  Section 4.1 (p. 11, after Eq. (2e)) introduces the Pauli 1-norm `‖H‖_{P,1}`; Section 4.2
  (Lemma 6, p. 12, Eqs. (6)–(7), and Eq. (9) on p. 13) establishes promise gap amplification via
  `H' = 2 ((I + H)/2)^{⊗ k} - I` under `-I ≼ H ≼ I` and bounded `‖H‖_{P,1}`; Footnote 7 (p. 14)
  highlights the Feynman–Kitaev high-completeness regime `1 / p = negl(n)`, `1 / q = 1 / poly(n)`;
  and Section 5 (Open Problems 1–2, p. 14) asks whether any `QMA`-complete bounded-`‖H‖_{P,1}`
  Hamiltonian family exists to which Lemma 6 applies, and for which nonlocal `‖H‖_{P,1} ≤ 1`
  families ground-energy estimation is not `QMA`-hard.
  `pauliOneNorm_stabilizer_rounding` and `highCompletenessPauliPromise_in_promiseNP` place the
  entire arbitrary-locality high-completeness regime
  `(2 + √2) / p + (1 + √2) max(0, ‖H‖_{P,1} - 1) < 1 / q` (including all `‖H‖_{P,1} ≤ 1`,
  `p > (2 + √2) q` families and the `q / p → 0` regime of Footnote 7) inside uniform `PromiseNP`
  via pure stabilizer witnesses, ruling out `QMA`-hardness there unless `QMA ⊆ NP` (or
  `PromiseQMA ⊆ PromiseNP`).
* **Coble (TQC 2023, LIPIcs Vol. 266; `arXiv:2302.14755`):**
  Constructs local Hamiltonians whose low-energy states admit no stabilizer-state approximations
  when frustration is large. Our stabilizer rounding threshold shows that for arbitrary locality
  `1 ≤ ℓ ≤ n`, such non-stabilizer low-energy obstructions cannot occur in the near-extremal
  high-completeness window `λ_max(H) ≥ 1 - ε` with `‖H‖_{P,1} ≤ 1 + δ₁` once
  `(2 + √2) ε + (1 + √2) δ₁ < 1 / q`, pinpointing the remaining heavily frustrated regime
  `1 < p / q ≤ 2 + √2` (and excess Pauli 1-norm `δ₁ ≥ (1 / q - (2 + √2) / p) / (1 + √2)`) as the
  sole open window for `NN24` Open Problem 1.
* **Bergamaschi, Metger, Vidick, & Zhang (`arXiv:2510.01333`):**
  Studies streaming / algebraic quantum PCP reductions whose non-commuting local checks have
  unbounded global Pauli 1-norm (`‖H‖_{P,1} = poly(n)` under `O(1)`-local normalization), and
  therefore lie outside the bounded-`‖H‖_{P,1}` tensor-power amplification framework of `NN24`
  Lemma 6.
* **Commuting-Pauli and Stabilizer Approximation Ratios (Anshu, Gosset, Morenz Korol, &
  Soleimanifar, ITCS 2022; `arXiv:2403.08441`):**
  Prior approximation results for Pauli Hamiltonians focus on `O(1)`-local interaction graphs and
  constant-fraction approximation ratios relative to `∑_j |c_j|`. By contrast, our greedy
  centralizer / Bloch-circle (`⟨P⟩² + ⟨Q⟩² ≤ 1` for `{P, Q} = 0`) rounding handles **arbitrary
  locality** `1 ≤ ℓ ≤ n` with near-unit additive loss `(2 + √2) ε + (1 + √2) δ₁` tailored to
  `NN24` Open Problems 1–2, and compiles stabilizer-destabilizer tableau verification down to an
  explicit uniform polynomial-time `Turing.FinTM2` (`PromiseInNP`).
-/

namespace TruthMines.Results.PauliOneNormAmplification

/-- Arbitrary-locality Pauli-1-norm stabilizer rounding (`arXiv:2403.13084v1`, Section 5,
Open Problems 1–2, p. 14). -/
public theorem pauliOneNorm_stabilizer_rounding :
    Claim.pauliOneNorm_stabilizer_rounding :=
  pauliOneNorm_stabilizer_rounding_proof

/-- Lossless `PauliSym` round-trip and uniform `PromiseNP` containment of
`HighCompletenessPauliPromise` (`arXiv:2403.13084v1`, Section 4.2 Lemma 6, Footnote 7, and
Section 5 Open Problems 1–2). -/
public theorem highCompletenessPauliPromise_in_promiseNP :
    Claim.highCompletenessPauliPromise_in_promiseNP :=
  highCompletenessPauliPromise_in_promiseNP_proof

end TruthMines.Results.PauliOneNormAmplification
