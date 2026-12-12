import TruthMines.Frontier
import TruthMines.GoldbachSpectralReflection.MethodBarriersAndShiftObstructions

set_option autoImplicit false

/-!
# Frontier Registry — Formal Refutation of the Qazaqzeh–Rawashdeh Antidiagonal Shift Strategy (`arXiv:2611.09007v1`)

Registers the settled three-part refutation of the antidiagonal shift proof strategy of
K. Qazaqzeh and A. Rawashdeh, *"An Elementary Proof of the Binary Goldbach Conjecture"*
(`arXiv:2611.09007v1`), together with the open `BinaryGoldbachConjecture`.
-/

namespace TruthMines.GoldbachSpectralReflection

/-- **Settled Refutation — Qazaqzeh–Rawashdeh Antidiagonal Shift Strategy (`arXiv:2611.09007v1`)**:
1. **Exact Boundary-Inclusive Shift Law & Lemma 2.4 Off-by-One**:
   * For all `x ≥ 3`, `G(2x) + H(2x) + 1 = π(2x - 3)` (`qr_lemma24_primeCounting_off_by_one`),
     exposing the `+1` overcount from `p = 2` in Lemma 2.4 Eq. (2) of `arXiv:2611.09007v1`.
   * For all `n ≥ 3` and every decidable predicate `P : ℕ → Prop`,
     `H_P(2n + 2) + R_3(n, P) + R_4(n, P) = H_P(2n - 2) + R_1(n, P) + R_2(n, P) + B(n, P)`
     (`qr_exact_shift_identity_with_boundary`), isolating the omitted endpoint boundary term
     `B(n, P) = qrBoundaryH n P` from `(3, 2n - 1)` and `(2n - 1, 3)`.
2. **Direct Unconditional Failures on `Nat.Prime`**:
   * Along every `n = 3k + 2` (`k ≥ 1`), `qrBoundaryH n Nat.Prime = 1`, falsifying the paper's
     unadjusted page-5 identity `H(2n + 2) = H(2n - 2) + R_1 + R_2 - R_3 - R_4` directly on
     `Nat.Prime` (`qr_unadjusted_shift_equation_fails_on_primes`).
   * At `n = 14` (`2n = 28`), `B = 1 ≠ 0`, `R_1 = 1 ≠ 0 = R_2`, and `R_3 = 3 ≠ 0 = R_4` fail
     simultaneously on `Nat.Prime` (`qr_simultaneous_prime_failure_at_14`).
   * On `Nat.Prime`, `R_1(105m + 5) = 0` for all `m ≥ 1` while `R_2(105m + 5)` is unbounded
     (`qrShiftR2_unbounded_on_primes`), and `R_3(105m + 4) = 0` for all `m ≥ 1` while
     `R_4(105m + 4)` is unbounded (`qrShiftR4_unbounded_on_primes`), refuting `R_1 = R_2` and
     `R_3 = R_4`.
3. **Full Inductive-Step Countermodel at Arbitrary Goldbach Multiplicity**:
   * For every prescribed Goldbach multiplicity `2 * g` (`g ≥ 1`) and every threshold `M0 : ℕ`,
     there exists `m ≥ M0` (`n = 105m + 3`) such that `S = qrCountermodelSet m g` satisfies every
     premise of the paper's Case 1 inductive step (`QRInductiveStepHypotheses n g (· ∈ S)`,
     including exact true odd-prime marginals, Lemma 2.4 Eqs. (2)–(3), Eq. (5) sub-half density,
     `G_S(2n - 2) = 2 * g > 0`, `G_S(2n) = 2 * g > 0`, `R_1 = 0`, and `R_3 = 0`), while
     `R_2(n, S) = 2 * g` drives `G_S(2n + 2) = 0`
     (`qr_inductive_step_fails_for_arbitrary_goldbach_multiplicity`). -/
def QazaqzehRawashdehAntidiagonalShiftRefutation : Prop :=
  (∀ {x : ℕ}, 3 ≤ x →
      qrPairCountG (2 * x) Nat.Prime + qrPairCountH (2 * x) Nat.Prime + 1 =
        primeCountingUpTo (2 * x - 3)) ∧
  (∀ {n : ℕ} (P : ℕ → Prop) [DecidablePred P], 3 ≤ n →
      qrPairCountH (2 * (n + 1)) P + qrShiftR3 n P + qrShiftR4 n P =
        qrPairCountH (2 * (n - 1)) P + qrShiftR1 n P + qrShiftR2 n P + qrBoundaryH n P) ∧
  (∀ {k : ℕ}, 1 ≤ k →
      let n := 3 * k + 2
      qrBoundaryH n Nat.Prime = 1 ∧
      (qrPairCountH (2 * (n + 1)) Nat.Prime : ℤ) ≠
        (qrPairCountH (2 * (n - 1)) Nat.Prime : ℤ) +
          (qrShiftR1 n Nat.Prime : ℤ) + (qrShiftR2 n Nat.Prime : ℤ) -
          (qrShiftR3 n Nat.Prime : ℤ) - (qrShiftR4 n Nat.Prime : ℤ)) ∧
  (qrBoundaryH 14 Nat.Prime = 1 ∧
    qrShiftR1 14 Nat.Prime = 1 ∧
    qrShiftR2 14 Nat.Prime = 0 ∧
    qrShiftR3 14 Nat.Prime = 3 ∧
    qrShiftR4 14 Nat.Prime = 0) ∧
  (∀ B : ℕ, ∃ m : ℕ, 1 ≤ m ∧
      qrShiftR1 (105 * m + 5) Nat.Prime = 0 ∧
      B < qrShiftR2 (105 * m + 5) Nat.Prime) ∧
  (∀ B : ℕ, ∃ m : ℕ, 1 ≤ m ∧
      qrShiftR3 (105 * m + 4) Nat.Prime = 0 ∧
      B < qrShiftR4 (105 * m + 4) Nat.Prime) ∧
  (∀ {g : ℕ}, 1 ≤ g → ∀ M0 : ℕ,
      ∃ m : ℕ, M0 ≤ m ∧ 1 ≤ m ∧
        let n := 105 * m + 3
        let S := qrCountermodelSet m g
        QRInductiveStepHypotheses n g (· ∈ S) ∧
        qrShiftR2 n (· ∈ S) = 2 * g ∧
        qrPairCountG (2 * (n + 1)) (· ∈ S) = 0)

/-- Proof settling `QazaqzehRawashdehAntidiagonalShiftRefutation`. -/
theorem qazaqzehRawashdehAntidiagonalShiftRefutation_holds :
    QazaqzehRawashdehAntidiagonalShiftRefutation :=
  ⟨fun hx => qr_lemma24_primeCounting_off_by_one hx,
   fun P _ hn => qr_exact_shift_identity_with_boundary hn P,
   fun hk => qr_unadjusted_shift_equation_fails_on_primes hk,
   qr_simultaneous_prime_failure_at_14,
   qrShiftR2_unbounded_on_primes,
   qrShiftR4_unbounded_on_primes,
   fun hg M0 => qr_inductive_step_fails_for_arbitrary_goldbach_multiplicity hg M0⟩

/-- **Open Frontier Question — The Binary Goldbach Conjecture**:
Every even integer `m ≥ 6` is the sum of two odd primes (`p + q = m` with `p, q ≥ 3` prime). -/
@[open_question, search_keys "Binary Goldbach conjecture" "IsBinaryGoldbachSum" "sum of two odd primes" "Euler Goldbach"]
def BinaryGoldbachConjecture : Prop :=
  ∀ m : ℕ, 6 ≤ m → Even m → IsBinaryGoldbachSum m

end TruthMines.GoldbachSpectralReflection
