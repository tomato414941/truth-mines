# Formal Refutation of the Qazaqzeh–Rawashdeh Antidiagonal Shift Proof Strategy (`arXiv:2611.09007v1`)

`TruthMines.GoldbachSpectralReflection` provides a pure-kernel Lean 4 formalization and three-part refutation of the elementary antidiagonal shift proof strategy proposed for the Binary Goldbach Conjecture in K. Qazaqzeh and A. Rawashdeh, *"An Elementary Proof of the Binary Goldbach Conjecture"* ([`arXiv:2611.09007v1`](https://arxiv.org/abs/2611.09007), submitted November 6, 2026).

## Module Architecture

* `Defs.lean`: Core definitions of `IsBinaryGoldbachSum`, `oddAntidiagonalFirsts`, `oddAdjacentFirsts`, `primeCountingUpTo` ($\pi(y)$), `oddPrimeMarginal` ($\pi_{\mathrm{odd}}(m - 3)$), the four antidiagonal pair counts `qrPairCountG`, `qrPairCountD`, `qrPairCountH`, `qrPairCountK` matching Definition 2.2 of `arXiv:2611.09007v1` verbatim ($\mathcal{H}$ has first entry in $P$ and second outside $P$; $\mathcal{K}$ has first entry outside $P$ and second in $P$), the four adjacent shift counts `qrShiftR1`–`qrShiftR4`, the omitted endpoint boundary term `qrBoundaryH`, the five-block countermodel `qrCountermodelSet`, and the inductive-step premise bundle `QRInductiveStepHypotheses`.
* `MethodBarriersAndShiftObstructions.lean`: Complete proofs of the exact boundary-inclusive shift transition equation, direct unconditional failures on `Nat.Prime`, and the full inductive-step countermodel at arbitrarily large prescribed Goldbach multiplicity $2g$.
* `Questions.lean`: Settles `QazaqzehRawashdehAntidiagonalShiftRefutation` (`qazaqzehRawashdehAntidiagonalShiftRefutation_holds`) and registers `BinaryGoldbachConjecture` (`@[open_question]`).

## Main Verified Results

1. **Exact Marginals, Lemma 2.4 $\pi(2x - 3)$ Off-by-One Discrepancy, and Boundary-Inclusive Shift Law**:
   * `qr_lemma_marginal_identities` and `qr_lemma24_primeCounting_off_by_one`: proves $G_P(2x) + H_P(2x) = |\{u \in I_{2x} : P(u)\}|$ and $D_P(2x) + K_P(2x) = (x - 2) - |\{u \in I_{2x} : P(u)\}|$ for every $x \ge 2$ and decidable predicate $P$, and proves that on `Nat.Prime` for every $x \ge 3$,
     $$G(2x) + H(2x) + 1 = \pi(2x - 3) \quad (\text{\texttt{primeCountingUpTo (2 * x - 3)}}),$$
     because $2 \le 2x - 3$ is prime while $I_{2x}$ ranges over odd integers $\ge 3$.
   * `qr_exact_shift_identity_with_boundary`: proves that for every $n \ge 3$ and decidable predicate $P : \mathbb{N} \to \mathrm{Prop}$,
     $$H_P(2n + 2) + R_3(n, P) + R_4(n, P) = H_P(2n - 2) + R_1(n, P) + R_2(n, P) + B(n, P),$$
     where $B(n, P) = \text{\texttt{qrBoundaryH n P}} = \mathbf{1}_{P(3) \land \neg P(2n - 1)} + \mathbf{1}_{P(2n - 1) \land \neg P(3)}$ records the contribution of the two endpoint pairs $(3, 2n - 1)$ and $(2n - 1, 3)$ of $I_{2n + 2}$ omitted by $\psi(u, 2n - u) = (u + 2, 2n - u)$, and the interior cross-transitions $(\neg P, P, P, \neg P)$ and $(P, \neg P, \neg P, P)$ cancel bijectively under $u \mapsto 2n - 2 - u$.

2. **Direct Unconditional Refutations on `Nat.Prime`**:
   * `qr_unadjusted_shift_equation_fails_on_primes`: for every $k \ge 1$ ($n = 3k + 2$), $2n - 1 = 3(2k + 1)$ is composite so $B(n, \text{\texttt{Nat.Prime}}) = 1$, falsifying the paper's unadjusted page-5 identity $H(2n + 2) = H(2n - 2) + R_1 + R_2 - R_3 - R_4$ directly on `Nat.Prime`.
   * `qr_simultaneous_prime_failure_at_14`: at $n = 14$ ($2n = 28$), `qrBoundaryH 14 Nat.Prime = 1`, `qrShiftR1 14 Nat.Prime = 1 ≠ 0 = qrShiftR2 14 Nat.Prime`, and `qrShiftR3 14 Nat.Prime = 3 ≠ 0 = qrShiftR4 14 Nat.Prime`.
   * `qrShiftR2_unbounded_on_primes` and `qrShiftR4_unbounded_on_primes`: using Dirichlet's theorem on primes in arithmetic progressions (`Nat.forall_exists_prime_gt_and_modEq`), proves that on `Nat.Prime`, $R_1(105m + 5) = 0$ for all $m \ge 1$ while $R_2(105m + 5)$ is unbounded (via primes $p \equiv 17 \pmod{210}$), and $R_3(105m + 4) = 0$ for all $m \ge 1$ while $R_4(105m + 4)$ is unbounded (via primes $p \equiv 13 \pmod{210}$), refuting both $R_1 = R_2$ and $R_3 = R_4$.

3. **Full Inductive-Step Countermodel at Arbitrary Prescribed Goldbach Multiplicity (`qr_inductive_step_countermodel`, `qr_inductive_step_fails_for_arbitrary_goldbach_multiplicity`)**:
   * For every prescribed Goldbach multiplicity parameter $g \ge 1$ and threshold $M_0$, there exists $m \ge M_0$ ($n = 105m + 3$) such that $S = \text{\texttt{qrCountermodelSet m g}}$ satisfies **every** hypothesis of the paper's Case 1 inductive step (`QRInductiveStepHypotheses n g (· ∈ S)`):
     * exact true odd-prime marginals $|I_{2x} \cap S| = \text{\texttt{oddPrimeMarginal (2 * x)}}$ across all three levels $x \in \{n - 1, n, n + 1\}$;
     * Lemma 2.4 marginal equations (2)–(3) and Equation (5) sub-half density $2\,\pi_{\mathrm{odd}}(2x - 3) < x - 2$ ($\alpha(2x) < 1 < 2$) across all three levels;
     * strong inductive hypotheses $G_S(2n - 2) = 2g > 0$ and $G_S(2n) = 2g > 0$ on both preceding levels;
     * identical vanishing $R_1(n, S) = 0$ and $R_3(n, S) = 0$;
   * Yet $R_2(n, S) = 2g$ (together with $R_4(n, S) = 1$ and $B(n, S) = 1$) shifts $H_S(2n + 2)$ from $H_S(2n - 2) = \pi_{\mathrm{odd}}(2n - 3) - 2g$ up to $\pi_{\mathrm{odd}}(2n + 2 - 3)$, forcing **$G_S(2n + 2) = 0$**.
