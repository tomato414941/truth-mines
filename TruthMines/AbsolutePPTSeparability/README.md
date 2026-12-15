# Absolutely PPT Quantum States: All-Dimension Werner Characterization and Covariance Matrix Non-Detection

This directory resolves in Lean 4 two open problems from S. Arunachalam, N. Johnston, and
V. Russo, *"Is Absolute Separability Determined by the Partial Transpose?"*, *Quantum Information &
Computation* **15**(7&8) (2015), 0694–0720 (`arXiv:1405.5853v3`):

1. **All-dimension Werner state APPT characterization** (`arXiv:1405.5853v3`, Section 6.1,
   Theorem 5 & p. 13): for every dimension $n \ge 2$ and every $\alpha \in \mathbb{R}$, the
   $n \otimes n$ Werner operator $\rho_n(\alpha) = (n^2 - n\alpha)^{-1}(I_{n^2} - \alpha S_n)$ is
   **absolutely PPT** ($(U \rho_n(\alpha) U^\dagger)^{\Gamma_B} \succeq 0$ for all $U \in U(n^2)$)
   if and only if
   $$-\frac{1}{n - 1} \le \alpha \le \frac{1}{n}.$$
2. **All-dimension non-detection of absolutely PPT states by the Covariance Matrix Criterion**
   (`arXiv:1405.5853v3`, Section 7, Outlook, p. 21): for all local dimensions $m, n \ge 2$, every
   absolutely PPT state $\rho$ on $\mathbb{C}^m \otimes \mathbb{C}^n$, and all finite
   Hilbert–Schmidt orthonormal Hermitian observable families $\{A_i\}$ on $\mathbb{C}^m$ and
   $\{B_j\}$ on $\mathbb{C}^n$, the Gittsovich–Gühne–Hyllus–Eisert trace-norm Covariance Matrix
   Criterion (*Phys. Rev. A* **78**, 052319 (2008), Proposition IV.2, Eq. (42); `arXiv:0803.0757`)
   $$\|C(\rho, A, B)\|_{\mathrm{Tr}}^2 \le \bigl(1 - \operatorname{Tr}(\rho_A^2)\bigr)\bigl(1 - \operatorname{Tr}(\rho_B^2)\bigr)$$
   holds unconditionally, where
   $C(\rho, A, B)_{i,j} = \operatorname{Re}\operatorname{Tr}(\rho(A_i \otimes B_j)) - \operatorname{Re}\operatorname{Tr}(\rho_A A_i)\operatorname{Re}\operatorname{Tr}(\rho_B B_j)$.

## Background and Literature Comparison

### 1. Werner states (`WernerStatesAPPT.lean`)
In Theorem 5 of `arXiv:1405.5853v3` (Section 6.1, p. 13), Arunachalam, Johnston, and Russo proved
that $\rho_n(\alpha)$ is absolutely separable (hence absolutely PPT) when $-1/n \le \alpha \le 1/n$
and is *not* absolutely PPT when $\alpha < -1/(n - 1)$ or $\alpha > 1/n$, leaving open whether
$\rho_n(\alpha)$ is absolutely PPT on $[-1/(n - 1), -1/n)$ for general $n$. We settle the full
equivalence uniformly for all $n \ge 2$ via sharp partial-transpose bounds for
sub-antisymmetric-rank Hermitian effects (`effect_partialTransposeB_bounds` in
`WernerProjectionPT.lean`).

### 2. Covariance Matrix Criterion on APPT states (`CovarianceMatrixAPPT.lean`)
In Section 5.1 (Theorem 1) of `arXiv:1405.5853v3`, Arunachalam, Johnston, and Russo showed that
the realignment / CCNR criterion $\|R(\rho)\|_{\mathrm{Tr}} \le 1$ cannot detect entanglement in
any absolutely PPT state, and in Section 7 (p. 21) posed as an open problem whether stronger
separability criteria based on **covariance matrices** (citing Gittsovich, Gühne, Hyllus, and
Eisert, *Phys. Rev. A* **78**, 052319 (2008)) can detect entanglement in absolutely PPT states.
Unlike CCNR—which is linear in $\rho$ with constant right-hand side $1$ (`Corollary IV.11` of
`arXiv:0803.0757` follows from Proposition IV.2 by loosening $1 - \operatorname{Tr}(\rho_{A/B}^2)$
via AM–GM)—the trace-norm Covariance Matrix Criterion is quadratically nonlinear in $\rho$ on both
sides and detects PPT bound entanglement that CCNR misses. We prove that it nevertheless holds on
every absolutely PPT state across all bipartite dimensions $m, n \ge 2$:

1. **Zero-loss Legendre witness family** (`LegendreCovarianceWitness.lean`):
   Singular-value basis rotation (`exists_orthonormal_diag_sum_eq_nuclearNorm`), shifting by the
   traceless reduced states $X_A = \rho_A - I_m / m$ and $X_B = \rho_B - I_n / n$, and introducing a
   Legendre scale $\alpha > 0$ produces a family of block-positive Hermitian operators
   $W(\alpha) = \text{cmcLegendreWitness}(\alpha, X_A, X_B, A', B')$ whose nonnegativity on
   product states yields Proposition IV.2 for all separable states
   (`nuclearNorm_crossCovarianceMatrix_sq_le_of_isSeparableState`) and whose nonnegativity on $\rho$
   for all $\alpha > 0$ recovers $\|C(\rho, A, B)\|_{\mathrm{Tr}}^2 \le (1 - \operatorname{Tr}(\rho_A^2))(1 - \operatorname{Tr}(\rho_B^2))$
   with zero algebraic loss (`diag_sum_sq_le_of_cmcLegendreWitness_nonneg`).
2. **All dimensions $(m, n) \ne (2, 2)$ via Frobenius witness cap**
   (`FrobeniusWitnessBound.lean`, `cmcLegendreWitness_frobenius_le_three`):
   Using the APPT purity bound $mn \operatorname{Tr}(\rho^2) \le 3/2$ (cf. `arXiv:2608.09832`),
   every Hermitian operator $W$ satisfying $mn \operatorname{Tr}(W^2) \le 3 (\operatorname{Tr} W)^2$
   and $\operatorname{Tr} W > 0$ satisfies $\operatorname{Tr}(\rho W) \ge 0$ on all
   $\rho \in \mathrm{APPT}_{m,n}$ (`trace_mul_nonneg_of_isAbsolutelyPPT_of_frobenius_le`). For
   $2 \le m \le n$ with $(m, n) \ne (2, 2)$, orthogonal decomposition of $W(\alpha)$ together with
   $(m + 1)(n + 1) \le \frac{3}{2} mn$ and $m + 3 \le 2n$ establishes
   $mn \operatorname{Tr}(W(\alpha)^2) \le 3(\operatorname{Tr} W(\alpha))^2$ for every $\alpha > 0$;
   $n < m$ follows by bipartite subsystem swap (`swapBipartite`).
3. **Critical $2 \otimes 2$ regime via exact rank-1 + PT-rank-1 decomposition**
   (`TwoQubitCovariancePPT.lean`, `twoQubit_nuclearNorm_crossCovarianceMatrix_sq_le_of_isPPT`):
   At $m = n = 2$, $(m + 1)(n + 1)/(mn) = 9/4 > 3/2$, so Frobenius purity bounds fail. Instead, for
   the orthonormal Pauli basis, $W(\alpha)$ decomposes identically as
   $|\psi_P\rangle\langle\psi_P| + (|\psi_Q\rangle\langle\psi_Q|)^{\Gamma_B}$
   (`cmcLegendreWitness_pauli3_eq_proj_add_pt`), proving the full trace-norm Covariance Matrix
   Criterion for all $2 \otimes 2$ PPT states via 3D singular-value decomposition and $O(3)$ Pauli
   reflection/unitary implementation. Non-vacuity of entanglement detection is certified on the
   2-qubit Bell state (`bellState_violates_covarianceMatrixCriterion`, $9/4 > 1/4$).

## Verification

```bash
lake build TruthMines.AbsolutePPTSeparability.Questions
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/AbsolutePPTSeparability/*.lean
python3 -E -B -O tools/check_submission.py --diff upstream/main
```

All proofs are pure Lean 4 kernel-checked (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`, zero `native_decide`, and zero external certificates. Whether $\rho_n(\alpha)$ is also
*absolutely separable* on $[-1/(n - 1), -1/n)$ for $n \ge 3$, as well as the general
$\mathrm{APPT}_{m,n} = \mathrm{ASEP}_{m,n}$ problem, remains open.
