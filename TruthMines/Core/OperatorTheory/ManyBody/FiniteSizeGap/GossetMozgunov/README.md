# Gosset–Mozgunov finite-size spectral-gap threshold

**Foundation track:** quantum-many-body-info, frustration-free local
Hamiltonian spectral theorems.

This Draft targets the complete periodic-chain result of
[Gosset and Mozgunov, Theorem 3](https://arxiv.org/pdf/1512.00088#page=5).
For an open \(n\)-site gap lower bound \(\epsilon\), \(n>2\), and a ring
of length \(m>2n\), the asserted periodic gap is at least
\[
 \frac56\,\frac{n^2+n}{n^2-4}\left(\epsilon-\frac6{n(n+1)}\right).
\]
[OptimalGapGoal](../GossetMozgunov.lean) is an **unproved proposition**.
It uses the existing physical spin matrices, projections genuinely
supported on adjacent tensor factors, and cyclic translation by their
actual permutation matrix. The gap certificate is the operator
inequality \(H^2\geq\gamma H\) for a positive semidefinite Hamiltonian.

## Proof route

1. Put \(\ell=n-1\) and deform the local open windows with the paper's
   quadratic weights \(w_j=(j+1)(\ell-j)\). [Weights.lean](Weights.lean)
   checks the exact sums and the decrease of the overlap coefficients.
   For offset \(k\), set \(s=\ell-k\). The coefficient is the square sum
   for the shorter window plus \(k(\ell+1)\) times its ordinary sum, so
   the decrease follows from a nonnegative polynomial difference.
2. Expand the sum of the weighted window squares and count their exact
   cyclic coefficients. Nonneighboring edge projections commute by
   tensor support, so their products are positive; adjacent terms have
   exactly matching coefficients in the upper comparison with \(H^2\).
3. Let \(Q_j\) project onto the positive spectrum of the unweighted
   window \(A_j\). Its local gap gives \(A_j\geq\epsilon Q_j\), and the
   weighted window \(B_j\) vanishes on the kernel of \(A_j\). The square
   \((\ell B_j-\epsilon S Q_j)^2\), plus
   \(\epsilon S^2(A_j-\epsilon Q_j)\), is positive, where \(S=\sum w_i\).
   Summing this operator inequality supplies the weighted lower
   comparison directly. Translation transports the single open-window
   gap certificate to every window.
4. Combine the two operator inequalities and evaluate the exact
   quadratic-weight coefficients to obtain the stated spectral bound.

[TNLean's finite-range Knabe comparison](https://github.com/LionSR/TNLean/blob/main/TNLean/MPS/ParentHamiltonian/Gap/Comparison/FiniteRangeKnabeGap.lean)
uses a different threshold for parent Hamiltonians. The endpoint here is
the optimized deformed-window threshold \(6/(n(n+1))\), not the
unweighted Knabe estimate.

[Omega Principia's integer calculation](https://github.com/drakestapleton/omega-principia/blob/main/proofs/QuantumSpinKnabeLaw.lean)
also checks the optimized threshold's arithmetic, including the square
method under scalar hypotheses. Its general weighted theorem assumes the
two energy expansions, noncommuting/commuting coefficient comparison,
operator-square bound, and local-gap comparison. The present endpoint
derives all of those from the actual complex spin matrices.
