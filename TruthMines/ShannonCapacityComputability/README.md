# Disproof of Meiburg's Conjecture 1 on Commuting-Operator vs. Tensor-Product Graph Capacity

Machine-checked Lean 4 disproof of **Conjecture 1** of Alexander Meiburg, *"Bounding the Graph Capacity With Quantum Mechanics and Finite Automata"*, *IEEE Transactions on Information Theory*, Vol. 71, No. 5, pp. 3305–3316, May 2025, [`DOI: 10.1109/TIT.2025.3544970`](https://doi.org/10.1109/TIT.2025.3544970) ([`arXiv:2403.10985`](https://arxiv.org/abs/2403.10985), Section 5.5, Conjecture 1).

## Problem Statement and Scope Boundary

Meiburg (2025) introduced a noncommutative polynomial optimization (NPO) relaxation for the Shannon zero-error capacity $\Theta(G)$ of a finite simple graph $G = (V, E)$, whose sum-of-squares (SOS) semidefinite hierarchy converges from above to the commuting-operator value of the NPO problem, and posed:

> **Conjecture 1** (Meiburg 2025, Section 5.5; `arXiv:2403.10985`): *"The tensor-product and commuting operator values of the problem defined in Sections 5.2 and 5.3 are equal."*

As stated in Meiburg's Abstract and Section 5.5 (via the graph-join amplification $G + K_m$ of Theorem 11, where $\Theta(G + K_m) = \Theta(G)$), equality between the commuting-operator and finite-dimensional tensor-product values of this NPO problem would yield an algorithm for computing the Shannon capacity $\Theta(G)$ of every finite graph.

**Explicit Scope Note:** This module **disproves Meiburg's Conjecture 1** and shows that the commuting-operator value of Meiburg's NPO formulation fails to converge to $\Theta(G)$ (diverging at rate $\ge \sqrt{|V| + m}$ as $m \to \infty$ along $G + K_m$). It **does not** settle whether the Shannon capacity $\Theta(G)$ of finite graphs is Turing-computable in general, which remains open.

## Model Fidelity

To rule out any ambiguity between Meiburg's literal algebraic equations in Section 5.2 and the backwards-reachability specification of Algorithm 1 in Section 3.3, all main counterexamples and bounds are formalized over **both** variants on genuine complex Hilbert spaces (`[NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]` with bounded operators `H →L[ℂ] H`, Loewner positivity, and star-adjoints):

1. **Literal Section 5.2 Forward Closure (`IsMeiburgForwardNPO`)**: enforces Equations (11)–(16) literally, including $F U_{g,h} F U_{g,h}^\dagger F = U_{g,h} F U_{g,h}^\dagger$, together with Meiburg's Appendix-C Hermitianization $M P = P^2$ (`HasHermitianSqEigenvalue`, proved equivalent to right-eigenvalue achievement `HasRightEigenvalue` in `hasRightEigenvalue_iff_hasHermitianSqEigenvalue`).
2. **Algorithm-1 Backwards Closure (`IsMeiburgBackwardNPO`)**: replaces Equations (12)–(13) by backwards-reachability closure $F U_{g,h}^\dagger F U_{g,h} F = U_{g,h}^\dagger F U_{g,h}$.
3. **Finite-Dimensional Bipartite Tensor-Product Model (`FiniteTensorSoundness.lean`)**: quantifies over all finite local dimensions $d_A, d_B \in \mathbb{N}$ on $\mathbb{C}^{d_A} \otimes \mathbb{C}^{d_B}$ (`EuclideanSpace ℂ (Fin dA × Fin dB)`) with local operators $U_{g,0} = A_g \otimes I_{d_B}$, $U_{0,h} = I_{d_A} \otimes B_h$, and bipartite swap $S(x, y) = (y, x)$.

## Main Formally Verified Results

* **Exact Finite-Dimensional Tensor-Product Soundness on Complete Graphs ([`FiniteTensorSoundness.lean`](FiniteTensorSoundness.lean))**:
  For every nonempty finite vertex set $V$, on the complete graph $K_V = \top$ (where `shannonCapacity ⊤ = 1`), both finite-dimensional bipartite tensor-product values equal $1$ across all local dimensions $d_A, d_B$:
  `meiburgForwardTensorValue ⊤ = 1` and `meiburgBackwardTensorValue ⊤ = 1`.
* **Universal Infinite-Dimensional Fock-Space Lower Bound ([`FockSpaceCounterexample.lean`](FockSpaceCounterexample.lean))**:
  On the separable sequence Hilbert space $\ell^2(\mathrm{List}\,V \times \mathrm{List}\,V) \cong \ell^2(V^*) \hat{\otimes} \ell^2(V^*)$, Cuntz–Toeplitz backward-shift co-isometries satisfy **both** `IsMeiburgForwardNPO G` and `IsMeiburgBackwardNPO G` simultaneously for **every** finite simple graph $G$ on $V$, and achieve every $\lambda \in (0, \sqrt{|V|})$ as an exact real eigenvalue of `objectiveOp` (and via $M P = P^2$), proving unconditionally:
  $$\sqrt{|V|} \ \le \ \mathrm{meiburgForwardCommutingValue}(G) \ \le \ |V|, \qquad \sqrt{|V|} \ \le \ \mathrm{meiburgBackwardCommutingValue}(G) \ \le \ |V|.$$
* **Disproof of Meiburg's Conjecture 1 and Unbounded Multiplicative Gap ([`Main.lean`](Main.lean))**:
  For every $k \ge 2$, on $K_k = (\top : \mathrm{SimpleGraph}\,(\mathrm{Fin}\,k))$, both finite-dimensional tensor-product values equal $1$ while both commuting-operator values are at least $\sqrt{k} > 1$, disproving Conjecture 1 under both closure conventions with an unbounded multiplicative gap $\ge \sqrt{k} \to \infty$. For every finite graph $G$ with $\Theta(G) < \sqrt{|V|}$ (and along every graph-join amplification sequence $G + K_m$), both commuting-operator values strictly exceed $\Theta(G)$ and diverge as $m \to \infty$.
* **Full-Unitary Transition Dichotomy ([`OperatorProjections.lean`](OperatorProjections.lean), [`BaumslagSolitarUnitary.lean`](BaumslagSolitarUnitary.lean), [`Main.lean`](Main.lean))**:
  Strengthening partial-isometry transitions to full bijective unitaries (`IsUnitaryTransitions`, $U^\dagger U = U U^\dagger = I$) cannot repair the relaxation: under literal Section 5.2 forward closure, isometric transitions force $D = 0$ (objective $0$) on every graph with an edge (`IsMeiburgForwardNPO.diag_eq_zero_of_isometry`), whereas under Algorithm-1 backwards closure, an explicit bijective unitary representation of the amenable rational Baumslag–Solitar semidirect product $\mathbb{Z} \ltimes_k \mathbb{Q}$ on $\ell^2((\mathbb{Z} \times \mathbb{Q})^2)$ satisfies `IsMeiburgBackwardNPO G` for every nonempty finite graph $G$ while explicit Følner unit vectors $\Psi \in \mathrm{im}(D)$ achieve $\|M \Psi - |V| \Psi\| < \varepsilon$ for all $\varepsilon > 0$.
