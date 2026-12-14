# Universal and Small-$k$ Upper Bounds for the Bermond–Thomassen Conjecture (`TruthMines.BermondThomassenDisjointCycles`)

## Problem Background and Literature Baseline

For each integer $k \ge 1$, let $f(k)$ denote the least integer $d$ such that every finite nonempty
simple loopless directed graph $D$ (opposite arcs $u \to v$ and $v \to u$ allowed, forming directed
$2$-cycles; no self-loops or parallel arcs) with minimum out-degree $\delta^+(D) \ge d$ contains $k$
pairwise vertex-disjoint directed cycles. **Bermond and Thomassen** (*J. Graph Theory* 5 (1981),
1–43; Bondy & Murty *Graph Theory* 2008, Unsolved Problem 52) conjectured that
$$f(k) = 2k - 1 \quad \text{for every } k \ge 1,$$
matching the complete symmetric digraph $K_{2k-1}^{\leftrightarrow}$.

Standing external records:
- **Exact small-$k$ values**: $f(1) = 1$; $f(2) = 3$ (Thomassen, *Combinatorica* 3 (1983), 393–396);
  $f(3) = 5$ (Lichiardopol, Pór, and Sereni, *SIAM J. Discrete Math.* 23(2) (2009), 979–992; short
  proof by Bai and Manoussakis, `arXiv:1805.02999`). The exact value of $f(k)$ remains open for all
  $k \ge 4$.
- **Universal all-$k$ linear upper bound**: Alon (*J. Combin. Theory Ser. B* 68 (1996), 167–178)
  proved $f(k) \le 64 k$ for all $k \ge 1$. **Bucić** (*Discrete Math.* 341(8) (2018), 2231–2236,
  `arXiv:1701.06364`) improved this to the standing universal record **$f(k) \le 18 k$ for all
  $k \ge 1$** (with $f(k) \le 12 k$ for $k \le 10$ and $f(k) \le 15 k + 30$ for $k < 2^{13}$, noting
  in Section 4 a $\approx 16 k$ barrier for uniform iterative splitting).
- **Large-$k$ asymptotic bounds**: Bang-Jensen, G. Wang, and Y. Wang (`arXiv:2610.11517`, Oct 2026)
  established $f(k) \le \lceil 2k + 64 k^{3/4}\sqrt{\log(4k)} \rceil$ for $k \ge 10^{12}$ via
  fractional cycle packings ($\nu^*(D) \ge \delta^+(D)/2$). Folz (`Altifina-Dev/bermond-thomassen`,
  Dec 2026) announced an asymptotic large-$k$ argument for unquantified $k \gg 1$ ($r \ge (\log n)^{130}$),
  leaving explicit small-$k$ ($k \ge 4$) and the universal all-$k$ constant open.

## Target Theorems and Campaign Architecture

This campaign package establishes in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard
axioms only):

1. **Universal All-$k$ Upper Bound $f(k) \le 13 k$**: for every integer $k \ge 1$, every finite
   nonempty simple loopless digraph $D$ with $\delta^+(D) \ge 13 k$ contains $k$ pairwise
   vertex-disjoint directed cycles (`bermondThomassenNumber k ≤ 13 * k`), improving Bucić's
   standing $18 k$ universal bound and crossing below his $16 k$ uniform-splitting barrier.
2. **Explicit Small-$k$ ($k \ge 4$) Records**: **$f(4) \le 16$** (via asymmetric $(1, 3)$-splitting
   with $p_1 = 1/3, p_2 = 2/3$ and the digon-free order lower bound $|V(D)| \ge 2r - 2k + 3$,
   improving Bucić's $f(4) \le 48$ and uniform-threshold $25$), together with **$f(5) \le 22$** and
   **$f(6) \le 26$**.

| Module | Status | Role |
| --- | --- | --- |
| [`Basic.lean`](Basic.lean) | Verified (`0 sorry`) | `Digraph`, degrees, handshaking, walks, simple cycles, reversal duality, partition gluing `HasDisjointCycles.of_coloring`, `bermondThomassenNumber`, $K_{2k-1}^{\leftrightarrow}$ lower bound, and $f(1) = 1$ |
| `MinCounterexampleOrder.lean` | Planned (next turn) | Loop-lifting & arc-contraction structure of minimum-order $r$-out-regular counterexamples, Turán upper bound $|V(D)| \le (k-1)(r^2 - r + 1)$, and maximal digon-matching lower bound $|V(D)| \ge 2r - 2k + 3$ |
| `TwoAndThreeCycles.lean` | Planned (next turn) | Self-contained Lean 4 proofs of Thomassen's $f(2) = 3$, Lichiardopol–Pór–Sereni two-defect lemma, 3-path Menger augmentation, and $f(3) = 5$ |
| `FractionalCyclePacking.lean` | Planned (next turn) | Directed shortest-path ball boundary lemma via finite interval telescoping, $\tau^*(D) \ge \delta^+(D)/2$, and Hahn–Banach minimax cycle distribution existence |
| `ProbabilisticSplittingAndDeletion.lean` | Planned (next turn) | Finite-averaging 2-type asymmetric splitting, rational MGF binomial tail bounds, and deterministic convex-secant $q$-th moment potential cycle-deletion induction |
| `FixedPointCert.lean` & `UniversalLinearBound.lean` | Planned (next turn) | Pure-kernel $2^{64}$-scaled upper-bound DAG verifier covering $1 \le k < 131{,}072$, symbolic proof for all $k \ge 131{,}072$, and final $f(k) \le 13 k$ and $f(4) \le 16$ theorems |
