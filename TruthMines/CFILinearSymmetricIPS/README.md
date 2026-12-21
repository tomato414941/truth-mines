# Linear-Size Symmetric Linear IPS Refutations of the Cai–Fürer–Immerman Equations

[Main.lean](Main.lean) proves `cfi_linear_sym_ips_refutation`, using the circuit,
`Γ-sym-IPS_LIN`, and CFI definitions in [Defs.lean](Defs.lean).

## External open problem and scope

Anuj Dawar, Erich Grädel, Leon Kullmann, and Benedikt Pago,
[Symmetric Proofs in the Ideal Proof System](https://doi.org/10.4230/LIPIcs.MFCS.2025.40),
*50th International Symposium on Mathematical Foundations of Computer Science (MFCS 2025)*,
LIPIcs vol. 345, pp. 40:1–40:18 (full version: [arXiv:2504.16820](https://arxiv.org/abs/2504.16820)).

For a finite `3`-regular undirected graph $G = (V, E)$ and a distinguished vertex $u \in V$,
the unsatisfiable Cai–Fürer–Immerman equation system $F_{\mathrm{CFI}}(G, u, 1)$ over
$\mathbb{F}_2$ (Definition 14, p. 40:13) is invariant under the even-degree edge-flip group
$$
\Gamma(G) = \left\{ \pi \in \mathbb{F}_2^{E} \;\middle|\; \forall v \in V,\; \sum_{e \in E(v)} \pi(e) = 0 \right\}
$$
acting by $\pi(x^e_i) = x^e_{i + \pi_e}$. Over $\mathbb{F}_2$, $|\Gamma(G)|$ is a power of $2$,
so orbit-averaging symmetrization (Theorems 7 and 22) fails, and general `sym-IPS_LIN` is
incomplete over $\mathbb{F}_2$ (Example 6, p. 40:9). Dawar, Grädel, Kullmann, and Pago showed
that $F_{\mathrm{CFI}}(G, u, 1)$ admits polynomial-size non-$\vec{y}$-linear $\Gamma(G)$-symmetric
IPS refutations (Theorem 15, p. 40:14) via a degree-$4|V|$ circuit in the axiom placeholders
$\vec{y}$, whereas for $\vec{y}$-linear symmetric IPS refutations ($\mathrm{sym\text{-}IPS}_{\mathrm{LIN}}$)
their best upper bound was $O(2^{|E|})$ (Theorem 16, p. 40:14; summary table, p. 40:4). They
posed as an open question (Section 1, p. 40:3; Section 6.1, p. 40:14; Section 7, first open
problem, p. 40:16) whether the $O(2^{|E|})$ upper bound in Theorem 16 can be improved or
whether $F_{\mathrm{CFI}}(G, u, 1)$ gives an exponential separation between `sym-IPS` and
`sym-IPS_LIN`.

`cfi_linear_sym_ips_refutation` resolves this question by constructing, for every finite
`3`-regular simple graph $G = (V, E)$ and every $u \in V$, an explicit $\Gamma(G)$-symmetric
$\vec{y}$-linear IPS refutation of $F_{\mathrm{CFI}}(G, u, 1)$ over $\mathbb{F}_2$ of linear
gate size $|C| \le 55 |V|$. Consequently, the CFI equation systems do not separate `sym-IPS`
from `sym-IPS_LIN`.

**Scope boundaries:** This result applies to the CFI equation system $F_{\mathrm{CFI}}(G, u, 1)$
over $\mathbb{F}_2$ under its edge-flip symmetry group $\Gamma(G)$. It does not resolve the
separate open question on subexponential `(Sym_{n+1} × Sym_n)`-symmetric IPS refutations of the
pigeonhole principle over $\mathbb{Q}$, nor does it establish general super-polynomial lower
bounds against `sym-IPS` or `sym-IPS_LIN`.

## Proof strategy

1. **Local $\vec{y}$-linear parity gadgets without orbit products:** In the non-linear proof of
   Theorem 15 (`arXiv:2504.16820`, Lemma 26), the local vertex parity polynomials
   $$
   \tau(v)(\vec{x}) = 1 + \sum_{i+j+k \equiv [v \neq u]} x^e_i x^f_j x^g_k, \qquad
   \tilde{\tau}(v)(\vec{x}) = \sum_{i+j+k \equiv [v = u]} x^e_i x^f_j x^g_k
   $$
   at $E(v) = \{e, f, g\}$ were derived via `4`-fold $\Gamma_v$-orbit products of vertex
   placeholders $\vec{y}$, which cannot be symmetrically linearized by Baur–Strassen/telescoping
   in characteristic `2`. Because $\Gamma(G) \le \mathbb{F}_2^E$ flips edge bits without
   permuting distinct edges $e, f, g$, ordering $E(v) = (e, f, g)$ breaks edge-permutation
   symmetry while preserving `100%` of $\Gamma(G)$-symmetry:
   * $\tilde{\tau}(v)(\vec{x}) = \sum_{i+j+k \equiv [v = u]} x^f_{1-j} x^g_{1-k} \cdot f_{v,(i,j,k)}(\vec{x})$,
   * $\tau(v)(\vec{x}) = \sum_{i+j+k \equiv [v = u]} x^f_{1-j}(1 + x^g_0 + x^g_1) f_{v,(i,j,k)}(\vec{x}) + \sum_{i+j+k \equiv [v \neq u]} x^f_{1-j} x^g_k f_{v,(i,j,k)}(\vec{x}) + (x^f_0 + x^f_1) f_e(\vec{x}) + f_f(\vec{x})$,
   both of which hold as exact polynomial identities over $\mathbb{F}_2$ (without Boolean axioms)
   and are computed by constant-size $\Gamma(G)$-symmetric $\vec{y}$-linear subcircuits
   $L_v(\vec{x}, \vec{y})$ and $\widetilde{L}_v(\vec{x}, \vec{y})$.
2. **Bilinear $\vec{y}$-degree-1 unfolding of the parity recurrence:** Fix an ordering
   $v_1, \dots, v_n$ of $V$. Both $\tau(v)(\vec{x})$ and $\tilde{\tau}(v)(\vec{x})$ are also
   computable by constant-size pure-$\vec{x}$ $\Gamma(G)$-symmetric subcircuits ($\vec{y}$-degree `0`),
   so the odd-parity accumulator $\tilde{\mu}_k(\vec{x})$ is computable as a pure-$\vec{x}$
   $\Gamma(G)$-symmetric subcircuit $\widetilde{U}_k(\vec{x})$ of size $O(k)$ and $\vec{y}$-degree `0`.
   Defining $C_1^{\mathrm{lin}} = L_{v_1}$ and
   $$
   C_k^{\mathrm{lin}}(\vec{x}, \vec{y}) = C_{k-1}^{\mathrm{lin}}(\vec{x}, \vec{y}) \cdot (\tau(v_k)(\vec{x}) + 1) + L_{v_k}(\vec{x}, \vec{y}) + \widetilde{U}_{k-1}(\vec{x}) \cdot \widetilde{L}_{v_k}(\vec{x}, \vec{y})
   $$
   keeps every multiplication gate of $\vec{y}$-degree at most `1`, preserves $\Gamma(G)$ DAG
   automorphisms via canonical hash-consed gate signatures, uses at most $55 |V|$ gates, and
   evaluates at $F_{\mathrm{CFI}}(G, u, 1)$ to $\mu_n(\vec{x})$.
3. **Involution proof that $\mu_n(\vec{x}) = 1$:** Expanding $\mu_n(\vec{x}) + 1$ over half-edge
   bit assignments $b : \{(v, e) \mid v \in e\} \to \mathbb{F}_2$ satisfying an even number of
   local Tseitin parities, `3`-regularity ($3|V| = 2|E|$, so $|V|$ is even) and the single odd
   target at $u$ force at least one conflicted edge $e = \{w_1, w_2\}$ with $b(w_1, e) \neq b(w_2, e)$.
   Swapping $b(w_1, e) \leftrightarrow b(w_2, e)$ on the first conflicted edge defines a
   fixed-point-free involution preserving each term and flipping parity at two distinct vertices,
   so all terms cancel in characteristic `2`.
