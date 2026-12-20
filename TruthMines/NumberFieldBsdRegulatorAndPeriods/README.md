# Multi-Place Transcendence and Period–Regulator Algebraic Independence for Number-Field Birch–Swinnerton-Dyer Invariants

Pure Lean 4 formalization establishing unconditional transcendence over $\mathbb{Q}$ of canonical Néron–Tate heights, arbitrary-rank Birch–Swinnerton-Dyer regulators, and the Dokchitser–Dokchitser number-field Strong-BSD archimedean period–regulator–discriminant quotient across **arbitrary number fields $K$ (`[Field K] [NumberField K]`) of arbitrary signature $(r_1, r_2)$**, together with joint algebraic independence over $\mathbb{Q}$ of the 4-tuple

$$
\bigl(\Omega_{\mathbb{R}}(W),\; \Omega_{\mathbb{C}}(W),\; \pi,\; \operatorname{Reg}_{\mathrm{BSD}}(W / K, P)\bigr)
$$

for every elliptic curve $W : \mathtt{WeierstrassCurve}\;\mathbb{Q}$ (`[W.IsElliptic]`) with multiplicative (or potentially multiplicative) reduction $1 < \|j(W)\|_p$ at some prime $p$ and every $\mathbb{Z}$-linearly independent tuple $P : \operatorname{Fin} r \to (W.\mathtt{baseChange}\;K).\mathtt{toAffine.Point}$ ($r \ge 1$), as well as height and regulator transcendence for arbitrary twisted $K$-curves $E : \mathtt{WeierstrassCurve}\;K$ (`[E.IsElliptic]`) with non-integral rational $j$-invariant.

## Target Theorems & Scope

1. **4-Tuple Multi-Place Period–Regulator Algebraic Independence (`algebraicIndependent_realPeriod_complexPeriod_pi_numberFieldBsdRegulator`)**:
   Combines the real Néron period $\Omega_{\mathbb{R}}(W) = \int_{W(\mathbb{R})} |\omega_W|$, the 2-dimensional complex-place BSD covolume period $\Omega_{\mathbb{C}}(W) = \int_{W(\mathbb{C})} |\omega_W \wedge \overline{\omega_W}| = 2 |\operatorname{Im}(\overline{\omega_1}\omega_2)|$, $\pi$, and the number-field BSD regulator $\operatorname{Reg}_{\mathrm{BSD}}(W / K, P)$.
2. **Silverman's Canonical Height and Elliptic Regulator Conjectures Over Arbitrary Number Fields (`transcendental_numberFieldNeronTateHeight`, `transcendental_numberFieldBsdRegulator`)**:
   Handles arbitrary complex archimedean places ($r_2 \ge 1$), resolving the non-holomorphic Riemann-form Green's function barrier via Heisenberg-commutator invariance of $(z_\sigma - \bar{z}_\sigma)^2 / (2 \omega_2 - b_\tau \omega_1)$ and positive-definite trace-positivity polynomial shifts across Galois-conjugate embeddings $\sigma : L \to+* \mathbb{C}$.
3. **Dokchitser–Dokchitser Number-Field Strong-BSD Leading Quotient Non-Cancellation (`transcendental_dokchitserArchimedeanBsdFactor`)**:
   Proves transcendence over $\mathbb{Q}$ of $\Omega_{\mathbb{R}}(W)^{r_1(K)} \Omega_{\mathbb{C}}(W)^{r_2(K)} \operatorname{Reg}_{\mathrm{BSD}}(W / K, P) / \sqrt{|\operatorname{discr}(K)|}$ (`FormalConjectures/Millennium/BSD.lean`, `WeierstrassCurve.Affine.NumberField.bsdQuotient`; Dokchitser–Dokchitser, *Ann. of Math.* **172** (2010), Conjecture 2.1).
