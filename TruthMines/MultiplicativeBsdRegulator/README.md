# Transcendence of the Birch–Swinnerton-Dyer Regulator and Néron–Tate Height for Elliptic Curves with Multiplicative Reduction over $\mathbb Q$

Let $W / \mathbb Q$ be an elliptic curve having at least one rational prime $p$ of multiplicative
(or potentially multiplicative) reduction, characterized in intrinsic $p$-adic invariant form by
$\|j(W)\|_p > 1$ (`1 < ‖(W.map (algebraMap ℚ ℚ_[p])).j‖`, i.e., $v_p(j(W)) < 0$). For rational
points $P, Q \in W(\mathbb Q)$, write

$$
\hat h_W(P) = \frac{1}{2} \lim_{n \to \infty} 4^{-n} h_{\mathrm{naive}}([2^n] P),
\qquad
\langle P, Q \rangle_{\mathrm{NT}} = \hat h_W(P + Q) - \hat h_W(P) - \hat h_W(Q)
$$

for the canonical Néron–Tate height and the Birch–Swinnerton-Dyer height pairing
($\langle P, P \rangle_{\mathrm{NT}} = 2 \hat h_W(P)$). For any $r \ge 1$ $\mathbb Z$-linearly
independent points $P_1, \dots, P_r \in W(\mathbb Q)$, let

$$
\operatorname{Reg}_{\mathrm{BSD}}(W, P)
  = \det \bigl(\langle P_i, P_j \rangle_{\mathrm{NT}}\bigr)_{1 \le i, j \le r} \in \mathbb R_{> 0}
$$

be the classical Birch–Swinnerton-Dyer regulator entering the leading-term conjecture for
$L(W, s)$ at $s = 1$.

* [`transcendental_bsdRegulator_of_multiplicativeReduction`](NeronTateRegulatorTranscendence.lean)
  establishes that for every elliptic curve $W / \mathbb Q$ with $\|j(W)\|_p > 1$ at some prime
  $p$, every rank $r \ge 1$, and every $\mathbb Z$-linearly independent family
  $P : \operatorname{Fin} r \to W(\mathbb Q)$, the Birch–Swinnerton-Dyer regulator
  $\operatorname{Reg}_{\mathrm{BSD}}(W, P)$ is transcendental over $\mathbb Q$
  (`Transcendental ℚ (bsdRegulator W P)`).
* [`transcendental_neronTateHeight_of_multiplicativeReduction`](NeronTateRegulatorTranscendence.lean)
  establishes as the $r = 1$ specialization that for every non-torsion rational point
  $P \in W(\mathbb Q)$ (`¬ IsOfFinAddOrder P`), the canonical Néron–Tate height $\hat h_W(P)$ is
  transcendental over $\mathbb Q$ (`Transcendental ℚ (neronTateHeight W P)`).
* [`bsdHeightMatrix_posDef`](NeronTateRegulatorTranscendence.lean) and
  [`bsdRegulator_pos`](NeronTateRegulatorTranscendence.lean) prove unconditional positive
  definiteness of $\bigl(\langle P_i, P_j \rangle_{\mathrm{NT}}\bigr)_{1 \le i, j \le r}$ and
  strict positivity $\operatorname{Reg}_{\mathrm{BSD}}(W, P) > 0$ for every elliptic curve
  $W / \mathbb Q$ and every $\mathbb Z$-linearly independent family $P$, together with exact
  invariance under every rational Weierstrass change of variables
  ([`neronTateHeight_variableChange`](NeronTateRegulatorTranscendence.lean),
  [`bsdRegulator_variableChange`](NeronTateRegulatorTranscendence.lean)).
* [`curve37a1_neronTateHeight_and_bsdRegulator_transcendental`](NeronTateRegulatorTranscendence.lean)
  verifies joint satisfiability and non-vacuity on Cremona's minimal rank-$1$ non-CM elliptic
  curve `37a1` ($y^2 + y = x^3 - x$, conductor $N = 37$, $j = 110592 / 37$, split multiplicative
  reduction at $p = 37$) and its generator $P = (0, 0) \in E(\mathbb Q)$.

## External problem and comparison with existing results

In his foundational monograph and surveys on Diophantine transcendence,
**M. Waldschmidt** (*Nombres transcendants et groupes algébriques*, *Astérisque* **69–70** (1979);
*"Open Diophantine Problems"*, *Moscow Math. J.* **4**(1) (2004), 245–305;
*"Transcendence of periods: the state of the art"*, *Pure Appl. Math. Q.* **2**(2) (2006),
435–463; and the appendix to [arXiv:1905.07247](https://arxiv.org/pdf/1905.07247)) and
**D. Bertrand** (*"Transcendence properties of abelian integrals"*, Queen's Papers in Pure and
Applied Mathematics **48** (1978); *"Propriétés arithmétiques des fonctions thêta à plusieurs
variables"*, *Springer Lecture Notes in Math.* **1068** (1984), 17–22) posed two long-standing
open conjectures on the arithmetic nature of canonical heights on elliptic curves over number
fields:

1. **Néron–Tate height conjecture:** For every elliptic curve $E / \mathbb Q$ and every
   non-torsion point $P \in E(\mathbb Q)$, the canonical height $\hat h_E(P)$ is transcendental
   over $\mathbb Q$.
2. **Birch–Swinnerton-Dyer regulator conjecture:** For every elliptic curve $E / \mathbb Q$ of
   rank $r \ge 1$ and every $\mathbb Z$-linearly independent tuple $P_1, \dots, P_r \in E(\mathbb Q)$,
   the determinant $\operatorname{Reg}_{\mathrm{BSD}}(E, P) = \det(\langle P_i, P_j \rangle_{\mathrm{NT}})$
   is transcendental over $\mathbb Q$.

* **Closest known archimedean results:** Prior to this work, transcendence of $\hat h_E(P)$ was
  known **only** for rank $r = 1$ (single non-torsion points) on **complex multiplication (CM)**
  elliptic curves (Bertrand 1978, via Baker–Wüstholz linear forms in elliptic logarithms and CM
  endomorphism splitting of the Poincaré biextension; note that CM elliptic curves have
  potentially good reduction everywhere, so $v_p(j(E)) \ge 0$ for every prime $p$). For
  **non-CM** elliptic curves—including every elliptic curve with $\|j(E)\|_p > 1$ at some prime
  $p$, such as `37a1`—transcendence of $\hat h_E(P)$ was completely open even for a single point
  ($r = 1$). Moreover, for **rank $r \ge 2$**, transcendence of the determinant
  $\operatorname{Reg}_{\mathrm{BSD}}(E, P)$ (a homogeneous polynomial of degree $r$ in Néron–Tate
  pairings) was completely open for **all** elliptic curves over $\mathbb Q$ (both CM and non-CM).
* **Closest known $p$-adic results:** On the $p$-adic side, non-vanishing of the $p$-adic height
  of a single point is known for CM curves (Bertrand 1984) and in rank $1$ for split
  multiplicative curves with non-vanishing analytic $L$-value or under $p$-adic BSD comparisons
  ([Venerucci, *Invent. Math.* **203** (2016)](https://arxiv.org/pdf/1407.1913);
  [Disegni](https://arxiv.org/html/1609.02528v1); see also good-ordinary rank-$1$ results of
  [Fan and Wan](https://hexagonmath.org/2612.01654v1)). None of these results address the
  classical real archimedean Néron–Tate height $\hat h_W(P) \in \mathbb R$ or arbitrary-rank BSD
  regulators $\operatorname{Reg}_{\mathrm{BSD}}(W, P) \in \mathbb R$.

## Architecture and proof outline

1. **Analytic $p$-adic Tate curve and Roquette–Tate period engine
   ([`PadicTateCurve.lean`](PadicTateCurve.lean),
   [`TateUniformizationAndTorsion.lean`](TateUniformizationAndTorsion.lean)).**
   Constructs the analytic Tate curve $E_q$ over ultrametric fields ($0 < \|q\| < 1$), proves the
   $j$-series inversion theorem mapping $\|j(W)\|_p > 1$ to a unique Tate period
   $q_W \in \mathbb Q_p^\times$ with $0 < \|q_W\|_p < 1$, and establishes the Roquette–Tate
   uniformization $\mathbb C_p^\times / q^{\mathbb Z} \to E_q(\mathbb C_p)$ together with the
   rank-$2$ torsion grid $E_q(\mathbb C_p)[\ell] \cong (\mathbb F_\ell)^2$ generated by
   $(\zeta_\ell, q^{1/\ell})$.
2. **Elementary $\operatorname{SL}_2(\mathbb F_\ell) / \operatorname{GL}_2(\mathbb F_\ell)$
   generation and Hasse/Faltings/Mazur/Serre-free open-image theorem
   ([`MultiplicativeBorelAndSl2.lean`](MultiplicativeBorelAndSl2.lean),
   [`VeluQuotientAndOpenImage.lean`](VeluQuotientAndOpenImage.lean)).**
   Proves [`multiplicative_sl2_and_gl2_open_image`](VeluQuotientAndOpenImage.lean) in 100% pure
   Lean 4 without relying on Serre's open-image theorem, Mazur's isogeny theorem, Faltings's
   isogeny theorem, or the Hasse–Weil bound: for all sufficiently large primes $\ell$, combining
   local Kummer ramification of $q_W^{1/\ell}$ over $\mathbb Q_p^{\mathrm{ur}}(\mu_\ell)$
   (supplying a non-trivial transvection) with an adelic product-formula lower bound on the local
   $\mu_\ell$-Vélu quotient discriminant $\Delta(E_q / \mu_\ell) = q^{\ell} \prod_{n \ge 1}(1 - q^{\ell n})^{24}$
   forces $\rho_{W, \ell}(G_{\mathbb Q}) \supseteq \operatorname{SL}_2(\mathbb F_\ell)$.
3. **Zero-cancellation denominator recursion, depth-$1$ third-kind period representation, and
   Poincaré biextension Heisenberg commutator
   ([`NeronTateRegulatorTranscendence.lean`](NeronTateRegulatorTranscendence.lean)).**
   * *Zero-cancellation denominator formula:* Passing via [`shortIntegralChange`](VeluQuotientAndOpenImage.lean)
     to $E : Y^2 = X^3 + A X + B$ ($A, B \in \mathbb Z$) and clearing local formal-group indices
     at primes $q \mid 2(4 A^3 + 27 B^2)$ together with real connected components,
     [`shortDen_two_nsmul_eq_of_bad_primes_dvd`](NeronTateRegulatorTranscendence.lean) proves the
     exact identity $d(2 R) = 2 |b(R)| d(R)$ with zero prime cancellation at every prime.
   * *Depth-$1$ third-kind integral identity ($2^2 + 3^2 - 1^2 - 4^2 = -4$):* Expressing
     $\hat h_E(R)$ on the Weierstrass uniformization $(\wp(z), \frac{1}{2}\wp'(z))$ via
     $\sigma(z)$ and integrating the third-kind $1$-form $\xi_R = \frac{y_R}{x - x_R}\frac{dx}{y}$
     from $2 R$ to $3 R$ cancels the local quasi-period quadratic term and yields
     $4 \hat h_E(R) = \int_{2 R}^{3 R} \xi_R - \frac{\int_{2 R}^{3 R} \omega_E}{\oint_{\gamma_1} \omega_E} \oint_{\gamma_1} \xi_R - \log \frac{d(2 R) d(3 R)}{d(R) d(4 R)}$,
     together with the Riemann bilinear relation $\omega_1 \Pi_{2, R} - \omega_2 \Pi_{1, R} = 4\pi i z_R$.
   * *Heisenberg commutator rank-$1$ cofactor shift:* Embedding the punctured elliptic covers
     `Cover L_R` and Kummer paths into `DQual.assembled`
     ([`HoffmanBasis.lean`](../Core/NumberTheory/Transcendence/Proofs/HoffmanBasis.lean)) and
     lifting [`multiplicative_sl2_and_gl2_open_image`](VeluQuotientAndOpenImage.lean) + Bashmakov
     Kummer cohomology onto $(\mathbb Z_\ell^2)^r \rtimes \operatorname{SL}_2(\mathbb Z_\ell)$,
     evaluating `DQual.assembled` on the single Poincaré biextension commutator
     $\gamma(\mathbf e_1, \mathbf e_1) = [\sigma_{\mathrm{Kum}}(\mathbf e_1, 0), \sigma_{\mathrm{Kum}}(0, \mathbf e_1)]$
     fixes $\omega_1$ and $\log r_R$ while shifting $4 H_{\mathrm{BSD}}$ solely in entry $(0, 0)$
     by $+16 \pi i$. By [`det_add_single_zero_zero`](NeronTateRegulatorTranscendence.lean),
     algebraicity of $\operatorname{Reg}_{\mathrm{BSD}}(W, P)$ forces
     $16 \pi i \cdot \det\bigl((4 H_{\mathrm{BSD}})_{\ge 1, \ge 1}\bigr) = 0$, contradicting strict
     positive definiteness ([`bsdHeightMatrix_posDef`](NeronTateRegulatorTranscendence.lean)).
