# Transcendence of the Birch–Swinnerton-Dyer Regulator and Néron–Tate Height for Elliptic Curves with Multiplicative Reduction over $\mathbb Q$

Let $W / \mathbb Q$ be an elliptic curve having at least one rational prime $p$ of multiplicative
(split or non-split) or potentially multiplicative reduction, characterized in intrinsic $p$-adic
invariant form by $\|j(W)\|_p > 1$ (`1 < ‖(W.map (algebraMap ℚ ℚ_[p])).j‖`, i.e.,
$v_p(j(W)) < 0$). For rational points $P, Q \in W(\mathbb Q)$, write

$$
\hat h_W(P) = \frac{1}{2} \lim_{n \to \infty} 4^{-n} h_{\mathrm{naive}}([2^n] P),
\qquad
\langle P, Q \rangle_{\mathrm{NT}} = \hat h_W(P + Q) - \hat h_W(P) - \hat h_W(Q)
$$

for the canonical Néron–Tate height and the bilinear Néron–Tate height pairing
($\langle P, P \rangle_{\mathrm{NT}} = 2 \hat h_W(P)$). For any $r \ge 1$ $\mathbb Z$-linearly
independent points $P_1, \dots, P_r \in W(\mathbb Q)$, let

$$
\operatorname{Reg}_{\mathrm{BSD}}(W, P)
  = \det \bigl(\langle P_i, P_j \rangle_{\mathrm{NT}}\bigr)_{1 \le i, j \le r} \in \mathbb R_{> 0}
$$

be the Néron–Tate height Gram determinant (subgroup regulator) of the rank-$r$ free subgroup
$\Lambda = \bigoplus_{i=1}^r \mathbb Z P_i \subseteq W(\mathbb Q)$. When $P_1, \dots, P_r$ form a
$\mathbb Z$-basis of $W(\mathbb Q) / W(\mathbb Q)_{\mathrm{tors}}$, $\operatorname{Reg}_{\mathrm{BSD}}(W, P)$
is the classical Birch–Swinnerton-Dyer regulator $R_{W / \mathbb Q}$ entering the leading-term
formula for $L(W, s)$ at $s = 1$; when $\Lambda$ has finite index $d = [W(\mathbb Q) / W(\mathbb Q)_{\mathrm{tors}} : \Lambda]$
at full rank, $\operatorname{Reg}_{\mathrm{BSD}}(W, P) = d^2 R_{W / \mathbb Q}$; and when
$1 \le r < \operatorname{rank} W(\mathbb Q)$, it is the height regulator of the rank-$r$ subgroup
$\Lambda$.

* [`transcendental_bsdRegulator_of_multiplicativeReduction`](NeronTateRegulatorTranscendence.lean)
  proves that for every elliptic curve $W / \mathbb Q$ with $\|j(W)\|_p > 1$ at some prime $p$,
  every $r \ge 1$, and every $\mathbb Z$-linearly independent family
  $P : \operatorname{Fin} r \to W(\mathbb Q)$, the Néron–Tate height Gram determinant
  $\operatorname{Reg}_{\mathrm{BSD}}(W, P)$ is transcendental over $\mathbb Q$
  (`Transcendental ℚ (bsdRegulator W P)`). In particular, when $\operatorname{rank} W(\mathbb Q) \ge 1$,
  the classical Birch–Swinnerton-Dyer regulator $R_{W / \mathbb Q}$—as well as the regulator of
  every non-trivial free subgroup of $W(\mathbb Q)$—is transcendental over $\mathbb Q$.
* [`transcendental_neronTateHeight_of_multiplicativeReduction`](NeronTateRegulatorTranscendence.lean)
  deduces as the $r = 1$ specialization that for every non-torsion rational point
  $P \in W(\mathbb Q)$ (`¬ IsOfFinAddOrder P`), the canonical Néron–Tate height $\hat h_W(P)$ is
  transcendental over $\mathbb Q$ (`Transcendental ℚ (neronTateHeight W P)`).
* [`bsdHeightMatrix_posDef`](CanonicalHeightFoundations.lean) and
  [`bsdRegulator_pos`](CanonicalHeightFoundations.lean) establish unconditional positive
  definiteness of $\bigl(\langle P_i, P_j \rangle_{\mathrm{NT}}\bigr)_{1 \le i, j \le r}$ and
  strict positivity $\operatorname{Reg}_{\mathrm{BSD}}(W, P) > 0$ for every elliptic curve
  $W / \mathbb Q$ and every $\mathbb Z$-linearly independent family $P$, together with exact
  invariance under every rational Weierstrass change of variables
  ([`neronTateHeight_variableChange`](CanonicalHeightFoundations.lean),
  [`bsdRegulator_variableChange`](CanonicalHeightFoundations.lean)).
* [`curve37a1_neronTateHeight_and_bsdRegulator_transcendental`](NeronTateRegulatorTranscendence.lean)
  verifies joint satisfiability and non-vacuity on Cremona's minimal rank-$1$ non-CM elliptic
  curve `37a1` ($y^2 + y = x^3 - x$, conductor $N = 37$, $j = 110592 / 37$, **non-split**
  multiplicative reduction at $p = 37$ with $\#E(\mathbb F_{37}) = 38$, LMFDB `37.a1`) and its
  Mordell–Weil generator $P = (0, 0) \in E(\mathbb Q)$.

## External problem and comparison with existing results

In his monographs and surveys on Diophantine transcendence, **M. Waldschmidt**
(*Diophantine Approximation on Linear Algebraic Groups: Transcendence Properties of the
Exponential Function in Several Variables*, *Grundlehren der mathematischen Wissenschaften*
**326**, Springer (2000), Conjecture 11.17 & §12; *"Open Diophantine Problems"*, *Moscow Math. J.*
**4**(1) (2004), 245–305; *"Transcendence of periods: the state of the art"*, *Pure Appl. Math. Q.*
**2**(2) (2006), 435–463, §6.3) and **D. Bertrand** (*"Propriétés arithmétiques des fonctions
thêta à plusieurs variables"*, *Springer Lecture Notes in Math.* **1068** (1984), 17–22;
*C. R. Acad. Sci. Paris Sér. I Math.* **296** (1983), 305–308) formulated and studied the
transcendence over $\mathbb Q$ of canonical Néron–Tate heights $\hat h_E(P)$ ($P \notin E_{\mathrm{tors}}$)
and of elliptic regulators $\det(\langle P_i, P_j \rangle_{\mathrm{NT}})$ expressed via elliptic
integrals of the third kind:

* **Closest known archimedean results:** Prior to this work, transcendence of the real archimedean
  Néron–Tate height $\hat h_E(P) \in \mathbb R$ was proved **only** for single non-torsion points
  ($r = 1$) on **complex multiplication (CM)** elliptic curves (Bertrand 1983/1984, *SLNM* **1068**,
  building on M. Laurent, *J. Reine Angew. Math.* **316** (1980), 122–139 & **333** (1982),
  144–161 on linear forms in elliptic integrals of the first, second, and third kind in the CM
  case). Because every CM elliptic curve over a number field has potentially good reduction at all
  finite places ($v_p(j(E)) \ge 0$ for every prime $p$), the class of elliptic curves with
  $\|j(W)\|_p > 1$ is **completely disjoint** from the CM class: for non-CM curves over $\mathbb Q$
  (such as `37a1`), transcendence of $\hat h_W(P)$ was open even for a single point ($r = 1$), and
  for $r \ge 2$ transcendence of the determinant $\det(\langle P_i, P_j \rangle_{\mathrm{NT}})$
  was open across all elliptic curves over $\mathbb Q$.
* **Closest known $p$-adic results:** On the $p$-adic side, D. Bertrand (*Invent. Math.* **40**
  (1977), 171–193; *C. R. Acad. Sci. Paris* **285** (1977)) proved transcendence of the $p$-adic
  canonical height of a non-torsion point on a $p$-adic Tate curve (multiplicative reduction), and
  later $p$-adic BSD / $p$-adic regulator non-vanishing results in rank $1$ were obtained under
  analytic or Iwasawa-theoretic hypotheses ([Venerucci, *Invent. Math.* **203** (2016)](https://arxiv.org/pdf/1407.1913);
  [Disegni](https://arxiv.org/html/1609.02528v1); [Fan and Wan](https://hexagonmath.org/2612.01654v1)).
  None of these $p$-adic results transfer to the real archimedean Néron–Tate height
  $\hat h_W(P) \in \mathbb R$ or to arbitrary-rank real BSD regulators
  $\operatorname{Reg}_{\mathrm{BSD}}(W, P) \in \mathbb R$.

## Architecture and proof outline (11 modules)

1. **$p$-adic Tate curve and Roquette–Tate torsion grid
   ([`PadicTateCurve.lean`](PadicTateCurve.lean),
   [`TateUniformizationAndTorsion.lean`](TateUniformizationAndTorsion.lean)).**
   Constructs the analytic Tate curve $E_q$ ($0 < \|q\|_p < 1$), inverts the $j$-series for
   $\|j(W)\|_p > 1$ to obtain $q_W \in \mathbb Q_p^\times$, and establishes the rank-$2$ torsion
   parametrization $E_q(\mathbb C_p)[\ell] \cong (\mathbb F_\ell)^2$.
2. **Hasse/Faltings/Mazur/Serre-free $\operatorname{SL}_2(\mathbb F_\ell)$ open-image theorem
   ([`MultiplicativeBorelAndSl2.lean`](MultiplicativeBorelAndSl2.lean),
   [`VeluQuotientAndOpenImage.lean`](VeluQuotientAndOpenImage.lean)).**
   Proves [`multiplicative_sl2_and_gl2_open_image`](VeluQuotientAndOpenImage.lean) from scratch:
   combining Kummer ramification of $q_W^{1/\ell}$ with an adelic product-formula lower bound on
   the local $\mu_\ell$-Vélu quotient discriminant forces
   $\rho_{W, \ell}(G_{\mathbb Q}) \supseteq \operatorname{SL}_2(\mathbb F_\ell)$ (and hence
   $\rho_{W, \ell}(G_{\mathbb Q(i)}) \supseteq \operatorname{SL}_2(\mathbb F_\ell)$ via
   $[G_{\mathbb Q}, G_{\mathbb Q}] \le G_{\mathbb Q(i)}$) for all sufficiently large primes $\ell$.
3. **Canonical heights, real-`q` uniformization, Jacobi theta, and third-kind period identity
   ([`CanonicalHeightFoundations.lean`](CanonicalHeightFoundations.lean),
   [`RealTateUniformizationAndHeight.lean`](RealTateUniformizationAndHeight.lean),
   [`ThetaAndThirdKindPeriods.lean`](ThetaAndThirdKindPeriods.lean),
   [`ArchimedeanHeightAndPeriods.lean`](ArchimedeanHeightAndPeriods.lean)).**
   * *Zero-cancellation denominator formula:* Passing via [`shortIntegralChange`](VeluQuotientAndOpenImage.lean)
     to $E : y^2 = x^3 + A x + B$ ($A, B \in \mathbb Z$) and scaling by a common positive integer
     $2 M$ so that all primes $q' \mid 2(4 A^3 + 27 B^2)$ divide the denominator $d(S)$ of every
     doubled generator $S = Q_i$ and pairwise sum $S = Q_i + Q_j$,
     [`shortDen_two_nsmul_eq_of_bad_primes_dvd`](CanonicalHeightFoundations.lean) and the real-`q`
     Jacobi theta uniformization (`τ ∈ ℍ` on $\operatorname{Re} \tau \in \{0, 1/2\}$, $\omega_1 > 0$)
     eliminate all local cancellation.
   * *Explicit paths, branches, and residue loops:* On the punctured universal cover
     $\Omega_S = \mathbb C \setminus \{z \mid z \equiv 0 \text{ or } \pm z_S \pmod{\Lambda}\}$
     (`EllUniformDomain ω₁ τ z_S`), real parity of $S = 2 R$ ensures no pole lies on the real
     interval $[2 z_S, 3 z_S] \subset \mathbb R$, furnishing an explicit straight-line lifted path
     $\delta_p : 2 z_S \to 3 z_S$ (`p_S`), horizontal/vertical fundamental period loops
     $\gamma_1, \gamma_2$ based at $2 S$, a rational factor $r_S > 0$ with real logarithm
     $\log r_S \in \mathbb R$, and an explicit integer residue-winding term $k_S \cdot (2\pi i)$ in
     [`eight_mul_omega1_neronTateHeight_period_identity`](ArchimedeanHeightAndPeriods.lean):
     $$
     8 \omega_1 \hat h_E(S)
       = 2 \omega_1 \int_{p_S} \xi_S
         + 4 \omega_1 \Bigl(\int_{p_S} x\frac{dx}{2y}\Bigr)\Bigl(\int_{p_S} \frac{dx}{2y}\Bigr)
         - 4 \eta_1 \Bigl(\int_{p_S} \frac{dx}{2y}\Bigr)^2
         + 4 \lambda_S \omega_1 \int_{p_S} \frac{dx}{2y}
         + 2 \omega_1 \log r_S
         - k_S \omega_1 (2\pi i).
     $$
4. **Division-cover monodromy, Bashmakov–Sah isolation, $4 \times 4$ Heisenberg period representation,
   and arbitrary-rank regulator transcendence
   ([`EllipticDivisionCoverAndIsolation.lean`](EllipticDivisionCoverAndIsolation.lean),
   [`EllipticCoverKummerAndHeisenberg.lean`](EllipticCoverKummerAndHeisenberg.lean),
   [`NeronTateRegulatorTranscendence.lean`](NeronTateRegulatorTranscendence.lean)).**
   * *Finite étale $[m]$-division cover & Bashmakov–Sah isolation:* Over $K_{\mathrm{gauss}} = \mathbb Q(i)$,
     lifting $-I_2 \in \operatorname{SL}_2(\mathbb F_\ell)$ to $\sigma_1 \in G_{\mathbb Q(i)}$
     with $\sigma_1^{\ell^n}|_{E[\ell^{n+1}]} = -I_2$ and combining Northcott mod-$\ell$ independence
     in $E(\mathbb Q(i)) / \ell E(\mathbb Q(i))$ with compactness constructs single commutators
     $\tau_1 = [g_1, \sigma_1], \tau_0 = [g_0, \sigma_1] \in G_{\mathbb Q(i)}$ fixing
     $E[\ell^{n+1}]$ and all division points of $Q_i$ ($i \ge 1$) for every $n$, while shifting
     $Q_0 / \ell$ in two independent directions $(2, 0)$ and $(0, 2)$.
   * *Unipotent $4 \times 4$ Heisenberg extension:* Using a small circle loop $\gamma_{\mathrm{res}}$
     of residue $+1$ around $z_S$, the depth-$1$ de Rham–Betti comparison matrix on the punctured
     elliptic cover factors through an invertible $4 \times 4$ period block $\Pi_S$, and applying
     `LoopD.DQual.assembled` to the Legendre relation $\omega_1 \eta_2 - \omega_2 \eta_1 = 2\pi i$
     and the two third-kind quasi-period loop identities proves
     ([`GHom_eq_heisenberg4_of_fix_torsion`](EllipticCoverKummerAndHeisenberg.lean)) that every
     $\tau \in G_{\mathbb Q(i)}$ fixing $E[\ell^\infty]$ acts on $\Pi_S$ by the **non-abelian
     $4 \times 4$ unipotent Heisenberg group**
     $$
     \mathcal H_4(u, v, r) =
     \begin{pmatrix}
       1 & 0 & 0 & u \\
       0 & 1 & 0 & v \\
       -2v & 2u & 1 & r \\
       0 & 0 & 0 & 1
     \end{pmatrix} \in \operatorname{GL}_4(\mathbb Z_\ell),
     \qquad
     [\mathcal H_4(u_1, v_1, r_1), \mathcal H_4(u_0, v_0, r_0)]
       = \mathcal H_4\bigl(0, 0, 4(u_1 v_0 - v_1 u_0)\bigr).
     $$
     Consequently $\gamma_{\mathrm{heis}}^m = [\tau_1, \tau_0]^m$ acts trivially on every
     $\mathbb G_m$ logarithmic frame (`exists_gm_log_vertex_trivial_on_double_commutator`) and
     shifts the $(0, 0)$ entry of $(8\omega_1) H_{\mathrm{BSD}}(Q)$ by
     $+16 m \omega_1 (2\pi i) \Delta_0$ ($\Delta_0 \equiv 4 \not\equiv 0 \pmod \ell$), while
     Kummer additivity on $Q_0 + Q_j$ cancels the shift identically on **every** off-diagonal and
     $(i, i)$ ($i \ge 1$) entry! Applying [`det_add_single_zero_zero`](CanonicalHeightFoundations.lean)
     and `LoopD.DQual.assembled` to the homogenized annihilating polynomial over the combined
     `Drive.Vertex.sigma` produces infinitely many roots whenever the cofactor
     $\operatorname{Reg}_{\mathrm{BSD}}(E, Q_{\ge 1}) > 0$ is non-zero, completing the proof.
