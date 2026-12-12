# Linear-Discriminant Uniform `abc`, Sub-Exponential Szpiro, and Polynomial Effective Shafarevich Bounds

Pure-kernel Lean 4 formalization (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) establishing:

1. **Reusable Core Number-Field Infrastructure (`TruthMines/Core/DedekindIdealAndDiscriminantBounds.lean`)**:
   - **Near-Linear Bounded-Norm Dedekind Ideal Count** (`TruthMines.Core.card_nonzero_ideals_absNorm_le_mul_log_pow`): for every algebraic number field $K$ and every $B \ge 1$,
     $$\#\{J \trianglelefteq \mathcal{O}_K : 1 \le N(J) \le B\} \;\le\; B\,(1 + \log B)^{[K:\mathbb{Q}]-1}.$$
   - **Hensel Wild/Tame Different Valuation Bounds & Serre's Dedekind–Hensel Discriminant Bound** (`TruthMines.Core.not_pow_mul_finrank_dvd_differentIdeal_int`, `TruthMines.Core.not_pow_ramification_dvd_differentIdeal_of_tame`, `TruthMines.Core.natAbs_discr_le_of_unramified_outside`): for every extension $L / K$ of algebraic number fields of relative degree $m = [L : K]$ and absolute degree $n_L = [L : \mathbb{Q}]$ that is unramified outside a finite set $S$ of height-one primes of $\mathcal{O}_K$ at all primes $\mathfrak{P} \trianglelefteq \mathcal{O}_L$ with residue characteristic $p > m$,
     $$|\mathrm{discr}(L)| \;\le\; m^{m n_L^2}\, |\mathrm{discr}(K)|^m \Bigl(\prod_{v \in S} N(v)\Bigr)^{m-1}.$$

2. **Degree-Independent $|\mathrm{discr}(F)|^{1+\varepsilon}$ Field-Uniform Sub-Exponential `abc` Theorem (`LinearDiscriminantUniformAbc.lean`)**:
   - Across all bounded-degree algebraic number fields $[F : \mathbb{Q}] \le d_{\max}$ and all $x \in F \setminus \{0, 1\}$, setting $R_0 = \max(\mathrm{logarithmicRadical}(x), 16)$,
     $$[F : \mathbb{Q}]\, h_F(x) \;\le\; |\mathrm{discr}(F)|^{1+\varepsilon}\, \exp\!\left(C(d_{\max}, \varepsilon)\,\frac{R_0 \log \log R_0}{\log R_0}\right),$$
     with **zero** dependence on the class number $h_F$ or unit regulator $R_F$, lowering the exponent on $|\mathrm{discr}(F)|$ from large degree-dependent powers down to $1 + \varepsilon$ for every $\varepsilon > 0$.

3. **Unconditional Sub-Exponential Szpiro, Frey–$j$-Height & Class-Number-Free $\mathcal{O}_K$-Integral Short Weierstrass Model Theorem for Split $2$-Torsion Elliptic Curves (`SubexponentialAndPolynomialSzpiroShafarevich.lean`)**:
   - Operating directly on Mathlib's native `WeierstrassCurve K` (`[W.IsElliptic]`) via its local DVR minimal models `W.minimal (localRingAtPlace v)`, for every $d_{\max} \in \mathbb{N}$ and $\varepsilon > 0$ there exists $C(d_{\max}, \varepsilon) > 0$ such that every elliptic curve $W / K$ ($[K : \mathbb{Q}] \le d_{\max}$) whose $2$-torsion cubic splits over $K$ (`W.twoTorsionPolynomial.toPoly.Splits`) admits an explicit $K$-isomorphic $\mathcal{O}_K$-integral short Weierstrass model $W' = \mathrm{chg} \bullet W$ (`W'.IsShortNF`, `W'.IsIntegral (𝓞 K)`) satisfying
     $$\max\bigl(h_K(W.j),\; \mathrm{ellipticLogMinDiscr}(W),\; h_K(W'.a_4),\; h_K(W'.a_6)\bigr) \;\le\; |\mathrm{discr}(K)|^{1+\varepsilon}\,\exp\!\left(C(d_{\max}, \varepsilon)\,\frac{R_E \log \log R_E}{\log R_E}\right)$$
     where $R_E = \max(\mathrm{ellipticLogRadConductor}(W), 16)$.
   - Over $K = \mathbb{Q}$ ($\mathrm{discr}(\mathbb{Q}) = 1$), this yields an $\varepsilon$-free universal constant $C_0 > 0$ (`frey_split_twoTorsion_rat_subexponential_szpiro_and_model`) and the sub-power bound $\le C_\varepsilon \bigl(\prod_{v \in \mathrm{ellipticBadPlaces}(W)} N(v)\bigr)^\varepsilon$ for every $\varepsilon > 0$ (`frey_split_twoTorsion_rat_subpower_conductor`), lowering the conductor exponent for split-$2$-torsion / Frey–Hellegouarch elliptic curves over $\mathbb{Q}$ from $1/3 + \varepsilon$ (Stewart–Yu 2001; cited as the best known effective bound for Frey curves in Pasten, `arXiv:2609.17390`, Sept 2026, p. 1) down to $o(1)$.

4. **Unconditional Class-Number-Free Polynomial Szpiro & Effective Shafarevich Theorem for General Elliptic Curves Over Bounded-Degree Number Fields (`SubexponentialAndPolynomialSzpiroShafarevich.lean`)**:
   - With **zero** modularity assumption and **zero** $2$-torsion assumption, for every $d_{\max} \in \mathbb{N}$ and $\varepsilon > 0$ there exists an explicit constant $C(d_{\max}, \varepsilon) > 0$ (independent of class number $h_K$, regulator $R_K$, and $|S|$) such that for every number field $K$ ($[K : \mathbb{Q}] \le d_{\max}$), every elliptic curve $W : \mathrm{WeierstrassCurve}\; K$ (`[W.IsElliptic]`), and every finite set of finite places $S$ with $\mathrm{ellipticBadPlaces}(W) \subseteq S$, there exists an explicit $K$-isomorphic $\mathcal{O}_K$-integral short Weierstrass model $W' = \mathrm{chg} \bullet W$ (`W'.IsShortNF`, `W'.IsIntegral (𝓞 K)`) satisfying
     $$\max\bigl(h_K(W.j),\; \mathrm{ellipticLogMinDiscr}(W),\; h_K(W'.a_4),\; h_K(W'.a_6)\bigr) \;\le\; C(d_{\max}, \varepsilon)\, |\mathrm{discr}(K)|^{6+\varepsilon} \Bigl(\prod_{v \in S} N(v)\Bigr)^{5+\varepsilon},$$
     replacing the exponential-in-$|S| \log |S|$, class-number- and regulator-dependent effective Shafarevich height bounds of Fuchs–von Känel–Wüstholz (*Acta Arithmetica* 148, 2011) and von Känel (*J. Théor. Nombres Bordeaux* 26, 2014) with a class-number-free polynomial bound with universal exponents $6 + \varepsilon$ and $5 + \varepsilon$.

## Module Architecture & Claim-to-Lean Parity

| File | Main Definitions & Theorems | Mathematical Role |
| :--- | :--- | :--- |
| [`../Core/DedekindIdealAndDiscriminantBounds.lean`](../Core/DedekindIdealAndDiscriminantBounds.lean) | `TruthMines.Core.card_nonzero_ideals_absNorm_le_mul_log_pow`, `TruthMines.Core.not_pow_mul_finrank_dvd_differentIdeal_int`, `TruthMines.Core.not_pow_ramification_dvd_differentIdeal_of_tame`, `TruthMines.Core.natAbs_discr_le_of_unramified_outside` | Near-linear $B(1 + \log B)^{[K:\mathbb{Q}]-1}$ Dedekind ideal count via Prime-Power Dirichlet hyperbola recursion, Hensel wild/tame different bounds via trace-quotient nondegeneracy, and Serre's Dedekind–Hensel discriminant bound |
| [`LinearDiscriminantUniformAbc.lean`](LinearDiscriminantUniformAbc.lean) | `exists_linear_discriminant_shell_pigeonhole`, `logHeight_pastenPsi_slack_bucketed_le`, `linear_discriminant_uniform_abc_bound`, `linear_discriminant_uniform_abc_posLog_bound`, `linear_discriminant_uniform_abc_eps_subexponential` | All-infinite-place Minkowski slack bucketing + near-linear ideal pigeonhole + sub-power scale absorption yielding $[F : \mathbb{Q}] h_F(x) \le |\mathrm{discr}(F)|^{1+\varepsilon} \exp(C \Psi(R_0))$ |
| [`WeierstrassMinimalDiscriminantAndModel.lean`](WeierstrassMinimalDiscriminantAndModel.lean) | `localRingAtPlace`, `ellipticBadPlaces`, `ellipticLogRadConductor`, `ellipticLogMinDiscr`, `ellipticLogMinDiscr_le_j_add_conductor`, `exists_integral_shortNF_model_height_le`, `split_twoTorsion_crossRatio_exists`, `exists_twoTorsion_splitting_extension` | Local valuation DVR minimal Weierstrass models, universal minimal-discriminant inequality, class-number-free Minkowski $\mathcal{O}_K$-integral short normal form model, and $2$-torsion splitting field unramifiedness outside `ellipticBadPlaces W` for $p > [L : K]$ |
| [`SubexponentialAndPolynomialSzpiroShafarevich.lean`](SubexponentialAndPolynomialSzpiroShafarevich.lean) | `split_twoTorsion_elliptic_subexponential_szpiro_and_model`, `frey_split_twoTorsion_rat_subexponential_szpiro_and_model`, `frey_split_twoTorsion_rat_subpower_conductor`, `general_elliptic_polynomial_szpiro_and_effective_shafarevich` | Sub-exponential Szpiro/Frey-height and $\mathcal{O}_K$-integral model bounds for split-$2$-torsion elliptic curves (improving Stewart–Yu 2001 / Pasten 2026 over $\mathbb{Q}$ to $N_E^{o(1)}$) and unconditional polynomial Szpiro & Effective Shafarevich bounds for general elliptic curves |
| [`Questions.lean`](Questions.lean) | `LinearDiscriminantFieldUniformSubexponentialAbc`, `SplitTwoTorsionSubexponentialSzpiroAndModel`, `FreySplitTwoTorsionRatSubexponentialSzpiro`, `GeneralEllipticPolynomialSzpiroAndEffectiveShafarevich`, `UniformNumberFieldLinearSzpiroConjecture` | `@[open_question]` frontier registration of the four proved theorems alongside the open uniform linear Szpiro–Frey conjecture |

## References

- C. Fuchs, R. von Känel, and G. Wüstholz, *"An effective Shafarevich theorem for elliptic curves"*, *Acta Arithmetica* **148**(2) (2011), 189–203.
- K. Győry and S. Le Fourn, *"Improved bounds for some $S$-unit equations"*, *Acta Arithmetica* **214** (2024), 311–326.
- M. Hindry and J. H. Silverman, *"The canonical height and integral points on elliptic curves"*, *Invent. Math.* **93**(2) (1988), 419–450.
- H. Pasten, *"Improved bounds for Szpiro's conjecture"*, `arXiv:2609.17390v1` (Sept 15, 2026).
- J.-P. Serre, *Quelques applications du théorème de densité de Chebotarev*, *Publ. Math. IHÉS* **54** (1981), 123–201.
- J. H. Silverman, *The Arithmetic of Elliptic Curves* (2nd ed.), GTM **106**, Springer (2009), Chapters VII–VIII.
- C. L. Stewart and K. R. Yu, *"On the $abc$ conjecture, II"*, *Duke Math. J.* **108**(1) (2001), 169–181.
- R. von Känel, *"An effective proof of the hyperelliptic Shafarevich conjecture"*, *J. Théor. Nombres Bordeaux* **26**(2) (2014), 507–530.
