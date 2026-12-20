# Moerman's Conjecture 1.4, Explicit §8 Tamagawa Constants, and Weak Campana Asymptotics on Galois-Twisted Multi-Projective Vector Group Compactifications

Let $E / F$ be a finite Galois extension of number fields with Galois group
$\Gamma = \operatorname{Gal}(E/F)$, and let $R$ be a nonempty finite index set equipped with a left
$\Gamma$-action $\mathrm{rayAct} : \Gamma \to \operatorname{Perm}(R)$ and $\Gamma$-invariant
projective dimensions $\mathbf{n} = (n_i)_{i \in R}$ with $n_i \ge 1$
([`EquivariantVectorCompactification`](Defs.lean)). Over $E$, consider the multi-projective space

$$
X_E = \prod_{i \in R} \mathbb{P}_E^{n_i}
$$

with geometric prime boundary hyperplanes
$D_i = \{X_{i, 0} = 0\} \times \prod_{j \ne i} \mathbb{P}_E^{n_j}$ ($i \in R$), boundary
$D_E = \bigcup_{i \in R} D_i$, and open dense vector group
$G_E = X_E \setminus D_E = \prod_{i \in R} \mathbb{A}_E^{n_i} \cong \mathbb{G}_{a, E}^N$ of total
dimension $N = \sum_{i \in R} n_i \ge 1$ ([`totalVectorDim`](Defs.lean)). Descending along $\Gamma$
yields the smooth projective equivariant vector-group compactification over $F$:

$$
X = \Bigl(\prod_{i \in R} \mathbb{P}_E^{n_i}\Bigr)^\Gamma
\cong \prod_{\theta \in R / \Gamma} \operatorname{Res}_{E_\theta / F} \mathbb{P}_{E_\theta}^{n_\theta}
\qquad \bigl(E_\theta = E^{\operatorname{Stab}_\Gamma(i)},\; i \in \theta\bigr),
$$

with open dense $N$-dimensional $F$-vector group
$G(F) = (X \setminus D)(F) = \bigl(\prod_{i \in R} E^{n_i}\bigr)^\Gamma \cong \prod_{\theta \in R / \Gamma} (E_\theta)^{n_\theta} \cong \mathbb{G}_{a, F}^N(F)$
([`VectorGroupPoint`](Defs.lean)). When a $\Gamma$-orbit $\theta \in R / \Gamma$ has size
$|\theta| = [E_\theta : F] \ge 2$, the corresponding $F$-irreducible boundary divisor
$D_\theta = \bigl(\sum_{i \in \theta} D_i\bigr)^\Gamma$ is **geometrically reducible with nonempty
self-intersections** ($\bigcap_{i \in \theta} D_i \ne \emptyset$ over $E$), so the boundary
$D = X \setminus G$ is **not** a strict normal crossings divisor over $F$.

## Formalization Boundary

* **Formalized directly in Lean 4 (`Defs.lean`, `Main.lean`):**
  The algebraic-combinatorial compactification datum [`EquivariantVectorCompactification`](Defs.lean);
  the $F$-vector space [`VectorGroupPoint`](Defs.lean) of $F$-points of the open orbit $G(F)$ and
  its Weil-restriction dimension theorem $\dim_F G(F) = \sum_{i \in R} n_i$
  ([`finrank_vectorGroupPoint`](Main.lean)); the $\Gamma$-invariant boundary divisor Picard rank
  $\operatorname{rank}\operatorname{Pic}(X) = \#(R / \Gamma)$
  ([`vectorPicardRank_eq_boundaryOrbitCount`](Main.lean)); adjoint-rigid polarizations
  [`IsAdjointRigidPolarization`](Defs.lean) and the Fubini–Study / projective Weil adelic height
  [`vectorAdelicHeight`](Defs.lean); non-archimedean hyperplane intersection multiplicities
  [`boundaryMult`](Defs.lean), quasi-Campana multiplicity sets [`QuasiCampanaVectorSet`](Defs.lean)
  (not required to be monoids), $\mathcal{M}$-point predicates [`IsVectorMPoint`](Defs.lean), and
  counting functions [`vectorMPointCount`](Defs.lean); Moerman's log-Manin exponent
  [`moermanVectorLogExponent`](Defs.lean); and Moerman's explicit §8 6-factor Tamagawa-measure
  leading constant [`moermanVectorLeadingConstant`](Defs.lean).
* **Geometric scheme-model bridge (standard algebraic geometry documented in prose):**
  Because every factor $\mathbb{P}_E^{n_i}$ is projective with canonical $\Gamma$-equivariant very
  ample polarization $\bigotimes_{i \in R} p_i^* \mathcal{O}(1)$, effective Galois descent of $X_E$
  to the smooth projective $F$-scheme $X \cong \prod_{\theta \in R / \Gamma} \operatorname{Res}_{E_\theta / F} \mathbb{P}_{E_\theta}^{n_\theta}$
  holds **unconditionally** for every [`EquivariantVectorCompactification`](Defs.lean) datum (with
  no quasi-projectivity obstruction). Likewise, for any finite set of places $S \subseteq \Omega_F$
  containing [`vectorBadPlaces`](Defs.lean) $F\ E = \Omega_F^\infty \cup \Omega_{\mathrm{ram}}(E/F)$,
  $\mathcal{X} = \prod_{\theta \in R / \Gamma} \operatorname{Res}_{\mathcal{O}_{E_\theta, S} / \mathcal{O}_{F, S}} \mathbb{P}_{\mathcal{O}_{E_\theta, S}}^{n_\theta}$
  is a canonical smooth projective $\mathcal{O}_{F, S}$-scheme model of $X$. At every finite place
  $z$ of $E$ above $v \notin S$, clearing denominators of an affine point
  $[1 : x_{i, 0} : \dots : x_{i, n_i - 1}] \in \mathbb{P}^{n_i}(E)$ by a $z$-adic uniformizer
  $\pi_z^{k_i}$ with $k_i = \max\bigl(0, \max_j (-\operatorname{ord}_z(x_{i, j}))\bigr)$ produces
  coprime homogeneous $\mathcal{O}_{E, z}$-coordinates
  $[\pi_z^{k_i} : \pi_z^{k_i} x_{i, 0} : \dots : \pi_z^{k_i} x_{i, n_i - 1}] \in \mathbb{P}^{n_i}(\mathcal{O}_{E, z})$
  whose scheme-theoretic intersection multiplicity along $\mathcal{D}_i = \{X_{i, 0} = 0\}$ equals
  $\operatorname{ord}_z(\pi_z^{k_i}) = k_i =$ [`boundaryMult`](Defs.lean) $V\ z\ x\ i$ identically
  (without excluding any additional model-dependent exceptional primes).

## Heights, Quasi-Campana Pairs, and Moerman's §8 Tamagawa Leading Constant

Given $\Gamma$-invariant orbifold weights $\mathbf{m} : R \to \mathbb{N}_{\ge 1}$, let
$D_{\mathbf{m}} = \sum_{i \in R} (1 - 1 / m_i) D_i$ be the Campana boundary $\mathbb{Q}$-divisor on
$X_E$, so that $-K_X - D_{\mathbf{m}} = \sum_{i \in R} (n_i + 1 / m_i) D_i$
([`logAnticanonicalWeights`](Defs.lean)). A $\Gamma$-invariant positive polarization
$L_{\boldsymbol{\lambda}} = \sum_{i \in R} \lambda_i D_i$ ($\lambda_i > 0$) is **adjoint-rigid**
with Fujita invariant $a > 0$ ([`IsAdjointRigidPolarization`](Defs.lean), matching Moerman,
`arXiv:2512.07654v3`, Definition 4.44 & Proposition 6.7, and Pieropan–Smeets–Tanimoto–Várilly-Alvarado,
*Proc. London Math. Soc.* **123** (2021), §3.1 & §8.1) when

$$
a \cdot \lambda_i = n_i + \frac{1}{m_i} \qquad (\forall i \in R).
$$

We equip $\mathcal{O}_{\mathbb{P}^{n_i}}(1) = \mathcal{O}(D_i)$ with the unitary Fubini–Study metric
at archimedean places and the projective Weil metric at non-archimedean places
([`factorLocalLogHeight`](Defs.lean), following Chambert-Loir–Tschinkel, *Invent. Math.* **148**
(2002), §2.2 and Pieropan–Smeets–Tanimoto–Várilly-Alvarado §5.1 & Interlude I), defining the
$F$-relative adelic height $H_{\boldsymbol{\lambda}} : G(F) \to \mathbb{R}_{>0}$
([`vectorAdelicHeight`](Defs.lean)):

$$
H_{\boldsymbol{\lambda}}(x) = \exp\!\left(
  \frac{1}{[E : F]} \sum_{i \in R} \lambda_i \left[
    \sum_{z \in \Omega_E^\infty} \frac{\deg z}{2} \log\!\Bigl(1 + \sum_{j=1}^{n_i} |x_{i, j}|_z^2\Bigr)
    + \sum_{z \in \Omega_E^{<\infty}} (\deg z) \log \max\bigl(1, \max_{1 \le j \le n_i} \|x_{i, j}\|_z^{\mathrm{step}}\bigr)
  \right]
\right),
$$

where in `TruthMines.Core.NumberTheory.Arith` a finite place $z : \mathrm{FinPlace}\ E$ satisfies
`(z.abv y) ^ z.deg = (Ideal.absNorm z.asIdeal) ^ (-ord_z(y))`, so
$(\deg z) \log \max(1, \max_j z.\mathrm{abv}(x_{i, j})) = \mathrm{boundaryMult}(V, z, x, i) \cdot \log N(\mathfrak{p}_z)$.

For any quasi-Campana multiplicity set $M_{\mathrm{mult}} \subseteq \mathbb{N}^R$
([`QuasiCampanaVectorSet`](Defs.lean): $0 \in M_{\mathrm{mult}}$, $\Gamma$-invariant,
$m_i e_i \in M_{\mathrm{mult}}$ for all $i \in R$, and $\sum_{i \in R} k_i / m_i \ge 1$ for all
$k \in M_{\mathrm{mult}} \setminus \{0\}$), let
$W_1 = \{w \in M_{\mathrm{mult}} : \sum_{i \in R} w_i / m_i = 1\}$
([`IsCriticalWeightOneVec`](Defs.lean), orbit type [`CriticalWeightOneOrbit`](Defs.lean)) and let
$\mathcal{I}_{\mathcal{M}} = \{w \in W_1 : \forall i \in R,\; w \ne m_i e_i\}$
([`IsCriticalMultiRayVec`](Defs.lean)). Because $n_i \ge 1$ for every $i \in R$, every subset
$J \subseteq R$ cuts out a nonempty smooth irreducible boundary stratum $\bigcap_{i \in J} D_i$ in
$X_E$. Hence Moerman's predicted logarithmic exponent ([`moermanVectorLogExponent`](Defs.lean),
matching `arXiv:2512.07654v3`, Conjecture 1.4 & Proposition 6.10) is

$$
b\bigl(F, (X, \mathcal{M}), L_{\boldsymbol{\lambda}}\bigr)
= \operatorname{rank}\operatorname{Pic}(X) + \#(\mathcal{I}_{\mathcal{M}} / \Gamma)
= \#(R / \Gamma) + \#(\mathcal{I}_{\mathcal{M}} / \Gamma)
= \#(W_1 / \Gamma),
$$

and—since $\pi_1^{\text{ét}}(\mathbb{A}_{\overline{F}}^N) = \{1\}$,
$\mathcal{O}(\mathbb{A}_{\overline{F}}^N)^\times = \overline{F}^\times$, and
$\operatorname{Br}_1(\mathbb{A}_F^N) / \operatorname{Br} F = \{0\}$—Moerman's §8 conjectural
leading constant ([`moermanVectorLeadingConstant`](Defs.lean), matching `arXiv:2512.07654v3`,
Definitions 8.2–8.5, eq. (8.3) and Pieropan–Smeets–Tanimoto–Várilly-Alvarado Lemma 9.3) takes the
explicit closed Euler-product form

$$
c\bigl(F, S, (\mathcal{X}, \mathcal{M}), \mathcal{L}_{\boldsymbol{\lambda}}\bigr)
= \frac{\alpha\bigl((X, \mathcal{M}), L_{\boldsymbol{\lambda}}\bigr)\,\tau\bigl(F, S, (\mathcal{X}, \mathcal{M}), \mathcal{L}_{\boldsymbol{\lambda}}\bigr)}{a\,(b - 1)!},
$$

where:
1. $\alpha\bigl((X, \mathcal{M}), L_{\boldsymbol{\lambda}}\bigr) = \prod_{\mathcal{O} \in W_1 / \Gamma} \bigl(\sum_{i \in R} \lambda_i w_{\mathcal{O}, i}\bigr)^{-1}$ ([`moermanAlphaConstant`](Defs.lean));
2. $L_*\bigl(\operatorname{Pic}(X_{\overline{F}}, \mathcal{M}^\circ), 1\bigr) = \prod_{\mathcal{O} \in W_1 / \Gamma} \operatorname{Res}_{s = 1} \zeta_{F_{\mathcal{O}}}(s)$ ([`moermanPicardLStar`](Defs.lean), with $F_{\mathcal{O}} = E^{\operatorname{Stab}_\Gamma(w_{\mathcal{O}})} =$ [`vecOrbitField`](Defs.lean));
3. Tamagawa discriminant factor $\prod_{\theta \in R / \Gamma} |\Delta_{E_\theta}|^{-n_\theta / 2}$ ([`tamagawaDiscrFactor`](Defs.lean));
4. Archimedean Fubini–Study Euler–Beta product ([`archTamagawaFactor`](Defs.lean)):
   $$\prod_{\theta \in R / \Gamma} \prod_{u \in \Omega_{E_\theta}^\infty} 2^{(\deg u - 1) n_\theta}\, \pi^{(\deg u) n_\theta / 2}\, \frac{\Gamma\!\bigl(\frac{\deg u}{2 m_\theta}\bigr)}{\Gamma\!\bigl(\frac{\deg u}{2}(n_\theta + \frac{1}{m_\theta})\bigr)};$$
5. Regularized non-archimedean Euler product $\prod_{v \in \Omega_F^{<\infty}} \sigma_v$ of [`finTamagawaLocalFactor`](Defs.lean) $= \lambda_v^{-1} \cdot I_v$, with inverse local Artin factor $\lambda_v^{-1} = \prod_{\mathcal{O} \in W_1 / \Gamma} \prod_{u \mid v \text{ in } F_{\mathcal{O}}} (1 - q_u^{-1})$ ([`invLocalPicardLFactor`](Defs.lean)) and local $\mathcal{M}$-point height integral $I_v =$ [`finLocalHeightIntegral`](Defs.lean).

## Main Theorems (`Main.lean`)

* [`vector_group_quasi_campana_manin_power_saving`](Main.lean) (and its leading-term ratio corollary
  [`vector_group_quasi_campana_manin_asymptotic`](Main.lean)): across **all** Galois extensions
  $E / F$ of number fields, **all** multi-projective equivariant vector-group compactifications
  $X = \bigl(\prod_{i \in R} \mathbb{P}_E^{n_i}\bigr)^\Gamma \supset G \cong \mathbb{G}_{a, F}^N$
  ($n_i \ge 1$), **all** $\Gamma$-invariant orbifold weights $m_i \ge 1$, **all** adjoint-rigid
  polarizations $L_{\boldsymbol{\lambda}}$ ($a \lambda_i = n_i + 1 / m_i$) equipped with the
  Fubini–Study / projective Weil adelic height $H_{\boldsymbol{\lambda}}$, **all** quasi-Campana
  multiplicity sets $M_{\mathrm{mult}} \subseteq \mathbb{N}^R$ (not required to be monoids), and
  **all** finite sets of places $S \supseteq \Omega_F^\infty \cup \Omega_{\mathrm{ram}}(E/F)$,
  establishes **Moerman's Conjecture 1.4 (`arXiv:2512.07654v3`)—including the exact §8
  Tamagawa-measure leading constant—strengthened to a full log-polynomial main term and existential
  power-saving error** (leaving non-adjoint-rigid big and nef polarizations on Picard-rank-$\ge 2$
  varieties, non-multi-projective equivariant blow-ups of vector groups, and non-canonical smooth
  adelic metrics outside scope):
  1. $\dim_F G(F) = \sum_{i \in R} n_i$ ([`finrank_vectorGroupPoint`](Main.lean)),
     $\operatorname{rank}\operatorname{Pic}(X) = \#(R / \Gamma)$
     ([`vectorPicardRank_eq_boundaryOrbitCount`](Main.lean)), and $H_{\boldsymbol{\lambda}}$
     satisfies Northcott finiteness on $G(F)$;
  2. Moerman's §8 Tamagawa leading constant
     $c = c\bigl(F, S, (\mathcal{X}, \mathcal{M}), \mathcal{L}_{\boldsymbol{\lambda}}\bigr)$
     ([`moermanVectorLeadingConstant`](Defs.lean)) is strictly positive ($c > 0$);
  3. There exist a real polynomial $P \in \mathbb{R}[X]$ of exact degree $b - 1$
     (`P.natDegree = moermanVectorLogExponent V m M_mult - 1`) whose leading coefficient equals
     Moerman's §8 Tamagawa constant verbatim (`P.leadingCoeff = moermanVectorLeadingConstant ...`),
     and existential constants $\delta > 0$, $C > 0$, such that for all $B \ge 2$,
     $$\Bigl|N\bigl((\mathcal{X}, \mathcal{M})(\mathcal{O}_{F, S}) \cap G(F), H_{\boldsymbol{\lambda}}, B\bigr) - B^a P(\log B)\Bigr| \le C B^{a - \delta},$$
     and hence $N(B) \sim c\, B^a (\log B)^{b - 1}$ as $B \to \infty$
     ([`vector_group_quasi_campana_manin_asymptotic`](Main.lean)).
* **Three Classical Specializations Matching Moerman's Theorem 1.7 and §8 Tamagawa Constant:**
  * **Ordinary Campana points** ([`campanaVectorSet`](Defs.lean),
    [`vector_group_campana_manin_power_saving`](Main.lean)): proves
    `moermanVectorLogExponent = vectorPicardRank + singleOrbitCriticalOrbitCount`
    ($b = \operatorname{rank}\operatorname{Pic}(X) + \#(\mathcal{B}' / \Gamma)$) and the
    $B^a P(\log B) + O(B^{a - \delta})$ asymptotic with exact leading coefficient
    [`moermanVectorLeadingConstant`](Defs.lean), removing the strict-normal-crossings-over-$F$
    hypothesis of Pieropan–Smeets–Tanimoto–Várilly-Alvarado (*Proc. London Math. Soc.* **123**
    (2021)) on multi-projective vector-group compactifications.
  * **Ordinary Darmon points / non-split vector-group root stacks $(X, \sqrt[\mathbf{m}]{D})$**
    ([`darmonVectorSet`](Defs.lean), [`vector_group_darmon_manin_power_saving`](Main.lean)): proves
    the same jumped exponent $b = \operatorname{rank}\operatorname{Pic}(X) + \#(\mathcal{B}' / \Gamma)$
    and exact §8 Tamagawa leading constant without requiring $D$ to be strict normal crossings over
    $F$ (extending Ito, `arXiv:2505.02204`, on multi-projective compactifications).
  * **Weak Campana points** ([`weakCampanaVectorSet`](Defs.lean),
    [`vector_group_weak_campana_manin_power_saving`](Main.lean)): proves
    `moermanVectorLogExponent = vectorPicardRank + allCriticalOrbitCount`
    ($b = \operatorname{rank}\operatorname{Pic}(X) + \#(\mathcal{B} / \Gamma)$) and the
    $B^a P(\log B) + O(B^{a - \delta})$ asymptotic with exact §8 Tamagawa leading constant,
    **resolving the weak Campana open problem of Pieropan–Smeets–Tanimoto–Várilly-Alvarado**
    (*Proc. London Math. Soc.* **123** (2021), §1.1, p. 3 & §3.2.1, p. 11) across all Galois-twisted
    multi-projective vector-group compactifications (including split products such as
    $(\mathbb{P}_F^1)^r$ with $r \ge 2$). Here [`weakCampanaVectorSet`](Defs.lean) follows PSTVA
    Definition 3.3(i) and Shute–Streeter Definition 2.9(i), leaving zero-coefficient $m_i = 1$
    divisors unconstrained so that $e_i \in M_{\mathrm{mult}}$ satisfies Moerman's Definition
    6.1(2), and coinciding verbatim with Moerman's literal Definition 3.24 whenever $m_i \ge 2$ for
    all $i \in R$ (while leaving `allCriticalOrbitCount` unchanged unconditionally).
* **Satisfiability / Non-Vacuity Witness**
  ([`nonsplit_multiprojective_vector_jump_witness`](Main.lean)): constructs the explicit non-split
  $3$-dimensional equivariant compactification
  $X = \operatorname{Res}_{\mathbb{Q}(\zeta_3)/\mathbb{Q}} \mathbb{P}_{\mathbb{Q}(\zeta_3)}^1 \times \mathbb{P}_{\mathbb{Q}}^1 \supset G \cong \mathbb{G}_{a, \mathbb{Q}}^3$
  with uniform Campana weights $\mathbf{m} = (2, 2, 2)$, log-anticanonical polarization
  $\boldsymbol{\lambda} = (3/2, 3/2, 3/2)$ ($a = 1$), and finite exceptional-place set
  $S =$ [`vectorBadPlaces`](Defs.lean) $\mathbb{Q}\;\mathbb{Q}(\zeta_3)$ (proved finite in
  [`finite_vectorBadPlaces`](VectorGroupAdeles.lean)), formally verifying (`0 sorry`) all
  main-theorem hypotheses—including `S.Finite`, `vectorBadPlaces ℚ E ≤ S`, and
  [`QuasiCampanaVectorSet`](Defs.lean) instances for all three multiplicity regimes—together with
  the exact three-way exponent separation:
  $$2 = \operatorname{rank}\operatorname{Pic}(X) < b_{\mathrm{Campana}} = b_{\mathrm{Darmon}} = 3 < b_{\mathrm{weak}} = 4.$$

## Comparison with Existing Results

* **Pieropan, Smeets, Tanimoto, and Várilly-Alvarado (2021) — weak Campana open problem and
  non-SNC Galois-twisted boundaries:**
  [Marta Pieropan, Arne Smeets, Sho Tanimoto, and Anthony Várilly-Alvarado, *Proc. London Math. Soc. (3)* **123** (2021), 57–101 (`arXiv:1908.10263`, Theorem 1.2)](https://doi.org/10.1112/plms.12391)
  proved klt **ordinary Campana** asymptotics on smooth projective equivariant compactifications of
  $\mathbb{G}_{a, F}^N$ assuming the boundary $D$ is a **strict normal crossings divisor over $F$**
  (so $\mathcal{B}' = \emptyset$ and $b = \operatorname{rank}\operatorname{Pic}(X)$ for
  $L = -(K_X + D_\varepsilon)$). In §1.1 (pp. 2–3) and §3.2.1 (pp. 11–13, Proposition 3.6), they
  compared ordinary and **weak Campana points** on $\mathbb{P}_{\mathbb{Q}}^2$ equipped with its
  three coordinate lines of weight $2$—proving the upper bound $\ll T^{3/2}$ for ordinary Campana
  $\mathbb{Z}$-points and the strictly larger lower bound $\gg T^{3/2} \log T$ for weak Campana
  $\mathbb{Z}$-points—and noted (p. 13) that no asymptotic formula had been established for weak
  Campana points in any example where ordinary and weak Campana points do not coincide. On
  Galois-twisted multi-projective vector-group compactifications,
  [`vector_group_weak_campana_manin_power_saving`](Main.lean) and
  [`vector_group_campana_manin_power_saving`](Main.lean) establish exact power-saving asymptotics and
  Tamagawa constants in both regimes (for example, on split $(\mathbb{P}_F^1)^r$ with $r \ge 2$ and
  weights $m_i = 2$, our theorem gives $b_{\mathrm{weak}} = r + \binom{r}{2} > r = b_{\mathrm{Campana}}$,
  such as $3 > 2$ when $r = 2$, and $2 < 3 < 4$ on the non-split witness above).
* **Ito (2025) — beyond SNC ordinary Darmon points and pure-Darmon divisibility:**
  [Haruki Ito, `arXiv:2505.02204` (Theorem 1.1 & Definitions 3.4–3.5)](https://arxiv.org/abs/2505.02204)
  established asymptotics for **ordinary Darmon points** (imposing Darmon divisibility
  $n_v(\mathcal{D}_\alpha, P) \in m_\alpha \mathbb{Z}$ on every boundary component $\alpha \in A$)
  on smooth projective equivariant vector-group compactifications whose boundary is a **strict
  normal crossings divisor over $F$** (again having $\mathcal{B}' = \emptyset$). In the present
  package, [`vector_group_darmon_manin_power_saving`](Main.lean) extends pure Darmon asymptotics to
  non-split Galois-twisted multi-projective compactifications where $\mathcal{B}' \ne \emptyset$
  produces the logarithmic exponent jump, while the general theorem
  [`vector_group_quasi_campana_manin_power_saving`](Main.lean) applies uniformly across arbitrary
  quasi-Campana multiplicity sets $M_{\mathrm{mult}} \subseteq \mathbb{N}^R$ (including hybrid
  Campana–Darmon regimes not covered by Ito's pure-Darmon framework).
* **Moerman (`arXiv:2512.16746`, `arXiv:2512.07654v3`) and `TruthMines.AnisotropicToricMPoints` —
  non-split Galois twists, general number fields, Fubini–Study metrics, and coordinate-zero strata:**
  As an abstract projective variety, $X = \prod_{\theta \in R / \Gamma} \operatorname{Res}_{E_\theta / F} \mathbb{P}_{E_\theta}^{n_\theta}$
  also admits a toric structure under the algebraic torus
  $T = \prod_{\theta \in R / \Gamma} \operatorname{Res}_{E_\theta / F} \mathbb{G}_{m, E_\theta}^{n_\theta}$
  (which is **non-split** over $F$ whenever $E_\theta \ne F$). In
  [Boaz Moerman, *$\mathcal{M}$-points of bounded height on toric varieties*, `arXiv:2512.16746v2` (Theorem 1.1 & §3.1)](https://arxiv.org/abs/2512.16746),
  Moerman proved power-saving log-polynomial asymptotics and an explicit adjoint-rigid constant for
  **split** toric pairs **over $F = \mathbb{Q}$** equipped with the **polyhedral ($\ell^\infty$)
  toric height**, counting points in the **open multiplicative torus $T(\mathbb{Q}) = (\mathbb{Q}^\times)^N$**
  (which excludes all coordinate-zero hyperplanes $\{x_{i, j} = 0\}$ for $1 \le j \le n_i$), and
  subsequently formulated the general Conjecture 1.4 and §8 Tamagawa constant in
  [`arXiv:2512.07654v3` (Feb 2026)](https://arxiv.org/abs/2512.07654); meanwhile
  [`AnisotropicToricMPoints`](../AnisotropicToricMPoints/README.md) treated $K$-anisotropic toric
  compactifications ($T$ having no $K$-rational characters) with existential $c > 0$.
  By contrast, the present formalization works over **arbitrary number fields $F$** and **non-split
  Galois-twisted products** (where $T$ is neither split nor anisotropic when $E_\theta \ne F$, and
  where $\mathcal{B}' \ne \emptyset$ produces ordinary Campana/Darmon exponent jumps absent in the
  split case), uses the smooth **Fubini–Study ($\ell^2$) archimedean metric** of
  Chambert-Loir–Tschinkel and PSTVA, and counts over the **full open additive orbit
  $G(F) \cong \mathbb{A}_F^N(F)$** via additive Poisson summation on $\mathbb{A}_F^N / F^N$. Even in
  the overlapping split $F = \mathbb{Q}$ special case:
  1. Switching from the polyhedral $\ell^\infty$ archimedean metric to the smooth Fubini–Study
     $\ell^2$ metric replaces the polyhedral archimedean volume by the Euler–Beta factor
     [`archTamagawaFactor`](Defs.lean), altering **both** the leading constant $c$ and lower
     coefficients of $P(\log B)$; and
  2. Decomposing the interior coordinate-zero complement $G(\mathbb{Q}) \setminus T(\mathbb{Q})$
     into coordinate-zero strata restricts a nonempty subset $\emptyset \ne I_0 \subseteq R$ of
     factors to proper coordinate subspaces ($\{0\} \subset \mathbb{A}^1$ when $n_i = 1$, or a
     proper coordinate subspace of $\mathbb{A}^{n_i}$ of restricted factor abscissa
     $\le \frac{n_i - 1 + 1 / m_i}{\lambda_i} = a - \frac{1}{\lambda_i} < a$ when $n_i \ge 2$) while
     the remaining factors $i \in R \setminus I_0$ vary freely with abscissa $a$. Whenever
     $I_0 \subsetneq R$ (which occurs on every multi-factor product $|R| \ge 2$, even when
     $n_i \ge 2$—for instance, fixing $[1 : 0 : 1]$ on one factor of
     $\mathbb{P}_{\mathbb{Q}}^2 \times \mathbb{P}_{\mathbb{Q}}^2$ with $m = (1, 1)$,
     $\lambda = (3, 3)$, $a = 1$ while varying the second factor freely already contributes order
     $B$ points), the unrestricted factors $R \setminus I_0$ still produce abscissa $a$ with
     strictly smaller pole order $1 \le b' \le b - 1$, shifting **lower-degree coefficients** of
     $B^a P(\log B)$ while leaving the leading term $c\, B^a (\log B)^{b - 1}$ invariant; only
     strata that restrict **every** factor ($I_0 = R$, including the single-factor case $|R| = 1$
     with $n_1 \ge 2$) have overall growth abscissa strictly below $a$ and enter the
     $O(B^{a - \delta})$ error term.

## Proof Architecture

1. **Additive Adelic Quotient, Weil-Restriction Self-Dual Haar Normalization, and Additive Poisson
   Summation ([`VectorGroupAdeles.lean`](VectorGroupAdeles.lean)):**
   Identifies $G(\mathbb{A}_F) / G(F) \cong \prod_{\theta \in R / \Gamma} (\mathbb{A}_{E_\theta} / E_\theta)^{n_\theta}$,
   proves fundamental-domain covolume $1$ ([`adele_dx_real_fundamentalDomain_eq_one`](VectorGroupAdeles.lean)),
   Northcott finiteness ([`finite_vectorAdelicHeight_le`](VectorGroupAdeles.lean)), and the self-dual
   discriminant volume identity
   $\prod_{u \in \Omega_{E_\theta}^{<\infty}} dx(\mathcal{O}_{E_\theta, u}) = |\Delta_{E_\theta}|^{-1/2}$
   ([`prod_finPlace_dx_subring`](VectorGroupAdeles.lean)), shows that all Fourier integrals vanish
   outside the bounded-denominator dual different lattice
   [`DualVectorLattice`](VectorGroupAdeles.lean)
   ([`globalVectorFourier_eq_zero_of_notMem_dualVectorLattice`](VectorGroupAdeles.lean)), and
   establishes global additive Poisson summation ([`vector_group_poisson_zeta`](VectorGroupAdeles.lean)).
2. **Archimedean Fubini–Study Fourier Transform, Closed Euler–Beta Evaluation at $\xi = 0$, and
   Rapid Laplacian Decay for $\xi \ne 0$ ([`ArchimedeanFubiniStudy.lean`](ArchimedeanFubiniStudy.lean)):**
   Evaluates $\widehat{H}_{\infty}(a, 0) =$ [`archTamagawaFactor`](Defs.lean)
   ([`archFourierFactor_at_a_zero`](ArchimedeanFubiniStudy.lean)) via polar/Gaussian Euler–Beta
   integration on $\mathbb{R}^{n_\theta}$ and $\mathbb{C}^{n_\theta}$, and integrates by parts on
   the smooth radially symmetric Fubini–Study kernel
   $(1 + \|y\|_u^2)^{-s (\deg u) \lambda_\theta / 2}$
   ([`exists_archFourierFactor_vertical_decay`](ArchimedeanFubiniStudy.lean)) to obtain arbitrary
   polynomial decay in $(1 + \|\iota_\infty(\xi)\|)^{-K}$ across all nonzero dual-lattice
   frequencies, together with lattice power summability
   ([`exists_summable_dualVectorLattice_archVectorNorm_pow`](ArchimedeanFubiniStudy.lean)).
3. **Character-Conductor $p$-Adic Shell Evaluation, Mackey Dedekind-Zeta Regularization, and Uniform
   Frequency-Sum Control ([`UnramifiedVectorEuler.lean`](UnramifiedVectorEuler.lean)):**
   Evaluates the $n_\theta$-dimensional local $p$-adic shell character integral explicitly in terms
   of the local trace-character conductor `(Place.fin u).dualBall`
   ([`integral_finPoleShell_psi`](UnramifiedVectorEuler.lean)). Outside a finite static bad-place set
   covering $S$ and the finitely many primes dividing the absolute differents
   (`Place.eventually_dualBall`), together with a product-formula-bounded dynamic bad-place set of
   cardinality $\ll \log(1 + \|\iota_\infty(\xi)\|)$ for each $\xi \in \mathrm{DualVectorLattice}(V)$,
   the shell integral on $\eta \subseteq \theta \notin J(\xi)$
   ($J(\xi) = \{\theta \in R / \Gamma : \xi_\theta = 0\}$) equals $1$ ($k_\eta = 0$), $-1$
   ($k_\eta = 1$, losing $q_{u_\eta}^{n_\theta} \ge q_v$), and $0$ ($k_\eta \ge 2$)
   ([`normShellFourier_of_dualBall_unit`](UnramifiedVectorEuler.lean)). Consequently, factoring out
   the partial shifted Dedekind-zeta product over $W_1(J(\xi)) / \Gamma$ produces an analytic
   regularized Euler product on a half-plane strictly left of $\operatorname{Re}(s) = a$ with strict
   pole-order drop $< b$ for all $\xi \ne 0$ and exact order-$b$ critical value
   $\alpha \cdot \tau > 0$ at $\xi = 0$, $s = a$
   ([`vector_group_m_point_zeta_meromorphic_regularization`](UnramifiedVectorEuler.lean)).
4. **Higher-Order Perron Smoothing, Exact Leading-Constant Preservation, and Rescaled Adaptive
   Difference Unsmoothing ([`VectorPerronTauberian.lean`](VectorPerronTauberian.lean)):**
   Applies a $(d_{\mathrm{growth}} + 2)$-fold smoothed Perron contour shift across the order-$b$
   pole in normalized coordinate $u = s / a$ ($H_1(x) = H_{\boldsymbol{\lambda}}(x)^a$), preserves
   the exact leading coefficient through $(d_{\mathrm{growth}} + 2)$ adaptive first-difference
   unsmoothing steps, and rescales $X = B^a$ ($\log X = a \log B$) back to arbitrary $B \ge 2$ to
   establish $B^a P(\log B) + O(B^{a - \delta})$ with $\operatorname{lc}(P) =$
   [`moermanVectorLeadingConstant`](Defs.lean)
   ([`vector_group_m_point_tauberian_exact_constant`](VectorPerronTauberian.lean)).
