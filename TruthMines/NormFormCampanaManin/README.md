# Exact Log-Manin Asymptotics for Weak Campana Points and Powerful Values of Galois Norm Forms

Let $E / K$ be a Galois extension of number fields of degree $d = [E : K] \ge 2$ with Galois group
$G = \operatorname{Gal}(E/K)$, let $\omega = (\omega_i)_{i \in \iota}$ be a $K$-basis of $E$ with
associated norm form

$$
N_\omega(x) = N_{E/K}\!\left(\sum_{i \in \iota} x_i \omega_i\right),
$$

and let $m \ge 2$ be an integer Campana weight. Write
$\Delta_m^\omega = \left(1 - \frac{1}{m}\right) Z(N_\omega)$ for the Campana boundary
$\mathbb Q$-divisor on $\mathbb P_K^{d-1}$ and $H_\omega$ ([`projToricHeight`](NormTorusHeight.lean))
for Streeter's adelically metrized Batyrev–Tschinkel anticanonical toric height on
$\mathbb P^{d-1}(K) \cong T(K) = E^\times / K^\times$ (Streeter, *Math. Z.* **301** (2022),
Definitions 2.13, 3.2, and 4.5 and Proposition 3.4). For any finite set of places $S$ of $K$
containing the archimedean places and the finite bad basis places
([`badBasisPlaces`](NormTorusHeight.lean) $\omega \subseteq S$), let
$N((\mathbb P_K^{d-1}, \Delta_m^\omega), H_\omega, B, S)$ ([`weakCampanaCount`](NormTorusHeight.lean))
count weak Campana $\mathcal O_{K, S}$-points of height at most $B$.

Define the Galois-orbit log-Manin exponent ([`orbitExponent`](OrbitExponent.lean))

$$
b(G, m) = \#\Bigl(\Bigl\{w : G \to \mathbb N \;\Big|\; \min_{g \in G} w(g) = 0,\; \sum_{g \in G} w(g) = m\Bigr\} \Big/ G\Bigr),
$$

where $G$ acts on the left by $(y \cdot w)(g) = w(g y)$.

* [`weak_campana_log_manin_power_saving`](Main.lean) and
  [`weak_campana_log_manin_asymptotic`](Main.lean) prove unconditionally for **every** Galois
  extension $E / K$ of degree $d \ge 2$ and **every** weight $m \ge 2$ that there exist a real
  polynomial $P \in \mathbb R[X]$ of exact degree $b(G, m) - 1$ with strictly positive leading
  coefficient $c = \operatorname{lc}(P) > 0$, and constants $\delta > 0$, $C > 0$, such that for
  all $B \ge 2$,

  $$
  \Bigl|N\bigl((\mathbb P_K^{d-1}, \Delta_m^\omega), H_\omega, B, S\bigr) - B^{1/m} P(\log B)\Bigr|
  \le C B^{1/m - \delta},
  $$

  and in particular

  $$
  N\bigl((\mathbb P_K^{d-1}, \Delta_m^\omega), H_\omega, B, S\bigr)
  \sim c\, B^{1/m} (\log B)^{b(\operatorname{Gal}(E/K), m) - 1} \qquad (B \to \infty)
  $$

  with **empty excluded thin set** ($Z = \emptyset$). Both the strictly positive leading constant
  $c > 0$ and the power-saving exponent $\delta > 0$ are quantified existentially (neither an
  explicit numerical value for $\delta$ nor an identification of $c$ with Peyre and Moerman's
  conjectural Tamagawa-measure constant is asserted).
* When $K = \mathbb Q$ and $\omega_{\mathbb Z}$ is a $\mathbb Z$-basis of the ring of integers
  $\mathcal O_E$, [`badBasisPlaces_ratBasisOfIntBasis`](NormTorusHeight.lean) shows that
  `badBasisPlaces` equals the single archimedean place $S_\infty = \{\infty\}$, and
  [`isWeakCampanaPoint_primToProj_iff`](NormTorusHeight.lean) together with
  [`primPowerfulNormCount_eq_two_mul_weakCampanaCount`](NormTorusHeight.lean) identifies weak
  Campana $\mathbb Z$-points $2$-to-$1$ with primitive integer vectors $x \in \mathbb Z^d_{\mathrm{prim}}$
  whose norm $|N_{\omega_{\mathbb Z}}(x)|$ is $m$-full ([`Campana.Full`](../Core/NumberTheory/Campana/Powerful.lean)).
  Consequently, [`powerful_values_norm_form_power_saving`](Main.lean) and
  [`powerful_values_norm_form_asymptotic`](Main.lean) establish the existence of a degree-$(b(\operatorname{Gal}(E/\mathbb Q), m) - 1)$
  polynomial $Q = 2 P \in \mathbb R[X]$ with existential leading coefficient $c' = 2 c > 0$ and
  existential constants $\delta > 0$, $C' > 0$ such that for all $B \ge 2$,

  $$
  \Bigl|\#\bigl\{x \in \mathbb Z^d_{\mathrm{prim}} : H(x) \le B,\; |N_{\omega_{\mathbb Z}}(x)| \text{ is } m\text{-full}\bigr\}
  - B^{1/m} Q(\log B)\Bigr| \le C' B^{1/m - \delta},
  $$

  and hence $\sim c'\, B^{1/m} (\log B)^{b(\operatorname{Gal}(E/\mathbb Q), m) - 1}$ as $B \to \infty$,
  across all Galois extensions $E / \mathbb Q$ of degree $d \ge 2$ and all $m \ge 2$, where
  $H(x) = \text{projToricHeight}(\text{ratBasisOfIntBasis}\,\omega_{\mathbb Z}, \text{primToProj}\,\omega_{\mathbb Z}\,x)$
  is Streeter's anticanonical toric height on $\mathbb P_{\mathbb Q}^{d-1}$ (as in Streeter,
  Corollary 1.3, rather than the naive coordinate height).

## Comparison with existing results

* **Streeter (2022) — open composite non-coprime regime $\gcd(d, m) > 1$:**
  [Sam Streeter, *Math. Z.* **301** (2022), 627–664, Theorem 1.1, Corollary 1.3, and Note 5.16](https://doi.org/10.1007/s00209-021-02922-4)
  proved the weak Campana asymptotic and $m$-full norm-form corollary **only when $d = [E : K]$ is
  prime or $\gcd(d, m) = 1$**, where every boundary weight vector $w \in \Gamma_{M^\circ}(G, m)$
  has trivial stabilizer $H_w = \{1\}$ in $G$, collapsing the log-Manin exponent to the cyclic
  value $\frac{1}{d}\bigl(\binom{d+m-1}{d-1} - \binom{m-1}{d-1}\bigr)$ and allowing every orbit
  contribution to be regularized directly by a single power of a Hecke $L$-function over $E$.
  Streeter observed in Note 5.16 (p. 24) that dropping the prime-degree or coprimality restriction
  would require a new approach because local Fourier transforms at places of more than one
  splitting type would have to be approximated simultaneously. In this module we treat that
  simultaneous multi-splitting-type regime via nontrivial intermediate stabilizer subgroups
  $1 \ne H_o \subsetneq G$ of boundary weight vectors and Mackey idèle transfer from the stabilizer
  fixed fields $F_o = E^{H_o}$: already for quartic Galois fields over $\mathbb Q$ with squareful
  norms ($d = 4, m = 2$), the exponent bifurcates by Galois group structure between
  $b(C_4, 2) = 3$ ($\asymp B^{1/2} (\log B)^2$) and $b(V_4, 2) = 4$
  ($\asymp B^{1/2} (\log B)^3$).
* **Moerman (2026) — conjectural prediction for $\mathcal M$-points on norm-form varieties:**
  [Boaz Moerman, `arXiv:2512.07654v3` (Feb 2026), Conjecture 1.4 and §9.5 Theorem 9.1](https://arxiv.org/abs/2512.07654)
  formulated the general Manin conjecture for $\mathcal M$-points and computed in §9.5 Theorem 9.1
  the asymptotic formula **predicted by Conjecture 1.4** for weak Campana points on Galois
  norm-form varieties for general $(G, m)$—identifying the predicted exponent
  $b(G, m) = \#(\{w \in \mathbb N^d : \min(w) = 0, \sum_i w_i = m\} / G)$ and verifying its
  agreement with Streeter (2022) when $d$ is prime or $\gcd(d, m) = 1$—without proving the
  asymptotic formula in the open $\gcd(d, m) > 1$ regime. (Moerman's Conjecture 1.4 also includes
  a Tamagawa-measure interpretation of the leading constant $c$; our theorems prove $c > 0$
  existentially along with the full log-polynomial expansion and existential power saving
  $O(B^{1/m - \delta})$.) In the companion paper
  [Boaz Moerman, `arXiv:2512.16746v2` (Feb 2026), Theorem 1.1 & Remark 1.4](https://arxiv.org/abs/2512.16746),
  asymptotics for $\mathcal M$-points are proved only for **split** toric varieties, noting in
  Remark 1.4 that norm-form orbifolds are non-split Galois twists.
* **Geometric Campana and Darmon points on toric varieties, and low-dimensional Campana modules in
  `TruthMines`:**
  [Alec Shute and Sam Streeter, `arXiv:2410.02039` (2024), Definitions 2.9 & 2.12, Corollary 2.15, Theorems 1.1–1.2, and Example 3.6](https://arxiv.org/abs/2410.02039)
  established Manin-type asymptotics for **geometric** Campana and geometric Darmon points on
  toric orbifolds (deducing asymptotics for ordinary Campana and Darmon points via Corollary 2.15
  when the irreducible boundary components over $K$ are smooth—whereas for norm-form orbifolds
  $(\mathbb P_K^{d-1}, \Delta_m^\omega)$ the boundary $Z(N_\omega)$ is geometrically singular in
  degree $d \ge 3$—and with log power $0$ on $(\mathbb P_K^{d-1}, \Delta_m^\omega)$, cf. Streeter
  Theorem 1.4), rather than weak Campana points or $m$-full values of norm forms. Within
  `TruthMines`, [`BinaryCubicCampana`](../BinaryCubicCampana/README.md) treats squareful ($m = 2$)
  values of two-variable separable binary cubic forms on $\mathbb P_{\mathbb Q}^1$, and
  [`PlaneCubicCampana`](../PlaneCubicCampana/README.md) proves upper log-Manin exponent bounds on
  smooth plane cubics, whereas the present module establishes exact power-saving asymptotics for
  $d$-variable Galois norm forms on $\mathbb P_K^{d-1}$ across all $d \ge 2$ and all $m \ge 2$.

## Proof architecture

1. **Galois-orbit Mackey double-coset identity ([`OrbitExponent.lean`](OrbitExponent.lean)):**
   At each unramified good finite place $v \notin S$ of $K$ with decomposition subgroup
   $D_v \le G$, the $q_v^{-m s}$ coefficient of the local Campana Fourier transform sums over
   $D_v$-fixed boundary weight vectors $w \in \Gamma_{M^\circ}(G, m)^{D_v}$.
   [`mackey_fixed_orbit_sum`](OrbitExponent.lean) decomposes this fixed-point sum across $G$-orbits
   $o \in \Gamma_{M^\circ}(G, m) / G$ and $D_v$-fixed cosets $q \in (G / H_o)^{D_v}$.
2. **Adelic norm-torus heights, local Weil heights, and $2$-to-$1$ arithmetic bridge
   ([`NormTorusHeight.lean`](NormTorusHeight.lean)):**
   Constructs Streeter's Batyrev–Tschinkel local and global anticanonical toric heights
   ([`localToricHeightLocal`](NormTorusHeight.lean)): at every finite place $v \nmid \infty$ with
   ramification index $e_v$ and residue degree $f_{w/v}$,
   $H_v(t_v) = q_v^{e_v f_{w/v} \sum_{w \mid v} (n_w - \min_{u \mid v} n_u)}$ in valuation
   coordinates $n_w = v_w(t_w)$ (matching Streeter Definitions 2.13 and 4.5 and Proposition 3.4;
   see [`localToricHeightLocal_fin_eq_pow`](ChamberAndEuler.lean)), and at every archimedean place
   $v \mid \infty$,
   $H_v(t_v) = \exp\bigl([E_w : K_v] \sum_{w \mid v} \deg w\, (\log \|t_w\|_w - \min_{u \mid v} \log \|t_u\|_u)\bigr)$
   (matching Streeter Definitions 2.13, 3.2, and 4.5; see
   [`localToricHeight_inf_eq_archToricHeightFiber`](ToricPoisson.lean)). Also proves the
   Galois-cocycle Northcott finiteness bound [`summable_toricHeight_inv_pow`](NormTorusHeight.lean),
   coincidence with the local Weil height $H'_v$ ([`localWeilHeightLocal`](NormTorusHeight.lean))
   at unramified places outside `badBasisPlaces`
   ([`eventually_localWeilHeightLocal_eq_toric`](NormTorusHeight.lean)), and the exact $2$-to-$1$
   correspondence over $\mathbb Q$ between weak Campana $\mathbb Z$-points and primitive integer
   vectors with $m$-full norm.
3. **Stabilizer-subfield Mackey transfer and uniform vertical-strip convexity for spherical
   Größencharaktere ([`SphericalGrossenchar.lean`](SphericalGrossenchar.lean)):**
   For each orbit $o$ with stabilizer fixed field $F_o = E^{H_o}$, constructs the continuous idèle
   transfer $\Phi_o : \mathbb I_{F_o} \to \mathbb I_E$ ([`ideleTransfer`](SphericalGrossenchar.lean)),
   proves the exact degree-$1$ prime bijection [`fixedCosetEquivDegreeOnePlace`](SphericalGrossenchar.lean)
   and local valuation formula [`ideleTransfer_single_degreeOnePlace`](SphericalGrossenchar.lean),
   and builds Tate's completed meromorphic continuation, functional equation, residue positivity
   [`SphericalGrossenchar.residueL1_pos`](SphericalGrossenchar.lean), and uniform vertical-strip
   Phragmén–Lindelöf convexity bounds
   ([`SphericalGrossenchar.uniform_vertical_strip_convexity`](SphericalGrossenchar.lean) and
   [`SphericalGrossenchar.poleRemovedL1_vertical_strip_convexity`](SphericalGrossenchar.lean)) for
   spherical Größencharaktere $\chi \circ \Phi_o$ over every intermediate field $F_o$.
4. **Spherical toric quotient and Poisson summation ([`ToricPoisson.lean`](ToricPoisson.lean)):**
   Projects $\mathbb I_E$ onto the locally compact abelian group
   `ToricGroup = ArchToricSpace × DiscToricSpace` ([`ideleToToric`](ToricPoisson.lean)), factoring
   out **both** the base-field idèles $\mathbb I_K$ and the full archimedean maximal compact
   unit-norm subgroup (`‖z_w‖ = 1` for all $w \mid \infty_E$) together with the finite-place
   compact open Campana level subgroups [`localCompactLevel`](ToricPoisson.lean)
   ([`isOpen_localCompactLevel`](ToricPoisson.lean)), so every character
   $\chi \in \widehat{G / \Lambda}$ lifts to a genuinely spherical Größencharakter
   ([`toSphericalGrossenchar`](ToricPoisson.lean)). Proves compactness of $G / \Lambda$
   ([`compactSpace_toricQuotient`](ToricPoisson.lean)), finiteness of the root-of-unity projection
   kernel on $T(K) = E^\times / K^\times$ ([`finite_ker_torusToToricHom`](ToricPoisson.lean)), and
   the exact Poisson summation identity on $T(K)$ ([`toric_poisson_zeta`](ToricPoisson.lean)).
5. **Weyl-chamber archimedean transform, all-place Mackey Euler regularization, and leading-constant
   positivity ([`ChamberAndEuler.lean`](ChamberAndEuler.lean)):**
   Evaluates the archimedean toric height Fourier transform in closed form via Weyl-chamber
   decomposition ([`archFiber_weylChamber_integral`](ChamberAndEuler.lean),
   [`archHaar_fourier_transform`](ChamberAndEuler.lean)), proves weighted lattice summability
   absorbing the accumulated Phragmén–Lindelöf convexity exponent across all $b(G, m)$ orbit fields
   ([`summable_weighted_archTransformFormula`](ChamberAndEuler.lean)), factors the discrete Fourier
   transform across **all** finite places (unramified good places and the finite set
   `badEulerPlaces` of ramified, $S$-, or bad-basis places) into `globalRegEuler` times
   $\prod_o L(m s, \chi \circ \Phi_o)$ ([`discFourier_eq_globalRegEuler_mul_L`](ChamberAndEuler.lean))—where
   `globalRegEuler` is holomorphic on the open half-plane
   $\operatorname{Re}(s) > \bigl(1 - \frac{1}{2(m+1)}\bigr)/m$ and converges as an Euler product
   with a character-independent uniform upper bound $M_{\mathrm{reg}}(\sigma_{\mathrm{lo}})$ on
   every strictly smaller closed sub-half-plane $\operatorname{Re}(s) \ge \sigma_{\mathrm{lo}}$ for
   $\sigma_{\mathrm{lo}} > \bigl(1 - \frac{1}{2(m+1)}\bigr)/m$
   ([`differentiableOn_and_bounded_globalRegEuler`](ChamberAndEuler.lean))—and proves unconditional
   strict positivity of the normalized critical value at $s = 1/m$ by character orthogonality over
   the finite $m$-torsion maximal-pole subgroup `maxPoleSubgroup` and minorization by the
   restricted good-place weight-$m$ Euler product
   ([`campanaRegZeta_real_pos_at_inv_m`](ChamberAndEuler.lean),
   [`campana_zeta_meromorphic_regularization`](ChamberAndEuler.lean)).
6. **Two-fold smoothed Perron contour shift and quadratic second-difference unsmoothing
   ([`MackeyRegularization.lean`](MackeyRegularization.lean), [`Main.lean`](Main.lean)):**
   Applies two-fold logarithmic Perron smoothing, shifts the vertical contour past $s = 1/m$ to
   $\operatorname{Re}(s) = (1 - \eta)/m$ using iterated `dslope` Taylor–Laurent extraction and the
   $(1 + |\operatorname{Im}(s)|)^{1/4}$ bound on $F_{\mathrm{reg}}(s) / (m s - 1)^{b(G, m)}$ across
   the pole-punctured vertical strip $(1 - \eta)/m \le \operatorname{Re}(s) \le \sigma_1$,
   $\|m s - 1\| \ge \eta$, and unsmooths via quadratic second differences at step
   $\tau = \frac{1}{8} B^{-\eta/(3m)}$ to establish
   [`mackey_campana_tauberian_power_saving`](MackeyRegularization.lean) with residual power saving
   $\delta = \eta / (6 m) > 0$.
