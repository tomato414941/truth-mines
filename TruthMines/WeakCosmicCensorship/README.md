# Scale-Critical $s = 3/2$ Dynamical Vacuum Trapped-Surface Formation (Luk ICM Problem 4.6)

This directory formalizes in 100% pure Lean 4 a resolution of **Jonathan Luk's ICM Problem 4.6 at
the scale-critical endpoint $s = 3/2$** (*Singularities in general relativity*, corrected ICM
survey © 2025, Section 4, Problem 4.6, p. 16; see also Jonathan Luk and Georgios Moschidis, *On the
non-existence of trapped surfaces under low-regularity bounds*, *Pure Appl. Math. Q.* **20** (2024),
no. 4, 1463–1504, [`arXiv:2204.09855v3`](https://arxiv.org/abs/2204.09855), Section 2, Problem
2.1(2) on $B(0, 1)$), extended globally to $C^\infty$ smooth, **globally non-trapped**,
Bartnik-weighted asymptotically flat 3D Einstein vacuum initial data on $\mathbb{R}^3$ with
strictly positive ADM mass $0 < m_{\mathrm{ADM}} < \varepsilon$, together with first-principles
past-inextendible causal reachability and Choquet-Bruhat $C^2$ wave-gauge Cauchy uniqueness:

1. **`dynamical_vacuum_trapped_surface_formation_critical_s32`** — For every $\varepsilon > 0$ and
   every Bartnik asymptotic decay weight $\tau \in (1/2, 1)$, there exist globally $C^\infty$
   smooth 3D Einstein vacuum initial data $(g_0, k_0)$ on $\mathbb{R}^3$ with strictly positive ADM
   mass $0 < m_{\mathrm{ADM}} < \varepsilon$, localized open-ball critical norm
   $\|g_0 - I_3\|_{H^{3/2}(B(0, 1))} + \|k_0\|_{H^{1/2}(B(0, 1))} < \varepsilon$ (with
   $B(0, \frac{126}{125} r_0) \subset B(0, 1)$), and global Bartnik-weighted asymptotically flat
   norms $(\dot{H}^1(\mathbb{R}^3) \cap \dot{H}^{3/2}(\mathbb{R}^3) \cap W^{1,2}_{-\tau}(\mathbb{R}^3)) \times H^{1/2}(\mathbb{R}^3)$
   $< \varepsilon$ that contain **no** compact embedded $C^2$ trapped $2$-surface of *any* topology,
   genus, or geometry anywhere in $\mathbb{R}^3$ at $t = 0$, yet whose exact 4D Lorentzian Einstein
   vacuum causal future domain of dependence over $B(0, \frac{126}{125} r_0)$ — both in synchronous
   coordinates (`kasnerMetric4 c (r₀ / 3)`, with past-inextendible causal curve reachability) and in
   **every** $C^2$ harmonic/wave-coordinate Einstein vacuum development $G$ (`harmonicGaugeVec4 G = 0`)
   inducing $(g_0, k_0)$ synchronously on $B(0, \frac{126}{125} r_0)$ — dynamically forms smooth
   compact embedded trapped $2$-ellipsoids prior to finite-proper-time 4D Kretschmann curvature
   blowup $K^{(4)} = 64 / (27 c^4 (r_0 / 3 - t)^4) \to +\infty$.
2. **`luk_icm_problem_4_6_critical_s32`** — Concise localized $H^{3/2}(B(0, 1)) \times H^{1/2}(B(0, 1))$
   corollary directly matching the localized formulation of Luk's ICM Problem 4.6 and
   Luk–Moschidis Problem 2.1(2) at $s = 3/2$.

## Background and Proof Architecture

In [`arXiv:2204.09855v3`](https://arxiv.org/abs/2204.09855) (Theorem 1.1), Luk and Moschidis proved
that smallness of $(g - g_{\mathrm{Euc}}, k)$ in the critical Besov space
$B^{3/2}_{2,1}(\Omega) \times B^{1/2}_{2,1}(\Omega)$ rules out smooth compact embedded trapped
$2$-surfaces on $\Omega \subseteq \mathbb{R}^3$. Earlier work in
`TruthMines/VacuumTrappedSurfaces` (`PR #832` and `PR #844`) constructed 3D Einstein vacuum initial
data $(g, k)$ on $\mathbb{R}^3$ arbitrarily small at $s = 3/2$ that *already* contain a trapped
round $2$-sphere on the initial slice $t = 0$.

By contrast, **Luk's ICM Problem 4.6** (p. 16) asks specifically for *dynamical* trapped-surface
formation from *initially non-trapped* localized small-$H^s$ vacuum data:

> "Is it possible to dynamically form a trapped surface with localized initial data that are small
> in $H^s$ for some $s \in [\frac{3}{2}, 2)$?"

Proving this in pure Lean 4 requires four ingredients beyond static $t = 0$ initial-data
constructions:

1. **Global absence of trapped surfaces of arbitrary topology at $t = 0$**: Because the static
   flat-Kasner seed $(I_3, \operatorname{diag}(-2, -2, 1))$ on $\{\|y\| \le 21/10\}$ already admits
   trapped round spheres of radius $r > 2$, a genuinely dynamical construction depresses the core
   Kasner extrinsic-curvature amplitude to $\alpha_0 = 12/25 < 1/2$ (pushing the flat-Kasner round
   trapping radius out to $r = 25/12 \approx 2.0833$ while initiating the nonlinear radial vacuum
   constraint ODE transition already at $21/10 = 2.1$ before round spheres can trap) *and* rules out
   **non-spherical, off-center, and arbitrary-genus** compact embedded $C^2$ closed $2$-surfaces
   $S \subset \mathbb{R}^3$ across the core, all $47$ smooth staircase transitions, all $221$
   nonlinear ODE segments, the asymptotic exterior, and every logarithmic neck compression
   $(\Phi_n^* g_{\mathrm{seed}}, \Phi_n^* k_{\mathrm{seed}})$. We prove this via a globally
   continuous punctured-domain rational level-set barrier
   $$\Phi(y) = \|y\|^2 \bigl(A(z) + \alpha_1(\|y\|^2) B(z) + \alpha_2(\|y\|^2) D(z)\bigr), \qquad z = \frac{y_2^2}{\|y\|^2} \in [0, 1],$$
   with $\alpha_1(Q) = \frac{2 Q}{2 Q + 9}$ and $\alpha_2(Q) = \frac{Q}{Q + 900}$, satisfying the
   strict barrier inequality $\operatorname{tr}_{T\Phi} k_{\mathrm{seed}}(y) + H_{g_{\mathrm{seed}}}[\Phi](y) > 0$
   on $\mathbb{R}^3 \setminus \{0\}$, combined with neck-diffeomorphism pullback + homothety
   invariance (`no_trapped_surface_gNeck_kNeck_of_punctured_barrier3`) and the second-order
   Riemannian tangential maximum principle (`no_trapped_surface_of_barrier_max3`).
2. **Exact 4D Lorentzian Einstein vacuum evolution and past-inextendible causal reachability**:
   On the compressed inner core ball $B(0, r_{\mathrm{core}}) = B(0, \frac{126}{125} r_{0,n}) \subset B(0, 1)$
   (where $r_{0,n} = \frac{25/12}{\mu_n}$ and $c_n = \lambda_{\mathrm{core}, n}$), $(g_0, k_0)$
   coincides identically with the synchronous $3 + 1$ Cauchy data induced at $t = 0$ by the 4D
   axisymmetric Kasner vacuum spacetime
   $$g^{(4)} = c_n^2 \Bigl(-dt^2 + u(t)^4 (dx_1^2 + dx_2^2) + u(t)^{-2} dx_3^2\Bigr), \qquad u(t) = \left(1 - \frac{3 t}{r_{0,n}}\right)^{1/3}, \quad t < T_n := \frac{r_{0,n}}{3}.$$
   From the sharp two-time anisotropic light-cone inequality
   $\|x(b) - x(a)\| \le r_{0,n}(u(t(a)) - u(t(b)))$, we establish genuine global-hyperbolicity
   reachability on `kasnerFutureDoD4 r₀`: every past-inextendible differentiable causal curve
   starting in `kasnerFutureDoD4 r₀` remains inside `kasnerFutureDoD4 r₀` and reaches the initial
   Cauchy ball $\{0\} \times B(0, \frac{126}{125} r_{0,n})$
   (`past_inextendible_pos_tends_to_initial_ball_kasnerDoD4` and
   `past_inextendible_slab_reaches_initial_ball_kasnerDoD4`).
3. **First-principles Choquet-Bruhat $C^2$ wave-gauge Cauchy uniqueness and isometric transfer**:
   Reparameterizing time by $t(\tau) = \frac{r_0}{3}(1 - e^{-3\tau / r_0})$ ($\tau \in [0, \infty) \leftrightarrow t \in [0, r_0 / 3)$)
   puts `kasnerMetric4` in exact global harmonic/wave coordinates (`kasnerWaveMetric4 c r₀`,
   satisfying `harmonicGaugeVec4 = 0` and $\operatorname{Ric}^{(4)} = 0$ on $\mathbb{R}^{1+3}$).
   Proving the 4D Harmonic Ricci Identity (`two_mul_ricci4_sub_harmonic_deriv_eq`) and a weighted
   1D-iterated causal-cone energy estimate with Grönwall's inequality
   (`einstein_vacuum_wave_gauge_uniqueness_kasnerDoD4`), we prove inside Lean — without appealing
   to external PDE uniqueness theorems — that *every* $C^2$ 4D Lorentzian Einstein vacuum metric
   $G$ in wave coordinates on any open domain $U \supseteq \mathtt{kasnerWaveFutureDoD4}\;r_0$
   inducing $(g_0, k_0)$ synchronously on $B(0, \frac{126}{125} r_0)$ agrees identically with
   `kasnerWaveMetric4 c r₀` across `kasnerWaveFutureDoD4 r₀`.
4. **Dynamical oblate-ellipsoid trapping prior to Kretschmann blowup**:
   For every $\delta \in (0, \frac{1}{125} r_{0,n}]$, anisotropic Kasner contraction along
   $(x_1, x_2)$ vs. expansion along $x_3$ dynamically forms smooth compact embedded trapped oblate
   $2$-ellipsoids $S_t \subset \{t\} \times B(0, \delta)$ for all $t \in [t_{\delta, n}, T_n)$
   (`dynamical_trapped_surface_emergence_kasner4` and
   `dynamical_trapped_surface_and_kretschmann_wave_development4`) prior to finite-proper-time 4D
   Kretschmann blowup $K^{(4)} = 64 / (27 c_n^4 (T_n - t)^4) \to +\infty$.

## Prior-Art Comparison and Scope Boundaries

- **Luk ICM Problem 4.6 & Luk–Moschidis Problem 2.1(2) vs. Problem 2.2 and positive-mass rigidity**:
  By the positive-mass rigidity theorem (see e.g. [`arXiv:2203.01984`](https://arxiv.org/abs/2203.01984)),
  compactly supported 3D Einstein vacuum initial data on $\mathbb{R}^3$ have $m_{\mathrm{ADM}} = 0$
  and are isometric to flat Euclidean data; conversely, asymptotically Schwarzschild data of
  $m_{\mathrm{ADM}} > 0$ carry the $O(\|x\|^{-1})$ spatial monopole tail
  $(2 m_{\mathrm{ADM}} / \|x\|)(x_i x_j / \|x\|^2) \notin L^2(\mathbb{R}^3)$. Our theorems resolve
  the **localized** scale-critical question on $B(0, 1)$ — Luk's ICM Problem 4.6 and Luk–Moschidis
  Problem 2.1(2) in $H^{3/2}(B(0, 1)) \times H^{1/2}(B(0, 1))$ — and simultaneously extend $(g_0, k_0)$
  to globally non-trapped, $C^\infty$ smooth, Bartnik-weighted asymptotically flat vacuum data in
  $(\dot{H}^1(\mathbb{R}^3) \cap \dot{H}^{3/2}(\mathbb{R}^3) \cap W^{1,2}_{-\tau}(\mathbb{R}^3)) \times H^{1/2}(\mathbb{R}^3)$
  with $0 < m_{\mathrm{ADM}} < \varepsilon$. By contrast, **Luk–Moschidis Problem 2.2** asks for
  *unweighted* global inhomogeneous Sobolev/Besov norms on $\mathbb{R}^3$ (requiring Corvino–Schoen /
  Carlotto–Schoen exterior Kerr/Schwarzschild gluing to cut off or shield the $O(\|x\|^{-1})$ tail
  at $s = 3/2$), which is distinct and not claimed here.
- **Comparison with An–Luk (`2017`)**: Xinliang An and Jonathan Luk (*Trapped surfaces in vacuum
  arising dynamically from mild incoming radiation*, *Adv. Theor. Math. Phys.* **21** (2017), 1–120;
  Luk ICM survey Theorem 4.3) dynamically form trapped surfaces from vacuum data small in $H^s$ for
  $s < 3/2$, whose $H^s$ norm is *large* for all $s \ge 3/2$, leaving the scale-critical endpoint
  $s = 3/2$ open as Luk's Problem 4.6.
- **Comparison with Carruth ([`arXiv:2608.11706`](https://arxiv.org/abs/2608.11706), Aug 2026)**:
  Nathan Thomas Carruth (*Trapped surface formation via radial boosts*) applies a radial boost
  $(u, \underline{u}, \omega) \mapsto (u, \delta^{-1}\underline{u}, \delta^{-1/2}\omega)$ ($\delta = C\eta^2$)
  to Rendall's (`1990`) harmonic-coordinate characteristic initial-value problem around an
  infinitely radially boosted Minkowski metric $\eta_\infty$, imposing uniform angular focusing
  $\frac{1}{2}\int_0^{\delta u_0} |\hat\chi^0|^2\,ds \ge \frac{1}{r_0} - \frac{u_0}{r_0^2} + c$ for
  *every* $\omega \in S^2$ (Theorem 3.0.2, eq. (38)). Carruth explicitly establishes **no Sobolev
  $H^s$ smallness** (p. 2: *"without any knowledge of Sobolev spaces"*): the $S^2$-integrated
  incoming shear energy is $\Theta(1)$ (not small even at $s = 1$, and scaling as
  $\delta^{-1/2} \to +\infty$ at $s = 3/2$), and boosted constant-$t'$ hypersurfaces degenerate
  toward a null cone as $\delta \to 0^+$. Here we work on genuine spacelike $\mathbb{R}^3$ Cauchy
  initial data with localized $\|g_0 - I_3\|_{H^{3/2}(B(0, 1))} + \|k_0\|_{H^{1/2}(B(0, 1))} < \varepsilon$
  and global Bartnik-weighted AF norms $< \varepsilon$.
- **Boundary with global 4D Weak Cosmic Censorship**: We establish dynamical compact
  trapped-$2$-surface and $K^{(4)} \to +\infty$ singularity formation inside the causal domain of
  dependence of $B(0, \frac{126}{125} r_0)$ (unique across all $C^2$ wave-gauge vacuum developments)
  from globally non-trapped AF vacuum initial data of $0 < m_{\mathrm{ADM}} < \varepsilon$. Proving
  completeness of future null infinity ($\mathcal{I}^+$) for the global exterior maximal
  development of $(g_0, k_0)$ (or generic AF vacuum data) remains open.

## Module Layout

1. **`Spacetime4D.lean`** — First-principles 4D Lorentzian differential geometry on $\mathbb{R}^{1+3}$:
   `IsLorentzianMetric4`, `christoffel4`, `riemann4`, `ricci4`, `kretschmann4`,
   `SatisfiesEinsteinVacuum4`, timelike geodesics (`IsFutureTimelikeUnitGeodesicOn4`), and
   synchronous $3 + 1$ Cauchy data induction (`InducesSynchronousData3`).
2. **`KasnerDomainOfDependence.lean`** — Exact 4D axisymmetric Kasner vacuum spacetime
   `kasnerMetric4 c T` ($\operatorname{Ric}^{(4)} = 0$), exact Kretschmann scalar
   $64 / (27 c^4 (T - t)^4)$, synchronous $3 + 1$ initial/slice data induction, future-incomplete
   unit timelike comoving geodesics, and sharp two-time 3D anisotropic light-cone bounds
   (`causal_domainOfDependence_kasner_two_time`, `causal_domainOfDependence_kasner_sharp`).
3. **`TrappedSurfaceBarrier.lean`** — Second-order Riemannian tangential maximum principle for
   arbitrary-genus compact embedded $C^2$ closed $2$-surfaces (`no_trapped_surface_of_barrier_max3`,
   `no_trapped_surface_of_punctured_barrier3`), dynamical oblate-ellipsoid trapped-surface
   emergence (`dynamical_trapped_surface_emergence_kasner4`), and diffeomorphism-pullback +
   homothety invariance across logarithmic neck compressions
   (`no_trapped_surface_gNeck_kNeck_of_punctured_barrier3`).
4. **`WaveCauchyUniqueness.lean`** — Past-inextendible causal curve reachability on
   `kasnerFutureDoD4 r₀` (`past_inextendible_pos_tends_to_initial_ball_kasnerDoD4`,
   `past_inextendible_slab_reaches_initial_ball_kasnerDoD4`), global harmonic/wave-coordinate
   Kasner vacuum spacetime `kasnerWaveMetric4 c r₀` (`harmonicGaugeVec4 = 0`,
   $\operatorname{Ric}^{(4)} = 0$), 4D Harmonic Ricci Identity (`two_mul_ricci4_sub_harmonic_deriv_eq`),
   weighted causal-cone energy + Grönwall $C^2$ wave-gauge Cauchy uniqueness
   (`einstein_vacuum_wave_gauge_uniqueness_kasnerDoD4`), and isometric trapped-surface /
   Kretschmann transfer (`dynamical_trapped_surface_and_kretschmann_wave_development4`).
5. **`TrapFreeSeedCert.lean`** — Pure-kernel 221-segment Chebyshev–Sylvester ODE enclosure
   certificate on $t \in [0, 10]$ for sub-threshold core amplitude $\alpha_0 = 12/25$ with $47$
   smooth $\sigma$-staircase transitions into $\sigma_\infty = 38/25 \in (3/2, 2)$.
6. **`TrapFreeSeedODE.lean`** — Global $C^\infty$ Picard–Lindelöf solution
   $(\mathtt{tfW}, \mathtt{tfPi}, \mathtt{tfT})$ on $\mathbb{R}$, soundness of the 221-segment
   certificate, asymptotic invariance and positive ADM mass integration on $[10, \infty)$, and
   3D/4D asymptotically flat vacuum seed instantiation (`trapFreeAfSeed : SeedDecay4`).
7. **`TrapFreeBarrierDefs.lean`, `TrapFreeBarrierBase.lean`, `TrapFreeBarrierPart1.lean`,
   `TrapFreeBarrierPart2.lean`, `TrapFreeBarrierCert.lean`** — Pure-kernel quadratic-Taylor /
   degree-6 Chebyshev rational barrier certificates across the flat-Kasner core $(0, 21/10]$, all
   $47$ smooth transitions, all $221$ ODE segments on $[0, 10]$, and the asymptotic tail $[10, \infty)$.
8. **`TrapFreeRationalBarrier.lean`** — Analytic soundness of the rational barrier verifier, exact
   3D covariant Hessian and surface-trace identities for $\Phi(y)$ on `trapFreeAfSeed`, global
   non-trapping across all neck compressions (`no_trapped_surface_trapFreeNeck3`), and synchronous
   inner-core matching (`inducesSynchronousData3_trapFreeNeck_core`).
9. **`Main.lean`** — Top-level synthesis theorems
   `dynamical_vacuum_trapped_surface_formation_critical_s32` and
   `luk_icm_problem_4_6_critical_s32`.
