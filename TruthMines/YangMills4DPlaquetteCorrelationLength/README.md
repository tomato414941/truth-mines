# Weak-Coupling Axial Plaquette Correlation-Length Divergence in 4D `SU(N)` Lattice Gauge Theory

**Scope.** This package formalizes a directional weak-coupling theorem for elementary-plaquette
connected correlations in four-dimensional compact `SU(N)` (`N ≥ 2`) Wilson lattice gauge theory,
addressing the coordinate-axis weak-coupling divergence limit in
[Sourav Chatterjee, *Yang–Mills for probabilists*, Problem 5.1(ii), p. 9](https://arxiv.org/abs/1803.01950).

For `N ≥ 2`, inverse coupling `β > 0` in the normalized action
$$S_W(\beta, U) = \beta \sum_{p} \Bigl(1 - \frac{1}{N}\operatorname{Re}\operatorname{Tr} U_p\Bigr)$$
(so $\beta = 2 \beta_{\mathrm{Ch}}$ for $SU(2)$ relative to the unnormalized trace action), and any
weak subsequential infinite-volume limit $\mu$ (`IsEvenTimePeriodicLimit N β μ`) of finite periodic
4D tori $(\mathbb{Z}/L_{k,0}\mathbb{Z})\times\cdots\times(\mathbb{Z}/L_{k,3}\mathbb{Z})$ with even
temporal extent $L_{k,0} = 2 M_k$ and $L_{k,\nu} \to \infty$ (with **no parity restriction** on the
spatial side lengths $L_{k,1}, L_{k,2}, L_{k,3}$), let
$$B_x(\omega) = \beta\Bigl(1 - \frac{1}{N}\operatorname{Re}\operatorname{Tr} U_{x,12}(\omega)\Bigr),
\qquad C_\mu(r) = \operatorname{Cov}_\mu(B_0, B_{r e_0}) \quad (r \in \mathbb{N}).$$

The main theorems in [Main.lean](Main.lean) establish:
1. **Non-vacuity across all-even and odd-spatial periodic exhaustions**
   (`exists_evenTimePeriodicLimit`, `exists_oddSpatialPeriodicLimit` in
   [PeriodicInfiniteVolumeLimit.lean](PeriodicInfiniteVolumeLimit.lean)):
   even-time periodic infinite-volume limits exist unconditionally for every $N \in \mathbb{N}$ and
   $\beta \in \mathbb{R}$, covering both all-even hypercubes and mixed-parity
   $2(k+2)\times(2k+3)^3$ boxes.
2. **Strict positivity, exact axial decay limit, and quantitative weak-coupling bound**
   (`plaquetteAxialCorrelator_pos_and_decayRate_le` in [Main.lean](Main.lean)):
   there exist $\beta_1(N) > 1$ and $K_N > 0$ such that for every $\beta \ge \beta_1(N)$ and every
   `IsEvenTimePeriodicLimit N β μ`,
   - $C_\mu(r) > 0$ for all $r \in \mathbb{N}$ and $C_\mu(r)^2 \le C_\mu(r-1) C_\mu(r+1)$ for all $r \ge 1$;
   - $r \mapsto C_\mu(r+1)/C_\mu(r)$ is monotone non-decreasing with limit $r_{\mathrm{edge}}(\mu) \in (0, 1]$;
   - $\lim_{r \to \infty} -\frac{\log C_\mu(r)}{r} = M_\mu := -\log r_{\mathrm{edge}}(\mu)$;
   - $0 \le 1 - r_{\mathrm{edge}}(\mu) \le M_\mu \le K_N \, \beta^{-1/192} (\log \beta)^{35/32}$.
3. **Uniform weak-coupling vanishing of the axial decay rate / divergence of axial correlation length**
   (`plaquetteAxialDecayRate_uniform_tendsto_zero` in [Main.lean](Main.lean)):
   $\lim_{\beta \to \infty} \sup_{\mu} M_\mu = 0$ (equivalently $1 - r_{\mathrm{edge}}(\mu) \to 0$
   and axial correlation length $\xi_{\mathrm{axis}}(\mu) = 1 / M_\mu \to +\infty$ in lattice units).
4. **Unnormalized plaquette trace corollary and `SU(2)` trace reality**
   (`su2_trace_im_eq_zero`, `plaquetteTraceAxialCorrelator_pos_and_decayRate_le` in
   [Main.lean](Main.lean)):
   every $W \in SU(2)$ has real trace ($\operatorname{Im}\operatorname{Tr} W = 0$), and for all
   $N \ge 2$ the unnormalized real-trace correlation
   $\operatorname{Cov}_\mu(\operatorname{Re}\operatorname{Tr} U_{p_0}, \operatorname{Re}\operatorname{Tr} U_{p_{r e_0}})$
   is strictly positive at all $r \in \mathbb{N}$ with the same asymptotic exponential decay rate $M_\mu$.

**Explicit non-claims.** This package does **not** prove a positive fixed-$\beta$ lower bound
$M_\mu > 0$ ($\xi_{\mathrm{axis}}(\mu) < \infty$) at weak coupling (allowing $M_\mu = 0$ at finite
lattice spacing), does **not** treat off-axis Euclidean directions (where strong-coupling lattice
anisotropy breaks a single isotropic radial rate), does **not** treat non-periodic infinite-volume
DLR states or the unmodified complex trace for $N \ge 3$, and does **not** construct a continuum
four-dimensional Yang–Mills quantum field theory.

## Proof Architecture and Module Status

- [SUNHaar.lean](SUNHaar.lean), [Lattice4DWilson.lean](Lattice4DWilson.lean),
  [PlaquetteIncidence.lean](PlaquetteIncidence.lean),
  [TimeReflectionAction.lean](TimeReflectionAction.lean),
  [OSReflectionPositivity.lean](OSReflectionPositivity.lean),
  [TimeShiftAndZeroSlice.lean](TimeShiftAndZeroSlice.lean),
  [SliceCorrelatorHankel.lean](SliceCorrelatorHankel.lean),
  [LinkReflectionPositivity.lean](LinkReflectionPositivity.lean) (`0 sorry`):
  compact `SU(N)` probability Haar measure, 4D periodic Wilson Gibbs expectations, and site- plus
  link-hyperplane Osterwalder–Seiler reflection positivity yielding finite-torus all-time
  non-negativity, unit-step monotonicity, and unit-step log-convexity requiring only even temporal
  extent $L_0 = 2 M$.
- [PeriodicInfiniteVolumeLimit.lean](PeriodicInfiniteVolumeLimit.lean) (`0 sorry`):
  sequential Prokhorov compactness on `(ℤ⁴ × Fin 4) → SU(N)`, infinite-volume transfer of OS
  unit-step log-convexity, and the mesoscopic-to-asymptotic propagation theorem
  `logConvex_antitone_pos_and_rate_le` ($C(r_*) > 0 \implies \forall r, C(r) > 0$ and
  $-\log r_{\mathrm{edge}} \le r_*^{-1}\log(C(0)/C(r_*))$).
- [FreeMaxwellPlaquetteCovariance.lean](FreeMaxwellPlaquetteCovariance.lean) (`0 sorry`):
  4D lattice coboundary and Bianchi identity, finite-box orthogonal projection domination
  `0 ≼ Q_B ≼ P_B`, exact time-frequency resolvent factorization, global continuity across zero
  spatial momentum, and the non-asymptotic free Maxwell lower bounds $g(r) \ge c_0 r^{-4}$ and
  $\frac{N^2 - 1}{2} g(r)^2 \ge c_N r^{-8}$ for all $N \ge 2$, $r \ge 1$.
- [TileEntropyAndGaussianCoupling.lean](TileEntropyAndGaussianCoupling.lean) (`1 sorry` in progress:
  `wilsonPeriodic_mesoscopic_plaquetteCovariance_lowerBound`):
  proves the unitary Frobenius–Wilson defect identity, spanning-tree ordered product Cauchy–Schwarz
  inequality, Donsker–Varadhan Legendre duality inequality, and fourth-moment-free one-sided
  plaquette product lower bound; formalization of the forest-boundary partition ratio and tile
  Gaussian $T_2(1)$ curvature coupling is in progress.
- [Main.lean](Main.lean) (`0 sorry`):
  chooses the mesoscopic test distance $r_*(\beta) = \lfloor \kappa \beta^{1/192}(\log \beta)^{-3/32}\rfloor$
  and derives all main theorems from `PeriodicInfiniteVolumeLimit` and
  `wilsonPeriodic_mesoscopic_plaquetteCovariance_lowerBound`.

## Relation to External Literature and Formalizations

- [Sourav Chatterjee, *Yang–Mills for probabilists*, arXiv:1803.01950](https://arxiv.org/abs/1803.01950)
  (Problem 5.1, p. 9) poses (i) existence of the infinite-volume connected plaquette exponential
  decay rate $1/\xi(\beta) \in (0, \infty)$ and (ii) weak-coupling divergence $\lim_{\beta \to \infty} \xi(\beta) = \infty$.
- [adambetka2/mathematics PR #22](https://github.com/adambetka2/mathematics/pull/22) formalizes for
  **$SU(2)$ ($N = 2$)** a strong-coupling refutation of the literal isotropic radial limit via
  lattice anisotropy and proves existence of the fixed-$\beta$ axial limit
  $\lim_{k \to \infty} k^{-1} \log f_\mu(k) = \log r_{\mathrm{edge}}(\nu_\beta)$ along
  $2(j+2)\times(2j+3)^3$ boxes with lower bound
  $r_{\mathrm{edge}}(\nu_\beta) \ge \frac{\beta^4}{16(64+\beta^4)} e^{-28\beta} \to 0$ as $\beta \to \infty$,
  explicitly leaving the weak-coupling limit $1 - r_{\mathrm{edge}}(\nu_\beta) \to 0$
  ($\lim_{\beta \to \infty} \xi_{\mathrm{axis}}(\beta) = \infty$) open (`ym/notes/neon-plaquettes.md`, §5.2).
  The present package addresses that weak-coupling limit quantitatively as
  $0 \le 1 - r_{\mathrm{edge}}(\mu) \le -\log r_{\mathrm{edge}}(\mu) \le K_N \beta^{-1/192}(\log \beta)^{35/32}$
  for **all $SU(N)$ ($N \ge 2$)** and arbitrary spatial side parities.
- [K. Osterwalder and E. Seiler, *Ann. Phys.* 110 (1978), 440–471](https://doi.org/10.1016/0003-4916(78)90039-8)
  establishes reflection positivity and strong-coupling ($\beta \ll 1$) cluster expansion decay.
- [S. Chatterjee, *J. Funct. Anal.* 271 (2016), 2944–3005, arXiv:1602.01222](https://arxiv.org/abs/1602.01222)
  computes the leading weak-coupling free energy of $U(N)$ lattice gauge theory without separated
  two-plaquette connected correlation lower bounds, while
  [S. Chatterjee, *Comm. Math. Phys.* 377 (2020), 607–643, arXiv:1811.09770](https://arxiv.org/abs/1811.09770)
  treats weak-coupling Wilson loops for **finite** gauge groups (where the decay rate diverges rather
  than vanishing as $\beta \to \infty$).
- [P. A. Faria da Veiga and M. O'Carroll, *Rep. Math. Phys.* 95 (2025), arXiv:2205.07376](https://arxiv.org/abs/2205.07376)
  proves multi-reflection **upper** bounds on scaled plaquette correlations and $r = 0$ coincidence
  scaling for $U(N)$, without separated $r \ge 1$ lower bounds or correlation-length divergence.
