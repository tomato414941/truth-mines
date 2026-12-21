# Weak-Coupling Axial Real-Trace Plaquette Decay-Rate Vanishing and Extended-Real Correlation-Length Divergence in Periodic 4D `SU(N)` Lattice Gauge Theory

**Scope.** This package formalizes a periodic, real-trace, coordinate-axis weak-coupling theorem for
elementary-plaquette connected correlations in four-dimensional compact `SU(N)` (`N ≥ 2`) Wilson
lattice gauge theory, providing partial progress on
[Sourav Chatterjee, *Yang–Mills for probabilists*, Problem 5.1(ii), p. 9](https://arxiv.org/abs/1803.01950).

For `N ≥ 2`, inverse coupling `β > 0` in the normalized action
$$S_W(\beta, U) = \beta \sum_{p} \Bigl(1 - \frac{1}{N}\operatorname{Re}\operatorname{Tr} U_p\Bigr)$$
(so $\beta = 2 \beta_{\mathrm{Ch}}$ for $SU(2)$ relative to the unnormalized trace action), and any
weak subsequential infinite-volume limit $\mu$ (`IsEvenTimePeriodicLimit N β μ`) of finite periodic
4D tori $(\mathbb{Z}/L_{k,0}\mathbb{Z})\times\cdots\times(\mathbb{Z}/L_{k,3}\mathbb{Z})$ with even
temporal extent $L_{k,0} = 2 M_k$ and $L_{k,\nu} \to \infty$ (with **no parity restriction** on the
spatial side lengths $L_{k,1}, L_{k,2}, L_{k,3}$; non-vacuity witnessed unconditionally by
`exists_evenTimePeriodicLimit` in [PeriodicInfiniteVolumeLimit.lean](PeriodicInfiniteVolumeLimit.lean)),
let
$$B_x(\omega) = \beta\Bigl(1 - \frac{1}{N}\operatorname{Re}\operatorname{Tr} U_{x,12}(\omega)\Bigr),
\qquad C_\mu(r) = \operatorname{Cov}_\mu(B_0, B_{r e_0}) \quad (r \in \mathbb{N}).$$

The main theorems in [Main.lean](Main.lean) establish (with zero `sorry` and only standard Lean
axioms `[propext, Classical.choice, Quot.sound]`):
1. **Strict positivity, exact axial decay limit, and weak-coupling upper bound**
   (`plaquetteAxialCorrelator_pos_and_decayRate_le` in [Main.lean](Main.lean)):
   there exist $\beta_1(N) > 1$ and $K_N > 0$ such that for every $\beta \ge \beta_1(N)$ and every
   `IsEvenTimePeriodicLimit N β μ`,
   - $C_\mu(r) > 0$ for all $r \in \mathbb{N}$ and $C_\mu(r)^2 \le C_\mu(r-1) C_\mu(r+1)$ for all $r \ge 1$;
   - $r \mapsto C_\mu(r+1)/C_\mu(r)$ is monotone non-decreasing with limit $r_{\mathrm{edge}}(\mu) \in (0, 1]$;
   - $\lim_{r \to \infty} -\frac{\log C_\mu(r)}{r} = M_\mu := -\log r_{\mathrm{edge}}(\mu)$;
   - $0 \le 1 - r_{\mathrm{edge}}(\mu) \le M_\mu \le K_N \, \beta^{-1/384} (\log \beta)^{35/32}$
     (a qualitative divergence bound via mesoscopic tile coupling and $C_\mu(0) \le 4\beta^2$, not a
     sharp asymptotic exponent).
2. **Uniform weak-coupling vanishing of the axial decay rate and divergence of the extended-real axial correlation length**
   (`plaquetteAxialDecayRate_uniform_tendsto_zero`, `axialCorrelationLengthENN`,
   `axialCorrelationLengthENN_one`, `plaquetteAxialCorrelationLengthENN_uniform_tendsto_top` in
   [Main.lean](Main.lean)):
   $\lim_{\beta \to \infty} \sup_{\mu} M_\mu = 0$ uniformly over all `IsEvenTimePeriodicLimit N β μ`,
   and defining the extended-nonnegative-real axial correlation length
   $$\xi_{\mathrm{axis}}(\mu) := \bigl(\operatorname{ofReal}(-\log r_{\mathrm{edge}}(\mu))\bigr)^{-1} \in [0, \infty]$$
   (`axialCorrelationLengthENN r_edge : ℝ≥0∞`, where $0^{-1} = \top$), for every threshold
   $M \in \mathbb{R}_{\ge 0}$ there exists $B > 1$ such that $\xi_{\mathrm{axis}}(\mu) > M$ for all
   $\beta \ge B$ and all `IsEvenTimePeriodicLimit N β μ` (including $r_{\mathrm{edge}}(\mu) = 1$,
   where $\xi_{\mathrm{axis}}(\mu) = \top$).

**Distinctions from Chatterjee's general Problem 5.1 and explicit non-claims.** In
[arXiv:1803.01950](https://arxiv.org/abs/1803.01950) (pp. 4, 8–9), Chatterjee formulates Problem 5.1
for general compact matrix gauge groups, full complex Wilson-loop traces $\operatorname{Tr}(U_\gamma)$,
and limits of finite hypercubes. The theorems here cover a periodic, real-trace, coordinate-axis
`SU(N)` ($N \ge 2$) elementary-plaquette variant:
- For $N \ge 3$, the real-trace observable $\beta(1 - \frac{1}{N}\operatorname{Re}\operatorname{Tr} U_p)$
  differs from the full complex trace $\operatorname{Tr} U_p$, and general non-plaquette Wilson loops
  are not treated.
- Infinite-volume states are subsequential weak limits of even-time **periodic 4D tori**
  (`IsEvenTimePeriodicLimit`); no equivalence between periodic-torus limits and finite-cube
  boundary-condition limits is proved or claimed.
- Only compact `SU(N)` ($N \ge 2$) and displacements along a lattice coordinate axis (Euclidean time
  axis) are treated; off-axis Euclidean directions (where strong-coupling lattice anisotropy breaks a
  single isotropic radial rate) are not covered.
- No positive fixed-$\beta$ lower bound $M_\mu > 0$ ($\xi_{\mathrm{axis}}(\mu) < \top$) is proved at
  weak coupling (allowing $M_\mu = 0$ at finite lattice spacing, mapped to $\xi_{\mathrm{axis}}(\mu) = \top$),
  and no continuum four-dimensional Yang–Mills quantum field theory is constructed.

## Proof Architecture

- [SUNHaar.lean](SUNHaar.lean), [Lattice4DWilson.lean](Lattice4DWilson.lean),
  [TimeReflectionAction.lean](TimeReflectionAction.lean),
  [OSReflectionPositivity.lean](OSReflectionPositivity.lean),
  [TimeShiftAndZeroSlice.lean](TimeShiftAndZeroSlice.lean),
  [SliceCorrelatorHankel.lean](SliceCorrelatorHankel.lean),
  [LinkReflectionPositivity.lean](LinkReflectionPositivity.lean):
  compact `SU(N)` bi-invariant probability Haar measure, 4D periodic Wilson Gibbs expectations, and
  site- plus link-hyperplane Osterwalder–Seiler reflection positivity yielding finite-torus all-time
  non-negativity, unit-step monotonicity, and unit-step log-convexity requiring only even temporal
  extent $L_0 = 2 M$.
- [PeriodicInfiniteVolumeLimit.lean](PeriodicInfiniteVolumeLimit.lean):
  sequential Prokhorov compactness on `(ℤ⁴ × Fin 4) → SU(N)`, non-vacuity witness
  `exists_evenTimePeriodicLimit`, infinite-volume transfer of OS unit-step log-convexity, and the
  mesoscopic-to-asymptotic propagation theorem `logConvex_antitone_pos_and_rate_le`
  ($C(r_*) > 0 \implies \forall r, C(r) > 0$ and $-\log r_{\mathrm{edge}} \le r_*^{-1}\log(C(0)/C(r_*))$).
- [FreeMaxwellPlaquetteCovariance.lean](FreeMaxwellPlaquetteCovariance.lean) and
  [TileMaxwellComparison.lean](TileMaxwellComparison.lean):
  finite-box orthogonal projection `boxMaxwellProj m` onto $\operatorname{im}(d_B)$, infinite-volume
  4D Fourier Maxwell operator `infMaxwellBoxOp m` restricted to `BoxPlaquette m`, positive-semidefinite
  projection domination $0 \preceq Q_\infty \preceq P_B$, $O(n^3)$ boundary Euler trace-deficit bound
  $(|E_B| - |V_B| + 1) - |P_B|/2 \le 16 n^3 + 1$, Cauchy–Schwarz averaged Wick comparison
  `sum_wick_boxMaxwellProj_ge`, and the non-asymptotic free Maxwell lower bounds $g(r) \ge c_0 r^{-4}$
  and $\frac{N^2 - 1}{2} g(r)^2 \ge c_N r^{-8}$ for all $N \ge 2$, $r \ge 1$.
- [PlaquetteLinearization.lean](PlaquetteLinearization.lean) and
  [SUNLieChartAndHaar.lean](SUNLieChartAndHaar.lean):
  orthonormal real $\mathfrak{su}(N)$ basis, determinant-$1$ exponential chart around $1 \in SU(N)$,
  local Haar Jacobian $j(x) = 1 + O(\|x\|^2)$ and metric small-ball Haar lower bounds, and
  non-asymptotic four-exponential plaquette linearization bounds.
- [GaussianMomentsAndWick.lean](GaussianMomentsAndWick.lean) and
  [GaussianTransportation.lean](GaussianTransportation.lean):
  exact multi-color Gaussian quadratic Wick covariance identity, full connected-covariance
  perturbation bound `covariance_ge_wick_sub_of_l2Coupling` (controlling both uncentered product and
  subtracted one-point expectations under an $L^2$ coupling), Knothe–Rosenblatt `2 Ent` transport
  bound (`integral_normSq_knotheTransport_sub_le`) for continuous densities bounded strictly away
  from zero and above, and the exported exact-marginal relaxed `2 Ent + 1` Gaussian transport
  coupling (`stdNormalPi_talagrand_T2_coupling`, carrying an additive `+ 1` slack unlike standard
  general Talagrand $T_2(1)$) for continuous non-negative compactly supported densities.
- [TileTreeGaugeAndEntropy.lean](TileTreeGaugeAndEntropy.lean) and
  [TileEntropyAndGaussianCoupling.lean](TileEntropyAndGaussianCoupling.lean):
  4D periodic torus partition into mesoscopic boxes of side scale $n = \lfloor \beta^{1/24}\rfloor$,
  coordinate-ordered spanning-forest gauge fixing, cross-tile partition-function ratio, multi-tile
  relative-entropy subadditivity, good-tile Gaussian $L^2$ plaquette coupling (absorbing the `+ 1`
  slack from `stdNormalPi_talagrand_T2_coupling` into $O(n^3 \log \beta)$), and the finite-torus
  connected covariance lower bound `wilsonPeriodic_mesoscopic_plaquetteCovariance_lowerBound`:
  $$C_{N, L, \beta}(r) \ge \frac{c_{\mathrm{cov}}}{r^8} - C_{\mathrm{err}} \, \beta^{-1/48} (\log \beta)^{3/4}.$$
- [Main.lean](Main.lean):
  transfers the mesoscopic lower bound to every `IsEvenTimePeriodicLimit N β μ`, chooses the
  mesoscopic test separation $r_*(\beta) = \lfloor \kappa \beta^{1/384}(\log \beta)^{-3/32}\rfloor$,
  and proves the decay-rate vanishing and extended-real correlation-length divergence theorems.

## Relation to External Literature and Formalizations

- [Sourav Chatterjee, *Yang–Mills for probabilists*, arXiv:1803.01950](https://arxiv.org/abs/1803.01950)
  (Problem 5.1, pp. 4, 8–9) poses (i) existence of the infinite-volume connected Wilson-loop /
  plaquette exponential decay rate $1/\xi(\beta) \in (0, \infty)$ and (ii) weak-coupling divergence
  $\lim_{\beta \to \infty} \xi(\beta) = \infty$. This package advances Problem 5.1(ii) in the
  periodic, real-trace, coordinate-axis elementary-plaquette `SU(N)` ($N \ge 2$) setting described above.
- [adambetka2/mathematics PR #22](https://github.com/adambetka2/mathematics/pull/22) formalizes for
  **$SU(2)$ ($N = 2$)** a strong-coupling refutation of the literal isotropic radial limit via
  lattice anisotropy and proves existence of the fixed-$\beta$ axial limit
  $\lim_{k \to \infty} k^{-1} \log f_\mu(k) = \log r_{\mathrm{edge}}(\nu_\beta)$ along
  $2(j+2)\times(2j+3)^3$ periodic boxes with lower bound
  $r_{\mathrm{edge}}(\nu_\beta) \ge \frac{\beta^4}{16(64+\beta^4)} e^{-28\beta} \to 0$ as $\beta \to \infty$,
  explicitly leaving the weak-coupling limit $1 - r_{\mathrm{edge}}(\nu_\beta) \to 0$
  ($\lim_{\beta \to \infty} \xi_{\mathrm{axis}}(\beta) = \infty$) open (`ym/notes/neon-plaquettes.md`, §5.2).
  The present package proves that weak-coupling limit quantitatively as
  $0 \le 1 - r_{\mathrm{edge}}(\mu) \le -\log r_{\mathrm{edge}}(\mu) \le K_N \beta^{-1/384}(\log \beta)^{35/32}$
  and $\xi_{\mathrm{axis}}(\mu) \to \top$ in $\mathbb{R}_{\ge 0,\infty}$ for **all $SU(N)$ ($N \ge 2$)**
  and arbitrary spatial side parities.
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
