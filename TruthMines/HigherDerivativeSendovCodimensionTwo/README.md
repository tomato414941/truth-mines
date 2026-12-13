# Higher-Derivative Sendov Codimension-Two Conjectures (Odd-Degree Resolution & Chiral Even-Degree Disproof)

## Overview

In §3.2.4 (*"Deviation of $A(p)$ from $A(p^{(n-2)})$"*, Lemma 7 and the conjecture immediately
following it, p. 299) of his 2002 survey on higher-derivative generalizations of his 1958
critical-point conjecture (Blagovest Sendov, *"Generalization of a Conjecture in the Geometry of
Polynomials"*, *Serdica Math. J.* **28** (2002), 283–304; see also Rumen Uluchev, *"On a Conjecture
of Polynomial Zeros"*, *Constructive Theory of Functions, Varna 2002* (2003), pp. 440–445), Sendov
studied the codimension-two extremal radius
$$\rho_{n, n - 2} \;=\; \sup_{p \in P_n} \max_{p(a) = 0} \min_{p^{(n - 2)}(\zeta) = 0} |a - \zeta|$$
over degree-$n$ complex polynomials whose minimal enclosing zero disk is $\overline{\mathbb{D}} = D(0, 1)$,
and conjectured that for all $n \ge 5$:
$$\rho_{n, n - 2} \;\stackrel{?}{=}\; \begin{cases} \dfrac{2(n - 1)}{n + 1} & \text{for } n \text{ odd}, \\[1.5ex] 1 + \sqrt{\dfrac{(n - 2)(n - 4)}{n(n + 2)}} & \text{for } n \text{ even}. \end{cases}$$

While Ismoilov, Li, Rakhimov, and Tan (`arXiv:2611.23039`, November 17, 2026) resolved Sendov's
uniform Conjecture 3 ($\rho_{n, s} \le \frac{2s}{s + 1}$) and quartic Conjecture 8
($\rho_{4, 2} = \frac{2}{\sqrt{3}}$), the codimension-two conjectures for $n \ge 5$, Sendov's
Conjecture 4 (collapsed-derivative extremals) for $n \ge 5$, and the degree-monotonicity part of
Sendov's Conjecture 5 ($\rho_{n+1, s} \le \rho_{n, s}$) remained open.

Building on the Apache-2.0 Laguerre polar-derivative and Grace–Szegő apolarity modules adapted in
`TruthMines/Core/Analysis/Polynomial/{PolarDerivative,GraceSzego}.lean` (from
`google-deepmind/formal-papers`, commit `6fbdced1`), this package **affirmatively resolves Sendov's
odd-degree codimension-two conjecture for all odd $n = 2m + 1 \ge 3$ with complete extremal
classification** (and derives the universal codimension-two upper bound
$\rho_{n, n - 2} \le \frac{2(n - 1)}{n + 1}$ for all $n \ge 3$, yielding the first strict
degree-monotonicity step $\rho_{s+2, s} < \rho_{s+1, s}$ of Conjecture 5 as a corollary for all
$s \ge 2$), and **disproves Sendov's even-degree codimension-two conjecture for every even degree
$n = 2m + 2 \ge 6$** via a closed-form chiral three-point unit-circle family, using Szegő binomial
composition and Laguerre polar-derivative multiplicity disks to certify full root-by-root deviation maxima.

## Main Verified Results

* **Affirmative Resolution of Sendov's Odd-Degree Codimension-2 Conjecture & Full Extremal Classification**
  (`CodimensionTwoUpperBound.lean`, `sendovNormalizedRadius_odd_codimTwo_eq`,
  `odd_codimTwo_extremal_iff`, `odd_codimTwo_conjecture_four`):
  For every $m \ge 1$ ($n = 2m + 1 \ge 3$),
  $$\rho_{2m + 1, 2m - 1} \;=\; \frac{2m}{m + 1} \;=\; \frac{2(n - 1)}{n + 1},$$
  and a degree-$(2m + 1)$ unit-disk polynomial $p$ with root $a$ attains $\frac{2m}{m + 1}$ if and
  only if $|a| = 1$ and
  $$p(z) \;=\; c\,(z - a)\!\left(z^2 + \frac{2m}{m + 1}\,a z + a^2\right)^m \qquad (c \ne 0),$$
  whose $(2m - 1)$-st derivative collapses to $c\,\frac{(2m + 1)!}{2}\bigl(z + \frac{m - 1}{m + 1} a\bigr)^2$
  (`odd_codimTwo_conjecture_four`, confirming the odd codimension-two specialization of Sendov's
  Conjecture 4).
* **Complete Disproof of Sendov's Even-Degree Codimension-2 Conjecture for All Even $n \ge 6$**
  (`ChiralEvenDisproof.lean`, `isSendovMinimalDiskPoly_chiralEvenPoly`,
  `chiralEvenPoly_collapsed_deriv_and_dist`, `sendov_even_codimTwo_conjecture_false_for_all_ge_six`,
  `sendovNormalizedRadius_even_codimTwo_sandwich`; `Questions.lean`,
  `sendovEvenCodimensionTwoConjecture_disproved`):
  Because $(1, m, m + 1)$ are pairwise distinct for $m \ge 2$, breaking real-coefficient symmetry on
  the unit circle via
  $$p_{2m+2}(z) \;=\; (z - 1)\bigl(z - \omega_1(m)\bigr)^m \bigl(z - \omega_2(m)\bigr)^{m + 1} \in P_{2m + 2}$$
  yields a collapsed $(2m)$-th derivative at $\zeta_0(m)$ and strict inequality for **every** even
  $n = 2m + 2 \ge 6$ ($m \ge 2$):
  $$1 + \sqrt{\frac{(n - 2)(n - 4)}{n(n + 2)}} \;<\; 2\sqrt{\frac{m}{m + 2}} \;=\; \sqrt{\frac{4(n - 2)}{n + 2}} \;\le\; \rho_{2m + 2, 2m} \;<\; \frac{2(2m + 1)}{2m + 3}.$$
* **Universal Codimension-2 Upper Bound & First-Step Conjecture 5 Corollary**
  (`CodimensionTwoUpperBound.lean`, `sendovNormalizedRadius_codimTwo_le`,
  `sendovNormalizedRadius_codimTwo_lt_codimOne`):
  For every $n \ge 3$, $\rho_{n, n - 2} \le \frac{2(n - 1)}{n + 1}$. Combined with the classical
  codimension-one value $\rho_{s + 1, s} = \frac{2s}{s + 1}$ (`sendovNormalizedRadius_codimOne_eq`),
  this immediately gives the first strict degree-monotonicity step of Sendov's Conjecture 5 for
  every $s \ge 2$:
  $$\rho_{s + 2, s} \;\le\; \frac{2(s + 1)}{s + 3} \;<\; \frac{2s}{s + 1} \;=\; \rho_{s + 1, s}.$$
## Supporting Machinery (`PolarMultiplicityDisk.lean`)

To control the higher-multiplicity peripheral zeros $\omega_1(m)$ (multiplicity $m$) and
$\omega_2(m)$ (multiplicity $m + 1$) of `chiralEvenPoly m` without brute-force root-distance
algebra (`chiralEvenPoly_all_roots_deviation`) and to supply the codimension-one lower-bound
sharpness witness in `sendovNormalizedRadius_codimOne_eq` (via the $\nu = 1, n = s + 1$ case of
`meir_sharma_multiplicity_sharp`), `PolarMultiplicityDisk.lean` combines Szegő binomial
composition (`GraceSzego.lean`) with $\nu$-fold Laguerre polar-derivative reciprocal duality
(`PolarDerivative.lean`) to show that for all $1 \le \nu \le s < n$, any peripheral zero $a$
($|a| = 1$) of multiplicity $\ge \nu$ of a degree-$n$ unit-disk polynomial $p$ has a zero of
$p^{(s)}$ in $\overline{D}\!\left(\frac{\nu}{s + 1} a,\, 1 - \frac{\nu}{s + 1}\right)$
(distance $\le \frac{2(s + 1 - \nu)}{s + 1}$, attained at degree $n = s + 1$ for every
$1 \le \nu \le s$ by $p(z) = (z - 1)^\nu (z + 1)^{s + 1 - \nu}$ in `meir_sharma_multiplicity_sharp`).

## Module Structure

* `PolarMultiplicityDisk.lean` — Szegő binomial composition and Laguerre polar-derivative reciprocal
  duality for $(X^\nu G)^{(s)}$, arbitrary-multiplicity Meir–Sharma peripheral-zero disk theorem,
  and sharpness witnesses at degree $n = s + 1$.
* `CodimensionTwoUpperBound.lean` — Top-three power-sum coefficient formulas, universal
  enclosing-radius theorem and equality rigidity for
  all $n \ge 3$, affirmative resolution and extremal classification for all odd $n = 2m + 1$,
  first-step Conjecture 5 strict monotonicity, and compact attainment with strict even-degree gap.
* `ChiralEvenDisproof.lean` — Closed-form chiral three-point unit-circle family `chiralEvenPoly m`,
  minimal-enclosing-disk certification, collapsed $(2m)$-th derivative, and disproof of Sendov's
  2002 even-degree codimension-two conjecture for every even $n \ge 6$.
* `Questions.lean` — `@[open_question]` frontier registrations for the settled theorems, the
  disproved even-degree conjecture, and the remaining sharp even-degree conjecture.
