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
($\rho_{4, 2} = \frac{2}{\sqrt{3}}$), the codimension-two conjectures for $n \ge 5$ and Sendov's
Conjecture 4 (collapsed-derivative extremals) for $n \ge 5$ remained open (alongside general degree
monotonicity $\rho_{n+1, s} \le \rho_{n, s}$ in Conjecture 5).

Building directly on `TruthMines.HigherDerivativeSendovAsymptotics`, this package **affirmatively
resolves Sendov's odd-degree codimension-two conjecture for all odd $n = 2m + 1 \ge 5$** (uniformly
including the classical cubic value $\rho_{3, 1} = 1$ at $m = 1$) **with complete extremal
classification**, establishes the universal codimension-two upper bound
$\rho_{n, n - 2} \le \frac{2(n - 1)}{n + 1}$ for all $n \ge 3$ (with $\rho_{s+2, s} < \rho_{s+1, s}$
for all $s \ge 2$ as a direct corollary), and **disproves Sendov's even-degree codimension-two
conjecture for every even degree $n = 2m + 2 \ge 6$** via a closed-form chiral three-point
unit-circle family.

## Main Verified Results

* **Affirmative Resolution of Sendov's Odd-Degree Codimension-2 Conjecture & Full Extremal Classification**
  (`CodimensionTwoUpperBound.lean`, `sendovNormalizedRadius_odd_codimTwo_eq`,
  `odd_codimTwo_extremal_iff`, `odd_codimTwo_conjecture_four`; `Questions.lean`,
  `sendovOddCodimensionTwoConjecture_proved`):
  For every $m \ge 1$ ($n = 2m + 1 \ge 3$; Sendov's conjecture covers $m \ge 2$, while $m = 1$ is
  the classical cubic case $\rho_{3, 1} = 1$),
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
  `sendovEvenCodimensionTwoConjecture_disproved`,
  `higherDerivativeSendovCodimensionTwoStructure_proved`):
  Placing multiplicities $(1, m, m + 1)$ (pairwise distinct for $m \ge 2$, and $(1, 1, 2)$ at
  $m = 1$) on the unit circle via
  $$p_{2m+2}(z) \;=\; (z - 1)\bigl(z - \omega_1(m)\bigr)^m \bigl(z - \omega_2(m)\bigr)^{m + 1} \in P_{2m + 2}$$
  yields a collapsed $(2m)$-th derivative at $\zeta_0(m)$ with deviation
  $|1 - \zeta_0(m)| = 2\sqrt{\frac{m}{m + 2}}$ at root $1$, establishing the two-sided sandwich
  $2\sqrt{\frac{m}{m + 2}} \le \rho_{2m + 2, 2m} < \frac{2(2m + 1)}{2m + 3}$ for all $m \ge 1$
  (matching Ismoilov–Li–Rakhimov–Tan Theorem B, $\rho_{4, 2} = \frac{2}{\sqrt{3}}$, at $m = 1$)
  and strict refutation of Sendov's conjectured value for **every** even $n = 2m + 2 \ge 6$ ($m \ge 2$):
  $$1 + \sqrt{\frac{(n - 2)(n - 4)}{n(n + 2)}} \;<\; 2\sqrt{\frac{m}{m + 2}} \;=\; \sqrt{\frac{4(n - 2)}{n + 2}} \;\le\; \rho_{2m + 2, 2m} \;<\; \frac{2(2m + 1)}{2m + 3}.$$
* **Universal Codimension-2 Upper Bound & One-Step Corollary**
  (`CodimensionTwoUpperBound.lean`, `sendovNormalizedRadius_codimTwo_le`,
  `sendovNormalizedRadius_codimTwo_lt_codimOne`):
  For every $n \ge 3$, $\rho_{n, n - 2} \le \frac{2(n - 1)}{n + 1}$. Combined with the classical
  codimension-one value $\rho_{s + 1, s} = \frac{2s}{s + 1}$ (`sendovNormalizedRadius_codimOne_eq`),
  this gives the one-step inequality $\rho_{s + 2, s} \le \frac{2(s + 1)}{s + 3} < \frac{2s}{s + 1} = \rho_{s + 1, s}$
  for every $s \ge 2$ (general degree monotonicity $\rho_{n+1, s} \le \rho_{n, s}$ in Sendov's
  Conjecture 5 remains open in `HigherDerivativeSendovAsymptotics/Questions.lean`).

## Module Structure

* `CodimensionTwoUpperBound.lean` — Top-three power-sum coefficient formulas, universal
  enclosing-radius theorem and equality rigidity for all $n \ge 3$, affirmative resolution and
  extremal classification for all odd $n = 2m + 1$, one-step $\rho_{s+2, s} < \rho_{s+1, s}$
  corollary, and compact attainment with strict even-degree upper gap.
* `ChiralEvenDisproof.lean` — Closed-form chiral three-point unit-circle family `chiralEvenPoly m`,
  minimal-enclosing-disk certification, collapsed $(2m)$-th derivative, two-sided even-degree
  sandwich, and disproof of Sendov's 2002 even-degree codimension-two conjecture for every even
  $n \ge 6$.
* `Questions.lean` — `@[open_question]` frontier registrations for the settled theorems, the
  disproved even-degree conjecture, and the remaining sharp even-degree conjecture.
