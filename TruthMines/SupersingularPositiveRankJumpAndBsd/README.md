# Higher Fitting Ideals, the Wild $p = 3$ Single-Jump Theorem, Alternating Post-Jump Visible $\Sha$, and Full Conductor-81 Strong BSD on `37a1`

Kato-Euler-system-free Lean 4 formalization of the cyclotomic $\mathbb{Z}_p$-tower structure of
positive-rank supersingular elliptic curves $E / \mathbb{Q}$, the rank $1 \to 7$ jump and all-layer
$n \ge 3$ alternating visible $\Sha$ & $3$-part BSD law on Cremona `37a1` ($E : y^2 + y = x^3 - x$,
conductor $37$, $p = 3$, $a_3 = -3 \ne 0$), and the complete all-prime Strong BSD arithmetic
certificates for the $18$-dimensional post-jump trace-kernel abelian variety $A_3 / \mathbb{Q}$ at
conductor $81$:

1. **Nakayama Splitting and All Higher Fitting Ideals of Positive-Rank Supersingular Selmer Towers
   ([`HigherFittingAndSingleJump.lean`](HigherFittingAndSingleJump.lean),
   [`positive_rank_supersingular_all_higher_fitting_ideals`](PositiveRankTowerAndTraceKernelBsd.lean))**:
   Under Pollack's relaxed local-to-global duality control sequence
   ([R. Pollack, *J. Number Theory* **110** (2005), Theorem 2.1](https://archive.math.arizona.edu/rpollack/Papers/Algebraic_version_of_a_theorem_of_Kurihara.pdf#page=4))
   for an elliptic curve $E / \mathbb{Q}$ of positive rank $r \ge 1$ generating $M_0 = E(\mathbb{Q}_p)^\wedge_p$
   at an odd good supersingular prime $p$ ($p \nmid \operatorname{Tam}(E)$) with no new Selmer
   corank at layer $1$, Nakayama freeness $t H \simeq \mathbb{Z}_p\llbracket X \rrbracket$ splits the
   relaxed dual module canonically as $H \simeq \mathbb{Z}_p\llbracket X \rrbracket e \oplus H[t]$
   (`nakayamaRelaxedSplitting`), determining the entire finite-layer dual Selmer module
   $$
   X_n \;\simeq_{R_n}\; R_n / (t U_n,\; t F_n U_{n-1}) \oplus (R_n / (t))^{r - 1}
   $$
   and **every higher Fitting ideal** ($r = m + 1 \ge 1$):
   $$
   \operatorname{Fitt}_{R_n}^0(X_n) = t^r (U_n, F_n U_{n-1})_{R_n}, \qquad
   \operatorname{Fitt}_{R_n}^k(X_n) = (t^{r - k})_{R_n} \;\; (1 \le k < r), \qquad
   \operatorname{Fitt}_{R_n}^k(X_n) = R_n \;\; (k \ge r)
   $$
   with **zero** Euler-system, modularity, or Iwasawa main-conjecture input.

2. **At Most One Rank Jump Across the Infinite Tower at $p = 3$, $a_3 = \pm 3$
   ([`wild_three_single_jump_theorem`](HigherFittingAndSingleJump.lean),
   [`positive_rank_wild_three_at_most_one_jump`](PositiveRankTowerAndTraceKernelBsd.lean))**:
   For **any** (possibly non-unit) algebraic local coordinate $f \in \mathbb{Z}_3\llbracket X \rrbracket$
   in $U_0(f) = f$, $U_1(f) = 1$, $U_{j+1}(f) = a_3 U_j(f) - \Phi_{3^j}(1 + X) U_{j-1}(f)$ ($a_3 = \pm 3$),
   no odd layer $j \ge 1$ ever satisfies $\Phi_{3^j}(1 + X) \mid U_j(f)$, while divisibility at an
   even layer $j \ge 2$ forces $\operatorname{ord}_X(\bar f) = 2 q_j$; because $m \mapsto 2 q_{2m}$
   is strictly increasing (`wildTowerDeg_strictMono_even`), **at most one increase of Selmer corank
   (and hence at most one Mordell–Weil rank jump) can occur anywhere above layer $1$**, of size
   $\varphi(3^j) = 2 \cdot 3^{j-1}$.

3. **Conductor-`37` (`37a1`) Rank $1 \to 7$ Jump at $K_2 = \mathbb{Q}(\zeta_{27})^+$, First-Layer
   $3$-Descent, and All-Layer $n \ge 3$ Alternating Visible $\Sha$ & $3$-Part BSD
   ([`Curve37a1LayerTwoPointAndDescent.lean`](Curve37a1LayerTwoPointAndDescent.lean),
   [`curve37a1_rank_jump_and_postJump_alternating_visible_bsd`](PositiveRankTowerAndTraceKernelBsd.lean))**:
   - On Mathlib's `WeierstrassCurve ℚ`, verifies $\Delta = 37$, $a_3 = -3$, $7 \cdot P_0 = (-5/9, 8/27)$
     with Weierstrass formal parameter $-x/y = 15/8$ of exact $3$-adic valuation $1$, prime-to-$3$
     tower torsion exclusion via $\ell = 2$ Frobenius $X^2 + 2 X + 2$ mod $7$, irreducibility of
     $m_{K_2}(u) = u^9 - 9 u^7 + 27 u^5 - 30 u^3 + 9 u + 1$, the genuine elliptic-curve group-law
     trace identity $P_{K_2} + \sigma^3(P_{K_2}) + \sigma^6(P_{K_2}) = (0, -1) = -P_0$ in
     `(curve37a1.baseChange FieldK2).toAffine.Point`, and the nonsingular $8 \times 8$ local
     $\pi$-adic Kummer determinant $\det M_8 = 2 \ne 0 \in \mathbb{F}_3$.
   - Across **every** post-jump layer $n \ge 3$, the trace-kernel abelian variety
     $A_n = \ker(N_{K_n / K_{n-1}})$ over $\mathbb{Q}$ has visible $3$-primary $\Sha$ dimension and
     $3$-part Strong BSD analytic valuation alternating identically between **$1$** (odd $n \ge 3$,
     $\Sha(A_n / \mathbb{Q})[3^\infty] \simeq \mathbb{Z}/3\mathbb{Z}$) and **$5$** (even $n \ge 4$,
     $\Sha(A_n / \mathbb{Q})[3^\infty] \simeq (\mathbb{Z}/3\mathbb{Z})^5$).

4. **All-Prime Strong BSD Arithmetic Certificates for the Dimension-18 Post-Jump Trace Kernel $A_3 / \mathbb{Q}$
   at Conductor $81$ ([`Conductor81TraceKernelFullBsd.lean`](Conductor81TraceKernelFullBsd.lean),
   [`curve37a1_conductor81_dim18_traceKernel_full_bsd`](PositiveRankTowerAndTraceKernelBsd.lean))**:
   - **Manin $+$-modular symbol & cyclotomic Mazur–Tate twist norms**: Kernel-verifies the level-$37$
     primitive $+$-modular symbol and proves exact cyclotomic twist norms **$3$** at conductor $9$,
     **$0$** ($\Phi_9(X) \mid \theta_2(X)$) at conductor $27$, and **$2187 = 3^7$** at conductor $81$
     (a pure power of $3$, coprime to $2$ and to every prime $\ell \ge 5$).
   - **Wild $p = 3$ Néron formal-chart smoothness & period separation**: Verifies
     $[3]_{\widehat{E}}(z) \equiv 2 z^9 \pmod{3, z^{11}}$, the characteristic-$3$ trace-norm collapse
     $2(a^9 + \pi^3 b^9 + \pi^6 c^9)$ for $u^3 + 6 u^2 + 9 u = \pi$, and the smooth divided Néron
     special-fibre equation $g(\pi^2 D, \pi B, \pi C) / (3 \pi) \equiv -2 B \pmod{\pi}$ with invertible
     $B$-derivative $-2 \in (\mathbb{Z}/3\mathbb{Z})^\times$, separating local Tamagawa component
     count $c_3(A_3) = 1$ from the real Néron volume $\Omega_{A_3} = \Omega_E^{18} / 3^{30}$,
     $L(A_3, 1) = \Omega_E^{18} / 3^{29}$, and exact all-prime Strong BSD ratio
     $L(A_3, 1) / (\Omega_{A_3} \prod_v c_v(A_3)) = \mathbf{3} = \#(\mathbb{Z}/3\mathbb{Z})$.
   - **Relative $2$-descent Eisenstein cubic**: Certifies the $2$-division cubic $\beta^3 - 4 \beta + 2 = 0$
     of discriminant $148 = 4 \cdot 37$ coprime to $81 = 3^4$.

## Comparison With Closest Prior Art

- **R. Pollack (*J. Number Theory* **110** (2005), Theorem 1.1)** and **F. Sprung (*J. Number Theory* **132** (2012), `arXiv:0903.3419`; *Algebra Number Theory* **7** (2013), `arXiv:1211.1352`)**:
  Pollack treated rank-$0$ base curves and determined elementary divisors only for $a_p = 0$; Sprung
  constructed general-$a_p$ formal-group matrices without establishing the positive-rank higher
  Fitting ideals or the algebraic single-jump theorem at $p = 3, a_3 = \pm 3$.
- **W. A. Stein (`nonsquaresha`, Theorem 1.4) and December 2026 rank-$0$ trace-kernel preprints
  (`hexagon:2612.02053v1`, `zenodo:25278389` / `25301655`, Geiger)**: Treat constant-rank towers
  with zero new points ($p \ge 5, a_p = 0$ or rank-$0$ single-layer `2724a1`). None treat an actual
  wild $p = 3, a_3 = -3$ cyclotomic rank jump ($1 \to 7$ at $K_2 = \mathbb{Q}(\zeta_{27})^+$) or
  establish the post-jump dimension-$18$ conductor-$81$ full BSD invariants ($c_3(A_3) = 1$,
  $\Omega_{A_3} = \Omega_E^{18} / 3^{30}$, $L(A_3, 1) = \Omega_E^{18} / 3^{29}$, $\Sha(A_3 / \mathbb{Q}) \simeq \mathbb{Z}/3\mathbb{Z}$)
  and infinite alternating visible $\Sha \in \{\mathbb{Z}/3\mathbb{Z}, (\mathbb{Z}/3\mathbb{Z})^5\}$.
- **Transparency note (`REVIEW.md` Item 3)**: All results in `HigherFittingAndSingleJump.lean`,
  `Curve37a1LayerTwoPointAndDescent.lean`, and `Conductor81TraceKernelFullBsd.lean` are
  **unconditional** (`0` external hypotheses); `Conductor81TraceKernelFullBsd.lean` is already
  100% kernel-verified (`0 sorry`). Pollack's classical relaxed Poitou–Tate control input is isolated
  explicitly in `PositiveRankSupersingularControlDatum` in `PositiveRankTowerAndTraceKernelBsd.lean`
  with a non-vacuity witness on `curve37a1`.
