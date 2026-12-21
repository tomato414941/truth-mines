# Three simultaneous neighbourhoods in three-color diagonal Ramsey bounds

[Main.lean](Main.lean) establishes that for every sufficiently large integer $k$,

$$R(k, k, k) \le \left\lfloor (118 / 5)^k \right\rfloor = \left\lfloor 23.6^k \right\rfloor.$$

[Question.lean](Question.lean) states the threshold `EventualThreeColorUpper (118 / 5)` directly in terms of the repository's symmetric multicolor Ramsey predicate `TruthMines.MulticolorRamsey.RamseyUpperBound (fun _ : Fin 3 ↦ k) n`.

## External baseline

- Erdős and Szekeres (1935): $R_3(k) \le 27^k$.
- [Balister, Bollobás, Campos, Griffiths, Hurley, Morris, Sahasrabudhe and Tiba](https://arxiv.org/abs/2410.17197v2), *J. Amer. Math. Soc.* **39** (2026), 765–780 (formalized in [`FordUniver/multicolorramsey`](https://github.com/FordUniver/multicolorramsey)): $R_r(k) \le r^{rk} \exp(-2^{-160r-12} k)$ for $k \ge 2^{200 r^{20}}$, lowering the three-color base $27$ by less than $10^{-147}$.
- [Narang and Tang](https://arxiv.org/abs/2607.25023v1), [Yang and Mao](https://arxiv.org/abs/2608.01962v2), and [Jo](https://arxiv.org/abs/2609.04596v1): asymptotic bounds as $r \to \infty$ with unspecified small absolute constants.
- [Kim and Liu](https://arxiv.org/abs/2612.22375v1) (14 December 2026, Theorem 1.2): $R_3(k) \le 24.24^k$ via three levels of one-color weighted book induction.
- [Müller](https://isitsolved.com/journal/2612.01531/explicit-diagonal-ramsey-bounds-for-three-four-and-five) (15 December 2026, Theorem 3): $R_3(k) \le 24.10^k$ via one-color weighted book induction combined with retained-set descent.

All previous explicit three-color bounds tracked a weighted common neighbourhood in only one color at a time.

## Proof architecture

Let $S = V(K_n)$ be an avoiding symmetric $3$-coloring for $(k, k, k)$, and fix the normalized degree cutoff $p_{\mathrm{hi}} = 353 / 1000 = 0.353$. We partition the vertices of $S$ at $(k, k, k)$ without taking off-diagonal greedy steps:

1. **Level-2 off-diagonal terminal bound (`OneColor.lean`).** Reusing the one-color weighted incidence bound (`TruthMines.DiagonalRamsey.Moves`, `Tradeoff`, and `Rates`) with two-term Hölder subadditivity across the two non-active color steps ($h_1^{1-s} q_1^s + h_2^{1-s} q_2^s \le \mu^{1-s} (q_1 + q_2)^s$ for $h_1 + h_2 \le \mu$), two levels ($s = 1$ at $p_1 = 0.59, w_1 = 2.39$ and $s = 2$ at $p_2 = 0.41, w_2 = 0.57$) give a uniform constant $C_2$ such that $R(i, k, k) \le C_2 B_2^k T_2^{-i}$ for all $i, k \ge 1$ with $T_2 = 0.1799$, $B_2 = 5.3635$.
2. **High single-color degree branch (`OneColor.lean`).** If at least $n / 2$ vertices of $S$ have maximum color degree at least $p_{\mathrm{hi}} n$, pigeonhole yields a color $c_*$ and a subset $X \subseteq S$ of size $|X| \ge n / 6$ in which every vertex sends at least $p_{\mathrm{hi}} n$ edges of color $c_*$ into $Y = S$. Applying the one-color two-set weighted induction to $(X, S)$ at density $p_{\mathrm{hi}} = 0.353$ (`w = 0.32, μ = 0.60, λ = 0.1794 ≤ T_2`) yields $n \le O(23.52^k)$.
3. **Three simultaneous weighted common neighbourhoods (`TripleEnclosure.lean`, `TripleResponse.lean`, `TripleDescent.lean`).** Otherwise at least $n / 2$ vertices of $S$ have all three normalized color degrees in $\Delta(0.353) = \{(d_0, d_1, d_2) : d_0 + d_1 + d_2 = 1 - 1/n,\ d_c \le 0.353\}$. We optimize the joint functional $(\delta_0 \delta_1 \delta_2)^H \sum_{i \in X} \prod_{c=0}^2 (A_c.\mathrm{part}\, H\, i)$ over three `TruthMines.DiagonalRamsey.Twin.Layer` instances initialized at $Y_0 = Y_1 = Y_2 = S$.
   - Throughout the descent, each $Y_c \subseteq S$ shrinks only on color-$c$ steps, so $Y_c$ always avoids $K_k$ in both non-active colors and obeys the Level-2 terminal bound $R(i_c, k, k) \le C_2 B_2^k T_2^{-i_c}$.
   - On $[-1024, 1024]^3$, we use the symmetric degree-18 Schur–Gram polynomial
     $$P_3(x_0, x_1, x_2) = C_0 + A_0 s + B_0 (1 + w_p s)^{16} e_2, \qquad s = x_0 + x_1 + x_2,\quad e_2 = x_0 x_1 + x_1 x_2 + x_2 x_0.$$
     Since $(x_1 - x_2)^2 \ge 0$, we have $e_2 \le \frac{1}{3} s^2 - \frac{3}{4} d_0^2$ with $d_0 = x_0 - s/3$, while on a color-$0$ edge the main response $\exp(x_0 + \theta(x_1 + x_2)) = \exp(\frac{1+2\theta}{3} s + (1-\theta) d_0)$ and the two unrestricted negative-tilt guards $10^{-11} \exp(-0.19 s)$ and $10^{-11} \exp(-0.19 x_0)$ depend only on $(s, d_0)$, collapsing the 3D compact verification to 1D rational quadratic discriminant checks over $s \in [-3072, 3072]$. Outside $[-1024, 1024]^3$, six single-layer $\pm 1 / -0.19$ tests dominate degree $18$.
4. **Single-vertex simplex reduction ([Simplex.lean](Simplex.lean)).** Both $-\log p$ and `charge p θ` are decreasing and convex on $(0, 1)$, so the symmetric three-move price sum across the entire simplex $\Delta(0.353)$ (with pigeonhole mesh slack $S_{\min} = 0.9993$) is bounded by its value at the single extreme vertex $(0.353, 0.353, 0.2933)$, yielding $n \le O(23.583^k) < (118/5)^k$ for large $k$.
