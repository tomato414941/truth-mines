# Maynard–Tao Multi-Body Sieve Variational Theory (`TruthMines.MaynardMultiBodySieve`)

This directory develops general infinite-dimensional dual upper-bound reductions, pure-kernel small-dimension bounds, and multi-body correlation lower-bound reductions for the Maynard–Tao $k$-tuple sieve constant `standardMaynardConstant N` ($M_k$ with $k = N + 1$ on `standardSimplex (N + 1)`), building on `TruthMines.TwinPrimeActiveTubeBounds`.

## Context and Prior Art

- **D. H. J. Polymath (Polymath8b, 2014)**, *Variants of the Selberg sieve, and bounded intervals containing many primes*, Res. Math. Sci. **1**:12 ([arXiv:1407.4897](https://arxiv.org/pdf/1407.4897)):
  - Corollary 6.4 proves the general upper bound $M_k \le \frac{k}{k-1}\log k$ (giving $2\log 2 \approx 1.386294$ at $k = 2$ and $\frac{53}{52}\log 53 \approx 4.046644$ at $k = 53$).
  - Table 3 (p. 60) establishes symmetric polynomial lower bounds $M_2 \ge 1.38593$, $M_3 \ge 1.64644$, $M_{53} \ge 3.98621$, and $M_{54} \ge 4.00223$ (giving the unconditional bounded-gap threshold $m = 1$ at $k = 54$, $H_1 \le 246$), while Footnote 2 notes that whether $M_{53}$ exceeds $4$ remains open.
- **Paweł Lewulis (2026)**, *Clusters of primes revisited* ([arXiv:2610.41113](https://arxiv.org/abs/2610.41113)):
  - Introduces a single-channel polynomial-collar rational family $(1 - P_1(t)) / \prod_{i=1}^k (1 + A t_i)$ (`modes = []` in our parameterization), obtaining $M_{53} \ge 3.99017$ and $M_{54} \ge 4.00723$ at collar degree $\le 4$ (Table 1, p. 3), and $M_k \ge \log k - 0.273572 + o(1)$ at degree $\le 20$ (Theorem 3, p. 4).

## Modules and Main Results

- `SubsimplexDefect.lean`:
  - Formalizes `polymathWeight`, `subsimplexDefect`, and the general $(N + 1)$-dimensional proof `standardMaynardConstant_le_polymath` of Polymath8b Corollary 6.4 ($M_k \le \frac{k}{k-1}\log k$ for all $k \ge 2$).
  - Proves the exact slice-averaging telescoping identity `subsimplexDefect_step_eq` and coercivity propagation `standardMaynardConstant_le_of_subsimplexDefect` from any $(m + 1)$-dimensional face ($m \le N$) up to full dimension $N + 1$.
  - Proves the infinite-dimensional pointwise dual-weight theorems `subsimplexDefect_ge_of_dualWeights` and `standardMaynardConstant_le_of_subsimplexDualWeights`: any strictly positive continuous dual weight profile $G_i > 0$ on $R_{m+1}$ with marginal upper bounds $\int G_i \le M_i$ and $\sum_i M_i(s_i)/G_i(x) \le W_{N,m}(x) - \gamma$ certifies $M_{N+1} \le \frac{N+1}{N}\log(N+1) - \gamma$ over the full infinite-dimensional admissible $L^2$ class (eliminating any finite-basis Rayleigh–Ritz truncation gap).
- `PolymathUpperBoundK2.lean`:
  - Pure Lean 4 kernel proof (no external certificate) of `standardMaynardConstant_one_le_693_div_500` and `standardMaynardConstant_one_lt_polymath_bound`:
    $$M_2 \le \frac{693}{500} = 1.386 < 2 \log 2,$$
    strictly improving on Polymath8b Corollary 6.4 at $k = 2$ via a positive degree-4 Bernstein dual profile and an exact degree-10 rational Padé lower bound on $\log 2$.
- `Subsimplex53Reduction.lean`:
  - Embeds the concrete 29-term 2D rational/polynomial dual profile `subsimplex53DualG` and proves its exact closed-form 1D marginal fiber integral `marginalFiberIntegral_subsimplex53DualG`, reducing $M_{53} \le \frac{53}{52}\log 53 - \frac{1}{10000}$ (`standardMaynardConstant_52_le_of_pointwiseCert`) to the finite 2D pointwise inequality `Subsimplex52PointwiseCert` discharged by `certificates/maynard-multibody-sieve` (`subsimplex-defect-53`).
- `MultiBodyCorrelations.lean`:
  - Formalizes the $R$-body rational power-sum sieve family `multiBodyTrial`, pairing polynomial collar powers $(1 - \sum t_i)^d$ with products of power-sum moments $S_m(t) = \sum_{i=1}^k (1 + A t_i)^{-m}$ over the base product weight $\prod_{i=1}^k (1 + A t_i)^{-1}$ (reducing to the single-channel polynomial-collar rational family when `modes = []`), along with admissibility (`standardMaynardConstant_ge_multiBodyTrial`) and exact closed-form 1D rational collar integration recurrences (`rationalCollarKernel_*`).
- `MultiBodyLowerBounds.lean`:
  - Proves the exact quadratic Rayleigh expansion lemmas `standardSimplexEnergy_add_smul` and `standardMarginalEnergy_zero_add_smul` and the general first-variation strict improvement theorem `standardMaynardConstant_gt_of_firstVariation`: whenever a symmetric continuous perturbation $H$ (such as a multi-body rational power-sum mode) has non-vanishing first variation $(k+1)\langle F, H\rangle_{J_0} - \lambda_0 \langle F, H\rangle_{I_{k+1}} \ne 0$ at a base trial $F$, $M_{k+1} > \lambda_0$.
  - Embeds the concrete $k = 53$ ($N = 52$, $A = 175$) 4-body rational trial `multiBody53Trial` verbatim in Lean and proves `standardMaynardConstant_52_gt_39968_div_10000` ($M_{53} > 3.9968$, improving on $3.98621$ in Polymath8b Table 3 and $3.99017$ in Lewulis Table 1) from `MultiBody53EnergyCert`, discharged by `certificates/maynard-multibody-sieve` (`multibody-lower-53`).
