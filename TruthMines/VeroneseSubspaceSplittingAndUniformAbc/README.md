# Effective Bounded-Radical Uniform `abc` Discriminant Excess (`TruthMines.VeroneseSubspaceSplittingAndUniformAbc`)

This package investigates the discriminant weight `(1 / [F : ℚ]) * log |discr F|` in degree-uniform
number-field formulations of the `abc` conjecture (Vojta 1987; Elkies 1991; Masser 2002; Győry 2008;
Alpöge's `AbcInequalityFields.lean`, December 2026).

## Module Layout

- `UniformAbcDiscriminantWeightAndSquareIndexExcess.lean`:
  - Formalizes Masser's extension-invariant ramified logarithmic radical `masserRamifiedLogRadical`
    and proves `logarithmicRadical x ≤ masserRamifiedLogRadical x`
    (`logarithmicRadical_le_masserRamifiedLogRadical`, Masser 2002, eq. (1.12)).
  - Constructs the all-degree monic integer polynomial family
    `squareIndexAbcPoly d m = X * (X - d * m)^(d - 1) + (-1)^d * (d - 1)^(d - 1)` (`d ≥ 2`), proves
    its `ℚ`-irreducibility for all `m ≥ 4 * (d - 1)^(d - 1) + 4` without Faltings's theorem
    (`irreducible_squareIndexAbcPoly`), and establishes its exact double-root Taylor factorization
    at `X = m` (`squareIndexAbcPoly_taylor_double_root`), producing an explicit algebraic integer
    `β = ((θ - m) * Q(θ)) / z ∈ 𝓞 F` whenever `z^2 ∣ (m^d - 1)` and dropping the field discriminant
    by `z^2` (`exists_squareIndex_bounded_radical_abc_witness`).
  - Evaluates at `m = 2^(dyadicLcmExp d (16^u))` and `z = oddPrimesProd (16^u)`, combining Euler's
    totient theorem modulo `q^2`, Chebyshev estimates on `θ(16^u)` and `ψ(16^u)`, and the imported
    unconditional field-uniform sub-exponential `abc` discriminant lower bound
    (`fieldUniformNumberFieldAbcDiscriminantPolynomial_proved`) to construct unbounded-discriminant
    witnesses (`|discr F| ≥ D_min`) with uniformly bounded ramified logarithmic radical
    `masserRamifiedLogRadical x ≤ log (2 * d * (d - 1))` and additive excess
    `absoluteLogHeight x - log |discr F| / d ≥ max ((1 / (20 * d)) * log log |discr F|, M)`
    (`exists_effective_bounded_radical_loglog_discriminant_excess`).
  - Uses finite-grid discreteness of bounded radicals (`radicals_mem_finite_log_grid`) to refute
    `κ_disc ≤ 1` (including `κ_disc = 1`) under any arbitrary penalty function `Φ : ℝ → ℝ` on either
    `masserRamifiedLogRadical` or `logarithmicRadical`
    (`not_degree_uniform_abc_le_unit_discriminant_weight_any_ramified_radical_fn`,
    `not_degree_uniform_abc_le_unit_discriminant_weight_any_radical_fn`), refutes
    `AlpogeSharpAbcInequalityAt d ε C` for all `d ≥ 2` and `ε ≤ 0`
    (`not_alpogeSharpAbcInequalityAt_of_nonpos_eps`), and separates the unconditional strict
    inclusion `admissibleDiscriminantWeights d ⊆ Set.Ioi 1`
    (`admissibleDiscriminantWeights_subset_Ioi_one`) from the conditional infimum equality
    `sInf (admissibleDiscriminantWeights d) = 1` under
    `TruthMines.UniformAbcAndHyperbolicSiegelSubexponential.FieldUniformLinearAbcConjecture`
    (`sInf_admissibleDiscriminantWeights_eq_one_of_fieldUniformLinearAbc`).
- `Questions.lean`:
  - Registers the two settled theorems `EffectiveBoundedRadicalUniformAbcDiscriminantExcess` and
    `UnitDiscriminantWeightRefutationUnderArbitraryRadicalPenalty`, cross-references
    `TruthMines.UniformAbcAndHyperbolicSiegelSubexponential.FieldUniformLinearAbcConjecture` without
    duplicating it, and records the remaining open problem
    `BoundedRadicalSubpolynomialDiscriminantExcessQuestion`.

## Comparison with Masser (2002) and Prior Literature

Masser (*Proc. Amer. Math. Soc.* 130 (2002), 3141–3150, Theorem, p. 3144) proved that for every
degree `d ≥ 2`, `λ ≥ 1`, `ν < 1 / (λ d + 1)`, and `C ∈ ℝ`, there exist a degree-`d` number field `K`
and `a + b + c = 0` in `Kˣ` such that

$$H_K(a, b, c) > C \, |\operatorname{discr} K| \, \exp\!\left(\frac{(\log |\operatorname{discr} K|)^\nu}{\log \log |\operatorname{discr} K|}\right) S_K(a, b, c)^\lambda,$$

where $\frac{1}{d} \log S_K(x, 1 - x, 1) = \operatorname{masserRamifiedLogRadical}(x)$. Masser's
theorem gives a larger subpolynomial excess in $\log |\operatorname{discr} K|$ for fixed polynomial
exponents $\lambda \ge 1$, whereas the present construction addresses two regimes not covered by
Masser's method:

1. **Faltings-free effective constructibility**: Masser's irreducibility step (Masser 2002, §2
   Proposition, pp. 3145–3146) invokes Faltings's theorem on curves covering
   $Y^d - d Y + (d - 1) T^d = 0$, so the exceptional parameter set is ineffective. Here
   `irreducible_squareIndexAbcPoly` proves `ℚ`-irreducibility directly for every explicit integer
   $m \ge 4 (d - 1)^{d - 1} + 4$ by elementary complex root-product separation, and the discriminant
   divergence $|\operatorname{discr} F| \ge D_{\min}$ is certified unconditionally via
   `fieldUniformNumberFieldAbcDiscriminantPolynomial_proved`.
2. **Uniformly bounded ramified radical and arbitrary nonlinear radical penalties**: Masser's
   box-principle construction (§3, pp. 3147–3149) sends the prime smoothness cutoff $y \to \infty$
   as $|\operatorname{discr} K| \to \infty$, so $S_K(a, b, c) \to \infty$ and
   $\nu < \frac{1}{\lambda d + 1} \to 0$ as $\lambda \to \infty$. Consequently, Masser's family
   does not constrain inequalities of the form
   $h(x) \le \Phi(\operatorname{masserRamifiedLogRadical}(x)) + \kappa_{\mathrm{disc}} \frac{\log |\operatorname{discr} F|}{d}$
   when $\Phi$ grows superlinearly (e.g., $\Phi(r) = C(1 + r)^{d + 2}$ or $\exp(C r)$). By keeping
   all active places above rational primes dividing $2 d (d - 1)$, our witnesses confine both
   `logarithmicRadical x` and `masserRamifiedLogRadical x` to the finite set
   $\{(\log n)/d : 1 \le n \le (2 d (d - 1))^d\}$ of size at most $(2 d (d - 1))^d$ while achieving
   $(1 / (20 d)) \log \log |\operatorname{discr} F|$ excess over $\frac{1}{d} \log |\operatorname{discr} F|$,
   ruling out $\kappa_{\mathrm{disc}} \le 1$ for any function $\Phi : \mathbb{R} \to \mathbb{R}$
   without growth, monotonicity, or continuity assumptions.

## Unconditional vs. Conditional Statements on Admissible Discriminant Weights

For $d \ge 2$, `admissibleDiscriminantWeights d` denotes the set of real weights $\kappa_{\mathrm{disc}}$
for which there exist $C_{\mathrm{rad}}, C_{\mathrm{add}} \in \mathbb{R}$ such that
$h(x) \le C_{\mathrm{rad}} \operatorname{logarithmicRadical}(x) + \kappa_{\mathrm{disc}} \frac{\log |\operatorname{discr} F|}{d} + C_{\mathrm{add}}$
holds across all degree-$d$ number fields $F$ and $x \in F \setminus \{0, 1\}$:

- **Unconditional lower bound (`admissibleDiscriminantWeights_subset_Ioi_one`)**: Every
  $\kappa_{\mathrm{disc}} \in \operatorname{admissibleDiscriminantWeights}(d)$ satisfies
  $1 < \kappa_{\mathrm{disc}}$ (in particular, $\kappa_{\mathrm{disc}} = 1$ is excluded, and
  `AlpogeSharpAbcInequalityAt d ε C` fails for all $\varepsilon \le 0$). Unconditionally, it is not
  known whether `admissibleDiscriminantWeights d` is nonempty for $d \ge 2$.
- **Conditional infimum (`sInf_admissibleDiscriminantWeights_eq_one_of_fieldUniformLinearAbc`)**:
  Assuming `FieldUniformLinearAbcConjecture` (registered in
  `TruthMines.UniformAbcAndHyperbolicSiegelSubexponential.Questions`), $1 + \varepsilon$ belongs to
  `admissibleDiscriminantWeights d` for every $\varepsilon > 0$, so `admissibleDiscriminantWeights d`
  is nonempty and its infimum equals $1$.

## References

- P. Vojta, *Diophantine Approximation and Value Distribution Theory*, Lecture Notes in Mathematics,
  vol. 1239, Springer-Verlag, Berlin, 1987, Ch. 5, pp. 84–85.
- N. D. Elkies, *ABC implies Mordell*, Internat. Math. Res. Notices **1991** (1991), no. 7, 99–109.
- D. W. Masser, *On abc and discriminants*, Proc. Amer. Math. Soc. **130** (2002), no. 11,
  3141–3150.
- K. Győry, *On the abc conjecture in algebraic number fields*, Acta Arith. **133** (2008), no. 3,
  281–295.
- L. Alpöge, `AbcInequalityFields.lean`, Lean 4 problem statements archive (December 7, 2026),
  `https://alpo.ge/statements_only.tar.gz`; described in *Alpöge's 41 Lean files described*,
  `https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/alpoge-statements.tex`.
