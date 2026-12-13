---
status: obstructed
related: [chromatic-number-of-r4]
summary: Radial-derivative spectral duals for m_1(R^5) are blocked at the Bessel optimum B_5* ~= 0.042234485 > 1/24 even under all finite integer hypermetric cuts; crossing 1/24 requires non-hypermetric cuts or higher-order constraints.
---

# Five-Dimensional Unit-Distance Density (`TruthMines/UnitDistanceDensity5D`)

Checked on 2026-12-12. `TruthMines/UnitDistanceDensity5D` proves in pure-kernel Lean 4 that the measurable unit-distance-avoiding density of $\mathbb{R}^5$ satisfies
$m_1(\mathbb{R}^5) \le B_5^* = \frac{3 \cos y_0}{y_0^2 - 3 + (y_0^2 + 3)\cos y_0} < \frac{2111724251}{50000000000} = 0.04223448502$
(improving Davies's $0.042234949$) and $\chi_m(\mathbb{R}^5) \ge 24$.

Reaching $\chi_m(\mathbb{R}^5) \ge 25$ requires crossing $m_1(\mathbb{R}^5) < 1/24 \approx 0.0416667$.

## Verified obstructions

- **Radial-derivative spectral duals with `DNN`, `BQP_3`, `m <= 4` hypermetrics, odd alternating chains, and centered 5D regular-polytope shells cannot beat $B_5^*$.** `TruthMines/UnitDistanceDensity5D/BesselDualBarrier.lean` (`isLeast_generalCutDual_besselDualOpt`) proves that the positive-semidefinite correlation kernel `dualCorrKernel` gives nonnegative expectation to all of these cut families, locking the dual minimum at $B_5^* > 1/24$.
- **All finite integer hypermetric cuts of arbitrary arity are likewise blocked at $B_5^*$ in the radial-derivative dual.** Prior commit `6a922e88` (later pruned from `TruthMines/UnitDistanceDensity5D` under the standalone-barrier policy; preserved in git history) isolated the eight unit-negative profiles via the spectral gap and verified via a certified radial/angular Gram minorant that every finite family of pure integer hypermetric cuts has nonnegative expectation under `dualCorrKernel`, leaving the radial-derivative dual minimum equal to $B_5^*$.

## Restart conditions

- Introduce non-hypermetric polyhedral facets (for example, $k$-point avoiding inequalities or higher-level Lasserre / 3-point tensor SDP constraints) that achieve strictly negative expectation against `dualCorrKernel` in `TruthMines/UnitDistanceDensity5D/BesselDualBarrier.lean`.
- Replace the pure 2-point radial-derivative Fourier relaxation with a genuinely multi-point (3-point or higher) harmonic analysis / semidefinite hierarchy, or a direct finite unit-distance graph / coloring construction in $\mathbb{R}^5$ targeting $\chi(\mathbb{R}^5) \ge 25$.
