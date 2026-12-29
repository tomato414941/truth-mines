# Ordinary differential equations

## Continuous linear Volterra transport

[`VolterraResolvent.lean`](VolterraResolvent.lean) contains the Banach-space
inhomogeneous linear transport construction extracted from the accepted
Subextremal Kerr horizon gluing proof (PRs #1822 and #1833).

The path space is the bounded continuous functions on Mathlib's unit interval.
For a continuous path of continuous linear maps `A` on a real Banach space
and continuous forcing path `F`, `Volterra.source A F y` is the unique
continuous solution of

\[
u(t)=y+\int_0^t(A(s)u(s)+F(s))\,ds.
\]

* `Volterra.iterate_norm`: the operator norm of the n-th iterate of the
  Volterra operator is at most `‖A‖^n / n!`.
* `Volterra.volterra_unit`: the resolvent exists on the full interval for
  every coefficient path, without a contraction-smallness assumption.
* `Volterra.source_spec` and `Volterra.eq_source_of_equation`: existence
  and uniqueness for the actual integral equation.
* `Volterra.source_smooth`: joint smooth dependence on coefficient, forcing,
  and initial value.

Pointwise application of the coefficient path uses the existing
`Analysis.ODE.nemytskiiApplyCLM` through Mathlib's compact-domain linear
isometric equivalence between continuous and bounded continuous maps.

The original parametric flow, angular readout, and finite-dimensional
coordinate-chart transport use this same resolvent. The literal equality
to the previous exponentially weighted endpoint, for every coordinate
including its zero-ray extension outside the cylinder, is kernel-checked
in the preserved comparison commit
[a45e2d303](https://github.com/autonomy414941/truth-mines/commit/a45e2d3031138957a10b177ce437ab228ff5f476)
(`solveLinearVODE_eq_weighted_legacy`). The now-redundant weighted
implementation is removed after this comparison. The actual chart API,
initial-slice behavior, and accepted claims are unchanged.

[Mathlib PR #46918](https://github.com/leanprover-community/mathlib4/pull/46918)
proposes the factorial resolvent for general continuous triangular kernels;
it is not present at the pinned Mathlib revision. The existing extracted
construction additionally gives joint smooth dependence on the coefficient,
forcing, and initial value. No new open-problem result is claimed.
