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

The original parametric flow, angular readout, and finite-dimensional
coordinate-chart transport use this same resolvent. The coordinate-chart
transport proves exact equality with its earlier exponentially weighted
solver, including evaluation outside the normalized cylinder where the
original ray extension is zero. The old weighted auxiliary results remain
in their original package; no new open-problem result is claimed.
