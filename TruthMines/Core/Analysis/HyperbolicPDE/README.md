# Energy estimates for scalar waves on compact spatial slices

**Approved track:** `lorentzian-einstein-pde` (hyperbolic PDE). This is classical
infrastructure, not a claim about an open problem or about existence for the Einstein equations.

## The equation and its energy

Let `T` be an open time domain, and let `Σ` be a compact smooth Hausdorff real manifold with a
fixed finite Borel measure `μ`. A positive kinetic mass density `ρ(t,x)` and a positive symmetric
spatial cometric `A(t,x)` act on the actual spatial differential. We use the sign convention
`∂t(ρ ∂t u) − div_μ(A du) = f`. The equation is tested against **every** compactly supported
C¹ scalar spatial test. Thus no pointwise divergence, integration-by-parts conclusion, or
energy identity is an input. On a manifold with boundary this is a variational condition on the full test class; it does not imply classical zero normal flux for an arbitrary finite Borel measure, which may even vanish near the boundary. A classical Neumann interpretation additionally needs a suitable volume measure, trace regularity and an integration-by-parts theorem. Each of the three weak pairings must be integrable; totalization of a nonintegrable Bochner integral cannot qualify.

Coefficients can be specified directly on every nonempty time domain. The reusable extension simply freezes them at a chosen time outside that domain; both coefficients agree pointwise inside it, so no exterior positivity or boundary extension has to be constructed by the caller.

Write `v = ∂t u`. For a wave with one strongly time-differentiable spatial jet, the module proves

```text
E(t) = ½ ∫Σ [ρ v² + A(du,du)] dμ,
E′(t) = ∫Σ [f v + ½ ∂t A(du,du) − ½ ∂tρ v²] dμ.
```

For zero forcing, `−∂tρ ≤ Kρ` and `∂t A ≤ K A` imply
`E(t) ≤ exp(K(t−s)) E(s)` whenever `[s,t] ⊆ T`. The coefficient variation terms
have opposite signs because it is *momentum* `ρ v`, not velocity alone, that is differentiated
in the PDE. The statement is local in time and does not assume a global solution.

**Proof route.** Differentiate the time-dependent bilinear form twice along the spatial jet.
Power integrability is derived from the three weak pairings at the velocity, not assumed separately. On a compact time neighborhood times the compact slice, the resulting continuous scalar
derivative has a uniform integrable majorant. Differentiate the Bochner integral under that
bound, test the weak equation with the actual velocity, and subtract the two integrands.
For the exponential bound, apply the pointwise coefficient inequalities, integrate, and use
the sign of the derivative of the integrating factor times the energy.

## From spacetime tests to energy

`SpacetimeWeak.lean` does not assume the equation on each time slice. In
`IsSpacetimeWeakWaveOn`, test with any product `η(t) φ(x)`, where `η` is smooth with
compact support inside `T` and `φ` is an arbitrary compactly supported C¹ spatial test.
The time derivative acts on the **test**, not on the solution's momentum.
For solutions with continuous primitive coefficient and solution contractions and a
strong time jet, `weakWaveOn_of_spacetime` differentiates the spatial momentum integral,
integrates by parts in time, and applies the distributional fundamental lemma.
Continuity upgrades almost-everywhere equality to the equation at **every** time in
`T`. Thus `spacetimeWaveEnergyBalance` proves the same work identity directly for
this spacetime-tested formulation. Sufficiency of separated tests in this theorem is
not a density claim about all test functions or a low-regularity existence theorem.

## Integration with the geometry side

The common interface is in [the paired geometry PR #1005](https://github.com/tomato414941/truth-mines/pull/1005).
On a normal (zero-shift) foliation, let `N` be the lapse and `ν` the spatial volume density
relative to `μ`. On vector `w` and covector `ξ` the intended specialization is

```text
G.mass t x = ν(t,x)/N(t,x)
G.form t x (g.sliceFlat J (ι t) x w) ξ = (N(t,x) ν(t,x)) ξ(w).
```

Here `g` is the other module's `LorentzianMetric`; `sliceFlat` pulls it back by Mathlib's
actual `mfderiv` of the spatial embedding. The two lines have been type-checked against the
geometry module and our coefficient type. The coefficient-level variational proof needs no
second Lorentzian metric, duplicate cotangent bundle, or independently postulated connection.
This module does not claim a shift-dependent formula or quasilinear local existence.

Kernel-checked integration code is available [at the two-PR integration commit](https://github.com/autonomy414941/truth-mines/blob/0f696f7fa94e48be7d9c642c9ec155174f494134/TruthMines/Core/Analysis/HyperbolicPDE/NormalSlice.lean). It constructs the intrinsic lowering isomorphism from strict spacelikeness, the lapse from the proper-time speed, and the relative volume factor as the square root of the absolute determinant of the current spatial metric relative to the reference metric. It proves the temporal/spatial block decomposition and instantiates the two wave-energy theorems. The canonical reference-slice volume and the equivalence to a covariant spacetime differential operator are not part of that coefficient theorem.

## Literature and related Lean work

- Michael E. Taylor, [*Partial Differential Equations I*](https://link.springer.com/book/10.1007/978-3-031-33859-5),
  chapter 2, §§5 and 8, energy estimates for hyperbolic equations.
- John K. Hunter, [*Notes on Partial Differential Equations*, chapter 7](https://www.math.ucdavis.edu/~hunter/pdes/ch7.pdf),
  the weak wave equation and the energy method.
- Yvonne Choquet-Bruhat, [*Introduction to General Relativity, Black Holes, and Cosmology*, VIII.12.2](https://academic.oup.com/book/56195/chapter/443488559),
  wave energy on a sliced Lorentzian manifold.
- [PDEAtlas, §7.2](https://lean-dojo.github.io/PDEAtlas/Hyperbolic-Equations/Transport-and-Classical-Waves/)
  includes Theorem 7.50 for a Euclidean, autonomous semilinear energy; [§7.3](https://lean-dojo.github.io/PDEAtlas/Hyperbolic-Equations/Weak-Waves-and-Evolution/)
  includes Theorem 7.72 on weak Galerkin existence in a Gelfand triple, and its Galerkin energy calculation for an autonomous
  stiffness form. The present target instead retains the derivatives of both the kinetic
  density and the spatial cometric on an actual manifold slice.
