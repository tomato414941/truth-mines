# Energy estimates for scalar waves on compact spatial slices

**Approved track:** `lorentzian-einstein-pde` (hyperbolic PDE). This is classical
infrastructure, not a claim about an open problem or about existence for the Einstein equations.

## The equation and its energy

Let `T` be an open time domain, and let `Σ` be a compact smooth Hausdorff real manifold with a
fixed finite Borel measure `μ`. A positive kinetic mass density `ρ(t,x)` and a positive symmetric
spatial cometric `A(t,x)` act on the actual spatial differential. We use the sign convention
`∂t(ρ ∂t u) − div_μ(A du) = f`. The equation is tested against **every** compactly supported
C¹ scalar spatial test. Thus no pointwise divergence, integration-by-parts conclusion, or
energy identity is an input. For a manifold with boundary, testing the full class imposes
the corresponding natural zero-flux condition; this is not a Dirichlet theorem. Each of the three weak pairings must be integrable; a totalized Bochner integral of a nonintegrable expression cannot qualify.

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
On a compact time neighborhood times the compact slice, the resulting continuous scalar
derivative has a uniform integrable majorant. Differentiate the Bochner integral under that
bound, test the weak equation with the actual velocity, and subtract the two integrands.
For the exponential bound, apply the pointwise coefficient inequalities, integrate, and use
the sign of the derivative of the integrating factor times the energy.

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

## Literature and related Lean work

- Michael E. Taylor, [*Partial Differential Equations I*](https://link.springer.com/book/10.1007/978-3-031-33859-5),
  chapter 2, §§5 and 8, energy estimates for hyperbolic equations.
- John K. Hunter, [*Notes on Partial Differential Equations*, chapter 7](https://www.math.ucdavis.edu/~hunter/pdes/ch7.pdf),
  the weak wave equation and the energy method.
- Yvonne Choquet-Bruhat, [*Introduction to General Relativity, Black Holes, and Cosmology*, VIII.12.2](https://academic.oup.com/book/56195/chapter/443488559),
  wave energy on a sliced Lorentzian manifold.
- [PDEAtlas, §7.2](https://lean-dojo.github.io/PDEAtlas/Hyperbolic-Equations/Transport-and-Classical-Waves/)
  formalizes Euclidean classical energy identities; [§7.3](https://lean-dojo.github.io/PDEAtlas/Hyperbolic-Equations/Weak-Waves-and-Evolution/)
  treats waves in an abstract Gelfand triple, including Galerkin energy for an autonomous
  stiffness form. The present target instead retains the derivatives of both the kinetic
  density and the spatial cometric on an actual manifold slice.
