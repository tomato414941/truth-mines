# Weak-coupling gap of 4D SU(2) lattice Yang–Mills with 't Hooft flux through two short directions

The box is `a × b × ℓ₂ × ℓ₃` with periodic links. The directions `0, 1` are long and the directions `2, 3` are short. One unit of 't Hooft flux passes through the short directions: in every `(2,3)` plane one plaquette is multiplied by the center element `-1`. The weight is `exp(-β S)` with the Wilson action `S = Σ_p (1 - Re tr(± U_p) / 2)`.

`twistedPartition ![a, b, ℓ₂, ℓ₃] β` is the mean of the two partition functions with flux `0` and `1` through the directions `0, 1`. This mean is the trace over the states with zero electric flux in direction `1`.

## The theorem

[WeakCouplingGap.lean](WeakCouplingGap.lean), `exists_gap_weak_coupling`: for all `ℓ₂, ℓ₃ ≥ 1` there are `n ≥ 1` and `β₁ > 0` such that for all `β ≥ β₁` and all `b ≥ 2n` there is a family of numbers `ev i ≥ 0` with

* `Σ_i ev i ^ a = twistedPartition ![a, b, ℓ₂, ℓ₃] β` for every `a ≥ 1`,
* one largest member `ev top > 0`, which is simple: `ev i ≤ exp(-(9/10)/n) · ev top` for all `i ≠ top`.

The sums for all `a ≥ 1` determine the nonzero members of the family with their multiplicities. They are the eigenvalues of the transfer matrix in direction `0`: an integral operator on the slice fields with positive kernel, averaged over gauge transformations of the slice and over the center transformation in direction `1`.

The bound does not depend on `β` or on the length `b`. There is no hypothesis besides `ℓ₂, ℓ₃ ≥ 1`.

## What it does not say

* The lattice size `ℓ₂ × ℓ₃` of the short directions is fixed while `β → ∞`. This is a small-volume regime. The numbers `n` and `β₁` are not explicit and depend on `ℓ₂, ℓ₃`.
* It is not a statement about `ℤ⁴`, about large `ℓ₂, ℓ₃` at fixed `β`, or about a continuum limit. It does not prove the mass gap on `ℝ⁴`.
* The states with electric flux in direction `1` are projected out, and nothing is said about them.
* The proof uses `SU(2)` in the classification of the zero-action fields.

## Proof

1. **Traces.** The transfer kernel has a positive expansion, so its powers have the stated traces: [KernelTrace](KernelTrace.lean), [SliceKernel](SliceKernel.lean), [SliceTrace](SliceTrace.lean). The box is symmetric under the exchange of the two long axes: [AxisExchange](AxisExchange.lean).
2. **One inequality is enough.** [Criterion](Criterion.lean): let `Z(a,b) = Z(b,a) > 0` be traces `Σ_j ev_b(j)^a` of nonnegative numbers. If `Z(n,2n)² ≤ (1 + 1/500) Z(2n,2n)` for one even `n > 0`, then for every `b ≥ 2n` the largest `ev_b(j)` is simple with the gap `exp(-(9/10)/n)`. The proof doubles the size again and again. Convexity of `log Z` in the second length bounds the largest eigenvalue on longer circles, and `Σ y^p ≤ (Σ y)^p` for `p ≥ 1` bounds the rest.
3. **Zero-action fields.** For flux `0` through the long directions they form four gauge orbits, given by the holonomies `±1` in the two long directions: [QuaternionPairs](QuaternionPairs.lean), [Flatness](Flatness.lean). Both files give quantitative versions: the distance to the four orbits is bounded by a constant times the square root of the action. For flux `1` the action is bounded below by a positive constant.
4. **Laplace limit.** Put `β = t²` and let `V` be the number of sites. The mean over gauge transformations localizes the integral at one flat field: [OrbitAverage](OrbitAverage.lean), [OrbitBounds](OrbitBounds.lean). The Pauli chart and the scaling of the Haar measure are in [PauliChart](PauliChart.lean) and [HaarScaling](HaarScaling.lean), the linearized action in [Linearization](Linearization.lean). [OrbitLimit](OrbitLimit.lean) and [FluxLimit](FluxLimit.lean) give the limit of `t^(9V) · twistedPartition` as a Gaussian integral, by dominated convergence.
5. **Determinant.** In the background of the flat field the three Pauli components of the gauge field are periodic or antiperiodic, and none is periodic in both short directions. Let `Δ` be the lattice Laplacian on adjoint fields with these signs. [CovariantLaplacian](CovariantLaplacian.lean) proves curl² + div² = `Δ` on each of the four components. [GaugeFixing](GaugeFixing.lean) shows that the Gaussian integral does not depend on the gauge-fixing weight, and [GaussianValue](GaussianValue.lean) finds `C^V / det Δ` for the limit: `(det Δ)^(-4/2)` from the four components and `det Δ` from the gauge fixing.
6. **Ratio.** [SliceLaplacian](SliceLaplacian.lean): `Δ` is the Laplacian of the cycle in direction `0` plus a slice operator whose eigenvalues are at least `4/(ℓ₂² + ℓ₃²)`. [CycleDeterminant](CycleDeterminant.lean): the determinant of a cycle of length `a` with mass term `z + 1/z - 2` is `(z^a - 1)²/z^a`. So `Z(n,2n)²/Z(2n,2n)` tends to `Π_z ((z^n + 1)/(z^n - 1))²` as `β → ∞`. There are `6 n ℓ₂ ℓ₃` factors, and every `z` is at least `1 + 2/(ℓ₂² + ℓ₃²)^(1/2)`. [DeterminantRatio](DeterminantRatio.lean) finds an even `n` for which the product is at most `1 + 1/1000`, and the criterion applies for all large `β`.

## Literature

* G. 't Hooft, [Nucl. Phys. B 153 (1979), 141–160](https://doi.org/10.1016/0550-3213(79)90595-9), introduces the twisted boxes and the relation between magnetic flux, electric flux and traces.
* T. Misumi, [arXiv:2612.00849](https://arxiv.org/abs/2612.00849), treats the same lattice model on `ℝ² × T²`, that is `ℤ² × (ℤ/N)²`, and **proves more**: an infinite-volume vacuum, exponential clustering, the limit `2 arcsinh(sin(π/(2N)))` of the gap in lattice units as the coupling tends to zero, and a glueball bound state. That proof is a convergent expansion. The proof here is different: one inequality between two finite boxes, checked in the Gaussian limit. It gives a weaker bound on the gap and no spectral details.
* **The doubling criterion is a known mechanism.** B. W. Daugherty, G. Ward and S. Ryan, [doi:10.5281/zenodo.25452047](https://doi.org/10.5281/zenodo.25452047), and M. Maloney, [doi:10.5281/zenodo.24628311](https://doi.org/10.5281/zenodo.24628311), use such tests for Wilson lattice gauge theory in all directions at once, and attribute the case of two directions to a manuscript of OpenAI (2026) on the two-dimensional O(4) model. K. Rémondière, [doi:10.5281/zenodo.24287758](https://doi.org/10.5281/zenodo.24287758), lists further work of 2026 on it. That note also states that the test for the untwisted `SU(2)` theory fails at every fixed lattice size as `β → ∞`. The version here has two exchangeable directions, one inequality at one size, explicit constants, and every length `b ≥ 2n` in the conclusion.
* The Laplace method on gauge orbits and the determinant with the Faddeev–Popov factor are standard in small-volume lattice gauge theory. The proof here needs no expansion in the coupling.
