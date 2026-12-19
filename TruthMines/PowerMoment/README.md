# Sixth moment, six-variable diagonal bounds, and sums of three powers for all degrees ℓ ≥ 3

For every integer $\ell \ge 3$ and every $\varepsilon > 0$, this directory establishes three quantitative Diophantine theorems in Lean 4:

1. **Sixth moment of Weyl sums** ([`sixth_moment`](Moment.lean), derived from [`energy_bound`](Moment.lean)): there exists $C > 0$ (depending on $\ell$ and $\varepsilon$) such that for every integer $B \ge 1$,

   $$
   \#\bigl\{(x, y) \in [1, B]^3 \times [1, B]^3 : x_1^\ell + x_2^\ell + x_3^\ell = y_1^\ell + y_2^\ell + y_3^\ell\bigr\}
   \le C B^{3+\varepsilon}.
   $$

2. **Coefficient-uniform six-variable diagonal bound** ([`diagonal`](Diagonal.lean)): there exists $C > 0$ (depending only on $\ell$ and $\varepsilon$, independent of the coefficients and shift) such that for every integer $B \ge 1$, every $c : \mathrm{Fin}\,6 \to \mathbb{Z}$ with $c_i \ne 0$ for all $i$, every $r \in \mathbb{Z}$, and every finite set $s \subseteq \mathbb{Z}^6$ of solutions satisfying $|x_i| \le B$ and $\sum_{i=1}^6 c_i x_i^\ell = r$,

   $$
   \#s \le C B^{3+\varepsilon}.
   $$

   Zero and negative coordinates as well as all linear spaces contained in the diagonal hypersurface are included.

3. **Distinct sums of three positive $\ell$-th powers** ([`three_powers`](ThreePowers.lean)): there exists $c > 0$ (depending on $\ell$ and $\varepsilon$) such that for every integer $N \ge 3$,

   $$
   \#\bigl\{n \in [1, N] : \exists\, x_1, x_2, x_3 \in [1, N],\ x_1^\ell + x_2^\ell + x_3^\ell = n\bigr\}
   \ge c N^{3/\ell - \varepsilon}.
   $$

All implied constants are ineffective.

## Comparison with known results

* **Cubes ($\ell = 3$).** Bounding the sixth moment of the cubic Weyl sum by $O_\varepsilon(B^{3+\varepsilon})$ (Hypothesis $K^*$ in mean square) was proved conditionally on unproved analytic hypotheses for Hasse–Weil $L$-functions of cubic surfaces (Hypothesis HW) by Hooley (1986) and Heath-Brown (1998). Unconditionally, the classical Hua/Vaughan/Wooley sixth-moment exponent remains $7/2$, and the best unconditional lower bound for the number of integers in $[1, N]$ representable as sums of three positive cubes is $N^{0.917\dots}$ (Wooley, *Sums of three cubes, II*, Acta Arith. 170 (2015)).
* **Higher degrees ($\ell \ge 4$).** Determinant-method paucity arguments establish $O_{\ell,\varepsilon}(B^3)$ for sufficiently large degrees—Browning and Heath-Brown (*Equal sums of three powers*, Invent. Math. 157 (2004), 553–573) proved paucity for $\ell \ge 33$, with subsequent determinant-method refinements by Salberger—leaving the $O_{\ell,\varepsilon}(B^{3+\varepsilon})$ sixth moment and $\gg_{\ell,\varepsilon} N^{3/\ell - \varepsilon}$ representation count open across low degrees $\ell \ge 3$.
* **Uniformity in coefficients.** [`diagonal`](Diagonal.lean) bounds arbitrary nonzero-coefficient six-variable diagonal equations $\sum_{i=1}^6 c_i x_i^\ell = r$ uniformly in $c$ and $r$ by splitting off signs and zero coordinates ([`Signed.lean`](Signed.lean)) and applying Cauchy–Schwarz rearrangement ([`Mix.lean`](Mix.lean), [`MixedEnergy.lean`](MixedEnergy.lean), [`Six.lean`](Six.lean)) to reduce directly to [`sixth_moment`](Moment.lean).

## Proof architecture

Primitive positive triples $x = (x_1, x_2, x_3) \in [1, B]^3$ are stratified by the height of the shortest full-support integer linear relation among $x_1^\ell, x_2^\ell, x_3^\ell$ ([`Triples.lean`](Triples.lean), [`Shells.lean`](Shells.lean)).

1. **Short-relation regime** ([`Short.lean`](Short.lean)).
   * [`support_count`](Support.lean) adapts the uniform linear-forms cluster estimate in [`Core/NumberTheory/AbcCounting`](../Core/NumberTheory/AbcCounting/RatioCount.lean) so that a common bad-prime radical divisor $D$ shared across a cluster is paid only once. Combined with [`Outside.lean`](Outside.lean) and [`Projection.lean`](Projection.lean), [`curve_bound`](Curves.lean) bounds primitive points on diagonal curves uniformly in their coefficients.
   * Averaging over varying short relations via diagonal conic geometry ([`Arc.lean`](Arc.lean), [`Volume.lean`](Volume.lean), [`Spacing.lean`](Spacing.lean), [`Colors.lean`](Colors.lean), [`SimplePrimes.lean`](SimplePrimes.lean), [`Separation.lean`](Separation.lean), [`ConicBound.lean`](ConicBound.lean), [`Decomposition.lean`](Decomposition.lean), [`Factors.lean`](Factors.lean), [`RateSum.lean`](RateSum.lean), [`Unweighted.lean`](Unweighted.lean)) and the divisor/prime-factor growth estimates from [`UniformSquarefree/Costs.lean`](../UniformSquarefree/Costs.lean) ([`Average.lean`](Average.lean)) proves [`short_bound`](Short.lean).
2. **Long-relation fiber regime** ([`FarBound.lean`](FarBound.lean)).
   * On a level set $x_1^\ell + x_2^\ell + x_3^\ell = n$ of primitive triples without short relations, pigeonhole modulo a large prime produces a large residue class with thin coordinate fibers ([`Residues.lean`](Residues.lean), [`Fibers.lean`](Fibers.lean), [`Cluster.lean`](Cluster.lean)).
   * Passing to an ultrafilter limit ([`Samples.lean`](Samples.lean), [`Selection.lean`](Selection.lean)) selects independent pairs or singletons over a finitely generated base ([`Generated.lean`](Generated.lean), [`Descent.lean`](Descent.lean), [`Free.lean`](Free.lean), [`Tangent.lean`](Tangent.lean), [`Charts.lean`](Charts.lean), [`Partials.lean`](Partials.lean), [`Columns.lean`](Columns.lean), [`Minors.lean`](Minors.lean)).
   * Applying the relative Jacobian theorem simultaneously across charts ([`Packet.lean`](Packet.lean), [`Transfer.lean`](Transfer.lean), [`Estimate.lean`](Estimate.lean), [`Specialize.lean`](Specialize.lean)) and balancing finite-place gains—where the common prime modulus pays the chart penalty only once ([`Units.lean`](Units.lean), [`Normalize.lean`](Normalize.lean), [`Finite.lean`](Finite.lean))—against archimedean tangent-relation savings ([`Infinity.lean`](Infinity.lean), [`Local.lean`](Local.lean)) contradicts failure of the fiber bound for large height, establishing [`far_bound`](FarBound.lean).
3. **Assembly and consequences.**
   * Combining short-relation and long-relation shells ([`Powers.lean`](Powers.lean)) gives the primitive sixth moment ([`primitive_bound`](Primitive.lean)). Summing over content $g = \gcd(x_1, x_2, x_3)$ via [`Energy.lean`](Energy.lean) and [`Content.lean`](Content.lean) yields [`energy_bound`](Moment.lean) and [`sixth_moment`](Moment.lean).
   * Cauchy–Schwarz on representation counts gives [`three_powers`](ThreePowers.lean), and mixed-energy rearrangement gives [`diagonal`](Diagonal.lean).

## Trust base and dependencies

This formalization relies on the `TruthMines/Core/NumberTheory/{ABC,Vojta}` library—in particular `Vojta.Unbounded.LinearForms.Bounds` (used in [`Support.lean`](Support.lean)) and `Vojta.Unbounded.RelativeJacobian` (used in [`Packet.lean`](Packet.lean) and [`Estimate.lean`](Estimate.lean))—which is adapted from `openai/math` (commit `0a7d702b`), as documented in [`../Core/NOTICE`](../Core/NOTICE). It also reuses shared modules in [`../Core/NumberTheory/AbcCounting`](../Core/NumberTheory/AbcCounting/RatioCount.lean), [`../Core/NumberTheory/AdelicPlaceCharges.lean`](../Core/NumberTheory/AdelicPlaceCharges.lean), [`../Core/NumberTheory/SurfaceSieve/ShearedJacobian.lean`](../Core/NumberTheory/SurfaceSieve/ShearedJacobian.lean), and [`../UniformSquarefree/Costs.lean`](../UniformSquarefree/Costs.lean).

All 55 Lean modules compile with zero `sorry` and depend only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Verification

```bash
lake build TruthMines.PowerMoment.Moment TruthMines.PowerMoment.Diagonal TruthMines.PowerMoment.ThreePowers
```
