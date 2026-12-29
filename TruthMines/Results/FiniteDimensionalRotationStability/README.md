# Finite-dimensional stability of rotations: Problem 5.1 and full `ℓ_p^n` exponent classification

This directory gives a complete, self-contained Lean 4 formalization resolving **Problem 5.1** of Cabello Sánchez, Ferenczi, and Randrianantoanina (*On almost transitive Banach spaces*, arXiv:2012.08344v2, p. 46) over both $\mathbb{R}$ and $\mathbb{C}$, together with the complete exponent classification ($1 \le p \le \infty$) of dimension-independent subspace isometry extension bounds in $\ell_p^n$.

## Summary of proved claims

All 11 headline theorems are declared as `Claim.*` propositions in `Statement.lean` and proved 1-to-1 as public theorems in `Solution.lean`:

1. **`Claim.quarticPlaneIsometryExtensionObstruction`** (`QuarticPlanes.lean`, preserved baseline): Explicit binomially weighted planes $J_e, J_o : \mathbb{K}^2 \to \ell_4^3$ forming an isometric pair with every linear extension satisfying $\|T\|^4 \ge 68608/66929$, hence admitting no contractive extension.
2. **`Claim.quarticTensorPowerExtensionGrowth`** (`TensorPowers.lean`, preserved baseline): Explicit rational lower bound $\|T\|^4 \ge (68608/66929)^h$ for any linear extension of $u^{\otimes h}$ on $\ell_4^{3^h}$.
3. **`Claim.orbitDefect_banachMazur_bound`** (`OrbitDefect.lean`, Theorem 1 upper bound): For every nonzero finite-dimensional normed space $X$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ with orbit defect $\delta_X < 1$,
   $$d_{\mathrm{BM}}(X, \ell_2^{\dim X}) \le (1 - \delta_X^2)^{-1/2}.$$
4. **`Claim.orbitDefect_banachMazur_sharp`** (`OrbitDefect.lean`, Theorem 1 sharpness and cutoff $\delta < 1$):
   - Regular $(4j+2)$-gon real normed planes ($j \ge 1$) have positive orbit defects $\delta_X = \sin(\pi/(4j+2)) \to 0$ and achieve exact equality $d_{\mathrm{BM}}(X, \ell_2^2) = (1 - \delta_X^2)^{-1/2}$.
   - Real $\ell_\infty^n$ ($n \ge 1$) satisfies $\delta_{\ell_\infty^n} \le 1$ while $d_{\mathrm{BM}}(\ell_\infty^n, \ell_2^n) = \sqrt{n}$, showing the threshold $\delta < 1$ is sharp.
5. **`Claim.banachMazurDist_lpSpace`** (`LpBanachMazur.lean`): Exact Banach–Mazur distance
   $$d_{\mathrm{BM}}(\ell_p^n, \ell_2^n) = n^{|1 - 2/p|/2} \quad (1 \le p < \infty), \qquad d_{\mathrm{BM}}(\ell_\infty^n, \ell_2^n) = \sqrt{n}$$
   over both $\mathbb{R}$ and $\mathbb{C}$.
6. **`Claim.lpSpace_unitVector_transport`** (`WeightedTransport.lean`, Theorem 2 unit-vector transport): For every $1 \le p < \infty$ and any two unit vectors $x, y \in \ell_p^n$ ($\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$), there is an automorphism $T$ with $Tx = y$ and $\max(\|T\|, \|T^{-1}\|) \le 18^{|1 - 2/p|}$ (and $1$ for $p = 2$), via weighted finite-dimensional Riesz–Thorin interpolation (`RieszThorin.lean`).
7. **`Claim.lpSpace_subspace_isometry_extension_nonEven`** (`PlotkinRudinExtension.lean`, Theorem 2 subspace extension off even integers): For every $1 \le p < \infty$ with $p \notin \{4, 6, 8, \dots\}$, every linear isometry between subspaces of $\ell_p^n$ extends to an automorphism $T$ with $\max(\|T\|, \|T^{-1}\|) \le 18^{|1 - 2/p|}$, combining finite atomic Plotkin–Rudin equimeasurability with weighted Riesz–Thorin interpolation.
8. **`Claim.problem51_asymptotic_transitivity_counterexample`** (`PlotkinRudinExtension.lean`, Corollary): Negative answer to Problem 5.1 under $\delta$-asymptotic transitivity: for every $\delta > 0$ and $M > 0$ over both $\mathbb{R}$ and $\mathbb{C}$, there exists a nonzero finite-dimensional normed space $X$ that is $\delta$-asymptotically transitive, admits a norm-1 hyperplane projection, and satisfies $(1+\delta)$-extension of all linear isometries between subspaces of every dimension, yet $d_{\mathrm{BM}}(X, \ell_2^{\dim X}) > M$.
9. **`Claim.lpSpace_inf_subspace_isometry_extension`** (`LinfExtension.lean`, $p = \infty$ endpoint): Every linear isometry between subspaces of $\ell_\infty^n$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ extends to an automorphism with both forward and inverse norms at most $3$.
10. **`Claim.evenExponent_tensorPower_exact_extension_norm`** (`EvenObstruction.lean`, `EvenTensorMultiplicativity.lean`, Theorem 3): For every even integer $p = 2k \ge 4$ ($k \ge 2$) and $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, the binomially weighted planes in $\ell_{2k}^{k+1}$ form an isometric pair $u$ with minimum linear extension norm $\lambda_k > 1$, and for every $h \in \mathbb{N}$ the $h$-fold tensor power isometry $u^{\otimes h}$ on the $2^h$-dimensional subspace $E_h \subseteq \ell_{2k}^{(k+1)^h}$ has exact minimum linear extension norm $\lambda_k^h$.
11. **`Claim.uniformAutomorphismExtension_iff`** (`EvenTensorMultiplicativity.lean`, complete classification): For every $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ and $1 \le p \le \infty$,
    $$\mathrm{HasUniformAutomorphismExtension}\;\mathbb{K}\;p \iff p \notin \{4, 6, 8, \dots\}.$$

## Module structure

- `Statement.lean`: Shared Problem 5.1 definitions and all 11 `Claim.*` propositions.
- `Solution.lean`: Exact 1-to-1 public theorem proofs for every `Claim.*`.
- `QuarticPlanes.lean`, `TensorPowers.lean`: Preserved $p = 4$ explicit rational certificate and tensor-power lower bound.
- `CompactConvex.lean`: Finite-dimensional Carathéodory compactness and balanced bipolar separation.
- `RieszThorin.lean`: Hadamard three-lines theorem and weighted finite-dimensional complex Riesz–Thorin interpolation for $1 \le p < \infty$.
- `LpBanachMazur.lean`: Exact Banach–Mazur distance $d_{\mathrm{BM}}(\ell_p^n, \ell_2^n)$.
- `OrbitDefect.lean`: Theorem 1 upper bound (via Auerbach's invariant quadratic form) and sharpness (regular $(4j+2)$-gons and $\ell_\infty^n$ cutoff).
- `WeightedTransport.lean`: Weighted coordinate-to-unit transport and unit-vector transport bound $18^{|1 - 2/p|}$.
- `PlotkinRudinExtension.lean`: Finite atomic Plotkin–Rudin equimeasurability, non-even subspace isometry extension, and the Problem 5.1 $\delta$-asymptotic transitivity counterexample.
- `LinfExtension.lean`: $p = \infty$ shear automorphism extension with norm bound $3$.
- `EvenObstruction.lean`: General even-exponent ($p = 2k \ge 4$) non-contractive plane pair and existence of a minimum-norm linear extension $\lambda_k > 1$.
- `EvenTensorMultiplicativity.lean`: Hahn–Banach + projective tensor dual factorization proving exact multiplicativity $\lambda_k^h$ and the complete $1 \le p \le \infty$ classification.

## Verification

```bash
lake build TruthMines.Results.FiniteDimensionalRotationStability.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/FiniteDimensionalRotationStability/*.lean
python3 -E -B -O tools/check_submission.py --diff upstream/main
```

All declarations depend only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero custom `axiom`, and zero `native_decide`.
