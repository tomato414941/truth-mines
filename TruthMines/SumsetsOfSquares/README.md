# Polynomial Growth of Sumsets of Squares (Ben Green's Open Problem 60)

This directory resolves **Problem 60** from Ben Green's *100 Open Problems* (also discussed by J. Solymosi and J. Cilleruelo & A. Granville, 2007):

> **Theorem (`TruthMines.SumsetsOfSquares.sumsets_of_squares`).** There exists an absolute constant $c > 0$ such that for every finite set $A \subseteq \mathbb{N}$ of squares with $|A| \ge 2$,
> $$|A + A| \ge |A|^{1 + c}.$$

## Background and Prior Art

For any finite set $A \subseteq \mathbb{N}$ of squares, classical additive-combinatorial methods give only sub-polynomial growth over $|A|$: Sanders and Konyagin established $|A + A| \ge |A| \exp(\Omega((\log |A|)^{1/6 - o(1)}))$, while Elsholtz and Wurzinger (2024) studied small-cardinality sumsets in the squares. Cilleruelo and Granville (2007) observed that the Bombieri–Lang conjecture for algebraic surfaces of general type would rule out large $M \times M$ grids of squares $u_i + v_j = \square$ ($0 \le i, j < M$) and thereby imply $|A + A| \ge |A|^{1 + c}$.

Here we give a direct, unconditional proof in Lean 4 without assuming Bombieri–Lang or passing to algebraic surfaces or square-root field extensions, working directly over $\mathbb{Q}$ via projective spanning-tree linear-quotient charts and the rational function-field Jacobian bound in `TruthMines.Core.NumberTheory.Vojta.Unbounded`.

## Proof Architecture

* `Defs.lean`: Defines $M \times M$ grids of squares (`IsSquareGrid`), the anti-diagonal scaled weight matrix `weight6` ($2$ on $a + j = 3$, $3$ elsewhere), and coprime normalized $4 \times 4$ square grids (`NormGrid4`). Translating a $4 \times 4$ square grid $(u, v)$ with $v_0 > 0$ by $u_0$ forces every prime factor of $\gcd(u_1 - u_0, u_2 - u_0, u_3 - u_0, v_0 + u_0, v_1 + u_0, v_2 + u_0, v_3 + u_0)$ to occur with even multiplicity (`isSquare_tupleGcd`), yielding a coprime `NormGrid4` tuple with identical projective ratios `ratioVec` modulo $v_3 + u_0$ (`normGrid4_of_squareGrid4`).
* `Additive.lean`: Proves (`green_60_of_no_square_grid`) that if no $M \times M$ grid of squares exists ($M \ge 2$), then the $M$-th representation moment $\sum_{s \in A + A} r_{A + A}(s)^M$ of any finite set of squares $A \subseteq \mathbb{N}$ is bounded by $(M^2 + M)|A|^M$. Comparing with Hölder's lower bound $|A|^{2M} / |A + A|^{M - 1}$ for $|A| > (M^2 + M)^2$ and bridging $2 \le |A| \le \max(2, (M^2 + M)^2)$ via $|A + A| \ge |A| + 1$ yields $|A + A| \ge |A|^{1 + c}$.
* `Charts.lean`: Constructs the finite family `TreeChart` of anchored projective spanning-tree rational charts on the eight signed homogeneous coordinates $(0, z_0, z_1, z_2, -z_3, -z_4, -z_5, -1)$, proves their closed-form logarithmic Jacobian determinant identity (`treeJac_eq_det`), and applies `rationalJacobianBound_of_jointRadical LinearForms.jointRadicalBound` with $\varepsilon = 1/6$ (`normGrid4_vojta_bound`).
* `LocalGlobal.lean`: Combines greedy $p$-adic spanning-tree chart selection at finite places (via an 8-vertex bipartite residue-coloring inequality for `weight6`) with the star chart at infinity and an exact Archimedean transportation identity leaving a net surplus of $2 \log(u_3 + v_3) \ge 2 \log \max(u_3, v_3)$ against the Vojta upper bound $\log \max(u_3, v_3)$, forcing every large `NormGrid4` tuple onto a single nonzero polynomial hypersurface (`normGrid4_vanishing`).
* `Main.lean`: Absorbs finitely many small `NormGrid4` tuples into one nonzero polynomial $P \in \mathbb{Q}[X_0, \dots, X_5]$, partitions any $(3S + 2) \times (3S + 2)$ square grid ($S = 6 \deg P + 1$) into six disjoint coordinate blocks to contradict `MvPolynomial.schwartz_zippel_sum_degreeOf`, and deduces `sumsets_of_squares`.

## References

* B. Green, *100 Open Problems*, Problem 60 (`https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf`).
* J. Cilleruelo and A. Granville, *Lattice points on circles, squares in arithmetic progressions and sumsets of squares*, Additive Combinatorics, CRM Proc. Lecture Notes 43 (2007), 241–262 (`https://doi.org/10.1090/crmp/043/12`).
* J. Solymosi, *Elementary additive combinatorics*, Additive Combinatorics, CRM Proc. Lecture Notes 43 (2007), 29–38.
* C. Elsholtz and L. Wurzinger, *Sumsets in the set of squares*, Quart. J. Math. 75 (2024), 1291–1312 (`https://doi.org/10.1093/qmath/haae044`).
