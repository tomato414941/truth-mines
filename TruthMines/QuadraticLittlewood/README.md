# Quadratic Littlewood Approximation on Badly Approximable Pairs

On the set $\mathbf{Bad}$ of badly approximable real numbers, every pair $(\alpha, \beta) \in \mathbf{Bad} \times \mathbf{Bad}$ satisfies the universal quadratic lower bound

$$q^2 \|q \alpha\| \|q \beta\| \ge c(\alpha, \beta) > 0 \qquad (\forall q \ge 1),$$

so $O(1)$ is the optimal simultaneous Diophantine approximation rate on $\mathbf{Bad} \times \mathbf{Bad}$ (`IsBadlyApproximable.quadratic_floor`), and boundedness of $q^2 \|q\alpha\| \|q\beta\|$ along an infinite sequence of denominators (`QuadraticLittlewoodBounded α β`) implies Littlewood's conjecture $\liminf_{q \to \infty} q \|q\alpha\| \|q\beta\| = 0$ at the sharpest possible scale (`QuadraticLittlewoodBounded.littlewoodPair`).

In *On the Littlewood conjecture in simultaneous Diophantine approximation*, *J. London Math. Soc.* **73** (2006), 355–366, Section 4 and **Question 2 (p. 365)** (see also *Adv. Stud. Pure Math.* **49** (2007) and Yann Bugeaud, *Publ. Math. Besançon* 2014/1, 5–18), Boris Adamczewski and Yann Bugeaud asked:

> **Question 2 (Adamczewski–Bugeaud, 2006).** *Given $\alpha \in \mathbf{Bad}$, does there exist $\beta \in \mathbf{Bad}$ with $1, \alpha, \beta$ linearly independent over $\mathbb{Q}$ such that*
> $$\liminf_{q \to +\infty} q^2 \|q \alpha\| \|q \beta\| < +\infty\text{?}$$

Their **Theorem 6 (p. 365)** established an affirmative answer when $\alpha \in \mathbf{Bad}$ is non-quadratic and its continued fraction expansion begins in infinitely many palindromes, taking $\beta$ to be an invertible rational homography $\beta = \frac{A\alpha + B}{C\alpha + D} \in \mathrm{PGL}_2(\mathbb{Q}) \cdot \alpha$ (such as $\beta = \alpha^{-1}$). Both Littlewood's conjecture and Question 2 for arbitrary $\alpha \in \mathbf{Bad}$ remain open.

This package advances Question 2 and the Section 4 rational-homography program through three machine-checked Lean 4 theorems:

1. **All-or-nothing rigidity and mirror characterization for rational homographies** (`homography_quadraticLittlewood_characterization` in [HomographyRigidity.lean](HomographyRigidity.lean));
2. **Affirmative resolution of Question 2 with continuum-many non-homographic witnesses for all non-quadratic eventually-recurrent $\alpha \in \mathbf{Bad}$** (`question2_affirmative_of_eventuallyRecurrentCF` and `question2_eventuallyRecurrent_continuum` in [RecurrentReversalTree.lean](RecurrentReversalTree.lean));
3. **Strict separation between Question 2 and the rational-homography ansatz** (`homography_question2_strict_separation` in [HomographySeparation.lean](HomographySeparation.lean)), constructing an explicit recurrent non-quadratic $\alpha_* = \mathrm{sepVal} \in (0, 1) \cap \mathbf{Bad}_3$ for which *every* $\mathbb{Q}$-linearly independent rational homography $\beta \in \mathrm{PGL}_2(\mathbb{Q}) \cdot \alpha_*$ (including $\alpha_*^{-1}$) satisfies $\liminf_{q \to \infty} q^2 \|q\alpha_*\| \|q\beta\| = +\infty$, whereas $2^{\aleph_0}$ independent witnesses $\beta \in (0, 1) \cap \mathbf{Bad}_3$ satisfy $q^2 \|q\alpha_*\| \|q\beta\| \le 1$ infinitely often.

## Headline theorems

### 1. Rational-homography rigidity (`HomographyRigidity.lean`)

Let $\alpha \in \mathbf{Bad}$ be non-quadratic (`IsBadlyApproximable α` and `Nonquadratic α`), and let $q_m$ denote the $m$-th continuant denominator `word (gaussD (α - ⌊α⌋)) 0 m 0 0` of $\alpha - \lfloor \alpha \rfloor$, so that $q_{m-1}/q_m$ (`word ... 0 m 0 1 / word ... 0 m 0 0`) is the value of the reversed prefix $[0; a_m, a_{m-1}, \dots, a_1]$.

**Theorem (`homography_quadraticLittlewood_characterization`).** The following four conditions are pairwise equivalent:

- **(i)** There exists an invertible rational homography $\beta \in \mathrm{PGL}_2(\mathbb{Q}) \cdot \alpha$ (`IsRationalHomographyOf α β`) such that $1, \alpha, \beta$ are $\mathbb{Q}$-linearly independent and `QuadraticLittlewoodBounded α β` holds.
- **(ii)** Every invertible rational homography $\beta \in \mathrm{PGL}_2(\mathbb{Q}) \cdot \alpha$ satisfies `QuadraticLittlewoodBounded α β`.
- **(iii)** `QuadraticLittlewoodBounded α α⁻¹` holds.
- **(iv)** There exist $\gamma \in \mathrm{PGL}_2(\mathbb{Q}) \cdot \alpha$ and $K > 0$ such that $|\gamma - q_{m-1}/q_m| \le K / q_m^2$ for infinitely many $m \in \mathbb{N}$.

In particular, within the $\mathrm{PGL}_2(\mathbb{Q})$-orbit of any non-quadratic $\alpha \in \mathbf{Bad}$, bounded quadratic simultaneous approximation is an **all-or-nothing orbit invariant**: either every rational homography works (including $\alpha^{-1}$), or no $\mathbb{Q}$-linearly independent rational homography works at all. As an immediate corollary, `palindromic_prefix_quadraticLittlewood_homography` recovers Adamczewski–Bugeaud Theorem 6 in full $\mathrm{PGL}_2(\mathbb{Q})$ generality.

*Proof outline.* First, `IsRationalHomographyOf.isBadlyApproximable` proves that $\mathbf{Bad}$ is invariant under $\mathrm{PGL}_2(\mathbb{Q})$. On $\mathbf{Bad} \times \mathbf{Bad}$, a bounded product $q^2 \|q\alpha\| \|q\beta\| \le C_0$ decouples via the bad-approximation lower bounds of $\alpha$ and $\beta$ into simultaneous $O(1/q)$ rational approximations $|q x_0 - p| \le C_1 / q$ and $|q \beta - r| \le C_2 / q$ ($x_0 = \alpha - \lfloor \alpha \rfloor$). Writing $(q, p) = u (q_m, p_m) + v (q_{m-1}, p_{m-1})$ in the continuant basis (`homography_bezout_step`), boundedness of partial quotients forces $(u, v)$ and an auxiliary integer shear offset $w$ into a fixed finite box. By infinite pigeonhole over the `Frequently` filter, a single integer tuple $(u, v, w)$ recurs infinitely often (`mirror_homography_of_fixed_tuple`), producing an explicit Möbius transform $\gamma \in \mathrm{PGL}_2(\mathbb{Q}) \cdot \alpha$ within $O(1/q_m^2)$ of $q_{m-1}/q_m$ (with non-zero determinant certified by $C \neq 0$ from `linearIndependent_homography_iff`). Conversely, if $|\gamma - q_{m-1}/q_m| \le K / q_m^2$ infinitely often, clearing integer denominators of $\gamma = (A x_0 + B)/(C x_0 + D)$ and evaluating at multiples $q = |D q_m + C q_{m-1}|$ yields `QuadraticLittlewoodBounded α β` for every $\beta \in \mathrm{PGL}_2(\mathbb{Q}) \cdot \alpha$ (`quadraticLittlewoodBounded_of_mirror_homography`).

### 2. Continuum-many witnesses for eventually-recurrent $\alpha \in \mathbf{Bad}$ (`RecurrentReversalTree.lean`)

Say that $\alpha$ has an *eventually recurrent* continued fraction (`IsEventuallyRecurrentCF α`) if there exists a tail offset $c \in \mathbb{N}$ such that every finite prefix of the shifted sequence $w(n) = d(c + n)$ ($d = \mathrm{gaussD}(\alpha - \lfloor \alpha \rfloor)$) reappears at some positive shift $j \ge 1$ (`IsRecurrentSeq w`). This class contains all numbers with palindromic prefixes as well as all non-quadratic Sturmian, minimal, or recurrent symbolic expansions over bounded partial quotients, including asymmetric subshifts with zero large palindromes.

**Theorem (`question2_affirmative_of_eventuallyRecurrentCF` and `question2_eventuallyRecurrent_continuum`).** For every non-quadratic $\alpha \in \mathbf{Bad}$ with an eventually recurrent continued fraction (with recurrent tail $w(n) = d(c + n)$ bounded by $M$), the set of real numbers $\beta \in (0, 1)$ satisfying simultaneously:

1. $\beta \in \mathbf{Bad}$ with partial quotients bounded by the **same** bound $M$ (`Alphabet (gaussD (β - ⌊β⌋)) M`),
2. $1, \alpha, \beta$ are $\mathbb{Q}$-linearly independent,
3. $\beta \notin \mathrm{PGL}_2(\mathbb{Q}) \cdot \alpha$ (`¬ IsRationalHomographyOf α β`), and
4. $q^2 \|q \alpha\| \|q \beta\| \le 8 q_c(\alpha)^2$ for arbitrarily large $q \ge 1$ (and $\le 1$ when $c = 0$, `cantorVal_quadraticLittlewood_le_one`), hence `QuadraticLittlewoodBounded α β`,

has cardinality **`Cardinal.continuum`** ($2^{\aleph_0}$).

*Proof outline.* Because $\alpha$ is non-quadratic, $w$ is not ultimately periodic (`nonquadratic_iff_not_ultimatelyPeriodic`, `not_ultimatelyPeriodic_shift`). By a Morse–Hedlund left-extension lemma (`recurrent_not_periodic_branching`), every prefix $w[0..L)$ admits two return indices $j_0, j_1 \ge 1$ whose reversed prefixes $w[0..j_0)^{\mathrm{rev}}$ and $w[0..j_1)^{\mathrm{rev}}$ diverge before $\min(j_0, j_1)$. Iterating this binary choice along $\omega \in \{0, 1\}^{\mathbb{N}}$ yields an injective Cantor map $\omega \mapsto \beta_\omega = \mathrm{cantorVal}(\omega) \in (0, 1) \cap \mathbf{Bad}_M$ (`cantorVal_injective`). Along each branch stage $L = \mathrm{cantorLen}(\omega, k)$, the continuant matrix transpose identity $M(w_1 \dots w_L)^{\top} = M(w_L \dots w_1)$ (`word_rev_eq_transpose`, `center_rev_eq_ratio`) aligns a full convergent denominator $Q = q_{c + L}(\alpha)$ of $\alpha$ with the denominator $q_L(w) = q_L(\beta_\omega)$ of $\beta_\omega$: submultiplicativity $Q \le 2 q_c(\alpha) q_L(w)$ (`word_00_add_le_two_mul`) gives $\|Q \alpha\| \le 1/Q$ and $\|Q \beta_\omega\| \le 2 q_c(\alpha) / (q_L(w) Q)$, whence $Q^2 \|Q\alpha\| \|Q\beta_\omega\| \le 8 q_c(\alpha)^2$. Subtracting the countable union of the $\mathbb{Q}$-span $\{r + s\alpha : r, s \in \mathbb{Q}\}$ and the $\mathrm{PGL}_2(\mathbb{Q})$-orbit (`countable_dependent_or_homography`) leaves `Cardinal.continuum` independent non-homographic witnesses.

### 3. Strict separation from rational homographies (`HomographySeparation.lean`)

To show that Adamczewski and Bugeaud's rational-homography ansatz from Section 4 cannot resolve Question 2 even among recurrent elements of $\mathbf{Bad}_3$, we construct an explicit lacunary block hierarchy `sepStage` over $\{1, 2, 3\}$:

$$U_0 = [1, 2, 3], \qquad U_{j+1} = U_j \mathbin{+\!+} 1^{L_j} \mathbin{+\!+} 3^{L_j} \mathbin{+\!+} U_j \mathbin{+\!+} 3^{L_j},$$

with continuant denominator $Q_j = q_{|U_j|}(U_j)$ and super-lacunary run lengths $R_j = 20 Q_j + j + 10$, $L_j = 2 R_j$. Its projective limit `sepD` defines $\alpha_* = \mathrm{sepVal} \in (0, 1) \cap \mathbf{Bad}_3$.

**Theorem (`homography_question2_strict_separation`).** The explicit constant $\alpha_* = \mathrm{sepVal} \in (0, 1)$ is badly approximable with partial quotients in $\{1, 2, 3\}$ and non-quadratic, and satisfies:

- **Total failure of rational homographies:** $\neg\,\mathrm{QuadraticLittlewoodBounded}(\alpha_*, \alpha_*^{-1})$ (`sepVal_not_quadraticLittlewood_inv`), and for **every** $\beta \in \mathrm{PGL}_2(\mathbb{Q}) \cdot \alpha_*$ linearly independent from $1, \alpha_*$ over $\mathbb{Q}$, $\neg\,\mathrm{QuadraticLittlewoodBounded}(\alpha_*, \beta)$ (`sepVal_no_independent_homography_quadraticLittlewood`);
- **Continuum-many Question 2 witnesses:** the set of $\beta \in (0, 1) \cap \mathbf{Bad}_3$ linearly independent from $1, \alpha_*$ over $\mathbb{Q}$ (outside $\mathrm{PGL}_2(\mathbb{Q}) \cdot \alpha_*$) such that $q^2 \|q \alpha_*\| \|q \beta\| \le 1$ for arbitrarily large $q \ge 1$ has cardinality **`Cardinal.continuum`**.

*Proof outline.* Because $U_j$ embeds twice inside $U_{j+1}$ (once at index $0$ and once at the positive shift $|U_j| + 2 L_j$), `sepD` is recurrent (`sepD_recurrent`) and non-periodic (`sepD_not_ultimatelyPeriodic`), so Headline Theorem 2 with $c = 0, M = 3$ supplies $2^{\aleph_0}$ witnesses with constant $1$. To rule out all independent rational homographies, by Headline Theorem 1 (`homography_quadraticLittlewood_characterization`) it suffices to refute mirror approximation $|\gamma - q_{m-1}/q_m| \le K / q_m^2$ infinitely often for every $\gamma \in \mathrm{PGL}_2(\mathbb{Q}) \cdot \alpha_*$ (`sepVal_no_mirror_homography`). Because every $U_j$ ($j \ge 1$) ends in $3^{L_{j-1}}$ (`sepD_trailing_threes`), every index $m \in [|U_j|, |U_{j+1}|)$ falls into one of two regimes:

- **Zones 1, 2, and 4 (`no_two_run_prefix_approx`):** The reversed prefix $y_m = q_{m-1}/q_m$ begins with $a^s b^{2T}$ ($a, b \in \{1, 3\}$, $T \ge j$), lying within $2 / 4^T$ of one of finitely many quadratic irrationals $[0; a^s, b^\infty]$ when $s$ is bounded or $[0; a^\infty]$ when $s \to \infty$. Since $\gamma$ is non-quadratic (`IsRationalHomographyOf.nonquadratic`), its distance to this finite set of quadratic irrationals is strictly positive, ruling out large $j$.
- **Zone 3 (`no_zone3_mirror_approx`):** Here $m = |U_j| + 2 L_j + m'$ ($1 \le m' \le |U_j|$). Replacing `sepD` after $|U_j|$ by $1^\infty$ approximates $\gamma$ within $O(4^{-R_j})$ by $\gamma_\xi \in \mathbb{Q}(\sqrt{5})$, root of an integer quadratic $P(y) = a y^2 + b y + c$ of discriminant $b^2 - 4ac = 5 \Delta^2$ and height $O(H^2 Q_j^2)$ (`homography_tail_one_quad`). Simultaneously, $y_m$ begins with $U_j[0..m')^{\mathrm{rev}} 3^{L_j}$, lying within $2 / 4^{R_j}$ of $\theta \in \mathbb{Q}(\sqrt{13})$, root of an integer quadratic $Q(y) = e y^2 + f y + g$ ($e \neq 0$, `denom13_ne_zero`) of discriminant $f^2 - 4eg = 13$ and height $\le 10 Q_j^2$ (`reversed_tail_three_quad`). By the resultant identity $4 e^2 P(\theta) P(y_2) = M^2 - 65 \Delta^2$ (`resultant_quad_identity`) and irrationality of $\sqrt{65}$ (`sq_ne_65_mul_sq_int`), $|4 e^2 P(\theta) P(y_2)| \ge 1$, whereas $R_j = 20 Q_j + j + 10$ forces $|4 e^2 P(\theta) P(y_2)| = O(H^4 Q_j^{12} / 4^{R_j}) = O(4^{-j}) < 1$, a contradiction.

## Module structure

| File | Role |
| --- | --- |
| [Foundations.lean](Foundations.lean) | `IsBadlyApproximable`, `QuadraticLittlewoodBounded`, universal quadratic floor on $\mathbf{Bad} \times \mathbf{Bad}$, equivalence with bounded continued-fraction partial quotients, Lagrange non-quadraticity criterion, and continuant reversal transpose identities. |
| [HomographyRigidity.lean](HomographyRigidity.lean) | $\mathrm{PGL}_2(\mathbb{Q})$-invariance of $\mathbf{Bad}$, 4-way all-or-nothing rational-homography characterization (`homography_quadraticLittlewood_characterization`), and palindromic-prefix corollary (`palindromic_prefix_quadraticLittlewood_homography`). |
| [RecurrentReversalTree.lean](RecurrentReversalTree.lean) | Morse–Hedlund prefix-branching lemma, binary Cantor tree `cantorVal`, and `Cardinal.continuum`-many non-homographic Question 2 witnesses (`question2_affirmative_of_eventuallyRecurrentCF`, `question2_eventuallyRecurrent_continuum`). |
| [HomographySeparation.lean](HomographySeparation.lean) | Lacunary block construction `sepVal`, quadratic-field resultant separation $\mathbb{Q}(\sqrt{5})$ vs. $\mathbb{Q}(\sqrt{13})$, and strict separation theorem (`homography_question2_strict_separation`). |

## Verification

From the repository root:

```sh
lake build TruthMines.QuadraticLittlewood.HomographySeparation
python3 -E -B tools/verify_lean.py --compiled --require-compiled \
  TruthMines/QuadraticLittlewood/Foundations.lean \
  TruthMines/QuadraticLittlewood/HomographyRigidity.lean \
  TruthMines/QuadraticLittlewood/RecurrentReversalTree.lean \
  TruthMines/QuadraticLittlewood/HomographySeparation.lean
```

## References

- Boris Adamczewski and Yann Bugeaud, *On the Littlewood conjecture in simultaneous Diophantine approximation*, *J. London Math. Soc.* **73** (2006), 355–366 (Section 4 and Question 2, p. 365).
- Boris Adamczewski and Yann Bugeaud, *Palindromic continued fractions*, *Ann. Inst. Fourier (Grenoble)* **57** (2007), 1557–1574; *Adv. Stud. Pure Math.* **49** (2007), 1–20.
- Yann Bugeaud, *Around the Littlewood conjecture in Diophantine approximation*, *Publ. Math. Besançon Algèbre Théorie Nr.* **2014/1** (2014), 5–18.
