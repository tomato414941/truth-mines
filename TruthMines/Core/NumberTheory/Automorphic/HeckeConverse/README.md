# Hecke's converse theorem at level one

Foundation track: [gln-automorphic, stage 2](../../../FOUNDATIONS.md). Classical target,
not a new open-problem claim. This work is disjoint from the local GL(n)
Iwasawa/Satake interface and the Rankin–Selberg coefficient comparison.

**Statement.** Let $k>0$ be an even integer. Let the sequence $a_n$ grow
at most polynomially, with $a_0=0$. Suppose the completed Dirichlet series
$\Lambda(s)=(2\pi)^{-s}\Gamma(s)\sum_{n\ge1}a_n n^{-s}$ from a right
half-plane extends to an entire function bounded on every fixed closed
vertical strip and satisfying $\Lambda(s)=i^k\Lambda(k-s)$.
Then $\sum_{n\ge1}a_n e^{2\pi i n\tau}$ is a cusp form of weight $k$ on
the full modular group. The Lean conclusion produces Mathlib's actual
`CuspForm` together with a convergent Fourier series at every point of the
upper half-plane. It does not assume the transformation law, an Euler
product, rapid decay inside the strips, or a previously constructed modular
form. This is the classical level-one, holomorphic, entire (cuspidal)
version, not Weil's general twisted converse theorem nor its GL(3) analogue.

**Proof design.** Polynomial growth implies local normal convergence and
decay at the cusp. Mellin transformation of the Fourier series on the
positive imaginary axis gives the proposed completion on a right
half-plane. To invert and reflect, multiply the contour integrand by
$\exp(\epsilon(s-k/2)^2)$, with $\epsilon>0$. This factor is invariant
under $s\mapsto k-s$. Its horizontal-edge decay permits a contour shift
using strip boundedness alone. Let $\epsilon\to0^+$ on the two boundary
lines, using Gamma decay on the right and the functional equation on the
left. The identity theorem extends the resulting $S$-transformation from
the positive imaginary axis to the upper half-plane. Translation by $T$
comes directly from the Fourier series. These two generators give the
full modular transformation law and the unique cusp orbit supplies the
remaining vanishing condition.

**Interface and Draft status.** `Basic.lean` imports Mathlib's `LSeries`,
`CuspForm`, Mellin inversion, and the existing Core
`ExtendedRiemannHypothesis.Rectangle` API. `LevelOneConverse` is the
precise **unproved target**. The norm of the Gaussian contour kernel, the
finite rectangle shift from Cauchy's theorem, and the assembly from
the two generator laws and cusp decay are proved. `Contour.lean` proves
`mellinInv_line_shift`, the unregularized line shift using only strip
boundedness and endpoint vertical integrability, by Gaussian damping and
dominated convergence. `Fourier.lean` proves local holomorphy, translation invariance, and cusp decay of the actual Fourier candidate. `Gamma.lean` proves an integrable vertical majorant without Stirling. `RightLine.lean` establishes termwise inverse Mellin transformation of the gamma times Dirichlet series on an absolutely convergent line. These results do not yet prove the full converse.

**References.** Keith Conrad, [*Modular Forms*, §9](https://ctnt-summer.math.uconn.edu/wp-content/uploads/sites/1632/2016/02/CTNTmodularforms.pdf#page=36);
[Stanford converse-theorem seminar, lecture 1](https://math.stanford.edu/~conrad/conversesem/Notes/L1.pdf).
Mathlib's `NumberTheory.ModularForms.LFunction` treats the forward
direction, starting from a modular form; this module targets the reverse implication.
