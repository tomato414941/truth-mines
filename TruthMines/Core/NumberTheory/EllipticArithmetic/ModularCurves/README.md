# Modular curves: the \(\Gamma_0(N)\) cusp interface

Foundation track: [elliptic-iwasawa](../../../FOUNDATIONS.md). The cusp set is
Mathlib's \`CuspOrbits\` of the real image of \`CongruenceSubgroup.Gamma0\`,
not a second quotient model. The same cusp boundary will be used for modular
symbols and their period integrals.

## Checked result

\`gamma0CuspWidth_isLeast\` proves the classical width formula at every cusp
coordinate: for \(N>0\) and \(g\in\operatorname{SL}_2(\mathbb Z)\) with bottom
left entry \(c\), the least positive integer \(t\) such that
\(g T^t g^{-1}\in\Gamma_0(N)\) is \(N/\gcd(N,c^2)\). This follows by computing
the lower-left entry \(-tc^2\) and cancelling the gcd in its integer
divisibility condition. It applies also to \(c=0\). See Saha,
[The Manin constant and p-adic bounds at cusps](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/2230-17.pdf),
“Some facts on cusps.”

## Next theorem, not claimed proved

\`TargetGamma0CuspClassification\` states the classical all-level classification
with the actual Mathlib orbit on the left, and \((d,u)\) with \(d\mid N\) and
\(u\in(\mathbb Z/\gcd(d,N/d)\mathbb Z)^\times\) on the right. Its label
properties specify gcd of the original denominator and the numerator residue
on normalized columns. See [Doan–Kim–Lang–Tan, Lemma 3.3](https://arxiv.org/abs/2601.01324).

For matrices \(g,h\) with bottom rows \((c,d),(c',d')\),
\`cuspTransport_lowerLeft\` proves that the lower-left entry of
\(hT^t g^{-1}\) is \(c'd-cd'-tcc'\). The remaining proof connects this
condition to the Mathlib orbit relation via the stabilizer of infinity, then
solves it by Bézout. Surjectivity of unit reduction modulo a divisor provides
normalized representatives; the equal-denominator congruence gives
injectivity. This path does not require a parallel projective-line quotient.
