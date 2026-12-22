# Paterson–Stockmeyer matrix-polynomial evaluation

Foundation track: `circuit-and-proof-complexity` (established forward arithmetic
on supplied numerical data). This is Algorithm B in
[Paterson and Stockmeyer, SIAM J. Comput. 2 (1973), §3.2](https://doi.org/10.1137/0202007),
in the matrix setting for which they motivate counting separately the expensive
matrix-matrix products. [Schwartz and Toledo, §3, equation (1)](https://www.tau.ac.il/~stoledo/Bib/Pubs/PolyEvalPPAM2017.pdf)
also give the explicit matrix partition and discuss the cost. This is the
unpreprocessed blocked Horner algorithm, not Algorithm C or any lower bound.

## Exact goal and model

For every coefficient range `0,…,d` and every block width `k > 0`, one
existing `ArithmeticCircuit` should evaluate the polynomial of the given
real coefficients at the given real square matrix, in any finite dimension.
The circuit is chosen before the coefficients and matrix. The unchanged
`CircuitDag` tracks every instruction and every reused wire; `matrixProducts`
charges a multiplication unless one operand is syntactically a coefficient
input or scalar literal. Such operands really are scalar matrices, so the
uncharged products are matrix scales. Reading an intermediate wire via the
polynomial specialization gives the usual native matrix gate, not an abstract
matrix-power oracle.

[Statement.lean](Statement.lean) defines the exact proposition and proves these
interpretation facts. The target count is at most `(k−1) + floor(d/k)` charged
products, with a separate bound for all instructions. Taking
`k = floor(sqrt(d)) + 1` then gives at most `2 floor(sqrt(d))` for every degree
bound including zero. This is exact arithmetic and not a statement about
roundoff, bit complexity, or recovering unknown inputs.

## Proof plan

1. Append one common chain for `A²,…,Aᵏ`; `1` and `A` are original leaves.
   Track the physical power ports through each extension.
2. For each block, replace the inputs of the shared `mulAddInputs` template by
   the actual coefficient and already available power wires using `spliceDag`.
   The two appended instructions per coefficient position are a scale and an
   addition; positions beyond `d` are literal zero rather than extra inputs.
3. Run Horner over the block values, from the top down, with the single
   previously computed port for `Aᵏ`. Charge one product and one addition per
   step. No power chain is duplicated. Unfold the block recurrence and use the
   ordinary quotient/remainder bijection on the padded coefficient array to
   recover the original polynomial.
4. Apply the existing polynomial algebra homomorphisms to get the numerical
   matrix result and specialize the width. Test both complete and incomplete
   final blocks, including the degree-zero case.

The shared multiplication circuits compute a product of two matrices, and
Brent's general circuit evaluates an arithmetic expression; neither on its own
gives this separate bound on genuine matrix products with shared powers. Mathlib
already supplies matrix multiplication and `Polynomial.aeval`; they are reused
as definitions here, not reimplemented. No new external result is claimed.
