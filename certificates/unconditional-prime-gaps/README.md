# Exact certificate for the 49-site selection theorem

The heavy claim `denom49-active-tree` checks the three fields of
[`Witness49Certificate`](../../TruthMines/UnconditionalPrimeGaps/UnconditionalPrimeGap240.lean).
The Lean proofs keep this argument explicit. In particular
[the deletion bound](../../TruthMines/UnconditionalPrimeGaps/PrimePairCover.lean)
depends on the same finite check. The only numerical input is the
[pinned witness](witness49.json). It contains the integer polynomial
coefficients and endpoint specifications, with no precomputed integral values.

## Reproduction

Use Python 3, a C++20 compiler with threads and 64-bit GMP with C++ bindings
(`g++` and `libgmp-dev` on Ubuntu). From the repository root run

```sh
python3 -E -B -O tools/verify_certificates.py certificates/unconditional-prime-gaps --tier all
```

The standard tier defers the heavy computation. [manifest.toml](manifest.toml)
requires all eight checks. The five negative checks remove the $1/n$
factor of the tagged sum in `symChebProfile` with the coefficient arrays
unchanged, change one probe coefficient, alter the numerator metadata,
require $v_0\le1.04441500$, and require $J\ge3.9576577$. Each must be
rejected at its intended check.
The three positive checks are as follows.

1. [check_slices.py](check_slices.py) checks the full mark, convolution and
   contraction machinery against 24 directly integrated affine examples
   with up to four active sites.
2. [verify_active_tree.cpp](verify_active_tree.cpp) uses the single and
   double Bromwich identities proved in Lean, exact Laurent arithmetic,
   and runtime depth and divisibility checks. It compares the single-probe
   rectangles and two-probe origin values with direct integrals and saves
   the eight exact results and the five raw site transforms.
3. [verify_cones.cpp](verify_cones.cpp) starts from the four real-space
   convolution lines for the double probe. It uses homogeneous numerator
   polynomials, two finite quotient rings, and cone moments. It separately
   evaluates the background and prime numerator by ordinary simplex moments.
   Only after computing and testing the bounds does it read the first
   program's output. It requires exact rational equality of all eight values
   and polynomial equality of every translated kernel after clearing
   denominators. The mixed orders must also agree separately.

To view both transcripts directly, run the following in the certificate directory.

```sh
build=$(mktemp -d)
python3 -E -B -O bind.py "$build/input"
g++ -std=c++20 -O3 -Wall -Wextra -Werror -pthread verify_active_tree.cpp -lgmpxx -lgmp -o "$build/tree"
g++ -std=c++20 -O3 -Wall -Wextra -Werror -pthread verify_cones.cpp -lgmpxx -lgmp -o "$build/cones"
python3 -E -B -O check_slices.py "$build/tree"
"$build/tree" "$build/input" --save "$build/values"
"$build/cones" "$build/input" "$build/values"
```

## Scope and verification boundary

[bind.py](bind.py) checks the arrays against the pinned Lean definitions,
pins the reduction files including the final proposition, and matches
the actual five inequalities to the metadata. The binding covers all ten
project modules reached by starting at `Witness49Certificate`,
`canonicalProbedThreeArrayEnergy`, `F49`, `U49` and `pkt49` and following
project constants in the compiled types and bodies, including constructor
types of inductive declarations. In particular
[the polynomial definitions](../../TruthMines/UnconditionalPrimeGaps/ChebyshevTubeAlgebra.lean)
fix the Chebyshev recurrence, argument, scale and normalization, and
[the energy definitions](../../TruthMines/UnconditionalPrimeGaps/ProbedOrdinarySieveCore.lean)
fix the packet, support and canonical pairings. Refreshing a digest requires
rechecking its mathematical translation. The profile control edits a copy
of the original source in memory and follows the usual hash check.

The two C++ programs
share the input, the mathematically specified combinations of terms, GMP
and the compiler. They have separate polynomial, kernel, mark, product,
and moment implementations. The [derivation](DERIVATION.md) gives both
mathematical translations and the common inverse cone identities.
Those translations, including the passage from the analytic integrals to
finite arithmetic, remain part of the external verification boundary.
The agreement test detects computational discrepancies. It does not
formally verify the translations in Lean.

Even the two simplex integrals require large polynomial products. The
untagged degree-56 factor alone occurs 46 times in both computations.
The two extra fibers use polynomials through degree 49 and factorial
moments in 48 common variables. The reduced rational denominators
for $v_0$ and $J$ have 37,533 and 37,219 bits, respectively. In an
earlier kernel implementation, checking just the shared high-fold
background powers with 48-mode certified enclosures exhausted memory
(exit 137 after 240 seconds on a machine with under 10 GiB of RAM).
The difficulties already occur before the six active terms. Both
simplex integrals are therefore included in the external check, with
a direct second computation of the exact rationals.

## Reproduction intervals

Both endpoints are integers in units of $10^{-16}$. Each quantity is
formed over the rationals and rounded outwards only for display.

| Quantity | Lower | Upper |
| --- | ---: | ---: |
| `v0_49` | 10444153609622706 | 10444153609622707 |
| `v1ll_49` | 450978928972472 | 450978928972473 |
| `v2hh_49` | 31971302795767 | 31971302795768 |
| `vL_49` | 4373880055445824 | 4373880055445825 |
| `v2lh_49` | -1350307033687290 | -1350307033687289 |
| `v3_49` | -10963685266139431 | -10963685266139430 |
| `v4_2h_49` | 6902398756074557 | 6902398756074558 |
| `vActive49` | -554763256538098 | -554763256538097 |
| `I49` | 9889390353084609 | 9889390353084610 |
| `J49` | 39576576365065882 | 39576576365065883 |
| `J49/I49` | 40019227628851272 | 40019227628851273 |

Thus $-104441498<10^8 V_a<-5547632$ for $V_a=$ `vActive49`.
The slack to the stricter upper bound is at least $56538097/10^{16}$.
The Lean comparison uses the wider enclosure
$0<I<98893905/10^8$ and the floor $J\ge39576576/10^7$.
It follows that $J/I>25000/6247$, the bound used for all selection parameters.
