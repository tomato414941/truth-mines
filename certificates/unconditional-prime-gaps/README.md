# Exact 49-site denominator certificate

The heavy claim `denom49-active-tree` verifies
[`Witness49Certificate`](../../TruthMines/UnconditionalPrimeGaps/UnconditionalPrimeGap240.lean).
This includes both strict `Denom49ActiveTreeCert` endpoints, the background
bounds and the numerator floor. The theorem statements in Lean retain this argument. The external computation
uses the same witness and the six specified integrals. It does not assume
any numerical values for the integrals. See [DERIVATION.md](DERIVATION.md)
for the transform identities, multiplicities, truncation bounds and exact inversion.

## Run from the repository root

Use Python 3, a C++20 compiler with threads and 64-bit GMP with C++ bindings
(`g++` and `libgmp-dev` on Ubuntu).

```sh
python3 -E -B -O tools/verify_certificates.py certificates/unconditional-prime-gaps --tier all
```

The standard tier defers this computation. The manifest checks the SHA-256
of [witness49.json](witness49.json). [bind.py](bind.py) compares each array
with the pinned Lean source and rejects a one-unit change in the high probe.
The executable also rejects the false background bound $v_0\le1.04441500$.
The positive check runs the signed convolution controls, compares each
single-probe rectangle integral at $(132,118)$ against direct polynomial
integration, checks the two-probe density at the origin for all three
band pairs, recomputes the 49-site background and the prime numerator, then evaluates
all six terms.
It uses integer polynomial products and rational arithmetic. The trust
boundary includes the documented analytic translation, the checker and
binding code, compiler, GMP and runtime.

To see the values printed by the positive check directly, run

```sh
cd certificates/unconditional-prime-gaps
build=$(mktemp -d)
python3 -E -B -O bind.py "$build/input"
g++ -std=c++20 -O3 -Wall -Wextra -Werror -pthread verify_active_tree.cpp -lgmpxx -lgmp -o "$build/tree"
"$build/tree" "$build/input"
```

## Reproduction intervals

Both endpoints below are integers in units of $10^{-16}$. They enclose the
separately evaluated summands, including both parts of `vL_49` and `v4_2h_49`.
The executable adds the exact rationals before printing, so a combined row
may print a tighter interval. All six terms have zero approximation and
quadrature error.

| Quantity | Lower | Upper |
| --- | ---: | ---: |
| `v0_49` | 10444153609622706 | 10444153609622707 |
| `v1ll_49` | 450978928972472 | 450978928972473 |
| `v2hh_49` | 31971302795767 | 31971302795768 |
| `vL_49` | 4373880055445824 | 4373880055445826 |
| `v2lh_49` | -1350307033687290 | -1350307033687289 |
| `v3_49` | -10963685266139431 | -10963685266139430 |
| `v4_2h_49` | 6902398756074557 | 6902398756074559 |
| `vActive49` | -554763256538101 | -554763256538093 |
| `I49` | 9889390353084605 | 9889390353084614 |
| `J49` | 39576576365065882 | 39576576365065883 |

In particular $10^8 v_{\rm active}$ lies strictly between $-104441498$ and
$-5500199$. Its unscaled upper slack is at least $4743356538093/10^{16}$.
Using the independently evaluated background gives
$I\le9889390353084614/10^{16}$, hence

$$
 \frac{J}{I}\ \ge\ \frac{3957655/10^6}{9889390353084614/10^{16}}
 > 4.00192009689.
$$

The numerator floor gives a conservative lower bound. Using the actual numerator
in the table gives $4.00192276288512<J/I<4.00192276288513$. The Lean implication uses the two strict endpoints together with the wider
background bounds and numerator floor. The checker repeats the strict ratio test separately.
