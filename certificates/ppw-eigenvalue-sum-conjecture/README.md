# Certificate: Planar Payne–Pólya–Weinberger Eigenvalue Sum Conjecture (`ppw-eigenvalue-sum-conjecture`)

This certificate family discharges `PlanarPPWBartaCoverHolds` in
[`TruthMines/PPWEigenvalueSumConjecture/CertificateData.lean`](../../TruthMines/PPWEigenvalueSumConjecture/CertificateData.lean),
completing the proof in [`TruthMines/PPWEigenvalueSumConjecture/Main.lean`](../../TruthMines/PPWEigenvalueSumConjecture/Main.lean)
that every bounded open planar set $\Omega \subset \mathbb{R}^2$ equipped with a weak Dirichlet
spectrum `S : DirichletFirst3Spectrum Ω` satisfies

$$\frac{\lambda_2(\Omega) + \lambda_3(\Omega)}{\lambda_1(\Omega)} \le 2 K_2 = 2\,\frac{j_{1,1}^2}{j_{0,1}^2} \approx 5.077467934178.$$

## Contents

- `certificate_data.json` — Exact dyadic rational coefficients (`denom = 2^30`, `h_den = 200`) for
  9 contiguous anisotropy slabs partitioning $h \in [0, 1]$:
  - **Slab 0 (`regime1_oh2_disk`, $h \in [0, 36/200]$)**: exact $O(h^2)$-divided concave lower bound
    on the unit disk $\{|y| \le 1\}$, resolving the $h \to 0^+$ isotropic degeneracy where the
    $O(h^0)$ Song–Zhang Barta deficit and $O(h^1)$ first variation vanish identically.
  - **Slabs 1–5 (`regime2_disk`, $h \in [36/200, 170/200]$)**: piecewise-$C^2$ disk-supported
    weights and endpoint vector fields with perspective concavity across each $h$-slab.
  - **Slabs 6–8 (`regime2_ellipse`, $h \in [170/200, 200/200]$)**: piecewise-$C^2$ weights and
    vector fields supported on elongated ellipses $\{(y_1 / R_1)^2 + (y_2 / R_2)^2 \le 1\}$
    ($R_2 = 28/25$, $R_1 \in \{11/4, 149/50, 159/50\}$), resolving the $h \to 1^-$ strip degeneration.
- `verify.cpp` — Standalone C++20 verifier using IEEE-754 hardware `FE_UPWARD` directed-rounding
  interval arithmetic (`__float128` 113-bit startup Bessel-quotient enclosures projected outward to
  `binary64` intervals with 2nd-order Taylor `Jet2` adaptive 2D branch-and-bound). Zero external
  dependencies and zero `assert()` calls.
- `verify_arb.py` — Independent Python verifier using 128-bit `python-flint` Arb ball arithmetic and
  2nd-order Taylor `Jet2` adaptive 2D branch-and-bound, runnable under `python3 -E -B -O` with zero
  `assert` statements.
- `manifest.toml` — `tier = "standard"` manifest executing both independent full-cover verifiers over
  all 9 slabs ($h \in [0, 1]$) together with 6 tampered negative checks.
