# Curve- and Field-Uniform Sub-Exponential Bounds for Hyperelliptic, Superelliptic, and Mordell Equations

Pure-kernel Lean 4 formalization (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) proving unconditional, curve- and field-uniform sub-exponential height bounds for $S$-integral solutions to general hyperelliptic (`f(x) = b y^2`), superelliptic (`f(x) = b y^m`, $m \ge 3$), and Mordell (`y^2 = x^3 + k`) equations over arbitrary algebraic number fields $K$ of bounded degree $[K : \mathbb{Q}] \le d_{\max}$.

## Main Results

1. **General Hyperelliptic Equations (`hyperelliptic_equation_curve_field_uniform_subexponential`)**:
   For every $d_{\max} \in \mathbb{N}$, $r \ge 3$, and $\varepsilon > 0$, letting $m_r := 4 r (r - 1) (r - 2)$, there exist constants $C_0, C_1 > 0$ depending only on $(d_{\max}, r, \varepsilon)$ such that for every number field $K$ with $[K : \mathbb{Q}] \le d_{\max}$, every separable polynomial $f \in K[X]$ of degree $r$, every $b \in K \setminus \{0\}$, every finite set of finite places $S$, and every $S$-integral solution $(x, y) \in K \times K$ to $f(x) = b y^2$,
   $$h_K(x) \;\le\; C_0 \sum_{j=0}^{r} h_K(f_j) + C_0\, |\mathrm{discr}(K)|^{m_r + \varepsilon}\, \mathrm{rad}_K(f, b)^{m_r - 1 + \varepsilon}\, \exp\!\bigl(C_1\, \psi(\max(r_K(S), 16))\bigr).$$

2. **General Superelliptic Equations (`superelliptic_equation_curve_field_uniform_subexponential`)**:
   For every $d_{\max} \in \mathbb{N}$, $m \ge 3$, $r \ge 3$, and $\varepsilon > 0$, letting $n_{m,r} := m^2 (m - 1) r (r - 1) (r - 2)$, there exist $C_0, C_1 > 0$ depending only on $(d_{\max}, m, r, \varepsilon)$ such that for every $S$-integral solution $(x, y) \in K \times K$ to $f(x) = b y^m$,
   $$h_K(x) \;\le\; C_0 \sum_{j=0}^{r} h_K(f_j) + C_0\, |\mathrm{discr}(K)|^{n_{m,r} + \varepsilon}\, \mathrm{rad}_K(f, b)^{n_{m,r} - 1 + \varepsilon}\, \exp\!\bigl(C_1\, \psi(\max(r_K(S), 16))\bigr).$$

3. **Mordell Equations (`mordell_equation_curve_field_uniform_subexponential`)**:
   Specializing to $y^2 = x^3 + k$ ($k \in K \setminus \{0\}$, $[K : \mathbb{Q}] \le d_{\max}$, $x$ $S$-integral) and bounding $\mathrm{rad}_K(X^3 + k, 1) \le 3^{2 d_{\max}} \mathrm{rad}_K(k)$ via $\mathrm{discr}(X^3 + k) = -27 k^2$,
   $$h_K(x) \;\le\; C_0\, h_K(k) + C_0\, |\mathrm{discr}(K)|^{24 + \varepsilon}\, \mathrm{rad}_K(k)^{23 + \varepsilon}\, \exp\!\bigl(C_1\, \psi(\max(r_K(S), 16))\bigr).$$

### Advances Over Published Literature

- **Over Bérczes–Bugeaud–Győry–Mello–Ostafe–Sha (*Forum Math.* 37(1), 2025, Theorem 2.1)**:
  Completely eliminates the combinatorial $(16 r^3 |S|)^{80 r^4 |S|}$ prefactor (for hyperelliptic equations) and exponential dependence on $|S|$, lowers $Q_S^{20 r^3}$ to the sub-exponential conductor factor $\exp(C_1 \psi(\max(r_K(S), 16)))$, replaces $H(f^*)^{50 d r^4}$ with a linear sum $\sum h_K(f_j)$, and sharpens the Mordell discriminant and radical exponents from $|\mathrm{discr}(K)|^{216}$ and $N_S(k)^{432}$ down to $|\mathrm{discr}(K)|^{24+\varepsilon}$ and $\mathrm{rad}_K(k)^{23+\varepsilon}$.
- **Over von Känel–Matschke (2023)**:
  Extends uniform Mordell/hyperelliptic bounds from $K = \mathbb{Q}$ to arbitrary bounded-degree number fields $[K : \mathbb{Q}] \le d_{\max}$ and arbitrary finite sets of bad places $S$.

## Module Architecture

| File | Main Definitions & Theorems | Role |
| :--- | :--- | :--- |
| [`CurveRadicalAndKummerUnramified.lean`](CurveRadicalAndKummerUnramified.lean) | `curveBadPlaces`, `curveRadicalNorm`, `paramBadPlaces`, `paramRadicalNorm`, `notMem_curveBadPlaces_of_local_units`, `ordPlace_root_mul_sub_eq` | Curve-radical invariant, local unit non-badness criterion, and Kummer divisibility of $m \mid \mathrm{ord}_w(x - \alpha_i)$ outside `S ∪ curveBadPlaces f b` |
| [`HyperellipticCurveUniformBounds.lean`](HyperellipticCurveUniformBounds.lean) | `exists_separable_root_step_extension`, `exists_separable_root_base_extension`, `exists_cyclotomic_step_extension`, `exists_kummer_step_extension`, `abc_height_le_of_unramified_sunit`, `hyperelliptic_equation_curve_field_uniform_subexponential`, `hyperelliptic_equation_curve_field_uniform_witness` | Pointwise tower-step extension builders, unramified $S$-unit height engine, and curve/field-uniform hyperelliptic theorem |
| [`SuperellipticAndMordellUniformBounds.lean`](SuperellipticAndMordellUniformBounds.lean) | `superelliptic_equation_curve_field_uniform_subexponential`, `superelliptic_equation_curve_field_uniform_witness`, `mordell_equation_curve_field_uniform_subexponential`, `mordell_equation_curve_field_uniform_witness` | General superelliptic ($m \ge 3$) and Mordell ($y^2 = x^3 + k$) uniform bounds and explicit $\mathbb{Q}$-witnesses |
| [`Questions.lean`](Questions.lean) | `HyperellipticCurveFieldUniformSubexponential`, `SuperellipticCurveFieldUniformSubexponential`, `MordellEquationCurveFieldUniformSubexponential`, `SuperellipticEffectivePolynomialConductorConjecture` | `@[open_question]` frontier registration |

## Verification

```bash
LEAN_NUM_THREADS=2 lake build TruthMines.SuperellipticAndMordellBounds
python3 tools/verify_lean.py --compiled --require-compiled TruthMines/SuperellipticAndMordellBounds/
python3 tools/check_submission.py --diff upstream/main --run-verifiers
python3 tools/check_records.py
```

## References

- A. Bérczes, Y. Bugeaud, K. Győry, J. Mello, A. Ostafe, and M. Sha, *"Explicit bounds for the solutions of superelliptic equations over number fields"*, *Forum Mathematicum* **37**(1) (2025), 255–274.
- R. von Känel and B. Matschke, *"Solving $S$-unit, Mordell, Thue, Thue–Mahler and generalized Ramanujan–Nagell equations via the Shimura–Taniyama conjecture"*, *Mem. Amer. Math. Soc.* **284** (2023), no. 1409.
