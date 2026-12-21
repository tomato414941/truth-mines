# Super-Polynomial Lower Bounds for Bounded-Depth Symmetric Ideal Proof Systems

- [Defs.lean](Defs.lean): circuit depth (`gateDepth`, `circuitDepth`) on `AlgebraicCircuit`,
  the published non-Boolean axiom linear symmetric Ideal Proof System `IsSymIPSLIN1Refutation`
  (`IsIPSLIN1`: `evalZeroY P = 0` and individual degree `≤ 1` in every non-Boolean axiom
  placeholder), its strictly broader primary-placeholder projection
  `IsSymProjectedPrimaryRefutation` (`IsProjectedPrimaryLinear`), the embeddings
  `IsSymLinearIPSRefutation.toIPSLIN1` and `IsSymIPSLIN1Refutation.toProjectedPrimary`, and the
  `(Sym_n × Sym_n)`-invariant bipartite bijection-trace polynomial equation system
  `bijTraceAxiom r` (`n = 2^{r + 1}`, `k = 2^r`) over `ℚ`.
- [Support.lean](Support.lean): Bochert's `3`-cycle commutator lemma, bounded-index narrow support
  extraction in `Sym_n` (`exists_support_lt_of_bounded_index`), and uniform-fiber orbit counting
  preserving child value multiplicities across `+` and `×` gates (`sum_and_prod_eq_of_count_eq`).
- [CycleIndistinguishability.lean](CycleIndistinguishability.lean): compatible
  permutation-automorphism projected gate groups (`gateGroupL`, `gateGroupR`), signed-displacement
  local cycle isomorphism extension between `(I_n, P_{C_n})` and `(I_n, P_{C_{n/2} ⊔ C_{n/2}})`,
  and the parameterized bounded-depth size lower bound
  `bijTrace_bounded_depth_sym_projected_lower_bound_proof`.
- [UpperBound.lean](UpperBound.lean): Chu–Vandermonde falling-factorial extraction, univariate
  Lagrange coefficient extraction and symmetric `[0, 1]`-quadrature, `O(log n)`-depth matrix-squaring
  propagation of row-sum and row-orthogonality residuals, and the explicit `(Sym_n × Sym_n)`-
  symmetric `y`-linear IPS refutation circuit (`bijTrace_log_depth_sym_ips_lin_upper_bound_proof`).
- [Main.lean](Main.lean): logarithmic-depth polynomial-size `sym-IPS_LIN` upper bound
  (`bijTrace_log_depth_sym_ips_lin_upper_bound`), parameterized projected-primary lower bound
  (`bijTrace_bounded_depth_sym_projected_lower_bound`), explicit `2^{(r / 3)(r / (8 Δ))} ≤ C.size`
  (`n^{Ω(log n / Δ)}`) lower bound for bounded-depth `sym-IPS_LIN'` up to depth `Δ ≤ r / 24`
  (`bijTrace_bounded_depth_sym_ips_lin1_quasipoly_lower_bound`), and the resulting depth separation
  for both `sym-IPS_LIN'` and `sym-IPS_LIN` (`bounded_depth_sym_ips_separation`).

## External problem and scope

- Anuj Dawar, Erich Grädel, Leon Kullmann, and Benedikt Pago,
  [Symmetric Proofs in the Ideal Proof System](https://doi.org/10.4230/LIPIcs.MFCS.2025.40),
  *50th International Symposium on Mathematical Foundations of Computer Science (MFCS 2025)*,
  LIPIcs vol. 345, pp. 40:1–40:18 (full version:
  [arXiv:2504.16820](https://arxiv.org/abs/2504.16820)); Benedikt Pago, *Symmetric Proofs in the
  Ideal Proof System*, Proof Complexity Workshop (PC25) slides, p. 20 (*"Goal: Super-polynomial
  lower bounds for symmetric (linear) IPS. First step: Consider fragments like symmetric
  multilinear formula/constant depth IPS"*).
- Anuj Dawar, Prateek Dwivedi, Benedikt Pago, and Tim Seppelt,
  [Depth Hierarchies for Symmetric Algebraic Circuits](https://arxiv.org/abs/2611.23541),
  `arXiv:2611.23541` (November 19, 2026), Section 1.3 (*Future work*, p. 9: *"An active recent
  line of work has established lower bounds for very restricted fragments of IPS, for example
  ro-ABP or constant depth multilinear IPS proofs [For+21; GHT22; HLT24; Elb+26]. A natural next
  step in this direction would be to attempt lower bounds for bounded depth symmetric IPS proofs"*).

Prior constant-depth IPS size lower bounds (`GHT22`, `HLT24`, `BLRS25` `arXiv:2506.16397`
Theorem 1.6, `Elb+26`) apply only to **multilinear** constant-depth `IPS_LIN'`; without
multilinearity, `BLRS25` Theorem 1.8 showed that Subset-Sum instances admit polynomial-size
constant-depth `IPS_LIN` refutations, and `Daw+25` (`arXiv:2504.16820`, p. 3) showed that
symmetric Subset-Sum admits polynomial-size `sym-IPS_LIN` refutations.

### Input representation of `.trace` vs. certificate cofactor complexity

In the Ideal Proof System (`Grochow–Pitassi 2018`; `Dawar et al. MFCS 2025`, Definitions 3–4), an
IPS certificate `C(x, y) ∈ ℚ[X ⊎ Y]` accesses each axiom `f_y(x)` through an atomic placeholder
variable `y ∈ Y` (`GateLabel.var (Sum.inr .trace)` has depth `0` and size `1` in `C`), and the
refutation identity `C(x, f) = 1` substitutes `y ↦ f_y(x)` via `evalAxioms`. The primary axiom
`bijTraceAxiom r .trace = Tr((U V)^{2^r}) + 1` has polynomial degree `2 · 2^r = n` and is itself
computable by an `O(log n)`-depth, `O(n^3 log n)`-size `(Sym_n × Sym_n)`-symmetric circuit via
iterated matrix squaring (`uvPowSq`).

Even though `C(x, y)` receives the degree-`n` `.trace` axiom for free as a depth-`0` input gate
`y_{.trace}`, deriving `1` modulo the degree-`1`/`2` bijection and Boolean axioms forces the
projected cofactor `g_{.trace}(U, V)` multiplying `y_{.trace}` to evaluate to `1` on a single
`n`-cycle (`Tr((U V)^{n/2}) + 1 = 1`) and to `1 / (n + 1)` on two disjoint `(n/2)`-cycles
(`Tr((U V)^{n/2}) + 1 = n + 1`), using only `(U, V)` as inputs. For `1 ≤ Δ` with `24 Δ ≤ r`, no
`(Sym_n × Sym_n)`-symmetric `IPS_LIN'` circuit of depth `≤ Δ` and size `< 2^{(r / 3)(r / (8 Δ))}`
can compute such a certificate, whereas `O(log n)`-depth `sym-IPS_LIN` propagates row-sum and
row-orthogonality residuals across `r` squarings and extracts the telescoping cofactor `Q_n(S)` in
depth `≤ 12 r + 32` and gate size `≤ 64 (r + 2) n^6`.

**Scope boundaries:** Our lower bounds establish `2^{(r / 3)(r / (8 Δ))} ≤ C.size`
(`n^{Ω(log n / Δ)}`) for unrestricted (non-multilinear, unbounded semantic degree) depth-`≤ Δ`
`(Sym_n × Sym_n)`-symmetric `IPS_LIN'` (and `IPS_LIN`, as well as the broader projected class
`IsSymProjectedPrimaryRefutation`) on `bijTraceAxiom r` over `ℚ` for all `1 ≤ Δ ≤ r / 24`. On
`bijTraceAxiom r` itself, unrestricted-depth `sym-IPS_LIN` succeeds in depth `O(log n)` and
polynomial size `O(n^6 log n)` (`bijTrace_log_depth_sym_ips_lin_upper_bound`); super-polynomial
lower bounds against unrestricted-depth `sym-IPS_LIN` on general tautologies (such as `PHP`) and
against bounded-depth non-linear `sym-IPS` with unbounded degree in `.trace` remain open.
