# Super-Polynomial Lower Bounds for Bounded-Depth Symmetric Ideal Proof Systems

- [Defs.lean](Defs.lean): circuit depth (`gateDepth`, `circuitDepth`) on `AlgebraicCircuit`,
  primary-placeholder linear symmetric Ideal Proof Systems (`IsPrimaryLinear`,
  `IsSymIPSLIN1Refutation`, and the embedding `IsSymLinearIPSRefutation.toIPSLIN1`), and the
  `(Sym_n × Sym_n)`-invariant bipartite bijection-trace polynomial equation system
  `bijTraceAxiom r` (`n = 2^{r + 1}`, `k = 2^r`) over `ℚ`.
- [Main.lean](Main.lean): paired logarithmic-depth polynomial-size `sym-IPS_LIN` upper bound
  (`bijTrace_log_depth_sym_ips_lin_upper_bound`), quantitative non-multilinear bounded-depth
  `sym-IPS_LIN'` size lower bound (`bijTrace_bounded_depth_sym_ips_lin1_lower_bound`), and
  super-polynomial separation (`bounded_depth_sym_ips_separation`).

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
constant-depth `IPS_LIN` refutations, and `Daw+25` (`arXiv:2504.16820`, p. XX:3) showed that
symmetric Subset-Sum admits polynomial-size `sym-IPS_LIN` refutations. Conversely, placeholder
multiples lower bounds (`AF22`) apply to systems without small low-depth `IPS_LIN` refutations.

This package establishes unconditional super-polynomial size lower bounds (`n^{Ω(log n / Δ)}`)
against unrestricted (**non-multilinear, unbounded semantic degree**) bounded-depth
`(Sym_n × Sym_n)`-symmetric `IPS_LIN'` (and `IPS_LIN`) refutations over `ℚ` on the polynomial-degree
(`deg = n`) family `bijTraceAxiom r`, while proving that the same family admits explicit
`(Sym_n × Sym_n)`-symmetric `y`-linear IPS refutations of depth `O(log n)` and polynomial gate
size `O(n^6 log n)`.

**Scope boundaries:** The lower bound applies to bounded-depth `(Sym_n × Sym_n)`-symmetric
`IPS_LIN'` (and hence `IPS_LIN`) over `ℚ`, where the certificate has individual degree at most `1`
in the primary `.trace` axiom placeholder after setting the bijection/Boolean placeholders to `0`
(allowing arbitrary non-linear dependence on `(U, V)` and on all bijection/Boolean placeholders);
unrestricted-depth `sym-IPS_LIN` (which refutes `bijTraceAxiom r` in depth `O(log n)` and size
`O(n^6 log n)`) and non-linear `sym-IPS` with unbounded degree in the `.trace` placeholder remain
open.
