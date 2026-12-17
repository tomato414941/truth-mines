# Disproof of Non-Abelian Griffiths' First and Second Inequalities in 4D $SU(3)$ Lattice Yang–Mills Theory

The namespace is `TruthMines.YangMills4DSU3Griffiths`. The main statement is
[`su3_4d_griffiths_disproof_and_sign_reversal`](Main.lean), built on periodic-torus minimal-surface
uniqueness [`minimal_z3_surface_unique`](MinimalSurface.lean) and exact 56th-order Haar trace
evaluation [`integral_wilsonLoopReal_mul_pow_fifty_six`](TraceReduction.lean).

## Result and comparison with prior art

On every four-dimensional periodic hypercubic lattice $\Lambda_M = (\mathbb{Z}/M\mathbb{Z})^4$ of
linear extent $M \ge 63$, consider standard $SU(3)$ Wilson lattice Yang–Mills theory (pure
four-dimensional lattice QCD) with product Haar probability measure $d\mu_M(U) = \prod_e dU_e$ and
Wilson action

$$
  S_W(\beta, U) = \beta \sum_{p \in \mathcal{P}(\Lambda_M)} \left(1 - \frac{1}{3}\operatorname{Re}\operatorname{Tr}(U_p)\right),
$$

and write $\langle F \rangle_{3,M,\beta}$ and $\operatorname{Cov}_{3,M,\beta}(F, G)$ for the
corresponding finite-volume Gibbs expectation and covariance. We construct an explicit
non-self-intersecting 62-link simple closed lattice loop $\gamma = \mathrm{witnessLoop}\ M$
embedded inside a coordinate box $B_{4,4} \subset \Lambda_M$, write
$u(U_\gamma) = \frac{1}{3}\operatorname{Re}\operatorname{Tr}(U_\gamma)$ for its normalized
fundamental Wilson loop observable, and prove unconditionally
(`su3_4d_griffiths_disproof_and_sign_reversal`):

1. **Simplicity and local $SU(3)$ gauge invariance.** $\gamma$ is a simple (vertex-disjoint and
   link-disjoint) closed lattice walk on $\Lambda_M$, and $u(U_\gamma)$ is invariant under all
   local $SU(3)$ gauge transformations $U^g_{(x,\mu)} = g(x) U_{(x,\mu)} g(x + e_\mu)^{-1}$.
2. **Unconditional disproof of non-Abelian Griffiths' first and second inequalities.** There exists
   $\beta_0(M) > 0$ such that for every inverse coupling $\beta \in (0, \beta_0(M))$:
   - $\langle u(U_\gamma) \rangle_{3,M,\beta} < 0$ (disproving Griffiths' first inequality
     $\langle u(U_\gamma) \rangle \ge 0$ for simple fundamental $SU(3)$ Wilson loops),
   - $\frac{d}{d\beta}\langle u(U_\gamma) \rangle_{3,M,\beta} < 0$ (disproving coupling
     monotonicity of simple fundamental $SU(3)$ Wilson loops), and
   - there exists an elementary plaquette $Q \in \mathcal{P}(\Lambda_M)$ such that
     $\operatorname{Cov}_{3,M,\beta}(u(U_\gamma), u(U_Q)) < 0$ (disproving Griffiths' second
     inequality between simple Wilson loops and elementary plaquettes).
3. **Weak-coupling limit and mandatory finite-coupling sign reversal.** As $\beta \to +\infty$,
   $\lim_{\beta \to +\infty} \langle u(U_\gamma) \rangle_{3,M,\beta} = 1$, and consequently there
   exists an intermediate finite coupling $\beta_* \in (0, +\infty)$ at which
   $\langle u(U_\gamma) \rangle_{3,M,\beta_*} = 0$.

### Context and closest known results

In Abelian $U(1)$ and $\mathbb{Z}_N$ lattice gauge theories, Ginibre's correlation inequalities
(*Commun. Math. Phys.* **16** (1970), 310–328) establish both Griffiths' first inequality
$\langle \operatorname{Re}\chi(U_\gamma) \rangle_\beta \ge 0$ and Griffiths' second inequality
$\operatorname{Cov}_\beta(\operatorname{Re}\chi(U_\gamma), \operatorname{Re}\chi(U_Q)) \ge 0$ for
all couplings $\beta \ge 0$, forming the backbone of the Osterwalder–Seiler / Seiler monotonicity
and infinite-volume comparison machinery (*Ann. Physics* **110** (1978), 440–471; *Gauge Theories
as a Problem of Constructive Quantum Field Theory and Statistical Mechanics*, Springer LNP **159**,
1982). Whether non-Abelian Wilson loop expectations satisfy analogous positivity or coupling
monotonicity bounds has been a standing obstruction in constructive four-dimensional non-Abelian
lattice Yang–Mills theory.

The closest prior non-Abelian disproof is due to L. Eriksson
([`ARR-2026-1F8QB3DZFZ8HEVF9`](https://airr.science/papers/ARR-2026-1F8QB3DZFZ8HEVF9/ARR-2026-1F8QB3DZFZ8HEVF9-v1.pdf),
2026), who disproved Griffiths' first and second inequalities in 3D and 4D for pseudoreal gauge
groups **$SU(2)$ and $Sp(N)$** via a 28-link lattice Möbius loop of minimal mod-2 area $A_2 = 17$,
relying crucially on the negative Frobenius–Schur indicator $\nu_2(\mathbf{2N}) = -1$. For all
$SU(N)$ with $N \ge 3$—including physical $SU(3)$ lattice QCD—the fundamental representation is
complex ($\nu_2(\mathbf{N}) = 0$), so standard 2-sheeted Möbius boundaries carry non-zero
$\mathbb{Z}_N$ center charge $2 \not\equiv 0 \pmod N$ and have identically zero leading tiling
weight unless orientable handles collapse the mod-$N$ spanning area.

Our 62-link 4D witness loop $\gamma = C_4^{(3)}$ overcomes the $\nu_2(\mathbf{3}) = 0$ obstruction
by embedding a 3-fold twisted core beam along $x_1$ routed across three independent orthogonal
plane pairs $(x_0, x_2)$, $(x_0, x_3)$, and $(x_2, x_3)$—a routing mechanism requiring dimension
$d \ge 4$. Its unique minimal $\mathbb{Z}_3$ spanning 2-chain $\Sigma_4^{(3)}$ has exact support
size $A_3 = 56$ plaquettes (40 core plaquettes across three radial fins meeting along a 16-link
triple-junction seam $w_0$, plus 16 non-self-intersecting outer return plaquettes). Integrating out
the 57 internal and seam links via elementary $SU(3)$ Haar identities collapses the 56th-order
strong-coupling moment to the determinantal cubic invariant

$$
  \int_{SU(3)} \operatorname{Tr}(g)\operatorname{Tr}(g^2)\,d\mu_{SU(3)}(g) = -1,
$$

giving the exact leading expansion

$$
  \langle u(U_\gamma) \rangle_{3,M,\beta}
  = -\frac{1}{9 \cdot 18^{56}}\,\beta^{56} + O(\beta^{57}) < 0
  \qquad (\beta \to 0^+).
$$

## Proof architecture and module layout

Every declaration in this package sits directly on the proof spine of
`su3_4d_griffiths_disproof_and_sign_reversal`:

- [`Model.lean`](Model.lean) — $SU(3)$ topological group and normalized bi-invariant Haar measure
  `su3Haar`, $\mathbb{Z}_3$ center phases, 4D periodic torus $(\mathbb{Z}/M\mathbb{Z})^4$, Wilson
  action `wilsonAction3`, Gibbs expectation `wilsonExpectation3`, fluctuation–dissipation identity
  `hasDerivAt_wilsonExpectation3`, simple closed loops `IsSimpleClosedLoop`, and local gauge
  invariance `wilsonLoopReal_gaugeTransform3`.
- [`HaarSU3.lean`](HaarSU3.lean) — Elementary representation-theory-free proofs of the $SU(3)$ Haar
  identities $\int U_{ij}\overline{U_{kl}} = \frac{1}{3}\delta_{ik}\delta_{jl}$,
  $\int \operatorname{Tr}(Ag)\operatorname{Tr}(g^{-1}B) = \frac{1}{3}\operatorname{Tr}(AB)$,
  $\int \operatorname{Tr}(AgBg^{-1}) = \frac{1}{3}\operatorname{Tr}(A)\operatorname{Tr}(B)$, and
  $\int \operatorname{Tr}(g)\operatorname{Tr}(g^2) = -1$ (via diagonal $SU(3)$ conjugation and
  coordinate swap), together with $\mathbb{Z}_3$ center link-twist vanishing and multi-trace
  merge/split/seam rules.
- [`MinimalSurfaceCert.lean`](MinimalSurfaceCert.lean) — Kernel-reduced (`:= rfl`, zero
  `native_decide`) certificate tables in $B_{4,4}$: 176 sparse $\mathbb{Z}_3$ dual packing
  1-cochains with natural weights summing to $672 = 56 \times 12$ and plaquette capacities $\le 12$
  (tight on 100 plaquettes), plus an explicit $98 \times 98$ $\mathbb{F}_3$ RREF dual witness and
  enumeration of all 8 non-zero 2D kernel shifts (each having support weight $\ge 58 > 56$).
- [`TraceReductionCert.lean`](TraceReductionCert.lean) — Kernel-reduced (`:= rfl`, zero
  `native_decide`) verification of simplicity of the 62-link loop $C_4^{(3)}$ and the explicit
  119-step multi-trace reduction (56 merges, 1 split, 62 adjacent inverse cancellations) to
  $[w_0^2, w_0]$ with $k = 57$ Haar integrations.
- [`MinimalSurfaceBox.lean`](MinimalSurfaceBox.lean) — Exact $\mathbb{Z}_3$ chain-complex soundness
  of the dual packing and $\mathbb{F}_3$ RREF certificates, proving finite-box uniqueness
  `box_minimal_z3_surface_unique`.
- [`MinimalSurface.lean`](MinimalSurface.lean) — Periodic-torus embedding $B_{4,4} \hookrightarrow
  (\mathbb{Z}/M\mathbb{Z})^4$, loop simplicity `isSimpleClosedLoop_witnessLoop`, and
  clamped-unwrapping + 3D slice zero-cycle proof of global torus minimal-surface uniqueness
  `minimal_z3_surface_unique` for all $M \ge 63$.
- [`TraceReduction.lean`](TraceReduction.lean) — Step-by-step soundness of `applyTraceStep`,
  exact lower-moment vanishing `integral_wilsonLoopReal_mul_pow_eq_zero_of_lt` ($n < 56$), and
  $56!$-permutation evaluation of `integral_wilsonLoopReal_mul_pow_fifty_six`.
- [`Main.lean`](Main.lean) — Elementary Lagrange-remainder exponential bound
  `abs_exp_sub_taylorExp_le`, strong-coupling Griffiths I & II disproof
  `strong_coupling_griffiths_disproof`, coordinate-comb zero-action flatness and compactness proof
  of `tendsto_wilsonExpectation3_witnessLoop_atTop`, and Intermediate Value Theorem deduction of
  `su3_4d_griffiths_disproof_and_sign_reversal`.
