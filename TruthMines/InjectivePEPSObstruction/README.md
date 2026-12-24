# Boundary Readout Postselection Collapse and CPTP vs. Linear-Span Separation for Injective-PEPS Circuit-to-Hamiltonian Reductions

## External Open Problem Addressed

In the Hamiltonian formulation of the **Quantum PCP Conjecture**
(Aharonov, Arad, and Vidick, *ACM SIGACT News* **44**(2), 47–79 (2013),
[`arXiv:1309.7495`](https://arxiv.org/abs/1309.7495); [Open Quantum Problem A6](https://openquantumproblems.com/p/A6)),
a major open route toward sub-polynomial and constant promise-gap $\mathsf{QMA}$-hard local
Hamiltonians combines two ingredients:

1. **Clock-Free Injective-PEPS Circuit-to-Hamiltonian Mapping (`ABN24`)**:
   Anshu, Breuckmann, and Nguyen (*STOC 2024*, pp. 585–595,
   [`arXiv:2309.16475v2`](https://arxiv.org/abs/2309.16475)) encode an $N$-qubit depth-$D$ layered
   unitary circuit $W = W_{D-1} \cdots W_0$ and ground input $|v_0\rangle$ into a
   $\delta$-injective projected entangled pair state (PEPS) $|\Psi_{W, v_0}\rangle$ on $(2D+1)N$
   physical qubits with frustration-free parent Hamiltonian
   $H_{\mathrm{parent}} = H_{\mathrm{in}} + H_{\mathrm{prop}}$ (`Definition 2.2`; extended by
   stabilizer input checks $H_{\mathrm{stab}}$ and $p$ mutually commuting $w$-local output
   rejection projectors $H_{\mathrm{out}} = \sum_{i=1}^p h_i^{\mathrm{out}}$ on `Column (2D + 1)`
   in `Section 6.1`). In `Section 1` and `Section 8` (Open questions, Bullet 1), they pose the
   **$1/\mathrm{poly}(D)$ Low-Energy Adversarial Soundness Conjecture**: whether states of parent
   energy density $\le 1/\mathrm{poly}(D)$ (improving `Theorem 4.3`'s exponential threshold
   $\delta^{200 D} / (D + 1)$) must have output marginal close in trace distance to an
   adversarially corrupted execution of $W$.
2. **Almost-Linear Adversarial Quantum Fault Tolerance (`BGV26`) + Gap Amplification (`BMVZ26`)**:
   Breuckmann, Golowich, and Vazirani (*FOCS 2026*,
   [`arXiv:2608.16857v2`](https://arxiv.org/abs/2608.16857), `Section 1`, p. 3, and `Theorem 1.1` /
   `Theorem 6.1`) compile polylogarithmic-depth circuits so as to tolerate
   $r = N / 2^{O(\sqrt{\log N})} = N^{1 - o(1)}$ physical **extended faults** per timestep—arbitrary
   joint unitaries coupling up to $r$ circuit wires per step to an unbounded private quantum memory
   register $A$ (`Definition 3.29`), i.e., non-Markovian trace-preserving CPTP adversarial
   channels—explicitly identifying the `ABN24` low-energy conjecture as *"the main remaining
   missing piece"* toward quantum PCPs of soundness gap $\ge 1/N^{o(1)}$ (which in turn amplifies to
   constant promise gap $\Omega(1)$ at $N^{o(1)}$ locality via Bergamaschi, Metger, Vidick, and
   Zhang, *CCC 2026*, [`arXiv:2510.01333`](https://arxiv.org/abs/2510.01333), `Theorem 1.2`,
   mirroring the classical adversarial fault-tolerance-to-PCP theorem of Anshu, Breuckmann,
   Golowich, Nguyen, and Vazirani, *FOCS 2026*,
   [`arXiv:2608.16860v1`](https://arxiv.org/abs/2608.16860), `Theorem 5.2`).

## Summary of Main Results

This package (`TruthMines.InjectivePEPSObstruction`) works directly on the full $(2D+1)N$-qubit
physical Hilbert space of `ABN24 Definition 2.2` and `Section 6.1`, built atop
`TruthMines.Core.OperatorTheory.ManyBody.Kitaev` and
`TruthMines.Core.InformationTheory.Quantum.TraceDistance`, and proves four fully machine-checked
results:

1. **Physical PEPS Ground-State Fidelity & Strict Full-Rank Output Marginal
   ([`PEPSGroundState.lean`](PEPSGroundState.lean), [`ReadoutPostselection.lean`](ReadoutPostselection.lean))**:
   - `parentHamiltonian_posSemidef` & `pepsState_mem_ker_parentHamiltonian`: Every local term of
     `ABN24 Definition 2.2` satisfies $0 \le h \le I$, and `pepsState hD δ C v₀` is a unit-norm
     zero-energy ground state whenever $v_0 \in \ker(F.\text{bareHamiltonian})$.
   - `pepsUnnorm_eq_bell_sum` & `pepsState_outputReducedState`: Exact Bell-basis noisy-circuit
     expansion (`ABN24 Claim 2.1`) and exact output reduced density matrix
     $\rho_{\mathrm{out}}(|\Psi_{W, v_0}\rangle) = \sum_{\vec{P}} p_\delta(\vec{P})\, W(\vec{P}) |v_0\rangle\langle v_0| W(\vec{P})^\dagger$
     for arbitrary location-varying $\delta \in (0, 1]^{D \times N}$.
   - `pepsState_outputReducedState_ge_scalar_one`: Layer-0 Pauli twirling forces the output reduced
     density matrix of **every** $\delta$-injective PEPS ground state ($D \ge 1$) to be strictly
     positive definite across the entire $2^N$-dimensional output Hilbert space:
     $$\rho_{\mathrm{out}}(|\Psi_{W, v_0}\rangle) \;\ge\; \frac{2^N \prod_{j=0}^{N-1} \delta_{0, j}^2}{\prod_{\ell, j} (1 + 3 \delta_{\ell, j}^2)}\, I_{2^N} \;>\; 0.$$

2. **Universal $\delta$-Independent Boundary Postselection Collapse
   (`boundary_postselection_collapse` & `boundary_postselection_exact_zero` in [`ReadoutPostselection.lean`](ReadoutPostselection.lean))**:
   - In `ABN24 Definition 2.2`, the bulk perturbation $Q(\delta)$ and its inverse parent weight
     $\Lambda(\delta)$ act only on the $D N$ shifted EPR pairs (`Columns 1..2D`), whereas the
     physical output register `Column (2D + 1)` carries $I_{\mathrm{out}}$.
   - Consequently, for **every** location-varying $\delta : \mathrm{InjectivityMap}\;D\;N$,
     **every** $H_{\mathrm{in}} + H_{\mathrm{stab}}$, **every** family of $p > 0$ mutually commuting
     $w$-local output projectors $H_{\mathrm{out}} = \sum_{i=1}^p h_i^{\mathrm{out}}$ (`Section 6.1`),
     **every** unit ground state $|\Psi_0\rangle \in \ker(H_{\mathrm{parent}})$ with
     $s_{\varepsilon_1}(|\Psi_0\rangle) > 0$ ($0 \le \varepsilon_1 < \varepsilon' \le 1$), and
     **every** $k \in \mathbb{N}$, independent $k$-tuple check subsampling produces a subset
     $I \subseteq \{0, \dots, p-1\}$ ($|I| \le k$) whose normalized postselected state
     $|\Psi_{\mathrm{post}}\rangle \propto (I_{\mathrm{bulk}} \otimes \prod_{i \in I}(I - h_i^{\mathrm{out}}))|\Psi_0\rangle$
     has **exact zero energy** on $H_{\mathrm{in}} + H_{\mathrm{stab}}$ and all bulk propagation
     layers $0, \dots, D - 2$, violates at most $k w$ final-layer propagation gates, and satisfies
     $$\langle \Psi_{\mathrm{post}} | H_{\mathrm{parent}} | \Psi_{\mathrm{post}} \rangle \;\le\; k w,
       \qquad
       1 - s_{\varepsilon'}(|\Psi_{\mathrm{post}}\rangle) \;\le\; \frac{1}{s_{\varepsilon_1}(|\Psi_0\rangle)} \left(\frac{1 - \varepsilon'}{1 - \varepsilon_1}\right)^k,
       \qquad
       \frac{\langle \Psi_{\mathrm{post}} | H_{\mathrm{out}} | \Psi_{\mathrm{post}} \rangle}{p} \;\le\; \varepsilon' + \frac{1}{s_{\varepsilon_1}(|\Psi_0\rangle)} \left(\frac{1 - \varepsilon'}{1 - \varepsilon_1}\right)^k.$$

3. **Model Separation & Refutation of the Physical CPTP-Adversarial `ABN24` Soundness Conjecture
   ([`ReadoutPostselection.lean`](ReadoutPostselection.lean), [`MainTheorems.lean`](MainTheorems.lean))**:
   - `ExtendedAdversary`, `IsCPTPSound`, `IsCPTPAdversaryMixture`: Formalizes `BGV26 Definition 3.29`
     non-Markovian extended adversarial executions with arbitrary finite private quantum memory
     `AdvMem : Type` and per-step wire budget $r$.
   - `boundary_postselection_breaks_cptp_fault_tolerance` &
     `repetitionMemory_cptp_counterexample`: Combines full-rank output positivity with Helstrom's
     variational bound (`TruthMines.Core.InformationTheory.Quantum.re_hsInner_effect_sub_le_traceDistance`)
     to exhibit, for every $D \ge 1$, $(D + 1) r < p \le N$, and $\delta \in (0, 1]^{D \times N}$,
     an unconditionally $(r, \tfrac{1}{2p}, 0)$-CPTP-sound circuit ($s_{\max} = 0$) whose full
     boundary postselection $|\Psi_{\mathrm{univ}}\rangle$ satisfies
     `violatedParentTerms ≤ p`, normalized parent violation fraction and energy density
     $\le \frac{p}{(D + 1) N}$, $\langle H_{\mathrm{out}} \rangle = 0$, and **exact unit trace
     distance**
     $$T\bigl(\rho_{\mathrm{out}}(|\Psi_{\mathrm{univ}}\rangle),\, \rho_{\mathrm{mix}}\bigr) \;=\; 1 \;>\; \frac{1}{10}$$
     from **every** state $\rho_{\mathrm{mix}}$ in the convex hull of $r$-corrupted CPTP adversarial
     executions.
   - `not_abn24_cptp_soundness_conjecture`, `not_abn24_combinatorial_cptp_conjecture`, &
     `exists_width_refuting_abn24_cptp_conjectures`: Refutes `ABN24CPTPSoundnessConjecture` and
     `ABN24CombinatorialCPTPConjecture` for every $\Delta < 1$ whenever $(D + 1) r + 1 \le N$ and
     $\frac{(D + 1) r + 1}{(D + 1) N} \le \eta_E$—including both fixed-$(D, \delta)$ thresholds
     ($\eta_E = \delta^{200 D} / (D + 1)$ of `ABN24 Theorem 4.3` at large $N$) and `BGV26`'s target
     parameter scaling ($D = \mathrm{polylog}(N)$, $r = N / 2^{\Theta(\sqrt{\log N})}$,
     $\eta_E = 1 / \mathrm{poly}(D)$, $\Delta = 1 / 10$).

4. **`q`-Canceling Energy-Density Collapse on `ABN24 Claim 5.3` Compilations
   ([`KitaevShallowFloor.lean`](KitaevShallowFloor.lean), [`ReadoutPostselection.lean`](ReadoutPostselection.lean))**:
   - `kitaev_verifierTerm_isStarProjection`, `kitaev_claim53_single_copy_floor`, &
     `kitaev_alwaysRejectCircuit_no_instance`: Directly on
     `TruthMines.Core.OperatorTheory.ManyBody.Kitaev.verifierTerm`, every physical $5$-local
     Feynman–Kitaev verifier term is an orthogonal projection, `alwaysRejectCircuit T out`
     ($\mathrm{out} \in \mathrm{ancilla}$) has `verifierAcceptMass = 0` on all initialized inputs,
     and for **every** circuit $G$ ($T \ge 2$) and **every** layer partition ordering of
     `ABN24 Claim 5.3`, `kitaevMaxClockAcceptVec T out` achieves exact overlap
     $\mathrm{Re}\langle \xi_1 | DL | \xi_1 \rangle = 1/2$ and survival floor
     $\|DL |\xi_1\rangle\|^2 \ge 1/4$.
   - `abn24_claim53_fault_tolerant_energy_density_collapse`: For any $q$-copy compilation
     ($q (T + n) \le N$, max gate wire-arity $g_{\max}$) whose PEPS ground state retains at least
     $(1 - \eta) 4^{-q}$ of the `Claim 5.3` acceptance floor ($\eta < 1$), subsampling
     $k = q k_0$ output checks cancels $q$ out of the parent energy density
     ($\le \frac{k_0 w g_{\max}}{D (T + n)}$ independently of $q$) while driving the non-accepting
     output tail down exponentially in $q$ as
     $\frac{1}{1 - \eta} \bigl(4 ((1 - \varepsilon')/(1 - \varepsilon_1))^{k_0}\bigr)^q$.

## Scope & Reconciliation with `ABN24`

- **Why `ABN24 Theorem 4.3`, `Theorem 4.4`, and `Claim 6.1` remain consistent**:
  1. In `ABN24 Definition 4.2`, the adversarial space $\mathrm{adv}(W, S)$ is defined as an
     **unnormalized complex linear span** of operator-inserted trajectories
     $\tilde{E}_{D-1} W_{D-1} \cdots \tilde{E}_0 |v_0\rangle$ rather than the set of physical
     trace-preserving CPTP channels (`BGV26 Definition 3.29`). Non-unitary postselection operators
     lie inside the linear span $\mathrm{adv}(W, S)$ (allowing `ABN24 Theorem 4.4` to hold for
     linear-span vectors), and `ABN24 Theorem 4.3` concludes closeness to a $400 \delta^2 D$-noisy
     trajectory at energy density $\delta^{200 D} / (D + 1)$ only when $\delta^2 D \ll 1$ (whereas
     at fixed $(D, \delta)$ and large $N$, $\rho_{\mathrm{univ}}$ is $1$-far from all $r$-corrupted
     **trace-preserving CPTP** executions because Layer-0 bulk noise supplies rare trajectories outside
     any $r$-wire CPTP fault budget).
  2. In `ABN24 Claim 6.1`, positive soundness $\ge \gamma \frac{1 - s}{4 p}$ of
     $H_{\mathrm{parent}} + \gamma H_{\mathrm{out}}$ requires the per-copy soundness $s$ and total
     bulk logical noise $\delta_L = 400 \delta^2 D$ to satisfy
     $\max\{1 - c, \delta_L\} < \frac{1 - s}{16 p^2}$ with coupling $\gamma$ below the exponentially
     small parent spectral gap (`Theorem 4.16`), yielding only an inverse-polynomial energy gap. Our
     results explain structurally why replacing $\delta_L \ll 1$ by `BGV26` CPTP fault-tolerance at
     constant or polynomial $\delta$ fails unless the adversarial fault-tolerance theorem itself
     controls postselected linear spans $\mathrm{adv}(W, S)$ rather than trace-preserving CPTP
     channels alone.

## Module Index

| File | Key Declarations | Role |
| :--- | :--- | :--- |
| [`Defs.lean`](Defs.lean) | `PEPSBasis`, `pepsGridEquiv`, `InjectivityMap`, `PEPSCircuit`, `parentHamiltonian`, `pepsState`, `CommutingOutputChecks` | Physical $(2D+1)N$-qubit PEPS grid, `ABN24 Definition 2.2` parent terms, and `Section 6.1` commuting output checks |
| [`KitaevShallowFloor.lean`](KitaevShallowFloor.lean) | `kitaev_verifierTerm_isStarProjection`, `kitaev_claim53_single_copy_floor`, `kitaev_alwaysRejectCircuit_no_instance` | Order-independent $1/4$ Detectability-Lemma survival floor on native `Kitaev.verifierTerm` for `ABN24 Claim 5.3` |
| [`PEPSGroundState.lean`](PEPSGroundState.lean) | `parentHamiltonian_posSemidef`, `pepsUnnorm_eq_bell_sum`, `pepsState_outputReducedState`, `pepsState_mem_ker_parentHamiltonian` | PSD bounds $0 \le h \le I$, `Claim 2.1` Bell expansion, output marginal formula, and frustration-free ground-state membership |
| [`ReadoutPostselection.lean`](ReadoutPostselection.lean) | `boundary_postselection_collapse`, `pepsState_outputReducedState_ge_scalar_one`, `ExtendedAdversary`, `boundary_postselection_breaks_cptp_fault_tolerance`, `repetitionMemory_cptp_counterexample`, `abn24_claim53_fault_tolerant_energy_density_collapse` | Universal $\delta$-independent boundary postselection collapse, full-rank output positivity, CPTP separation ($T = 1$), and $q$-canceling `Claim 5.3` collapse |
| [`MainTheorems.lean`](MainTheorems.lean) | `ABN24CPTPSoundnessConjecture`, `ABN24CombinatorialCPTPConjecture`, `not_abn24_cptp_soundness_conjecture`, `not_abn24_combinatorial_cptp_conjecture`, `exists_width_refuting_abn24_cptp_conjectures` | Explicit formalization and unconditional refutation of the physical CPTP-adversarial `ABN24` soundness conjectures |
