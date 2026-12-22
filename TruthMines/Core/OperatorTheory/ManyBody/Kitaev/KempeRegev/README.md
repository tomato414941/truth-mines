# Kempe–Regev's physical three-local verifier Hamiltonian

This is the finite circuit-to-Hamiltonian construction of
[Kempe–Regev, Section 3](https://arxiv.org/html/quant-ph/0302079v2#S3),
on the same data-qubit, supported-unitary, and binary unary-clock
registers as the [five-local verifier](../Verifier.md). A chosen set of
ancillas is initialized to zero. The remaining qubits can carry an
arbitrary witness; one designated data bit is measured for acceptance.

## Lean statements

Import `TruthMines.Core.OperatorTheory.ManyBody.Kitaev.KempeRegev.Verifier`.

* `threeVerifierHamiltonian_sum`, `threeVerifierTerm_hermitian`, and
  `threeVerifierTerm_local` express the actual matrix as a sum of
  Hermitian terms supported on at most three qubits. In particular,
  the two directions of each hop form one Hermitian term acting on
  one clock bit and the two-qubit gate support. No positive
  semidefiniteness is asserted for these hopping terms.
* `three_local_verifier_history_energy` evaluates the normalized
  history of any allowed unit witness exactly: its energy is
  $(1-p)/(T+1)$, where $p$ is the witness acceptance probability.
  `three_local_verifier_eigenvalue_completeness` gives a native
  Hermitian eigenvalue at most that threshold.
* `three_local_verifier_full_space_soundness` and
  `three_local_verifier_eigenvalue_soundness` prove the lower bound
  on all physical amplitudes, and on every native Hermitian eigenvalue.
  The soundness promise has its homogeneous form
  $\operatorname{Accept}(w)\le b\|w\|^2$ for all allowed input amplitudes,
  with $0\le b<1$. For
  $\delta=(1-b)/(25(T+1)^2)$ and $M=|\mathrm{ancilla}|+2T+1$,
  the raw Hamiltonian with clock weight
  $J\ge M+\delta/2+2M^2/\delta$ has a soundness threshold of $\delta/2$.
  `literal_kr_scale` proves that the published choice $J=T^{12}$ suffices
  in the padded regime $T\ge4$, $|\mathrm{ancilla}|\le T$, $b\le1/2$.

## Physical construction and proof

The propagation diagonal has two selectors, each checking neighboring
clock bits (or an unpaired boundary bit). Its off-diagonal hop flips
only the current clock bit and applies or unapplies its gate. The
separate clock penalty tests every ordered pair for a zero before a one.
This is the unguarded clock of Kempe–Regev, not a three-site rewriting of
the old guarded propagation. For example, with two identity gates,
the computational matrix has entry $-1/2$ between a legal clock word
$00$ and the illegal clock word $01$ on a fixed data word.

The unguarded and guarded propagation matrices agree on all entries
between legal clock words. The compression therefore inherits the
five-local history energy and soundness bound, but the unguarded
Hamiltonian still has legal–illegal interactions. The one-way hopping
operator is a partial isometry, which bounds the absolute bilinear
form of the computational part by $M\|v\|\|w\|$. For a vector decomposed
into legal and illegal amplitudes $q$ and $r$, the clock penalty pays at
least $J\|r\|^2$. The full energy is at least
$\delta\|q\|^2-2M\|q\|\|r\|+(J-M)\|r\|^2$. Subtract the claimed
$\delta(\|q\|^2+\|r\|^2)/2$ and use the nonnegative square
$(\delta\|q\|-2M\|r\|)^2/(2\delta)$.

## Scope and related formalization

The original source supplies equations (4)–(6) and the completeness
and soundness lemmas. This is their finite physical reduction,
not a uniform encoding, amplification or QMA-completeness theorem.
The quadratic legal-clock bound comes from the earlier five-local
verifier. The raw lower bound here uses a size-dependent clock weight;
it does not assert a constant-term-weight result such as the
different clock construction discussed by
[Caha–Landau–Nagaj, Section 3](https://arxiv.org/html/1712.07395v2#S3).

[Cslib Frontier](https://www.cslib.io/cslib-frontier/CslibFrontier/Foundations/Quantum/PerturbationProjection.html)
formalizes the abstract Kempe–Kitaev–Regev projection lemma.
The present construction instead builds and certifies the actual
native three-local summands, their legal compression, and the
all-register energy thresholds; the abstract lemma is not redeclared.
