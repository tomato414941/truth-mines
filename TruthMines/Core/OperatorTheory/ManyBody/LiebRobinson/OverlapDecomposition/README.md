# Overlap decomposition of local Hamiltonian dynamics

**Foundation track:** quantum-many-body-info, k-local Hamiltonian locality.

This Draft targets
[Haah, Hastings, Kothari and Low, Lemma 6](https://arxiv.org/pdf/1801.03922#page=9)
for physical time-dependent finite spin interactions.
[PhysicalOverlapGoal](../OverlapDecomposition.lean) is an **unproved
proposition**. It compares the full Schrödinger evolution on \(ABC\) to
the unitaries on \(AB,B,BC\) combined as \(U_{AB}U_B^\dagger U_{BC}\).
The proposed bound is exponential in the distance between \(A\) and
\(C\), times the integral of the actual boundary interaction norms
across \(AB|C\). The constants depend only on degree, local norm budget,
and elapsed time.

## Proof route

1. Restrict the existing physical interaction by deleting terms outside
   each region. [Regions.lean](Regions.lean) verifies these restrictions,
   their monotonicity for the pair interaction norm, and the identity
   for the generator difference after subtracting the overlap.
2. Differentiate \(W(r)=U_{AB}(r,s)U_B(r,s)^\dagger\) and
   \(V(r)=W(r)U_{BC}(r,s)\). The generator of \(V\) differs from the full
   generator by the boundary conjugation error and the direct \(A\)-\(C\)
   interaction. Terms entirely in \(C\) are unchanged under conjugation
   by \(W\), since they commute with the two generators on \(AB,B\).
3. For well-separated \(A,C\), the direct terms vanish by locality. For
   each instantaneous crossing term \(O\), differentiate its conjugation
   by \(F(u)=U_{AB}(r,u)U_B(u,r)\) at fixed \(r\). The derivative is a
   unitary conjugate of the commutator with the evolved left generator
   difference. Use the physical finite-rate Lieb–Robinson theorem and the
   checked degree-uniform kernel. Interchange the sum over left terms and
   sites so the row bound and the per-site budget give an error independent
   of the volume. At small separation use the direct boundary-norm
   estimate; integrate the generator error in both regimes.

[Qatlib's closest overlap result](https://github.com/quantum-atlas-ai/qatlib/blob/main/Qatlib/Papers/LatticeHam18/MainResults/LatticeSimulation/OverlapPatching.lean)
proves a static conditional bound with the interaction-picture
comparison supplied as a hypothesis. The target here is the physical
time-dependent bound with that comparison derived from locality.
