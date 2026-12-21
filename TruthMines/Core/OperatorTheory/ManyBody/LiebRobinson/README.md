# Time-dependent finite-volume Lieb–Robinson bound

**Draft status:** the physical spin support, interaction, and exact target
proposition are implemented. The actual time-dependent unitary propagator is
now proved in Lean (Interaction.exists_propagator). The commutator bound is
**not yet proved** in this Draft.

**Foundation track:** quantum-many-body-info, k-local Hamiltonian spectral and
locality theorems.

The target is the finite-dimensional finite-volume form of
[Nachtergaele, Sims, and Young, Theorem 3.1, equations (3.23)–(3.24)](https://arxiv.org/abs/1810.02428).
The on-site dimensions may differ. Each continuous, time-dependent Hermitian
term is an operator on its actual spin factors, tensored with identity on all
spectators. The type uses the Hilbert-space operator norm. For disjoint
observable supports it asks for construction of the unitary propagator and
the bound with the minimum of the two interaction-boundary weights. The
interaction strength is a time integral of a weighted rate; no terms are
assumed to commute at different times. This does not claim the thermodynamic
limit or the case of infinite-dimensional on-site spaces.

The tensor lift directly reuses the existing physical Kitaev tensor lift:
the qubit case agrees definitionally with that implementation. The closest
[external Lean result](https://www.cslib.io/cslib-frontier/CslibFrontier/Foundations/Quantum/LiebRobinson.html)
has a time-independent generator and uses its ordinary matrix exponential;
its evolution is not the propagator in this statement.

## Proof route

1. On a compact interval, use the Volterra operator on continuous matrix-valued
   paths. With interval length L and a bound M on the generator norm, its
   n-th iterate is Lipschitz with constant (ML)^n/n!. A contracting iterate
   gives a fixed point of the original operator. Differentiating the integral
   equation and differentiating U†U give the actual unitary propagator.
2. Use the interaction picture for the terms wholly inside one support.
   The derivative of its commutator with the other observable has a Hermitian
   homogeneous part and an inhomogeneity involving only terms crossing the
   first support's boundary. A second conjugation removes the homogeneous
   part, keeping the operator norm unchanged.
3. For continuation steps allow all interactions touching the current support.
   If W(X,Y) is the sum of the spatial kernel over X × Y, weighted pair counting
   bounds the contribution of the terminal overlap by p(r)W(X,Y), and that of
   the weight itself by p(r)CW(X,Y). Use the scalar majorant
   1[X intersects Y] + W(X,Y)(exp(2C∫p)−1)/C.
   A factorial remainder vanishes uniformly on the bounded time interval.
4. Use the crossing-only step to replace X by its interaction boundary in W.
   Time reversal and unitary invariance give the other boundary and hence
   the minimum in the cited theorem.
