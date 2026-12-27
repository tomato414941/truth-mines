# Finite local Wilson data and block-reflection positivity

For every finite width R and beta >= 0, the actual infinite SU(2)
Wilson torus limit mu has an extension nu of all its width-R local
marginals. The extension is gauge invariant, RP at every designated
block boundary plane, and has positive raw fundamental-plaquette
covariance bounded below by c/((m+1)(m+2)) at block lag m>=1.
Its Wilson-reference conditional residual has both algebraic bounds
and equals the raw covariance excess. If mu clusters temporally, so
does nu for every continuous pair; under 18 tanh(beta)<1 both cluster
and the raw covariance also has an algebraic upper bound. The reference
residual is centered under mu's conditional law, not under nu.

## Proof

Take disjoint marked links in direction 1 with periods P_1=2(R+5),
P_j=P_1+1 otherwise, and residues P_1/2-1 and (P_j-1)/2 respectively.
Choose the transverse 1-2 plaquette side by coarse axis-2 parity.
Reflection in x_j=P_j k-1/2 preserves the marks and these choices.
Let h_z=(W_z-E_mu[W_z|other links])/2. The actual six-face Wilson
conditional response A_z=E_mu[W_z h_z|other links]=Var(W_z|other
links)/2 is uniformly positive: the conditional Haar density is at
least exp(-12 beta), and the varied plaquette holonomy is Haar with
the other links fixed. Its normalized trace has zero mean and
positive second moment.

Independently for every spatial column and k>=0, take a two-sided
stationary spin chain of rate rho_k=1-a_k, a_k=2^(-k-1). The bounded
field xi is the uniform sum of the spins weighted by a_k. Re-rooted
independent increments give finite spin monomials: zero for odd
cardinality, rho_k to the odd-crossed edge count otherwise. Temporal
reflection gives two boundary-spin Gram features and spatial
reflection exchanges independent columns. Schur products and uniform
limits prove the field's reflected Gram positivity and temporal
mixing. The two-point function sum_k a_k^2 rho_k^m lies between
(2/3)/d and (8/3)/d for d=(m+1)(m+2), by dyadic integral comparison.

The finite perturbation density relative to mu is
E_xi product_(z in T)(1+xi_z h_z/2). The genuine Wilson single-site
DLR equation kills unused marks, proving normalization and stable
local integrals. Compactness and approximation give its unique weak
limit. Symmetric exhaustion, the two Gram kernels and Schur positivity
give designated-plane RP, including arbitrary continuous half-space
gauge tests. At separated marks the covariance excess is exactly
E_mu[A_z A_w] E[xi_z xi_w]/4. Actual midpoint site/link RP gives
nonnegative reference covariance. The local expansion, mixing of xi,
and the reference Dobrushin bound give the stated clustering results.

## Scope and comparison

Every retained loop identity or reflected Gram entry whose complete
support lies in one width-R box is exactly the Wilson value, including
products and local deformations. A connected unit-step word of length
L based at a common site has coordinates within L of that site;
finitely many such local products/deformations fit a common finite
window. Indirect equations obtained by eliminating larger loops hold on the retained local values as well (Liu--Yang, arXiv:2601.04316, JHEP 04 (2026) 107); no agreement on their unretained intermediate loops is inferred. This is a finite-local-data obstruction, not unrestricted
distant spectator matching, full microscopic-plane RP, microscopic
translation invariance, or a proof/refutation of the continuum
mass gap. The distinct word-budget <=8 all-plane mixture remains
unproved (SU(2) double winding Haar mean -1/2; rectangle LHS fails).

Closest primary context: Kazakov--Zheng arXiv:2404.16925v3
§§3.1--3.3 and arXiv:2203.11360 (finite loop/positivity bootstrap);
Shen--Smith--Zhu EJP 2024 Thm 1.1 eq. (1.6) (canonical Wilson master
equation, beta=N^2 beta_source); Shen--Zhu--Zhu arXiv:2204.12737
Cor. 1.6 (strong coupling). Li--Zhou arXiv:2404.17071 (Abelian),
Guo--Li--Yang--Zhu arXiv:2502.14421 (SU(3)), Guerrieri--Miscioscia--
Rastelli arXiv:2612.35624 (upper masses) are neighboring work.
The generalized free spectral countermodels in [Valency Hub manuscript W_z9wmayxe_v1](https://hub.valency.io/works/W_z9wmayxe_v1), Props. 10.5/10.7, are related but use Gaussian/Wick hierarchies, not actual lattice SU(2) measures with exactly preserved local Wilson marginals. No matching actual clustering SU(2) extension with these local
marginals, specified RP, and algebraic raw covariance was found
in targeted primary/public repository searches (2026-12-27); unindexed/private
work was not checked. None of these papers is claimed to assert
the precise implication refuted here.
