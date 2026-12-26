# All finite local cutoffs versus physical block-reflection positivity

This new-result package targets an obstruction to deriving an exponential
fundamental-plaquette correlation rate solely from bounded-window Wilson
data and genuine gauge-invariant reflection positivity at designated
block boundary planes. It does not resolve or refute the physical
continuum Yang--Mills mass gap, and it does not claim global microscopic
reflection positivity of the countermodel.

## Statement and scope

At every finite width R and every coupling beta >= 0, the reference law
mu is an actual cluster limit of periodic four-dimensional SU(2) Wilson
lattice laws. The countermodel nu is an actual probability measure on
the same infinite link-field space, gauge invariant and identical to
mu for every continuous test supported in any box of width R. It is
reflection positive on the full positive half-space at every designated
block boundary, including continuous tests of unlimited support.
The raw fundamental-plaquette covariance has a positive algebraic
lower bound along physical block-translated time lags m >= 1.
The Wilson-reference innovation has a two-sided 1/((m+1)(m+2)) bound.
Its covariance is exactly the excess of the raw covariance over the
Wilson reference covariance.

Moreover, temporal clustering of the reference implies temporal
clustering of the countermodel for every pair of continuous real
observables. In the existing Dobrushin strong-coupling domain
18 tanh(beta) < 1, the reference itself clusters exponentially; hence
the countermodel clusters and the raw plaquette covariance also has
the two-sided algebraic bound. The reference need not cluster at all
couplings, and no unconditional raw upper bound is asserted there.
This distinction excludes the former global latent-coupling mixture
whose distant observables could reveal a nonergodic hidden parameter.

Every retained finite local moment, its loop identity and finite Gram
entry are exactly the Wilson value: choose R larger than the width of
the union of all supports in that finite local equation/entry. This
covers local multi-trace functions as well as single traces, and local
entries of site/link/diagonal reflection tests whenever their terms
lie in a common bounded window. It does not cover a word-length-only
hierarchy allowing disconnected spectators at arbitrary separations,
or claim that block RP is full microscopic RP. Global microscopic
translation invariance of the countermodel is also not claimed; its
finite-window moment data have the true microscopic Wilson symmetries.

## Construction

For P_1=2(R+5) and P_j=P_1+1 otherwise, put a marked spatial
direction-1 link in every coarse block, at residue P_1/2-1 on axis 1
and (P_j-1)/2 on the other axes. All incident plaquettes lie in the
interior. On plane 1-2 choose the positive or negative transverse
plaquette according to parity of the coarse axis-2 coordinate.
Reflection across x_j=P_j k-1/2 reverses the marked link when
appropriate, and the transverse choice exactly when its parity
flips. No two marks share an incident plaquette or lie in a width-R
box.

Use the genuine single-site Gibbs equation of any periodic Wilson
cluster limit (the existing SingleLinkGibbs theorem). Let pi_z be its
native Haar tilt by minus beta times the six incident Wilson costs,
let W_z be the genuine normalized plaquette trace, q_z its conditional
mean, and h_z=(W_z-q_z)/2. The functions are continuous, gauge invariant,
local, reflection equivariant, and conditionally centered. The response
A_z=E_pi_z(W_z h_z)=Var_pi_z(W_z)/2 is at most one. For the positive
transverse side it has a strictly positive uniform lower bound at every
finite beta: the conditional density is at least exp(-12 beta) relative
to Haar, the single varied holonomy is Haar when the other links are
fixed, and the true normalized trace has Haar mean zero and strictly
positive second moment.

For each spatial coarse column c and each k>=0 independently, take
the actual two-sided stationary spin chain with initial uniform spin
and independent biased increments at all integer time edges. The rate
rho_k=1-a_k, a_k=2^(-k-1), is fixed, not globally sampled. Put
xi_z=sum_k a_k X_(c,k,z_0). This sum converges uniformly, with |xi_z|<=1
and mean zero. Re-rooting the chain gives the exact moment of a finite
spin monomial: zero for odd cardinality, and rho to the number of edges
crossed an odd number of times for even cardinality. Across temporal
link reflections this factors into the two boundary-spin features
(even parity and sqrt(rho) times odd parity). Spatial reflections
exchange independent columns. Thus the finite spin moment matrices
are positive semidefinite by the Schur product theorem, and the field
has the corresponding reflected moment positivity by finite truncation
and convergence. Every finite spin-layer product clusters in time,
since rho_k<1; uniform truncation yields clustering for all finite
field products without a latent global rate.

For the same column and a lag m, the exact two-point function is
sum_k a_k^2(1-a_k)^m. Integrate x(1-x)^m on each dyadic interval
[a_k,2a_k] and [a_k/2,a_k] to obtain the respective lower and upper
bounds (2/3)/((m+1)(m+2)) and (8/3)/((m+1)(m+2)).

For finite mark sets T define the true density
D_T(U)=E_xi product_(z in T)(1+xi_z h_z(U)/2)
with respect to mu. Positivity follows pointwise. Expanding the product
over subsets of T and applying the exact Wilson DLR equation at any
unused mark removes every term meeting an unobserved mark. This proves
normalization, exact stabilization of every local marginal, and
identity with mu if the support meets at most one mark. Take a compact
probability-law limit along finite exhaustions; local moments uniquely
determine it by uniform approximation. For each block reflection use
the symmetric exhaustions and the actual Wilson positive-half RP
together with the reflected hidden moment Gram kernel; the Schur
product proves the tilted RP. Gauge/reflection symmetries survive
weak limits. The full positive continuous half-space algebra follows
from finite-range gauge-invariant approximations by Haar averaging,
using the existing LocalObservables method.

For two temporal translates of marked plaquettes the stabilized subset
expansion gives
Cov_nu(W_z,W_w)=Cov_mu(W_z,W_w)+(1/4) E_mu[A_z A_w] E[xi_z xi_w].
The original Wilson covariance is nonnegative by its genuine temporal
midpoint link/site RP; the innovation covariance is exactly the
positive excess term. Conditional centring uses mu, not nu.
Combining the two-sided hidden decay and the pointwise response
bounds proves the claimed algebraic bounds. The local moment formula
and clustering of both reference and hidden moments give clustering
of nu under the stated condition by uniform approximation.

## Prior and precise relation to the loop hierarchies

The native Wilson measure, actual master loop equation, reflection RP,
finite/infinite holonomies and actual Gibbs law are existing repository
assets. No independent proxy measure or assumed Wilson continuum
construction is used. Closest primary references include:

* Kazakov--Zheng, arXiv:2203.11360 (finite loop hierarchies and LEs),
  https://arxiv.org/abs/2203.11360.
* Kazakov--Zheng, arXiv:2404.16925 v3, sections 3.1--3.3 (finite-N
  hierarchy, site/link/diagonal reflection matrices and symmetry
  reduction), https://arxiv.org/abs/2404.16925.
* Li--Zhou, arXiv:2404.17071 (Abelian lattice bootstrap),
  https://arxiv.org/abs/2404.17071.
* Guo--Li--Yang--Zhu, arXiv:2502.14421 (SU(3) lattice bootstrap),
  https://arxiv.org/abs/2502.14421.
* Shen--Smith--Zhu, EJP 2024, Thm 1.1 equation (1.6) (lattice master
  loop equation); the existing formalization in Core uses
  beta=N^2 beta_source.
* Shen--Zhu--Zhu, arXiv:2204.12737, Cor. 1.6 (strong-coupling
  exponential decay), https://arxiv.org/abs/2204.12737.

No matching actual SU(2) local-data countermodel with designated
block RP, algebraic raw covariance and genuine strong-coupling
temporal clustering was found in targeted primary/public searches,
current main, active/recent pull requests. Unindexed/private work is
not covered. No claim is made that the cited bootstrap authors assert
an implication from only the information considered here.

The separate proposed all-microscopic-plane flat/Haar mixture for
a literal word budget <=8 is not part of this target. SU(2) double
winding has Haar mean -1/2. Its elementary-plaquette identity requires
alpha=beta/(beta+4), not beta/(beta+6). The rectangle LHS equation
fails for this mixture; exclusion depends on whether all terms must
meet the literal budget or only the LHS. No unproved all-plane claim
is made.
