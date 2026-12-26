# All finite local cutoffs versus physical block-reflection positivity

## Target

A stand-alone obstruction to inferring an exponential fundamental-plaquette
correlation rate from all finite-support Wilson data together with the
physical gauge-invariant OS positivity at a family of block boundary planes.
It is not a solution or refutation of the continuum Yang--Mills mass gap,
nor a claim about full microscopic all-degree RP.

For every finite window width R and every beta >= 0, on the actual infinite
SU(2) link-field space construct probability laws mu, nu. Mu is a cluster
limit of the ordinary native periodic Wilson Gibbs laws; nu is gauge invariant,
agrees with mu on every continuous observable in any window of width R,
and is stationary under the designated block reflections, with genuine
gauge-invariant half-space OS positivity at each such plane. Thus all
Wilson loop equations and positivity tests whose terms are contained
in such a local window are preserved, even if they include many traces.
This does not cover a word-count hierarchy that allows disconnected
spectators at arbitrary separations; such a hierarchy may already
contain the desired long-distance two-point observable.

The raw fundamental plaquette covariance has a positive lower bound
c/((m+1)(m+2)) along arbitrary temporal block separations m >= 1.
The genuine local plaquette innovation W-E[W|all other links]
has both that lower bound and a corresponding upper bound. The raw upper
bound follows if the actual Wilson baseline is exponentially clustering,
but is not asserted unconditionally. No global microscopic translation
invariance of the tilted law or all-plane RP beyond the designated
block planes is claimed; its local moment data already have the
microscopic Wilson symmetries.

## Corrected construction and proof

Choose P_1=2(R+5) and P_j=P_1+1 otherwise. One marked spatial direction-1
link per block has residues (P_1/2-1) in axis 1 and (P_j-1)/2 in
the other axes. All incident plaquettes are interior. On spatial plane
1-2 choose the plaquette on the positive or negative transverse side
according to parity of the block axis-2 index. Reflection across
x_j=P_j k-1/2 reverses the appropriate link, and reverses the transverse
choice exactly when parity flips. The periods divide growing cubic
physical tori and twice the periods divide the side lengths.

The hidden field is the product of four independent two-state chains
read at the physical mark-site coordinate. Each ring law uses the
actual positive transition P_rho(s,t)=(1+rho*s*t)/2, s,t=+/-1,
with independently mixed rho in [0,1] of density 2(1-rho).
The ring partition is 1+rho^L, and its two-point function is
(rho^d+rho^(L-d))/(1+rho^L). The spin-flip symmetry gives exact
mean zero. Link-plane RP follows by splitting the two crossing edge
kernels into the two rank-one nonnegative features; site-plane RP by
conditioning on the two boundary spins. The corresponding
reflection of the mark start coordinates is a site reflection for
the marked axis 1 and link reflection for the other axes. The
four-chain tensor product is RP by conditioning on unreflected chains.
In the infinite limit at fixed d the mixed correlation is exactly
2/((d+1)(d+2)), and d=m P_0 for the desired temporal separation.

For a finite torus with true Wilson law mu_L, write pi_z for its
actual conditional Gibbs distribution of the marked link, given all
other links. The marks are face-independent, so their conditional
law factors exactly. Put W_z=Tr(U_pz)/2, q_z=E_pi_z W_z and
h_z=(W_z-q_z)/2. These are bounded, continuous and gauge invariant,
conditionally centered, and reflection-equivariant. Define
dnu_L = E_xi product_z(1+epsilon xi_z h_z) dmu_L with 0<epsilon<1.
Integrating unused marks and using E xi_z=0 proves normalization
and exact preservation of every continuous local test meeting at
most one marked link. The product density factorizes into the
positive-side factor and its reflected counterpart for every
designated plane. Using the gauge-invariant physical Wilson
link-RP theorem and the finite hidden-chain RP decomposition proves
the RP of nu_L for the same actual half-space test algebra.

The response A_z=E_pi_z(W_z h_z)=Var_pi_z(W_z)/2 is uniformly
strictly positive pointwise. Under Haar on the marked link,
the plaquette holonomy is Haar because the other three are fixed;
its true normalized trace has positive variance. Uniform conditional
Haar minorization already exists in the native Wilson conditional
factorization. The variance inequality follows by the two-copy identity
or by the minimizing-constant property of variance.

For two translated marked plaquettes:
Cov_nu(W_z,W_w)=Cov_mu(W_z,W_w)+epsilon^2 E_mu[A_z A_w] E[xi_z xi_w].
The Wilson baseline is nonnegative by its genuine temporal midpoint
site/link RP. For B_z=W_z-q_z and B_w, the first term vanishes
identically by conditional independence and centering. B's covariance
is the exact positive response product above and has the claimed
two-sided bound. No unproved Wilson cluster property is needed for
the lower bound or the two-sided innovation.

Take a common cluster limit of the two periodically extended
probability laws on the compact actual infinite link-field space.
All fixed local continuous moment identities, gauge symmetry tests,
reflection tests, and the fixed-distance inequalities pass to the
limits. For reflection tests with infinite half-space support one
first uses finite-range gauge-invariant approximations by Haar
averaging omitted coordinates, as in the existing LocalObservables
construction. The conditional mean in the claim is given by the
literal six incident plaquette trace action and Haar integral, so it
is the true local finite-to-infinite conditional mean at every
sufficiently large torus, not an auxiliary free parameter.

## Prior and scope check

The genuine finite Wilson law and face-independent conditional weights,
configuration reflection/half-torus RP, and infinite link field and
holonomies are already present in Core. Reuse these, exposing the
currently private exact factorization when needed; no duplicate model.

Closest external references are Kazakov--Zheng [2203.11360]
(https://arxiv.org/abs/2203.11360), whose finite loop hierarchy bounds
the lengths of the WAs in LEs, and [2404.16925]
(https://arxiv.org/abs/2404.16925), the finite-N positivity/loop
hierarchies. Guo et al. [2404.17071] concern Abelian bootstrap and
Guerrieri et al. [2612.35624v1] upper spectral mass information.
No matching actual SU(2) local-data countermodel with full designated
block RP and a uniform algebraic raw-covariance lower bound was found
in targeted primary/public searches, current main or active/recent
pull requests. Unindexed/private work is not covered. The existing
Route-3 single-trace closure branch does not contain this obstruction.

A separate proposed flat/Haar all-microscopic-plane mixture for a
literal word budget <=8 must be audited independently. In SU(2)
double winding has Haar mean -1/2. The single-plaquette LE would require
alpha=beta/(beta+4), not beta/(beta+6). The rectangle LHS equation
fails for this mixture; it is excluded if *all* literal words have
length <=8, but not if only the LHS length is limited. The present
target does not claim this different all-plane extension.
