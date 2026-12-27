# All finite local cutoffs versus block-reflection positivity

Target: an actual infinite 4D SU(2) probability-law extension of every
fixed-width Wilson marginal, with gauge invariance, reflection
positivity at designated block boundary planes, and algebraic
fundamental-plaquette correlations. This is **not** a proof or
refutation of the continuum Yang--Mills mass gap. No global microscopic
translation invariance or all-plane RP of the extension is claimed.

At every finite width R and beta >= 0, the reference mu is an actual
periodic Wilson cluster limit. The extension nu agrees on every
continuous test supported in a width-R box. The Wilson-reference
residual B=W-E_mu[W | all other links] has two-sided
1/((m+1)(m+2)) covariance at temporal block lag m>=1; this is exactly
the excess of the raw plaquette covariance over the reference.
The reference covariance is nonnegative by its true midpoint
site/link RP. If mu clusters in time, so does nu for all continuous
observables. In the native Dobrushin regime 18 tanh(beta)<1, the
reference clusters exponentially, so nu clusters and the raw
covariance has both algebraic bounds. No unconditional raw upper
bound is asserted at other couplings.

## Construction

Use P_1=2(R+5), other periods P_j=P_1+1, and one spatial direction-1
marked link per block, with residue P_1/2-1 on axis 1 and (P_j-1)/2
otherwise. Choose its transverse 1-2 plaquette side by parity of the
coarse axis-2 coordinate. Marks are face-independent, and reflection
in x_j=P_j k-1/2 preserves their geometry, flipping the transverse
side exactly when parity flips.

Let pi_z be the actual six-face Wilson conditional Haar tilt and
h_z=(W_z-E_pi_z W_z)/2. Its response A_z=E_pi_z(W_z h_z)=Var_pi_z(W_z)/2
has a uniform positive lower bound on the positive transverse side:
the conditional density is at least exp(-12 beta) relative to Haar,
the varied plaquette holonomy is Haar with the other three links fixed,
and its normalized real trace has zero mean and positive second moment.

The hidden field has no globally sampled rate or frozen spatial sign.
Each spatial column and each k>=0 carries an independent two-sided
stationary spin chain with fixed rate rho_k=1-a_k, a_k=2^(-k-1).
Its bounded field is the uniformly convergent sum of a_k times the
layer spins. Re-rooting the independent increments gives every finite
spin monomial: zero for odd cardinality, rho_k to the number of
odd-crossed edges for even cardinality. Temporal reflection has two
boundary-spin features (even and sqrt(rho_k) times odd parity);
spatial reflections exchange independent columns. Their genuine
finite moment matrices are PSD by the Schur product theorem and pass
to the field. Each finite layer product mixes in time; uniform
truncation gives mixing for finite field products. The same-column
covariance is sum_k a_k^2(1-a_k)^m, bounded between (2/3)/d and
(8/3)/d, d=(m+1)(m+2), by comparing x(1-x)^m on dyadic intervals.

For finite mark sets T the true nonnegative density with respect to
mu is E_xi product_(z in T)(1+xi_z h_z/2). The native infinite Wilson
single-site Gibbs equation kills every unused mark in its subset
expansion, giving normalization and stabilization of every local
marginal. Compactness and local approximation give a unique weak
limit, including along symmetric exhaustions. On each designated
plane the symmetric product density and the two genuine Gram
kernels give RP by Schur product. Uniform Haar averaging outside
finite sets gives the full continuous positive half-space tests.
For separated marks the positive covariance excess is
(1/4) E_mu[A_z A_w] E[xi_z xi_w], exactly the residual covariance.
The stabilized local expansion with clustering of both mu and
hidden moments proves temporal clustering under the stated condition.

## External comparison and scope

Every retained loop identity or reflected Gram entry whose complete
support lies in one width-R window is exactly the reference value,
including products of traces and local deformations. The native
master loop equation is Shen--Smith--Zhu, EJP 2024, Thm 1.1 eq. (1.6)
with beta=N^2 beta_source. This covers actual finite local entries of
the site/link/diagonal RP matrices and symmetry reductions in
Kazakov--Zheng, arXiv:2404.16925 v3 §§3.1--3.3, and the bounded local
Wilson data in arXiv:2203.11360. It does not include disconnected
spectators at arbitrarily large separations or imply full microscopic
RP. Li--Zhou arXiv:2404.17071 (Abelian), Guo--Li--Yang--Zhu
arXiv:2502.14421 (SU(3)), and Guerrieri--Miscioscia--Rastelli
arXiv:2612.35624 (upper mass bounds) are relevant neighboring work.
Shen--Zhu--Zhu arXiv:2204.12737 Cor. 1.6 gives the strong-coupling
comparison. No matching actual SU(2) local-marginal extension with
the specified RP and algebraic raw covariance in a clustering regime
was found in targeted primary, public and repository searches;
unindexed/private work was not checked. No cited paper is claimed
to assert the precise implication refuted here.

The proposed distinct all-microscopic-plane flat/Haar mixture for
a word budget <=8 is not proved here. SU(2) double winding has Haar
mean -1/2; the elementary-plaquette LE needs alpha=beta/(beta+4).
The rectangle LHS identity fails for that mixture; whether it is
excluded depends on whether the budget bounds all words or the LHS.
