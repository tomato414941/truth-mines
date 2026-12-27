# Weak Tor-independence does not imply strong Tor-independence

## Result and external question

A. A. Gerko, *On the structure of the set of semidualizing complexes*,
Illinois Journal of Mathematics **48** (2004), 965–976, Definition 4.1,
Definition 4.2 and Remark 4.4 (p. 969), asks whether weak
Tor-independence implies strong Tor-independence for more than two
modules. The [article](https://projecteuclid.org/journals/illinois-journal-of-mathematics/volume-48/issue-3/On-the-structure-of-the-set-of-semidualizing-complexes/10.1215/ijm/1258131064.short)
and [readable copy, p. 969](https://openreview.net/pdf?id=3HGsu8wyh2B#page=5)
give the precise definitions. The full derived tensor product must
have homology concentrated in one degree for weak independence;
strong independence requires the same for every subfamily.

The sole headline, `Claim.counterexample` / `counterexample`, answers
the general finite-module question negatively. It asserts a
commutative Artinian local ring with cube-zero maximal ideal and three
finite nonfree modules, whose full derived tensor product has nonzero
homology in degree zero and zero homology in every positive degree,
but with nonzero ordinary Tor for a pair in every positive degree.
This also shows that the strong-independence hypothesis in Gerko's
Theorem 4.5 (the (n)-th power of the maximal ideal must be nonzero
for a family of (n) nonfree modules) cannot simply be replaced by
weak independence, already at (n=3).

The distinct question for **semidualizing factors**, including the
chain conjecture of Gerko's Conjecture 4.6 and Remark 4.7, is not
answered here. Our cyclic quotient modules are not asserted to be
semidualizing.

## Construction and verification strategy

The witness is the length-six algebra over the field with two
elements,
```
R = k[x,y,z]/(x²,y²,z²,(x−y)z).
```
We realize it as a genuine trivial square-zero extension of
(S=k[x,y]/(x^2,y^2)) by the module (S/(x-y)). Its basis is
(1,x,y,xy,z,xz), with (xz=yz). The maximal ideal is the
subspace with zero constant term; its cube is zero.

Take (A=R/(x)), (B=R/(y)), (C=R/(z)=S). Multiplication by
(x) and multiplication by (y) have images equal to their
respective kernels. This gives valid rank-one projective
resolutions of (A) and (B), with the same differential in every
positive degree. All three modules have a nonzero annihilator
and are nonfree.

On (B), the element represented by (z) belongs to the kernel of
multiplication by (x) but not its image. The comparison of a
projective resolution with the native left-derived functor proves
nonzero ordinary Tor of (B,A) in every positive degree.

For the weak-independence statement we tensor the two actual
projective resolutions and the third module in degree zero. This is
the genuine derived tensor product: the two nonnegative
degreewise-projective complexes are K-flat; their tensor totalization
is K-flat. Any choices of projective resolutions are chain-homotopy
equivalent and yield homotopy-equivalent tensor complexes, so the
existential formulation by resolutions in the statement gives the
usual homology condition.

Degree (n) of the totalization has (n+1) copies of (S),
indexed by (p+q=n). The standard differential becomes
((dv)_p=xv_{p+1}+yv_p) in characteristic two. The formal proof
identifies all these coordinates with the actual native tensor
complex. For a cycle in positive degree, writing
(v_p=a_p+b_p x+c_p y+d_p xy) gives
(a_p=0) and (c_{p+1}=b_p).
Choose each next boundary coefficient's constant term to be
(b_p), its (y) coefficient to be (d_p), and the first constant
term to be (c_0). This gives an explicit boundary in every
positive degree, including the endpoints. In degree zero the
class of the unit is not a boundary. There is no finite degree
cutoff in either calculation.

## Prior work and scope checked

* The primary question is the unrestricted module statement in
  Gerko's Remark 4.4 (2004), not its specialized use in the chain
  problem. H. Altmann and S. K. Sather-Wagstaff,
  [arXiv:2012.03361](https://arxiv.org/abs/2012.03361), Introduction,
  explicitly note that the finite modules in Gerko's Theorem 4.5
  need not themselves be semidualizing; their Theorem 1.1 extends
  a bound for strongly independent modules to general local rings.
* [*Chains of semidualizing modules*, arXiv:1611.05790](https://arxiv.org/abs/1611.05790),
  Definition 3.2, uses the same definitions. It gives consequences
  under stronger suitable-chain hypotheses; it is not a negative
  answer to Remark 4.4.
* Banerjee–Chardin–Holanda,
  [arXiv:2604.20646, Theorem 2.6(1)(b)](https://arxiv.org/pdf/2604.20646#page=5),
  prove multiple-Tor vanishing descends to subfamilies over regular
  local rings containing a field. The present ring is singular,
  and proves that the analogous implication is false without
  that regularity assumption.
* Searches on 27 December 2026 covered the named question,
  weak versus strong Tor-independence and exact zero divisor /
  idealization counterexamples, arXiv and relevant public-index,
  registry and GitHub results. We also checked the existing
  repository packages, the latest and open PRs and the supplied
  problem catalog. No public proof or counterexample matching
  this statement was identified. This does not claim an exhaustive
  search of unpublished work, all theses or inaccessible sources.
  No claim of priority beyond this checked scope is made.
