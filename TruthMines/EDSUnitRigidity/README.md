# Minimum nonconstant rank in primitive EDS actions

[Questions.lean](Questions.lean) states the precise specifications.
[Colouring.lean](Colouring.lean) proves `primitive_eds_minimum_rank_graph`;
[Main.lean](Main.lean) derives rigidity and the original-letter bound.

## Result

Let a finite transformation monoid in EDS act on states with no
nontrivial stable equivalence, and let r be its minimum rank among
nonconstant elements. On the original states, join any two distinct
points occurring in one image of rank r. This graph is invariant
under the permutation units and has clique and chromatic numbers both equal
to r, with an explicit r-clique and an r-colouring.

In particular, when the unit subgroup is a synchronizing permutation
group in the classical sense, every singular transformation is constant. A synchronizing EDS DFA with
such a subgroup therefore has a constant original letter. This does
not claim a general strong EDS linear bound. The subgroup condition is
not vacuous: the symmetric group with the constant maps is an EDS
transition monoid.

## Proof

1. In an action with no nontrivial stable equivalence, a monoid
   element can move any distinct pair to a pair separated by a
   prescribed nonconstant transformation. Otherwise intersect the
   pullbacks of its kernel by all elements to obtain a nontrivial
   stable equivalence. For rank-r elements p and q, choose such a
   middle element g so q∘g∘p has rank at least two. Minimality forces rank r, with the kernel of p
   and image of q. Thus every rank-r image/kernel pair is realized.
2. Write I~K when the image I is a transversal of the kernel K.
   A realized transversal pair yields an idempotent by a positive
   power. If I~K, I~L, J~L but not J~K, the idempotents (I,K),
   (I,L), and (J,L) are in the same regular Green J-class of the
   idempotent-generated monoid: each consecutive pair has common
   image or common kernel. The product of (J,L) followed by (I,K)
   has rank one since J is not transverse to K. This contradicts
   DS. The image/kernel incidence graph is therefore a disjoint union
   of complete bipartite components.
3. Label the r classes of one representative kernel for each
   component by residues mod r. A rank-r image is transverse to the
   representative of its own component and is wholly contained in
   one class of every other representative (a nontransversal
   composition is constant). Add the labels mod r. On each rank-r
   image, precisely one summand varies and it runs through all
   residues. This gives the requested colouring; any rank-r image
   is already an r-clique.
4. If r is smaller than the degree, a colouring onto an r-clique
   gives a singular endomorphism of the non-null graph. A
   synchronizing permutation group preserving the graph could not
   synchronize that endomorphism. The group is primitive by the
   usual transversal obstruction, so the graph theorem applies.

## External context

- [Volkov, Item B3](https://arxiv.org/html/2508.15655v4#S2) and
  [Almeida–Steinberg, Corollary 4.3](https://www.cmup.pt/cmup/jalmeida/preprints/Almeida-Steinberg-Matrix_mortality_and_Cerny-Pin_conjecture.pdf)
  give the general quadratic regime for EDS. The
  [strong log-linear EDS bound](../EDSStrongLogLinear/README.md)
  does not classify primitive minimum nonconstant ranks.
- [Steinberg, section 6](https://arxiv.org/abs/1004.2982) studies orbital
  graphs for primitive transformation monoids. Our graph uses the
  least nonconstant images, and the EDS rectangle ensures that its
  clique and chromatic numbers agree.
- [Araújo, Cameron and Steinberg, §4](https://ems.press/journals/emss/articles/15095)
  and [Cameron's weakly perfect graph survey](https://arxiv.org/abs/2609.12811)
  give the classical graph characterization of synchronizing
  permutation groups. That characterization does not furnish the
  particular graph made from the least nonconstant images of an
  EDS monoid which may already contain constants.


## Verification

```sh
lake build TruthMines.EDSUnitRigidity.Main
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/EDSUnitRigidity/*.lean
```
