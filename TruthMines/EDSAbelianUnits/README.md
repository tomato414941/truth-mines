# Linear reset bound for EDS automata with transitive Abelian units

**Draft status.** The package defines the exact statement
`AbelianUnitsEDSResetBound`. Lean now checks the congruence/debt
induction once its direct geometric charge is supplied, the unit
permutation action on block names, the abstract Abelian Cartesian
amalgamation, the deletion-component return and floating source
step, first loss of an active colour, and the factor-size budget.
The remaining chart classification and direct geometric charge
are author arguments, not yet an end-to-end kernel proof.

## Target

Let a complete synchronizing $n$-state DFA with arbitrary finite
alphabet have transition monoid in EDS. Suppose the monoid contains a
transitive Abelian subgroup of permutations. There is then a reset word
of length at most $2n-3$ for $n\ge2$, and zero if $n=1$.
In particular this includes every circular EDS DFA, even when its
cycle is a word rather than a single letter. The bound counts only
original letters. No matching lower bound for this subclass is claimed.

This addresses the intersection of the strongly connected EDS regime
in [Volkov, Item B3](https://arxiv.org/html/2508.15655v4#S2) and the
classical circular/regular-group setting. It does not remove the
logarithm for arbitrary strongly connected EDS automata.

## Proof strategy and formalization

1. Reuse the verified congruence induction in
   [#960](https://github.com/tomato414941/truth-mines/pull/960). Starting
   with debt $n-e$ for a stable equivalence, take a simple rational
   head of its pair span. The EDS block action yields actual code
   classes and one-coordinate Hamming components. The direct debt is
   $q=r-c>0$ for $r$ codes in $c$ components; the two recursive
   debts sum to $n-e-q$. The quotient inherits the unit hypothesis.
2. On each component, use the Abelian chart stabilizer and the
   linear transportation of chart differences. Aggregate blocks by
   this action's orbits. The aggregate projections give Abelian
   quotient groups. Connectedness generates the joint projection
   by elements supported on single factors, so the component is the
   Cartesian product of those factors. Transitivity makes the data
   identical across components.
3. On a factor with one block, adjacency is a clique. On a factor with
   several blocks, compare the support of
   $(L_b-I)(L_a v-v)=(L_a-I)(L_b v-v)$ for one-block edge gaps
   $a,b$. The induced Abelian block action is regular. Taking a gap
   moving a block forces all live gaps to be the same gap or its
   inverse. Thus the factor is a chordless cycle of size (m_ige4)
   with its block colours repeating; a clique has (m_ige2).
4. Refine the return routing in #960 so a node records a connected
   component after deleting one colour, not just a coordinate value.
   Paths avoiding the unique feeder map to paths avoiding the watched
   colour. The total active-node count is $c S$ with
   (S=sum_i m_i). Take a freely located first letter dropping
   some active output colour; one must exist, or every letter would
   biject the active names and a reset could not have empty trace.
   That first letter saves one return. A clique factor locks in one
   cut, a cycle in two (cut to a path, then isolate an endpoint of
   the actual image projection). Nested images preserve prior locks.
   Let $D$ be the sum of these budgets, and (m=prod_i m_i).
   Steer only once, after the prepends. The cost is at most
   (c((D-1)S+1)le2q-1), since (2m-(D-1)Sge4). The latter
   inequality holds at $m_i=2^{d_i}$ and is nondecreasing in each
   $m_i$, where $d_i=1,2$ for clique and cycle.
5. Add the disjoint costs using the same stable-equivalence induction.
   From universal equivalence the total is at most $2n-3$.

The remaining formal work is the one-orbit clique/cycle classification,
its instantiation on the actual chart product, the count of deletion
components and factor locking, and assembly of the direct charge.

## Closest references

- [Almeida and Steinberg, Corollary 4.3](https://www.cmup.pt/cmup/jalmeida/preprints/Almeida-Steinberg-Matrix_mortality_and_Cerny-Pin_conjecture.pdf)
  bounds all EDS reset lengths by $n(n-1)/2$.
- [Dubuc](https://www.numdam.org/item/ITA_1998__32_1-3_21_0/)
  gives $(n-1)^2$ in the general circular class with a cycle letter,
  without the EDS restriction.
- [Wolf, Theorems 3–4](https://doi.org/10.5281/zenodo.24207620) gives the
  exact bound for odd circular automata **without involutions**.
  These hypotheses are different: an even full cycle has a power
  swapping two states, and the current EDS theorem covers even
  circular automata as well as noncyclic Abelian regular groups.
  It does not claim to extend Wolf's result without EDS.
- [#943](https://github.com/tomato414941/truth-mines/pull/943)
  gives the distinct fixed-alphabet result; #960 gives the arbitrary
  strongly connected (O(nlog n)) bound. Neither assumes a
  permutational subgroup.
