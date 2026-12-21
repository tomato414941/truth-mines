# Impossibility of $O(1)$-Locality `dynamic-LOCAL` 3-Coloring of Unrooted Trees

This module negatively resolves Jukka Suomela's open problem on incremental `dynamic-LOCAL`
vertex coloring of unrooted trees
([*Open problems related to locality in distributed graph algorithms*](https://jukkasuomela.fi/open/),
section *Dynamic-LOCAL and online-LOCAL models — Vertex coloring*, updated October 9, 2026:
*"Can we find a 3-coloring in unrooted trees with locality $O(1)$ in `dynamic-LOCAL`?"*),
establishing an explicit $\Omega(\log^* n)$ iterated-exponential tower lower bound on the
locality radius $T$.

## Model and Statement Fidelity

Following [Akbari, Eslami, Lievonen, Melnyk, Särkijärvi, and Suomela, *ICALP 2023*, §2, pp. 7–8 (`arXiv:2109.06593v4`)](https://doi.org/10.4230/LIPIcs.ICALP.2023.10)
and [Bourreau, Casagrande, Göttlicher, and Karunattillam, `arXiv:2610.19710` (Oct 2026), §2](https://arxiv.org/abs/2610.19710),
an execution of an incremental `dynamic-LOCAL` algorithm of locality $T \in \mathbb{N}$ on an
$n$-vertex universe `Fin n` starts from the empty graph $G_0 = (\emptyset, \emptyset)$
([`DynamicForestState.empty`](Defs.lean)) and proceeds through single-element adversarial
additions $G_0, G_1, \dots, G_m$ ([`ForestStep`](Defs.lean), [`ForestHistory`](Defs.lean)):

* **`addVertex v`**: activates one new isolated vertex $v \notin V(G_{i-1})$.
* **`addEdge u w`**: inserts one new undirected edge $\{u, w\}$ between existing active
  vertices $u, w \in V(G_{i-1})$ preserving acyclicity (`IsAcyclic`).

At each step $i$, the algorithm maintains a proper 3-coloring $L_i : V(G_i) \to \operatorname{Fin} 3$
([`IsProperThreeColoring`](Defs.lean)) using **centralized global knowledge** of $n$, all vertex
identifiers, and the entire causal modification history $G_0, \dots, G_i$, subject only to the
`dynamic-LOCAL` stability rule: every previously active vertex $v \in V(G_{i-1})$ whose
radius-$T$ induced neighborhood is unchanged ($G_i[B_{G_i}(v, T)] = G_{i-1}[B_{G_{i-1}}(v, T)]$,
formalized by [`NeighborhoodUnchanged`](Defs.lean)) must keep its previous color
$L_i(v) = L_{i-1}(v)$. Because $G_{i-1} \subseteq G_i$ is a subgraph on a finite vertex set with
$B_{G_{i-1}}(v, T) \subseteq B_{G_i}(v, T)$ and
$E(G_{i-1}[B_{G_{i-1}}(v, T)]) \subseteq E(G_i[B_{G_i}(v, T)])$, labeled induced-subgraph
equality $G_i[B_{G_i}(v, T)] = G_{i-1}[B_{G_{i-1}}(v, T)]$ and abstract rooted-ball isomorphism
$G_i[B_{G_i}(v, T)] \cong G_{i-1}[B_{G_{i-1}}(v, T)]$ coincide identically (having equal finite
vertex and edge counts forces subgraph equality).

To guarantee full fidelity to connected unrooted trees (rather than merely disconnected forests),
[`DynamicLocalConnectedTreeAlg`](Defs.lean) restricts the algorithm's obligation exclusively to
causal histories `P` satisfying [`ForestHistory.ExtendsToUnrootedTree`](Defs.lean)—those
completable via further valid vertex and edge additions to a single connected $n$-vertex
unrooted tree (`Q.state.verts = Finset.univ ∧ Q.state.graph.IsTree`).

## Main Theorems

Define the iterated base-$2$ exponential tower ([`exp2Tower`](Defs.lean)) by
$\operatorname{exp2Tower}(0) = 8$ and
$\operatorname{exp2Tower}(k + 1) = 2^{\operatorname{exp2Tower}(k)}$.

* [`exists_tree_completion`](Main.lean): for every $n > 0$, every valid incremental forest
  history `P : ForestHistory n` satisfies `P.ExtendsToUnrootedTree` (activating any remaining
  vertices in `Fin n` and linking disconnected tree components into a single spanning unrooted
  tree). Thus causal prefixes of connected $n$-vertex unrooted trees coincide with arbitrary
  incremental forest histories on `Fin n`.
* [`nonempty_dynamicLocalThreeColorAlg_self`](Main.lean): **model satisfiability / non-vacuity
  witness** proving that for every $n \in \mathbb{N}$, locality radius $T = n$ admits a valid
  `dynamic-LOCAL` 3-coloring (in fact 2-coloring) algorithm on all $n$-vertex dynamic forests
  and connected unrooted trees.
* [`dynamic_tree_three_coloring_tower_lower_bound`](Main.lean): for all $n > 0$ and $T \in \mathbb{N}$,
  if `Nonempty (DynamicLocalConnectedTreeAlg n T)`, then
  $$n < \operatorname{exp2Tower}(T + 2),$$
  yielding an explicit $T \ge \Omega(\log^* n)$ locality lower bound on connected $n$-vertex
  unrooted trees.
* [`no_constant_locality_dynamic_tree_three_coloring`](Main.lean): for every constant locality
  radius $T \in \mathbb{N}$, setting $N = \operatorname{exp2Tower}(T + 2) > 0$, both
  `DynamicLocalConnectedTreeAlg n T` and `DynamicLocalThreeColorAlg n T` are empty for all
  $n \ge N$.

## Comparison with Existing Results and Scope

* **Akbari et al. (*ICALP 2023*) and Bourreau et al. (`arXiv:2610.19710`, Oct 2026):**
  Akbari et al. proved $O(1)$-locality 3-coloring in `online-LOCAL` (hence `dynamic-LOCAL`) for
  paths, cycles, and *rooted* regular trees, and $O(\log n)$-locality 3-coloring for bipartite
  graphs and unrooted trees; Bourreau et al. recently upgraded the $O(\log n)$ bipartite upper
  bound from `online-LOCAL` to `dynamic-LOCAL` without degree bounds. Neither paper proved any
  super-constant lower bound on acyclic graphs in `dynamic-LOCAL`.
* **Chang et al. (*PODC 2024*, `arXiv:2312.01384`) and Dhar et al. (*OPODIS 2024*, `arXiv:2409.13795`):**
  Chang et al. proved an $\Omega(\log n)$ `online-LOCAL` (hence `dynamic-LOCAL`) lower bound for
  3-coloring 2D grids via topological winding around grid cycles, which does not apply to trees.
  Dhar et al. classified LCL problems on trees across distributed models while leaving the
  sub-logarithmic vs. logarithmic complexity of 3-coloring unrooted trees in `dynamic-LOCAL` and
  `online-LOCAL` open.
* **Coiteux-Roy et al. (*STOC 2024*) and Fraigniaud, Magniez, and Ziccardi (`arXiv:2607.04852`, Jul 2026):**
  Coiteux-Roy et al. proved an $\Omega(\log n)$ lower bound for 3-coloring unrooted trees in the
  `non-signaling` / `quantum-LOCAL` model, which is incomparable with `dynamic-LOCAL` (for
  example, 3-coloring 2D grids takes $O(\log n)$ in `dynamic-LOCAL` vs. $\Omega(\sqrt{n})$ in
  `non-signaling`). Fraigniaud et al. used growing-degree $\Delta$-ary trees to obtain an
  $\Omega(\log^* n)$ bound for quantum 3-coloring of *rooted* trees; in contrast, in
  `dynamic-LOCAL` with edge insertions between roots of unrooted tree components, our lower bound
  rules out $O(1)$ locality on general (unbounded-degree) unrooted trees.
* **Remaining open refinements:** Because the adversarial tree merges below attach up to
  $\operatorname{exp2Tower}(T) + 1$ children to a root, the constructed unrooted trees have
  maximum degree growing with $T$. Whether bounded-degree unrooted trees (such as subcubic trees
  with $\Delta = 3$) admit $O(1)$-locality 3-coloring in `dynamic-LOCAL`, and whether the
  true complexity on general unrooted trees is $\Theta(\log^* n)$ or $\Theta(\log n)$, remain
  open.

## Proof Architecture: The Diagonal Shift Lemma

Set $R = T + 1 \ge 1$. When an edge $\{u, w\}$ is added between the roots of two disjoint tree
components $C_u, C_w$ of a forest state $S$, every vertex $v \in V(S)$ outside
$B_S(u, T) \cup B_S(w, T)$—in particular every vertex in $C_u$ at graph distance $\ge R$ from
$u$ and every vertex in $C_w$ at graph distance $\ge R$ from $w$, as well as every vertex in
other components—cannot reach the new edge $\{u, w\}$ by any walk of length $\le T$ in the
updated graph $S'$, so `NeighborhoodUnchanged T S S' v` holds and $v$'s color is frozen.

Define recursively the finite hierarchy of **colorless-interior profiles** `RawProfile k`:
* `RawProfile 0 := Finset (Fin 3)` (cardinality $2^3 = 8 = \operatorname{exp2Tower}(0)$),
  with available root colors `avail 0 A = A`.
* `RawProfile (k + 1) := Finset (RawProfile k)` (cardinality $\operatorname{exp2Tower}(k + 1)$),
  with available root colors
  $$\operatorname{avail}(k + 1, K) = \{c \in \operatorname{Fin} 3 : \forall x \in K,\; \operatorname{avail}(k, x) \neq \{c\}\}.$$

For a rooted tree component $(C, r)$ of $S$ under proper 3-coloring $\mathrm{col}$, its
depth-$R$ colorless-interior profile records ONLY the frozen colors of vertices at exact
distance $R$ from $r$, grouped inductively as sets-of-sets along the tree levels $R - 1, \dots, 0$
(completely forgetting all mutable colors at distances $< R$). When two disjoint components
$(C_1, r_1)$ and $(C_2, r_2)$ with identical depth-$R$ profile $K \in \mathrm{RawProfile}(R)$ are
joined by the root-to-root edge $\{r_1, r_2\}$:

1. In the updated proper 3-coloring $\mathrm{col}'$, the new root colors $c_1 = \mathrm{col}'(r_1)$
   and $c_2 = \mathrm{col}'(r_2)$ satisfy $c_1 \neq c_2$, and all vertices at distance $\ge R$
   from $r_1$ and $r_2$ keep their frozen colors.
2. Viewing $r_2$ as a new depth-$1$ child of $r_1$, the subtree $C_2$ contributes a new
   depth-$(R - 1)$ child profile $y \in \mathrm{RawProfile}(R - 1)$ to $r_1$'s depth-$R$ profile,
   so the merged tree rooted at $r_1$ has depth-$R$ profile $K \cup \{y\}$.
3. **Diagonal Shift Lemma (`not_mem_of_isShift`)**: every depth-$(R - 1)$ profile $y$ obtainable
   from a depth-$R$ profile $K$ by a valid interior recoloring with root color $c_2$ satisfies
   $y \notin K$!
   * *Base $R = 1$*: each $A \in K \subseteq \mathcal{P}(\operatorname{Fin} 3)$ represents a
     frozen leaf whose color $f(A) \in A$ differs from $c_2$, and the resulting available-color
     set at $r_2$ is $y = \{d \in \operatorname{Fin} 3 : \forall A \in K,\; f(A) \neq d\}$. If
     $y \in K$, then $f(y) \in y$ implies $f(y) \neq f(y)$, contradiction.
   * *Step $R = k + 2$*: each child $z \in K$ is recolored with some root color $f_c(z) \neq c_2$
     yielding a shifted depth-$k$ profile $f_y(z)$ satisfying the shift relation for $z$, and
     $y = \{f_y(z) : z \in K\}$. If $y \in K$, then $f_y(y) \in y$, contradicting the inductive
     hypothesis $f_y(y) \notin y$!

Consequently, pairing two components of identical depth-$R$ profile $K$ **strictly increases**
$|K|$ by $1$ ($|K \cup \{y\}| = |K| + 1$). Starting from $N(T) = (2 M)^S < \operatorname{exp2Tower}(T + 2)$
isolated vertices (where $M = |\mathrm{RawProfile}(R)| = \operatorname{exp2Tower}(T + 1)$ and
$S = \operatorname{exp2Tower}(T) + 1$) and applying pigeonhole pairing over $S$ rounds produces
at least one component of profile cardinality $\ge S > |\mathrm{RawProfile}(T)|$, an immediate
cardinality contradiction.
