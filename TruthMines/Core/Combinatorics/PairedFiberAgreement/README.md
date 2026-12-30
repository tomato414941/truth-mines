# Agreement in paired finite fibers

Pure finite-relation arguments underlying the existing no-triple corank
estimate for synchronizing automata. A map with at most two elements in each
fiber is paired by an involution; a set may omit some fibers and have bounded
internal degree. On the dense part of the complementary relation, agreement
is transitive, and a disagreement forces many reverse disagreements.

- [Agreement](Agreement.lean): sparse sets, complementary edges and
  minimum-degree agreement.
- [Fibers](Fibers.lean): the pairing involution of a finite map and
  cardinality estimates for double fibers and omitted fibers.
- [Projection](Projection.lean): ordered relation edge counts under
  projection through paired fibers, and the covering bound on complementary edges.

All three modules are used by the existing [paired reachable-pair bound](../../Automata/ReachablePairs/PairedBounds.lean),
which is invoked directly by the TripleRendezvous and FourRendezvous results.
No new result or strengthened estimate is claimed.
