# Finite permutation subset placement

These are the existing additive-cost support-elimination tools used by the
transitive and bounded-orbit synchronization proofs. They quantify the word
length directly in the shared finite automaton model, without a group
diameter hypothesis.

- `Schedule`: common natural-number bounds and the weighted-placement cutoff.
- `Costs`, `Exceptions`, `Elimination`: orbit tables, energy smoothing,
  bounded exceptional positions, and support removal.
- `Iteration`, `Gap`, `Partition`: iterated bounded-cost elimination,
  selecting an empty size interval, and grouping small-orbit subsets.
- `Average`, `Weights`, `Means`: ordinary and weighted additive costs,
  with upper and lower short-word approximations to the transitive mean.

The single-result dense-target cardinality argument and reset cutoff,
non-transitive grouping and orbit-color means, and balanced-mass applications
remain in their respective result packages. The mathematical bounds and
all underlying definitions are those of the adopted reset proofs.
