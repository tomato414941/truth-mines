# Native local minimal free resolutions

For a commutative Noetherian local ring and a finite module, the modules in this directory construct the actual minimal free resolution, starting with a basis of the residue head and Nakayama's lemma.

* `Betti` defines local Betti lengths using the native module-category Tor functor and the Betti number as the corresponding natural number.
* `MinimalCover` constructs the finite-rank residue-head cover, proves surjectivity and the base-change bijection, and detects vanishing rank.
* `MinimalResolution` iterates the actual syzygy kernels, proves the resulting free complex is an augmented projective resolution, proves zero differentials after residue-field tensoring, identifies all Tor lengths with the finite free ranks, and proves rank-zero termination. The packaged `FiniteMod` retains the native bundled module and finiteness instance.

This is a consolidation of the corresponding established constructions from `Results.LocalBettiGrowth`. Existing result modules continue to use the same mathematical constructions and claim definitions through compatibility imports and abbreviations. No new result or weakened verification is claimed.
