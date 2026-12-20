module

public import TruthMines.LennardJonesClusterDiameter.Defs
public import TruthMines.LennardJonesClusterDiameter.PoissonMinorant
public import TruthMines.LennardJonesClusterDiameter.FccUpperBound
public import TruthMines.LennardJonesClusterDiameter.LayerDiameterBound

/-!
# Explicit Sub-Half Linear Diameter Upper Bound for 3D Lennard-Jones Ground States

Top-level entry point for the three-dimensional `N`-particle Lennard-Jones global ground-state
diameter formalization:

* `TruthMines.LennardJonesClusterDiameter.Defs`: normalized 3D Lennard-Jones pair potential
  `ljPairPotential r = r⁻¹² - 2 r⁻⁶`, cluster energy `ljEnergy`, global ground-state predicate
  `IsLJGlobalMinimizer`, and non-vacuity witness `exists_isLJGlobalMinimizer_two`.
* `TruthMines.LennardJonesClusterDiameter.PoissonMinorant`: 7-term zero-mean 3D rational Poisson
  pair minorant `poissonMinorantSq`, four-square Markov–Lukács SOS certificate
  `poissonMinorantSq_le_ljPairPotential`, and weighted 3D Bochner stability bound
  `weighted_lj_lower_bound`.
* `TruthMines.LennardJonesClusterDiameter.FccUpperBound`: scaled sheared-basis face-centered cubic
  test cluster `fccCluster N` and all-`N` energy upper bound `ljEnergy_fccCluster_le`.
* `TruthMines.LennardJonesClusterDiameter.LayerDiameterBound`: headline all-`N` sub-half linear
  diameter upper bound `lj_globalMinimizer_diam_le` (`≤ (497 / 1000) * N + 18 * N^{2/3} + 326`)
  and explicit finite-`N` threshold `lj_globalMinimizer_diam_lt_half` (`< N / 2` for
  `N ≥ 254237645375`).
-/
