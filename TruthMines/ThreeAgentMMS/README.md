# Three-Agent Additive Maximin and Minimax Share Fair Division (`TruthMines/ThreeAgentMMS`)

Formal Lean 4 foundations and exact finite-polytope reductions for indivisible-item fair division
among three equal-entitlement agents with nonnegative additive valuations (goods) or additive costs
(chores), targeting strict improvements beyond the `11 / 12` (goods) and `19 / 18` (chores)
benchmarks of Uriel Feige and Alexey Norkin (*Improved maximin fair allocation of indivisible items
to three agents*, `arXiv:2205.05363`, 2022; tight negative bounds `39 / 40` and `44 / 43` due to
Feige, Sapir, and Tauber, WINE 2021).

## Modules

- `Defs.lean`: Exact model of `n`-partitions (`IsPartition`), additive bundle values (`bundleVal`),
  proportional shares (`proportionalShare`), Budish's maximin share (`maximinShare`) for goods,
  minimax share (`minimaxShare`) for chores, attainment of optimal partitions, proportional-share
  bounds, positive homogeneity, bijection invariance, and `IsAlphaMMSGoods` / `IsBetaMMSChores`.
- `OrderedReduction.lean`: Master real-valued picking-sequence dominance theorem
  (`exists_equiv_dominating_ordered`) via `Fin.succAbove`, yielding both the Bouveret–Lemaître
  (2016) identical-order preference (IDO) reduction for goods (`exists_alphaMMSGoods_of_ordered`)
  and the Huang–Lu (2021) IDO reduction for chores (`exists_betaMMSChores_of_ordered`).
- `CutAndChoose.lean`: Exact 2-agent Cut-and-Choose (`exists_exact_mms_two_goods`,
  `exists_exact_mms_two_chores`), asymmetric 3-to-2 lone-bundle allocation reductions
  (`exists_three_agent_of_bundle_goods`, `exists_three_agent_of_bundle_chores`), non-unanimous
  divider allocation theorems (`exists_three_agent_of_distinct_bundles_goods`,
  `exists_three_agent_of_distinct_bundles_chores`), and valid ordered 3-agent reductions R1
  (`{0}`) and R2 (`{2, 3}`).
- `AtomicTensor.lean`: Lossless `3 × 3 × 3` (`Atom27`) intersection compression across all three
  agents' optimal MMS partitions (overcoming the 9-bundle proportional-share relaxation barrier of
  Feige and Norkin's `PMM` / `Pmm` reduction), exact unit-slice normalization
  (`IsUnitSliceTensor27`), and symmetry-broken reduction to the compact 81-variable hard-slice
  polytopes `IsHardSliceTensor27Goods α` and `IsHardSliceTensor27Chores β`
  (`exists_alphaMMSGoods_of_hardSliceTensor27`, `exists_betaMMSChores_of_hardSliceTensor27`).
- `Questions.lean`: Exact bidirectional equivalences (`↔`) between arbitrary finite item sets,
  ordered instances on `Fin m`, and the compact 27-atom hard-slice polytopes
  (`threeAgentAdditiveGoodsMMS_iff_hardSliceTensor27`,
  `threeAgentAdditiveChoresMMS_iff_hardSliceTensor27`), together with `@[open_question]`
  declarations `ThreeAgentAdditiveGoodsMMSBeyond11Div12` and
  `ThreeAgentAdditiveChoresMMSBelow19Div18`.
