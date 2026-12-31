/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import TruthMines.Core.Combinatorics.EdgeColoring.Basic
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-!
# König's Line-Coloring Theorem

This module proves **König's Line-Coloring Theorem** (König 1916; Diestel, *Graph Theory*,
5th ed., Proposition 5.3.1; Bondy–Murty, *Graph Theory*, Theorem 17.2) for every finite bipartite
simple graph `G` (`G.IsBipartite`, i.e., `G.Colorable 2`):

* `exists_properEdgeColoring_maxDegree_of_bipartite`: `Nonempty (ProperEdgeColoring G (Fin G.maxDegree))`
* `edgeColorable_maxDegree_of_bipartite`: `EdgeColorable G G.maxDegree`
* `chromaticIndex_eq_maxDegree_of_bipartite`: `chromaticIndex G = G.maxDegree`

The proof proceeds by edge-extension induction using `(a, b)`-Kempe chain inversion: in a
bipartite graph, any simple path in `kempeGraph a b` connecting adjacent endpoints `u ~ v` must
have odd length, so if `u` misses `b` then the final edge at `v` must have color `a`, ruling out
reachability whenever `v` misses `a`.

## References

* D. König, *Über Graphen und ihre Anwendung auf Determinantentheorie und Mengenlehre*,
  Math. Ann. 77 (1916), 453–465.
* R. Diestel, *Graph Theory*, 5th ed., Springer (2017), Proposition 5.3.1.
* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Springer (2008), Theorem 17.2.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Combinatorics.EdgeColoring

open SimpleGraph

section Konig

variable {V α : Type*} {G : SimpleGraph V}

/-- Along any walk in a `2`-colored graph, the endpoints share a color iff the walk has even
length. -/
private theorem coloring_fin2_eq_iff_even_length (f : G.Coloring (Fin 2)) :
    ∀ {u v : V} (p : G.Walk u v), f u = f v ↔ Even p.length := by
  intro u v p
  induction p with
  | nil => simp
  | @cons x y z hxy q ih =>
    have hneq : f x ≠ f y := f.valid hxy
    have hfin : f x = f z ↔ f y ≠ f z := by
      have hx := (f x).isLt
      have hy := (f y).isLt
      have hz := (f z).isLt
      have hne_val : (f x).val ≠ (f y).val := fun h => hneq (Fin.ext h)
      constructor
      · intro hxz hyz
        exact hneq (hxz.trans hyz.symm)
      · intro hyz
        have hyz_val : (f y).val ≠ (f z).val := fun h => hyz (Fin.ext h)
        exact Fin.ext (by omega)
    rw [hfin, Ne, ih, Walk.length_cons, Nat.even_add_one]

/-- Bipartite Kempe obstruction: in a `2`-colored graph, if `u ~ v`, `u` misses `b`, and `v`
misses `a`, then `u` and `v` lie in distinct connected components of `kempeGraph a b`. -/
theorem bipartite_kempe_not_reachable (f : G.Coloring (Fin 2))
    (c : PartialEdgeColoring G α) {u v : V} (huv : G.Adj u v)
    {a b : α} (hu : c.IsMissing u b) (hv : c.IsMissing v a) :
    ¬ (c.kempeGraph a b).Reachable u v := by
  classical
  rintro ⟨w⟩
  let p := w.toPath
  have hneq_col : f u ≠ f v := f.valid huv
  let pG : G.Walk u v := p.1.map (SimpleGraph.Hom.ofLE (c.kempeGraph_le a b))
  have hnot_even : ¬ Even p.1.length := by
    intro heven
    apply hneq_col
    rw [coloring_fin2_eq_iff_even_length f pG]
    simpa [pG] using heven
  have hodd : Odd p.1.length := Nat.not_even_iff_odd.1 hnot_even
  exact (c.kempe_path_last_color_of_missing_right p.1 p.2 (G.ne_of_adj huv) hu).2 hodd hv

/-- **König's Line-Coloring Theorem** (existence form): every finite bipartite simple graph `G`
admits a proper edge coloring using `G.maxDegree` colors. -/
theorem exists_properEdgeColoring_maxDegree_of_bipartite
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hbip : G.IsBipartite) :
    Nonempty (ProperEdgeColoring G (Fin G.maxDegree)) := by
  rcases hbip with ⟨f⟩
  refine PartialEdgeColoring.exists_properEdgeColoring_of_step fun c u v huv hnone => ?_
  have hdeg_u : G.degree u ≤ Fintype.card (Fin G.maxDegree) := by
    simpa using G.degree_le_maxDegree u
  have hdeg_v : G.degree v ≤ Fintype.card (Fin G.maxDegree) := by
    simpa using G.degree_le_maxDegree v
  obtain ⟨b, hb⟩ := c.exists_missing_of_uncolored_edge huv hnone hdeg_u
  have hnone' : c.color.get v u huv.symm = none := by
    rw [c.color.get_comm u v huv.symm]
    exact hnone
  obtain ⟨a, ha⟩ := c.exists_missing_of_uncolored_edge huv.symm hnone' hdeg_v
  have hnr : ¬ (c.kempeGraph a b).Reachable u v :=
    bipartite_kempe_not_reachable f c huv hb ha
  let c₁ := c.swapKempeComponent a b u
  have hc₁_u : c₁.IsMissing u a := by
    rw [c.swapKempeComponent_isMissing_of_reachable a b a u u (Reachable.refl u)]
    simpa using hb
  have hc₁_v : c₁.IsMissing v a := by
    rwa [c.swapKempeComponent_isMissing_of_not_reachable a b a u v hnr]
  have hc₁_none : c₁.color.get u v huv = none :=
    (c.swapKempeComponent_get_eq_none_iff a b u u v huv).2 hnone
  let c₂ := c₁.set huv a hc₁_u hc₁_v
  refine ⟨c₂, ?_⟩
  rw [c₁.set_coloredCount_of_none huv a hc₁_u hc₁_v hc₁_none,
    c.swapKempeComponent_coloredCount a b u]
  omega

/-- Every finite bipartite simple graph is `G.maxDegree`-edge-colorable. -/
theorem edgeColorable_maxDegree_of_bipartite
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hbip : G.IsBipartite) :
    EdgeColorable G G.maxDegree :=
  exists_properEdgeColoring_maxDegree_of_bipartite hbip

/-- **König's Line-Coloring Theorem** (chromatic index form): for every finite bipartite simple
graph `G`, `χ'(G) = Δ(G)`. -/
theorem chromaticIndex_eq_maxDegree_of_bipartite
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hbip : G.IsBipartite) :
    chromaticIndex G = G.maxDegree :=
  chromaticIndex_eq_maxDegree_of_edgeColorable (edgeColorable_maxDegree_of_bipartite hbip)

end Konig

end TruthMines.Core.Combinatorics.EdgeColoring
