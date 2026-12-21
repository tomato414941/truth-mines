module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

public section

namespace TruthMines.PentagonTruncationExpanders

open SimpleGraph

/-- The two arc lengths certified in the actual pentagon graph. -/
def PentagonUnitTurn (x y : Fin 5) : Prop :=
  ∃ p q : (cycleGraph 5).Walk x y,
    p.IsPath ∧ q.IsPath ∧ p.length = 2 ∧ q.length = 3

private def translateCycle {n : ℕ} (x : Fin (n + 2)) :
    cycleGraph (n + 2) →g cycleGraph (n + 2) where
  toFun v := v + x
  map_rel' := by
    intro a b h
    simpa only [cycleGraph_adj, add_sub_add_right_eq_sub] using h

private theorem unitTurn_forward {x y : Fin 5} (h : y - x = 2) :
    PentagonUnitTurn x y := by
  let p : (cycleGraph 5).Walk 0 2 :=
    .cons (v := 1) (by decide) (.cons (by decide) .nil)
  let q : (cycleGraph 5).Walk 0 2 :=
    .cons (v := 4) (by decide) (.cons (v := 3) (by decide) (.cons (by decide) .nil))
  have hp : p.IsPath := by rw [Walk.isPath_def]; decide
  have hq : q.IsPath := by rw [Walk.isPath_def]; decide
  let f := translateCycle x
  have hf : Function.Injective f := by
    intro a b he
    exact add_right_cancel (show a + x = b + x from he)
  have hzero : f 0 = x := by change 0 + x = x; simp
  have htwo : f 2 = y := by change 2 + x = y; rw [← h, sub_add_cancel]
  rw [← hzero, ← htwo]
  exact ⟨p.map f, q.map f, (Walk.isPath_map_iff_of_injective hf).2 hp,
    (Walk.isPath_map_iff_of_injective hf).2 hq, by simp [p], by simp [q]⟩

private theorem unitTurn_reverse {x y : Fin 5} (h : PentagonUnitTurn x y) :
    PentagonUnitTurn y x := by
  obtain ⟨p, q, hp, hq, hpL, hqL⟩ := h
  exact ⟨p.reverse, q.reverse, (Walk.isPath_reverse_iff p).2 hp,
    (Walk.isPath_reverse_iff q).2 hq, by simpa using hpL, by simpa using hqL⟩

private theorem triple_sub_two :
    ∀ x y z : Fin 5, x ≠ y → y ≠ z → x ≠ z →
      ((x - y = 2 ∨ y - x = 2) ∨ (y - z = 2 ∨ z - y = 2)) ∨
        (x - z = 2 ∨ z - x = 2) := by decide

/-- Any three different link ports on a pentagon supply the flexible pair
required by the routing construction. -/
theorem pentagon_triple_has_actual_unit_turn (x y z : Fin 5)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    PentagonUnitTurn x y ∨ PentagonUnitTurn y z ∨ PentagonUnitTurn x z := by
  rcases triple_sub_two x y z hxy hyz hxz with ((h | h) | (h | h)) | (h | h)
  · exact Or.inl (unitTurn_reverse (unitTurn_forward h))
  · exact Or.inl (unitTurn_forward h)
  · exact Or.inr (Or.inl (unitTurn_reverse (unitTurn_forward h)))
  · exact Or.inr (Or.inl (unitTurn_forward h))
  · exact Or.inr (Or.inr (unitTurn_reverse (unitTurn_forward h)))
  · exact Or.inr (Or.inr (unitTurn_forward h))

def HexagonTwoTurn (x y : Fin 6) : Prop :=
  ∃ p q : (cycleGraph 6).Walk x y,
    p.IsPath ∧ q.IsPath ∧ p.length = 2 ∧ q.length = 4

private theorem hexagonTwoTurn_forward {x y : Fin 6} (h : y - x = 2) :
    HexagonTwoTurn x y := by
  let p : (cycleGraph 6).Walk 0 2 :=
    .cons (v := 1) (by decide) (.cons (by decide) .nil)
  let q : (cycleGraph 6).Walk 0 2 :=
    .cons (v := 5) (by decide)
      (.cons (v := 4) (by decide) (.cons (v := 3) (by decide) (.cons (by decide) .nil)))
  have hp : p.IsPath := by rw [Walk.isPath_def]; decide
  have hq : q.IsPath := by rw [Walk.isPath_def]; decide
  let f := translateCycle x
  have hf : Function.Injective f := by
    intro a b he
    exact add_right_cancel (show a + x = b + x from he)
  have hzero : f 0 = x := by change 0 + x = x; simp
  have htwo : f 2 = y := by change 2 + x = y; rw [← h, sub_add_cancel]
  rw [← hzero, ← htwo]
  exact ⟨p.map f, q.map f, (Walk.isPath_map_iff_of_injective hf).2 hp,
    (Walk.isPath_map_iff_of_injective hf).2 hq, by simp [p], by simp [q]⟩

private theorem hexagonTwoTurn_reverse {x y : Fin 6} (h : HexagonTwoTurn x y) :
    HexagonTwoTurn y x := by
  obtain ⟨p, q, hp, hq, hpL, hqL⟩ := h
  exact ⟨p.reverse, q.reverse, (Walk.isPath_reverse_iff p).2 hp,
    (Walk.isPath_reverse_iff q).2 hq, by simpa using hpL, by simpa using hqL⟩

private theorem hexagon_triple_sub_two :
    ∀ x y z : Fin 6, x ≠ y → y ≠ z → x ≠ z →
      ((x - y = 2 ∨ y - x = 2) ∨ (y - z = 2 ∨ z - y = 2)) ∨
        (x - z = 2 ∨ z - x = 2) := by decide

/-- Two of any three different hexagon ports have the same parity;
their two routes have lengths two and four. -/
theorem hexagon_triple_has_actual_two_turn (x y z : Fin 6)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    HexagonTwoTurn x y ∨ HexagonTwoTurn y z ∨ HexagonTwoTurn x z := by
  rcases hexagon_triple_sub_two x y z hxy hyz hxz with ((h | h) | (h | h)) | (h | h)
  · exact Or.inl (hexagonTwoTurn_reverse (hexagonTwoTurn_forward h))
  · exact Or.inl (hexagonTwoTurn_forward h)
  · exact Or.inr (Or.inl (hexagonTwoTurn_reverse (hexagonTwoTurn_forward h)))
  · exact Or.inr (Or.inl (hexagonTwoTurn_forward h))
  · exact Or.inr (Or.inr (hexagonTwoTurn_reverse (hexagonTwoTurn_forward h)))
  · exact Or.inr (Or.inr (hexagonTwoTurn_forward h))

end TruthMines.PentagonTruncationExpanders
