module

public import Mathlib.Combinatorics.SimpleGraph.Paths

public section

namespace TruthMines.HighGirthEvenCycleInterval

open SimpleGraph
open scoped Sym2

variable {V : Type*} {G : SimpleGraph V}

def ForwardWalk {s t : V} (p : G.Walk s t) : Prop :=
  p.darts.IsChain (fun e f => f ≠ e.symm)

/-- A nonbacktracking walk shorter than the girth has no repeated vertex. -/
theorem short_forward_walk_isPath [DecidableEq V] {g : ℕ}
    (hG : ∀ v (c : G.Walk v v), c.IsCycle → g ≤ c.length)
    {s t : V} (p : G.Walk s t) (hF : ForwardWalk p) (hLen : p.length < g) :
    p.IsPath := by
  induction p with
  | nil => exact .nil
  | @cons u v w h p ih =>
    have hFp : ForwardWalk p := by
      unfold ForwardWalk at hF ⊢
      exact hF.tail
    have hp := ih hFp (by simp only [Walk.length_cons] at hLen; omega)
    refine (Walk.cons_isPath_iff h p).2 ⟨hp, ?_⟩
    intro hx
    let q := p.takeUntil u hx
    have hq : q.IsPath := hp.takeUntil hx
    have he : s(u, v) ∉ q.edges := by
      intro he
      have hs : s(v, u) ∈ q.edges := by rwa [Sym2.eq_swap]
      have heq : q = h.symm.toWalk := hq.eq_adj_toWalk_of_mem_edges hs
      have hdec : p = q.append (p.dropUntil u hx) := (p.take_spec hx).symm
      have hd : p.darts = ⟨(v, u), h.symm⟩ :: (p.dropUntil u hx).darts := by
        calc
          _ = (q.append (p.dropUntil u hx)).darts := congrArg (fun p : G.Walk v w => p.darts) hdec
          _ = _ := by rw [Walk.darts_append, heq, SimpleGraph.Adj.darts_toWalk, List.singleton_append]
      unfold ForwardWalk at hF
      rw [Walk.darts_cons, hd] at hF
      exact (List.isChain_cons_cons.mp hF).1 rfl
    have hC := hG u (Walk.cons h q) ((Walk.cons_isCycle_iff q h).2 ⟨hq, he⟩)
    have hqLen : q.length ≤ p.length := p.length_takeUntil_le_length hx
    simp only [Walk.length_cons] at hC hLen
    omega

/-- Short distinct paths with a common start cannot meet again below girth. -/
theorem short_paths_same_end_equal {g : ℕ}
    (hG : ∀ v (c : G.Walk v v), c.IsCycle → g ≤ c.length)
    {s t : V} {p q : G.Walk s t} (hp : p.IsPath) (hq : q.IsPath)
    (hLen : p.length + q.length < g) : p = q := by
  by_contra hn
  obtain ⟨v, _, _, c, hc, hle⟩ := hp.exists_isCycle_length_le_add_of_ne hq hn
  have := hG v c hc
  omega


end TruthMines.HighGirthEvenCycleInterval
