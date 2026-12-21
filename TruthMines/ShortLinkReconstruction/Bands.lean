module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FinCases

/-!
# Endpoint identification from directed three-color bands
-/
@[expose] public section

namespace TruthMines.ShortLinkReconstruction

variable {X W : Type*}

/-- A step within the two-color subgraph of colors c and c+1. -/
def Band (G : SimpleGraph X) (color : X → Fin 3) (c : Fin 3) (x y : X) : Prop :=
  G.Adj x y ∧
    ((color x = c ∧ color y = c + 1) ∨ (color y = c ∧ color x = c + 1))

def BandsConnected (G : SimpleGraph X) (color : X → Fin 3) : Prop :=
  ∀ (c : Fin 3) (x y : X),
    (color x = c ∨ color x = c + 1) →
    (color y = c ∨ color y = c + 1) →
    Relation.ReflTransGen (Band G color c) x y

/-- The endpoint labels pinned together by this band. -/
def pin (color : X → Fin 3) (plus minus : X → W) (c : Fin 3) (x : X) : W :=
  if color x = c then plus x else minus x

private theorem step_pins (G : SimpleGraph X) (color : X → Fin 3)
    (plus minus : X → W)
    (htransport : ∀ x y, G.Adj x y → color y = color x + 1 → plus x = minus y)
    (c : Fin 3) {x y : X} (h : Band G color c x y) :
    pin color plus minus c x = pin color plus minus c y := by
  have hc : c + 1 ≠ c := by fin_cases c <;> decide
  rcases h with ⟨hxy, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩
  · simpa [pin, hx, hy, hc] using htransport x y hxy (by rw [hx, hy])
  · simpa [pin, hx, hy, hc] using (htransport y x hxy.symm (by rw [hx, hy])).symm

private theorem path_pins (G : SimpleGraph X) (color : X → Fin 3)
    (plus minus : X → W)
    (htransport : ∀ x y, G.Adj x y → color y = color x + 1 → plus x = minus y)
    (c : Fin 3) {x y : X} (h : Relation.ReflTransGen (Band G color c) x y) :
    pin color plus minus c x = pin color plus minus c y := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (step_pins G color plus minus htransport c hstep)

private theorem prev_succ (c : Fin 3) : c + 2 + 1 = c := by
  fin_cases c <;> decide

private theorem ne_prev (c : Fin 3) : c ≠ c + 2 := by
  fin_cases c <;> decide

/-- Within each color both endpoint labels coincide. Thus injective endpoint pairs
give at most three edges. The planar argument supplying band connectivity is separate. -/
theorem at_most_three_recovered_edges [Fintype X] (G : SimpleGraph X)
    (color : X → Fin 3) (plus minus : X → W)
    (hcon : BandsConnected G color)
    (htransport : ∀ x y, G.Adj x y → color y = color x + 1 → plus x = minus y)
    (hinj : Function.Injective (fun x => (plus x, minus x))) :
    Fintype.card X ≤ 3 := by
  have hcolor : Function.Injective color := by
    intro x y hxy
    let c := color x
    have hx : color x = c := rfl
    have hy : color y = c := hxy.symm
    have hp := path_pins G color plus minus htransport c
      (hcon c x y (Or.inl hx) (Or.inl hy))
    let d : Fin 3 := c + 2
    have hd : d + 1 = c := prev_succ c
    have hdc : c ≠ d := ne_prev c
    have hm := path_pins G color plus minus htransport d
      (hcon d x y (Or.inr (hx.trans hd.symm)) (Or.inr (hy.trans hd.symm)))
    apply hinj
    have hplus : plus x = plus y := by simpa [pin, hx, hy] using hp
    have hminus : minus x = minus y := by simpa [pin, hx, hy, hdc] using hm
    exact Prod.ext hplus hminus
  simpa using Fintype.card_le_of_injective color hcolor

#print axioms at_most_three_recovered_edges

end TruthMines.ShortLinkReconstruction
