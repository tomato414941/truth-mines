module

public import TruthMines.RegularSidorenko.Fourth
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The twelve-vertex test in a finite simple host

We use the precise incidence list from Mira, *A twelve-vertex counterexample
to Sidorenko's inequality*, (1). The theorem assumes a density deficit and
a centered operator bound for the same regular host. Neither assumption
is asserted here for a particular host.
-/

@[expose] public section

open Finset Fintype
open scoped Classical
noncomputable section
namespace RegularSidorenko

def point : Fin 20 → Fin 6 := ![0,2,1, 0,5,4,2, 0,1,5, 1,2,3, 1,3,4,5, 2,4,3]
def face : Fin 20 → Fin 6 := ![0,0,0, 1,1,1,1, 2,2,2, 3,3,3, 4,4,4,4, 5,5,5]

private theorem incidence_simple : simple point face := by
  change ∀ i j : Fin 20, (point i,face i) = (point j,face j) → i = j
  decide

private theorem point_fills : fills 4 point (![0,3,4,5] : Fin 4 → Fin 6) := by
  intro a
  simp [Fin.sum_univ_succ, point]
  omega

private theorem face_fills : fills 4 face (![0,2,3,5] : Fin 4 → Fin 6) := by
  intro a
  simp [Fin.sum_univ_succ, face]
  omega

variable {X V E : Type} [Fintype X] [Fintype V] [Fintype E]

def uniform (X : Type) [Fintype X] (_ : X) : ℝ := (card X : ℝ)⁻¹

def adjacency (G : SimpleGraph X) (x y : X) : ℝ := if G.Adj x y then 1 else 0

/-- Each vertex is sampled independently and uniformly with replacement. -/
def homDensity (G : SimpleGraph X) (l r : E → V) : ℝ :=
  density (uniform X) (adjacency G) l r

private theorem normalize (G : SimpleGraph X) {p : ℝ} (hp : 0 < p) (l r : E → V) :
    density (uniform X) (fun x y => adjacency G x y / p) l r < 1 ↔
      homDensity G l r < p ^ card E := by
  rw [← div_lt_one (pow_pos hp (card E))]
  unfold homDensity density part
  rw [sum_div]
  simp only [prod_div_distrib, prod_const, card_univ, mul_div_assoc]

/-- A 4-regular counterexample on the very same finite simple host as the
twelve-vertex test, given the centered norm bound and the original deficit.
The common row density p is also the ordinary edge density of G. -/
theorem four_regular_of_incidence [Nonempty X] (G : SimpleGraph X) {p : ℝ}
    (hp : 0 < p) (hreg : ∀ x, ∑ y, uniform X y * adjacency G x y = p)
    (hc : centeredBound (uniform X) (fun x y => adjacency G x y / p))
    (hbad : homDensity G point face < p ^ 20) :
    ∃ (U F : Type) (_ : Fintype U) (_ : Fintype F) (a b : F → U),
      simple a b ∧ regular 4 a ∧ regular 4 b ∧ homDensity G a b < p ^ card F := by
  have hm : ∀ x, 0 < uniform X x := by
    intro x
    unfold uniform
    positivity
  have hprob : ∑ x, uniform X x = 1 := by
    simp [uniform, Fintype.card_ne_zero]
  let W := fun x y => adjacency G x y / p
  have hw : ∀ x y, 0 ≤ W x y := by
    intro x y
    unfold W adjacency
    split <;> positivity
  have hrow : ∀ x, ∑ y, uniform X y * W x y = 1 := by
    intro x
    simp only [W, ← mul_div_assoc, ← sum_div, hreg, div_self hp.ne']
  have hcol : ∀ y, ∑ x, uniform X x * W x y = 1 := by
    intro y
    have sym (x) : W x y = W y x := by simp only [W, adjacency, G.adj_comm (u := x) (v := y)]
    simp_rw [sym]
    exact hrow y
  have hd : density (uniform X) W point face < 1 :=
    (normalize G hp point face).mpr (by simpa using hbad)
  obtain ⟨U,F,hu,hf,a,b,hs,hl,hr,ht⟩ :=
    regular_completion (by decide : 2 ≤ 4) hm hprob hw hrow
      (strictHC_of_centeredBound hm hprob hrow hcol hc) incidence_simple point_fills face_fills hd
  exact ⟨U,F,hu,hf,a,b,hs,hl,hr,(normalize G hp a b).mp ht⟩

end RegularSidorenko
