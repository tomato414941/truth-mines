module

public import TruthMines.CliqueGeometrySplitting.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Randomized List Progress and Logarithmic Potential-Decay Splitting

Abstract finite probability distributions and randomized witness-list progress over an arbitrary
finite carrier `R` (such as lines of a multi-type clique geometry on an edge-colored configuration)
with multi-vertex individualization tuples of bounded length `k`:

* `FinProb Ω`: exact finite probability mass functions over a finite outcome space `Ω`.
* `IsWitnessList`, `elemWeight`, `pairWeight`, and `potential`: reciprocal shortest-list weights
  tracking partial progress toward distinguishing every pair of vertices under naive refinement.
* `ObeysListRules`: abstract restriction and transfer rules along a random label `ρ : Ω → R → ℝ`
  and random symmetric bounded-degree relation `Γ : Ω → R → Finset R`.
* `progress_lemma` and `exists_discrete_pins_of_progress`: expected `1 / (64 B^4)` relative
  potential drop per random step and logarithmic tuple existence.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.CliqueGeometrySplitting

open scoped BigOperators

/-- A finite probability distribution over a finite outcome type `Ω`. -/
structure FinProb (Ω : Type*) [Fintype Ω] where
  prob : Ω → ℝ
  prob_nonneg : ∀ ω : Ω, 0 ≤ prob ω
  sum_prob : ∑ ω : Ω, prob ω = 1

/-- Expectation of a real-valued random variable `X : Ω → ℝ` under `μ : FinProb Ω`. -/
def FinProb.expect {Ω : Type*} [Fintype Ω] (μ : FinProb Ω) (X : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, μ.prob ω * X ω

/-- A set `S : Finset R` (not containing `r`) is a witness list for `r : R` with respect to an
undistinguished vertex pair `(x, y)`, current pins `pins`, and an admissible family `Vis` of
readable subsets of `R`, if every `Vis`-admissible set containing `r` intersects `S` on every
further refinement that still fails to distinguish `x` and `y`. -/
def IsWitnessList {V R : Type*} [DecidableEq R]
    (Vis : (V → ℕ) → Finset R → Prop)
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (pins : List V) (x y : V) (r : R) (S : Finset R) : Prop :=
  r ∉ S ∧
    ∀ more : List V,
      wlColor G (pins ++ more) x = wlColor G (pins ++ more) y →
      ∀ T : Finset R, Vis (wlColor G (pins ++ more)) T → r ∈ T → (S ∩ T).Nonempty

/-- Reciprocal length `1 / |S|` of a shortest witness list `S` for `r : R`, or `0` if none exists. -/
noncomputable def elemWeight {V R : Type*} [Fintype R] [DecidableEq R]
    (Vis : (V → ℕ) → Finset R → Prop)
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (pins : List V) (x y : V) (r : R) : ℝ := by
  classical
  let sizes : Finset ℕ :=
    ((Finset.univ : Finset (Finset R)).filter
      (fun S => IsWitnessList Vis G pins x y r S)).image Finset.card
  exact if h : sizes.Nonempty then 1 / ((sizes.min' h : ℕ) : ℝ) else 0

/-- Total witness-list weight summed over all tracked elements `r ∈ tracked`. -/
noncomputable def pairWeight {V R : Type*} [Fintype R] [DecidableEq R]
    (Vis : (V → ℕ) → Finset R → Prop) (tracked : Finset R)
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (pins : List V) (x y : V) : ℝ :=
  ∑ r ∈ tracked, elemWeight Vis G pins x y r

/-- Global reciprocal-weight potential summed over all ordered undistinguished pairs `(x, y)`. -/
noncomputable def potential {V R : Type*} [Fintype R] [DecidableEq R]
    (Vis : (V → ℕ) → Finset R → Prop) (tracked : Finset R)
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (pins : List V) : ℝ :=
  ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
      (fun p : V × V => p.1 ≠ p.2 ∧ wlColor G pins p.1 = wlColor G pins p.2),
    1 / pairWeight Vis tracked G pins p.1 p.2

/-- Union of `Γ r` over `r ∈ S`. -/
def relImage {R : Type*} [DecidableEq R] (Γ : R → Finset R) (S : Finset R) : Finset R :=
  S.biUnion Γ

/-- Random step `(stepPins, ρ, Γ)` obeys the abstract restriction and transfer rules on `R` with
degree cap `D ≥ 1`. -/
structure ObeysListRules {Ω V R : Type*} [Fintype Ω] [Fintype V] [DecidableEq V]
    [Fintype R] [DecidableEq R]
    (Vis : (V → ℕ) → Finset R → Prop)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (stepPins : Ω → List V) (ρ : Ω → R → ℝ) (Γ : Ω → R → Finset R) (D : ℕ) : Prop where
  D_pos : 1 ≤ D
  vis_univ : ∀ pins : List V, Vis (wlColor G pins) Finset.univ
  rho_nonneg : ∀ (ω : Ω) (r : R), 0 ≤ ρ ω r
  gamma_symm : ∀ (ω : Ω) (r₁ r₂ : R), r₂ ∈ Γ ω r₁ ↔ r₁ ∈ Γ ω r₂
  gamma_self : ∀ (ω : Ω) (r : R), (Γ ω r).Nonempty → r ∈ Γ ω r
  gamma_card_le : ∀ (ω : Ω) (r : R), (Γ ω r).card ≤ D
  restriction : ∀ (ω : Ω) (pins : List V) (x y : V) (r : R) (S : Finset R),
    x ≠ y →
    wlColor G (pins ++ stepPins ω) x = wlColor G (pins ++ stepPins ω) y →
    IsWitnessList Vis G pins x y r S →
    0 < ρ ω r →
    IsWitnessList Vis G (pins ++ stepPins ω) x y r (S.filter (fun r' => ρ ω r' = ρ ω r))
  transfer : ∀ (ω : Ω) (pins : List V) (x y : V) (r w : R) (S : Finset R),
    x ≠ y →
    wlColor G (pins ++ stepPins ω) x = wlColor G (pins ++ stepPins ω) y →
    IsWitnessList Vis G pins x y r S →
    w ∈ Γ ω r \ relImage (Γ ω) S →
    IsWitnessList Vis G (pins ++ stepPins ω) x y w (relImage (Γ ω) S)

/-- Relative decrease `1 - W / W'` of `1 / W` for a fixed undistinguished pair `(x, y)` after
appending `stepPins ω` (equal to `1` when `(x, y)` becomes distinguished). -/
noncomputable def pairRelDrop {V R : Type*} [Fintype V] [DecidableEq V]
    [Fintype R] [DecidableEq R]
    (Vis : (V → ℕ) → Finset R → Prop) (tracked : Finset R)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (pins more : List V) (x y : V) : ℝ :=
  if wlColor G (pins ++ more) x = wlColor G (pins ++ more) y then
    1 - pairWeight Vis tracked G pins x y / pairWeight Vis tracked G (pins ++ more) x y
  else
    1

/-- Abstract randomized list-progress lemma over arbitrary finite witness carriers `R`. -/
theorem progress_lemma {Ω V R : Type*} [Fintype Ω] [Fintype V] [DecidableEq V]
    [Fintype R] [DecidableEq R]
    (μ : FinProb Ω)
    (Vis : (V → ℕ) → Finset R → Prop) (tracked : Finset R)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (stepPins : Ω → List V) (ρ : Ω → R → ℝ) (Γ : Ω → R → Finset R)
    (D : ℕ) (B η : ℝ)
    (hB : 2 ≤ B) (hη : 0 < η)
    (hRules : ObeysListRules Vis G stepPins ρ Γ D)
    (hWeightLB : ∀ (pins : List V) (x y : V),
      x ≠ y → wlColor G pins x = wlColor G pins y →
      1 / B ≤ pairWeight Vis tracked G pins x y)
    (hPosLabel : ∀ (ω : Ω) (r : R), 0 < ρ ω r → 4 * B ≤ ρ ω r)
    (hExpRho : ∀ r ∈ tracked, 1 ≤ μ.expect (fun ω => ρ ω r))
    (hExpPair : ∀ r ∈ tracked, ∀ r' : R, r' ≠ r →
      μ.expect (fun ω => ρ ω r * ρ ω r') ≤ B)
    (hExpSq : ∀ r ∈ tracked, η * μ.expect (fun ω => (ρ ω r) ^ 2) ≤ B)
    (hExpReach : ∀ r ∈ tracked,
      (D : ℝ) / B ≤ μ.expect (fun ω => (((Γ ω r ∩ tracked).erase r).card : ℝ)))
    (hExpOverlap : ∀ r ∈ tracked, ∀ r' : R, r' ≠ r →
      μ.expect (fun ω => ((Γ ω r ∩ Γ ω r').card : ℝ)) ≤ η * (D : ℝ))
    (pins : List V) (x y : V) (hne : x ≠ y) (hundist : wlColor G pins x = wlColor G pins y) :
    1 / (64 * B ^ 4) ≤ μ.expect (fun ω => pairRelDrop Vis tracked G pins (stepPins ω) x y) := by
  sorry

/-- Potential-decay iteration theorem: bounded-length random steps satisfying `progress_lemma`
produce a discrete naive-refinement coloring using at most
`k * (Nat.floor (64 * B^4 * Real.log (2 * B * |tracked| * |V|^2)) + 1)` individualized vertices. -/
theorem exists_discrete_pins_of_progress {Ω V R : Type*}
    [Fintype Ω] [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq R]
    (μ : FinProb Ω)
    (Vis : (V → ℕ) → Finset R → Prop) (tracked : Finset R)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (stepPins : Ω → List V) (ρ : Ω → R → ℝ) (Γ : Ω → R → Finset R)
    (D k : ℕ) (B η : ℝ)
    (hCardV : 2 ≤ Fintype.card V) (hTrackedPos : tracked.Nonempty)
    (hB : 2 ≤ B) (hη : 0 < η)
    (hLen : ∀ ω : Ω, (stepPins ω).length ≤ k)
    (hRules : ObeysListRules Vis G stepPins ρ Γ D)
    (hWeightLB : ∀ (pins : List V) (x y : V),
      x ≠ y → wlColor G pins x = wlColor G pins y →
      1 / B ≤ pairWeight Vis tracked G pins x y)
    (hPosLabel : ∀ (ω : Ω) (r : R), 0 < ρ ω r → 4 * B ≤ ρ ω r)
    (hExpRho : ∀ r ∈ tracked, 1 ≤ μ.expect (fun ω => ρ ω r))
    (hExpPair : ∀ r ∈ tracked, ∀ r' : R, r' ≠ r →
      μ.expect (fun ω => ρ ω r * ρ ω r') ≤ B)
    (hExpSq : ∀ r ∈ tracked, η * μ.expect (fun ω => (ρ ω r) ^ 2) ≤ B)
    (hExpReach : ∀ r ∈ tracked,
      (D : ℝ) / B ≤ μ.expect (fun ω => (((Γ ω r ∩ tracked).erase r).card : ℝ)))
    (hExpOverlap : ∀ r ∈ tracked, ∀ r' : R, r' ≠ r →
      μ.expect (fun ω => ((Γ ω r ∩ Γ ω r').card : ℝ)) ≤ η * (D : ℝ)) :
    ∃ pins : List V,
      pins.length ≤
        k * (Nat.floor (64 * B ^ 4 *
          Real.log (2 * B * (tracked.card : ℝ) * ((Fintype.card V : ℝ) ^ 2))) + 1) ∧
      IsDiscrete (wlColor G pins) := by
  sorry

end TruthMines.CliqueGeometrySplitting
