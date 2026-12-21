module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.Data.Finset.Sum
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Bilinear tests after identity stabilization

A finite family of real bilinear forms can be reduced to the members fixing
an exposed marking vector. The perturbation uses the same large multiple of
the marker in both coefficient vectors. This is the step that excludes
ambient permutations which move the added coordinates, rather than simply
assuming that they are fixed.
-/

@[expose] public section

namespace TruthMines.CompoundBilinearConvexity.Stabilization

open Filter Finset
open scoped BigOperators

variable {E Γ : Type*} [AddCommGroup E] [Module ℝ E] [Fintype Γ]

/-- Upper support against every real pair of vectors. Negating the first
vector supplies the other side of real scalar convex containment. -/
def BilinearSupport (B : LinearMap.BilinForm ℝ E) (P : Γ → LinearMap.BilinForm ℝ E) : Prop :=
  ∀ x y : E, ∃ g : Γ, B x y ≤ P g x y

private lemma eval_shift (F : LinearMap.BilinForm ℝ E) (x y s : E) (t : ℝ) :
    F (x + t • s) (y + t • s) =
      F x y + t * (F x s + F s y) + t^2 * F s s := by
  simp [map_add, smul_eq_mul]
  ring

private lemma eventually_quadratic_pos (a b c : ℝ) (ha : 0 < a) :
    ∀ᶠ t : ℝ in atTop, 0 < a * t^2 + b*t + c := by
  filter_upwards [eventually_ge_atTop (max 1 ((|b| + |c| + 1)/a))] with t ht
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have ht0 : 0 ≤ t := by linarith
  have hq : |b| + |c| + 1 ≤ t*a := (div_le_iff₀ ha).mp (le_trans (le_max_right _ _) ht)
  have hqt := mul_le_mul_of_nonneg_right hq ht0
  have hb : 0 ≤ (|b|+b)*t := mul_nonneg (by linarith [neg_abs_le b]) ht0
  have hc : 0 ≤ |c| * (t-1) := mul_nonneg (abs_nonneg _) (by linarith)
  nlinarith [neg_abs_le c]

/-- A strict gap in the quadratic coefficient excludes a member of the
finite family for all sufficiently large perturbations simultaneously. -/
theorem support_iff_on_marked_face (B : LinearMap.BilinForm ℝ E)
    (P : Γ → LinearMap.BilinForm ℝ E) (s : E) (H : Set Γ)
    (fixLeft : ∀ g ∈ H, ∀ x : E, B s x = P g s x)
    (fixRight : ∀ g ∈ H, ∀ x : E, B x s = P g x s)
    (strict : ∀ g ∉ H, P g s s < B s s) :
    BilinearSupport B P ↔ ∀ x y : E, ∃ g ∈ H, B x y ≤ P g x y := by
  constructor
  · intro hs x y
    have hlarge (g : Γ) : ∀ᶠ t : ℝ in atTop,
        g ∉ H → P g (x + t • s) (y + t • s) < B (x + t • s) (y + t • s) := by
      by_cases hg : g ∈ H
      · exact Filter.Eventually.of_forall (fun _ hn => (hn hg).elim)
      · filter_upwards [eventually_quadratic_pos (B s s - P g s s)
          (B x s + B s y - (P g x s + P g s y)) (B x y - P g x y)
          (sub_pos.mpr (strict g hg))] with t ht
        intro _
        rw [eval_shift, eval_shift]
        nlinarith only [ht]
    obtain ⟨t, ht⟩ := (Filter.eventually_all.mpr hlarge).exists
    obtain ⟨g, hg⟩ := hs (x + t • s) (y + t • s)
    have hh : g ∈ H := by
      by_contra hn
      exact (not_lt_of_ge hg) (ht g hn)
    refine ⟨g, hh, ?_⟩
    rw [eval_shift, eval_shift, fixLeft g hh s, fixLeft g hh y, fixRight g hh x] at hg
    linarith
  · intro h x y
    obtain ⟨g, _, hg⟩ := h x y
    exact ⟨g, hg⟩

end TruthMines.CompoundBilinearConvexity.Stabilization
