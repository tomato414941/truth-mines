module

public import TruthMines.CompoundBilinearConvexity.RankBudget
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # One identity coordinate converts complex bilinear obstructions to real ones -/

@[expose] public section

namespace TruthMines.CompoundBilinearConvexity

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def complexPair (U : Matrix ι ι ℂ) (x y : Finset ι → ℂ) : ℂ :=
  ∑ I, ∑ J, star (x I) * (compoundEntry U I J : ℂ) * y J

noncomputable def complexPermutationPair (p : Equiv.Perm ι) (x y : Finset ι → ℂ) : ℂ :=
  ∑ I, star (x I) * y (I.map p.toEmbedding)

/-- Kovačec's complex–complex scalar convex containment with actual complex
payoffs and a real convex hull in the plane. -/
def ComplexBilinearContainment (U : Matrix ι ι ℂ) : Prop :=
  ∀ x y : Finset ι → ℂ, complexPair U x y ∈ convexHull ℝ (Set.range
    (fun p : Equiv.Perm ι => complexPermutationPair p x y))

private def projected (U : Matrix ι ι ℂ) : Prop :=
  ∀ x y : Finset ι → ℂ, ∃ p : Equiv.Perm ι,
    (complexPair U x y).re ≤ (complexPermutationPair p x y).re

private theorem real_complexPair (U : Matrix ι ι ℂ) (x y : Finset ι → ℂ) :
    (complexPair U x y).re = compoundPair U (fun I => (x I).re) (fun J => (y J).re) +
      compoundPair U (fun I => (x I).im) (fun J => (y J).im) := by
  simp [complexPair, compoundPair, Complex.mul_re, Complex.mul_im, Finset.sum_add_distrib]

private theorem real_complexPermutationPair (p : Equiv.Perm ι) (x y : Finset ι → ℂ) :
    (complexPermutationPair p x y).re = permutationPair p (fun I => (x I).re) (fun J => (y J).re) +
      permutationPair p (fun I => (x I).im) (fun J => (y J).im) := by
  simp [complexPermutationPair, permutationPair, Complex.mul_re, Finset.sum_add_distrib]

private theorem scaled_physical (U : Matrix ι ι ℂ) (x y : Finset ι → ℂ) (c : ℂ) :
    complexPair U x (fun J => c*y J) = c*complexPair U x y := by
  simp only [complexPair, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I _
  apply Finset.sum_congr rfl
  intro J _
  ring

private theorem scaled_vertex (p : Equiv.Perm ι) (x y : Finset ι → ℂ) (c : ℂ) :
    complexPermutationPair p x (fun J => c*y J) = c*complexPermutationPair p x y := by
  simp only [complexPermutationPair, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem projected_iff_complex (U : Matrix ι ι ℂ) :
    projected U ↔ ComplexBilinearContainment U := by
  classical
  constructor
  · intro h x y
    let V := fun p : Equiv.Perm ι => complexPermutationPair p x y
    let z := complexPair U x y
    change z ∈ convexHull ℝ (Set.range V)
    by_contra hn
    have hc : IsClosed (convexHull ℝ (Set.range V)) := ((Set.finite_range V).isCompact_convexHull (𝕜 := ℝ)).isClosed
    obtain ⟨f, a, hV, hz⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
      (convex_convexHull ℝ _) hc hn
    have hlin (v : ℂ) : f v = f 1 * v := by
      calc
        _ = f (v • (1 : ℂ)) := by simp
        _ = _ := by rw [map_smul]; exact mul_comm _ _
    obtain ⟨p, hp⟩ := h x (fun J => f 1 * y J)
    rw [scaled_physical, scaled_vertex] at hp
    have hv := hV (V p) (subset_convexHull ℝ _ (Set.mem_range_self p))
    change (f (V p)).re < a at hv
    change a < (f z).re at hz
    rw [hlin] at hv hz
    exact (not_lt_of_ge hp) (hv.trans hz)
  · intro h x y
    let V := fun p : Equiv.Perm ι => complexPermutationPair p x y
    obtain ⟨p, _, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun p : Equiv.Perm ι => (V p).re) Finset.univ_nonempty
    refine ⟨p, ?_⟩
    have hs : Set.range V ⊆ {z : ℂ | z.re ≤ (V p).re} := by
      rintro _ ⟨q, rfl⟩
      exact hmax q (Finset.mem_univ _)
    exact convexHull_min hs (convex_halfSpace_le Complex.reLm.isLinear (V p).re) (h x y)

private theorem two_tags (f : Finset (Fin 1) → ℝ) : ∑ S, f S = f ∅ + f {0} := by
  have hu : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  rw [hu]; simp

private theorem rank_one_tag_iff_projected (U : Matrix ι ι ℂ) :
    RankBudgetSupport 1 U ↔ projected U := by
  constructor
  · intro h x y
    let a := fun (S : Finset (Fin 1)) (I : Finset ι) => if S = ∅ then (x I).re else (x I).im
    let b := fun (S : Finset (Fin 1)) (I : Finset ι) => if S = ∅ then (y I).re else (y I).im
    obtain ⟨p, hp⟩ := h a b
    refine ⟨p, ?_⟩
    rw [real_complexPair, real_complexPermutationPair]
    simpa [two_tags, a, b] using hp
  · intro h x y
    let a := fun I : Finset ι => (⟨x ∅ I, x {0} I⟩ : ℂ)
    let b := fun I : Finset ι => (⟨y ∅ I, y {0} I⟩ : ℂ)
    obtain ⟨p, hp⟩ := h a b
    refine ⟨p, ?_⟩
    rw [real_complexPair, real_complexPermutationPair] at hp
    simpa [two_tags, a, b] using hp

/-- The real scalar containment after adjoining one identity coordinate is
*equivalent* to full complex–complex bilinear convex containment before
adjoining it. In particular any complex separator yields a real obstruction
in the next dimension. -/
theorem one_identity_iff_complex (U : Matrix ι ι ℂ) :
    RealBilinearSupport (Matrix.fromBlocks U 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) ↔
      ComplexBilinearContainment U :=
  (rank_budget_all_matrices 1 U).trans ((rank_one_tag_iff_projected U).trans (projected_iff_complex U))

end TruthMines.CompoundBilinearConvexity
