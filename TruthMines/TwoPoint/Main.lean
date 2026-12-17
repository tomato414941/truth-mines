module

public import TruthMines.TwoPoint.Incidence
public import TruthMines.TwoPoint.Paste
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # A Borel two-point set cannot have σ-finite length -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.TwoPoint

open Projection

variable {S E : Set Plane}

theorem IsTwoPoint.full_of_null (hs : IsTwoPoint S) (C : Curve)
    (hn : ∀ᵐ m ∂volume.restrict (Icc (-1:ℝ) 1), volume (level m '' (S \ C.trace)) = 0) :
    C.Full := by
  filter_upwards [hn] with m hm
  have hh : ∀ᵐ b, b ∉ level m '' (S \ C.trace) := by
    rwa [ae_iff, show {b | ¬ b ∉ level m '' (S \ C.trace)} = level m '' (S \ C.trace) by
      ext; exact not_not]
  filter_upwards [hh] with b hb
  have he (p : Plane) (hp : p ∈ S) (h : level m p = b) : p ∈ C.trace :=
    by_contra fun h' => hb ⟨p,⟨hp,h'⟩,h⟩
  have ht : Twice S (level m) b := by
    rw [show level m = proj (-m) 1 by ext; simp [level, proj, sub_eq_neg_add]]
    exact hs.2 _ _ (.inr one_ne_zero) _
  obtain ⟨p,hp,q,hq,hne,h₁,h₂⟩ := ht
  obtain ⟨t,ht,rfl⟩ := he p hp h₁
  obtain ⟨u,hu,rfl⟩ := he q hq h₂
  exact ⟨t,ht,u,hu,fun h => hne (congr_arg C.point h),h₁,h₂⟩

/-- Even in a two-point set without any measurability assumption, no σ-finite
Borel part can account for both intersections on almost every line with slope
in the unit interval. The omitted part has non-null projection on a set of
directions of positive outer measure. -/
theorem no_sigmaFinite_core (hs : IsTwoPoint S) (he : MeasurableSet E) (hes : E ⊆ S)
    [SigmaFinite (Projection.length.restrict E)] :
    ¬ ∀ᵐ m ∂volume.restrict (Icc (-1:ℝ) 1), volume (level m '' (S \ E)) = 0 := by
  intro hn
  obtain ⟨P,hP⟩ := select_pieces he
  have hsub : E \ ⋃ n, (P n).trace ⊆ E := sdiff_subset
  have hm := he.diff (MeasurableSet.iUnion fun n => (P n).measurable_trace)
  have hh := projection hm (sparse_mono hs.1 (hsub.trans hes)) hP hsub
  have hc : (curve P he).Embedded S := ⟨(curve_embedded P he).1,
    (curve_embedded P he).2.trans hes⟩
  apply Curve.no_double_coverage hs hc
  apply hs.full_of_null
  filter_upwards [hn,hh] with m h₁ h₂
  have hu : S \ (curve P he).trace ⊆ (S \ E) ∪ (E \ ⋃ n, (P n).trace) := by
    intro p hp
    by_cases h : p ∈ E
    · exact .inr ⟨h,fun h' => hp.2 (curve_covers P he ⟨h,h'⟩)⟩
    · exact .inl ⟨hp.1,h⟩
  refine measure_mono_null (image_mono hu) ?_
  rw [image_union]
  exact measure_union_null h₁ h₂

/-- Any Borel set meeting each line in exactly two points has non-σ-finite
one-dimensional Hausdorff measure. -/
theorem no_sigmaFinite_twoPoint (hs : IsTwoPoint S) (hm : MeasurableSet S) :
    ¬ SigmaFinite ((μH[1] : Measure Plane).restrict S) := by
  intro h
  exact no_sigmaFinite_core hs hm (Subset.refl _) (by simp)

end TruthMines.TwoPoint
