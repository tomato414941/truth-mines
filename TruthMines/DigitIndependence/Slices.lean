module

public import TruthMines.DigitIndependence.Parallel

/-!
# Transverse slices of a limit on finitely many parallel lines

A line in a second direction meets the support on a bounded set of
real rates. The entire slice therefore stabilizes at finite precision.
A nonzero limit has a nonzero slice.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DigitIndependence

open Core.NumberTheory Arith Transcendence IndependentBases MahlerPeriods Cobham PadicDynamics Filter Real Topology
open scoped Classical

variable [Sampling] {w : Place ℚ} {c d t : ℝ} {x y z : Limit}

structure Slice (w : Place ℚ) (c t : ℝ) (x y : Limit) : Prop where
  onLine : InBand w (fun a b => b-c*a = t) y
  offLine : ClosedBand w (fun a b => b-c*a ≠ t) (x-y)

theorem Slice.unique (hy : Slice w c t x y) (hz : Slice w c t x z) : y = z := by
  apply sub_eq_zero.mp
  apply (hy.onLine.sub hz.onLine).close.disjoint (Q := fun a b => b-c*a ≠ t) _ (fun _ _ h h' => h' h)
  simpa using hz.offLine.sub hy.offLine

omit [Sampling] in
private theorem intersection_bound (h : c ≠ d) (s : Finset ℝ) (t : ℝ) :
    ∃ r : ℝ, ∀ a b : ℝ, b-d*a ∈ s → b-c*a = t → r ≤ a := by
  obtain ⟨r,hr⟩ := (s.image (fun z => (z-t)/(c-d))).bddBelow
  refine ⟨r,fun a b hs ht => hr ?_⟩
  apply Finset.mem_image.mpr
  refine ⟨_,hs, (div_eq_iff (sub_ne_zero.mpr h)).mpr ?_⟩
  rw [← ht]
  ring

theorem slice_exists (h : c ≠ d) (hx : x ∈ parallel w d) (t : ℝ) :
    ∃ y, Slice w c t x y := by
  obtain ⟨s,hs⟩ := mem_parallel.mp hx
  obtain ⟨r,hr⟩ := intersection_bound h s t
  obtain ⟨u,hu,hu'⟩ := hs r
  obtain ⟨y,hy,hy'⟩ := hu.split (fun a b => b-c*a = t)
  refine ⟨y,hy.mono (fun _ _ p => p.2),fun k => ?_⟩
  obtain ⟨v,hv,hv'⟩ := hs (min r k)
  obtain ⟨z,hz,hz'⟩ := hv.split (fun a b => b-c*a = t)
  have he : y = z := by
    apply sub_eq_zero.mp
    apply (hy.sub hz).vanish (r := r) _ (fun a b p => hr a b p.1 p.2)
    apply (hy.sub hz).separate (hz'.sub hy') (fun _ _ p q => q.2 p.2)
    rw [show y-z-((v-z)-(u-y)) = (x-v)-(x-u) by ring]
    exact (hv'.mono (min_le_left ..)).sub hu'
  subst z
  exact ⟨_,hz'.mono (fun _ _ p => p.2),by simpa using hv'.mono (min_le_right ..)⟩

private theorem vanish_without_slices (hx : x ∈ limits allSums)
    (h : ∀ t, ClosedBand w (fun a b => b-c*a ≠ t) x) : x = 0 := by
  apply Small.vanish
  intro r
  obtain ⟨u,hu,hu'⟩ := hx
  obtain ⟨j,hj⟩ := (hu' r).exists
  obtain ⟨s,hs⟩ := mem_parallel.mp (all_le_parallel w c (hu j))
  obtain ⟨v,hv,hv'⟩ := hs r
  have he : Small r (x-v) := by simpa using hv'.sub hj
  clear hs hv' hj
  induction s using Finset.induction_on generalizing v with
  | empty =>
    have hv0 : Small r v := hv.small fun a b p => (Finset.notMem_empty _ p).elim
    simpa using he.add hv0
  | insert t s ht ih =>
    obtain ⟨y,hy,hy'⟩ := hv.split (fun a b => b-c*a = t)
    have hcomp := hy'.mono (Q := fun a b => b-c*a ≠ t) (fun _ _ p => p.2)
    have hy0 : Small r y := by
      apply hy.close.separate ((h t).sub hcomp.close) (fun _ _ p q => q p.2)
      rw [show y-(x-(v-y)) = -(x-v) by ring]
      exact he.neg
    apply ih (v-y) (hy'.mono fun _ _ p => (Finset.mem_insert.mp p.1).resolve_left p.2)
    rw [show x-(v-y) = x-v+y by ring]
    exact he.add hy0

theorem slice_nonzero (h : c ≠ d) (hx : x ∈ parallel w d) (hx' : x ≠ 0) :
    ∃ t y, Slice w c t x y ∧ y ≠ 0 := by
  by_contra! hn
  apply hx' (vanish_without_slices (parallel_le _ _ hx) (c := c) (w := w) ?_)
  intro t
  obtain ⟨y,hy⟩ := slice_exists h hx t
  simpa [hn t y hy] using hy.offLine

end TruthMines.DigitIndependence
