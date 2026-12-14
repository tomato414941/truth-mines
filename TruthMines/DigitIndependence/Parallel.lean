module

public import TruthMines.DigitIndependence.ClosedBands

/-!
# Limits supported on finitely many parallel lines

The finite set of offsets must be fixed while the approximation
precision increases. All sums of shifts belong to this ring, as
do all limits on the single line through zero.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DigitIndependence

open Core.NumberTheory Arith Transcendence IndependentBases MahlerPeriods Cobham PadicDynamics Filter Real Topology
open scoped Classical

variable [Sampling] {w : Place ℚ} {P : ℝ → ℝ → Prop} {x : Limit} {c : ℝ}

theorem InBand.finite_lines (hx : InBand w P x) (c : ℝ) :
    ∃ s : Finset ℝ, InBand w (fun a b => P a b ∧ b-c*a ∈ s) x := by
  obtain ⟨u,hu,rfl⟩ := hx
  suffices ∃ s : Finset ℝ, u ∈ band realPlace w (fun a b => P a b ∧ b-c*a ∈ s) by
    obtain ⟨s,hs⟩ := this
    exact ⟨s,_,hs,rfl⟩
  unfold band at hu
  induction hu using Submodule.span_induction with
  | zero => exact ⟨∅,Submodule.zero_mem _⟩
  | mem u hu =>
    exact ⟨{rate w u - c * rate realPlace u},Submodule.subset_span
      ⟨hu.1,hu.2,Finset.mem_singleton_self _⟩⟩
  | add u v hu hv h h' =>
    obtain ⟨s,hs⟩ := h
    obtain ⟨t,ht⟩ := h'
    exact ⟨s ∪ t,Submodule.add_mem _
      (band_le (fun _ _ h => ⟨h.1,Finset.mem_union_left _ h.2⟩) hs)
      (band_le (fun _ _ h => ⟨h.1,Finset.mem_union_right _ h.2⟩) ht)⟩
  | smul a u hu h =>
    obtain ⟨s,hs⟩ := h
    exact ⟨s,Submodule.smul_mem _ _ hs⟩

def parallel (w : Place ℚ) (c : ℝ) : Subalgebra ℚ Limit where
  carrier := {x | ∃ s : Finset ℝ, ClosedBand w (fun a b => b-c*a ∈ s) x}
  zero_mem' := ⟨∅,.zero⟩
  one_mem' := by
    refine ⟨{0}, InBand.close ?_⟩
    simpa using InBand.rat (w := w) (P := fun a b => b-c*a ∈ ({0} : Finset ℝ)) (by simp) 1
  add_mem' := by
    rintro x y ⟨s,hs⟩ ⟨t,ht⟩
    exact ⟨s ∪ t,ClosedBand.add (hs.mono fun _ _ h => Finset.mem_union_left _ h)
      (ht.mono fun _ _ h => Finset.mem_union_right _ h)⟩
  mul_mem' := by
    rintro x y ⟨s,hs⟩ ⟨t,ht⟩
    refine ⟨Finset.image₂ (· + ·) s t,hs.mul ht fun a b u v ha hu => ?_⟩
    rw [show b+v-c*(a+u) = (b-c*a)+(v-c*u) by ring]
    exact Finset.mem_image₂_of_mem ha hu
  algebraMap_mem' a := by
    rw [eq_ratCast]
    exact ⟨{0}, InBand.close (InBand.rat (by simp) a)⟩

theorem mem_parallel : x ∈ parallel w c ↔
    ∃ s : Finset ℝ, ClosedBand w (fun a b => b-c*a ∈ s) x := Iff.rfl

theorem limits_le_parallel (w : Place ℚ) (c : ℝ) : limits (sums w c) ≤ parallel w c := by
  intro x hx
  exact ⟨{0},(ClosedBand.of_limits hx).mono fun _ _ h => Finset.mem_singleton.mpr (sub_eq_zero.mpr h)⟩

theorem all_le_parallel (w : Place ℚ) (c : ℝ) : allSums ≤ parallel w c := by
  intro x hx
  obtain ⟨u,hu,rfl⟩ := generated_all.mem.mp hx
  have h : InBand w (fun _ _ => True) (value u) := by
    refine ⟨u,?_,rfl⟩
    simp only [band,and_true]
    exact hu
  obtain ⟨s,hs⟩ := h.finite_lines c
  exact ⟨s,(hs.mono fun _ _ h => h.2).close⟩

theorem parallel_le (w : Place ℚ) (c : ℝ) : parallel w c ≤ limits allSums := by
  rintro x ⟨s,h⟩
  exact h.in_limits

end TruthMines.DigitIndependence
