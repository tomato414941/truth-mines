module

public import TruthMines.WeakSlicing.Thickening

/-!
# Commuting local averages for odd codimension
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeakSlicing

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar

open scoped InnerProductSpace

namespace Slab

variable {d n : ℕ} (A : Slab d n)

def law (i : ℕ) :=
  (radial_law A.Wide (by omega : 0 < n+1) A.wide_rank (scale_pos i)).choose

instance law_prob (i : ℕ) : IsProbabilityMeasure (A.law i) :=
  (radial_law A.Wide (by omega : 0 < n+1) A.wide_rank (scale_pos i)).choose_spec.1

abbrev Draw (d i : ℕ) := Band (scale i) × Orth d

def samples (i : ℕ) : Measure (Draw d i) := (A.law i).prod (orthHaar d)

instance samples_prob (i : ℕ) : IsProbabilityMeasure (A.samples i) := by
  unfold samples
  infer_instance

variable [NeZero d]

def jump {i : ℕ} (a : Draw d i) := ray a.1.val a.2

@[fun_prop] lemma jump_cont {X : Type*} [TopologicalSpace X] {i : ℕ} {a : X → Draw d i}
    (ha : Continuous a) : Continuous (fun x => jump (a x)) := by
  unfold jump
  fun_prop

lemma jump_le {i : ℕ} (a : Draw d i) : ‖jump a‖ ≤ scale i := by
  rw [jump, ray_norm]
  exact sqrt_le_iff.mpr ⟨(scale_pos _).le,a.1.property.2⟩

def smooth (i : ℕ) : Operator d where
  toFun f := ⟨fun x => ∫ a, f (x + jump a) ∂A.samples i,
    average_cont (by unfold Function.uncurry; fun_prop)⟩
  map_add' f g := by
    ext x
    exact integral_add
      (compact_int (f := fun a => f (x + jump a)) (by fun_prop) (μ := A.samples i))
      (compact_int (f := fun a => g (x + jump a)) (by fun_prop) (μ := A.samples i))
  map_smul' c f := by
    ext x
    exact integral_const_mul c (fun a => f (x + jump a))

lemma smooth_apply (i : ℕ) (f : Test d) (x : Space d) :
    A.smooth i f x = ∫ a, f (x + jump a) ∂A.samples i := rfl

lemma smooth_one (i : ℕ) : A.smooth i 1 = 1 := by
  ext x
  simp [smooth_apply]

lemma smooth_comm (i k : ℕ) (f : Test d) :
    A.smooth i (A.smooth k f) = A.smooth k (A.smooth i f) := by
  ext x
  simp only [smooth_apply]
  rw [integral_integral_swap (μ := A.samples i) (ν := A.samples k)
    (f := fun a b => f (x+jump a+jump b)) (compact_int (by unfold Function.uncurry; fun_prop))]
  simp only [add_right_comm x]

lemma smooth_mono (i : ℕ) {x : Space d} {f g : Test d}
    (h : ∀ z, ‖z‖ ≤ scale i → f (x+z) ≤ g (x+z)) : A.smooth i f x ≤ A.smooth i g x := by
  rw [smooth_apply, smooth_apply]
  exact integral_mono (compact_int (by fun_prop)) (compact_int (by fun_prop))
    fun a => h _ (jump_le _)

lemma smooth_mem (i : ℕ) {f : Test d} {x : Space d} {a b : ℝ}
    (h : ∀ z, ‖z‖ ≤ scale i → f (x+z) ∈ Icc a b) :
    A.smooth i f x ∈ Icc a b := by
  have he (y : Space d) (hy : ‖y‖ ≤ scale i) := h y hy
  have hl := A.smooth_mono i (f := a • (1:Test d)) (g := f) (x := x)
    fun z hz => by simpa using (he z hz).1
  have hu := A.smooth_mono i (f := f) (g := b • (1:Test d)) (x := x)
    fun z hz => by simpa using (he z hz).2
  simpa only [map_smul,smooth_one,ContinuousMap.smul_apply,ContinuousMap.one_apply,
    smul_eq_mul,mul_one,mem_Icc] using And.intro hl hu

lemma smooth_vanishes (i : ℕ) {f : Test d} {B : ℝ} (hf : vanishes f B) :
    vanishes (A.smooth i f) (B + scale i) := by
  intro x hx
  suffices A.smooth i f x ∈ Icc (0:ℝ) 0 by simpa using this
  apply A.smooth_mem
  intro z hz
  have e := norm_sub_le (x+z) z
  rw [add_sub_cancel_right] at e
  simp [hf _ (by linarith : B < ‖x+z‖)]

lemma smooth_sum (i : ℕ) {f : Test d} {B : ℝ} (hB : 0 ≤ B)
    (hf : vanishes f B) (x : Space d) :
    radialFactor A.Wide (n+1) (scale i) * A.smooth i f x =
      radialSum A.Wide (n+1) (scale i) (orbit (offset x f)) := by
  have hi : Integrable (fun a : Draw d i => f (x+jump a)) (A.samples i) :=
    compact_int (by fun_prop)
  have he := (radial_law A.Wide (by omega : 0 < n+1) A.wide_rank (scale_pos i)).choose_spec.2
    (orbit (offset x f)) (orbit_cont (offset x f).continuous) ((B+‖x‖)^2) (by
      intro s hs
      have hray : B + ‖x‖ < √s := (lt_sqrt (by positivity)).mpr hs
      apply integral_eq_zero_of_ae
      refine ae_of_all _ fun g => hf _ ?_
      have h := norm_sub_le (x+ray s g) x
      rw [add_sub_cancel_left, ray_norm] at h
      change B < ‖x+ray s g‖
      linarith)
  rw [he,smooth_apply,samples,integral_prod _ hi]
  rfl

end Slab

end TruthMines.WeakSlicing
