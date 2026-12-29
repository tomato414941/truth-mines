module

public import TruthMines.Results.RepeatChannel.Expectation
public import TruthMines.Core.InformationTheory.LawComplexMean

/-!
# Complex expectation on a finite experiment

The existing experiment has finite support but its underlying alphabet need
not be a Fintype. Restrict to any finite set on which its mass expansion is
valid; the resulting native finite law agrees on every test, not merely
the tests used in a particular reconstruction result.
-/

@[expose] public section

noncomputable section

open Finset Real
open TruthMines.Core.InformationTheory

namespace TruthMines.Results.RepeatChannel

namespace Experiment

variable {α : Type} (P : Experiment α)

/-- A finite native law on any valid mass-expansion set of an experiment. -/
def nativeLawOn (s : Finset α)
    (hs : ∀ f : α → ℝ, P.E f = ∑ a ∈ s, P.mass a * f a) : Law s where
  w a := P.mass a
  nonneg a := P.mass_nonneg a
  total := by
    rw [Finset.sum_coe_sort]
    simpa using (hs (fun _ => 1)).symm

/-- Exact comparison for all real tests on the original alphabet. -/
lemma nativeLawOn_mean (s : Finset α)
    (hs : ∀ f : α → ℝ, P.E f = ∑ a ∈ s, P.mass a * f a) (f : α → ℝ) :
    (P.nativeLawOn s hs).mean (fun a => f a) = P.E f := by
  change (∑ a : s, P.mass (a : α) * f a) = P.E f
  exact (Finset.sum_coe_sort s (fun a : α => P.mass a * f a)).trans (hs f).symm

end Experiment

variable {α : Type}

/-- The original coordinatewise complex expectation of a finite experiment. -/
def cm (P : Experiment α) (f : α → ℂ) : ℂ :=
  ⟨P.E fun a => (f a).re, P.E fun a => (f a).im⟩

lemma cm_eq_native (P : Experiment α) (s : Finset α)
    (hs : ∀ f : α → ℝ, P.E f = ∑ a ∈ s, P.mass a * f a) (f : α → ℂ) :
    cm P f = (P.nativeLawOn s hs).complexMean (fun a => f a) := by
  apply Complex.ext
  · exact (P.nativeLawOn_mean s hs (fun a => (f a).re)).symm
  · exact (P.nativeLawOn_mean s hs (fun a => (f a).im)).symm

lemma expand_cm {P : Experiment α} {s : Finset α}
    (hs : ∀ f : α → ℝ, P.E f = ∑ a ∈ s, P.mass a * f a) (f : α → ℂ) :
    cm P f = ∑ a ∈ s, (P.mass a:ℂ)*f a := by
  rw [cm_eq_native P s hs, Law.complexMean_eq_sum]
  change (∑ a : s, (P.mass (a : α) : ℂ) * f a) = _
  exact Finset.sum_coe_sort s (fun a : α => (P.mass a : ℂ) * f a)

lemma cm_add (P : Experiment α) (f g : α → ℂ) :
    cm P (fun a => f a + g a) = cm P f + cm P g := by
  obtain ⟨s,hs⟩ := P.expand
  simp only [cm_eq_native P s hs, Law.complexMean_add]

lemma cm_sub (P : Experiment α) (f g : α → ℂ) :
    cm P (fun a => f a-g a) = cm P f-cm P g := by
  obtain ⟨s,hs⟩ := P.expand
  simp only [cm_eq_native P s hs, Law.complexMean_sub]

lemma cm_mul (P : Experiment α) (z : ℂ) (f : α → ℂ) :
    cm P (fun a => z*f a) = z * cm P f := by
  obtain ⟨s,hs⟩ := P.expand
  simp only [cm_eq_native P s hs, Law.complexMean_mul]

lemma cm_mul' (P : Experiment α) (f : α → ℂ) (z : ℂ) :
    cm P (fun a => f a*z) = cm P f * z := by
  simp_rw [mul_comm _ z, cm_mul]

lemma cm_const (P : Experiment α) (z : ℂ) : cm P (fun _ => z) = z := by
  obtain ⟨s,hs⟩ := P.expand
  simp only [cm_eq_native P s hs, Law.complexMean_const]

lemma cm_real (P : Experiment α) (f : α → ℝ) :
    cm P (fun a => (f a:ℂ)) = (P.E f:ℂ) := by
  obtain ⟨s,hs⟩ := P.expand
  rw [cm_eq_native P s hs, Law.complexMean_real, P.nativeLawOn_mean]

lemma cm_norm (P : Experiment α) (f : α → ℂ) : ‖cm P f‖ ≤ P.E (fun a => ‖f a‖) := by
  obtain ⟨s,hs⟩ := P.expand
  rw [cm_eq_native P s hs, ← P.nativeLawOn_mean s hs]
  exact (P.nativeLawOn s hs).complexMean_norm _

lemma cm_bound {P : Experiment α} {f : α → ℂ} {B : ℝ}
    (h : ∀ a, 0 < P.mass a → ‖f a‖ ≤ B) : ‖cm P f‖ ≤ B :=
  (cm_norm P f).trans ((P.mono_mass h).trans_eq (P.const B))

/-- Exact bounded real projection for any two finite experiments on the
same alphabet, by applying the native law argument on their common
finite support and extending the test by zero. -/
lemma exists_real_test_of_cm_gap (P Q : Experiment α) {f : α → ℂ} {B : ℝ}
    (hB : 0 < B) (hp : ∀ a, 0 < P.mass a → ‖f a‖ ≤ B)
    (hq : ∀ a, 0 < Q.mass a → ‖f a‖ ≤ B)
    (hg : 0 < ‖cm P f - cm Q f‖) :
    ∃ T : α → ℝ, (∀ a, |T a| ≤ 1) ∧
      P.E T - Q.E T = B⁻¹ * ‖cm P f - cm Q f‖ := by
  classical
  obtain ⟨s,hs⟩ := P.expand
  obtain ⟨t,ht⟩ := Q.expand
  let U := s ∪ t
  have hP : ∀ F : α → ℝ, P.E F = ∑ a ∈ U, P.mass a * F a :=
    fun F => P.expand_on hs Finset.subset_union_left F
  have hQ : ∀ F : α → ℝ, Q.E F = ∑ a ∈ U, Q.mass a * F a :=
    fun F => Q.expand_on ht Finset.subset_union_right F
  have hg' : 0 < ‖(P.nativeLawOn U hP).complexMean (fun a => f a) -
      (Q.nativeLawOn U hQ).complexMean (fun a => f a)‖ := by
    rw [← cm_eq_native P U hP, ← cm_eq_native Q U hQ]
    exact hg
  obtain ⟨T,hT,he⟩ := (P.nativeLawOn U hP).exists_real_test_of_complex_gap
    (Q.nativeLawOn U hQ) hB (fun a ha => hp a ha) (fun a ha => hq a ha) hg'
  let T' (a : α) := if ha : a ∈ U then T ⟨a,ha⟩ else 0
  have hT' (a : U) : T' a = T a := by simp [T', a.property]
  have hP' : P.E T' = (P.nativeLawOn U hP).mean T := by
    rw [← P.nativeLawOn_mean U hP T']
    exact (P.nativeLawOn U hP).congr (fun a _ => hT' a)
  have hQ' : Q.E T' = (Q.nativeLawOn U hQ).mean T := by
    rw [← Q.nativeLawOn_mean U hQ T']
    exact (Q.nativeLawOn U hQ).congr (fun a _ => hT' a)
  refine ⟨T', fun a => ?_, ?_⟩
  · unfold T'
    split
    · exact hT _
    simp
  rw [hP',hQ',he,← cm_eq_native P U hP,← cm_eq_native Q U hQ]

end TruthMines.Results.RepeatChannel
