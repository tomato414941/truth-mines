module

public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# First-jet cancellation of the polarized Maxwell stress

A finite-dimensional pointwise identity for closed alternating two-forms
and their derivatives. The two sources remain visible until their geometric
vanishing is proved from the actual differential Bianchi equations.
-/

@[expose] public noncomputable section
open scoped BigOperators
namespace TruthMines.Core.Geometry.Lorentzian.PolarizedMaxwell
variable {ι : Type*} [Fintype ι]
/-- Signed contraction with the derivative taken in the first alternating pair. -/
def flux (e : ι → ℝ) (F : ι → ι → ℝ) (H : ι → ι → ι → ℝ) (b : ι) : ℝ :=
  ∑ a, ∑ i, e a * e i * F a i * H a b i
def metricTerm (e : ι → ℝ) (F : ι → ι → ℝ) (H : ι → ι → ι → ℝ) (b : ι) : ℝ :=
  ∑ a, ∑ i, e a * e i * F a i * H b a i

/-- Coclosedness is not used in this elementary cancellation: it follows
from closure of the first alternating pair alone. -/
theorem twice_flux_eq (e : ι → ℝ) (F : ι → ι → ℝ) (H : ι → ι → ι → ℝ)
    (alt : ∀ a i, F a i = - F i a) (halt : ∀ t a i, H t a i = - H t i a)
    (closed : ∀ a b i, H a b i + H b i a + H i a b = 0) (b : ι) :
    2 * flux e F H b = metricTerm e F H b := by
  have sw : (∑ a, ∑ i, e a * e i * F a i * H i a b) = flux e F H b := by
    rw [Finset.sum_comm]
    unfold flux
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro i _
    rw [alt i a,halt a i b]
    ring
  have q : flux e F H b + (∑ a, ∑ i, e a * e i * F a i * H i a b) = metricTerm e F H b := by
    unfold flux metricTerm
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have t := closed a b i
    rw [halt b i a] at t
    rw [←mul_add,show H a b i + H i a b = H b a i by linarith only [t]]
  rw [sw] at q
  linarith only [q]

def source (e : ι → ℝ) (H : ι → ι → ι → ℝ) (i : ι) : ℝ := ∑ a, e a * H a a i
def sourceTerm (e : ι → ℝ) (F : ι → ι → ℝ) (H : ι → ι → ι → ℝ) (b : ι) : ℝ :=
  ∑ a, ∑ i, e a * e i * H a a i * F b i

theorem sourceTerm_eq (e : ι → ℝ) (F : ι → ι → ℝ) (H : ι → ι → ι → ℝ) (b : ι) :
    sourceTerm e F H b = ∑ i, e i * source e H i * F b i := by
  unfold sourceTerm source
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Formal first-jet divergence of the *polarized* Maxwell stress with
the differentiating index contracted. The derivative is in the first argument
of H,K. This formula is dimension independent; its geometric realization is separate. -/
def polarizationDivergence (e : ι → ℝ) (F G : ι → ι → ℝ) (H K : ι → ι → ι → ℝ) (b : ι) : ℝ :=
  sourceTerm e G H b + flux e F K b + sourceTerm e F K b + flux e G H b -
    (metricTerm e F K b + metricTerm e G H b) / 2

theorem sourceLaw (e : ι → ℝ) (F G : ι → ι → ℝ) (H K : ι → ι → ι → ℝ)
    (f : ∀ a i, F a i = -F i a) (g : ∀ a i, G a i = -G i a)
    (h : ∀ t a i, H t a i = -H t i a) (k : ∀ t a i, K t a i = -K t i a)
    (dh : ∀ a b i, H a b i + H b i a + H i a b = 0)
    (dk : ∀ a b i, K a b i + K b i a + K i a b = 0) (b : ι) :
    polarizationDivergence e F G H K b =
      (∑ i, e i * source e H i * G b i) + (∑ i, e i * source e K i * F b i) := by
  unfold polarizationDivergence
  rw [sourceTerm_eq,sourceTerm_eq]
  linarith only [twice_flux_eq e F K f k dk b,twice_flux_eq e G H g h dh b]
end TruthMines.Core.Geometry.Lorentzian.PolarizedMaxwell
