import TruthMines.SquarefreeBoxes.Incidences
import TruthMines.PolynomialPowerFree.Moment

/-!
# A first moment truncated at the side of the cube

We order the pairs of a point and a square modulus by the size of the
modulus. A moment just above one absorbs the cost of summing the ranks.
-/

open Real Finset MvPolynomial
open scoped Classical
noncomputable section
namespace SquarefreeBoxes

variable {α : Type} [Fintype α]

def Weighted (F : MvPolynomial α ℤ) (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ s : Finset ℕ, (∀ m ∈ s, Squarefree m) →
    ∑ m ∈ s, min (m : ℝ) (N : ℝ) * actual F N m ≤ C * (N : ℝ)^Fintype.card α * (N : ℝ)^ε

theorem weighted [Nonempty α] {F : MvPolynomial α ℤ}
    (hF : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)) {ε : ℝ} (he : 0 < ε) :
    Weighted F ε := by
  let d := (Fintype.card α : ℝ)
  let p := (d+ε) / (d+ε/2)
  have hd : 0 < d+ε/2 := by unfold d; positivity
  have hp : 1 < p := (one_lt_div hd).mpr (by linarith)
  obtain ⟨A,hA,h⟩ := pair_tail hF (half_pos he)
  have hs' := PolynomialPowerFree.series_pos hp
  refine ⟨A^p * PolynomialPowerFree.series p,by positivity,?_⟩
  intro N hN s hs
  have hn : (0 : ℝ) < N := by positivity
  have hm := PolynomialPowerFree.moment_of_distribution (trunc (α := α) N)
    (fun i => by unfold trunc; positivity) hp (by positivity : 0 ≤ A * (N : ℝ)^(d+ε/2))
    (s.sigma (hits F N)) (h N hN s hs)
  have hu : ∑ m ∈ s, min (m : ℝ) (N : ℝ) * actual F N m =
      ∑ i ∈ s.sigma (hits F N), trunc N i := by
    rw [sum_sigma]
    simp [actual,trunc,mul_comm]
  rw [hu]
  refine le_trans (sum_le_sum (fun i hi => self_le_rpow_of_one_le ?_ hp.le)) (hm.trans_eq ?_)
  · have hh := Nat.pos_of_ne_zero (hs _ (mem_sigma.mp hi).1).ne_zero
    exact le_min (by exact_mod_cast hh) (by exact_mod_cast hN)
  · have heq : (d+ε/2)*p = d+ε := mul_div_cancel₀ _ hd.ne'
    rw [mul_rpow hA.le (by positivity), ← rpow_mul hn.le, heq, rpow_add hn, show d =
      (Fintype.card α : ℝ) from rfl, rpow_natCast]
    ring

end SquarefreeBoxes
