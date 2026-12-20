module

public import TruthMines.FourSquares.Pairs
public import TruthMines.FourSquares.Toggle

/-! Averaging over the orientations of the free pairs. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.FourSquares

def allowance (P X d x : ℕ) : ℝ :=
  3 * (d+1 : ℝ) * (#(directions X) : ℝ) ^ d +
    (if P ∣ pairOf x then 1 else 0) * (#(directions X) : ℝ) ^ (d+1)

theorem vertex_average {n x : ℕ} (d P : ℕ) (hx : x ∈ interval (2 * n)) :
    ∑ σ : Choices n, atVertex (2*n) (d+1) (signs P σ) x ≤
      ∑ _σ : Choices n, allowance P (2*n) d x := by
  by_cases hu : P ∣ pairOf x
  · apply sum_le_sum
    intro σ _
    rw [allowance, ite_eq_left hu, one_mul]
    exact (le_abs_self _).trans ((vertex_abs _ _ _ (signs_bound P σ)).trans
      (le_add_of_nonneg_left (by positivity)))
  let V (σ : Choices n) := atVertex (2*n) (d+1) (signs P σ) x
  let e := flip n (pairOf x)
  have he : ∑ σ, V σ = ∑ σ, V (e σ) :=
    Fintype.sum_equiv e V (fun σ ↦ V (e σ)) (by
      intro σ
      have hh : e (e σ) = σ := e.left_inv σ
      rw [hh])
  have hb : ∑ σ, (V σ + V (e σ)) ≤ ∑ _σ : Choices n,
      (allowance P (2*n) d x + allowance P (2*n) d x) := by
    refine sum_le_sum fun σ _ ↦ ?_
    have ht := cancel_pair (2*n) d x (signs_bound P σ) (signs_bound P (e σ))
      (signs_toggle P σ hx hu) (signs_after P σ)
    apply ht.trans
    unfold allowance
    rw [ite_eq_right hu]
    exact le_of_eq (by ring)
  rw [sum_add_distrib, ← he, sum_add_distrib] at hb
  change ∑ σ, V σ ≤ _
  linarith only [hb]

theorem cube_choice (n d P : ℕ) : ∃ σ : Choices n,
    cubes (2*n) (d+1) (signs P σ) ≤ ∑ x ∈ interval (2*n), allowance P (2*n) d x := by
  have hh : ∑ σ : Choices n, cubes (2*n) (d+1) (signs P σ) ≤
      ∑ _σ : Choices n, ∑ x ∈ interval (2*n), allowance P (2*n) d x := by
    unfold cubes
    rw [sum_comm, sum_comm (s := (univ : Finset (Choices n)))]
    exact sum_le_sum fun x hx ↦ vertex_average d P hx
  obtain ⟨σ,_,hs⟩ := exists_le_of_sum_le univ_nonempty hh
  exact ⟨σ,hs⟩

theorem sum_allowance {P Y X : ℕ} (d : ℕ) (hp : 0 < P) (hX : X = 2 * (P * Y)) :
    ∑ x ∈ interval X, allowance P X d x ≤
      (X : ℝ) * (3 * (d+1 : ℝ) * (#(directions X) : ℝ) ^ d) +
      (2 * Y : ℝ) * (#(directions X) : ℝ) ^ (d+1) := by
  unfold allowance
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, measure, ← sum_mul, sum_boole]
  have hh : #{x ∈ interval X | P ∣ pairOf x} ≤ 2 * Y := hX ▸ forced_count P hp
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by positivity))

end TruthMines.FourSquares
