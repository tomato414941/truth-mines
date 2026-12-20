module

public import TruthMines.FourSquares.Many
public import TruthMines.FourSquares.Dyadic

/-! Stopping the dyadic scaling at the natural counting scale. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.FourSquares

theorem stop {Y R K : ℕ} (hy : 0 < Y) (hr : (2 * 2 ^ K) ^ 2 * Y ^ 2 ≤ R) :
    ∃ k : ℕ, K ≤ k ∧ (2 * 2 ^ k * Y) ^ 2 ≤ R ∧ R < 4 * (2 * 2 ^ k * Y) ^ 2 := by
  let A (k : ℕ) := (2 * 2 ^ k * Y) ^ 2
  have ha (k : ℕ) : 2 ^ k ≤ A k := by
    exact (show 2 ^ k ≤ 2 * 2 ^ k * Y from
      le_trans (by omega : 2 ^ k ≤ 2 * 2 ^ k) (Nat.le_mul_of_pos_right _ hy)).trans
        (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have he : ∃ k : ℕ, R < 4 * A k := by
    exact ⟨R, (Nat.lt_two_pow_self.trans_le (ha R)).trans_le (by omega)⟩
  have hs (k : ℕ) : A (k + 1) = 4 * A k := by
    unfold A
    ring
  have hK : A K ≤ R := by rwa [show A K = (2 * 2 ^ K) ^ 2 * Y ^ 2 from mul_pow _ _ _]
  have hmono : Monotone A := by
    intro i j h
    unfold A
    gcongr
  have hge : K ≤ Nat.find he := by
    by_contra! h
    have hu := (hmono (show Nat.find he + 1 ≤ K from h)).trans hK
    rw [hs] at hu
    exact (Nat.not_lt_of_ge hu) (Nat.find_spec he)
  refine ⟨Nat.find he, hge, ?_, Nat.find_spec he⟩
  change A (Nat.find he) ≤ R
  generalize eq : Nat.find he = k
  cases k with
  | zero => exact (hmono (Nat.zero_le _)).trans hK
  | succ k =>
    rw [hs]
    exact le_of_not_gt (Nat.find_min he (show k < Nat.find he by omega))

/-- The factor 2P divides every coordinate of every representation. -/
theorem level (K : ℕ) :
    ∃ P Y M : ℕ, K < P ∧ 0 < Y ∧ confined (2 * P) M ∧
      (2 * (P * Y)) ^ 2 ≤ 4 * M ∧ M ≤ (2 * (P * Y)) ^ 2 ∧
      (2 * (P * Y)) ^ 2 ≤ reps (interval (2 * (P * Y))) M ∧
      reps (interval (2 * (P * Y))) M < 4 * (2 * (P * Y)) ^ 2 := by
  obtain ⟨Y,N,hy,hn,h₁,h₂,hr⟩ := many ((2 * 2 ^ K) ^ 2)
  obtain ⟨k,hk,h₃,h₄⟩ := stop hy hr
  obtain ⟨hcount,hc⟩ := dyadic Y hn (k+1)
  rw [pow_succ'] at hcount hc
  refine ⟨2 ^ k,Y,(2 * 2 ^ k) ^ 2 * N,Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by decide) hk),hy,hc,?_⟩
  rw [← mul_assoc, hcount]
  refine ⟨?_,?_,h₃,h₄⟩
  · rw [mul_pow, mul_left_comm 4]
    exact Nat.mul_le_mul_left _ h₁
  · rw [mul_pow _ Y]
    exact Nat.mul_le_mul_left _ h₂

end TruthMines.FourSquares
