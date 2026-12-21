module

public import TruthMines.MixedCut.Linear

/-!
# Approximating simultaneous tests by products of ternary zero tests
-/

@[expose] public section

noncomputable section

namespace TruthMines.MixedCut

open Finset

open MvPolynomial

variable {n k d : ℕ}

@[simp] theorem card_point (n : ℕ) : Fintype.card (Point n) = 2^n := by
  simp [Point]

def vals {p : ℕ} (Q : Fin k → Poly n p) (x : Point n) : Fin k → ZMod p :=
  fun i => value (Q i) x

theorem vals_zero {p : ℕ} (Q : Fin k → Poly n p) (x : Point n) :
    vals Q x = 0 ↔ ∀ i, value (Q i) x = 0 := Iff.intro (fun e i => congrFun e i) fun h => funext h

theorem ternary_indicator : ∀ v : ZMod 3, v ≠ 0 → 1 + (-1) * v^2 = 0 := by
  decide

/-- There are no misses on a simultaneous zero. Each additional row
reduces the possible false positives by a factor of at least three. -/
theorem shrink {Q : Fin k → Poly n 3} (hQ : ∀ i, (Q i).totalDegree ≤ d) (t : ℕ) :
    ∃ P : Poly n 3, P.totalDegree ≤ 2*t*d ∧
      (∀ x, vals Q x = 0 → value P x = 1) ∧
      (univ.filter fun x => vals Q x ≠ 0 ∧ value P x ≠ 0).card * 3^t ≤ 2^n := by
  induction t with
  | zero =>
    refine ⟨1, by simp, by simp [value], ?_⟩
    rw [pow_zero, mul_one, ← card_point, ← card_univ]
    exact card_filter_le _ _
  | succ t ih =>
    obtain ⟨P, hp, hz, hE⟩ := ih
    let S := univ.filter fun x => vals Q x ≠ 0 ∧ value P x ≠ 0
    obtain ⟨a, ha⟩ := good_row (vals Q) S fun _ hx => (mem_filter.mp hx).2.1
    let R := linPoly a Q
    let B : Poly n 3 := 1 + C (-1) * R^2
    have hB : B.totalDegree ≤ 2*d := by
      apply (totalDegree_add _ _).trans
      apply max_le (by simp)
      apply (totalDegree_mul _ _).trans
      rw [totalDegree_C, zero_add]
      exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (linPoly_degree a hQ))
    have heval : ∀ x, value (P * B) x =
        value P x * (1 + (-1) * (comb a (vals Q x))^2) := by
      intro x
      have he : value R x = comb a (vals Q x) := linPoly_value _ _ _
      rw [← he]
      simp [B, value]
    refine ⟨P * B, (totalDegree_mul _ _).trans ((Nat.add_le_add hp hB).trans
      (by ring_nf; exact le_rfl)), ?_, ?_⟩
    · intro x hx
      rw [heval, hx, hz x hx]
      simp [comb]
    · have hsub : (univ.filter fun x => vals Q x ≠ 0 ∧ value (P * B) x ≠ 0) ⊆
          S.filter fun x => comb a (vals Q x) = 0 := by
        intro x hx
        obtain ⟨hx', h⟩ := (mem_filter.mp hx).2
        rw [heval] at h
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx', left_ne_zero_of_mul h⟩, ?_⟩
        exact by_contra fun hc => (right_ne_zero_of_mul h) (ternary_indicator _ hc)
      rw [pow_succ', ← mul_assoc]
      exact (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right 3
        (card_le_card hsub)).trans ha)).trans hE

/-- Choose either field element at the gate by affine interpolation. -/
theorem gate_approx {Q : Fin k → Poly n 3} (hQ : ∀ i, (Q i).totalDegree ≤ d)
    (a b : ZMod 3) (t : ℕ) :
    ∃ P : Poly n 3, P.totalDegree ≤ 2*t*d ∧
      (univ.filter fun x => value P x ≠ if vals Q x = 0 then a else b).card * 3^t ≤ 2^n := by
  obtain ⟨P, hp, hz, hE⟩ := shrink hQ t
  refine ⟨C b + C (a-b) * P, (totalDegree_add _ _).trans
    (max_le (by simp) ((totalDegree_mul _ _).trans (by simpa only [totalDegree_C, zero_add] using hp))), ?_⟩
  apply le_trans _ hE
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro x hx
  have h := (mem_filter.mp hx).2
  have he : value (C b + C (a-b) * P) x = b + (a-b) * value P x := by
    simp [value]
  rw [he] at h
  by_cases h0 : vals Q x = 0
  · simp only [h0, ↓reduceIte, hz x h0] at h
    exact (h (by ring)).elim
  · refine mem_filter.mpr ⟨mem_univ _, h0, fun hx0 => h ?_⟩
    simp [hx0, h0]


end TruthMines.MixedCut
