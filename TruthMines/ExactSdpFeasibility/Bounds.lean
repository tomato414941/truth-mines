module

public import TruthMines.ExactSdpFeasibility.Duality
public import TruthMines.ExactSdpFeasibility.Witnesses
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Doubly-Exponential Lower and Upper Bounds on Every Feasible Solution

For every parameter `d : ℕ` (tower height `r = d + 2 ≥ 2`) and every real feasible point
`x ∈ F(compactKhachiyanSDP d)`:

1. **Doubly-exponential lower bound**: there exists a coordinate `i` (namely `w`, and likewise
   `x_0`) with `2^(2^(d + 1)) ≤ x i`, and `2^(2^(d + 1)) ≤ trace (eval x)`.
2. **Doubly-exponential coordinatewise upper bound**: for **every** coordinate `i : Fin (numVars d)`,
   `|x i| ≤ 2^(10 * 2^(d + 2)) ≤ 2^(2^(d + 6))`.
3. **Compactness**: `feasibleSet (compactKhachiyanSDP d).toRealSDP` is nonempty and compact in `ℝ^m`.
4. **Rational bit-size lower bound**: every rational feasible vector `q ∈ ℚ^m` satisfies
   `2^(d + 1) + 3 * numVars d + 1 ≤ vecBitSize q`.
-/

@[expose] public section

namespace TruthMines.ExactSdpFeasibility

open Matrix

/-- Principal `2×2` minor inequality `(S u v)^2 ≤ S u u * S v v` for any real positive semidefinite
matrix `S`, proved directly by pulling back to `Matrix Bool Bool ℝ`. -/
lemma posSemidef_entry_sq_le_diag_mul {α : Type*} [Fintype α]
    {S : Matrix α α ℝ} (hS : S.PosSemidef) (u v : α) :
    (S u v) ^ 2 ≤ S u u * S v v := by
  have hsymm : S.IsSymm := by simpa [isHermitian_iff_isSymm] using hS.isHermitian
  let f : Bool → α := fun b => if b then u else v
  have hS2 : (S.submatrix f f).PosSemidef := hS.submatrix f
  have hquad : ∀ t : ℝ, 0 ≤ S u u * t ^ 2 + 2 * S u v * t + S v v := by
    intro t
    let y : Bool → ℝ := fun b => if b then t else 1
    have hnn := hS2.dotProduct_mulVec_nonneg y
    have hexp :
        star y ⬝ᵥ ((S.submatrix f f) *ᵥ y) =
          S u u * t ^ 2 + 2 * S u v * t + S v v := by
      simp only [dotProduct, mulVec, Fintype.sum_bool, submatrix_apply, Pi.star_apply,
        star_trivial, f, y, ↓reduceIte, Bool.false_eq_true]
      rw [hsymm.apply u v]
      ring
    rwa [hexp] at hnn
  by_cases hu0 : S u u = 0
  · have hsuv : S u v = 0 := by
      by_contra hne
      have hbad := hquad (-(S v v + 1) / (2 * S u v))
      rw [hu0] at hbad
      have hsimp : 0 * (-(S v v + 1) / (2 * S u v)) ^ 2 +
          2 * S u v * (-(S v v + 1) / (2 * S u v)) + S v v = -1 := by
        field_simp [hne]
        ring
      linarith
    simp [hsuv, hu0]
  · have hu_pos : 0 < S u u := lt_of_le_of_ne hS.diag_nonneg (Ne.symm hu0)
    have hnn := hquad (-S u v / S u u)
    have hmul : 0 ≤ S u u * (S u u * (-S u v / S u u) ^ 2 + 2 * S u v * (-S u v / S u u) + S v v) :=
      mul_nonneg hu_pos.le hnn
    have hsimp :
        S u u * (S u u * (-S u v / S u u) ^ 2 + 2 * S u v * (-S u v / S u u) + S v v) =
          S u u * S v v - (S u v) ^ 2 := by
      field_simp [hu0]
      ring
    linarith

private lemma rawSlack_posSemidef_of_feasible {d : ℕ} {x : Fin (numVars d) → ℝ}
    (hx : (compactKhachiyanSDP d).toRealSDP.Feasible x) :
    ((rawB d).map (Int.cast : ℤ → ℝ) + rawHom d (x ∘ varEquiv d)).PosSemidef := by
  rw [← eval_compactKhachiyanSDP_submatrix]
  exact hx.submatrix (rowEquiv d)

private lemma x_lower_tower {d : ℕ} {z : VarIdx d → ℝ}
    (hM : ((rawB d).map (Int.cast : ℤ → ℝ) + rawHom d z).PosSemidef) :
    ∀ k : ℕ, (hk : k ≤ d + 1) → (2 : ℝ) ^ (2 ^ k) ≤ z (vX ⟨d + 1 - k, by omega⟩)
  | 0, _ => by
      have h1 : 0 ≤ ((rawB d).map (Int.cast : ℤ → ℝ) + rawHom d z) rB1 rB1 := hM.diag_nonneg
      have heq : ((rawB d).map (Int.cast : ℤ → ℝ) + rawHom d z) rB1 rB1 =
          -2 + z (vX (Fin.last (d + 1))) := by
        simp [rawB, rawHom, rB1]
      rw [heq] at h1
      have hidx : (⟨d + 1 - 0, by omega⟩ : Fin (d + 2)) = Fin.last (d + 1) := rfl
      rw [hidx]
      norm_num at *
      linarith
  | k + 1, hk => by
      have ih := x_lower_tower hM k (by omega)
      let j : Fin (d + 1) := ⟨d - k, by omega⟩
      have hminor := posSemidef_entry_sq_le_diag_mul hM (rB2 j false) (rB2 j true)
      have hff : ((rawB d).map (Int.cast : ℤ → ℝ) + rawHom d z) (rB2 j false) (rB2 j false) =
          z (vX j.castSucc) := by simp [rawB, rawHom, rB2]
      have hft : ((rawB d).map (Int.cast : ℤ → ℝ) + rawHom d z) (rB2 j false) (rB2 j true) =
          z (vX j.succ) := by simp [rawB, rawHom, rB2]
      have htt : ((rawB d).map (Int.cast : ℤ → ℝ) + rawHom d z) (rB2 j true) (rB2 j true) = 1 := by
        simp [rawB, rawHom, rB2]
      rw [hff, hft, htt, mul_one] at hminor
      have hsucc : j.succ = ⟨d + 1 - k, by omega⟩ := by
        ext; dsimp [j]; omega
      have hcast : j.castSucc = ⟨d + 1 - (k + 1), by omega⟩ := by
        ext; dsimp [j]; omega
      rw [hsucc] at hminor
      rw [hcast] at hminor
      have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (2 ^ k) := by positivity
      have hsq : ((2 : ℝ) ^ (2 ^ k)) ^ 2 ≤ (z (vX ⟨d + 1 - k, by omega⟩)) ^ 2 :=
        pow_le_pow_left₀ hpow_nn ih 2
      have hpow2 : ((2 : ℝ) ^ (2 ^ k)) ^ 2 = (2 : ℝ) ^ (2 ^ (k + 1)) := by
        rw [← pow_mul, ← pow_succ]
      linarith

private lemma x_le_x0 {d : ℕ} {z : VarIdx d → ℝ}
    (hM : ((rawB d).map (Int.cast : ℤ → ℝ) + rawHom d z).PosSemidef) :
    ∀ t : ℕ, (ht : t ≤ d + 1) → 2 ≤ z (vX ⟨t, by omega⟩) ∧ z (vX ⟨t, by omega⟩) ≤ z (vX 0) := by
  have hge2 : ∀ j : Fin (d + 2), 2 ≤ z (vX j) := by
    intro j
    have hlow := x_lower_tower hM (d + 1 - j.1) (by omega)
    have hidx : (⟨d + 1 - (d + 1 - j.1), by omega⟩ : Fin (d + 2)) = j := by
      ext; simp; omega
    rw [hidx] at hlow
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (d + 1 - j.1)) := by
      have h1 : 1 ≤ 2 ^ (d + 1 - j.1) := Nat.one_le_two_pow
      calc
        (2 : ℝ) = (2 : ℝ) ^ 1 := by ring
        _ ≤ (2 : ℝ) ^ (2 ^ (d + 1 - j.1)) :=
            pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h1
    exact h2.trans hlow
  intro t
  induction t with
  | zero =>
      intro _
      exact ⟨hge2 0, le_rfl⟩
  | succ t ih =>
      intro ht
      obtain ⟨_, hle0⟩ := ih (by omega)
      let j : Fin (d + 1) := ⟨t, by omega⟩
      have hminor := posSemidef_entry_sq_le_diag_mul hM (rB2 j false) (rB2 j true)
      have hff : ((rawB d).map (Int.cast : ℤ → ℝ) + rawHom d z) (rB2 j false) (rB2 j false) =
          z (vX j.castSucc) := by simp [rawB, rawHom, rB2]
      have hft : ((rawB d).map (Int.cast : ℤ → ℝ) + rawHom d z) (rB2 j false) (rB2 j true) =
          z (vX j.succ) := by simp [rawB, rawHom, rB2]
      have htt : ((rawB d).map (Int.cast : ℤ → ℝ) + rawHom d z) (rB2 j true) (rB2 j true) = 1 := by
        simp [rawB, rawHom, rB2]
      rw [hff, hft, htt, mul_one] at hminor
      have h2_succ : 2 ≤ z (vX j.succ) := hge2 j.succ
      have hlin_sq : z (vX j.succ) ≤ (z (vX j.succ)) ^ 2 := by nlinarith
      have hstep : z (vX ⟨t + 1, by omega⟩) ≤ z (vX ⟨t, by omega⟩) := by
        simpa [j] using hlin_sq.trans hminor
      exact ⟨hge2 ⟨t + 1, by omega⟩, hstep.trans hle0⟩

/-- Recursive power bound `(2 * q_k)^(2^(k+1)) ≤ 2^(5 * 2^(k+1) - 4) * w^(2^(k+1) - 1)`. -/
private lemma q_upper_tower {d : ℕ} {z : VarIdx d → ℝ}
    (hM : ((rawB d).map (Int.cast : ℤ → ℝ) + rawHom d z).PosSemidef)
    (hw_ge1 : 1 ≤ z vW)
    (hp0_le : z vP0 ≤ 2)
    (hq_nn : ∀ l : Fin (d + 3), 0 ≤ z (vQ l))
    (hs_nn : ∀ l : Fin (d + 3), 0 ≤ z (vS l))
    (hs_le : ∀ l : Fin (d + 3), z (vS l) ≤ 8 * z vW) :
    ∀ k : ℕ, (hk : k ≤ d + 2) →
      (2 * z (vQ ⟨k, by omega⟩)) ^ (2 ^ (k + 1)) ≤
        (2 : ℝ) ^ (5 * 2 ^ (k + 1) - 4) * (z vW) ^ (2 ^ (k + 1) - 1)
  | 0, _ => by
      have hminor := posSemidef_entry_sq_le_diag_mul hM (rB4 0 false) (rB4 0 true)
      have hff : ((rawB d).map (Int.cast : ℤ → ℝ) + rawHom d z) (rB4 0 false) (rB4 0 false) =
          z vP0 := by simp [rawB, rawHom, rB4, leadP_zero]
      have hft : ((rawB d).map (Int.cast : ℤ → ℝ) + rawHom d z) (rB4 0 false) (rB4 0 true) =
          z (vQ 0) := by simp [rawB, rawHom, rB4]
      have htt : ((rawB d).map (Int.cast : ℤ → ℝ) + rawHom d z) (rB4 0 true) (rB4 0 true) =
          z (vS 0) := by simp [rawB, rawHom, rB4]
      rw [hff, hft, htt] at hminor
      have hs0 := hs_le 0
      have hs0_nn := hs_nn 0
      have hq0_sq : (2 * z (vQ 0)) ^ 2 ≤ 64 * z vW := by nlinarith
      have hgoal_eq : (2 : ℝ) ^ (5 * 2 ^ (0 + 1) - 4) * (z vW) ^ (2 ^ (0 + 1) - 1) = 64 * z vW := by
        norm_num
      rw [hgoal_eq]
      exact hq0_sq
  | k + 1, hk => by
      have ih := q_upper_tower hM hw_ge1 hp0_le hq_nn hs_nn hs_le k (by omega)
      let l' : Fin (d + 2) := ⟨k, by omega⟩
      have hminor := posSemidef_entry_sq_le_diag_mul hM (rB4 l'.succ false) (rB4 l'.succ true)
      have hff : ((rawB d).map (Int.cast : ℤ → ℝ) + rawHom d z)
          (rB4 l'.succ false) (rB4 l'.succ false) = 2 * z (vQ l'.castSucc) := by
        simp [rawB, rawHom, rB4, leadP_succ]
      have hft : ((rawB d).map (Int.cast : ℤ → ℝ) + rawHom d z)
          (rB4 l'.succ false) (rB4 l'.succ true) = z (vQ l'.succ) := by
        simp [rawB, rawHom, rB4]
      have htt : ((rawB d).map (Int.cast : ℤ → ℝ) + rawHom d z)
          (rB4 l'.succ true) (rB4 l'.succ true) = z (vS l'.succ) := by
        simp [rawB, rawHom, rB4]
      rw [hff, hft, htt] at hminor
      have hqk_nn : 0 ≤ z (vQ l'.castSucc) := hq_nn l'.castSucc
      have hsk1 : z (vS l'.succ) ≤ 8 * z vW := hs_le l'.succ
      have hstep_sq :
          (2 * z (vQ ⟨k + 1, by omega⟩)) ^ 2 ≤
            (2 : ℝ) ^ 5 * z vW * (2 * z (vQ ⟨k, by omega⟩)) := by
        have h1 : (2 * z (vQ l'.succ)) ^ 2 ≤ 4 * (2 * z (vQ l'.castSucc)) * (8 * z vW) := by
          nlinarith
        have h2 : 4 * (2 * z (vQ l'.castSucc)) * (8 * z vW) =
            (2 : ℝ) ^ 5 * z vW * (2 * z (vQ l'.castSucc)) := by ring
        simpa [l'] using h1.trans_eq h2
      have hlhs_nn : 0 ≤ (2 * z (vQ ⟨k + 1, by omega⟩)) ^ 2 := sq_nonneg _
      have hpow_le :
          ((2 * z (vQ ⟨k + 1, by omega⟩)) ^ 2) ^ (2 ^ (k + 1)) ≤
            ((2 : ℝ) ^ 5 * z vW * (2 * z (vQ ⟨k, by omega⟩))) ^ (2 ^ (k + 1)) :=
        pow_le_pow_left₀ hlhs_nn hstep_sq (2 ^ (k + 1))
      have hlhs_eq :
          ((2 * z (vQ ⟨k + 1, by omega⟩)) ^ 2) ^ (2 ^ (k + 1)) =
            (2 * z (vQ ⟨k + 1, by omega⟩)) ^ (2 ^ (k + 2)) := by
        rw [← pow_mul]
        congr 1
        ring
      have hrhs_split :
          ((2 : ℝ) ^ 5 * z vW * (2 * z (vQ ⟨k, by omega⟩))) ^ (2 ^ (k + 1)) =
            ((2 : ℝ) ^ (5 * 2 ^ (k + 1)) * (z vW) ^ (2 ^ (k + 1))) *
              (2 * z (vQ ⟨k, by omega⟩)) ^ (2 ^ (k + 1)) := by
        rw [mul_pow, mul_pow, ← pow_mul]
      rw [hlhs_eq, hrhs_split] at hpow_le
      have hfac_nn : 0 ≤ (2 : ℝ) ^ (5 * 2 ^ (k + 1)) * (z vW) ^ (2 ^ (k + 1)) := by
        have hw_nn : 0 ≤ z vW := by linarith
        positivity
      have hcomb :=
        hpow_le.trans (mul_le_mul_of_nonneg_left ih hfac_nn)
      have hrhs_eq :
          (2 : ℝ) ^ (5 * 2 ^ (k + 1)) * (z vW) ^ (2 ^ (k + 1)) *
              ((2 : ℝ) ^ (5 * 2 ^ (k + 1) - 4) * (z vW) ^ (2 ^ (k + 1) - 1)) =
            (2 : ℝ) ^ (5 * 2 ^ (k + 2) - 4) * (z vW) ^ (2 ^ (k + 2) - 1) := by
        have h2k : 2 ≤ 2 ^ (k + 1) := by
          calc
            2 = 2 ^ 1 := by ring
            _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have hmul :
            ((2 : ℝ) ^ (5 * 2 ^ (k + 1)) * (2 : ℝ) ^ (5 * 2 ^ (k + 1) - 4)) *
                ((z vW) ^ (2 ^ (k + 1)) * (z vW) ^ (2 ^ (k + 1) - 1)) =
              (2 : ℝ) ^ (5 * 2 ^ (k + 2) - 4) * (z vW) ^ (2 ^ (k + 2) - 1) := by
          rw [← pow_add, ← pow_add]
          have he1 : 5 * 2 ^ (k + 1) + (5 * 2 ^ (k + 1) - 4) = 5 * 2 ^ (k + 2) - 4 := by
            have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
            omega
          have he2 : 2 ^ (k + 1) + (2 ^ (k + 1) - 1) = 2 ^ (k + 2) - 1 := by
            have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
            omega
          rw [he1, he2]
        calc
          (2 : ℝ) ^ (5 * 2 ^ (k + 1)) * (z vW) ^ (2 ^ (k + 1)) *
              ((2 : ℝ) ^ (5 * 2 ^ (k + 1) - 4) * (z vW) ^ (2 ^ (k + 1) - 1)) =
            ((2 : ℝ) ^ (5 * 2 ^ (k + 1)) * (2 : ℝ) ^ (5 * 2 ^ (k + 1) - 4)) *
              ((z vW) ^ (2 ^ (k + 1)) * (z vW) ^ (2 ^ (k + 1) - 1)) := by ring
          _ = (2 : ℝ) ^ (5 * 2 ^ (k + 2) - 4) * (z vW) ^ (2 ^ (k + 2) - 1) := hmul
      exact hcomb.trans_eq hrhs_eq

/-- Every real feasible solution `x` of `compactKhachiyanSDP d` has coordinate `(varEquiv d) vW`
at least `2^(2^(d + 1))`, coordinate `(varEquiv d) (vX 0)` at least `2^(2^(d + 1))`, and
slack trace `trace (eval x) ≥ 2^(2^(d + 1))`. -/
theorem compactKhachiyanSDP_lower_bounds (d : ℕ) {x : Fin (numVars d) → ℝ}
    (hx : (compactKhachiyanSDP d).toRealSDP.Feasible x) :
    (2 : ℝ) ^ (2 ^ (d + 1)) ≤ x (varEquiv d (vX 0)) ∧
      (2 : ℝ) ^ (2 ^ (d + 1)) ≤ x (varEquiv d vW) ∧
      (2 : ℝ) ^ (2 ^ (d + 1)) ≤ ((compactKhachiyanSDP d).toRealSDP.eval x).trace := by
  have hM := rawSlack_posSemidef_of_feasible hx
  set z : VarIdx d → ℝ := x ∘ varEquiv d
  have hx0 : (2 : ℝ) ^ (2 ^ (d + 1)) ≤ z (vX 0) := by
    have h0 := x_lower_tower hM (d + 1) le_rfl
    have hidx : (⟨d + 1 - (d + 1), by omega⟩ : Fin (d + 2)) = 0 := by ext; simp
    rwa [hidx] at h0
  have h5_3 : 0 ≤ ((rawB d).map (Int.cast : ℤ → ℝ) + rawHom d z) (rB5 3) (rB5 3) :=
    hM.diag_nonneg
  have h5_3_eq :
      ((rawB d).map (Int.cast : ℤ → ℝ) + rawHom d z) (rB5 3) (rB5 3) = z vW - z (vX 0) := by
    simp [rawB, rawHom, rB5]
  have hw : (2 : ℝ) ^ (2 ^ (d + 1)) ≤ z vW := by linarith
  have htr : (2 : ℝ) ^ (2 ^ (d + 1)) ≤ ((compactKhachiyanSDP d).toRealSDP.eval x).trace := by
    let a0 : Fin (matDim d) := rowEquiv d (rB2 0 false)
    have hsingle :
        (compactKhachiyanSDP d).toRealSDP.eval x a0 a0 ≤
          ((compactKhachiyanSDP d).toRealSDP.eval x).trace := by
      simp only [trace, diag_apply]
      exact Finset.single_le_sum (fun a _ => hx.diag_nonneg (i := a)) (Finset.mem_univ a0)
    have ha0 :
        (compactKhachiyanSDP d).toRealSDP.eval x a0 a0 = z (vX 0) := by
      have hsub := congrFun₂ (eval_compactKhachiyanSDP_submatrix d x) (rB2 0 false) (rB2 0 false)
      simpa [a0, rawB, rawHom, rB2, z] using hsub
    linarith
  exact ⟨hx0, hw, htr⟩

/-- Every real feasible solution `x` of `compactKhachiyanSDP d` is coordinatewise bounded by
`2^(10 * 2^(d + 2))` (and hence by `2^(2^(d + 6))`). -/
theorem compactKhachiyanSDP_upper_bounds (d : ℕ) {x : Fin (numVars d) → ℝ}
    (hx : (compactKhachiyanSDP d).toRealSDP.Feasible x) (i : Fin (numVars d)) :
    |x i| ≤ (2 : ℝ) ^ (10 * 2 ^ (d + 2)) := by
  have hM := rawSlack_posSemidef_of_feasible hx
  set z : VarIdx d → ℝ := x ∘ varEquiv d
  have hx0_low : (2 : ℝ) ^ (2 ^ (d + 1)) ≤ z (vX 0) :=
    (compactKhachiyanSDP_lower_bounds d hx).1
  have hw_low : (2 : ℝ) ^ (2 ^ (d + 1)) ≤ z vW :=
    (compactKhachiyanSDP_lower_bounds d hx).2.1
  have hw_ge4 : (4 : ℝ) ≤ z vW := by
    have h2 : 2 ≤ 2 ^ (d + 1) := by
      calc
        2 = 2 ^ 1 := by ring
        _ ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (d + 1)) := by
      calc
        (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (2 ^ (d + 1)) := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h2
    exact h4.trans hw_low
  have hw_ge1 : (1 : ℝ) ≤ z vW := by linarith
  -- p_0 bounds: 1/2 ≤ p_0 ≤ 2
  have hp0_low : (1 / 2 : ℝ) ≤ z vP0 := by
    have h := hM.diag_nonneg (i := rB3 false)
    have heq : ((rawB d).map (Int.cast : ℤ → ℝ) + rawHom d z) (rB3 false) (rB3 false) =
        -1 + 2 * z vP0 := by simp [rawB, rawHom, rB3]
    linarith
  have hp0_up : z vP0 ≤ 2 := by
    have h := hM.diag_nonneg (i := rB3 true)
    have heq : ((rawB d).map (Int.cast : ℤ → ℝ) + rawHom d z) (rB3 true) (rB3 true) =
        2 - z vP0 := by simp [rawB, rawHom, rB3]; ring
    linarith
  -- s_l ≥ 0 and q_l ≥ 0
  have hs_nn : ∀ l : Fin (d + 3), 0 ≤ z (vS l) := by
    intro l
    have h := hM.diag_nonneg (i := rB4 l true)
    have heq : ((rawB d).map (Int.cast : ℤ → ℝ) + rawHom d z) (rB4 l true) (rB4 l true) =
        z (vS l) := by simp [rawB, rawHom, rB4]
    linarith
  have hw_le_2qr : z vW ≤ 2 * z (vQ (Fin.last (d + 2))) := by
    have h := hM.diag_nonneg (i := rB5 0)
    have heq : ((rawB d).map (Int.cast : ℤ → ℝ) + rawHom d z) (rB5 0) (rB5 0) =
        2 * z (vQ (Fin.last (d + 2))) - z vW := by simp [rawB, rawHom, rB5]
    linarith
  have hq_nn : ∀ l : Fin (d + 3), 0 ≤ z (vQ l) := by
    intro l
    by_cases hlast : l = Fin.last (d + 2)
    · subst hlast; linarith
    · have hlt : l.1 < d + 2 := lt_of_le_of_ne (Nat.le_of_lt_succ l.2) (by
        intro h; apply hlast; ext; exact h)
      let l' : Fin (d + 2) := ⟨l.1, hlt⟩
      have h := hM.diag_nonneg (i := rB4 l'.succ false)
      have heq : ((rawB d).map (Int.cast : ℤ → ℝ) + rawHom d z)
          (rB4 l'.succ false) (rB4 l'.succ false) = 2 * z (vQ l'.castSucc) := by
        simp [rawB, rawHom, rB4, leadP_succ]
      have hcast : l'.castSucc = l := by ext; rfl
      rw [heq, hcast] at h
      linarith
  -- wt and ∑ s_l bounds
  have hwt_up : z vWt ≤ 2 * z vW := by
    have h := hM.diag_nonneg (i := rB5 1)
    have heq : ((rawB d).map (Int.cast : ℤ → ℝ) + rawHom d z) (rB5 1) (rB5 1) =
        2 * z vW - z vWt := by simp [rawB, rawHom, rB5]
    linarith
  have hsum_s : (∑ l : Fin (d + 3), z (vS l)) ≤ 1 + 2 * z vWt := by
    have h := hM.diag_nonneg (i := rB5 2)
    have heq : ((rawB d).map (Int.cast : ℤ → ℝ) + rawHom d z) (rB5 2) (rB5 2) =
        1 + (2 * z vWt - ∑ l : Fin (d + 3), z (vS l)) := by simp [rawB, rawHom, rB5]
    linarith
  have hsum_s_nn : 0 ≤ ∑ l : Fin (d + 3), z (vS l) := Finset.sum_nonneg fun l _ => hs_nn l
  have hwt_low : -(1 / 2 : ℝ) ≤ z vWt := by linarith
  have hs_le5 : ∀ l : Fin (d + 3), z (vS l) ≤ 5 * z vW := by
    intro l
    have hsingle : z (vS l) ≤ ∑ l' : Fin (d + 3), z (vS l') :=
      Finset.single_le_sum (fun l' _ => hs_nn l') (Finset.mem_univ l)
    linarith
  have hs_le8 : ∀ l : Fin (d + 3), z (vS l) ≤ 8 * z vW := fun l => by
    have := hs_le5 l; linarith
  -- Apply q_upper_tower at k = d + 2 to cap w!
  have hqt := q_upper_tower hM hw_ge1 hp0_up hq_nn hs_nn hs_le8
  have htop := hqt (d + 2) le_rfl
  have hlast_eq : (⟨d + 2, by omega⟩ : Fin (d + 3)) = Fin.last (d + 2) := rfl
  rw [hlast_eq] at htop
  let E : ℕ := 2 ^ (d + 3)
  have hE_pos : 1 ≤ E := Nat.one_le_two_pow
  have hw_pow : (z vW) ^ E ≤ (2 * z (vQ (Fin.last (d + 2)))) ^ E :=
    pow_le_pow_left₀ (by linarith) hw_le_2qr E
  have hw_ineq :
      (z vW) * (z vW) ^ (E - 1) ≤ (2 : ℝ) ^ (5 * E - 4) * (z vW) ^ (E - 1) := by
    have hsplit : (z vW) ^ E = (z vW) * (z vW) ^ (E - 1) := by
      conv_lhs => rw [show E = (E - 1) + 1 by omega, pow_succ']
    rw [← hsplit]
    exact hw_pow.trans htop
  have hw_pow_pos : 0 < (z vW) ^ (E - 1) := pow_pos (by linarith) _
  have hw_cap : z vW ≤ (2 : ℝ) ^ (5 * E - 4) :=
    le_of_mul_le_mul_right hw_ineq hw_pow_pos
  have h16w_cap : 16 * z vW ≤ (2 : ℝ) ^ (10 * 2 ^ (d + 2)) := by
    have h16 : (16 : ℝ) * (2 : ℝ) ^ (5 * E - 4) = (2 : ℝ) ^ (10 * 2 ^ (d + 2)) := by
      have h16_pow : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      rw [h16_pow, ← pow_add]
      congr 1
      have hE2 : E = 2 * 2 ^ (d + 2) := by
        dsimp [E]; ring
      have hE_ge : 2 ≤ E := by
        dsimp [E]
        calc
          2 = 2 ^ 1 := by ring
          _ ≤ 2 ^ (d + 3) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    calc
      16 * z vW ≤ 16 * (2 : ℝ) ^ (5 * E - 4) := by linarith
      _ = (2 : ℝ) ^ (10 * 2 ^ (d + 2)) := h16
  -- Also deduce q_l ≤ 16 * w for every l : Fin (d + 3)
  have hq_le16 : ∀ l : Fin (d + 3), z (vQ l) ≤ 16 * z vW := by
    intro l
    have hk := hqt l.1 (Nat.le_of_lt_succ l.2)
    let N : ℕ := 2 ^ (l.1 + 1)
    have hN_pos : 0 < N := by positivity
    have h2_le : (2 : ℝ) ^ (5 * N - 4) ≤ ((2 : ℝ) ^ 5) ^ N := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le _ _)
    have hwN_le : (z vW) ^ (N - 1) ≤ (z vW) ^ N :=
      pow_le_pow_right₀ hw_ge1 (Nat.sub_le _ _)
    have hprod_le :
        (2 : ℝ) ^ (5 * N - 4) * (z vW) ^ (N - 1) ≤ (32 * z vW) ^ N := by
      have h32 : ((2 : ℝ) ^ 5) ^ N * (z vW) ^ N = (32 * z vW) ^ N := by
        rw [← mul_pow]
        norm_num
      rw [← h32]
      exact mul_le_mul h2_le hwN_le (by positivity) (by positivity)
    have hpowN : (2 * z (vQ l)) ^ N ≤ (32 * z vW) ^ N := by
      have hidx : (⟨l.1, by omega⟩ : Fin (d + 3)) = l := by ext; rfl
      rw [hidx] at hk
      exact hk.trans hprod_le
    have h2q_le : 2 * z (vQ l) ≤ 32 * z vW := by
      by_contra hgt
      have hlt : 32 * z vW < 2 * z (vQ l) := lt_of_not_ge hgt
      have hpow_lt : (32 * z vW) ^ N < (2 * z (vQ l)) ^ N :=
        pow_lt_pow_left₀ hlt (by linarith) (Nat.ne_of_gt hN_pos)
      linarith
    linarith
  -- Bound |z v| ≤ 16 * z vW for every v : VarIdx d!
  have hz_le16 : ∀ v : VarIdx d, |z v| ≤ 16 * z vW := by
    have hx0_le_w : z (vX 0) ≤ z vW := by
      have h := hM.diag_nonneg (i := rB5 3)
      have heq : ((rawB d).map (Int.cast : ℤ → ℝ) + rawHom d z) (rB5 3) (rB5 3) =
          z vW - z (vX 0) := by simp [rawB, rawHom, rB5]
      linarith
    intro v
    rcases v with j | ⟨⟩ | l | l | b
    · obtain ⟨hge2, hle0⟩ := x_le_x0 hM j.1 (Nat.le_of_lt_succ j.2)
      have hidx : (⟨j.1, by omega⟩ : Fin (d + 2)) = j := by ext; rfl
      rw [hidx] at hge2 hle0
      rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonneg (hq_nn l)]
      exact hq_le16 l
    · rw [abs_of_nonneg (hs_nn l)]
      have := hs_le5 l
      linarith
    · cases b
      · change |z vW| ≤ 16 * z vW
        rw [abs_of_nonneg (by linarith)]
        linarith
      · change |z vWt| ≤ 16 * z vW
        rw [abs_le]
        constructor <;> linarith
  have hi : x i = z ((varEquiv d).symm i) := by
    simp [z]
  rw [hi]
  exact (hz_le16 _).trans h16w_cap

/-- The real feasible spectrahedron of `compactKhachiyanSDP d` is compact in `ℝ^m`. -/
theorem compactKhachiyanSDP_isCompact_feasibleSet (d : ℕ) :
    IsCompact (compactKhachiyanSDP d).toRealSDP.feasibleSet :=
  (compactKhachiyanSDP d).toRealSDP.isCompact_feasibleSet_of_coord_bound fun _ hx i =>
    compactKhachiyanSDP_upper_bounds d hx i

/-- Every rational feasible solution `q` of `compactKhachiyanSDP d` has bit-size at least
`2^(d + 1) + 3 * numVars d + 1`. -/
theorem compactKhachiyanSDP_ratBitSize_lower_bound (d : ℕ) {q : Fin (numVars d) → ℚ}
    (hq : (compactKhachiyanSDP d).RatFeasible q) :
    2 ^ (d + 1) + 3 * numVars d + 1 ≤ vecBitSize q := by
  have hw := (compactKhachiyanSDP_lower_bounds d hq).2.1
  exact vecBitSize_ge_of_coord_two_pow_le hw

end TruthMines.ExactSdpFeasibility
