module

public import TruthMines.ExactSdpFeasibility.Pencil
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Pure-Integer Primal and Dual Interior Witnesses

This module constructs closed-form integer witnesses for `compactKhachiyanSDP d`:

1. `strictPrimalIntWitness d : Fin (numVars d) → ℤ`, proving `StrictlyIntFeasible`
   (`S(ẑ) ≻ 0`, so primal singularity degree is `0` and rational/real strictly feasible
   solutions exist).
2. `strictDualIntWitness d : Matrix (Fin (matDim d)) (Fin (matDim d)) ℤ`, proving
   `StrictlyDualFeasible` (`Y₀ ≻ 0` with `trace(A_i * Y₀) = 0` for all `i`, so
   `L^⊥ ∩ S_{++}^n ≠ ∅` and dual singularity degree is `k = 0`).
-/

@[expose] public section

namespace TruthMines.ExactSdpFeasibility

open Matrix

/-! ### Explicit Pure-Integer Strictly Feasible Primal Witness (`S(ẑ) ≻ 0`) -/

/-- Recursive integer tower `xTower 0 = 3`, `xTower (k + 1) = (xTower k)^2 + 1`. -/
def xTower : ℕ → ℕ
  | 0 => 3
  | k + 1 => (xTower k) ^ 2 + 1

private lemma xTower_pos (k : ℕ) : 0 < xTower k := by
  cases k <;> simp [xTower]

private lemma xTower_bound : ∀ k : ℕ, 1 ≤ k → xTower k + 2 ≤ 2 ^ (2 ^ (k + 1))
  | 0, hk => by omega
  | 1, _ => by decide
  | k + 2, _ => by
      have ih := xTower_bound (k + 1) (by omega)
      set P : ℕ := 2 ^ (2 ^ (k + 2))
      have hP4 : 4 ≤ P := by
        have h2 : 2 ≤ 2 ^ (k + 2) := by
          have : 1 ≤ k + 2 := by omega
          calc
            2 = 2 ^ 1 := by ring
            _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) this
        calc
          4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (2 ^ (k + 2)) := Nat.pow_le_pow_right (by decide) h2
      have hP2 : 2 ^ (2 ^ (k + 3)) = P ^ 2 := by
        dsimp [P]
        rw [← pow_mul]
        congr 1
      rw [hP2]
      have hstep : xTower (k + 2) + 2 = (xTower (k + 1)) ^ 2 + 3 := rfl
      rw [hstep]
      have hle : xTower (k + 1) ≤ P - 2 := Nat.le_sub_of_add_le ih
      have hsq : (xTower (k + 1)) ^ 2 ≤ (P - 2) ^ 2 := Nat.pow_le_pow_left hle 2
      have hsub : (P - 2) ^ 2 + 3 ≤ P ^ 2 := by
        zify [show 2 ≤ P by omega]
        nlinarith
      exact (Nat.add_le_add_right hsq 3).trans hsub

/-- Base dyadic exponent `M_d = 2^(d + 2) - (d + 1)` for `s_l = 2^(M_d + l)`. -/
def mShift (d : ℕ) : ℕ :=
  2 ^ (d + 2) - (d + 1)

/-- Exponent lag `d_l` in `k_l = M_d + l - d_l` for `q_l = 2^(k_l)`. -/
def dLag (d l : ℕ) : ℕ :=
  if l = d + 2 then 2 else 2 ^ (d + 1 - l) + 1

/-- Dyadic exponent `k_l = M_d + l - d_l` for `q_l = 2^(k_l)`. -/
def kExp (d l : ℕ) : ℕ :=
  mShift d + l - dLag d l

private lemma two_pow_ge_succ_add_one : ∀ n : ℕ, n + 2 ≤ 2 ^ (n + 1)
  | 0 => by decide
  | n + 1 => by
      have ih := two_pow_ge_succ_add_one n
      rw [pow_succ]
      omega

private lemma mShift_ge_three (d : ℕ) : 3 ≤ mShift d := by
  unfold mShift
  have h := two_pow_ge_succ_add_one (d + 1)
  have h0 := two_pow_ge_succ_add_one d
  have h2 : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by ring
  omega

private lemma dLag_le_mShift (d l : ℕ) :
    dLag d l ≤ mShift d := by
  unfold dLag mShift
  split_ifs with h
  · have h3 := mShift_ge_three d
    unfold mShift at h3
    omega
  · have hpow : 2 ^ (d + 1 - l) ≤ 2 ^ (d + 1) :=
      Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    have hd : d + 2 ≤ 2 ^ (d + 1) := two_pow_ge_succ_add_one d
    have h2 : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by ring
    omega

private lemma two_kExp_zero_lt (d : ℕ) : 2 * kExp d 0 < mShift d := by
  unfold kExp dLag mShift
  have hne : (0 : ℕ) ≠ d + 2 := by omega
  simp only [hne, ↓reduceIte, Nat.sub_zero, add_zero]
  have hd : d + 2 ≤ 2 ^ (d + 1) := two_pow_ge_succ_add_one d
  have h2 : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by ring
  omega

private lemma two_kExp_succ_lt (d : ℕ) (l : Fin (d + 2)) :
    2 * kExp d (l.1 + 1) < kExp d l.1 + mShift d + l.1 + 2 := by
  have hl_le : l.1 ≤ d + 1 := Nat.le_of_lt_succ l.2
  have hlag0 : dLag d l.1 ≤ mShift d + l.1 :=
    (dLag_le_mShift d l.1).trans (Nat.le_add_right _ _)
  have hlag1 : dLag d (l.1 + 1) ≤ mShift d + (l.1 + 1) :=
    (dLag_le_mShift d (l.1 + 1)).trans (Nat.le_add_right _ _)
  unfold kExp
  by_cases hlast : l.1 = d + 1
  · have hdl0 : dLag d l.1 = 2 := by
      unfold dLag
      split_ifs with h
      · omega
      · rw [hlast]; norm_num
    have hdl1 : dLag d (l.1 + 1) = 2 := by
      unfold dLag
      split_ifs with h
      · rfl
      · omega
    omega
  · have hlt : l.1 < d + 1 := Nat.lt_of_le_of_ne hl_le hlast
    have hdl0 : dLag d l.1 = 2 * 2 ^ (d - l.1) + 1 := by
      unfold dLag
      split_ifs with h
      · omega
      · have hsub : d + 1 - l.1 = (d - l.1) + 1 := by omega
        rw [hsub, pow_succ]
        ring
    have hdl1 : dLag d (l.1 + 1) = 2 ^ (d - l.1) + 1 := by
      unfold dLag
      split_ifs with h
      · omega
      · have hsub : d + 1 - (l.1 + 1) = d - l.1 := by omega
        rw [hsub]
    omega

private lemma kExp_last_succ (d : ℕ) : kExp d (d + 2) + 1 = 2 ^ (d + 2) := by
  unfold kExp dLag mShift
  simp only [↓reduceIte]
  have h3 := mShift_ge_three d
  unfold mShift at h3
  omega

private lemma geom_sum_two_pow : ∀ n : ℕ, (∑ i : Fin n, (2 : ℤ) ^ i.1) = (2 : ℤ) ^ n - 1
  | 0 => by simp
  | n + 1 => by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [geom_sum_two_pow n, pow_succ]
      ring

/-- Raw integer primal witness on `VarIdx d`. -/
def rawPrimalZ (d : ℕ) : VarIdx d → ℤ
  | Sum.inl j => (xTower (d + 1 - j.1) : ℤ)
  | Sum.inr (Sum.inl ()) => 1
  | Sum.inr (Sum.inr (Sum.inl l)) => (2 : ℤ) ^ (kExp d l.1)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl l))) => (2 : ℤ) ^ (mShift d + l.1)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr false))) => (2 : ℤ) ^ (2 ^ (d + 2)) - 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr true))) => 2 * ((2 : ℤ) ^ (2 ^ (d + 2)) - 1) - 1

/-- Explicit integer strictly feasible primal witness `ẑ ∈ ℤ^m`. -/
noncomputable def strictPrimalIntWitness (d : ℕ) : Fin (numVars d) → ℤ :=
  fun i => rawPrimalZ d ((varEquiv d).symm i)

private lemma rawSlack_isRowBlockDiag (d : ℕ) (z : VarIdx d → ℝ) :
    IsRowBlockDiag ((rawB d).map (Int.cast : ℤ → ℝ) + rawHom d z) := by
  intro u w
  rcases u with ⟨⟩ | ⟨⟨j₁, b₁⟩ | b₁ | ⟨l₁, b₁⟩ | c₁⟩ <;>
    rcases w with ⟨⟩ | ⟨⟨j₂, b₂⟩ | b₂ | ⟨l₂, b₂⟩ | c₂⟩
  · exact Or.inl trivial
  · exact Or.inr (by simp [rawB, rawHom])
  · exact Or.inr (by simp [rawB, rawHom])
  · exact Or.inr (by simp [rawB, rawHom])
  · exact Or.inr (by simp [rawB, rawHom])
  · exact Or.inr (by cases b₁ <;> simp [rawB, rawHom])
  · by_cases h : j₁ = j₂
    · exact Or.inl h
    · exact Or.inr (by cases b₁ <;> cases b₂ <;> simp [rawB, rawHom, h])
  · exact Or.inr (by cases b₁ <;> simp [rawB, rawHom])
  · exact Or.inr (by cases b₁ <;> simp [rawB, rawHom])
  · exact Or.inr (by cases b₁ <;> simp [rawB, rawHom])
  · exact Or.inr (by simp [rawB, rawHom])
  · exact Or.inr (by cases b₂ <;> simp [rawB, rawHom])
  · by_cases h : b₁ = b₂
    · exact Or.inl h
    · exact Or.inr (by simp [rawB, rawHom, h])
  · exact Or.inr (by simp [rawB, rawHom])
  · exact Or.inr (by simp [rawB, rawHom])
  · exact Or.inr (by simp [rawB, rawHom])
  · exact Or.inr (by cases b₂ <;> simp [rawB, rawHom])
  · exact Or.inr (by simp [rawB, rawHom])
  · by_cases h : l₁ = l₂
    · exact Or.inl h
    · exact Or.inr (by simp [rawB, rawHom, h])
  · exact Or.inr (by simp [rawB, rawHom])
  · exact Or.inr (by simp [rawB, rawHom])
  · exact Or.inr (by cases b₂ <;> simp [rawB, rawHom])
  · exact Or.inr (by simp [rawB, rawHom])
  · exact Or.inr (by simp [rawB, rawHom])
  · by_cases h : c₁ = c₂
    · exact Or.inl h
    · exact Or.inr (by simp [rawB, rawHom, h])

/-- `compactKhachiyanSDP d` is strictly feasible over `ℤ` (hence strictly feasible over `ℚ` and `ℝ`,
with primal singularity degree zero). -/
theorem compactKhachiyanSDP_strictlyIntFeasible (d : ℕ) :
    (compactKhachiyanSDP d).StrictlyIntFeasible (strictPrimalIntWitness d) := by
  rw [IntSDP.StrictlyIntFeasible, RealSDP.StrictlyFeasible]
  let zR : VarIdx d → ℝ := fun v => (rawPrimalZ d v : ℝ)
  let M : Matrix (RowIdx d) (RowIdx d) ℝ :=
    (rawB d).map (Int.cast : ℤ → ℝ) + rawHom d zR
  have heval :
      ((compactKhachiyanSDP d).toRealSDP.eval
          (fun i => (strictPrimalIntWitness d i : ℝ))).submatrix
        (rowEquiv d) (rowEquiv d) = M := by
    rw [eval_compactKhachiyanSDP_submatrix]
    congr 2
    ext v
    simp [strictPrimalIntWitness, zR]
  suffices hM : M.PosDef by
    have hsub := hM.submatrix (rowEquiv d).symm.injective
    have heq :
        M.submatrix (rowEquiv d).symm (rowEquiv d).symm =
          (compactKhachiyanSDP d).toRealSDP.eval
            (fun i => (strictPrimalIntWitness d i : ℝ)) := by
      rw [← heval]
      ext a b
      simp
    rwa [← heq]
  have hsymm : M.IsSymm := by
    have hB : ((rawB d).map (Int.cast : ℤ → ℝ)).IsSymm := by
      ext u w
      simpa [transpose_apply] using
        congrArg (Int.cast : ℤ → ℝ) (congrFun₂ (rawB_isSymm d) u w)
    exact hB.add (rawHom_isSymm d zR)
  refine posDef_of_rowBlockDiag hsymm (rawSlack_isRowBlockDiag d zR) ?_ ?_ ?_ ?_ ?_
  · -- Block B1: x_{d+1} - 2 = 3 - 2 = 1 > 0
    have hval : M rB1 rB1 = 1 := by
      simp [M, rawB, rawHom, rB1, zR, rawPrimalZ, xTower]
      norm_num
    rw [hval]
    norm_num
  · -- Blocks B2_j: [[x_j, x_{j+1}], [x_{j+1}, 1]] with x_j = x_{j+1}^2 + 1
    intro j
    have hsub : d + 1 - j.1 = (d + 1 - (j.1 + 1)) + 1 := by omega
    have hpos : (0 : ℝ) < (xTower (d + 1 - j.1) : ℝ) :=
      Nat.cast_pos.mpr (xTower_pos _)
    constructor
    · simpa [M, rawB, rawHom, rB2, zR, rawPrimalZ] using hpos
    · have hrec : (xTower (d + 1 - j.1) : ℝ) = (xTower (d + 1 - (j.1 + 1)) : ℝ) ^ 2 + 1 := by
        rw [hsub]
        simp [xTower]
      have hff : M (rB2 j false) (rB2 j false) = (xTower (d + 1 - j.1) : ℝ) := by
        simp [M, rawB, rawHom, rB2, zR, rawPrimalZ]
      have hft : M (rB2 j false) (rB2 j true) = (xTower (d + 1 - (j.1 + 1)) : ℝ) := by
        simp [M, rawB, rawHom, rB2, zR, rawPrimalZ]
      have htt : M (rB2 j true) (rB2 j true) = 1 := by
        simp [M, rawB, rawHom, rB2]
      rw [hff, hft, htt]
      linarith
  · -- Blocks B3: 2*1 - 1 = 1 > 0 and 2 - 1 = 1 > 0
    intro b
    cases b <;> simp [M, rawB, rawHom, rB3, zR, rawPrimalZ]
  · -- Blocks B4_l: [[P_l, q_l], [q_l, s_l]]
    intro l
    refine Fin.cases ?_ ?_ l
    · constructor
      · have hff : M (rB4 0 false) (rB4 0 false) = 1 := by
          simp [M, rawB, rawHom, rB4, leadP_zero, zR, rawPrimalZ]
        rw [hff]
        norm_num
      · have hlt : (2 : ℝ) ^ (2 * kExp d 0) < (2 : ℝ) ^ (mShift d) :=
          pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (two_kExp_zero_lt d)
        have hsq : ((2 : ℝ) ^ (kExp d 0)) ^ 2 = (2 : ℝ) ^ (2 * kExp d 0) := by
          rw [← pow_mul, mul_comm]
        have hff : M (rB4 0 false) (rB4 0 false) = 1 := by
          simp [M, rawB, rawHom, rB4, leadP_zero, zR, rawPrimalZ]
        have hft : M (rB4 0 false) (rB4 0 true) = (2 : ℝ) ^ (kExp d 0) := by
          simp [M, rawB, rawHom, rB4, zR, rawPrimalZ]
        have htt : M (rB4 0 true) (rB4 0 true) = (2 : ℝ) ^ (mShift d) := by
          simp [M, rawB, rawHom, rB4, zR, rawPrimalZ]
        rw [hff, hft, htt]
        linarith
    · intro l'
      have hff : M (rB4 l'.succ false) (rB4 l'.succ false) = 2 * (2 : ℝ) ^ (kExp d l'.1) := by
        simp [M, rawB, rawHom, rB4, leadP_succ, zR, rawPrimalZ]
      have hft : M (rB4 l'.succ false) (rB4 l'.succ true) = (2 : ℝ) ^ (kExp d (l'.1 + 1)) := by
        simp [M, rawB, rawHom, rB4, zR, rawPrimalZ]
      have htt : M (rB4 l'.succ true) (rB4 l'.succ true) = (2 : ℝ) ^ (mShift d + (l'.1 + 1)) := by
        simp [M, rawB, rawHom, rB4, zR, rawPrimalZ]
      constructor
      · rw [hff]; positivity
      · have hlt :
            (2 : ℝ) ^ (2 * kExp d (l'.1 + 1)) <
              (2 : ℝ) ^ (kExp d l'.1 + mShift d + l'.1 + 2) :=
          pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (two_kExp_succ_lt d l')
        have hsq : ((2 : ℝ) ^ (kExp d (l'.1 + 1))) ^ 2 = (2 : ℝ) ^ (2 * kExp d (l'.1 + 1)) := by
          rw [← pow_mul, mul_comm]
        have hprod :
            2 * (2 : ℝ) ^ (kExp d l'.1) * (2 : ℝ) ^ (mShift d + (l'.1 + 1)) =
              (2 : ℝ) ^ (kExp d l'.1 + mShift d + l'.1 + 2) := by
          have : (2 : ℝ) * (2 : ℝ) ^ (kExp d l'.1) * (2 : ℝ) ^ (mShift d + (l'.1 + 1)) =
              (2 : ℝ) ^ 1 * (2 : ℝ) ^ (kExp d l'.1) * (2 : ℝ) ^ (mShift d + l'.1 + 1) := by
            simp [add_assoc]
          rw [this, ← pow_add, ← pow_add]
          congr 1
          omega
        rw [hff, hft, htt]
        linarith
  · -- Blocks B5 (c = 0, 1, 2, 3)
    intro c
    fin_cases c
    · change (0 : ℝ) < M (rB5 0) (rB5 0)
      have hpow : 2 * (2 : ℝ) ^ (kExp d (d + 2)) = (2 : ℝ) ^ (2 ^ (d + 2)) := by
        rw [← pow_succ', kExp_last_succ d]
      have hval :
          M (rB5 0) (rB5 0) = 2 * (2 : ℝ) ^ (kExp d (d + 2)) - ((2 : ℝ) ^ (2 ^ (d + 2)) - 1) := by
        simp [M, rawB, rawHom, rB5, zR, rawPrimalZ]
      rw [hval, hpow]
      norm_num
    · change (0 : ℝ) < M (rB5 1) (rB5 1)
      have hval : M (rB5 1) (rB5 1) = 1 := by
        simp [M, rawB, rawHom, rB5, zR, rawPrimalZ]
      rw [hval]
      norm_num
    · change (0 : ℝ) < M (rB5 2) (rB5 2)
      have hsum_int :
          (∑ l : Fin (d + 3), (2 : ℤ) ^ (mShift d + l.1)) =
            (2 : ℤ) ^ (2 ^ (d + 2) + 2) - (2 : ℤ) ^ (mShift d) := by
        have hfac :
            (∑ l : Fin (d + 3), (2 : ℤ) ^ (mShift d + l.1)) =
              (2 : ℤ) ^ (mShift d) * ∑ l : Fin (d + 3), (2 : ℤ) ^ l.1 := by
          simp_rw [pow_add, ← Finset.mul_sum]
        rw [hfac, geom_sum_two_pow (d + 3), mul_sub, mul_one, ← pow_add]
        have hexp : mShift d + (d + 3) = 2 ^ (d + 2) + 2 := by
          have h3 := mShift_ge_three d
          unfold mShift at h3 ⊢
          omega
        rw [hexp]
      have hsum_real :
          (∑ l : Fin (d + 3), (2 : ℝ) ^ (mShift d + l.1)) =
            (2 : ℝ) ^ (2 ^ (d + 2) + 2) - (2 : ℝ) ^ (mShift d) := by
        exact_mod_cast hsum_int
      have hm3 : (8 : ℝ) ≤ (2 : ℝ) ^ (mShift d) := by
        calc
          (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          _ ≤ (2 : ℝ) ^ (mShift d) :=
              pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (mShift_ge_three d)
      have hw4 : (2 : ℝ) ^ (2 ^ (d + 2) + 2) = 4 * (2 : ℝ) ^ (2 ^ (d + 2)) := by
        rw [pow_add]
        ring
      have hval :
          M (rB5 2) (rB5 2) =
            1 + (2 * (2 * ((2 : ℝ) ^ (2 ^ (d + 2)) - 1) - 1) -
              ∑ l : Fin (d + 3), (2 : ℝ) ^ (mShift d + l.1)) := by
        simp [M, rawB, rawHom, rB5, zR, rawPrimalZ]
      rw [hval, hsum_real, hw4]
      linarith
    · change (0 : ℝ) < M (rB5 3) (rB5 3)
      have hxb : (xTower (d + 1) : ℝ) + 2 ≤ (2 : ℝ) ^ (2 ^ (d + 2)) := by
        exact_mod_cast xTower_bound (d + 1) (by omega)
      have hval :
          M (rB5 3) (rB5 3) = ((2 : ℝ) ^ (2 ^ (d + 2)) - 1) - (xTower (d + 1) : ℝ) := by
        simp [M, rawB, rawHom, rB5, zR, rawPrimalZ]
      rw [hval]
      linarith

/-! ### Explicit Pure-Integer Strictly Positive Definite Dual-Orthogonal Witness (`Y₀ ≻ 0`) -/

/-- Recursive integer tower `dualETower 0 = 5`, `dualETower (k + 1) = (dualETower k)^2 + 1`. -/
def dualETower : ℕ → ℕ
  | 0 => 5
  | k + 1 => (dualETower k) ^ 2 + 1

private lemma dualETower_pos (k : ℕ) : 0 < dualETower k := by
  cases k <;> simp [dualETower]

/-- Raw integer block-diagonal dual witness `rawDualY d`. -/
def rawDualY (d : ℕ) : Matrix (RowIdx d) (RowIdx d) ℤ
  | Sum.inl (), Sum.inl () => (2 : ℤ) ^ (d + 1)
  | Sum.inr (Sum.inl (j₁, b₁)), Sum.inr (Sum.inl (j₂, b₂)) =>
      if j₁ = j₂ then
        match b₁, b₂ with
        | false, false => (2 : ℤ) ^ j₁.1
        | false, true => -((2 : ℤ) ^ j₁.1)
        | true, false => -((2 : ℤ) ^ j₁.1)
        | true, true => (2 : ℤ) ^ j₁.1 + 1
      else 0
  | Sum.inr (Sum.inr (Sum.inl b₁)), Sum.inr (Sum.inr (Sum.inl b₂)) =>
      if b₁ = b₂ then
        match b₁ with
        | false => 1
        | true => (dualETower (d + 3) : ℤ) + 2
      else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (l₁, b₁)))),
    Sum.inr (Sum.inr (Sum.inr (Sum.inl (l₂, b₂)))) =>
      if l₁ = l₂ then
        match b₁, b₂ with
        | false, false => (dualETower (d + 3 - l₁.1) : ℤ)
        | false, true => -(dualETower (d + 2 - l₁.1) : ℤ)
        | true, false => -(dualETower (d + 2 - l₁.1) : ℤ)
        | true, true => 1
      else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr c₁))),
    Sum.inr (Sum.inr (Sum.inr (Sum.inr c₂))) =>
      if c₁ = c₂ then
        if c₁.1 = 0 then 5
        else if c₁.1 = 1 then 2
        else 1
      else 0
  | _, _ => 0

/-- Explicit integer strictly positive definite dual-orthogonal matrix `Y₀ ∈ S_{++}^n(ℤ)`. -/
noncomputable def strictDualIntWitness (d : ℕ) : Matrix (Fin (matDim d)) (Fin (matDim d)) ℤ :=
  (rawDualY d).submatrix (rowEquiv d).symm (rowEquiv d).symm

private lemma rawDualY_isSymm (d : ℕ) : (rawDualY d).IsSymm := by
  ext u w
  rcases u with ⟨⟩ | ⟨⟨j₁, b₁⟩ | b₁ | ⟨l₁, b₁⟩ | c₁⟩ <;>
    rcases w with ⟨⟩ | ⟨⟨j₂, b₂⟩ | b₂ | ⟨l₂, b₂⟩ | c₂⟩ <;>
    simp only [transpose_apply, rawDualY]
  · by_cases hj : j₂ = j₁
    · subst hj; cases b₁ <;> cases b₂ <;> simp
    · have hj' : j₁ ≠ j₂ := Ne.symm hj
      simp [hj, hj']
  · by_cases hb : b₂ = b₁
    · subst hb; simp
    · have hb' : b₁ ≠ b₂ := Ne.symm hb
      simp [hb, hb']
  · by_cases hl : l₂ = l₁
    · subst hl; cases b₁ <;> cases b₂ <;> simp
    · have hl' : l₁ ≠ l₂ := Ne.symm hl
      simp [hl, hl']
  · by_cases hc : c₂ = c₁
    · subst hc; simp
    · have hc' : c₁ ≠ c₂ := Ne.symm hc
      simp [hc, hc']

private lemma rawDualY_isRowBlockDiag (d : ℕ) :
    IsRowBlockDiag ((rawDualY d).map (Int.cast : ℤ → ℝ)) := by
  intro u w
  rcases u with ⟨⟩ | ⟨⟨j₁, b₁⟩ | b₁ | ⟨l₁, b₁⟩ | c₁⟩ <;>
    rcases w with ⟨⟩ | ⟨⟨j₂, b₂⟩ | b₂ | ⟨l₂, b₂⟩ | c₂⟩
  · exact Or.inl trivial
  · exact Or.inr (by simp [rawDualY])
  · exact Or.inr (by simp [rawDualY])
  · exact Or.inr (by simp [rawDualY])
  · exact Or.inr (by simp [rawDualY])
  · exact Or.inr (by simp [rawDualY])
  · by_cases h : j₁ = j₂
    · exact Or.inl h
    · exact Or.inr (by simp [rawDualY, h])
  · exact Or.inr (by simp [rawDualY])
  · exact Or.inr (by simp [rawDualY])
  · exact Or.inr (by simp [rawDualY])
  · exact Or.inr (by simp [rawDualY])
  · exact Or.inr (by simp [rawDualY])
  · by_cases h : b₁ = b₂
    · exact Or.inl h
    · exact Or.inr (by simp [rawDualY, h])
  · exact Or.inr (by simp [rawDualY])
  · exact Or.inr (by simp [rawDualY])
  · exact Or.inr (by simp [rawDualY])
  · exact Or.inr (by simp [rawDualY])
  · exact Or.inr (by simp [rawDualY])
  · by_cases h : l₁ = l₂
    · exact Or.inl h
    · exact Or.inr (by simp [rawDualY, h])
  · exact Or.inr (by simp [rawDualY])
  · exact Or.inr (by simp [rawDualY])
  · exact Or.inr (by simp [rawDualY])
  · exact Or.inr (by simp [rawDualY])
  · exact Or.inr (by simp [rawDualY])
  · by_cases h : c₁ = c₂
    · exact Or.inl h
    · exact Or.inr (by simp [rawDualY, h])

private lemma telescope_b2 {d : ℕ} (z : VarIdx d → ℝ) :
    ∀ k : ℕ, (hk : k ≤ d + 1) →
      (∑ j : Fin k,
          ((2 : ℝ) ^ j.1 * z (vX ⟨j.1, by omega⟩) -
            2 * (2 : ℝ) ^ j.1 * z (vX ⟨j.1 + 1, by omega⟩))) =
        z (vX 0) - (2 : ℝ) ^ k * z (vX ⟨k, by omega⟩)
  | 0, _ => by simp
  | k + 1, hk => by
      rw [Fin.sum_univ_castSucc]
      have ih := telescope_b2 z k (by omega)
      have hsum_eq :
          (∑ i : Fin k,
              ((2 : ℝ) ^ i.castSucc.1 * z (vX ⟨i.castSucc.1, by omega⟩) -
                2 * (2 : ℝ) ^ i.castSucc.1 * z (vX ⟨i.castSucc.1 + 1, by omega⟩))) =
            (∑ j : Fin k,
              ((2 : ℝ) ^ j.1 * z (vX ⟨j.1, by omega⟩) -
                2 * (2 : ℝ) ^ j.1 * z (vX ⟨j.1 + 1, by omega⟩))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp
      rw [hsum_eq, ih]
      simp only [Fin.val_last, pow_succ']
      ring

private lemma telescope_b4 {d : ℕ} (z : VarIdx d → ℝ) :
    ∀ k : ℕ, (hk : k ≤ d + 2) →
      (∑ l : Fin k,
          ((dualETower (d + 2 - l.1) : ℝ) * (2 * z (vQ ⟨l.1, by omega⟩)) -
            2 * (dualETower (d + 1 - l.1) : ℝ) * z (vQ ⟨l.1 + 1, by omega⟩))) =
        2 * (dualETower (d + 2) : ℝ) * z (vQ 0) -
          2 * (dualETower (d + 2 - k) : ℝ) * z (vQ ⟨k, by omega⟩)
  | 0, _ => by simp
  | k + 1, hk => by
      rw [Fin.sum_univ_castSucc]
      have ih := telescope_b4 z k (by omega)
      have hsum_eq :
          (∑ i : Fin k,
              ((dualETower (d + 2 - i.castSucc.1) : ℝ) *
                  (2 * z (vQ ⟨i.castSucc.1, by omega⟩)) -
                2 * (dualETower (d + 1 - i.castSucc.1) : ℝ) *
                  z (vQ ⟨i.castSucc.1 + 1, by omega⟩))) =
            (∑ l : Fin k,
              ((dualETower (d + 2 - l.1) : ℝ) * (2 * z (vQ ⟨l.1, by omega⟩)) -
                2 * (dualETower (d + 1 - l.1) : ℝ) * z (vQ ⟨l.1 + 1, by omega⟩))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp
      rw [hsum_eq, ih]
      have hsub : d + 1 - k = d + 2 - (k + 1) := by omega
      simp only [Fin.val_last, hsub]
      ring

private lemma rawHom_isRowBlockDiag (d : ℕ) (z : VarIdx d → ℝ) :
    IsRowBlockDiag (rawHom d z) := by
  intro u w
  rcases u with ⟨⟩ | ⟨⟨j₁, b₁⟩ | b₁ | ⟨l₁, b₁⟩ | c₁⟩ <;>
    rcases w with ⟨⟩ | ⟨⟨j₂, b₂⟩ | b₂ | ⟨l₂, b₂⟩ | c₂⟩
  · exact Or.inl trivial
  · exact Or.inr (by simp [rawHom])
  · exact Or.inr (by simp [rawHom])
  · exact Or.inr (by simp [rawHom])
  · exact Or.inr (by simp [rawHom])
  · exact Or.inr (by simp [rawHom])
  · by_cases h : j₁ = j₂
    · exact Or.inl h
    · exact Or.inr (by simp [rawHom, h])
  · exact Or.inr (by simp [rawHom])
  · exact Or.inr (by simp [rawHom])
  · exact Or.inr (by simp [rawHom])
  · exact Or.inr (by simp [rawHom])
  · exact Or.inr (by simp [rawHom])
  · by_cases h : b₁ = b₂
    · exact Or.inl h
    · exact Or.inr (by simp [rawHom, h])
  · exact Or.inr (by simp [rawHom])
  · exact Or.inr (by simp [rawHom])
  · exact Or.inr (by simp [rawHom])
  · exact Or.inr (by simp [rawHom])
  · exact Or.inr (by simp [rawHom])
  · by_cases h : l₁ = l₂
    · exact Or.inl h
    · exact Or.inr (by simp [rawHom, h])
  · exact Or.inr (by simp [rawHom])
  · exact Or.inr (by simp [rawHom])
  · exact Or.inr (by simp [rawHom])
  · exact Or.inr (by simp [rawHom])
  · exact Or.inr (by simp [rawHom])
  · by_cases h : c₁ = c₂
    · exact Or.inl h
    · exact Or.inr (by simp [rawHom, h])

/-- Exact universal telescoping identity: for every coefficient vector `z : VarIdx d → ℝ`,
`trace (rawHom d z * rawDualY d) = 0`. -/
private lemma trace_rawHom_mul_rawDualY_eq_zero (d : ℕ) (z : VarIdx d → ℝ) :
    (rawHom d z * (rawDualY d).map (Int.cast : ℤ → ℝ)).trace = 0 := by
  let Y : Matrix (RowIdx d) (RowIdx d) ℝ := (rawDualY d).map (Int.cast : ℤ → ℝ)
  let H : Matrix (RowIdx d) (RowIdx d) ℝ := rawHom d z
  have hH_bd : IsRowBlockDiag H := rawHom_isRowBlockDiag d z
  change (H * Y).trace = 0
  rw [trace]
  simp only [diag_apply, mul_apply]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hs1 :
      (∑ u : Unit, ∑ v : RowIdx d, H (Sum.inl u) v * Y v (Sum.inl u)) =
        (2 : ℝ) ^ (d + 1) * z (vX (Fin.last (d + 1))) := by
    simp only [Fintype.sum_unique]
    rw [Finset.sum_eq_single rB1]
    · simp [H, Y, rawHom, rawDualY, rB1]; ring
    · intro v _ hv
      rcases hH_bd rB1 v with h | h
      · rcases v with ⟨⟩ | _
        · exact (hv rfl).elim
        · exact h.elim
      · simp [h]
    · simp
  have hs2 :
      (∑ p : Fin (d + 1) × Bool,
          ∑ v : RowIdx d, H (Sum.inr (Sum.inl p)) v * Y v (Sum.inr (Sum.inl p))) =
        z (vX 0) - (2 : ℝ) ^ (d + 1) * z (vX (Fin.last (d + 1))) := by
    rw [Fintype.sum_prod_type]
    have hblock : ∀ j : Fin (d + 1),
        (∑ b : Bool, ∑ v : RowIdx d,
          H (Sum.inr (Sum.inl (j, b))) v * Y v (Sum.inr (Sum.inl (j, b)))) =
          (2 : ℝ) ^ j.1 * z (vX j.castSucc) - 2 * (2 : ℝ) ^ j.1 * z (vX j.succ) := by
      intro j
      have hrow : ∀ b : Bool,
          (∑ v : RowIdx d, H (rB2 j b) v * Y v (rB2 j b)) =
            H (rB2 j b) (rB2 j false) * Y (rB2 j false) (rB2 j b) +
              H (rB2 j b) (rB2 j true) * Y (rB2 j true) (rB2 j b) := by
        intro b
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
        have z1 : ∑ u : Unit, H (rB2 j b) (Sum.inl u) * Y (Sum.inl u) (rB2 j b) = 0 :=
          Finset.sum_eq_zero fun u _ => by simp [H, rawHom, rB2]
        have z2 : ∑ p : Fin (d + 1) × Bool,
            H (rB2 j b) (Sum.inr (Sum.inl p)) * Y (Sum.inr (Sum.inl p)) (rB2 j b) =
            H (rB2 j b) (rB2 j false) * Y (rB2 j false) (rB2 j b) +
              H (rB2 j b) (rB2 j true) * Y (rB2 j true) (rB2 j b) := by
          rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
          · simp only [Fintype.sum_bool, rB2]; ring
          · intro j' _ hj'
            rw [Fintype.sum_bool]
            simp [H, rawHom, rB2, hj'.symm]
          · simp
        have z3 : ∑ b' : Bool, H (rB2 j b) (Sum.inr (Sum.inr (Sum.inl b'))) *
            Y (Sum.inr (Sum.inr (Sum.inl b'))) (rB2 j b) = 0 :=
          Finset.sum_eq_zero fun b' _ => by
            rcases hH_bd (rB2 j b) (rB3 b') with h | h
            · exact h.elim
            · exact mul_eq_zero_of_left h _
        have z4 : ∑ p : Fin (d + 3) × Bool,
            H (rB2 j b) (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) *
              Y (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) (rB2 j b) = 0 :=
          Finset.sum_eq_zero fun p _ => by simp [H, rawHom, rB2]
        have z5 : ∑ c : Fin 4, H (rB2 j b) (Sum.inr (Sum.inr (Sum.inr (Sum.inr c)))) *
            Y (Sum.inr (Sum.inr (Sum.inr (Sum.inr c)))) (rB2 j b) = 0 :=
          Finset.sum_eq_zero fun c _ => by
            rcases hH_bd (rB2 j b) (rB5 c) with h | h
            · exact h.elim
            · exact mul_eq_zero_of_left h _
        rw [z1, z2, z3, z4, z5]
        ring
      rw [Fintype.sum_bool]
      change (∑ v : RowIdx d, H (rB2 j true) v * Y v (rB2 j true)) +
          (∑ v : RowIdx d, H (rB2 j false) v * Y v (rB2 j false)) = _
      rw [hrow true, hrow false]
      simp [H, Y, rawHom, rawDualY, rB2]
      ring
    simp_rw [hblock]
    exact telescope_b2 z (d + 1) le_rfl
  have hs3 :
      (∑ b : Bool, ∑ v : RowIdx d,
        H (Sum.inr (Sum.inr (Sum.inl b))) v * Y v (Sum.inr (Sum.inr (Sum.inl b)))) =
        -(dualETower (d + 3) : ℝ) * z vP0 := by
    have hrow : ∀ b : Bool,
        (∑ v : RowIdx d, H (rB3 b) v * Y v (rB3 b)) = H (rB3 b) (rB3 b) * Y (rB3 b) (rB3 b) := by
      intro b
      rw [Finset.sum_eq_single (rB3 b)]
      · intro v _ hv
        rcases hH_bd (rB3 b) v with h | h
        · rcases v with _ | ⟨_ | b' | _ | _⟩
          · exact h.elim
          · exact h.elim
          · exact (hv (by simpa [rB3] using h.symm)).elim
          · exact h.elim
          · exact h.elim
        · simp [h]
      · simp
    rw [Fintype.sum_bool]
    change (∑ v : RowIdx d, H (rB3 true) v * Y v (rB3 true)) +
        (∑ v : RowIdx d, H (rB3 false) v * Y v (rB3 false)) = _
    rw [hrow true, hrow false]
    simp [H, Y, rawHom, rawDualY, rB3]
    ring
  have hs4 :
      (∑ p : Fin (d + 3) × Bool,
          ∑ v : RowIdx d,
            H (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) v *
              Y v (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))) =
        (dualETower (d + 3) : ℝ) * z vP0 - 10 * z (vQ (Fin.last (d + 2))) +
          ∑ l : Fin (d + 3), z (vS l) := by
    rw [Fintype.sum_prod_type]
    have hblock : ∀ l : Fin (d + 3),
        (∑ b : Bool, ∑ v : RowIdx d,
          H (Sum.inr (Sum.inr (Sum.inr (Sum.inl (l, b))))) v *
            Y v (Sum.inr (Sum.inr (Sum.inr (Sum.inl (l, b)))))) =
          (dualETower (d + 3 - l.1) : ℝ) * leadP z l -
            2 * (dualETower (d + 2 - l.1) : ℝ) * z (vQ l) + z (vS l) := by
      intro l
      have hrow : ∀ b : Bool,
          (∑ v : RowIdx d, H (rB4 l b) v * Y v (rB4 l b)) =
            H (rB4 l b) (rB4 l false) * Y (rB4 l false) (rB4 l b) +
              H (rB4 l b) (rB4 l true) * Y (rB4 l true) (rB4 l b) := by
        intro b
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
        have z1 : ∑ u : Unit, H (rB4 l b) (Sum.inl u) * Y (Sum.inl u) (rB4 l b) = 0 :=
          Finset.sum_eq_zero fun u _ => by simp [H, rawHom, rB4]
        have z2 : ∑ p : Fin (d + 1) × Bool,
            H (rB4 l b) (Sum.inr (Sum.inl p)) * Y (Sum.inr (Sum.inl p)) (rB4 l b) = 0 :=
          Finset.sum_eq_zero fun p _ => by simp [H, rawHom, rB4]
        have z3 : ∑ b' : Bool, H (rB4 l b) (Sum.inr (Sum.inr (Sum.inl b'))) *
            Y (Sum.inr (Sum.inr (Sum.inl b'))) (rB4 l b) = 0 :=
          Finset.sum_eq_zero fun b' _ => by
            rcases hH_bd (rB4 l b) (rB3 b') with h | h
            · exact h.elim
            · exact mul_eq_zero_of_left h _
        have z4 : ∑ p : Fin (d + 3) × Bool,
            H (rB4 l b) (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) *
              Y (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) (rB4 l b) =
            H (rB4 l b) (rB4 l false) * Y (rB4 l false) (rB4 l b) +
              H (rB4 l b) (rB4 l true) * Y (rB4 l true) (rB4 l b) := by
          rw [Fintype.sum_prod_type, Finset.sum_eq_single l]
          · simp only [Fintype.sum_bool, rB4]; ring
          · intro l' _ hl'
            rw [Fintype.sum_bool]
            simp [H, rawHom, rB4, hl'.symm]
          · simp
        have z5 : ∑ c : Fin 4, H (rB4 l b) (Sum.inr (Sum.inr (Sum.inr (Sum.inr c)))) *
            Y (Sum.inr (Sum.inr (Sum.inr (Sum.inr c)))) (rB4 l b) = 0 :=
          Finset.sum_eq_zero fun c _ => by
            rcases hH_bd (rB4 l b) (rB5 c) with h | h
            · exact h.elim
            · exact mul_eq_zero_of_left h _
        rw [z1, z2, z3, z4, z5]
        ring
      rw [Fintype.sum_bool]
      change (∑ v : RowIdx d, H (rB4 l true) v * Y v (rB4 l true)) +
          (∑ v : RowIdx d, H (rB4 l false) v * Y v (rB4 l false)) = _
      rw [hrow true, hrow false]
      simp [H, Y, rawHom, rawDualY, rB4]
      ring
    simp_rw [hblock]
    rw [Finset.sum_add_distrib, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, leadP_zero, Fin.val_succ, leadP_succ]
    have htele :
        (∑ i : Fin (d + 2),
            ((dualETower (d + 3 - (i.1 + 1)) : ℝ) * (2 * z (vQ i.castSucc)) -
              2 * (dualETower (d + 2 - (i.1 + 1)) : ℝ) * z (vQ i.succ))) =
          2 * (dualETower (d + 2) : ℝ) * z (vQ 0) -
            10 * z (vQ (Fin.last (d + 2))) := by
      have hconv :
          (∑ i : Fin (d + 2),
              ((dualETower (d + 3 - (i.1 + 1)) : ℝ) * (2 * z (vQ i.castSucc)) -
                2 * (dualETower (d + 2 - (i.1 + 1)) : ℝ) * z (vQ i.succ))) =
            (∑ l : Fin (d + 2),
              ((dualETower (d + 2 - l.1) : ℝ) * (2 * z (vQ ⟨l.1, by omega⟩)) -
                2 * (dualETower (d + 1 - l.1) : ℝ) * z (vQ ⟨l.1 + 1, by omega⟩))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : d + 3 - (i.1 + 1) = d + 2 - i.1 := by omega
        have h2 : d + 2 - (i.1 + 1) = d + 1 - i.1 := by omega
        rw [h1, h2]
        rfl
      rw [hconv, telescope_b4 z (d + 2) le_rfl]
      have he0 : (dualETower (d + 2 - (d + 2)) : ℝ) = 5 := by simp [dualETower]
      rw [he0]
      have hlast : (⟨d + 2, by omega⟩ : Fin (d + 3)) = Fin.last (d + 2) := rfl
      rw [hlast]
      ring
    rw [htele]
    ring
  have hs5 :
      (∑ c : Fin 4, ∑ v : RowIdx d,
        H (Sum.inr (Sum.inr (Sum.inr (Sum.inr c)))) v *
          Y v (Sum.inr (Sum.inr (Sum.inr (Sum.inr c))))) =
        10 * z (vQ (Fin.last (d + 2))) - (∑ l : Fin (d + 3), z (vS l)) - z (vX 0) := by
    have hrow : ∀ c : Fin 4,
        (∑ v : RowIdx d, H (rB5 c) v * Y v (rB5 c)) = H (rB5 c) (rB5 c) * Y (rB5 c) (rB5 c) := by
      intro c
      rw [Finset.sum_eq_single (rB5 c)]
      · intro v _ hv
        rcases hH_bd (rB5 c) v with h | h
        · rcases v with _ | ⟨_ | _ | _ | c'⟩
          · exact h.elim
          · exact h.elim
          · exact h.elim
          · exact h.elim
          · exact (hv (by simpa [rB5] using h.symm)).elim
        · simp [h]
      · simp
    rw [Fin.sum_univ_four]
    change (∑ v : RowIdx d, H (rB5 0) v * Y v (rB5 0)) +
        (∑ v : RowIdx d, H (rB5 1) v * Y v (rB5 1)) +
        (∑ v : RowIdx d, H (rB5 2) v * Y v (rB5 2)) +
        (∑ v : RowIdx d, H (rB5 3) v * Y v (rB5 3)) = _
    rw [hrow 0, hrow 1, hrow 2, hrow 3]
    simp [H, Y, rawHom, rawDualY, rB5]
    ring
  rw [hs1, hs2, hs3, hs4, hs5]
  ring

/-- `strictDualIntWitness d` is strictly positive definite and orthogonal to all constraint
matrices of `compactKhachiyanSDP d` (`L^⊥ ∩ S_{++}^n(ℤ) ≠ ∅`, dual singularity degree `k = 0`). -/
theorem compactKhachiyanSDP_strictlyDualFeasible (d : ℕ) :
    (compactKhachiyanSDP d).toRealSDP.StrictlyDualFeasible
      ((strictDualIntWitness d).map (Int.cast : ℤ → ℝ)) := by
  let YR : Matrix (RowIdx d) (RowIdx d) ℝ := (rawDualY d).map (Int.cast : ℤ → ℝ)
  have hY_eq :
      (strictDualIntWitness d).map (Int.cast : ℤ → ℝ) =
        YR.submatrix (rowEquiv d).symm (rowEquiv d).symm := by
    ext a b
    simp [strictDualIntWitness, YR]
  have hYR_symm : YR.IsSymm := by
    ext u w
    simpa [YR, transpose_apply] using
      congrArg (Int.cast : ℤ → ℝ) (congrFun₂ (rawDualY_isSymm d) u w)
  have hYR_pd : YR.PosDef := by
    refine posDef_of_rowBlockDiag hYR_symm (rawDualY_isRowBlockDiag d) ?_ ?_ ?_ ?_ ?_
    · simp only [YR, rawDualY, rB1, Matrix.map_apply, Int.cast_pow, Int.cast_ofNat]
      positivity
    · intro j
      constructor
      · simp only [YR, rawDualY, rB2, Matrix.map_apply, ↓reduceIte, Int.cast_pow, Int.cast_ofNat]
        positivity
      · have hpos : (0 : ℝ) < (2 : ℝ) ^ j.1 := by positivity
        simp only [YR, rawDualY, rB2, Matrix.map_apply, ↓reduceIte, Int.cast_pow, Int.cast_ofNat,
          Int.cast_neg, Int.cast_add, Int.cast_one]
        nlinarith
    · intro b
      cases b
      · simp [YR, rawDualY, rB3]
      · have hpos : (0 : ℝ) < (dualETower (d + 3) : ℝ) :=
          Nat.cast_pos.mpr (dualETower_pos _)
        simp only [YR, rawDualY, rB3, Matrix.map_apply, ↓reduceIte, Int.cast_add,
          Int.cast_natCast, Int.cast_ofNat]
        linarith
    · intro l
      have hsub : d + 3 - l.1 = (d + 2 - l.1) + 1 := by omega
      constructor
      · have hpos : (0 : ℝ) < (dualETower (d + 3 - l.1) : ℝ) :=
          Nat.cast_pos.mpr (dualETower_pos _)
        simpa [YR, rawDualY, rB4] using hpos
      · have hrec :
            (dualETower (d + 3 - l.1) : ℝ) = (dualETower (d + 2 - l.1) : ℝ) ^ 2 + 1 := by
          rw [hsub]
          simp [dualETower]
        simp only [YR, rawDualY, rB4, Matrix.map_apply, ↓reduceIte, Int.cast_natCast,
          Int.cast_neg, Int.cast_one, mul_one]
        linarith
    · intro c
      fin_cases c <;> simp [YR, rawDualY, rB5]
  refine ⟨?_, ?_, ?_⟩
  · rw [hY_eq]
    exact hYR_pd.submatrix (rowEquiv d).symm.injective
  · rw [hY_eq]
    exact hYR_symm.submatrix _
  · intro i
    rw [hY_eq]
    dsimp [IntSDP.toRealSDP, compactKhachiyanSDP]
    set v : VarIdx d := (varEquiv d).symm i
    let AR : Matrix (RowIdx d) (RowIdx d) ℝ := (rawA d v).map (Int.cast : ℤ → ℝ)
    have hA_eq :
        ((rawA d v).submatrix (rowEquiv d).symm (rowEquiv d).symm).map (Int.cast : ℤ → ℝ) =
          AR.submatrix (rowEquiv d).symm (rowEquiv d).symm := by
      ext a b
      simp [AR]
    rw [hA_eq]
    have htr_sub :
        (AR.submatrix (rowEquiv d).symm (rowEquiv d).symm *
            YR.submatrix (rowEquiv d).symm (rowEquiv d).symm).trace =
          (AR * YR).trace := by
      simp only [trace, diag_apply, mul_apply, submatrix_apply]
      rw [← (rowEquiv d).symm.sum_comp]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← (rowEquiv d).symm.sum_comp]
    rw [htr_sub]
    dsimp [AR, YR]
    rw [rawA_map_intCast]
    exact trace_rawHom_mul_rawDualY_eq_zero d (unitVec v)

end TruthMines.ExactSdpFeasibility
