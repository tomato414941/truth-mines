module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import TruthMines.ExactSdpFeasibility.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Doubly-Exponential Compact Integer SDP Pencil

For each integer parameter `d : ℕ` (corresponding to tower height `r = d + 2 ≥ 2`), we define the
block-diagonal symmetric integer pencil `compactKhachiyanSDP d` (`m = 3 * (d + 2) + 5` variables,
`n = 4 * (d + 2) + 7` matrix order), prove that all entries of `A_i` and `B` lie in
`{-2, -1, 0, 1, 2}` (`EntryBound 2`), prove linear independence of `A_0, ..., A_{m-1}` over `ℝ`,
and establish a reusable Sylvester block-diagonal positive definiteness criterion on `RowIdx d`.
-/

@[expose] public section

namespace TruthMines.ExactSdpFeasibility

open Matrix

/-- Number of variables `m = 3 * (d + 2) + 5` for tower parameter `d` (`r = d + 2`). -/
abbrev numVars (d : ℕ) : ℕ := 3 * (d + 2) + 5

/-- Matrix order `n = 4 * (d + 2) + 7` for tower parameter `d` (`r = d + 2`). -/
abbrev matDim (d : ℕ) : ℕ := 4 * (d + 2) + 7

/-- Structured variable index type:
`x_0..x_{d+1}`, `p_0`, `q_0..q_{d+2}`, `s_0..s_{d+2}`, `w`, `wt`. -/
abbrev VarIdx (d : ℕ) : Type :=
  Fin (d + 2) ⊕ Unit ⊕ Fin (d + 3) ⊕ Fin (d + 3) ⊕ Bool

abbrev vX {d : ℕ} (j : Fin (d + 2)) : VarIdx d := Sum.inl j
abbrev vP0 {d : ℕ} : VarIdx d := Sum.inr (Sum.inl ())
abbrev vQ {d : ℕ} (l : Fin (d + 3)) : VarIdx d := Sum.inr (Sum.inr (Sum.inl l))
abbrev vS {d : ℕ} (l : Fin (d + 3)) : VarIdx d := Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))
abbrev vW {d : ℕ} : VarIdx d := Sum.inr (Sum.inr (Sum.inr (Sum.inr false)))
abbrev vWt {d : ℕ} : VarIdx d := Sum.inr (Sum.inr (Sum.inr (Sum.inr true)))

/-- Structured row/column index type for the block-diagonal symmetric pencil:
`B1` (`1×1`), `B2_j` (`2×2` for `j : Fin (d + 1)`), `B3` (`2` blocks of `1×1`),
`B4_l` (`2×2` for `l : Fin (d + 3)`), and `B5` (`4` blocks of `1×1`). -/
abbrev RowIdx (d : ℕ) : Type :=
  Unit ⊕ (Fin (d + 1) × Bool) ⊕ Bool ⊕ (Fin (d + 3) × Bool) ⊕ Fin 4

abbrev rB1 {d : ℕ} : RowIdx d := Sum.inl ()
abbrev rB2 {d : ℕ} (j : Fin (d + 1)) (b : Bool) : RowIdx d := Sum.inr (Sum.inl (j, b))
abbrev rB3 {d : ℕ} (b : Bool) : RowIdx d := Sum.inr (Sum.inr (Sum.inl b))
abbrev rB4 {d : ℕ} (l : Fin (d + 3)) (b : Bool) : RowIdx d :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl (l, b))))
abbrev rB5 {d : ℕ} (c : Fin 4) : RowIdx d := Sum.inr (Sum.inr (Sum.inr (Sum.inr c)))

lemma card_varIdx (d : ℕ) : Fintype.card (VarIdx d) = numVars d := by
  simp only [VarIdx, numVars, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit,
    Fintype.card_bool]
  omega

lemma card_rowIdx (d : ℕ) : Fintype.card (RowIdx d) = matDim d := by
  simp only [RowIdx, matDim, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit, Fintype.card_bool]
  omega

noncomputable def varEquiv (d : ℕ) : VarIdx d ≃ Fin (numVars d) :=
  Fintype.equivFinOfCardEq (card_varIdx d)

noncomputable def rowEquiv (d : ℕ) : RowIdx d ≃ Fin (matDim d) :=
  Fintype.equivFinOfCardEq (card_rowIdx d)

/-- Non-dependent coordinate unit vector on any decidable index type. -/
def unitVec {α R : Type*} [DecidableEq α] [Zero R] [One R] (v : α) : α → R :=
  fun v' => if v' = v then 1 else 0

/-- Leading diagonal expression `P_l(z)` of block `B4_l`: `p_0` at `l = 0` and `2 q_{l-1}`
for `l ≥ 1`. -/
def leadP {R : Type*} [CommRing R] {d : ℕ} (z : VarIdx d → R) (l : Fin (d + 3)) : R :=
  if h : l.1 = 0 then z vP0 else 2 * z (vQ ⟨l.1 - 1, by omega⟩)

lemma leadP_zero {R : Type*} [CommRing R] {d : ℕ} (z : VarIdx d → R) :
    leadP z (0 : Fin (d + 3)) = z vP0 := by
  simp [leadP]

lemma leadP_succ {R : Type*} [CommRing R] {d : ℕ} (z : VarIdx d → R) (l : Fin (d + 2)) :
    leadP z l.succ = 2 * z (vQ l.castSucc) := by
  have hne : l.succ.1 ≠ 0 := by simp
  unfold leadP
  split_ifs with h
  · exact (hne h).elim
  · have hidx : (⟨l.succ.1 - 1, by omega⟩ : Fin (d + 3)) = l.castSucc := by
      ext
      simp
    rw [hidx]

/-- Homogeneous linear part of the symmetric block-diagonal pencil over any commutative ring `R`. -/
def rawHom {R : Type*} [CommRing R] (d : ℕ) (z : VarIdx d → R) :
    Matrix (RowIdx d) (RowIdx d) R
  | Sum.inl (), Sum.inl () => z (vX (Fin.last (d + 1)))
  | Sum.inr (Sum.inl (j₁, b₁)), Sum.inr (Sum.inl (j₂, b₂)) =>
      if j₁ = j₂ then
        match b₁, b₂ with
        | false, false => z (vX j₁.castSucc)
        | false, true => z (vX j₁.succ)
        | true, false => z (vX j₁.succ)
        | true, true => 0
      else 0
  | Sum.inr (Sum.inr (Sum.inl b₁)), Sum.inr (Sum.inr (Sum.inl b₂)) =>
      if b₁ = b₂ then
        match b₁ with
        | false => 2 * z vP0
        | true => -z vP0
      else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (l₁, b₁)))),
    Sum.inr (Sum.inr (Sum.inr (Sum.inl (l₂, b₂)))) =>
      if l₁ = l₂ then
        match b₁, b₂ with
        | false, false => leadP z l₁
        | false, true => z (vQ l₁)
        | true, false => z (vQ l₁)
        | true, true => z (vS l₁)
      else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr c₁))),
    Sum.inr (Sum.inr (Sum.inr (Sum.inr c₂))) =>
      if c₁ = c₂ then
        if c₁.1 = 0 then 2 * z (vQ (Fin.last (d + 2))) - z vW
        else if c₁.1 = 1 then 2 * z vW - z vWt
        else if c₁.1 = 2 then 2 * z vWt - ∑ l : Fin (d + 3), z (vS l)
        else z vW - z (vX 0)
      else 0
  | _, _ => 0

/-- Constant symmetric integer matrix `rawB d`. -/
def rawB (d : ℕ) : Matrix (RowIdx d) (RowIdx d) ℤ
  | Sum.inl (), Sum.inl () => -2
  | Sum.inr (Sum.inl (j₁, true)), Sum.inr (Sum.inl (j₂, true)) =>
      if j₁ = j₂ then 1 else 0
  | Sum.inr (Sum.inr (Sum.inl b₁)), Sum.inr (Sum.inr (Sum.inl b₂)) =>
      if b₁ = b₂ then
        match b₁ with
        | false => -1
        | true => 2
      else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr c₁))),
    Sum.inr (Sum.inr (Sum.inr (Sum.inr c₂))) =>
      if c₁ = c₂ ∧ c₁.1 = 2 then 1 else 0
  | _, _ => 0

/-- Integer constraint matrix `rawA d v` obtained by evaluating `rawHom` on `unitVec v`. -/
def rawA (d : ℕ) (v : VarIdx d) : Matrix (RowIdx d) (RowIdx d) ℤ :=
  rawHom d (unitVec v)

lemma rawHom_isSymm {R : Type*} [CommRing R] (d : ℕ) (z : VarIdx d → R) :
    (rawHom d z).IsSymm := by
  ext u w
  rcases u with ⟨⟩ | ⟨⟨j₁, b₁⟩ | b₁ | ⟨l₁, b₁⟩ | c₁⟩ <;>
    rcases w with ⟨⟩ | ⟨⟨j₂, b₂⟩ | b₂ | ⟨l₂, b₂⟩ | c₂⟩ <;>
    simp only [transpose_apply, rawHom]
  · by_cases hj : j₂ = j₁
    · subst hj
      cases b₁ <;> cases b₂ <;> simp
    · have hj' : j₁ ≠ j₂ := Ne.symm hj
      simp [hj, hj']
  · by_cases hb : b₂ = b₁
    · subst hb; simp
    · have hb' : b₁ ≠ b₂ := Ne.symm hb
      simp [hb, hb']
  · by_cases hl : l₂ = l₁
    · subst hl
      cases b₁ <;> cases b₂ <;> simp
    · have hl' : l₁ ≠ l₂ := Ne.symm hl
      simp [hl, hl']
  · by_cases hc : c₂ = c₁
    · subst hc; simp
    · have hc' : c₁ ≠ c₂ := Ne.symm hc
      simp [hc, hc']

lemma rawB_isSymm (d : ℕ) : (rawB d).IsSymm := by
  ext u w
  rcases u with ⟨⟩ | ⟨⟨j₁, b₁⟩ | b₁ | ⟨l₁, b₁⟩ | c₁⟩ <;>
    rcases w with ⟨⟩ | ⟨⟨j₂, b₂⟩ | b₂ | ⟨l₂, b₂⟩ | c₂⟩ <;>
    simp only [transpose_apply, rawB]
  · cases b₁ <;> cases b₂ <;> simp [eq_comm]
  · by_cases hb : b₂ = b₁
    · subst hb; simp
    · have hb' : b₁ ≠ b₂ := Ne.symm hb
      simp [hb, hb']
  · by_cases hc : c₂ = c₁
    · subst hc; simp
    · have hc' : c₁ ≠ c₂ := Ne.symm hc
      simp [hc, hc']

lemma leadP_add {R : Type*} [CommRing R] {d : ℕ} (z₁ z₂ : VarIdx d → R) (l : Fin (d + 3)) :
    leadP (z₁ + z₂) l = leadP z₁ l + leadP z₂ l := by
  unfold leadP
  split_ifs <;> simp [Pi.add_apply, mul_add]

lemma leadP_smul {R : Type*} [CommRing R] {d : ℕ} (a : R) (z : VarIdx d → R) (l : Fin (d + 3)) :
    leadP (a • z) l = a * leadP z l := by
  unfold leadP
  split_ifs with h
  · simp [Pi.smul_apply, smul_eq_mul]
  · simp [Pi.smul_apply, smul_eq_mul]
    ring

lemma rawHom_zero {R : Type*} [CommRing R] (d : ℕ) :
    rawHom d (0 : VarIdx d → R) = 0 := by
  ext u w
  rcases u with ⟨⟩ | ⟨⟨j₁, b₁⟩ | b₁ | ⟨l₁, b₁⟩ | c₁⟩ <;>
    rcases w with ⟨⟩ | ⟨⟨j₂, b₂⟩ | b₂ | ⟨l₂, b₂⟩ | c₂⟩ <;>
    simp only [rawHom, Matrix.zero_apply, Pi.zero_apply]
  · by_cases hj : j₁ = j₂
    · subst hj; cases b₁ <;> cases b₂ <;> simp
    · simp [hj]
  · by_cases hb : b₁ = b₂
    · subst hb; cases b₁ <;> simp
    · simp [hb]
  · by_cases hl : l₁ = l₂
    · subst hl
      cases b₁ <;> cases b₂ <;> simp [leadP]
    · simp [hl]
  · by_cases hc : c₁ = c₂
    · subst hc; simp
    · simp [hc]

lemma rawHom_add {R : Type*} [CommRing R] (d : ℕ) (z₁ z₂ : VarIdx d → R) :
    rawHom d (z₁ + z₂) = rawHom d z₁ + rawHom d z₂ := by
  ext u w
  rcases u with ⟨⟩ | ⟨⟨j₁, b₁⟩ | b₁ | ⟨l₁, b₁⟩ | c₁⟩ <;>
    rcases w with ⟨⟩ | ⟨⟨j₂, b₂⟩ | b₂ | ⟨l₂, b₂⟩ | c₂⟩ <;>
    simp only [rawHom, Matrix.add_apply, Pi.add_apply, add_zero]
  · by_cases hj : j₁ = j₂
    · subst hj; cases b₁ <;> cases b₂ <;> simp
    · simp [hj]
  · by_cases hb : b₁ = b₂
    · subst hb
      cases b₁
      · simp; ring
      · simp; ring
    · simp [hb]
  · by_cases hl : l₁ = l₂
    · subst hl; cases b₁ <;> cases b₂ <;> simp [leadP_add]
    · simp [hl]
  · by_cases hc : c₁ = c₂
    · subst hc
      simp only [↓reduceIte]
      split_ifs with h0 h1 h2
      · ring
      · ring
      · rw [Finset.sum_add_distrib]; ring
      · ring
    · simp [hc]

lemma rawHom_smul {R : Type*} [CommRing R] (d : ℕ) (a : R) (z : VarIdx d → R) :
    rawHom d (a • z) = a • rawHom d z := by
  ext u w
  rcases u with ⟨⟩ | ⟨⟨j₁, b₁⟩ | b₁ | ⟨l₁, b₁⟩ | c₁⟩ <;>
    rcases w with ⟨⟩ | ⟨⟨j₂, b₂⟩ | b₂ | ⟨l₂, b₂⟩ | c₂⟩ <;>
    simp only [rawHom, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, mul_zero]
  · by_cases hj : j₁ = j₂
    · subst hj; cases b₁ <;> cases b₂ <;> simp
    · simp [hj]
  · by_cases hb : b₁ = b₂
    · subst hb
      cases b₁
      · simp; ring
      · simp
    · simp [hb]
  · by_cases hl : l₁ = l₂
    · subst hl; cases b₁ <;> cases b₂ <;> simp [leadP_smul]
    · simp [hl]
  · by_cases hc : c₁ = c₂
    · subst hc
      simp only [↓reduceIte]
      split_ifs with h0 h1 h2
      · ring
      · ring
      · rw [← Finset.mul_sum]; ring
      · ring
    · simp [hc]

lemma rawHom_sum {R : Type*} [CommRing R] {ι : Type*} (d : ℕ) (s : Finset ι)
    (f : ι → VarIdx d → R) :
    rawHom d (∑ i ∈ s, f i) = ∑ i ∈ s, rawHom d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rawHom_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, rawHom_add, ih, Finset.sum_insert ha]

lemma rawA_map_intCast (d : ℕ) (v : VarIdx d) :
    (rawA d v).map (Int.cast : ℤ → ℝ) = rawHom d (unitVec v : VarIdx d → ℝ) := by
  have hsingle : (fun v' : VarIdx d => ((unitVec v v' : ℤ) : ℝ)) =
      (unitVec v : VarIdx d → ℝ) := by
    ext v'
    unfold unitVec
    split_ifs <;> simp
  ext u w
  rw [Matrix.map_apply, rawA, ← hsingle]
  rcases u with ⟨⟩ | ⟨⟨j₁, b₁⟩ | b₁ | ⟨l₁, b₁⟩ | c₁⟩ <;>
    rcases w with ⟨⟩ | ⟨⟨j₂, b₂⟩ | b₂ | ⟨l₂, b₂⟩ | c₂⟩ <;>
    simp only [rawHom, Int.cast_zero]
  · by_cases hj : j₁ = j₂
    · subst hj; cases b₁ <;> cases b₂ <;> simp
    · simp [hj]
  · by_cases hb : b₁ = b₂
    · subst hb; cases b₁ <;> simp
    · simp [hb]
  · by_cases hl : l₁ = l₂
    · subst hl
      cases b₁ <;> cases b₂ <;> simp [leadP]
    · simp [hl]
  · by_cases hc : c₁ = c₂
    · subst hc
      simp only [↓reduceIte]
      split_ifs <;> simp
    · simp [hc]

lemma rawHom_eq_sum_rawA (d : ℕ) (z : VarIdx d → ℝ) :
    ∑ v : VarIdx d, z v • (rawA d v).map (Int.cast : ℤ → ℝ) = rawHom d z := by
  have hz : z = ∑ v : VarIdx d, z v • (unitVec v : VarIdx d → ℝ) := by
    ext v'
    simp [Finset.sum_apply, unitVec]
  conv_rhs => rw [hz]
  rw [rawHom_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [rawHom_smul, rawA_map_intCast]

/-- The explicit integer semidefinite feasibility problem `compactKhachiyanSDP d`
(`m = 3*(d+2)+5`, `n = 4*(d+2)+7`). -/
noncomputable def compactKhachiyanSDP (d : ℕ) : IntSDP (numVars d) (matDim d) where
  A i := (rawA d ((varEquiv d).symm i)).submatrix (rowEquiv d).symm (rowEquiv d).symm
  B := (rawB d).submatrix (rowEquiv d).symm (rowEquiv d).symm
  symm_A _ := (rawHom_isSymm d _).submatrix _
  symm_B := (rawB_isSymm d).submatrix _

lemma eval_compactKhachiyanSDP_submatrix (d : ℕ) (x : Fin (numVars d) → ℝ) :
    ((compactKhachiyanSDP d).toRealSDP.eval x).submatrix (rowEquiv d) (rowEquiv d) =
      (rawB d).map (Int.cast : ℤ → ℝ) + rawHom d (x ∘ varEquiv d) := by
  ext u w
  simp only [RealSDP.eval, IntSDP.toRealSDP, compactKhachiyanSDP, submatrix_apply,
    Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    Equiv.symm_apply_apply]
  have hsum :
      (∑ i : Fin (numVars d),
          x i • ((rawA d ((varEquiv d).symm i)) u w : ℝ)) =
        (∑ v : VarIdx d,
          x (varEquiv d v) • ((rawA d v).map (Int.cast : ℤ → ℝ) u w)) := by
    rw [← (varEquiv d).sum_comp]
    simp [Matrix.map_apply]
  rw [hsum]
  have hmat := congrFun₂ (rawHom_eq_sum_rawA d (x ∘ varEquiv d)) u w
  simpa [Matrix.sum_apply, Matrix.smul_apply] using congrArg ((rawB d u w : ℝ) + ·) hmat

lemma homEval_compactKhachiyanSDP_submatrix (d : ℕ) (x : Fin (numVars d) → ℝ) :
    ((compactKhachiyanSDP d).toRealSDP.homEval x).submatrix (rowEquiv d) (rowEquiv d) =
      rawHom d (x ∘ varEquiv d) := by
  ext u w
  simp only [RealSDP.homEval, IntSDP.toRealSDP, compactKhachiyanSDP, submatrix_apply,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Equiv.symm_apply_apply]
  have hsum :
      (∑ i : Fin (numVars d),
          x i • ((rawA d ((varEquiv d).symm i)) u w : ℝ)) =
        (∑ v : VarIdx d,
          x (varEquiv d v) • ((rawA d v).map (Int.cast : ℤ → ℝ) u w)) := by
    rw [← (varEquiv d).sum_comp]
    simp [Matrix.map_apply]
  rw [hsum]
  have hmat := congrFun₂ (rawHom_eq_sum_rawA d (x ∘ varEquiv d)) u w
  simpa [Matrix.sum_apply, Matrix.smul_apply] using hmat

private lemma abs_unitVec_le_one {α : Type*} [DecidableEq α] (v v' : α) :
    |(unitVec v v' : ℤ)| ≤ 1 := by
  unfold unitVec
  split_ifs <;> decide

private lemma abs_sum_vS_unitVec_le_one (d : ℕ) (v : VarIdx d) :
    |∑ l : Fin (d + 3), (unitVec v (vS l) : ℤ)| ≤ 1 := by
  rcases v with j | ⟨⟩ | l | l₀ | b
  · have : (∑ l : Fin (d + 3), (unitVec (vX j) (vS l) : ℤ)) = 0 :=
      Finset.sum_eq_zero fun l _ => by simp [unitVec, vX, vS]
    simp [this]
  · have : (∑ l : Fin (d + 3), (unitVec vP0 (vS l) : ℤ)) = 0 :=
      Finset.sum_eq_zero fun l _ => by simp [unitVec, vP0, vS]
    simp [this]
  · have : (∑ l' : Fin (d + 3), (unitVec (vQ l) (vS l') : ℤ)) = 0 :=
      Finset.sum_eq_zero fun l' _ => by simp [unitVec, vQ, vS]
    simp [this]
  · have h1 : (∑ l : Fin (d + 3), (unitVec (vS l₀) (vS l) : ℤ)) = 1 := by
      rw [Finset.sum_eq_single l₀]
      · simp [unitVec]
      · intro l _ hl
        have hne : vS l ≠ vS l₀ := fun h => hl (by simpa [vS] using h)
        simp [unitVec, hne]
      · simp
    rw [h1]
    decide
  · have : (∑ l : Fin (d + 3),
        (unitVec (Sum.inr (Sum.inr (Sum.inr (Sum.inr b)))) (vS l) : ℤ)) = 0 :=
      Finset.sum_eq_zero fun l _ => by simp [unitVec, vS]
    simp [this]

private lemma abs_two_sub_unitVec_le_two {α : Type*} [DecidableEq α] (v a b : α) :
    |2 * (unitVec v a : ℤ) - (unitVec v b : ℤ)| ≤ 2 := by
  unfold unitVec
  split_ifs <;> decide

private lemma abs_sub_unitVec_le_two {α : Type*} [DecidableEq α] (v a b : α) :
    |(unitVec v a : ℤ) - (unitVec v b : ℤ)| ≤ 2 := by
  unfold unitVec
  split_ifs <;> decide

private lemma abs_two_wt_sub_sum_s_le_two (d : ℕ) (v : VarIdx d) :
    |2 * (unitVec v vWt : ℤ) - ∑ l : Fin (d + 3), (unitVec v (vS l) : ℤ)| ≤ 2 := by
  by_cases h : v = vWt
  · subst h
    have hsum : (∑ l : Fin (d + 3), (unitVec (vWt (d := d)) (vS l) : ℤ)) = 0 :=
      Finset.sum_eq_zero fun l _ => by simp [unitVec, vWt, vS]
    rw [hsum]
    simp [unitVec]
  · have hwt : (unitVec v vWt : ℤ) = 0 := by
      unfold unitVec
      split_ifs with h'
      · exact (h h'.symm).elim
      · rfl
    have hs := abs_sum_vS_unitVec_le_one d v
    rw [hwt]
    simpa using hs.trans (by decide : (1 : ℤ) ≤ 2)

/-- Every entry of every constraint matrix `A_i` and constant matrix `B` in
`compactKhachiyanSDP d` has absolute value at most `2` (lying in `{-2, -1, 0, 1, 2}`). -/
theorem compactKhachiyanSDP_entryBound (d : ℕ) :
    (compactKhachiyanSDP d).EntryBound 2 := by
  constructor
  · intro i a b
    dsimp [compactKhachiyanSDP, rawA]
    set v : VarIdx d := (varEquiv d).symm i
    set u : RowIdx d := (rowEquiv d).symm a
    set w : RowIdx d := (rowEquiv d).symm b
    rcases u with ⟨⟩ | ⟨⟨j₁, b₁⟩ | b₁ | ⟨l₁, b₁⟩ | c₁⟩ <;>
      rcases w with ⟨⟩ | ⟨⟨j₂, b₂⟩ | b₂ | ⟨l₂, b₂⟩ | c₂⟩ <;>
      simp only [rawHom]
    · exact (abs_unitVec_le_one v _).trans (by decide)
    · simp
    · simp
    · simp
    · simp
    · simp
    · split_ifs
      · cases b₁ <;> cases b₂
        · exact (abs_unitVec_le_one v _).trans (by decide)
        · exact (abs_unitVec_le_one v _).trans (by decide)
        · exact (abs_unitVec_le_one v _).trans (by decide)
        · simp
      · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · split_ifs
      · cases b₁
        · have h1 := abs_unitVec_le_one v vP0
          rw [abs_mul]
          simpa using mul_le_mul_of_nonneg_left h1 (by decide : (0 : ℤ) ≤ 2)
        · simpa using (abs_unitVec_le_one v vP0).trans (by decide)
      · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · split_ifs
      · cases b₁ <;> cases b₂
        · unfold leadP
          split_ifs with hl0
          · exact (abs_unitVec_le_one v vP0).trans (by decide)
          · have h1 := abs_unitVec_le_one v (vQ ⟨l₁.1 - 1, by omega⟩)
            rw [abs_mul]
            simpa using mul_le_mul_of_nonneg_left h1 (by decide : (0 : ℤ) ≤ 2)
        · exact (abs_unitVec_le_one v _).trans (by decide)
        · exact (abs_unitVec_le_one v _).trans (by decide)
        · exact (abs_unitVec_le_one v _).trans (by decide)
      · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · split_ifs
      · exact abs_two_sub_unitVec_le_two v _ _
      · exact abs_two_sub_unitVec_le_two v _ _
      · exact abs_two_wt_sub_sum_s_le_two d v
      · exact abs_sub_unitVec_le_two v _ _
      · simp
  · intro a b
    dsimp [compactKhachiyanSDP]
    set u : RowIdx d := (rowEquiv d).symm a
    set w : RowIdx d := (rowEquiv d).symm b
    rcases u with ⟨⟩ | ⟨⟨j₁, b₁⟩ | b₁ | ⟨l₁, b₁⟩ | c₁⟩ <;>
      rcases w with ⟨⟩ | ⟨⟨j₂, b₂⟩ | b₂ | ⟨l₂, b₂⟩ | c₂⟩
    · simp [rawB]
    · simp [rawB]
    · simp [rawB]
    · simp [rawB]
    · simp [rawB]
    · cases b₁ <;> simp [rawB]
    · cases b₁ <;> cases b₂
      · simp [rawB]
      · simp [rawB]
      · simp [rawB]
      · dsimp [rawB]; split_ifs <;> norm_num
    · cases b₁ <;> simp [rawB]
    · cases b₁ <;> simp [rawB]
    · cases b₁ <;> simp [rawB]
    · simp [rawB]
    · cases b₂ <;> simp [rawB]
    · dsimp [rawB]; split_ifs <;> cases b₁ <;> norm_num
    · simp [rawB]
    · simp [rawB]
    · simp [rawB]
    · cases b₂ <;> simp [rawB]
    · simp [rawB]
    · simp [rawB]
    · simp [rawB]
    · simp [rawB]
    · cases b₂ <;> simp [rawB]
    · simp [rawB]
    · simp [rawB]
    · dsimp [rawB]; split_ifs <;> norm_num

/-- The `m = 3 * (d + 2) + 5` constraint matrices of `compactKhachiyanSDP d` are linearly
independent over `ℝ`. -/
theorem compactKhachiyanSDP_indep (d : ℕ) :
    (compactKhachiyanSDP d).toRealSDP.Indep := by
  rw [RealSDP.Indep, Fintype.linearIndependent_iff]
  intro g hg
  have hhom : (compactKhachiyanSDP d).toRealSDP.homEval g = 0 := hg
  have hraw : rawHom d (g ∘ varEquiv d) = 0 := by
    rw [← homEval_compactKhachiyanSDP_submatrix, hhom]
    simp
  let z : VarIdx d → ℝ := g ∘ varEquiv d
  have hz : ∀ v : VarIdx d, z v = 0 := by
    have hx0 : z (vX 0) = 0 := by
      have h := congrFun₂ hraw (rB2 (0 : Fin (d + 1)) false) (rB2 (0 : Fin (d + 1)) false)
      simpa [rawHom, rB2, z] using h
    have hx_succ : ∀ j : Fin (d + 1), z (vX j.succ) = 0 := fun j => by
      have h := congrFun₂ hraw (rB2 j false) (rB2 j true)
      simpa [rawHom, rB2, z] using h
    have hxj : ∀ j : Fin (d + 2), z (vX j) = 0 :=
      Fin.cases hx0 hx_succ
    have hp0 : z vP0 = 0 := by
      have h := congrFun₂ hraw (rB3 false) (rB3 false)
      have h2 : 2 * z vP0 = 0 := by simpa [rawHom, rB3, z] using h
      linarith
    have hql : ∀ l : Fin (d + 3), z (vQ l) = 0 := fun l => by
      have h := congrFun₂ hraw (rB4 l false) (rB4 l true)
      simpa [rawHom, rB4, z] using h
    have hsl : ∀ l : Fin (d + 3), z (vS l) = 0 := fun l => by
      have h := congrFun₂ hraw (rB4 l true) (rB4 l true)
      simpa [rawHom, rB4, z] using h
    have hw : z vW = 0 := by
      have h := congrFun₂ hraw (rB5 3) (rB5 3)
      have hsub : z vW - z (vX 0) = 0 := by simpa [rawHom, rB5, z] using h
      linarith
    have hwt : z vWt = 0 := by
      have h := congrFun₂ hraw (rB5 1) (rB5 1)
      have hsub : 2 * z vW - z vWt = 0 := by simpa [rawHom, rB5, z] using h
      linarith
    intro v
    rcases v with j | ⟨⟩ | l | l | b
    · exact hxj j
    · exact hp0
    · exact hql l
    · exact hsl l
    · cases b
      · exact hw
      · exact hwt
  intro i
  have := hz ((varEquiv d).symm i)
  simpa [z] using this

/-- A matrix on `RowIdx d` is block-diagonal with respect to the `1×1` and `2×2` blocks when
all entries linking distinct blocks vanish. -/
def IsRowBlockDiag {d : ℕ} (M : Matrix (RowIdx d) (RowIdx d) ℝ) : Prop :=
  ∀ u w : RowIdx d,
    (match u, w with
      | Sum.inl (), Sum.inl () => True
      | Sum.inr (Sum.inl (j₁, _)), Sum.inr (Sum.inl (j₂, _)) => j₁ = j₂
      | Sum.inr (Sum.inr (Sum.inl b₁)), Sum.inr (Sum.inr (Sum.inl b₂)) => b₁ = b₂
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl (l₁, _)))),
        Sum.inr (Sum.inr (Sum.inr (Sum.inl (l₂, _)))) => l₁ = l₂
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr c₁))),
        Sum.inr (Sum.inr (Sum.inr (Sum.inr c₂))) => c₁ = c₂
      | _, _ => False) ∨ M u w = 0

private lemma quad2_pos_of_det_pos {a b c x y : ℝ} (ha : 0 < a) (hdet : b ^ 2 < a * c)
    (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
  have hid : a * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) =
      (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 := by ring
  by_cases hy : y = 0
  · subst hy
    rcases hxy with hx | hfalse
    · have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
      nlinarith
    · exact (hfalse rfl).elim
  · have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
    have hrhs : 0 < (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 := by
      nlinarith [sq_nonneg (a * x + b * y)]
    nlinarith

private lemma quad2_nonneg_of_det_pos {a b c : ℝ} (ha : 0 < a) (hdet : b ^ 2 < a * c)
    (x y : ℝ) :
    0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · subst hx; subst hy; norm_num
    · exact (quad2_pos_of_det_pos ha hdet (Or.inr hy)).le
  · exact (quad2_pos_of_det_pos ha hdet (Or.inl hx)).le

private lemma rowBlockDiag_mulVec {d : ℕ} {M : Matrix (RowIdx d) (RowIdx d) ℝ}
    (hbd : IsRowBlockDiag M) (x : RowIdx d → ℝ) (u : RowIdx d) :
    (M *ᵥ x) u =
      match u with
      | Sum.inl () => M rB1 rB1 * x rB1
      | Sum.inr (Sum.inl (j, b)) =>
          M (rB2 j b) (rB2 j false) * x (rB2 j false) +
            M (rB2 j b) (rB2 j true) * x (rB2 j true)
      | Sum.inr (Sum.inr (Sum.inl b)) => M (rB3 b) (rB3 b) * x (rB3 b)
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl (l, b)))) =>
          M (rB4 l b) (rB4 l false) * x (rB4 l false) +
            M (rB4 l b) (rB4 l true) * x (rB4 l true)
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr c))) => M (rB5 c) (rB5 c) * x (rB5 c) := by
  simp only [mulVec, dotProduct]
  rcases u with ⟨⟩ | ⟨⟨j, b⟩ | b | ⟨l, b⟩ | c⟩
  · rw [Finset.sum_eq_single rB1]
    · intro w _ hw
      rcases hbd rB1 w with h | h
      · rcases w with ⟨⟩ | _
        · exact (hw rfl).elim
        · exact h.elim
      · simp [h]
    · simp
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : ∑ u' : Unit, M (rB2 j b) (Sum.inl u') * x (Sum.inl u') = 0 :=
      Finset.sum_eq_zero fun u' _ => by
        rcases hbd (rB2 j b) (Sum.inl u') with h | h
        · exact h.elim
        · simp [h]
    have h2 : ∑ p : Fin (d + 1) × Bool, M (rB2 j b) (Sum.inr (Sum.inl p)) *
        x (Sum.inr (Sum.inl p)) =
        M (rB2 j b) (rB2 j false) * x (rB2 j false) +
          M (rB2 j b) (rB2 j true) * x (rB2 j true) := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
      · simp only [Fintype.sum_bool, rB2]
        ring
      · intro j' _ hj'
        have hf : M (rB2 j b) (rB2 j' false) = 0 := by
          rcases hbd (rB2 j b) (rB2 j' false) with h | h
          · exact (hj' h.symm).elim
          · exact h
        have ht : M (rB2 j b) (rB2 j' true) = 0 := by
          rcases hbd (rB2 j b) (rB2 j' true) with h | h
          · exact (hj' h.symm).elim
          · exact h
        simp only [Fintype.sum_bool]
        change M (rB2 j b) (rB2 j' true) * _ + M (rB2 j b) (rB2 j' false) * _ = 0
        simp [hf, ht]
      · simp
    have h3 : ∑ b' : Bool, M (rB2 j b) (Sum.inr (Sum.inr (Sum.inl b'))) *
        x (Sum.inr (Sum.inr (Sum.inl b'))) = 0 :=
      Finset.sum_eq_zero fun b' _ => by
        rcases hbd (rB2 j b) (rB3 b') with h | h
        · exact h.elim
        · exact mul_eq_zero_of_left h _
    have h4 : ∑ p : Fin (d + 3) × Bool, M (rB2 j b) (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) *
        x (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) = 0 :=
      Finset.sum_eq_zero fun p _ => by
        rcases hbd (rB2 j b) (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) with h | h
        · exact h.elim
        · simp [h]
    have h5 : ∑ c : Fin 4, M (rB2 j b) (Sum.inr (Sum.inr (Sum.inr (Sum.inr c)))) *
        x (Sum.inr (Sum.inr (Sum.inr (Sum.inr c)))) = 0 :=
      Finset.sum_eq_zero fun c _ => by
        rcases hbd (rB2 j b) (rB5 c) with h | h
        · exact h.elim
        · exact mul_eq_zero_of_left h _
    change (∑ u' : Unit, M (rB2 j b) (Sum.inl u') * x (Sum.inl u')) +
        ((∑ p : Fin (d + 1) × Bool, M (rB2 j b) (Sum.inr (Sum.inl p)) *
            x (Sum.inr (Sum.inl p))) +
          ((∑ b' : Bool, M (rB2 j b) (Sum.inr (Sum.inr (Sum.inl b'))) *
              x (Sum.inr (Sum.inr (Sum.inl b')))) +
            ((∑ p : Fin (d + 3) × Bool, M (rB2 j b) (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) *
                x (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))) +
              (∑ c : Fin 4, M (rB2 j b) (Sum.inr (Sum.inr (Sum.inr (Sum.inr c)))) *
                x (Sum.inr (Sum.inr (Sum.inr (Sum.inr c)))))))) = _
    rw [h1, h2, h3, h4, h5]
    ring
  · rw [Finset.sum_eq_single (rB3 b)]
    · intro w _ hw
      rcases hbd (rB3 b) w with h | h
      · rcases w with _ | ⟨_ | b' | _ | _⟩
        · exact h.elim
        · exact h.elim
        · exact (hw (by simpa [rB3] using h.symm)).elim
        · exact h.elim
        · exact h.elim
      · simp [h]
    · simp
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : ∑ u' : Unit, M (rB4 l b) (Sum.inl u') * x (Sum.inl u') = 0 :=
      Finset.sum_eq_zero fun u' _ => by
        rcases hbd (rB4 l b) (Sum.inl u') with h | h
        · exact h.elim
        · simp [h]
    have h2 : ∑ p : Fin (d + 1) × Bool, M (rB4 l b) (Sum.inr (Sum.inl p)) *
        x (Sum.inr (Sum.inl p)) = 0 :=
      Finset.sum_eq_zero fun p _ => by
        rcases hbd (rB4 l b) (Sum.inr (Sum.inl p)) with h | h
        · exact h.elim
        · simp [h]
    have h3 : ∑ b' : Bool, M (rB4 l b) (Sum.inr (Sum.inr (Sum.inl b'))) *
        x (Sum.inr (Sum.inr (Sum.inl b'))) = 0 :=
      Finset.sum_eq_zero fun b' _ => by
        rcases hbd (rB4 l b) (rB3 b') with h | h
        · exact h.elim
        · exact mul_eq_zero_of_left h _
    have h4 : ∑ p : Fin (d + 3) × Bool, M (rB4 l b) (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) *
        x (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) =
        M (rB4 l b) (rB4 l false) * x (rB4 l false) +
          M (rB4 l b) (rB4 l true) * x (rB4 l true) := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single l]
      · simp only [Fintype.sum_bool, rB4]
        ring
      · intro l' _ hl'
        have hf : M (rB4 l b) (rB4 l' false) = 0 := by
          rcases hbd (rB4 l b) (rB4 l' false) with h | h
          · exact (hl' h.symm).elim
          · exact h
        have ht : M (rB4 l b) (rB4 l' true) = 0 := by
          rcases hbd (rB4 l b) (rB4 l' true) with h | h
          · exact (hl' h.symm).elim
          · exact h
        simp only [Fintype.sum_bool]
        change M (rB4 l b) (rB4 l' true) * _ + M (rB4 l b) (rB4 l' false) * _ = 0
        simp [hf, ht]
      · simp
    have h5 : ∑ c : Fin 4, M (rB4 l b) (Sum.inr (Sum.inr (Sum.inr (Sum.inr c)))) *
        x (Sum.inr (Sum.inr (Sum.inr (Sum.inr c)))) = 0 :=
      Finset.sum_eq_zero fun c _ => by
        rcases hbd (rB4 l b) (rB5 c) with h | h
        · exact h.elim
        · exact mul_eq_zero_of_left h _
    change (∑ u' : Unit, M (rB4 l b) (Sum.inl u') * x (Sum.inl u')) +
        ((∑ p : Fin (d + 1) × Bool, M (rB4 l b) (Sum.inr (Sum.inl p)) *
            x (Sum.inr (Sum.inl p))) +
          ((∑ b' : Bool, M (rB4 l b) (Sum.inr (Sum.inr (Sum.inl b'))) *
              x (Sum.inr (Sum.inr (Sum.inl b')))) +
            ((∑ p : Fin (d + 3) × Bool, M (rB4 l b) (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) *
                x (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))) +
              (∑ c : Fin 4, M (rB4 l b) (Sum.inr (Sum.inr (Sum.inr (Sum.inr c)))) *
                x (Sum.inr (Sum.inr (Sum.inr (Sum.inr c)))))))) = _
    rw [h1, h2, h3, h4, h5]
    ring
  · rw [Finset.sum_eq_single (rB5 c)]
    · intro w _ hw
      rcases hbd (rB5 c) w with h | h
      · rcases w with _ | ⟨_ | _ | _ | c'⟩
        · exact h.elim
        · exact h.elim
        · exact h.elim
        · exact h.elim
        · exact (hw (by simpa [rB5] using h.symm)).elim
      · simp [h]
    · simp

private lemma rowBlockDiag_quad_eq {d : ℕ} {M : Matrix (RowIdx d) (RowIdx d) ℝ}
    (hsymm : M.IsSymm) (hbd : IsRowBlockDiag M) (x : RowIdx d → ℝ) :
    star x ⬝ᵥ (M *ᵥ x) =
      M rB1 rB1 * (x rB1) ^ 2 +
      (∑ j : Fin (d + 1),
        (M (rB2 j false) (rB2 j false) * (x (rB2 j false)) ^ 2 +
          2 * M (rB2 j false) (rB2 j true) * x (rB2 j false) * x (rB2 j true) +
          M (rB2 j true) (rB2 j true) * (x (rB2 j true)) ^ 2)) +
      (∑ b : Bool, M (rB3 b) (rB3 b) * (x (rB3 b)) ^ 2) +
      (∑ l : Fin (d + 3),
        (M (rB4 l false) (rB4 l false) * (x (rB4 l false)) ^ 2 +
          2 * M (rB4 l false) (rB4 l true) * x (rB4 l false) * x (rB4 l true) +
          M (rB4 l true) (rB4 l true) * (x (rB4 l true)) ^ 2)) +
      (∑ c : Fin 4, M (rB5 c) (rB5 c) * (x (rB5 c)) ^ 2) := by
  simp only [dotProduct, Pi.star_apply, star_trivial]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hs1 : ∑ u : Unit, x (Sum.inl u) * (M *ᵥ x) (Sum.inl u) = M rB1 rB1 * (x rB1) ^ 2 := by
    simp [rowBlockDiag_mulVec hbd x, rB1]; ring
  have hs2 : ∑ p : Fin (d + 1) × Bool, x (Sum.inr (Sum.inl p)) * (M *ᵥ x) (Sum.inr (Sum.inl p)) =
      ∑ j : Fin (d + 1),
        (M (rB2 j false) (rB2 j false) * (x (rB2 j false)) ^ 2 +
          2 * M (rB2 j false) (rB2 j true) * x (rB2 j false) * x (rB2 j true) +
          M (rB2 j true) (rB2 j true) * (x (rB2 j true)) ^ 2) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsymm_j : M (rB2 j true) (rB2 j false) = M (rB2 j false) (rB2 j true) :=
      hsymm.apply (rB2 j false) (rB2 j true)
    rw [Fintype.sum_bool]
    change x (rB2 j true) * (M *ᵥ x) (rB2 j true) +
        x (rB2 j false) * (M *ᵥ x) (rB2 j false) = _
    rw [rowBlockDiag_mulVec hbd x (rB2 j true), rowBlockDiag_mulVec hbd x (rB2 j false)]
    dsimp [rB2] at hsymm_j ⊢
    rw [hsymm_j]
    ring
  have hs3 : ∑ b : Bool, x (Sum.inr (Sum.inr (Sum.inl b))) *
      (M *ᵥ x) (Sum.inr (Sum.inr (Sum.inl b))) =
      ∑ b : Bool, M (rB3 b) (rB3 b) * (x (rB3 b)) ^ 2 := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [rowBlockDiag_mulVec hbd x (rB3 b)]
    dsimp [rB3]
    ring
  have hs4 : ∑ p : Fin (d + 3) × Bool,
      x (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) *
        (M *ᵥ x) (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) =
      ∑ l : Fin (d + 3),
        (M (rB4 l false) (rB4 l false) * (x (rB4 l false)) ^ 2 +
          2 * M (rB4 l false) (rB4 l true) * x (rB4 l false) * x (rB4 l true) +
          M (rB4 l true) (rB4 l true) * (x (rB4 l true)) ^ 2) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hsymm_l : M (rB4 l true) (rB4 l false) = M (rB4 l false) (rB4 l true) :=
      hsymm.apply (rB4 l false) (rB4 l true)
    rw [Fintype.sum_bool]
    change x (rB4 l true) * (M *ᵥ x) (rB4 l true) +
        x (rB4 l false) * (M *ᵥ x) (rB4 l false) = _
    rw [rowBlockDiag_mulVec hbd x (rB4 l true), rowBlockDiag_mulVec hbd x (rB4 l false)]
    dsimp [rB4] at hsymm_l ⊢
    rw [hsymm_l]
    ring
  have hs5 : ∑ c : Fin 4, x (Sum.inr (Sum.inr (Sum.inr (Sum.inr c)))) *
      (M *ᵥ x) (Sum.inr (Sum.inr (Sum.inr (Sum.inr c)))) =
      ∑ c : Fin 4, M (rB5 c) (rB5 c) * (x (rB5 c)) ^ 2 := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [rowBlockDiag_mulVec hbd x (rB5 c)]
    dsimp [rB5]
    ring
  rw [hs1, hs2, hs3, hs4, hs5]
  ring

/-- Sylvester criterion for `1×1` and `2×2` block-diagonal symmetric matrices on `RowIdx d`. -/
lemma posDef_of_rowBlockDiag {d : ℕ} {M : Matrix (RowIdx d) (RowIdx d) ℝ}
    (hsymm : M.IsSymm) (hbd : IsRowBlockDiag M)
    (hb1 : 0 < M rB1 rB1)
    (hb2 : ∀ j : Fin (d + 1),
      0 < M (rB2 j false) (rB2 j false) ∧
        (M (rB2 j false) (rB2 j true)) ^ 2 <
          M (rB2 j false) (rB2 j false) * M (rB2 j true) (rB2 j true))
    (hb3 : ∀ b : Bool, 0 < M (rB3 b) (rB3 b))
    (hb4 : ∀ l : Fin (d + 3),
      0 < M (rB4 l false) (rB4 l false) ∧
        (M (rB4 l false) (rB4 l true)) ^ 2 <
          M (rB4 l false) (rB4 l false) * M (rB4 l true) (rB4 l true))
    (hb5 : ∀ c : Fin 4, 0 < M (rB5 c) (rB5 c)) :
    M.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (by simpa [isHermitian_iff_isSymm] using hsymm) ?_
  intro x hx
  rw [rowBlockDiag_quad_eq hsymm hbd x]
  have h1_nn : 0 ≤ M rB1 rB1 * (x rB1) ^ 2 := mul_nonneg hb1.le (sq_nonneg _)
  have h2_nn : ∀ j : Fin (d + 1),
      0 ≤ M (rB2 j false) (rB2 j false) * (x (rB2 j false)) ^ 2 +
        2 * M (rB2 j false) (rB2 j true) * x (rB2 j false) * x (rB2 j true) +
        M (rB2 j true) (rB2 j true) * (x (rB2 j true)) ^ 2 :=
    fun j => quad2_nonneg_of_det_pos (hb2 j).1 (hb2 j).2 _ _
  have h3_nn : ∀ b : Bool, 0 ≤ M (rB3 b) (rB3 b) * (x (rB3 b)) ^ 2 :=
    fun b => mul_nonneg (hb3 b).le (sq_nonneg _)
  have h4_nn : ∀ l : Fin (d + 3),
      0 ≤ M (rB4 l false) (rB4 l false) * (x (rB4 l false)) ^ 2 +
        2 * M (rB4 l false) (rB4 l true) * x (rB4 l false) * x (rB4 l true) +
        M (rB4 l true) (rB4 l true) * (x (rB4 l true)) ^ 2 :=
    fun l => quad2_nonneg_of_det_pos (hb4 l).1 (hb4 l).2 _ _
  have h5_nn : ∀ c : Fin 4, 0 ≤ M (rB5 c) (rB5 c) * (x (rB5 c)) ^ 2 :=
    fun c => mul_nonneg (hb5 c).le (sq_nonneg _)
  have hs2_nn : 0 ≤ ∑ j : Fin (d + 1),
      (M (rB2 j false) (rB2 j false) * (x (rB2 j false)) ^ 2 +
        2 * M (rB2 j false) (rB2 j true) * x (rB2 j false) * x (rB2 j true) +
        M (rB2 j true) (rB2 j true) * (x (rB2 j true)) ^ 2) :=
    Finset.sum_nonneg fun j _ => h2_nn j
  have hs3_nn : 0 ≤ ∑ b : Bool, M (rB3 b) (rB3 b) * (x (rB3 b)) ^ 2 :=
    Finset.sum_nonneg fun b _ => h3_nn b
  have hs4_nn : 0 ≤ ∑ l : Fin (d + 3),
      (M (rB4 l false) (rB4 l false) * (x (rB4 l false)) ^ 2 +
        2 * M (rB4 l false) (rB4 l true) * x (rB4 l false) * x (rB4 l true) +
        M (rB4 l true) (rB4 l true) * (x (rB4 l true)) ^ 2) :=
    Finset.sum_nonneg fun l _ => h4_nn l
  have hs5_nn : 0 ≤ ∑ c : Fin 4, M (rB5 c) (rB5 c) * (x (rB5 c)) ^ 2 :=
    Finset.sum_nonneg fun c _ => h5_nn c
  obtain ⟨u, hu⟩ : ∃ u : RowIdx d, x u ≠ 0 := Function.ne_iff.mp hx
  rcases u with ⟨⟩ | ⟨⟨j, b⟩ | b | ⟨l, b⟩ | c⟩
  · have hp : 0 < M rB1 rB1 * (x rB1) ^ 2 := mul_pos hb1 (sq_pos_of_ne_zero hu)
    linarith
  · have hxy : x (rB2 j false) ≠ 0 ∨ x (rB2 j true) ≠ 0 := by
      cases b
      · exact Or.inl hu
      · exact Or.inr hu
    have hp := quad2_pos_of_det_pos (hb2 j).1 (hb2 j).2 hxy
    have hsum_pos : 0 < ∑ j' : Fin (d + 1),
        (M (rB2 j' false) (rB2 j' false) * (x (rB2 j' false)) ^ 2 +
          2 * M (rB2 j' false) (rB2 j' true) * x (rB2 j' false) * x (rB2 j' true) +
          M (rB2 j' true) (rB2 j' true) * (x (rB2 j' true)) ^ 2) :=
      lt_of_lt_of_le hp (Finset.single_le_sum (fun j' _ => h2_nn j') (Finset.mem_univ j))
    linarith
  · have hp : 0 < M (rB3 b) (rB3 b) * (x (rB3 b)) ^ 2 := mul_pos (hb3 b) (sq_pos_of_ne_zero hu)
    have hsum_pos : 0 < ∑ b' : Bool, M (rB3 b') (rB3 b') * (x (rB3 b')) ^ 2 :=
      lt_of_lt_of_le hp (Finset.single_le_sum (fun b' _ => h3_nn b') (Finset.mem_univ b))
    linarith
  · have hxy : x (rB4 l false) ≠ 0 ∨ x (rB4 l true) ≠ 0 := by
      cases b
      · exact Or.inl hu
      · exact Or.inr hu
    have hp := quad2_pos_of_det_pos (hb4 l).1 (hb4 l).2 hxy
    have hsum_pos : 0 < ∑ l' : Fin (d + 3),
        (M (rB4 l' false) (rB4 l' false) * (x (rB4 l' false)) ^ 2 +
          2 * M (rB4 l' false) (rB4 l' true) * x (rB4 l' false) * x (rB4 l' true) +
          M (rB4 l' true) (rB4 l' true) * (x (rB4 l' true)) ^ 2) :=
      lt_of_lt_of_le hp (Finset.single_le_sum (fun l' _ => h4_nn l') (Finset.mem_univ l))
    linarith
  · have hp : 0 < M (rB5 c) (rB5 c) * (x (rB5 c)) ^ 2 := mul_pos (hb5 c) (sq_pos_of_ne_zero hu)
    have hsum_pos : 0 < ∑ c' : Fin 4, M (rB5 c') (rB5 c') * (x (rB5 c')) ^ 2 :=
      lt_of_lt_of_le hp (Finset.single_le_sum (fun c' _ => h5_nn c') (Finset.mem_univ c))
    linarith

end TruthMines.ExactSdpFeasibility
