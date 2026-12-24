/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Real.Sqrt
public import TruthMines.Results.PauliOneNormAmplification.Statement

/-!
# `n`-Qubit Pauli Tensor Algebra, Stabilizer Tableaux, and Pauli-1-Norm Rounding

Internal algebraic infrastructure proving `Claim.pauliOneNorm_stabilizer_rounding` and supplying
the constructive stabilizer-destabilizer tableau characterization used by the `PromiseNP`
verifier.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.PauliOneNormAmplification

open scoped BigOperators Matrix ComplexOrder
open TruthMines.Core

/-! ## 1. Single-Qubit Pauli Multiplication, Phase, and Symplectic Parity -/

/-- Unsigned single-qubit Pauli multiplication (`Fin 4` as the Klein 4-group `ℤ₂ × ℤ₂`). -/
def pauliMul (a b : Fin 4) : Fin 4 :=
  if a = 0 then b
  else if b = 0 then a
  else if a = b then 0
  else if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then 3
  else if (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then 1
  else 2

/-- `ℤ₄` phase exponent `θ ∈ {0, 1, 2, 3}` in `pauliMatrix a * pauliMatrix b = i^θ • pauliMatrix (pauliMul a b)`. -/
def pauliPhase (a b : Fin 4) : Fin 4 :=
  if a = 0 ∨ b = 0 ∨ a = b then 0
  else if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then 1
  else 3

/-- Single-qubit anti-commutation indicator (`true` iff `a, b ∈ {X, Y, Z}` are distinct). -/
def pauliAntiComm (a b : Fin 4) : Bool :=
  (a != 0) && (b != 0) && (a != b)

/-- Fourth roots of unity `{1, i, -1, -i}` indexed by `Fin 4`. -/
def z4ToComplex (θ : Fin 4) : ℂ :=
  Complex.I ^ θ.val

lemma z4ToComplex_mod (m : ℕ) :
    Complex.I ^ m = z4ToComplex ⟨m % 4, Nat.mod_lt _ (by decide)⟩ := by
  dsimp [z4ToComplex]
  conv_lhs => rw [← Nat.div_add_mod m 4]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

lemma z4ToComplex_add (θ₁ θ₂ : Fin 4) :
    z4ToComplex θ₁ * z4ToComplex θ₂ =
      z4ToComplex ⟨(θ₁.val + θ₂.val) % 4, Nat.mod_lt _ (by decide)⟩ := by
  dsimp [z4ToComplex]
  rw [← pow_add]
  exact z4ToComplex_mod (θ₁.val + θ₂.val)

lemma pauliMul_zero_left (a : Fin 4) : pauliMul 0 a = a := by
  fin_cases a <;> decide

lemma pauliMul_zero_right (a : Fin 4) : pauliMul a 0 = a := by
  fin_cases a <;> decide

lemma pauliMul_self (a : Fin 4) : pauliMul a a = 0 := by
  fin_cases a <;> decide

lemma pauliMul_comm (a b : Fin 4) : pauliMul a b = pauliMul b a := by
  fin_cases a <;> fin_cases b <;> decide

lemma pauliMul_assoc (a b c : Fin 4) :
    pauliMul (pauliMul a b) c = pauliMul a (pauliMul b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

lemma pauliPhase_zero_left (a : Fin 4) : pauliPhase 0 a = 0 := by
  fin_cases a <;> decide

lemma pauliPhase_zero_right (a : Fin 4) : pauliPhase a 0 = 0 := by
  fin_cases a <;> decide

lemma pauliAntiComm_symm (a b : Fin 4) : pauliAntiComm a b = pauliAntiComm b a := by
  fin_cases a <;> fin_cases b <;> decide

lemma pauliAntiComm_self (a : Fin 4) : pauliAntiComm a a = false := by
  fin_cases a <;> decide

lemma pauliAntiComm_zero_left (a : Fin 4) : pauliAntiComm 0 a = false := by
  fin_cases a <;> decide

lemma pauliAntiComm_zero_right (a : Fin 4) : pauliAntiComm a 0 = false := by
  fin_cases a <;> decide

lemma pauliAntiComm_pauliMul_left (a b c : Fin 4) :
    pauliAntiComm (pauliMul a b) c = xor (pauliAntiComm a c) (pauliAntiComm b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

lemma pauliMatrix_mul (a b : Fin 4) :
    pauliMatrix a * pauliMatrix b = z4ToComplex (pauliPhase a b) • pauliMatrix (pauliMul a b) := by
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [pauliMatrix, pauliMul, pauliPhase, z4ToComplex, Matrix.mul_apply,
      Fin.sum_univ_two, Complex.I_mul_I, pow_succ]

lemma pauliMatrix_comm_rel (a b : Fin 4) :
    pauliMatrix a * pauliMatrix b =
      (if pauliAntiComm a b then (-1 : ℂ) else 1) • (pauliMatrix b * pauliMatrix a) := by
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [pauliMatrix, pauliAntiComm, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

lemma pauliMatrix_completeness (b₁ b₂ c₁ c₂ : Fin 2) :
    ∑ a : Fin 4, pauliMatrix a b₁ b₂ * pauliMatrix a c₁ c₂ =
      if b₁ = c₂ ∧ b₂ = c₁ then (2 : ℂ) else 0 := by
  fin_cases b₁ <;> fin_cases b₂ <;> fin_cases c₁ <;> fin_cases c₂ <;>
    norm_num [pauliMatrix, Fin.sum_univ_four, Complex.I_mul_I]

/-! ## 2. `n`-Qubit `PauliString` Group Structure, Commutation, and Matrix Completeness -/

/-- The `n`-qubit identity Pauli label `0^n` (`I^{⊗ n}`). -/
def pauliStringZero (n : ℕ) : PauliString n := fun _ => 0

/-- Componentwise unsigned multiplication on `PauliString n`. -/
def pauliStringMul {n : ℕ} (P Q : PauliString n) : PauliString n :=
  fun j => pauliMul (P j) (Q j)

/-- Total `ℤ₄` phase exponent of `pauliStringMatrix P * pauliStringMatrix Q`. -/
def pauliStringPhase {n : ℕ} (P Q : PauliString n) : Fin 4 :=
  ⟨(∑ j : Fin n, (pauliPhase (P j) (Q j)).val) % 4, Nat.mod_lt _ (by decide)⟩

/-- Number of qubits on which `P` and `Q` anti-commute. -/
def symplecticWeight {n : ℕ} (P Q : PauliString n) : ℕ :=
  (Finset.univ.filter fun j : Fin n => pauliAntiComm (P j) (Q j)).card

/-- Pairwise commutation check (`true` iff `P` and `Q` anti-commute on an even number of qubits). -/
def pauliCommutes {n : ℕ} (P Q : PauliString n) : Bool :=
  symplecticWeight P Q % 2 == 0

lemma pauliStringMul_zero_left {n : ℕ} (P : PauliString n) :
    pauliStringMul (pauliStringZero n) P = P := by
  funext j; exact pauliMul_zero_left (P j)

lemma pauliStringMul_zero_right {n : ℕ} (P : PauliString n) :
    pauliStringMul P (pauliStringZero n) = P := by
  funext j; exact pauliMul_zero_right (P j)

lemma pauliStringMul_self {n : ℕ} (P : PauliString n) :
    pauliStringMul P P = pauliStringZero n := by
  funext j; exact pauliMul_self (P j)

lemma pauliStringMul_comm {n : ℕ} (P Q : PauliString n) :
    pauliStringMul P Q = pauliStringMul Q P := by
  funext j; exact pauliMul_comm (P j) (Q j)

lemma pauliStringMul_assoc {n : ℕ} (P Q R : PauliString n) :
    pauliStringMul (pauliStringMul P Q) R = pauliStringMul P (pauliStringMul Q R) := by
  funext j; exact pauliMul_assoc (P j) (Q j) (R j)

lemma pauliStringMul_cancel_left {n : ℕ} (P Q : PauliString n) :
    pauliStringMul P (pauliStringMul P Q) = Q := by
  rw [← pauliStringMul_assoc, pauliStringMul_self, pauliStringMul_zero_left]

lemma pauliCommutes_symm {n : ℕ} (P Q : PauliString n) :
    pauliCommutes P Q = pauliCommutes Q P := by
  have hsw : symplecticWeight P Q = symplecticWeight Q P := by
    unfold symplecticWeight
    congr 1; ext j; simp [pauliAntiComm_symm]
  simp [pauliCommutes, hsw]

lemma pauliCommutes_self {n : ℕ} (P : PauliString n) :
    pauliCommutes P P = true := by
  unfold pauliCommutes symplecticWeight
  simp [pauliAntiComm_self]

lemma pauliCommutes_zero_left {n : ℕ} (P : PauliString n) :
    pauliCommutes (pauliStringZero n) P = true := by
  unfold pauliCommutes symplecticWeight pauliStringZero
  simp [pauliAntiComm_zero_left]

lemma pauliCommutes_zero_right {n : ℕ} (P : PauliString n) :
    pauliCommutes P (pauliStringZero n) = true := by
  rw [pauliCommutes_symm]; exact pauliCommutes_zero_left P

/-- Symplectic parity homomorphism: anti-commutation with `R` is linear over `pauliStringMul`. -/
lemma not_pauliCommutes_mul_left {n : ℕ} (P Q R : PauliString n) :
    (!pauliCommutes (pauliStringMul P Q) R) =
      xor (!pauliCommutes P R) (!pauliCommutes Q R) := by
  let A : Finset (Fin n) := Finset.univ.filter fun j => pauliAntiComm (P j) (R j)
  let B : Finset (Fin n) := Finset.univ.filter fun j => pauliAntiComm (Q j) (R j)
  let C : Finset (Fin n) := Finset.univ.filter fun j => pauliAntiComm (pauliMul (P j) (Q j)) (R j)
  have hC : C = (A \ B) ∪ (B \ A) := by
    ext j
    simp only [A, B, C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_sdiff, pauliAntiComm_pauliMul_left]
    cases pauliAntiComm (P j) (R j) <;> cases pauliAntiComm (Q j) (R j) <;> decide
  have hdisj : Disjoint (A \ B) (B \ A) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  have hcardC : C.card + 2 * (A ∩ B).card = A.card + B.card := by
    rw [hC, Finset.card_union_of_disjoint hdisj]
    have hA : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
    have hB : (B \ A).card + (B ∩ A).card = B.card := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm B A] at hB
    omega
  have hmod : C.card % 2 = (A.card + B.card) % 2 := by omega
  change (!(C.card % 2 == 0)) = xor (!(A.card % 2 == 0)) (!(B.card % 2 == 0))
  rcases Nat.mod_two_eq_zero_or_one A.card with hA | hA <;>
    rcases Nat.mod_two_eq_zero_or_one B.card with hB | hB
  · have : C.card % 2 = 0 := by omega
    simp [hA, hB, this]
  · have : C.card % 2 = 1 := by omega
    simp [hA, hB, this]
  · have : C.card % 2 = 1 := by omega
    simp [hA, hB, this]
  · have : C.card % 2 = 0 := by omega
    simp [hA, hB, this]

lemma pauliStringMatrix_zero (n : ℕ) :
    pauliStringMatrix (pauliStringZero n) = (1 : Matrix (QubitBasis n) (QubitBasis n) ℂ) := by
  ext x y
  simp only [pauliStringMatrix, pauliStringZero, Matrix.of_apply, pauliMatrix_zero,
    Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have ⟨j, hj⟩ : ∃ j : Fin n, x j ≠ y j := Function.ne_iff.mp hxy
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

lemma pauliStringMatrix_conjTranspose {n : ℕ} (P : PauliString n) :
    (pauliStringMatrix P)ᴴ = pauliStringMatrix P := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pauliStringMatrix, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h := congrFun (congrFun (pauliMatrix_conjTranspose (P j)) (x j)) (y j)
  simpa [Matrix.conjTranspose_apply] using h

lemma pauliStringMatrix_mul_apply {n : ℕ} (P Q : PauliString n) (x z : QubitBasis n) :
    (pauliStringMatrix P * pauliStringMatrix Q) x z =
      ∏ j : Fin n, (pauliMatrix (P j) * pauliMatrix (Q j)) (x j) (z j) := by
  simp only [Matrix.mul_apply, pauliStringMatrix, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib]

lemma pauliStringMatrix_mul {n : ℕ} (P Q : PauliString n) :
    pauliStringMatrix P * pauliStringMatrix Q =
      z4ToComplex (pauliStringPhase P Q) • pauliStringMatrix (pauliStringMul P Q) := by
  ext x z
  rw [pauliStringMatrix_mul_apply]
  simp only [pauliMatrix_mul, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  congr 1
  dsimp [z4ToComplex, pauliStringPhase]
  rw [Finset.prod_pow_eq_pow_sum, z4ToComplex_mod]
  rfl

lemma pauliStringMatrix_sq {n : ℕ} (P : PauliString n) :
    pauliStringMatrix P * pauliStringMatrix P = 1 := by
  ext x z
  rw [pauliStringMatrix_mul_apply]
  simp only [pauliMatrix_sq]
  have h0 := congrFun (congrFun (pauliStringMatrix_zero n) x) z
  simpa [pauliStringMatrix, pauliStringZero, pauliMatrix_zero] using h0

lemma pauliStringMatrix_comm_rel {n : ℕ} (P Q : PauliString n) :
    pauliStringMatrix P * pauliStringMatrix Q =
      (if pauliCommutes P Q then (1 : ℂ) else -1) •
        (pauliStringMatrix Q * pauliStringMatrix P) := by
  ext x z
  rw [pauliStringMatrix_mul_apply, Matrix.smul_apply, pauliStringMatrix_mul_apply, smul_eq_mul]
  have hpoint :
      (∏ j : Fin n, (pauliMatrix (P j) * pauliMatrix (Q j)) (x j) (z j)) =
        (∏ j : Fin n, if pauliAntiComm (P j) (Q j) then (-1 : ℂ) else 1) *
          (∏ j : Fin n, (pauliMatrix (Q j) * pauliMatrix (P j)) (x j) (z j)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [pauliMatrix_comm_rel (P j) (Q j), Matrix.smul_apply, smul_eq_mul]
  rw [hpoint]
  congr 1
  have hprod :
      (∏ j : Fin n, if pauliAntiComm (P j) (Q j) then (-1 : ℂ) else 1) =
        (-1 : ℂ) ^ symplecticWeight P Q := by
    unfold symplecticWeight
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun j : Fin n => pauliAntiComm (P j) (Q j))]
    have h1 : (∏ j ∈ Finset.univ.filter (fun j : Fin n => pauliAntiComm (P j) (Q j)),
        if pauliAntiComm (P j) (Q j) then (-1 : ℂ) else 1) =
        (-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n => pauliAntiComm (P j) (Q j)).card := by
      refine (Finset.prod_congr rfl fun j hj => ?_).trans (Finset.prod_const (-1 : ℂ))
      simp [(Finset.mem_filter.mp hj).2]
    have h2 : (∏ j ∈ Finset.univ.filter (fun j : Fin n => ¬(pauliAntiComm (P j) (Q j) = true)),
        if pauliAntiComm (P j) (Q j) then (-1 : ℂ) else 1) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have hnot := (Finset.mem_filter.mp hj).2
      simp [hnot]
    rw [h1, h2, mul_one]
  rw [hprod]
  unfold pauliCommutes
  rw [← Nat.div_add_mod (symplecticWeight P Q) 2, pow_add, pow_mul]
  have hsq : (-1 : ℂ) ^ 2 = 1 := by norm_num
  rw [hsq, one_pow, one_mul]
  rcases Nat.mod_two_eq_zero_or_one (symplecticWeight P Q) with hm | hm <;> simp [hm]

lemma pauliStringMatrix_trace {n : ℕ} (P : PauliString n) :
    (pauliStringMatrix P).trace = if P = pauliStringZero n then (2 : ℂ) ^ n else 0 := by
  have htr : (pauliStringMatrix P).trace = ∏ j : Fin n, (pauliMatrix (P j)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, pauliStringMatrix, Matrix.of_apply]
    exact (Fintype.prod_sum fun j b => pauliMatrix (P j) b b).symm
  rw [htr]
  by_cases hP : P = pauliStringZero n
  · subst hP
    simp [pauliStringZero, pauliMatrix_zero, Matrix.trace]
  · simp only [hP, ↓reduceIte]
    have ⟨j, hj⟩ : ∃ j : Fin n, P j ≠ 0 := Function.ne_iff.mp hP
    exact Finset.prod_eq_zero (Finset.mem_univ j) (pauliMatrix_trace_of_ne_zero hj)

lemma pauliPhase_self (a : Fin 4) : pauliPhase a a = 0 := by
  fin_cases a <;> decide

lemma pauliStringMatrix_trace_mul {n : ℕ} (P Q : PauliString n) :
    (pauliStringMatrix P * pauliStringMatrix Q).trace =
      if P = Q then (2 : ℂ) ^ n else 0 := by
  rw [pauliStringMatrix_mul, Matrix.trace_smul, pauliStringMatrix_trace, smul_eq_mul]
  by_cases hPQ : P = Q
  · subst hPQ
    have hself : pauliStringMul P P = pauliStringZero n := pauliStringMul_self P
    have hph : pauliStringPhase P P = 0 := by
      unfold pauliStringPhase
      simp [pauliPhase_self]
    simp [hself, hph, z4ToComplex]
  · have hne : pauliStringMul P Q ≠ pauliStringZero n := by
      intro heq
      apply hPQ
      calc P = pauliStringMul P (pauliStringZero n) := (pauliStringMul_zero_right P).symm
        _ = pauliStringMul P (pauliStringMul P Q) := by rw [heq]
        _ = Q := pauliStringMul_cancel_left P Q
    simp [hPQ, hne]

lemma sum_pauliStringMatrix_entry_mul {n : ℕ} (v u x y : QubitBasis n) :
    (∑ P : PauliString n, pauliStringMatrix P v u * pauliStringMatrix P x y) =
      if v = y ∧ u = x then (2 : ℂ) ^ n else 0 := by
  have hsum :
      (∑ P : PauliString n, pauliStringMatrix P v u * pauliStringMatrix P x y) =
        ∏ j : Fin n, ∑ a : Fin 4, pauliMatrix a (v j) (u j) * pauliMatrix a (x j) (y j) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [pauliStringMatrix, Matrix.of_apply, Finset.prod_mul_distrib]
  rw [hsum]
  simp only [pauliMatrix_completeness]
  by_cases h : v = y ∧ u = x
  · rcases h with ⟨rfl, rfl⟩
    simp
  · simp only [h, ↓reduceIte]
    have ⟨j, hj⟩ : ∃ j : Fin n, ¬(v j = y j ∧ u j = x j) := by
      by_contra hall
      push Not at hall
      exact h ⟨funext fun j => (hall j).1, funext fun j => (hall j).2⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Exact expansion of any `2^n × 2^n` complex matrix in the `n`-qubit Pauli tensor basis. -/
theorem pauliStringMatrix_expansion {n : ℕ}
    (H : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    H = ∑ P : PauliString n, pauliCoeff H P • pauliStringMatrix P := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pauliCoeff, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply]
  have hrew :
      (∑ P : PauliString n,
          ((2 : ℂ) ^ n)⁻¹ * (∑ u : QubitBasis n, ∑ v : QubitBasis n,
            H u v * pauliStringMatrix P v u) * pauliStringMatrix P x y) =
        ((2 : ℂ) ^ n)⁻¹ * ∑ u : QubitBasis n, ∑ v : QubitBasis n,
          H u v * (∑ P : PauliString n, pauliStringMatrix P v u * pauliStringMatrix P x y) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    refine Finset.sum_congr rfl fun P _ => ?_
    ring
  rw [hrew]
  simp only [sum_pauliStringMatrix_entry_mul]
  have hinner :
      (∑ u : QubitBasis n, ∑ v : QubitBasis n,
          H u v * if v = y ∧ u = x then (2 : ℂ) ^ n else 0) =
        H x y * (2 : ℂ) ^ n := by
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp
      · intro v _ hv; simp [hv]
      · intro hy; exact (hy (Finset.mem_univ y)).elim
    · intro u _ hu
      refine Finset.sum_eq_zero fun v _ => ?_
      simp [hu]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  rw [hinner]
  have h2ne : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [h2ne]

lemma pauliCoeff_im_eq_zero_of_isHermitian {n : ℕ}
    {H : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hH : H.IsHermitian) (P : PauliString n) :
    (pauliCoeff H P).im = 0 := by
  have hstar : star (pauliCoeff H P) = pauliCoeff H P := by
    unfold pauliCoeff
    rw [star_mul']
    have h2 : star (((2 : ℂ) ^ n)⁻¹) = ((2 : ℂ) ^ n)⁻¹ := by simp
    have htr : star (H * pauliStringMatrix P).trace = (H * pauliStringMatrix P).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        pauliStringMatrix_conjTranspose, hH.eq, Matrix.trace_mul_comm]
    rw [h2, htr, mul_comm]
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

lemma pauliCoeff_eq_re_of_isHermitian {n : ℕ}
    {H : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hH : H.IsHermitian) (P : PauliString n) :
    pauliCoeff H P = ((pauliCoeff H P).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [pauliCoeff_im_eq_zero_of_isHermitian hH P]

lemma norm_pauliCoeff_of_isHermitian {n : ℕ}
    {H : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hH : H.IsHermitian) (P : PauliString n) :
    ‖pauliCoeff H P‖ = |(pauliCoeff H P).re| := by
  conv_lhs => rw [pauliCoeff_eq_re_of_isHermitian hH P]
  rw [Complex.norm_real, Real.norm_eq_abs]

/-! ## 3. Expectation Values, Hermitian Bilinearity, and Anti-Commuting Pair Bound -/

lemma vecNormSq_nonneg {n : ℕ} (ψ : QubitBasis n → ℂ) : 0 ≤ vecNormSq ψ :=
  Finset.sum_nonneg fun x _ => sq_nonneg ‖ψ x‖

lemma dotProduct_star_self {n : ℕ} (ψ : QubitBasis n → ℂ) :
    star ψ ⬝ᵥ ψ = (vecNormSq ψ : ℂ) := by
  simp only [dotProduct, Pi.star_apply, vecNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma dotProduct_star_self_re {n : ℕ} (ψ : QubitBasis n → ℂ) :
    (star ψ ⬝ᵥ ψ).re = vecNormSq ψ := by
  rw [dotProduct_star_self, Complex.ofReal_re]

lemma dotProduct_mulVec_conjTranspose {n : ℕ}
    (A : Matrix (QubitBasis n) (QubitBasis n) ℂ) (φ ψ : QubitBasis n → ℂ) :
    star (A *ᵥ φ) ⬝ᵥ ψ = star φ ⬝ᵥ (Aᴴ *ᵥ ψ) := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]

lemma dotProduct_hermitian_self_im {n : ℕ}
    {A : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hA : A.IsHermitian) (ψ : QubitBasis n → ℂ) :
    (star ψ ⬝ᵥ (A *ᵥ ψ)).im = 0 := by
  have hstar : star (star ψ ⬝ᵥ (A *ᵥ ψ)) = star ψ ⬝ᵥ (A *ᵥ ψ) := by
    conv_lhs => rw [Matrix.star_dotProduct, star_star, Matrix.star_mulVec, hA.eq]
    exact (Matrix.dotProduct_mulVec (star ψ) A ψ).symm
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

lemma dotProduct_hermitian_self_eq_expectation {n : ℕ}
    {A : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hA : A.IsHermitian) (ψ : QubitBasis n → ℂ) :
    star ψ ⬝ᵥ (A *ᵥ ψ) = (expectation A ψ : ℂ) := by
  apply Complex.ext
  · rfl
  · simp [dotProduct_hermitian_self_im hA ψ]

lemma expectation_add {n : ℕ}
    (A B : Matrix (QubitBasis n) (QubitBasis n) ℂ) (ψ : QubitBasis n → ℂ) :
    expectation (A + B) ψ = expectation A ψ + expectation B ψ := by
  simp [expectation, Matrix.add_mulVec, dotProduct_add]

lemma expectation_real_smul {n : ℕ} (c : ℝ)
    (A : Matrix (QubitBasis n) (QubitBasis n) ℂ) (ψ : QubitBasis n → ℂ) :
    expectation ((c : ℂ) • A) ψ = c * expectation A ψ := by
  simp [expectation, Matrix.smul_mulVec, dotProduct_smul, Complex.mul_re]

lemma expectation_sum {n : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (A : ι → Matrix (QubitBasis n) (QubitBasis n) ℂ) (ψ : QubitBasis n → ℂ) :
    expectation (∑ i ∈ s, (c i : ℂ) • A i) ψ = ∑ i ∈ s, c i * expectation (A i) ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expectation]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, expectation_add, expectation_real_smul, ih]

lemma expectation_list_sum {n : ℕ} (ts : List (ℤ × PauliString n)) (ψ : QubitBasis n → ℂ) :
    expectation ((ts.map fun t => ((t.1 : ℂ) • pauliStringMatrix t.2)).sum) ψ =
      (ts.map fun t => (t.1 : ℝ) * expectation (pauliStringMatrix t.2) ψ).sum := by
  induction ts with
  | nil => simp [expectation]
  | cons t rs ih =>
      simp only [List.map_cons, List.sum_cons, expectation_add]
      have hcast : ((t.1 : ℂ) • pauliStringMatrix t.2) =
          (((t.1 : ℝ) : ℂ) • pauliStringMatrix t.2) := by simp
      rw [hcast, expectation_real_smul, ih]

lemma expectation_toMatrix (I : PauliSumInstance) (ψ : QubitBasis I.n → ℂ) :
    expectation I.toMatrix ψ =
      (I.denom : ℝ)⁻¹ *
        (I.terms.map fun t => (t.1 : ℝ) * expectation (pauliStringMatrix t.2) ψ).sum := by
  unfold PauliSumInstance.toMatrix
  rw [expectation_real_smul, expectation_list_sum]

lemma expectation_pauli_expansion {n : ℕ}
    {H : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hH : H.IsHermitian)
    (ψ : QubitBasis n → ℂ) :
    expectation H ψ =
      ∑ P : PauliString n, (pauliCoeff H P).re * expectation (pauliStringMatrix P) ψ := by
  conv_lhs => rw [pauliStringMatrix_expansion H]
  have hrew :
      (∑ P : PauliString n, pauliCoeff H P • pauliStringMatrix P) =
        ∑ P : PauliString n, ((pauliCoeff H P).re : ℂ) • pauliStringMatrix P := by
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [← pauliCoeff_eq_re_of_isHermitian hH P]
  rw [hrew, expectation_sum]

lemma expectation_one {n : ℕ} (ψ : QubitBasis n → ℂ) :
    expectation (1 : Matrix (QubitBasis n) (QubitBasis n) ℂ) ψ = vecNormSq ψ := by
  simp [expectation, dotProduct_star_self_re]

lemma expectation_of_mulVec_real_smul {n : ℕ}
    {A : Matrix (QubitBasis n) (QubitBasis n) ℂ} {φ : QubitBasis n → ℂ}
    (hnorm : vecNormSq φ = 1) {c : ℝ} (heig : A *ᵥ φ = (c : ℂ) • φ) :
    expectation A φ = c := by
  simp [expectation, heig, dotProduct_smul, dotProduct_star_self, hnorm]

lemma expectation_eq_zero_of_anticomm_eigenvec {n : ℕ}
    {P G : PauliString n} {φ : QubitBasis n → ℂ}
    (hanti : pauliCommutes P G = false)
    (hG : pauliStringMatrix G *ᵥ φ = φ ∨ pauliStringMatrix G *ᵥ φ = -φ) :
    expectation (pauliStringMatrix P) φ = 0 := by
  have hcomm : pauliStringMatrix P * pauliStringMatrix G =
      -(pauliStringMatrix G * pauliStringMatrix P) := by
    simpa [hanti] using pauliStringMatrix_comm_rel P G
  have hG_herm : (pauliStringMatrix G)ᴴ = pauliStringMatrix G := pauliStringMatrix_conjTranspose G
  have hquad :
      star (pauliStringMatrix G *ᵥ φ) ⬝ᵥ (pauliStringMatrix P *ᵥ (pauliStringMatrix G *ᵥ φ)) =
        -(star φ ⬝ᵥ (pauliStringMatrix P *ᵥ φ)) := by
    rw [dotProduct_mulVec_conjTranspose, hG_herm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, hcomm, Matrix.mul_neg, Matrix.neg_mulVec, dotProduct_neg,
      ← Matrix.mul_assoc, pauliStringMatrix_sq, Matrix.one_mul]
  rcases hG with hpos | hneg
  · have h1 : star φ ⬝ᵥ (pauliStringMatrix P *ᵥ φ) =
        -(star φ ⬝ᵥ (pauliStringMatrix P *ᵥ φ)) := by
      calc star φ ⬝ᵥ (pauliStringMatrix P *ᵥ φ)
          = star (pauliStringMatrix G *ᵥ φ) ⬝ᵥ
              (pauliStringMatrix P *ᵥ (pauliStringMatrix G *ᵥ φ)) := by rw [hpos]
        _ = -(star φ ⬝ᵥ (pauliStringMatrix P *ᵥ φ)) := hquad
    have hre := congrArg Complex.re h1
    simp only [Complex.neg_re] at hre
    unfold expectation; linarith
  · have h1 : star φ ⬝ᵥ (pauliStringMatrix P *ᵥ φ) =
        -(star φ ⬝ᵥ (pauliStringMatrix P *ᵥ φ)) := by
      calc star φ ⬝ᵥ (pauliStringMatrix P *ᵥ φ)
          = star (-(pauliStringMatrix G *ᵥ φ)) ⬝ᵥ
              (pauliStringMatrix P *ᵥ (-(pauliStringMatrix G *ᵥ φ))) := by rw [hneg, neg_neg]
        _ = star (pauliStringMatrix G *ᵥ φ) ⬝ᵥ
              (pauliStringMatrix P *ᵥ (pauliStringMatrix G *ᵥ φ)) := by simp [Matrix.mulVec_neg]
        _ = -(star φ ⬝ᵥ (pauliStringMatrix P *ᵥ φ)) := hquad
    have hre := congrArg Complex.re h1
    simp only [Complex.neg_re] at hre
    unfold expectation; linarith

/-- Variance non-negativity for any Hermitian operator `A` on a unit vector `ψ`:
`(expectation A ψ)^2 ≤ expectation (A * A) ψ`. -/
lemma sq_expectation_le_expectation_sq {n : ℕ}
    {A : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hA : A.IsHermitian)
    {ψ : QubitBasis n → ℂ} (hψ : vecNormSq ψ = 1) :
    (expectation A ψ) ^ 2 ≤ expectation (A * A) ψ := by
  let m : ℝ := expectation A ψ
  have hnonneg : 0 ≤ (star (A *ᵥ ψ - (m : ℂ) • ψ) ⬝ᵥ (A *ᵥ ψ - (m : ℂ) • ψ)).re := by
    rw [dotProduct_star_self_re]
    exact vecNormSq_nonneg _
  have hAA : star (A *ᵥ ψ) ⬝ᵥ (A *ᵥ ψ) = star ψ ⬝ᵥ ((A * A) *ᵥ ψ) := by
    rw [dotProduct_mulVec_conjTranspose, hA.eq, Matrix.mulVec_mulVec]
  have hAψ : star ψ ⬝ᵥ (A *ᵥ ψ) = (m : ℂ) := dotProduct_hermitian_self_eq_expectation hA ψ
  have hψA : star (A *ᵥ ψ) ⬝ᵥ ψ = (m : ℂ) := by
    rw [dotProduct_mulVec_conjTranspose, hA.eq, hAψ]
  have hψψ : star ψ ⬝ᵥ ψ = 1 := by rw [dotProduct_star_self, hψ, Complex.ofReal_one]
  have hsmul_star : star ((m : ℂ) • ψ) = (m : ℂ) • star ψ := by
    funext x; simp
  have hexp :
      star (A *ᵥ ψ - (m : ℂ) • ψ) ⬝ᵥ (A *ᵥ ψ - (m : ℂ) • ψ) =
        star ψ ⬝ᵥ ((A * A) *ᵥ ψ) - ((m ^ 2 : ℝ) : ℂ) := by
    rw [star_sub, hsmul_star]
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [hAA, hAψ, hψA, hψψ]
    push_cast
    ring
  rw [hexp] at hnonneg
  simp only [Complex.sub_re, Complex.ofReal_re] at hnonneg
  change (expectation A ψ) ^ 2 ≤ (star ψ ⬝ᵥ ((A * A) *ᵥ ψ)).re
  dsimp only [m] at hnonneg
  linarith

lemma abs_expectation_pauli_le_one {n : ℕ} (P : PauliString n)
    {ψ : QubitBasis n → ℂ} (hψ : vecNormSq ψ = 1) :
    |expectation (pauliStringMatrix P) ψ| ≤ 1 := by
  have h := sq_expectation_le_expectation_sq (pauliStringMatrix_conjTranspose P) hψ
  rw [pauliStringMatrix_sq, expectation_one, hψ] at h
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Anti-commuting Pauli expectation circle bound: if `P` and `Q` anti-commute, then
`⟨ψ|P|ψ⟩² + ⟨ψ|Q|ψ⟩² ≤ 1` for every unit vector `ψ`. -/
lemma sq_add_sq_expectation_le_one_of_anticomm {n : ℕ}
    {P Q : PauliString n} (hanti : pauliCommutes P Q = false)
    {ψ : QubitBasis n → ℂ} (hψ : vecNormSq ψ = 1) :
    (expectation (pauliStringMatrix P) ψ) ^ 2 +
      (expectation (pauliStringMatrix Q) ψ) ^ 2 ≤ 1 := by
  let a : ℝ := expectation (pauliStringMatrix P) ψ
  let b : ℝ := expectation (pauliStringMatrix Q) ψ
  let ac : ℂ := (a : ℂ)
  let bc : ℂ := (b : ℂ)
  let A : Matrix (QubitBasis n) (QubitBasis n) ℂ :=
    ac • pauliStringMatrix P + bc • pauliStringMatrix Q
  have hA_herm : A.IsHermitian := by
    change Aᴴ = A
    dsimp [A, ac, bc]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      pauliStringMatrix_conjTranspose, pauliStringMatrix_conjTranspose]
    simp
  have hanti_mat : pauliStringMatrix P * pauliStringMatrix Q +
      pauliStringMatrix Q * pauliStringMatrix P = 0 := by
    have hrel := pauliStringMatrix_comm_rel P Q
    simp only [hanti, Bool.false_eq_true, ↓reduceIte, neg_one_smul] at hrel
    rw [hrel, neg_add_cancel]
  have hAsq : A * A = (((a ^ 2 + b ^ 2 : ℝ) : ℂ)) • (1 : Matrix (QubitBasis n) (QubitBasis n) ℂ) := by
    dsimp [A]
    rw [add_mul, mul_add, mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliStringMatrix_sq]
    have hmid :
        (bc * ac) • (pauliStringMatrix P * pauliStringMatrix Q) +
          (ac * bc) • (pauliStringMatrix Q * pauliStringMatrix P) = 0 := by
      rw [mul_comm bc ac, ← smul_add, hanti_mat, smul_zero]
    have hgrp :
        (ac * ac) • (1 : Matrix (QubitBasis n) (QubitBasis n) ℂ) +
          (bc * ac) • (pauliStringMatrix P * pauliStringMatrix Q) +
          ((ac * bc) • (pauliStringMatrix Q * pauliStringMatrix P) +
            (bc * bc) • (1 : Matrix (QubitBasis n) (QubitBasis n) ℂ)) =
        ((ac * ac) • 1 + (bc * bc) • 1) +
          ((bc * ac) • (pauliStringMatrix P * pauliStringMatrix Q) +
            (ac * bc) • (pauliStringMatrix Q * pauliStringMatrix P)) := by
      abel
    rw [hgrp, hmid, add_zero, ← add_smul]
    congr 1; dsimp [ac, bc]; push_cast; ring
  have hexpA : expectation A ψ = a ^ 2 + b ^ 2 := by
    change expectation ((a : ℂ) • pauliStringMatrix P + (b : ℂ) • pauliStringMatrix Q) ψ =
      a ^ 2 + b ^ 2
    rw [expectation_add, expectation_real_smul, expectation_real_smul]
    dsimp [a, b]; ring
  have hvar := sq_expectation_le_expectation_sq hA_herm hψ
  rw [hexpA, hAsq, expectation_real_smul, expectation_one, hψ, mul_one] at hvar
  by_cases hzero : a ^ 2 + b ^ 2 = 0
  · linarith
  · have hpos : 0 < a ^ 2 + b ^ 2 :=
      lt_of_le_of_ne (add_nonneg (sq_nonneg a) (sq_nonneg b)) (Ne.symm hzero)
    nlinarith

/-! ## 4. Commuting Pauli Generators, Spectral Projectors, Destabilizers, and Stabilizer Basis -/

/-- Sign `±1 ∈ ℝ` encoded by a Boolean (`false ↦ +1`, `true ↦ -1`). -/
def signReal (b : Bool) : ℝ := if b then -1 else 1

/-- Sign `±1 ∈ ℂ` encoded by a Boolean (`false ↦ +1`, `true ↦ -1`). -/
def signComplex (b : Bool) : ℂ := if b then -1 else 1

lemma signReal_cast (b : Bool) : ((signReal b : ℝ) : ℂ) = signComplex b := by
  cases b <;> simp [signReal, signComplex]

lemma signComplex_sq (b : Bool) : signComplex b * signComplex b = 1 := by
  cases b <;> norm_num [signComplex]

lemma signComplex_star (b : Bool) : star (signComplex b) = signComplex b := by
  cases b <;> simp [signComplex]

/-- Equivalence `(Bool × (Fin r → Bool)) ≃ (Fin (r + 1) → Bool)` splitting index `0` and `Fin.tail`. -/
def finConsBoolEquiv (r : ℕ) : (Bool × (Fin r → Bool)) ≃ (Fin (r + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun m := (m 0, Fin.tail m)
  left_inv := fun ⟨b, m⟩ => by
    dsimp
    rw [Fin.cons_zero, Fin.tail_cons]
  right_inv m := Fin.cons_self_tail m

lemma sum_fin_succ_bool {M : Type*} [AddCommMonoid M] (r : ℕ)
    (F : (Fin (r + 1) → Bool) → M) :
    (∑ m : Fin (r + 1) → Bool, F m) =
      (∑ m' : Fin r → Bool, F (Fin.cons false m')) +
        (∑ m' : Fin r → Bool, F (Fin.cons true m')) := by
  rw [← Equiv.sum_comp (finConsBoolEquiv r) F]
  dsimp [finConsBoolEquiv]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]

/-- Pairwise commutation predicate on an `r`-tuple of `n`-qubit Pauli strings. -/
def PairwiseComm {r n : ℕ} (g : Fin r → PauliString n) : Prop :=
  ∀ a b : Fin r, pauliCommutes (g a) (g b) = true

lemma PairwiseComm.tail {r n : ℕ} {g : Fin (r + 1) → PauliString n}
    (hg : PairwiseComm g) : PairwiseComm (Fin.tail g) :=
  fun a b => hg a.succ b.succ

/-- Unsigned Pauli product `∏_{i : mask i} g_i` of a generator subset `mask : Fin r → Bool`. -/
def genProd {n : ℕ} : {r : ℕ} → (Fin r → PauliString n) → (Fin r → Bool) → PauliString n
  | 0, _, _ => pauliStringZero n
  | _ + 1, g, mask =>
      if mask 0 then pauliStringMul (g 0) (genProd (Fin.tail g) (Fin.tail mask))
      else genProd (Fin.tail g) (Fin.tail mask)

lemma genProd_false {r n : ℕ} (g : Fin r → PauliString n) :
    genProd g (fun _ => false) = pauliStringZero n := by
  induction r with
  | zero => rfl
  | succ r ih =>
      dsimp [genProd]
      exact ih (Fin.tail g)

lemma genProd_xor {r n : ℕ} (g : Fin r → PauliString n) (m₁ m₂ : Fin r → Bool) :
    genProd g (fun i => xor (m₁ i) (m₂ i)) =
      pauliStringMul (genProd g m₁) (genProd g m₂) := by
  induction r with
  | zero => simp [genProd, pauliStringMul_zero_left]
  | succ r ih =>
      have hrec := ih (Fin.tail g) (Fin.tail m₁) (Fin.tail m₂)
      dsimp only [genProd]
      change (if xor (m₁ 0) (m₂ 0) then _ else _) = _
      have htail : (fun i : Fin r => xor (Fin.tail m₁ i) (Fin.tail m₂ i)) =
          Fin.tail (fun i : Fin (r + 1) => xor (m₁ i) (m₂ i)) := rfl
      rw [← htail, hrec]
      cases m₁ 0 <;> cases m₂ 0
      · simp
      · funext j
        dsimp [pauliStringMul]
        generalize g 0 j = x
        generalize genProd (Fin.tail g) (Fin.tail m₁) j = y
        generalize genProd (Fin.tail g) (Fin.tail m₂) j = z
        fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
      · funext j
        dsimp [pauliStringMul]
        generalize g 0 j = x
        generalize genProd (Fin.tail g) (Fin.tail m₁) j = y
        generalize genProd (Fin.tail g) (Fin.tail m₂) j = z
        fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
      · funext j
        dsimp [pauliStringMul]
        generalize g 0 j = x
        generalize genProd (Fin.tail g) (Fin.tail m₁) j = y
        generalize genProd (Fin.tail g) (Fin.tail m₂) j = z
        fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

lemma pauliCommutes_genProd_of_all {r n : ℕ} (g : Fin r → PauliString n)
    (mask : Fin r → Bool) (Q : PauliString n)
    (hcomm : ∀ i : Fin r, pauliCommutes (g i) Q = true) :
    pauliCommutes (genProd g mask) Q = true := by
  induction r with
  | zero => exact pauliCommutes_zero_left Q
  | succ r ih =>
      dsimp [genProd]
      have hrec := ih (Fin.tail g) (Fin.tail mask) fun i => hcomm i.succ
      cases mask 0
      · exact hrec
      · simp only [↓reduceIte]
        have hxor := not_pauliCommutes_mul_left (g 0) (genProd (Fin.tail g) (Fin.tail mask)) Q
        rw [hcomm 0, hrec] at hxor
        cases hres : pauliCommutes (pauliStringMul (g 0) (genProd (Fin.tail g) (Fin.tail mask))) Q
        · simp [hres] at hxor
        · rfl

/-- If `d` is a destabilizer tuple for `g` (`pauliCommutes (g a) (d b) = (a != b)`), then
testing commutation against `d b` recovers `mask b` directly. -/
lemma not_pauliCommutes_genProd_destab {r n : ℕ}
    (g d : Fin r → PauliString n)
    (hgd : ∀ a b : Fin r, pauliCommutes (g a) (d b) = (a != b))
    (mask : Fin r → Bool) (b : Fin r) :
    (!pauliCommutes (genProd g mask) (d b)) = mask b := by
  induction r with
  | zero => exact Fin.elim0 b
  | succ r ih =>
      dsimp [genProd]
      refine Fin.cases ?_ ?_ b
      · have htail_comm : pauliCommutes (genProd (Fin.tail g) (Fin.tail mask)) (d 0) = true :=
          pauliCommutes_genProd_of_all (Fin.tail g) (Fin.tail mask) (d 0) fun i => by
            dsimp [Fin.tail]
            rw [hgd i.succ 0]
            exact bne_iff_ne.mpr (Fin.succ_ne_zero i)
        have hg0 : pauliCommutes (g 0) (d 0) = false := by simpa using hgd 0 0
        cases hm0 : mask 0
        · simp [htail_comm]
        · simp only [↓reduceIte]
          have hxor := not_pauliCommutes_mul_left (g 0) (genProd (Fin.tail g) (Fin.tail mask)) (d 0)
          rw [hg0, htail_comm] at hxor
          exact hxor
      · intro b'
        have hg0 : pauliCommutes (g 0) (d b'.succ) = true := by
          rw [hgd 0 b'.succ]
          exact bne_iff_ne.mpr (Fin.succ_ne_zero b').symm
        have hrec := ih (Fin.tail g) (Fin.tail d)
          (fun i j => by
            dsimp [Fin.tail]
            rw [hgd i.succ j.succ]
            by_cases hij : i = j
            · subst hij; simp
            · have hsne : i.succ ≠ j.succ := fun hs => hij (Fin.succ_inj.mp hs)
              rw [bne_iff_ne.mpr hsne, bne_iff_ne.mpr hij])
          (Fin.tail mask) b'
        cases hm0 : mask 0
        · exact hrec
        · simp only [↓reduceIte]
          have hxor := not_pauliCommutes_mul_left (g 0)
            (genProd (Fin.tail g) (Fin.tail mask)) (d b'.succ)
          dsimp [Fin.tail] at hrec
          rw [hg0, hrec] at hxor
          simpa using hxor

/-- Existence of a destabilizer tuple immediately certifies independence (`Injective (genProd g)`). -/
lemma injective_genProd_of_destabilizers {r n : ℕ}
    (g d : Fin r → PauliString n)
    (hgd : ∀ a b : Fin r, pauliCommutes (g a) (d b) = (a != b)) :
    Function.Injective (genProd g) := by
  intro m₁ m₂ heq
  funext b
  rw [← not_pauliCommutes_genProd_destab g d hgd m₁ b,
    ← not_pauliCommutes_genProd_destab g d hgd m₂ b, heq]

lemma z4ToComplex_pauliStringPhase_of_comm {n : ℕ} {P Q : PauliString n}
    (hcomm : pauliCommutes P Q = true) :
    z4ToComplex (pauliStringPhase P Q) = 1 ∨ z4ToComplex (pauliStringPhase P Q) = -1 := by
  have hmat_comm : pauliStringMatrix P * pauliStringMatrix Q =
      pauliStringMatrix Q * pauliStringMatrix P := by
    simpa [hcomm] using pauliStringMatrix_comm_rel P Q
  have hsq1 : (pauliStringMatrix P * pauliStringMatrix Q) *
      (pauliStringMatrix P * pauliStringMatrix Q) = 1 := by
    calc (pauliStringMatrix P * pauliStringMatrix Q) * (pauliStringMatrix P * pauliStringMatrix Q)
        = pauliStringMatrix P * (pauliStringMatrix Q * pauliStringMatrix P) * pauliStringMatrix Q := by
            simp [Matrix.mul_assoc]
      _ = (pauliStringMatrix P * pauliStringMatrix P) *
            (pauliStringMatrix Q * pauliStringMatrix Q) := by
            rw [← hmat_comm]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [pauliStringMatrix_sq, pauliStringMatrix_sq, Matrix.one_mul]
  rw [pauliStringMatrix_mul P Q] at hsq1
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliStringMatrix_sq] at hsq1
  let x₀ : QubitBasis n := fun _ => 0
  have hent := congrFun (congrFun hsq1 x₀) x₀
  simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at hent
  rcases hθ : pauliStringPhase P Q with ⟨_ | _ | _ | _ | k, hk⟩
  · left; simp [z4ToComplex]
  · exfalso; rw [hθ] at hent; norm_num [z4ToComplex, Complex.I_mul_I] at hent
  · right; norm_num [z4ToComplex, Complex.I_mul_I]
  · exfalso; rw [hθ] at hent; norm_num [z4ToComplex, pow_succ, Complex.I_mul_I] at hent
  · omega

/-- Signed generator matrix product `∏_{i : mask i} (sign(s_i) M_{g_i})`. -/
noncomputable def signedGenMatrix {n : ℕ} :
    {r : ℕ} → (Fin r → PauliString n) → (Fin r → Bool) → (Fin r → Bool) →
      Matrix (QubitBasis n) (QubitBasis n) ℂ
  | 0, _, _, _ => 1
  | _ + 1, g, s, mask =>
      (if mask 0 then signComplex (s 0) • pauliStringMatrix (g 0) else 1) *
        signedGenMatrix (Fin.tail g) (Fin.tail s) (Fin.tail mask)

/-- Unnormalized stabilizer projector `∏_{i < r} (I + sign(s_i) M_{g_i})`. -/
noncomputable def stabProdRaw {n : ℕ} :
    {r : ℕ} → (Fin r → PauliString n) → (Fin r → Bool) →
      Matrix (QubitBasis n) (QubitBasis n) ℂ
  | 0, _, _ => 1
  | _ + 1, g, s =>
      (1 + signComplex (s 0) • pauliStringMatrix (g 0)) *
        stabProdRaw (Fin.tail g) (Fin.tail s)

lemma stabProdRaw_eq_sum_signedGenMatrix {r n : ℕ}
    (g : Fin r → PauliString n) (s : Fin r → Bool) :
    stabProdRaw g s = ∑ mask : Fin r → Bool, signedGenMatrix g s mask := by
  induction r with
  | zero =>
      rw [Finset.univ_unique]
      simp [stabProdRaw, signedGenMatrix]
  | succ r ih =>
      rw [stabProdRaw, ih (Fin.tail g) (Fin.tail s), add_mul, Matrix.one_mul, Finset.mul_sum,
        sum_fin_succ_bool]
      congr 1
      refine Finset.sum_congr rfl fun m' _ => ?_
      simp [signedGenMatrix]

lemma signedGenMatrix_eq_sign_pauliStringMatrix {r n : ℕ}
    {g : Fin r → PauliString n} (hg : PairwiseComm g)
    (s mask : Fin r → Bool) :
    ∃ c : ℂ, (c = 1 ∨ c = -1) ∧
      signedGenMatrix g s mask = c • pauliStringMatrix (genProd g mask) := by
  induction r with
  | zero =>
      refine ⟨1, Or.inl rfl, ?_⟩
      simp [signedGenMatrix, genProd, pauliStringMatrix_zero]
  | succ r ih =>
      rcases ih hg.tail (Fin.tail s) (Fin.tail mask) with ⟨c', hc', heq'⟩
      dsimp [signedGenMatrix, genProd]
      rw [heq']
      cases hm0 : mask 0
      · exact ⟨c', hc', by simp⟩
      · simp only [↓reduceIte]
        have hcomm0 : pauliCommutes (g 0) (genProd (Fin.tail g) (Fin.tail mask)) = true := by
          rw [pauliCommutes_symm]
          exact pauliCommutes_genProd_of_all (Fin.tail g) (Fin.tail mask) (g 0) fun i =>
            hg i.succ 0
        have hθ := z4ToComplex_pauliStringPhase_of_comm hcomm0
        let c : ℂ := signComplex (s 0) * c' *
          z4ToComplex (pauliStringPhase (g 0) (genProd (Fin.tail g) (Fin.tail mask)))
        have hc : c = 1 ∨ c = -1 := by
          have hs0 : signComplex (s 0) = 1 ∨ signComplex (s 0) = -1 := by
            cases s 0 <;> simp [signComplex]
          dsimp [c]
          rcases hs0 with h1 | h1 <;> rcases hc' with h2 | h2 <;> rcases hθ with h3 | h3 <;>
            simp [h1, h2, h3]
        refine ⟨c, hc, ?_⟩
        simp only [Matrix.smul_mul, Matrix.mul_smul, pauliStringMatrix_mul, smul_smul, c]
        congr 1; ring

lemma pauliStringMatrix_comm_stabProdRaw {r n : ℕ}
    (P : PauliString n) (g : Fin r → PauliString n) (s : Fin r → Bool)
    (hP : ∀ i : Fin r, pauliCommutes P (g i) = true) :
    pauliStringMatrix P * stabProdRaw g s = stabProdRaw g s * pauliStringMatrix P := by
  induction r with
  | zero => simp [stabProdRaw]
  | succ r ih =>
      dsimp [stabProdRaw]
      have h0 : pauliStringMatrix P * pauliStringMatrix (g 0) =
          pauliStringMatrix (g 0) * pauliStringMatrix P := by
        simpa [hP 0] using pauliStringMatrix_comm_rel P (g 0)
      have hf : pauliStringMatrix P * (1 + signComplex (s 0) • pauliStringMatrix (g 0)) =
          (1 + signComplex (s 0) • pauliStringMatrix (g 0)) * pauliStringMatrix P := by
        rw [mul_add, add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, h0]
      rw [← Matrix.mul_assoc, hf, Matrix.mul_assoc, ih (Fin.tail g) (Fin.tail s) (fun i => hP i.succ),
        ← Matrix.mul_assoc]

lemma stabProdRaw_conjTranspose {r n : ℕ}
    {g : Fin r → PauliString n} (hg : PairwiseComm g) (s : Fin r → Bool) :
    (stabProdRaw g s)ᴴ = stabProdRaw g s := by
  induction r with
  | zero => simp [stabProdRaw]
  | succ r ih =>
      dsimp [stabProdRaw]
      rw [Matrix.conjTranspose_mul, ih hg.tail (Fin.tail s)]
      have hfactor : (1 + signComplex (s 0) • pauliStringMatrix (g 0))ᴴ =
          1 + signComplex (s 0) • pauliStringMatrix (g 0) := by
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
          signComplex_star, pauliStringMatrix_conjTranspose]
      rw [hfactor]
      have hcomm := pauliStringMatrix_comm_stabProdRaw (g 0) (Fin.tail g) (Fin.tail s)
        fun i => hg 0 i.succ
      rw [mul_add, add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, hcomm]

lemma stabProdRaw_sq {r n : ℕ}
    {g : Fin r → PauliString n} (hg : PairwiseComm g) (s : Fin r → Bool) :
    stabProdRaw g s * stabProdRaw g s = ((2 : ℂ) ^ r) • stabProdRaw g s := by
  induction r with
  | zero => simp [stabProdRaw]
  | succ r ih =>
      dsimp [stabProdRaw]
      let F := 1 + signComplex (s 0) • pauliStringMatrix (g 0)
      let T := stabProdRaw (Fin.tail g) (Fin.tail s)
      have hFT : F * T = T * F := by
        dsimp [F, T]
        have hcomm := pauliStringMatrix_comm_stabProdRaw (g 0) (Fin.tail g) (Fin.tail s)
          fun i => hg 0 i.succ
        rw [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hcomm]
      have hFsq : F * F = (2 : ℂ) • F := by
        dsimp [F]
        rw [add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one]
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, signComplex_sq,
          pauliStringMatrix_sq, one_smul]
        ext x y
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      calc (F * T) * (F * T)
          = F * (T * F) * T := by simp [Matrix.mul_assoc]
        _ = (F * F) * (T * T) := by rw [← hFT]; simp [Matrix.mul_assoc]
        _ = ((2 : ℂ) • F) * (((2 : ℂ) ^ r) • T) := by rw [hFsq, ih hg.tail (Fin.tail s)]
        _ = ((2 : ℂ) ^ (r + 1)) • (F * T) := by
              rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ']

lemma pauliStringMatrix_mul_stabProdRaw {r n : ℕ}
    {g : Fin r → PauliString n} (hg : PairwiseComm g) (s : Fin r → Bool) (a : Fin r) :
    pauliStringMatrix (g a) * stabProdRaw g s = signComplex (s a) • stabProdRaw g s := by
  induction r with
  | zero => exact Fin.elim0 a
  | succ r ih =>
      dsimp [stabProdRaw]
      refine Fin.cases ?_ ?_ a
      · have h0 : pauliStringMatrix (g 0) *
            (1 + signComplex (s 0) • pauliStringMatrix (g 0)) =
            signComplex (s 0) • (1 + signComplex (s 0) • pauliStringMatrix (g 0)) := by
          rw [mul_add, Matrix.mul_one, Matrix.mul_smul, pauliStringMatrix_sq, smul_add,
            smul_smul, signComplex_sq, one_smul, add_comm]
        rw [← Matrix.mul_assoc, h0, Matrix.smul_mul]
      · intro a'
        have hcomm0 : pauliStringMatrix (g a'.succ) * pauliStringMatrix (g 0) =
            pauliStringMatrix (g 0) * pauliStringMatrix (g a'.succ) := by
          simpa [hg a'.succ 0] using pauliStringMatrix_comm_rel (g a'.succ) (g 0)
        have hf : pauliStringMatrix (g a'.succ) *
            (1 + signComplex (s 0) • pauliStringMatrix (g 0)) =
            (1 + signComplex (s 0) • pauliStringMatrix (g 0)) *
              pauliStringMatrix (g a'.succ) := by
          rw [mul_add, add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
            Matrix.smul_mul, hcomm0]
        rw [← Matrix.mul_assoc, hf, Matrix.mul_assoc]
        have htail_eq : pauliStringMatrix (g a'.succ) * stabProdRaw (Fin.tail g) (Fin.tail s) =
            signComplex (s a'.succ) • stabProdRaw (Fin.tail g) (Fin.tail s) :=
          ih hg.tail (Fin.tail s) a'
        rw [htail_eq, Matrix.mul_smul]

lemma sum_stabProdRaw {r n : ℕ} (g : Fin r → PauliString n) :
    (∑ s : Fin r → Bool, stabProdRaw g s) =
      ((2 : ℂ) ^ r) • (1 : Matrix (QubitBasis n) (QubitBasis n) ℂ) := by
  induction r with
  | zero =>
      rw [Finset.univ_unique]
      simp [stabProdRaw]
  | succ r ih =>
      rw [sum_fin_succ_bool]
      dsimp [stabProdRaw]
      simp only [Fin.cons_zero, Fin.tail_cons, ← Finset.mul_sum, ih (Fin.tail g)]
      rw [← add_mul]
      have hadd :
          (1 + signComplex false • pauliStringMatrix (g 0)) +
            (1 + signComplex true • pauliStringMatrix (g 0)) =
            (2 : ℂ) • (1 : Matrix (QubitBasis n) (QubitBasis n) ℂ) := by
        ext x y
        simp only [signComplex, Bool.false_eq_true, ↓reduceIte, one_smul, neg_one_smul,
          Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hadd, Matrix.smul_mul, Matrix.one_mul, smul_smul, pow_succ']

lemma stabProdRaw_trace {r n : ℕ}
    {g : Fin r → PauliString n} (hg : PairwiseComm g)
    (hinj : Function.Injective (genProd g)) (s : Fin r → Bool) :
    (stabProdRaw g s).trace = (2 : ℂ) ^ n := by
  rw [stabProdRaw_eq_sum_signedGenMatrix, Matrix.trace_sum]
  rw [Finset.sum_eq_single (fun _ : Fin r => false)]
  · have h0 : ∀ {k : ℕ} (gk : Fin k → PauliString n) (sk : Fin k → Bool),
        signedGenMatrix gk sk (fun _ => false) = 1 := by
      intro k; induction k with
      | zero => intros; rfl
      | succ k ihk =>
          intro gk sk
          dsimp [signedGenMatrix]
          have hft : Fin.tail (fun _ : Fin (k + 1) => false) = (fun _ : Fin k => false) := rfl
          rw [hft, ihk (Fin.tail gk) (Fin.tail sk), Matrix.one_mul]
    rw [h0 g s]
    simp [Matrix.trace]
  · intro mask _ hne
    rcases signedGenMatrix_eq_sign_pauliStringMatrix hg s mask with ⟨c, _, heq⟩
    rw [heq, Matrix.trace_smul, pauliStringMatrix_trace]
    have hne0 : genProd g mask ≠ pauliStringZero n := by
      rw [← genProd_false g]
      exact fun h => hne (hinj h)
    simp [hne0]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Normalized rank-1 stabilizer projector `Π_{g, s} = 2^{-n} ∏_{a < n} (I + sign(s_a) M_{g_a})`. -/
noncomputable def stabProj {n : ℕ} (g : Fin n → PauliString n) (s : Fin n → Bool) :
    Matrix (QubitBasis n) (QubitBasis n) ℂ :=
  (((2 : ℂ) ^ n)⁻¹) • stabProdRaw g s

lemma stabProj_conjTranspose {n : ℕ} {g : Fin n → PauliString n} (hg : PairwiseComm g)
    (s : Fin n → Bool) :
    (stabProj g s)ᴴ = stabProj g s := by
  unfold stabProj
  rw [Matrix.conjTranspose_smul, stabProdRaw_conjTranspose hg s]
  simp

lemma stabProj_sq {n : ℕ} {g : Fin n → PauliString n} (hg : PairwiseComm g)
    (s : Fin n → Bool) :
    stabProj g s * stabProj g s = stabProj g s := by
  unfold stabProj
  rw [Matrix.smul_mul, Matrix.mul_smul, stabProdRaw_sq hg s, smul_smul, smul_smul]
  have h2ne : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  congr 1; field_simp [h2ne]

lemma stabProj_trace {n : ℕ} {g : Fin n → PauliString n} (hg : PairwiseComm g)
    (hinj : Function.Injective (genProd g)) (s : Fin n → Bool) :
    (stabProj g s).trace = 1 := by
  unfold stabProj
  rw [Matrix.trace_smul, stabProdRaw_trace hg hinj s, smul_eq_mul]
  have h2ne : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  exact inv_mul_cancel₀ h2ne

lemma pauliStringMatrix_mul_stabProj {n : ℕ} {g : Fin n → PauliString n} (hg : PairwiseComm g)
    (s : Fin n → Bool) (a : Fin n) :
    pauliStringMatrix (g a) * stabProj g s = signComplex (s a) • stabProj g s := by
  unfold stabProj
  rw [Matrix.mul_smul, pauliStringMatrix_mul_stabProdRaw hg s a, smul_comm]

lemma sum_stabProj {n : ℕ} (g : Fin n → PauliString n) :
    (∑ s : Fin n → Bool, stabProj g s) = 1 := by
  unfold stabProj
  rw [← Finset.smul_sum, sum_stabProdRaw g, smul_smul]
  have h2ne : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  rw [inv_mul_cancel₀ h2ne, one_smul]

/-! ### Extracting the Pure Stabilizer State Vector from a Rank-1 Hermitian Projector -/

lemma herm_idem_diag_eq_col_normSq {n : ℕ}
    {M : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hH : Mᴴ = M) (hsq : M * M = M) (x : QubitBasis n) :
    M x x = (vecNormSq (fun y => M y x) : ℂ) := by
  have h1 : M x x = (Mᴴ * M) x x := by rw [hH, hsq]
  rw [h1, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, vecNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma herm_idem_sum_col_normSq {n : ℕ}
    {M : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hH : Mᴴ = M) (hsq : M * M = M) :
    (∑ x : QubitBasis n, vecNormSq (fun y => M y x)) = (M.trace).re := by
  have htr : M.trace = ∑ x : QubitBasis n, (vecNormSq (fun y => M y x) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.sum_congr rfl fun x _ => herm_idem_diag_eq_col_normSq hH hsq x
  rw [htr, ← Complex.ofReal_sum, Complex.ofReal_re]

lemma herm_idem_eq_zero_of_trace_zero {n : ℕ}
    {R : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hH : Rᴴ = R) (hsq : R * R = R) (htr : R.trace = 0) :
    R = 0 := by
  have hsum : (∑ x : QubitBasis n, vecNormSq (fun y => R y x)) = 0 := by
    rw [herm_idem_sum_col_normSq hH hsq, htr, Complex.zero_re]
  have hcol0 : ∀ x : QubitBasis n, vecNormSq (fun y => R y x) = 0 := fun x =>
    (Finset.sum_eq_zero_iff_of_nonneg fun z _ => vecNormSq_nonneg _).mp hsum x (Finset.mem_univ x)
  ext y x
  have hsq0 : ‖R y x‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun z _ => sq_nonneg ‖R z x‖).mp (hcol0 x) y (Finset.mem_univ y)
  have hnorm0 : ‖R y x‖ = 0 := sq_eq_zero_iff.mp hsq0
  exact norm_eq_zero.mp hnorm0

lemma exists_pos_col_of_trace_one {n : ℕ}
    {M : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hH : Mᴴ = M) (hsq : M * M = M) (htr : M.trace = 1) :
    ∃ x : QubitBasis n, 0 < vecNormSq (fun y => M y x) := by
  by_contra hall
  push Not at hall
  have hle : (∑ x : QubitBasis n, vecNormSq (fun y => M y x)) ≤ 0 :=
    Finset.sum_nonpos fun x _ => hall x
  rw [herm_idem_sum_col_normSq hH hsq, htr, Complex.one_re] at hle
  linarith

/-- Canonical unit eigenvector extracted from a rank-1 Hermitian projector `M`. -/
noncomputable def rankOneVec {n : ℕ} (M : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    QubitBasis n → ℂ :=
  if h : Mᴴ = M ∧ M * M = M ∧ M.trace = 1 then
    let x₀ : QubitBasis n := Classical.choose (exists_pos_col_of_trace_one h.1 h.2.1 h.2.2)
    let r₀ : ℝ := Real.sqrt (vecNormSq (fun y => M y x₀))
    fun y => ((r₀⁻¹ : ℝ) : ℂ) * M y x₀
  else fun _ => 0

lemma rankOneVec_spec {n : ℕ} {M : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hH : Mᴴ = M) (hsq : M * M = M) (htr : M.trace = 1) :
    vecNormSq (rankOneVec M) = 1 ∧
      M *ᵥ rankOneVec M = rankOneVec M ∧
      M = Matrix.of (fun y z => rankOneVec M y * star (rankOneVec M z)) := by
  have hcond : Mᴴ = M ∧ M * M = M ∧ M.trace = 1 := ⟨hH, hsq, htr⟩
  let x₀ : QubitBasis n := Classical.choose (exists_pos_col_of_trace_one hH hsq htr)
  have hx₀ : 0 < vecNormSq (fun y => M y x₀) :=
    Classical.choose_spec (exists_pos_col_of_trace_one hH hsq htr)
  let r₀ : ℝ := Real.sqrt (vecNormSq (fun y => M y x₀))
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hx₀
  have hr₀_ne : r₀ ≠ 0 := ne_of_gt hr₀_pos
  have hr₀_sq : r₀ ^ 2 = vecNormSq (fun y => M y x₀) := Real.sq_sqrt (le_of_lt hx₀)
  have hv_eq : rankOneVec M = fun y => ((r₀⁻¹ : ℝ) : ℂ) * M y x₀ := by
    unfold rankOneVec; simp [hcond, x₀, r₀]
  have hnorm : vecNormSq (rankOneVec M) = 1 := by
    rw [hv_eq]
    unfold vecNormSq
    have hpull : (∑ y : QubitBasis n, ‖((r₀⁻¹ : ℝ) : ℂ) * M y x₀‖ ^ 2) =
        (r₀⁻¹) ^ 2 * ∑ y : QubitBasis n, ‖M y x₀‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hr₀_pos)),
        mul_pow]
    change (∑ y : QubitBasis n, ‖((r₀⁻¹ : ℝ) : ℂ) * M y x₀‖ ^ 2) = 1
    rw [hpull]
    change (r₀⁻¹) ^ 2 * vecNormSq (fun y => M y x₀) = 1
    rw [← hr₀_sq]
    field_simp [hr₀_ne]
  have hfix : M *ᵥ rankOneVec M = rankOneVec M := by
    rw [hv_eq]
    funext y
    simp only [Matrix.mulVec, dotProduct]
    have hmul : (∑ z : QubitBasis n, M y z * (((r₀⁻¹ : ℝ) : ℂ) * M z x₀)) =
        ((r₀⁻¹ : ℝ) : ℂ) * (M * M) y x₀ := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      ring
    rw [hmul, hsq]
  let φ := rankOneVec M
  let E : Matrix (QubitBasis n) (QubitBasis n) ℂ := Matrix.of fun y z => φ y * star (φ z)
  have hEH : Eᴴ = E := by
    ext y z; simp [E, mul_comm]
  have hME : M * E = E := by
    ext y z
    simp only [Matrix.mul_apply, E, Matrix.of_apply]
    have h1 : (∑ w : QubitBasis n, M y w * (φ w * star (φ z))) =
        (M *ᵥ φ) y * star (φ z) := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      ring
    rw [h1, hfix]
  have hEM : E * M = E := by
    calc E * M = Eᴴ * Mᴴ := by rw [hEH, hH]
      _ = (M * E)ᴴ := (Matrix.conjTranspose_mul M E).symm
      _ = E := by rw [hME, hEH]
  have hEE : E * E = E := by
    ext y z
    simp only [Matrix.mul_apply, E, Matrix.of_apply]
    have h1 : (∑ w : QubitBasis n, φ y * star (φ w) * (φ w * star (φ z))) =
        φ y * (star φ ⬝ᵥ φ) * star (φ z) := by
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      ring
    rw [h1, dotProduct_star_self, hnorm, Complex.ofReal_one, mul_one]
  have hEtr : E.trace = 1 := by
    have h1 : E.trace = star φ ⬝ᵥ φ := by
      simp only [Matrix.trace, Matrix.diag_apply, E, Matrix.of_apply, dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl fun w _ => mul_comm _ _
    rw [h1, dotProduct_star_self, hnorm, Complex.ofReal_one]
  have hR0 : M - E = 0 := by
    refine herm_idem_eq_zero_of_trace_zero ?_ ?_ ?_
    · rw [Matrix.conjTranspose_sub, hH, hEH]
    · rw [sub_mul, mul_sub, mul_sub, hsq, hME, hEM, hEE, sub_self, sub_zero]
    · rw [Matrix.trace_sub, htr, hEtr, sub_self]
  exact ⟨hnorm, hfix, sub_eq_zero.mp hR0⟩

/-- Pure `n`-qubit stabilizer state vector associated to an independent commuting tuple `(g, s)`. -/
noncomputable def stabState {n : ℕ} (g : Fin n → PauliString n) (s : Fin n → Bool) :
    QubitBasis n → ℂ :=
  rankOneVec (stabProj g s)

lemma stabState_spec {n : ℕ} {g : Fin n → PauliString n} (hg : PairwiseComm g)
    (hinj : Function.Injective (genProd g)) (s : Fin n → Bool) :
    vecNormSq (stabState g s) = 1 ∧
      stabProj g s = Matrix.of (fun y z => stabState g s y * star (stabState g s z)) ∧
      (∀ a : Fin n, pauliStringMatrix (g a) *ᵥ stabState g s =
        signComplex (s a) • stabState g s) ∧
      IsStabilizerState (stabState g s) := by
  rcases rankOneVec_spec (stabProj_conjTranspose hg s) (stabProj_sq hg s)
    (stabProj_trace hg hinj s) with ⟨hnorm, hfix, houter⟩
  change vecNormSq (stabState g s) = 1 at hnorm
  change stabProj g s *ᵥ stabState g s = stabState g s at hfix
  change stabProj g s = Matrix.of (fun y z => stabState g s y * star (stabState g s z)) at houter
  have hgen : ∀ a : Fin n,
      pauliStringMatrix (g a) *ᵥ stabState g s = signComplex (s a) • stabState g s := fun a => by
    calc pauliStringMatrix (g a) *ᵥ stabState g s
        = pauliStringMatrix (g a) *ᵥ (stabProj g s *ᵥ stabState g s) := by rw [hfix]
      _ = (pauliStringMatrix (g a) * stabProj g s) *ᵥ stabState g s :=
          Matrix.mulVec_mulVec _ _ _
      _ = signComplex (s a) • stabState g s := by
          rw [pauliStringMatrix_mul_stabProj hg s a, Matrix.smul_mulVec, hfix]
  have hsigned_fix : ∀ {r : ℕ} (gr : Fin r → PauliString n) (sr mask : Fin r → Bool),
      (∀ i : Fin r, pauliStringMatrix (gr i) *ᵥ stabState g s =
        signComplex (sr i) • stabState g s) →
      signedGenMatrix gr sr mask *ᵥ stabState g s = stabState g s := by
    intro r; induction r with
    | zero => intros; simp [signedGenMatrix]
    | succ r ihr =>
        intro gr sr mask hgi
        dsimp [signedGenMatrix]
        rw [← Matrix.mulVec_mulVec, ihr (Fin.tail gr) (Fin.tail sr) (Fin.tail mask)
          (fun i => hgi i.succ)]
        cases mask 0
        · simp
        · simp only [↓reduceIte, Matrix.smul_mulVec, hgi 0, smul_smul, signComplex_sq, one_smul]
  have hstab : IsStabilizerState (stabState g s) := by
    refine ⟨hnorm, Finset.univ.image (genProd g), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_bool]
    · intro P hP
      rcases Finset.mem_image.mp hP with ⟨mask, _, rfl⟩
      have hsf := hsigned_fix g s mask hgen
      rcases signedGenMatrix_eq_sign_pauliStringMatrix hg s mask with ⟨c, hc, hce⟩
      rw [hce, Matrix.smul_mulVec] at hsf
      rcases hc with rfl | rfl
      · left; simpa using hsf
      · right
        have hneg : -(pauliStringMatrix (genProd g mask) *ᵥ stabState g s) = stabState g s := by
          simpa using hsf
        funext y
        have hy := congrFun hneg y
        simp only [Pi.neg_apply] at hy ⊢
        linear_combination -hy
  exact ⟨hnorm, houter, hgen, hstab⟩

/-- Centralizer Completeness: if `g : Fin n → PauliString n` is pairwise commuting and independent,
then every `Q` commuting with all `g a` lies in `{genProd g mask}`. -/
lemma mem_image_genProd_iff_comm_all {n : ℕ} {g : Fin n → PauliString n}
    (hg : PairwiseComm g) (hinj : Function.Injective (genProd g)) (Q : PauliString n) :
    Q ∈ Finset.univ.image (genProd g) ↔ ∀ a : Fin n, pauliCommutes Q (g a) = true := by
  constructor
  · rintro hmem a
    rcases Finset.mem_image.mp hmem with ⟨mask, _, rfl⟩
    exact pauliCommutes_genProd_of_all g mask (g a) fun i => hg i a
  · intro hall
    by_contra hnot
    have hQ_stab : ∀ s : Fin n → Bool,
        pauliStringMatrix Q * stabProj g s =
          (star (stabState g s) ⬝ᵥ (pauliStringMatrix Q *ᵥ stabState g s)) • stabProj g s := by
      intro s
      rcases stabState_spec hg hinj s with ⟨_, houter, _, _⟩
      have hcomm_proj : pauliStringMatrix Q * stabProj g s = stabProj g s * pauliStringMatrix Q := by
        unfold stabProj
        rw [Matrix.mul_smul, Matrix.smul_mul,
          pauliStringMatrix_comm_stabProdRaw Q g s hall]
      have hfix : stabProj g s *ᵥ stabState g s = stabState g s :=
        (rankOneVec_spec (stabProj_conjTranspose hg s) (stabProj_sq hg s)
          (stabProj_trace hg hinj s)).2.1
      have hQvec : stabProj g s *ᵥ (pauliStringMatrix Q *ᵥ stabState g s) =
          pauliStringMatrix Q *ᵥ stabState g s := by
        rw [Matrix.mulVec_mulVec, ← hcomm_proj, ← Matrix.mulVec_mulVec, hfix]
      have heig : pauliStringMatrix Q *ᵥ stabState g s =
          (star (stabState g s) ⬝ᵥ (pauliStringMatrix Q *ᵥ stabState g s)) • stabState g s := by
        conv_lhs => rw [← hQvec]
        funext y
        rw [houter]
        let v := pauliStringMatrix Q *ᵥ stabState g s
        change (∑ z : QubitBasis n, (stabState g s y * star (stabState g s z)) * v z) =
          (∑ z : QubitBasis n, star (stabState g s z) * v z) * stabState g s y
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => ?_
        ring
      ext y z
      have hL : (pauliStringMatrix Q * stabProj g s) y z =
          (pauliStringMatrix Q *ᵥ stabState g s) y * star (stabState g s z) := by
        rw [Matrix.mul_apply, houter]
        simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ => ?_
        ring
      conv_lhs => rw [hL, heig]
      conv_rhs => rw [Matrix.smul_apply, houter]
      simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
    have hQ_decomp : pauliStringMatrix Q =
        ∑ s : Fin n → Bool,
          (star (stabState g s) ⬝ᵥ (pauliStringMatrix Q *ᵥ stabState g s)) • stabProj g s := by
      conv_lhs => rw [← Matrix.mul_one (pauliStringMatrix Q), ← sum_stabProj g]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => hQ_stab s
    have htr_proj : ∀ s : Fin n → Bool, (pauliStringMatrix Q * stabProj g s).trace = 0 := by
      intro s
      unfold stabProj
      rw [Matrix.mul_smul, stabProdRaw_eq_sum_signedGenMatrix, Matrix.mul_sum,
        Matrix.trace_smul, Matrix.trace_sum]
      simp only [smul_eq_mul]
      convert mul_zero (((2 : ℂ) ^ n)⁻¹)
      refine Finset.sum_eq_zero fun mask _ => ?_
      rcases signedGenMatrix_eq_sign_pauliStringMatrix hg s mask with ⟨c, _, hce⟩
      rw [hce, Matrix.mul_smul, Matrix.trace_smul, pauliStringMatrix_trace_mul]
      have hne : Q ≠ genProd g mask := fun he =>
        hnot (he ▸ Finset.mem_image_of_mem _ (Finset.mem_univ mask))
      simp [hne]
    have htr0 : (pauliStringMatrix Q *
        (∑ s : Fin n → Bool,
          (star (stabState g s) ⬝ᵥ (pauliStringMatrix Q *ᵥ stabState g s)) • stabProj g s)).trace = 0 := by
      rw [Finset.mul_sum, Matrix.trace_sum]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, htr_proj s, smul_zero]
    rw [← hQ_decomp, pauliStringMatrix_sq] at htr0
    have htr1 : (1 : Matrix (QubitBasis n) (QubitBasis n) ℂ).trace = (2 : ℂ) ^ n := by
      simp [Matrix.trace]
    rw [htr1] at htr0
    exact pow_ne_zero n (by norm_num) htr0

/-- Fiber-size lower bound on the centralizer of any `r`-tuple of Pauli strings:
`4^n ≤ 2^r * (centralizer g).card`. -/
lemma card_centralizer_mul_two_pow_ge {r n : ℕ} (g : Fin r → PauliString n) :
    4 ^ n ≤ 2 ^ r * (Finset.univ.filter fun Q : PauliString n =>
      ∀ a : Fin r, pauliCommutes Q (g a) = true).card := by
  let Φ : PauliString n → (Fin r → Bool) := fun Q a => !pauliCommutes Q (g a)
  let K : Finset (PauliString n) :=
    Finset.univ.filter fun Q : PauliString n => ∀ a : Fin r, pauliCommutes Q (g a) = true
  have hfiber_le : ∀ y : Fin r → Bool,
      (Finset.univ.filter fun Q : PauliString n => Φ Q = y).card ≤ K.card := by
    intro y
    by_cases hne : (Finset.univ.filter fun Q : PauliString n => Φ Q = y).Nonempty
    · rcases hne with ⟨Q₀, hQ₀⟩
      have hΦ₀ : Φ Q₀ = y := (Finset.mem_filter.mp hQ₀).2
      refine Finset.card_le_card_of_injOn (fun Q => pauliStringMul Q₀ Q) ?_ ?_
      · intro Q hQ
        have hΦQ : Φ Q = y := (Finset.mem_filter.mp (Finset.mem_coe.mp hQ)).2
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => ?_⟩)
        have hxor := not_pauliCommutes_mul_left Q₀ Q (g a)
        have ha₀ : (!pauliCommutes Q₀ (g a)) = y a := congrFun hΦ₀ a
        have haQ : (!pauliCommutes Q (g a)) = y a := congrFun hΦQ a
        rw [ha₀, haQ] at hxor
        simp at hxor
        exact hxor
      · intro Q₁ _ Q₂ _ heq
        dsimp only at heq
        calc Q₁ = pauliStringMul Q₀ (pauliStringMul Q₀ Q₁) := (pauliStringMul_cancel_left Q₀ Q₁).symm
          _ = pauliStringMul Q₀ (pauliStringMul Q₀ Q₂) := by rw [heq]
          _ = Q₂ := pauliStringMul_cancel_left Q₀ Q₂
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have hpart : (Finset.univ : Finset (PauliString n)).card =
      ∑ y : Fin r → Bool, (Finset.univ.filter fun Q : PauliString n => Φ Q = y).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext Q; simp
    · intro y₁ _ y₂ _ hne
      refine Finset.disjoint_left.mpr fun Q h1 h2 => hne ?_
      exact (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
  have huniv : (Finset.univ : Finset (PauliString n)).card = 4 ^ n := by
    simp
  rw [← huniv, hpart]
  calc (∑ y : Fin r → Bool, (Finset.univ.filter fun Q : PauliString n => Φ Q = y).card)
      ≤ ∑ _y : Fin r → Bool, K.card := Finset.sum_le_sum fun y _ => hfiber_le y
    _ = 2 ^ r * K.card := by simp

/-- Existence of destabilizers for every independent pairwise-commuting `n`-tuple `g`. -/
lemma exists_destabilizers_of_injective_genProd {n : ℕ} {g : Fin n → PauliString n}
    (hg : PairwiseComm g) (hinj : Function.Injective (genProd g)) :
    ∃ d : Fin n → PauliString n, ∀ a b : Fin n, pauliCommutes (g a) (d b) = (a != b) := by
  let Φ : PauliString n → (Fin n → Bool) := fun Q a => !pauliCommutes Q (g a)
  let K : Finset (PauliString n) :=
    Finset.univ.filter fun Q : PauliString n => ∀ a : Fin n, pauliCommutes Q (g a) = true
  have hK_eq : K = Finset.univ.image (genProd g) := by
    ext Q
    simp [K, mem_image_genProd_iff_comm_all hg hinj Q]
  have hK_card : K.card = 2 ^ n := by
    rw [hK_eq, Finset.card_image_of_injective _ hinj]
    simp
  have hfiber_le : ∀ y : Fin n → Bool,
      (Finset.univ.filter fun Q : PauliString n => Φ Q = y).card ≤ 2 ^ n := by
    intro y
    rw [← hK_card]
    by_cases hne : (Finset.univ.filter fun Q : PauliString n => Φ Q = y).Nonempty
    · rcases hne with ⟨Q₀, hQ₀⟩
      have hΦ₀ : Φ Q₀ = y := (Finset.mem_filter.mp hQ₀).2
      refine Finset.card_le_card_of_injOn (fun Q => pauliStringMul Q₀ Q) ?_ ?_
      · intro Q hQ
        have hΦQ : Φ Q = y := (Finset.mem_filter.mp (Finset.mem_coe.mp hQ)).2
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => ?_⟩)
        have hxor := not_pauliCommutes_mul_left Q₀ Q (g a)
        have ha₀ : (!pauliCommutes Q₀ (g a)) = y a := congrFun hΦ₀ a
        have haQ : (!pauliCommutes Q (g a)) = y a := congrFun hΦQ a
        rw [ha₀, haQ] at hxor
        simp at hxor
        exact hxor
      · intro Q₁ _ Q₂ _ heq
        dsimp only at heq
        calc Q₁ = pauliStringMul Q₀ (pauliStringMul Q₀ Q₁) := (pauliStringMul_cancel_left Q₀ Q₁).symm
          _ = pauliStringMul Q₀ (pauliStringMul Q₀ Q₂) := by rw [heq]
          _ = Q₂ := pauliStringMul_cancel_left Q₀ Q₂
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have hsum_eq : (∑ y : Fin n → Bool,
      (Finset.univ.filter fun Q : PauliString n => Φ Q = y).card) =
      ∑ _y : Fin n → Bool, 2 ^ n := by
    have h1 : (∑ y : Fin n → Bool,
        (Finset.univ.filter fun Q : PauliString n => Φ Q = y).card) = 4 ^ n := by
      have huniv : (Finset.univ : Finset (PauliString n)).card = 4 ^ n := by
        simp
      rw [← huniv, ← Finset.card_biUnion]
      · congr 1; ext Q; simp
      · intro y₁ _ y₂ _ hne
        refine Finset.disjoint_left.mpr fun Q h1 h2 => hne ?_
        exact (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
    have h2 : (∑ _y : Fin n → Bool, 2 ^ n) = 4 ^ n := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, smul_eq_mul, ← pow_add]
      have h4 : (4 : ℕ) ^ n = (2 ^ 2) ^ n := rfl
      rw [h4, ← pow_mul, Nat.two_mul]
    rw [h1, h2]
  have hsurj : ∀ y : Fin n → Bool, ∃ Q : PauliString n, Φ Q = y := by
    intro y
    have hcard_eq : (Finset.univ.filter fun Q : PauliString n => Φ Q = y).card = 2 ^ n := by
      by_contra hlt_ne
      have hlt : (Finset.univ.filter fun Q : PauliString n => Φ Q = y).card < 2 ^ n :=
        lt_of_le_of_ne (hfiber_le y) hlt_ne
      have hstrict := Finset.sum_lt_sum (fun y' _ => hfiber_le y') ⟨y, Finset.mem_univ y, hlt⟩
      omega
    have hpos : 0 < (Finset.univ.filter fun Q : PauliString n => Φ Q = y).card := by
      rw [hcard_eq]; positivity
    rcases Finset.card_pos.mp hpos with ⟨Q, hQ⟩
    exact ⟨Q, (Finset.mem_filter.mp hQ).2⟩
  refine ⟨fun b => Classical.choose (hsurj fun a => decide (a = b)), fun a b => ?_⟩
  have hspec := congrFun (Classical.choose_spec (hsurj fun a' => decide (a' = b))) a
  dsimp [Φ] at hspec
  rw [pauliCommutes_symm]
  have hneg := congrArg Bool.not hspec
  rw [Bool.not_not] at hneg
  rw [hneg]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

/-! ### Convex Expectation Decomposition Across the `2^n` Stabilizer Basis States -/

lemma expectation_stabProj {n : ℕ} {g : Fin n → PauliString n} (hg : PairwiseComm g)
    (hinj : Function.Injective (genProd g)) (s : Fin n → Bool) (ψ : QubitBasis n → ℂ) :
    expectation (stabProj g s) ψ = ‖star (stabState g s) ⬝ᵥ ψ‖ ^ 2 := by
  rcases stabState_spec hg hinj s with ⟨_, houter, _, _⟩
  let φ := stabState g s
  have hdot : star ψ ⬝ᵥ (stabProj g s *ᵥ ψ) = (((‖star φ ⬝ᵥ ψ‖ ^ 2 : ℝ)) : ℂ) := by
    rw [houter]
    have hprod :
        star ψ ⬝ᵥ (Matrix.of (fun y z => φ y * star (φ z)) *ᵥ ψ) =
          star (star φ ⬝ᵥ ψ) * (star φ ⬝ᵥ ψ) := by
      have hL : star ψ ⬝ᵥ (Matrix.of (fun y z => φ y * star (φ z)) *ᵥ ψ) =
          (∑ y : QubitBasis n, star (ψ y) * φ y) *
            (∑ z : QubitBasis n, star (φ z) * ψ z) := by
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
      have hR : star (star φ ⬝ᵥ ψ) = ∑ y : QubitBasis n, star (ψ y) * φ y := by
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
        refine Finset.sum_congr rfl fun y _ => mul_comm _ _
      rw [hL, hR]
      rfl
    rw [hprod, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold expectation
  rw [hdot, Complex.ofReal_re]

lemma sum_weights_stabState_expectation {n : ℕ} {g : Fin n → PauliString n}
    (hg : PairwiseComm g) (hinj : Function.Injective (genProd g))
    {H : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hH : H.IsHermitian)
    {ψ : QubitBasis n → ℂ} (_hψ : vecNormSq ψ = 1) :
    (∑ s : Fin n → Bool,
        expectation (stabProj g s) ψ * expectation H (stabState g s)) =
      ∑ P ∈ Finset.univ.image (genProd g),
        (pauliCoeff H P).re * expectation (pauliStringMatrix P) ψ := by
  have hP_in : ∀ P ∈ Finset.univ.image (genProd g),
      (∑ s : Fin n → Bool,
          expectation (stabProj g s) ψ * expectation (pauliStringMatrix P) (stabState g s)) =
        expectation (pauliStringMatrix P) ψ := by
    intro P hP
    rcases Finset.mem_image.mp hP with ⟨mask, _, rfl⟩
    let P₀ := genProd g mask
    have hdecomp : pauliStringMatrix P₀ =
        ∑ s : Fin n → Bool,
          ((expectation (pauliStringMatrix P₀) (stabState g s) : ℝ) : ℂ) • stabProj g s := by
      conv_lhs => rw [← Matrix.mul_one (pauliStringMatrix P₀), ← sum_stabProj g]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rcases stabState_spec hg hinj s with ⟨hnorm, houter, hgen, _⟩
      -- `stabState g s` is a `±1` eigenvector of `pauliStringMatrix P₀`
      have heig : pauliStringMatrix P₀ *ᵥ stabState g s =
          ((expectation (pauliStringMatrix P₀) (stabState g s) : ℝ) : ℂ) • stabState g s := by
        have hsigned_fix : ∀ {r : ℕ} (gr : Fin r → PauliString n) (sr mr : Fin r → Bool),
            (∀ i : Fin r, pauliStringMatrix (gr i) *ᵥ stabState g s =
              signComplex (sr i) • stabState g s) →
            signedGenMatrix gr sr mr *ᵥ stabState g s = stabState g s := by
          intro r; induction r with
          | zero => intros; simp [signedGenMatrix]
          | succ r ihr =>
              intro gr sr mr hgi
              dsimp [signedGenMatrix]
              rw [← Matrix.mulVec_mulVec, ihr (Fin.tail gr) (Fin.tail sr) (Fin.tail mr)
                (fun i => hgi i.succ)]
              cases mr 0
              · simp
              · simp only [↓reduceIte, Matrix.smul_mulVec, hgi 0, smul_smul, signComplex_sq, one_smul]
        have hsf := hsigned_fix g s mask hgen
        rcases signedGenMatrix_eq_sign_pauliStringMatrix hg s mask with ⟨c, hc, hce⟩
        rw [hce, Matrix.smul_mulVec] at hsf
        rcases hc with rfl | rfl
        · simp only [one_smul] at hsf
          have hexp1 : expectation (pauliStringMatrix P₀) (stabState g s) = 1 :=
            expectation_of_mulVec_real_smul hnorm (c := 1) (by simpa [P₀] using hsf)
          rw [hexp1]
          simpa [P₀] using hsf
        · have hneg : pauliStringMatrix P₀ *ᵥ stabState g s = ((-1 : ℝ) : ℂ) • stabState g s := by
            funext y
            have hy := congrFun hsf y
            simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_one] at hy ⊢
            dsimp [P₀]
            linear_combination -hy
          have hexp1 : expectation (pauliStringMatrix P₀) (stabState g s) = -1 :=
            expectation_of_mulVec_real_smul hnorm (c := -1) hneg
          rw [hexp1]; exact hneg
      ext y z
      have hL : (pauliStringMatrix P₀ * stabProj g s) y z =
          (pauliStringMatrix P₀ *ᵥ stabState g s) y * star (stabState g s z) := by
        rw [Matrix.mul_apply, houter]
        simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ => ?_
        ring
      conv_lhs => rw [hL, heig]
      conv_rhs => rw [Matrix.smul_apply, houter]
      simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
    conv_rhs => rw [hdecomp]
    rw [expectation_sum]
    refine Finset.sum_congr rfl fun s _ => mul_comm _ _
  have hQ_out : ∀ Q : PauliString n, Q ∉ Finset.univ.image (genProd g) →
      ∀ s : Fin n → Bool, expectation (pauliStringMatrix Q) (stabState g s) = 0 := by
    intro Q hQ s
    have hnotall : ¬(∀ a : Fin n, pauliCommutes Q (g a) = true) :=
      fun hall => hQ ((mem_image_genProd_iff_comm_all hg hinj Q).mpr hall)
    push Not at hnotall
    rcases hnotall with ⟨a, ha⟩
    have hfalse : pauliCommutes Q (g a) = false := Bool.eq_false_iff.mpr ha
    have hgen := (stabState_spec hg hinj s).2.2.1 a
    have heig_or : pauliStringMatrix (g a) *ᵥ stabState g s = stabState g s ∨
        pauliStringMatrix (g a) *ᵥ stabState g s = -stabState g s := by
      cases hs : s a
      · left; simpa [hs, signComplex] using hgen
      · right; simpa [hs, signComplex] using hgen
    exact expectation_eq_zero_of_anticomm_eigenvec hfalse heig_or
  have hexpH : ∀ s : Fin n → Bool,
      expectation H (stabState g s) =
        ∑ P ∈ Finset.univ.image (genProd g),
          (pauliCoeff H P).re * expectation (pauliStringMatrix P) (stabState g s) := by
    intro s
    rw [expectation_pauli_expansion hH (stabState g s)]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (genProd g)))]
    intro Q _ hQ
    rw [hQ_out Q hQ s, mul_zero]
  simp_rw [hexpH, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P hP => ?_
  have hpull :
      (∑ s : Fin n → Bool,
          expectation (stabProj g s) ψ *
            ((pauliCoeff H P).re * expectation (pauliStringMatrix P) (stabState g s))) =
        (pauliCoeff H P).re *
          ∑ s : Fin n → Bool,
            expectation (stabProj g s) ψ * expectation (pauliStringMatrix P) (stabState g s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [hpull, hP_in P hP]

/-! ## 5. Greedy Maximal Commuting Subgroup and Proof of `Claim.pauliOneNorm_stabilizer_rounding` -/

lemma exists_greedy_commuting_generators {n : ℕ} (w : PauliString n → ℝ) :
    ∀ r : ℕ, r ≤ n →
      ∃ g : Fin r → PauliString n,
        PairwiseComm g ∧
        Function.Injective (genProd g) ∧
        ∀ Q : PauliString n, Q ∉ Finset.univ.image (genProd g) →
          (∀ a : Fin r, pauliCommutes Q (g a) = true) ∨
          ∃ a : Fin r, pauliCommutes Q (g a) = false ∧ w Q ≤ w (g a)
  | 0, _ =>
      ⟨Fin.elim0, fun a => Fin.elim0 a,
        fun m₁ m₂ _ => Subsingleton.elim m₁ m₂,
        fun _ _ => Or.inl fun a => Fin.elim0 a⟩
  | r + 1, hr => by
      rcases exists_greedy_commuting_generators w r (Nat.le_of_succ_le hr) with
        ⟨g, hg, hinj, hinv⟩
      let S : Finset (PauliString n) := Finset.univ.image (genProd g)
      let C : Finset (PauliString n) :=
        Finset.univ.filter fun Q : PauliString n => ∀ a : Fin r, pauliCommutes Q (g a) = true
      let U : Finset (PauliString n) := C \ S
      have hS_card : S.card = 2 ^ r := by
        dsimp [S]
        rw [Finset.card_image_of_injective _ hinj]
        simp
      have hU_ne : U.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
        have hCS : C.card ≤ S.card := Finset.card_le_card hempty
        have hcent := card_centralizer_mul_two_pow_ge g
        change 4 ^ n ≤ 2 ^ r * C.card at hcent
        have hmul_le : 2 ^ r * C.card ≤ 2 ^ (2 * r) := by
          calc 2 ^ r * C.card ≤ 2 ^ r * S.card := Nat.mul_le_mul_left _ hCS
            _ = 2 ^ r * 2 ^ r := by rw [hS_card]
            _ = 2 ^ (2 * r) := by rw [Nat.two_mul, pow_add]
        have h4eq : 4 ^ n = 2 ^ (2 * n) := by
          have : (4 : ℕ) = 2 ^ 2 := rfl
          rw [this, ← pow_mul]
        have hpow_lt : 2 ^ (2 * r) < 2 ^ (2 * n) :=
          Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
        omega
      rcases Finset.exists_max_image U w hU_ne with ⟨P_star, hP_mem, hP_max⟩
      have hP_inC : P_star ∈ C := (Finset.mem_sdiff.mp hP_mem).1
      have hP_notS : P_star ∉ S := (Finset.mem_sdiff.mp hP_mem).2
      have hP_comm : ∀ a : Fin r, pauliCommutes P_star (g a) = true :=
        (Finset.mem_filter.mp hP_inC).2
      let g' : Fin (r + 1) → PauliString n := Fin.cons P_star g
      have hg' : PairwiseComm g' := by
        intro a b
        refine Fin.cases ?_ ?_ a
        · refine Fin.cases ?_ ?_ b
          · exact pauliCommutes_self P_star
          · intro b'; exact hP_comm b'
        · intro a'
          refine Fin.cases ?_ ?_ b
          · rw [pauliCommutes_symm]; exact hP_comm a'
          · intro b'; exact hg a' b'
      have hinj' : Function.Injective (genProd g') := by
        intro m₁ m₂ heq
        dsimp [genProd, g'] at heq
        simp only [Fin.cons_zero, Fin.tail_cons] at heq
        cases hm1 : m₁ 0 <;> cases hm2 : m₂ 0
        · simp only [hm1, hm2, Bool.false_eq_true, ↓reduceIte] at heq
          have ht : Fin.tail m₁ = Fin.tail m₂ := hinj heq
          rw [← Fin.cons_self_tail m₁, ← Fin.cons_self_tail m₂, hm1, hm2, ht]
        · simp only [hm1, hm2, Bool.false_eq_true, ↓reduceIte] at heq
          exfalso; apply hP_notS
          have hP_eq : P_star =
              pauliStringMul (genProd g (Fin.tail m₁)) (genProd g (Fin.tail m₂)) := by
            calc P_star
                = pauliStringMul (pauliStringMul P_star (genProd g (Fin.tail m₂)))
                    (genProd g (Fin.tail m₂)) := by
                    rw [pauliStringMul_assoc, pauliStringMul_self, pauliStringMul_zero_right]
              _ = pauliStringMul (genProd g (Fin.tail m₁)) (genProd g (Fin.tail m₂)) := by
                    rw [← heq]
          rw [hP_eq, ← genProd_xor]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        · simp only [hm1, hm2, Bool.false_eq_true, ↓reduceIte] at heq
          exfalso; apply hP_notS
          have hP_eq : P_star =
              pauliStringMul (genProd g (Fin.tail m₂)) (genProd g (Fin.tail m₁)) := by
            calc P_star
                = pauliStringMul (pauliStringMul P_star (genProd g (Fin.tail m₁)))
                    (genProd g (Fin.tail m₁)) := by
                    rw [pauliStringMul_assoc, pauliStringMul_self, pauliStringMul_zero_right]
              _ = pauliStringMul (genProd g (Fin.tail m₂)) (genProd g (Fin.tail m₁)) := by
                    rw [heq]
          rw [hP_eq, ← genProd_xor]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        · simp only [hm1, hm2, ↓reduceIte] at heq
          have heq_tail : genProd g (Fin.tail m₁) = genProd g (Fin.tail m₂) := by
            calc genProd g (Fin.tail m₁)
                = pauliStringMul P_star (pauliStringMul P_star (genProd g (Fin.tail m₁))) :=
                    (pauliStringMul_cancel_left P_star _).symm
              _ = genProd g (Fin.tail m₂) := by rw [heq, pauliStringMul_cancel_left]
          have ht : Fin.tail m₁ = Fin.tail m₂ := hinj heq_tail
          rw [← Fin.cons_self_tail m₁, ← Fin.cons_self_tail m₂, hm1, hm2, ht]
      refine ⟨g', hg', hinj', fun Q hQ' => ?_⟩
      have hQ_notS : Q ∉ S := by
        intro hQS
        rcases Finset.mem_image.mp hQS with ⟨m, _, rfl⟩
        apply hQ'
        have hm' : genProd g m = genProd g' (Fin.cons false m) := by
          simp [genProd, g']
        rw [hm']
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rcases hinv Q hQ_notS with hall | ⟨a, hanti, hwle⟩
      · by_cases hQP : pauliCommutes Q P_star = true
        · left
          intro a
          refine Fin.cases ?_ ?_ a
          · exact hQP
          · intro a'; exact hall a'
        · right
          have hfalse : pauliCommutes Q P_star = false := Bool.eq_false_iff.mpr hQP
          have hQU : Q ∈ U := Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ Q, hall⟩, hQ_notS⟩
          exact ⟨0, hfalse, hP_max Q hQU⟩
      · exact Or.inr ⟨a.succ, hanti, hwle⟩

/-- Constructive stabilizer-destabilizer rounding theorem producing `(g, s, d)` together with the
stabilizer state `stabState g s` achieving `⟨φ|H|φ⟩ ≥ 1 - (2 + √2) ε - (1 + √2) δ₁`. -/
theorem exists_stabilizer_tableau_rounding {n : ℕ}
    {H : Matrix (QubitBasis n) (QubitBasis n) ℂ} {ε δ₁ : ℝ}
    (hH : H.IsHermitian) (_hε : 0 ≤ ε) (_hδ : 0 ≤ δ₁)
    (hnorm1 : pauliOneNorm H ≤ 1 + δ₁)
    (heig : HasMaxEigenvalueAtLeast H (1 - ε)) :
    ∃ (g : Fin n → PauliString n) (s : Fin n → Bool) (d : Fin n → PauliString n),
      PairwiseComm g ∧
      (∀ a b : Fin n, pauliCommutes (g a) (d b) = (a != b)) ∧
      IsStabilizerState (stabState g s) ∧
      1 - (2 + Real.sqrt 2) * ε - (1 + Real.sqrt 2) * δ₁ ≤
        expectation H (stabState g s) := by
  rcases heig with ⟨ψ, hψ_norm, hψ_exp⟩
  let x : PauliString n → ℝ := fun P => expectation (pauliStringMatrix P) ψ
  let β : PauliString n → ℝ := fun P => (pauliCoeff H P).re
  rcases exists_greedy_commuting_generators (fun P => |x P|) n le_rfl with
    ⟨g, hg, hinj, hgreedy⟩
  rcases exists_destabilizers_of_injective_genProd hg hinj with ⟨d, hgd⟩
  let S : Finset (PauliString n) := Finset.univ.image (genProd g)
  let Sc : Finset (PauliString n) := Finset.univ \ S
  have hSc_bound : ∀ Q ∈ Sc, |x Q| ≤ 1 / Real.sqrt 2 := by
    intro Q hQ
    have hnotS : Q ∉ S := (Finset.mem_sdiff.mp hQ).2
    rcases hgreedy Q hnotS with hall | ⟨a, hanti, hwle⟩
    · exact (hnotS ((mem_image_genProd_iff_comm_all hg hinj Q).mpr hall)).elim
    · have hcircle := sq_add_sq_expectation_le_one_of_anticomm hanti hψ_norm
      change (x Q) ^ 2 + (x (g a)) ^ 2 ≤ 1 at hcircle
      have hsq_le : |x Q| ^ 2 ≤ |x (g a)| ^ 2 :=
        sq_le_sq.mpr (by simpa using hwle)
      have h2sq : 2 * (x Q) ^ 2 ≤ 1 := by
        have h1 : |x Q| ^ 2 = (x Q) ^ 2 := sq_abs (x Q)
        have h2 : |x (g a)| ^ 2 = (x (g a)) ^ 2 := sq_abs (x (g a))
        linarith
      have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hsq_div : |x Q| ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num), sq_abs]
        linarith
      exact le_of_sq_le_sq hsq_div (le_of_lt (one_div_pos.mpr hsqrt2_pos))
  have h1norm_eq : (∑ P ∈ S, |β P|) + (∑ Q ∈ Sc, |β Q|) = pauliOneNorm H := by
    have hunion : S ∪ Sc = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
    have hdisj : Disjoint S Sc := Finset.disjoint_sdiff
    rw [← Finset.sum_union hdisj, hunion]
    unfold pauliOneNorm
    exact Finset.sum_congr rfl fun P _ => (norm_pauliCoeff_of_isHermitian hH P).symm
  have hexp_split : (∑ P ∈ S, β P * x P) + (∑ Q ∈ Sc, β Q * x Q) = expectation H ψ := by
    have hunion : S ∪ Sc = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
    have hdisj : Disjoint S Sc := Finset.disjoint_sdiff
    rw [← Finset.sum_union hdisj, hunion, expectation_pauli_expansion hH ψ]
  have hS_le : (∑ P ∈ S, β P * x P) ≤ ∑ P ∈ S, |β P| := by
    refine Finset.sum_le_sum fun P _ => ?_
    have hx1 : |x P| ≤ 1 := abs_expectation_pauli_le_one P hψ_norm
    calc β P * x P ≤ |β P * x P| := le_abs_self _
      _ = |β P| * |x P| := abs_mul (β P) (x P)
      _ ≤ |β P| * 1 := mul_le_mul_of_nonneg_left hx1 (abs_nonneg _)
      _ = |β P| := mul_one _
  have hSc_le : (∑ Q ∈ Sc, β Q * x Q) ≤ (1 / Real.sqrt 2) * ∑ Q ∈ Sc, |β Q| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun Q hQ => ?_
    calc β Q * x Q ≤ |β Q * x Q| := le_abs_self _
      _ = |β Q| * |x Q| := abs_mul (β Q) (x Q)
      _ ≤ |β Q| * (1 / Real.sqrt 2) :=
          mul_le_mul_of_nonneg_left (hSc_bound Q hQ) (abs_nonneg _)
      _ = (1 / Real.sqrt 2) * |β Q| := mul_comm _ _
  have hgap : (1 - 1 / Real.sqrt 2) * (∑ Q ∈ Sc, |β Q|) ≤ ε + δ₁ := by
    linarith [hψ_exp, hexp_split, hS_le, hSc_le, h1norm_eq, hnorm1]
  have hratio_id : (1 + Real.sqrt 2) * (1 - 1 / Real.sqrt 2) = 1 / Real.sqrt 2 := by
    have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hs2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hs2_ne]
    nlinarith [hs2_sq]
  have hSc_loss : (∑ Q ∈ Sc, β Q * x Q) ≤ (1 + Real.sqrt 2) * (ε + δ₁) := by
    have h1p : 0 ≤ 1 + Real.sqrt 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hgap h1p
    rw [← mul_assoc, hratio_id] at hmul
    exact le_trans hSc_le hmul
  have hS_lower :
      1 - (2 + Real.sqrt 2) * ε - (1 + Real.sqrt 2) * δ₁ ≤ ∑ P ∈ S, β P * x P := by
    linarith [hψ_exp, hexp_split, hSc_loss]
  have havg := sum_weights_stabState_expectation hg hinj hH hψ_norm
  change (∑ s : Fin n → Bool,
      expectation (stabProj g s) ψ * expectation H (stabState g s)) =
    ∑ P ∈ S, β P * x P at havg
  have hp_nonneg : ∀ s : Fin n → Bool, 0 ≤ expectation (stabProj g s) ψ := fun s => by
    rw [expectation_stabProj hg hinj s ψ]
    exact sq_nonneg _
  have hp_sum1 : (∑ s : Fin n → Bool, expectation (stabProj g s) ψ) = 1 := by
    have hsum : (∑ s : Fin n → Bool, expectation (stabProj g s) ψ) =
        expectation (∑ s : Fin n → Bool, ((1 : ℝ) : ℂ) • stabProj g s) ψ := by
      rw [expectation_sum]
      simp
    rw [hsum]
    simp only [Complex.ofReal_one, one_smul, sum_stabProj, expectation_one, hψ_norm]
  have huniv_ne : (Finset.univ : Finset (Fin n → Bool)).Nonempty :=
    ⟨fun _ => false, Finset.mem_univ _⟩
  rcases Finset.exists_max_image Finset.univ (fun s => expectation H (stabState g s)) huniv_ne with
    ⟨s_star, _, hs_max⟩
  have hmax_ge :
      (∑ s : Fin n → Bool,
          expectation (stabProj g s) ψ * expectation H (stabState g s)) ≤
        expectation H (stabState g s_star) := by
    calc (∑ s : Fin n → Bool,
            expectation (stabProj g s) ψ * expectation H (stabState g s))
        ≤ ∑ s : Fin n → Bool,
            expectation (stabProj g s) ψ * expectation H (stabState g s_star) := by
            refine Finset.sum_le_sum fun s _ =>
              mul_le_mul_of_nonneg_left (hs_max s (Finset.mem_univ s)) (hp_nonneg s)
      _ = (∑ s : Fin n → Bool, expectation (stabProj g s) ψ) *
            expectation H (stabState g s_star) := (Finset.sum_mul _ _ _).symm
      _ = expectation H (stabState g s_star) := by rw [hp_sum1, one_mul]
  refine ⟨g, s_star, d, hg, hgd, (stabState_spec hg hinj s_star).2.2.2, ?_⟩
  linarith [hS_lower, havg, hmax_ge]

/-- **Proof of Claim 1 (`Claim.pauliOneNorm_stabilizer_rounding`):**
For every `n ≥ 1` and every `n`-qubit Hermitian Hamiltonian `H` with `‖H‖_{P,1} ≤ 1 + δ₁` and
`λ_max(H) ≥ 1 - ε` (`ε, δ₁ ≥ 0`), there exists a pure `n`-qubit stabilizer state `φ` satisfying
`⟨φ|H|φ⟩ ≥ 1 - (2 + √2) ε - (1 + √2) δ₁`. -/
public theorem pauliOneNorm_stabilizer_rounding_proof :
    Claim.pauliOneNorm_stabilizer_rounding := by
  intro n _hn H ε δ₁ hH hε hδ hnorm1 heig
  rcases exists_stabilizer_tableau_rounding hH hε hδ hnorm1 heig with
    ⟨g, s, _d, _hg, _hgd, hstab, hbound⟩
  exact ⟨stabState g s, hstab, hbound⟩

end TruthMines.Results.PauliOneNormAmplification
