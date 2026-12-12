import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TruthMines.DixmierConjecture.FractionalWeylAndMultiRootWronskian

/-!
# Operator-Level Quantum Central Theorem and Multi-Root Crossing-Face GCD Degree Bounds

Proves the Quantum Joseph Commutator Lemma and Quantum GGV Central Theorem directly on actual
operator pairs `P, Q : FractionalWeyl l K` (`Q * P - P * Q = 1`, `1 ≤ l`) and `P0, Q0 : WeylAlgebra 1 K`
(`Q0 * P0 - P0 * Q0 = 1`), derives proportional UFD power factorization `R^m, R^n`, the explicit
`(1, 1)`-degree inequality `u + v ≤ B = Nat.gcd (weylTotalDeg P0) (weylTotalDeg Q0)`, and the
dehomogenized `IsReducedWronskianPair` multi-root partition directly from `WeylAlgebra 1 K`, and
establishes sharp multi-root (`d ≥ 2`, `d ≥ 3`, `d ≥ 4`, and general `d ≥ 1`) crossing-face and GCD
degree bounds strictly beyond Guccione–Guccione–Valqui (`arXiv:1111.6100` Prop. 7.3(6), `d = 1`),
paired with explicit machine-checked polynomial sharpness witnesses at `u + v = 16` (`d = 2`) and
`u + v = 21` (`d = 3`).
-/

namespace TruthMines.DixmierConjecture

open scoped BigOperators Classical

/-! ### 1. Single-Linear-Factor Wronskian Integer-Pole Obstruction -/

section SingleLinearFactorWronskianPoleObstruction

private theorem linearRootFactor_deriv_pow_mul {K : Type*} [CommRing K] (cLead z : K) :
    ∀ (k : ℕ),
      (Polynomial.C cLead * linearRootFactor z ^ (k + 1)).derivative =
        (Polynomial.C cLead * linearRootFactor z ^ k) *
          Polynomial.C (-(((k + 1 : ℕ) : K) * z))
  | 0 => by
    have hd : (linearRootFactor z).derivative = Polynomial.C (-z) := by
      unfold linearRootFactor
      rw [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_C_mul,
        Polynomial.derivative_X, mul_one, zero_sub, Polynomial.C_neg]
    rw [pow_one, pow_zero, mul_one, Polynomial.derivative_C_mul, hd]
    push_cast; simp [Polynomial.C_neg]
  | k + 1 => by
    have ih := linearRootFactor_deriv_pow_mul cLead z k
    have hd : (linearRootFactor z).derivative = Polynomial.C (-z) := by
      unfold linearRootFactor
      rw [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_C_mul,
        Polynomial.derivative_X, mul_one, zero_sub, Polynomial.C_neg]
    have hsplit :
        Polynomial.C cLead * linearRootFactor z ^ (k + 1 + 1) =
          (Polynomial.C cLead * linearRootFactor z ^ (k + 1)) * linearRootFactor z := by
      rw [pow_succ, mul_assoc]
    rw [hsplit, Polynomial.derivative_mul, ih, hd]
    have hpow :
        (Polynomial.C cLead * linearRootFactor z ^ k) * linearRootFactor z =
          Polynomial.C cLead * linearRootFactor z ^ (k + 1) := by
      rw [pow_succ, mul_assoc]
    calc
      (Polynomial.C cLead * linearRootFactor z ^ k) * Polynomial.C (-(((k + 1 : ℕ) : K) * z)) *
          linearRootFactor z +
        (Polynomial.C cLead * linearRootFactor z ^ (k + 1)) * Polynomial.C (-z)
        = (Polynomial.C cLead * linearRootFactor z ^ (k + 1)) *
            (Polynomial.C (-(((k + 1 : ℕ) : K) * z)) + Polynomial.C (-z)) := by
          rw [← hpow]; ring
      _ = (Polynomial.C cLead * linearRootFactor z ^ (k + 1)) *
            Polynomial.C (-(((k + 1 + 1 : ℕ) : K) * z)) := by
          rw [← Polynomial.C_add]
          congr 2
          push_cast; ring

/-- **Single-Linear-Factor Wronskian Integer-Pole Obstruction
(`wronskian_singleLinearFactor_int_pole_impossible`)**:
over any characteristic-zero field `K`, if `gBar = C cLead * (1 - z X)^gam` (`1 ≤ gam`,
`cLead ≠ 0`, `z ≠ 0`) and `hTilde` (`hTilde(0) = 1`) satisfy
`C aLeft * gBar * (hTilde - 1) = X * (C bPos * gBar' * hTilde - C cRight * hTilde' * gBar)`
with `aLeft = bPos * gam - cRight * d`, `0 < bPos`, and `0 < cRight`, then `-aLeft` cannot equal
`cRight * mNat` for any `1 ≤ mNat < d`. -/
theorem wronskian_singleLinearFactor_int_pole_impossible {K : Type*} [Field K] [CharZero K]
    {aLeft bPos cRight : ℤ} {d gam mNat : ℕ} {cLead z : K} {hTilde : Polynomial K}
    (_hbPos : 0 < bPos) (hcRight : 0 < cRight)
    (hgam : 1 ≤ gam) (hmPos : 1 ≤ mNat) (hmLt : mNat < d)
    (haRel : aLeft = bPos * (gam : ℤ) - cRight * (d : ℤ))
    (haPole : -aLeft = cRight * (mNat : ℤ))
    (hcLead : cLead ≠ 0) (hz : z ≠ 0) (hhZero : hTilde.eval 0 = 1)
    (hw :
      Polynomial.C (aLeft : K) * (Polynomial.C cLead * linearRootFactor z ^ gam) * (hTilde - 1) =
        Polynomial.X *
          (Polynomial.C (bPos : K) *
              (Polynomial.C cLead * linearRootFactor z ^ gam).derivative * hTilde -
            Polynomial.C (cRight : K) * hTilde.derivative *
              (Polynomial.C cLead * linearRootFactor z ^ gam))) :
    False := by
  have hkEq : gam = (gam - 1) + 1 := by omega
  let pref : Polynomial K := Polynomial.C cLead * linearRootFactor z ^ (gam - 1)
  have hlinNe : linearRootFactor z ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    unfold linearRootFactor at hev
    simp at hev
  have hprefNe : pref ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hcLead) (pow_ne_zero (gam - 1) hlinNe)
  have hgSplit : Polynomial.C cLead * linearRootFactor z ^ gam = pref * linearRootFactor z := by
    dsimp [pref]
    conv_lhs => rw [hkEq, pow_succ]
    rw [mul_assoc]
  have hdgSplit :
      (Polynomial.C cLead * linearRootFactor z ^ gam).derivative =
        pref * Polynomial.C (-((gam : K) * z)) := by
    dsimp [pref]
    conv_lhs => rw [hkEq]
    rw [linearRootFactor_deriv_pow_mul, ← hkEq]
  have hbgEq : bPos * (gam : ℤ) = cRight * ((d - mNat : ℕ) : ℤ) := by
    have hcast : ((d - mNat : ℕ) : ℤ) = (d : ℤ) - (mNat : ℤ) := by omega
    rw [hcast]; linarith
  have haEq : aLeft = -(cRight * (mNat : ℤ)) := by linarith
  have hcRightNe : (cRight : K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  -- Cancel `pref * C (-(cRight : K))` to obtain the normalized first-order ODE for `hTilde`:
  have hode :
      Polynomial.C (mNat : K) * linearRootFactor z * (hTilde - 1) =
        Polynomial.X *
          (Polynomial.C (((d - mNat : ℕ) : K) * z) * hTilde +
            linearRootFactor z * hTilde.derivative) := by
    apply mul_left_cancel₀ hprefNe
    apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (neg_ne_zero.mpr hcRightNe))
    have hw' := hw
    rw [hdgSplit, hgSplit] at hw'
    have hC1 :
        Polynomial.C (-(cRight : K)) * Polynomial.C (mNat : K) = Polynomial.C (aLeft : K) := by
      rw [← Polynomial.C_mul]
      congr 1
      have h : (aLeft : K) = -((cRight : K) * (mNat : K)) := by exact_mod_cast haEq
      linear_combination -h
    have hC2 :
        Polynomial.C (-(cRight : K)) * Polynomial.C (((d - mNat : ℕ) : K) * z) =
          Polynomial.C (bPos : K) * Polynomial.C (-((gam : K) * z)) := by
      rw [← Polynomial.C_mul, ← Polynomial.C_mul]
      congr 1
      have h : (bPos : K) * (gam : K) = (cRight : K) * ((d - mNat : ℕ) : K) := by
        exact_mod_cast hbgEq
      linear_combination z * h
    have hC3 : Polynomial.C (-(cRight : K)) = -Polynomial.C (cRight : K) := Polynomial.C_neg
    calc
      Polynomial.C (-(cRight : K)) *
          (pref * (Polynomial.C (mNat : K) * linearRootFactor z * (hTilde - 1)))
        = pref * ((Polynomial.C (-(cRight : K)) * Polynomial.C (mNat : K)) *
            linearRootFactor z * (hTilde - 1)) := by ring
      _ = Polynomial.C (aLeft : K) * (pref * linearRootFactor z) * (hTilde - 1) := by
          rw [hC1]; ring
      _ = Polynomial.X *
            (Polynomial.C (bPos : K) * (pref * Polynomial.C (-((gam : K) * z))) * hTilde -
              Polynomial.C (cRight : K) * hTilde.derivative * (pref * linearRootFactor z)) := hw'
      _ = Polynomial.C (-(cRight : K)) *
            (pref *
              (Polynomial.X *
                (Polynomial.C (((d - mNat : ℕ) : K) * z) * hTilde +
                  linearRootFactor z * hTilde.derivative))) := by
          have hrew :
              Polynomial.X *
                (Polynomial.C (bPos : K) * (pref * Polynomial.C (-((gam : K) * z))) * hTilde -
                  Polynomial.C (cRight : K) * hTilde.derivative * (pref * linearRootFactor z)) =
              pref *
                (Polynomial.X *
                  ((Polynomial.C (bPos : K) * Polynomial.C (-((gam : K) * z))) * hTilde +
                    (-Polynomial.C (cRight : K)) * (linearRootFactor z * hTilde.derivative))) := by
            ring
          rw [hrew, ← hC2, ← hC3]
          ring
  have hhCoeffZero : hTilde.coeff 0 = 1 := by
    rwa [← Polynomial.coeff_zero_eq_eval_zero] at hhZero
  -- Helper computing `(linearRootFactor z * P).coeff (k + 1) = P.coeff (k + 1) - z * P.coeff k`:
  have hmulLinCoeff :
      ∀ (P : Polynomial K) (k : ℕ),
        (linearRootFactor z * P).coeff (k + 1) = P.coeff (k + 1) - z * P.coeff k := by
    intro P k
    unfold linearRootFactor
    have hexp : (1 - Polynomial.C z * Polynomial.X) * P = P - Polynomial.C z * (P * Polynomial.X) := by
      ring
    rw [hexp, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X]
  have honeCoeffSucc : ∀ k : ℕ, (1 : Polynomial K).coeff (k + 1) = 0 := by
    intro k
    rw [← Polynomial.C_1, Polynomial.coeff_C]
    simp
  -- Step 1 (`k = 0`, coefficient of `X^1`): `((mNat : K) - 1) * hTilde.coeff 1 = ((d - mNat : ℕ) : K) * z`.
  have hstepOne :
      ((mNat : K) - 1) * hTilde.coeff 1 = ((d - mNat : ℕ) : K) * z := by
    have hc1 := congrArg (fun P : Polynomial K => P.coeff 1) hode
    rw [mul_assoc, Polynomial.coeff_C_mul, show (1 : ℕ) = 0 + 1 from rfl, hmulLinCoeff] at hc1
    rw [Polynomial.coeff_sub, Polynomial.coeff_sub, honeCoeffSucc 0, sub_zero,
      Polynomial.coeff_one_zero, hhCoeffZero, sub_self, mul_zero, sub_zero] at hc1
    rw [mul_comm Polynomial.X, Polynomial.coeff_mul_X, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, hhCoeffZero, mul_one] at hc1
    have hlinDerivZero : (linearRootFactor z * hTilde.derivative).coeff 0 = hTilde.coeff 1 := by
      unfold linearRootFactor
      rw [Polynomial.mul_coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_one_zero,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero, sub_zero, one_mul,
        Polynomial.coeff_derivative, zero_add, Nat.cast_zero, zero_add, mul_one]
    rw [hlinDerivZero] at hc1
    linear_combination hc1
  by_cases hmOne : mNat = 1
  · subst hmOne
    rw [Nat.cast_one, sub_self, zero_mul] at hstepOne
    have hdSubNe : ((d - 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero hdSubNe hz hstepOne.symm
  · -- Step 2 (`k = n ≥ 1`, coefficient of `X^{n + 1}`):
    -- `((mNat : K) - ((n + 1 : ℕ) : K)) * hTilde.coeff (n + 1) = ((d - n : ℕ) : K) * z * hTilde.coeff n`.
    have hrec :
        ∀ n : ℕ, 1 ≤ n → n < d →
          ((mNat : K) - ((n + 1 : ℕ) : K)) * hTilde.coeff (n + 1) =
            ((d - n : ℕ) : K) * z * hTilde.coeff n := by
      intro n hnPos hnLt
      have hc := congrArg (fun P : Polynomial K => P.coeff (n + 1)) hode
      rw [mul_assoc, Polynomial.coeff_C_mul, hmulLinCoeff] at hc
      have hnSub : (hTilde - 1).coeff n = hTilde.coeff n := by
        rcases Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega) with ⟨t, rfl⟩
        rw [Polynomial.coeff_sub, honeCoeffSucc t, sub_zero]
      rw [Polynomial.coeff_sub, honeCoeffSucc n, sub_zero, hnSub] at hc
      rw [mul_comm Polynomial.X, Polynomial.coeff_mul_X, Polynomial.coeff_add,
        Polynomial.coeff_C_mul] at hc
      have hlinDeriv :
          (linearRootFactor z * hTilde.derivative).coeff n =
            ((n + 1 : ℕ) : K) * hTilde.coeff (n + 1) - z * (n : K) * hTilde.coeff n := by
        rcases Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega) with ⟨t, rfl⟩
        rw [hmulLinCoeff, Polynomial.coeff_derivative, Polynomial.coeff_derivative]
        push_cast; ring
      rw [hlinDeriv] at hc
      have hcastSub :
          ((d - mNat : ℕ) : K) - (n : K) + (mNat : K) = ((d - n : ℕ) : K) := by
        have hnat : (d - mNat) + mNat = (d - n) + n := by omega
        have hK : ((d - mNat : ℕ) : K) + (mNat : K) = ((d - n : ℕ) : K) + (n : K) := by
          exact_mod_cast hnat
        linear_combination hK
      linear_combination hc + z * hTilde.coeff n * hcastSub
    -- By induction on `n` (`1 ≤ n ≤ mNat - 1`), `hTilde.coeff n ≠ 0`:
    have hcoeffNe : ∀ n : ℕ, 1 ≤ n → n ≤ mNat - 1 → hTilde.coeff n ≠ 0 := by
      intro n hn1 hnLe
      induction n with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0
          intro h0
          change hTilde.coeff 1 = 0 at h0
          rw [h0, mul_zero] at hstepOne
          have hdSubNe : ((d - mNat : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          exact mul_ne_zero hdSubNe hz hstepOne.symm
        · have hkNe : hTilde.coeff k ≠ 0 := ih (by omega) (by omega)
          have hr := hrec k (by omega) (by omega)
          intro h0
          rw [h0, mul_zero] at hr
          have hdSubNe : ((d - k : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          exact mul_ne_zero (mul_ne_zero hdSubNe hz) hkNe hr.symm
    -- At `n = mNat - 1` (`1 ≤ n < d`), the LHS of `hrec` vanishes while the RHS is nonzero!
    have hnLastNe : hTilde.coeff (mNat - 1) ≠ 0 := hcoeffNe (mNat - 1) (by omega) le_rfl
    have hrLast := hrec (mNat - 1) (by omega) (by omega)
    have hEqM : mNat - 1 + 1 = mNat := by omega
    rw [hEqM, sub_self, zero_mul] at hrLast
    have hdLastNe : ((d - (mNat - 1) : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero (mul_ne_zero hdLastNe hz) hnLastNe hrLast.symm

end SingleLinearFactorWronskianPoleObstruction

/-! ### 2. Algebraic-to-Arithmetic Multi-Root Wronskian Bridge -/

section MultiRootWronskianArithmeticBridge

/-- Arithmetic multi-root Wronskian residue partition certificate extracted from
`IsReducedWronskianPair` over any characteristic-zero field `K`. -/
structure ValidMultiRootPartition
    (ρ σ rPrime sPrime : ℤ) (d : ℕ) (kap : Fin d → ℕ) : Prop where
  d_pos : 1 ≤ d
  sum_pos : 0 < ρ + σ
  diff_pos : sPrime < rPrime
  residue_sum :
    (∑ j : Fin d, ((ρ * rPrime + σ * sPrime) - (ρ + σ) * (kap j : ℤ))) = -(rPrime - sPrime)
  residue_ne_zero :
    ∀ j : Fin d, (ρ + σ) * (kap j : ℤ) ≠ ρ * rPrime + σ * sPrime
  two_root_no_minus_one :
    d = 2 → ∀ j : Fin d,
      (ρ * rPrime + σ * sPrime) - (ρ + σ) * (kap j : ℤ) ≠ -(rPrime - sPrime)
  three_root_no_double_minus_one :
    d = 3 → ∀ i j : Fin d, i ≠ j →
      ¬ (((ρ * rPrime + σ * sPrime) - (ρ + σ) * (kap i : ℤ) = -(rPrime - sPrime)) ∧
         ((ρ * rPrime + σ * sPrime) - (ρ + σ) * (kap j : ℤ) = -(rPrime - sPrime)))

/-- **Soundness Bridge (`validMultiRootPartition_of_reducedWronskianPair`)**:
every split `IsReducedWronskianPair` in characteristic zero with `1 ≤ d` unconditionally induces
a `ValidMultiRootPartition`. -/
theorem validMultiRootPartition_of_reducedWronskianPair {K : Type*} [Field K] [CharZero K]
    {ρ σ rPrime sPrime : ℤ} {d : ℕ} (hd : 1 ≤ d)
    {z : Fin d → K} {kap : Fin d → ℕ} {cLead : K}
    (hz : ∀ j : Fin d, z j ≠ 0) (hcLead : cLead ≠ 0)
    (hW : IsReducedWronskianPair ρ σ rPrime sPrime
      (Polynomial.C cLead * ∏ j : Fin d, linearRootFactor (z j) ^ kap j)
      (∏ j : Fin d, linearRootFactor (z j))) :
    ValidMultiRootPartition ρ σ rPrime sPrime d kap := by
  have ⟨_, hroot⟩ := multiRoot_wronskian_residue_at_root hz hcLead hW
  have hnegNe : -((rPrime - sPrime : ℤ) : K) ≠ 0 := by
    have hdiff : rPrime - sPrime ≠ 0 := by have := hW.diff_pos; omega
    exact neg_ne_zero.mpr (Int.cast_ne_zero.mpr hdiff)
  refine
    { d_pos := hd
      sum_pos := hW.sum_pos
      diff_pos := hW.diff_pos
      residue_sum := multiRoot_wronskian_residue_sum hd hz hcLead hW
      residue_ne_zero := fun j => (hroot j).1
      two_root_no_minus_one := ?_
      three_root_no_double_minus_one := ?_ }
  · intro hdTwo j hresEq
    subst hdTwo
    have hprod := (hroot j).2.1
    rw [hresEq, Int.cast_neg] at hprod
    have hprodOne : (∏ m ∈ Finset.univ.erase j, (1 - z m / z j)) = 1 :=
      mul_left_cancel₀ hnegNe (by rw [hprod, mul_one])
    exact twoRoot_minus_one_impossible hz hprodOne
  · intro hdThree i j hij ⟨hresI, hresJ⟩
    subst hdThree
    have hprodI := (hroot i).2.1
    have hprodJ := (hroot j).2.1
    rw [hresI, Int.cast_neg] at hprodI
    rw [hresJ, Int.cast_neg] at hprodJ
    have hOneI : (∏ m ∈ Finset.univ.erase i, (1 - z m / z i)) = 1 :=
      mul_left_cancel₀ hnegNe (by rw [hprodI, mul_one])
    have hOneJ : (∏ m ∈ Finset.univ.erase j, (1 - z m / z j)) = 1 :=
      mul_left_cancel₀ hnegNe (by rw [hprodJ, mul_one])
    exact threeRoot_double_minus_one_impossible hz hij hOneI hOneJ

/-- Every `ValidMultiRootPartition` has at least one root `j : Fin d` with strictly negative
residue numerator (`ρ * rPrime + σ * sPrime < (ρ + σ) * kap j`, so `cNum ≥ 1`). -/
theorem multiRootPartition_exists_neg_residue
    {ρ σ rPrime sPrime : ℤ} {d : ℕ} {kap : Fin d → ℕ}
    (hP : ValidMultiRootPartition ρ σ rPrime sPrime d kap) :
    ∃ j : Fin d, ρ * rPrime + σ * sPrime < (ρ + σ) * (kap j : ℤ) := by
  by_contra hno
  push Not at hno
  have hnonneg :
      0 ≤ ∑ j : Fin d, ((ρ * rPrime + σ * sPrime) - (ρ + σ) * (kap j : ℤ)) :=
    Finset.sum_nonneg fun j _ => by have := hno j; linarith
  rw [hP.residue_sum] at hnonneg
  have := hP.diff_pos
  linarith

/-- **Root-Count Equals GCD Identity (`multiRootPartition_degree_eq_gcd`)**:
at any crossing corner `(u, v)` with collinear `F`-endpoint `(fFirst, fSecond)`
(`fFirst * v = fSecond * u`, `u < v`), direction `(ρ, σ)` defined by
`ρ * dStep = fSecond - 1` and `σ * dStep = -(fFirst - 1)`, homogeneous face equality
`ρ * u + σ * v = ρ * rPrime + σ * sPrime`, and total degree `ρ * (∑ j, kap j) = v - sPrime`
(`0 < ρ`), any `ValidMultiRootPartition ρ σ rPrime sPrime d kap` automatically satisfies
`d = dStep`. -/
theorem multiRootPartition_degree_eq_gcd
    {u v fFirst fSecond rPrime sPrime dStep d : ℕ}
    {ρ σ : ℤ} {kap : Fin d → ℕ}
    (huv : u < v) (hρPos : 0 < ρ)
    (hcoll : fFirst * v = fSecond * u)
    (hρDef : ρ * (dStep : ℤ) = (fSecond : ℤ) - 1)
    (hσDef : σ * (dStep : ℤ) = -((fFirst : ℤ) - 1))
    (hline : ρ * (u : ℤ) + σ * (v : ℤ) = ρ * (rPrime : ℤ) + σ * (sPrime : ℤ))
    (hgam : ρ * ((∑ j : Fin d, kap j : ℕ) : ℤ) = (v : ℤ) - (sPrime : ℤ))
    (hP : ValidMultiRootPartition ρ σ (rPrime : ℤ) (sPrime : ℤ) d kap) :
    d = dStep := by
  have hsumExpand :
      (∑ j : Fin d,
          ((ρ * (rPrime : ℤ) + σ * (sPrime : ℤ)) - (ρ + σ) * (kap j : ℤ))) =
        (d : ℤ) * (ρ * (rPrime : ℤ) + σ * (sPrime : ℤ)) -
          (ρ + σ) * ((∑ j : Fin d, kap j : ℕ) : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_sum]
  have hres := hP.residue_sum
  rw [hsumExpand, ← hline] at hres
  have hcollZ : (fFirst : ℤ) * (v : ℤ) = (fSecond : ℤ) * (u : ℤ) := by exact_mod_cast hcoll
  have hstep1 : (d : ℤ) * (ρ * (u : ℤ) + σ * (v : ℤ)) = (v : ℤ) - (u : ℤ) := by
    apply mul_left_cancel₀ (show ρ ≠ 0 by omega)
    linear_combination ρ * hres + (ρ + σ) * hgam + hline
  have hstep2 : (dStep : ℤ) * (ρ * (u : ℤ) + σ * (v : ℤ)) = (v : ℤ) - (u : ℤ) := by
    linear_combination (u : ℤ) * hρDef + (v : ℤ) * hσDef - hcollZ
  have hvuNe : (v : ℤ) - (u : ℤ) ≠ 0 := by omega
  have hdEqZ : (d : ℤ) = (dStep : ℤ) := by
    apply mul_right_cancel₀ hvuNe
    linear_combination (dStep : ℤ) * hstep1 - (d : ℤ) * hstep2
  exact_mod_cast hdEqZ

end MultiRootWronskianArithmeticBridge

/-! ### 3. Unbounded-to-Finite Vanishing-Commutator Bound & Exact Diophantine Ray Classification -/

section UnboundedFinitenessAndDiophantineRayReductions

/-- **Unconditional A Priori Upper Bound on Vanishing-Commutator Continuations
(`vanishing_continuation_fSecond_le_bound`)**:
at any fractional corner `(uNum / l, vNext)` (`1 ≤ l`, `1 ≤ vNext`, `uNum < l * vNext`, defect
`cNum = l * vNext - uNum ≥ 1`), any vanishing-commutator continuation direction `(ρPrime, -σNegPrime)`
(`1 ≤ ρPrime`, `1 ≤ σNegPrime`, `Int.gcd ρPrime σNegPrime = 1`) with positive valuation
`1 ≤ ρPrime * uNum - l * σNegPrime * vNext`, non-monomial lower face point `(rOnePrime / l, sOnePrime)`
(`0 ≤ sOnePrime < vNext`, `ρPrime * (uNum - rOnePrime) = l * σNegPrime * (vNext - sOnePrime)`),
and collinear `F'`-endpoint `(fFirstPrime / l, fSecondPrime)` (`1 ≤ fSecondPrime`,
`fFirstPrime * vNext = fSecondPrime * uNum`,
`ρPrime * (fFirstPrime - l) = l * σNegPrime * (fSecondPrime - 1)`) satisfies both
`ρPrime ≤ l * vNext` and `fSecondPrime ≤ 1 + l * vNext * (l * vNext - uNum)`. -/
theorem vanishing_continuation_fSecond_le_bound
    {l vNext uNum ρPrime σNegPrime fFirstPrime fSecondPrime rOnePrime sOnePrime : ℤ}
    (hl : 1 ≤ l) (_hv : 1 ≤ vNext) (huLt : uNum < l * vNext)
    (hρ : 1 ≤ ρPrime) (hcop : Int.gcd ρPrime σNegPrime = 1)
    (hcoll : fFirstPrime * vNext = fSecondPrime * uNum) (hfTwo : 1 ≤ fSecondPrime)
    (hlineF : ρPrime * (fFirstPrime - l) = l * σNegPrime * (fSecondPrime - 1))
    (hsRange : 0 ≤ sOnePrime ∧ sOnePrime < vNext)
    (hlineR : ρPrime * (uNum - rOnePrime) = l * σNegPrime * (vNext - sOnePrime))
    (hvalPos : 1 ≤ ρPrime * uNum - l * σNegPrime * vNext) :
    ρPrime ≤ l * vNext ∧ fSecondPrime ≤ 1 + l * vNext * (l * vNext - uNum) := by
  have hbez := Int.gcd_eq_gcd_ab ρPrime σNegPrime
  rw [hcop, Nat.cast_one] at hbez
  let qBez : ℤ :=
    Int.gcdA ρPrime σNegPrime * l * (vNext - sOnePrime) +
      Int.gcdB ρPrime σNegPrime * (uNum - rOnePrime)
  have hdivEq : l * (vNext - sOnePrime) = ρPrime * qBez := by
    dsimp [qBez]
    linear_combination l * (vNext - sOnePrime) * hbez - Int.gcdB ρPrime σNegPrime * hlineR
  have hlDiffPos : 0 < l * (vNext - sOnePrime) := mul_pos (by omega) (by omega)
  have hqPos : 1 ≤ qBez := by nlinarith
  have hρLe : ρPrime ≤ l * vNext := by
    have h1 : ρPrime ≤ ρPrime * qBez := by nlinarith
    have h2 : l * (vNext - sOnePrime) ≤ l * vNext := by nlinarith
    linarith
  have hkeyId :
      (ρPrime * uNum - l * σNegPrime * vNext) * (fSecondPrime - 1) =
        ρPrime * (l * vNext - uNum) := by
    linear_combination -ρPrime * hcoll + vNext * hlineF
  have hfLe : fSecondPrime ≤ 1 + l * vNext * (l * vNext - uNum) := by
    have h1 : fSecondPrime - 1 ≤ (ρPrime * uNum - l * σNegPrime * vNext) * (fSecondPrime - 1) := by
      nlinarith
    have h2 : ρPrime * (l * vNext - uNum) ≤ l * vNext * (l * vNext - uNum) := by
      nlinarith
    linarith
  exact ⟨hρLe, hfLe⟩

/-- Exact classification of all `(m, n)` (`2 ≤ m`, `2 ≤ n`) solving the nonvanishing-commutator
Diophantine equation at `(vNext, cNum) = (3, 5)` (`C_0 = (4, 12), κ = (3, 0)` at `u + v = 16`):
`{m, n} = {3 * s + 1, 2 * s + 1}` with `1 ≤ s`. -/
theorem nonvanishing_ray_3_5 {m n kNat : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hkPos : 1 ≤ kNat) (hkLt : kNat * 3 < 5)
    (hdioph : kNat * ((m + n) * 3 - 1) = m * 5 ∨ kNat * ((m + n) * 3 - 1) = n * 5) :
    ∃ s : ℕ, 1 ≤ s ∧
      ((m = 3 * s + 1 ∧ n = 2 * s + 1) ∨ (m = 2 * s + 1 ∧ n = 3 * s + 1)) := by
  have hkOne : kNat = 1 := by omega
  subst hkOne
  rcases hdioph with hL | hR
  · refine ⟨m / 3, by omega, Or.inl ⟨by omega, by omega⟩⟩
  · refine ⟨n / 3, by omega, Or.inr ⟨by omega, by omega⟩⟩

/-- Exact classification of all `(m, n)` (`2 ≤ m`, `2 ≤ n`) solving the nonvanishing-commutator
Diophantine equation at `(vNext, cNum) = (5, 7)` (`C_0 = (6, 15), κ = (5, 0, 0)` at `u + v = 21`):
`{m, n} = {5 * s + 2, 2 * s + 1}` with `1 ≤ s`. -/
theorem nonvanishing_ray_5_7 {m n kNat : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hkPos : 1 ≤ kNat) (hkLt : kNat * 5 < 7)
    (hdioph : kNat * ((m + n) * 5 - 1) = m * 7 ∨ kNat * ((m + n) * 5 - 1) = n * 7) :
    ∃ s : ℕ, 1 ≤ s ∧
      ((m = 5 * s + 2 ∧ n = 2 * s + 1) ∨ (m = 2 * s + 1 ∧ n = 5 * s + 2)) := by
  have hkOne : kNat = 1 := by omega
  subst hkOne
  rcases hdioph with hL | hR
  · refine ⟨m / 5, by omega, Or.inl ⟨by omega, by omega⟩⟩
  · refine ⟨n / 5, by omega, Or.inr ⟨by omega, by omega⟩⟩

/-- Exact classification of all `(m, n)` (`2 ≤ m`, `2 ≤ n`) solving the nonvanishing-commutator
Diophantine equation at `(vNext, cNum) = (4, 5)` (`C_0 = (6, 15), κ = (4, 1, 0)` at `u + v = 21`):
`{m, n} = {4 * s + 3, s + 1}` with `1 ≤ s`. -/
theorem nonvanishing_ray_4_5 {m n kNat : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hkPos : 1 ≤ kNat) (hkLt : kNat * 4 < 5)
    (hdioph : kNat * ((m + n) * 4 - 1) = m * 5 ∨ kNat * ((m + n) * 4 - 1) = n * 5) :
    ∃ s : ℕ, 1 ≤ s ∧
      ((m = 4 * s + 3 ∧ n = s + 1) ∨ (m = s + 1 ∧ n = 4 * s + 3)) := by
  have hkOne : kNat = 1 := by omega
  subst hkOne
  rcases hdioph with hL | hR
  · refine ⟨m / 4, by omega, Or.inl ⟨by omega, by omega⟩⟩
  · refine ⟨n / 4, by omega, Or.inr ⟨by omega, by omega⟩⟩

/-- General modular impossibility criterion for the nonvanishing-commutator Diophantine equation:
if `vNext < cNum`, `1 ≤ kNat`, `kNat * vNext < cNum`, and
`1 < Nat.gcd vNext ((cNum - kNat * vNext) / Nat.gcd (cNum - kNat * vNext) kNat)`, then NO
`(m, n)` (`2 ≤ m`, `2 ≤ n`) can solve `kNat * ((m + n) * vNext - 1) = m * cNum` or `n * cNum`. -/
theorem nonvanishing_diophantine_impossible_of_gcd_gt_one
    {m n vNext cNum kNat : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hv : 1 ≤ vNext)
    (hkPos : 1 ≤ kNat) (hkLt : kNat * vNext < cNum)
    (hgcd :
      1 < Nat.gcd vNext ((cNum - kNat * vNext) / Nat.gcd (cNum - kNat * vNext) kNat))
    (hdioph :
      kNat * ((m + n) * vNext - 1) = m * cNum ∨
        kNat * ((m + n) * vNext - 1) = n * cNum) :
    False := by
  let aDiff : ℕ := cNum - kNat * vNext
  let gZero : ℕ := Nat.gcd aDiff kNat
  let aOne : ℕ := aDiff / gZero
  let kOne : ℕ := kNat / gZero
  have haDiffPos : 1 ≤ aDiff := by dsimp [aDiff]; omega
  have hgZeroPos : 1 ≤ gZero := Nat.pos_of_ne_zero (by
    dsimp [gZero]; intro h0; exact absurd (Nat.gcd_eq_zero_iff.mp h0).2 (by omega))
  have haSplit : aDiff = aOne * gZero := (Nat.div_mul_cancel (Nat.gcd_dvd_left aDiff kNat)).symm
  have hkSplit : kNat = kOne * gZero := (Nat.div_mul_cancel (Nat.gcd_dvd_right aDiff kNat)).symm
  have hcopAK : Nat.Coprime aOne kOne :=
    Nat.coprime_div_gcd_div_gcd hgZeroPos
  have hcore : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → kNat * ((a + b) * vNext - 1) = a * cNum → False := by
    intro a b ha hb heq
    have hposmn : 1 ≤ (a + b) * vNext := Nat.mul_pos (by omega) hv
    have hlin : a * aDiff = kNat * (b * vNext - 1) := by
      have hcEq : cNum = aDiff + kNat * vNext := by dsimp [aDiff]; omega
      have hbPos : 1 ≤ b * vNext := Nat.mul_pos (by omega) hv
      have h1 : kNat * ((a + b) * vNext - 1) + kNat = kNat * (a * vNext) + kNat * (b * vNext) := by
        calc
          kNat * ((a + b) * vNext - 1) + kNat
            = kNat * (((a + b) * vNext - 1) + 1) := by ring
          _ = kNat * ((a + b) * vNext) := by rw [Nat.sub_add_cancel hposmn]
          _ = kNat * (a * vNext) + kNat * (b * vNext) := by ring
      have h2 : a * cNum + kNat = a * aDiff + kNat * (a * vNext) + kNat := by
        rw [hcEq]; ring
      have h3 : kNat * (b * vNext - 1) + kNat = kNat * (b * vNext) := by
        calc
          kNat * (b * vNext - 1) + kNat = kNat * ((b * vNext - 1) + 1) := by ring
          _ = kNat * (b * vNext) := by rw [Nat.sub_add_cancel hbPos]
      omega
    have hlinCanc : a * aOne = kOne * (b * vNext - 1) := by
      apply Nat.eq_of_mul_eq_mul_right hgZeroPos
      calc
        (a * aOne) * gZero = a * (aOne * gZero) := by ring
        _ = a * aDiff := by rw [← haSplit]
        _ = kNat * (b * vNext - 1) := hlin
        _ = (kOne * (b * vNext - 1)) * gZero := by rw [hkSplit]; ring
    have hdvdA1 : aOne ∣ kOne * (b * vNext - 1) := ⟨a, by rw [← hlinCanc, mul_comm]⟩
    have hdvdBV : aOne ∣ (b * vNext - 1) := hcopAK.dvd_of_dvd_mul_left hdvdA1
    let pDiv : ℕ := Nat.gcd vNext aOne
    have hpGt : 1 < pDiv := hgcd
    have hpDvdV : pDiv ∣ b * vNext := dvd_mul_of_dvd_right (Nat.gcd_dvd_left vNext aOne) b
    have hpDvdSub : pDiv ∣ (b * vNext - 1) := dvd_trans (Nat.gcd_dvd_right vNext aOne) hdvdBV
    have hbPos : 1 ≤ b * vNext := Nat.mul_pos (by omega) hv
    have hpDvdOne : pDiv ∣ 1 := by
      have hsub := Nat.dvd_sub hpDvdV hpDvdSub
      have hEq : b * vNext - (b * vNext - 1) = 1 := by omega
      rwa [hEq] at hsub
    have hpLeOne : pDiv ≤ 1 := Nat.le_of_dvd Nat.one_pos hpDvdOne
    omega
  rcases hdioph with hL | hR
  · exact hcore m n hm hn hL
  · rw [add_comm m n] at hR
    exact hcore n m hn hm hR

end UnboundedFinitenessAndDiophantineRayReductions

/-! ### 4. Operator-Level Quantum Central Theorem and Crossing-Face Multi-Root Degree Bounds -/

section OperatorLevelCrossingFaceDegreeBounds

/-- Convert `Fin d → ℕ` into an explicit `List ℕ` of length `d`. -/
def finVecToList : ∀ (d : ℕ), (Fin d → ℕ) → List ℕ
  | 0, _ => []
  | d + 1, f => f 0 :: finVecToList d (fun i => f i.succ)

/-- Maximum entry of a `List ℕ` (`0` on `[]`). -/
def listMaxNat : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (listMaxNat xs)

/-- Maximum multiplicity `max_{j : Fin d} kap j` of a root-multiplicity vector. -/
def maxRootMult (d : ℕ) (kap : Fin d → ℕ) : ℕ :=
  listMaxNat (finVecToList d kap)

theorem le_maxRootMult : ∀ (d : ℕ) (kap : Fin d → ℕ) (j : Fin d), kap j ≤ maxRootMult d kap
  | 0, _, j => Fin.elim0 j
  | d + 1, kap, j => by
    unfold maxRootMult finVecToList listMaxNat
    refine Fin.cases ?_ ?_ j
    · exact Nat.le_max_left _ _
    · intro i
      exact le_trans (le_maxRootMult d (fun t => kap t.succ) i) (Nat.le_max_right _ _)

theorem exists_eq_maxRootMult :
    ∀ {d : ℕ}, 1 ≤ d → ∀ (kap : Fin d → ℕ), ∃ j : Fin d, kap j = maxRootMult d kap
  | 0, hd, _ => absurd hd (by omega)
  | 1, _, kap => by
    refine ⟨0, ?_⟩
    unfold maxRootMult finVecToList listMaxNat
    exact (Nat.max_eq_left (Nat.zero_le (kap 0))).symm
  | d + 2, _, kap => by
    unfold maxRootMult finVecToList listMaxNat
    obtain ⟨iMax, hiMax⟩ := exists_eq_maxRootMult (d := d + 1) (by omega) (fun i => kap i.succ)
    unfold maxRootMult at hiMax
    by_cases hge : listMaxNat (finVecToList (d + 1) (fun i => kap i.succ)) ≤ kap 0
    · refine ⟨0, ?_⟩
      exact (Nat.max_eq_left hge).symm
    · refine ⟨iMax.succ, ?_⟩
      rw [hiMax]
      exact (Nat.max_eq_right (le_of_not_ge hge)).symm

/-- General reduced Wronskian arithmetic partition law valid at both integer and fractional
Newton-polygon faces (incorporating `wronskian_singleLinearFactor_int_pole_impossible`). -/
structure ValidGeneralWronskianPartition
    (wR wF negLhs : ℤ) (d : ℕ) (kap : Fin d → ℕ) : Prop where
  d_pos : 1 ≤ d
  wR_pos : 0 < wR
  wF_pos : 0 < wF
  negLhs_ne_zero : negLhs ≠ 0
  residue_sum :
    (∑ j : Fin d, (wR - wF * (kap j : ℤ))) = -negLhs
  residue_ne_zero :
    ∀ j : Fin d, wF * (kap j : ℤ) ≠ wR
  two_root_no_minus_one :
    d = 2 → ∀ j : Fin d, wR - wF * (kap j : ℤ) ≠ -negLhs
  three_root_no_double_minus_one :
    d = 3 → ∀ i j : Fin d, i ≠ j →
      ¬ (wR - wF * (kap i : ℤ) = -negLhs ∧ wR - wF * (kap j : ℤ) = -negLhs)
  single_root_no_int_pole :
    (∃ jZero : Fin d, 1 ≤ kap jZero ∧ ∀ j : Fin d, j ≠ jZero → kap j = 0) →
      ∀ mNat : ℕ, 1 ≤ mNat → mNat < d → -negLhs ≠ wR * (mNat : ℤ)

/-- Every first-step `ValidMultiRootPartition` with `0 < ρ * rPrime + σ * sPrime` satisfies
`ValidGeneralWronskianPartition` (since `sPrime < rPrime` makes `-negLhs < 0 < wR * mNat`). -/
theorem ValidMultiRootPartition.toGeneral
    {ρ σ rPrime sPrime : ℤ} {d : ℕ} {kap : Fin d → ℕ}
    (hP : ValidMultiRootPartition ρ σ rPrime sPrime d kap)
    (hwR : 0 < ρ * rPrime + σ * sPrime) :
    ValidGeneralWronskianPartition
      (ρ * rPrime + σ * sPrime) (ρ + σ) (rPrime - sPrime) d kap where
  d_pos := hP.d_pos
  wR_pos := hwR
  wF_pos := hP.sum_pos
  negLhs_ne_zero := by have := hP.diff_pos; omega
  residue_sum := hP.residue_sum
  residue_ne_zero := hP.residue_ne_zero
  two_root_no_minus_one := hP.two_root_no_minus_one
  three_root_no_double_minus_one := hP.three_root_no_double_minus_one
  single_root_no_int_pole := by
    intro _ mNat hmPos _
    have hpos : 0 < (ρ * rPrime + σ * sPrime) * (mNat : ℤ) := mul_pos hwR (by omega)
    have := hP.diff_pos
    omega


/-! #### 4A. Algebraic-Closure Splitting of `IsReducedWronskianPair` -/

private theorem natDegree_linearRootFactor {L : Type*} [Field L] {z : L} (hz : z ≠ 0) :
    (linearRootFactor z).natDegree = 1 := by
  unfold linearRootFactor
  have h1 : (1 : Polynomial L).natDegree = 0 := Polynomial.natDegree_one
  have h2 : (Polynomial.C z * Polynomial.X).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul hz, Polynomial.natDegree_X]
  have hsub : (1 - Polynomial.C z * Polynomial.X).natDegree =
      (-(Polynomial.C z * Polynomial.X) + 1).natDegree := by
    congr 1; ring
  rw [hsub, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · simpa using h2
  · simp [h1, h2]

private theorem map_isReducedWronskianPair {K L : Type*} [Field K] [Field L]
    (φ : K →+* L) {ρ σ rPrime sPrime : ℤ} {gBar hTilde : Polynomial K}
    (hW : IsReducedWronskianPair ρ σ rPrime sPrime gBar hTilde) :
    IsReducedWronskianPair ρ σ rPrime sPrime (gBar.map φ) (hTilde.map φ) where
  sum_pos := hW.sum_pos
  diff_pos := hW.diff_pos
  gBar_eval_zero_ne := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
    have hg0 : gBar.coeff 0 ≠ 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]; exact hW.gBar_eval_zero_ne
    exact (map_ne_zero_iff φ φ.injective).mpr hg0
  hTilde_eval_zero := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
      Polynomial.coeff_zero_eq_eval_zero, hW.hTilde_eval_zero, map_one]
  wronskian_eq := by
    have hmap := congrArg (Polynomial.map φ) hW.wronskian_eq
    have hC1 : (Polynomial.C ((rPrime - sPrime : ℤ) : K)).map φ =
        Polynomial.C ((rPrime - sPrime : ℤ) : L) := by rw [Polynomial.map_C, map_intCast]
    have hC2 : (Polynomial.C ((ρ + σ : ℤ) : K)).map φ =
        Polynomial.C ((ρ + σ : ℤ) : L) := by rw [Polynomial.map_C, map_intCast]
    have hC3 : (Polynomial.C ((ρ * rPrime + σ * sPrime : ℤ) : K)).map φ =
        Polynomial.C ((ρ * rPrime + σ * sPrime : ℤ) : L) := by rw [Polynomial.map_C, map_intCast]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X] at hmap
    rw [hC1, hC2, hC3, ← Polynomial.derivative_map, ← Polynomial.derivative_map] at hmap
    exact hmap

private theorem split_eval_zero_one_poly {L : Type*} [Field L] [IsAlgClosed L] :
    ∀ (d : ℕ) (h : Polynomial L),
      h.natDegree = d → h.eval 0 = 1 →
        ∃ z : Fin d → L, (∀ j : Fin d, z j ≠ 0) ∧
          h = ∏ j : Fin d, linearRootFactor (z j)
  | 0, h, hdeg, hev => by
    refine ⟨Fin.elim0, fun j => Fin.elim0 j, ?_⟩
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hc0 : h.coeff 0 = 1 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
    rw [hC, hc0, Polynomial.C_1]; simp
  | d + 1, h, hdeg, hev => by
    have hne : h ≠ 0 := fun h0 => by simp [h0] at hev
    have hdeg_ne : h.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hne, hdeg]; exact Nat.cast_ne_zero.mpr (by omega)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root h hdeg_ne
    have hr_eval : h.eval r = 0 := hr
    have hr_ne : r ≠ 0 := fun h0 => by rw [h0, hev] at hr_eval; exact one_ne_zero hr_eval
    obtain ⟨q₀, hq₀⟩ := Polynomial.dvd_iff_isRoot.mpr hr
    let q : Polynomial L := Polynomial.C (-r) * q₀
    have hfac : h = linearRootFactor r⁻¹ * q := by
      rw [hq₀]; dsimp [q]; unfold linearRootFactor
      have hrinv : Polynomial.C r⁻¹ * Polynomial.C (-r) = -(1 : Polynomial L) := by
        rw [← Polynomial.C_mul, mul_neg, inv_mul_cancel₀ hr_ne, Polynomial.C_neg, Polynomial.C_1]
      calc (Polynomial.X - Polynomial.C r) * q₀
          = (Polynomial.C (-r) - (Polynomial.C r⁻¹ * Polynomial.C (-r)) * Polynomial.X) * q₀ := by
            rw [hrinv, Polynomial.C_neg]; ring
        _ = (1 - Polynomial.C r⁻¹ * Polynomial.X) * (Polynomial.C (-r) * q₀) := by rw [Polynomial.C_neg]; ring
    have hlin_ev0 : (linearRootFactor (r⁻¹ : L)).eval 0 = 1 := by
      unfold linearRootFactor; simp
    have hq_ev0 : q.eval 0 = 1 := by
      have h1 := congrArg (Polynomial.eval 0) hfac
      rw [hev, Polynomial.eval_mul, hlin_ev0, one_mul] at h1; exact h1.symm
    have hq_ne : q ≠ 0 := fun h0 => by simp [h0] at hq_ev0
    have hlin_deg : (linearRootFactor (r⁻¹ : L)).natDegree = 1 :=
      natDegree_linearRootFactor (inv_ne_zero hr_ne)
    have hlin_ne : linearRootFactor (r⁻¹ : L) ≠ 0 := fun h0 => by simp [h0] at hlin_ev0
    have hq_deg : q.natDegree = d := by
      have hm := Polynomial.natDegree_mul hlin_ne hq_ne
      rw [← hfac, hdeg, hlin_deg] at hm; omega
    obtain ⟨z', hz', hq_prod⟩ := split_eval_zero_one_poly d q hq_deg hq_ev0
    let z : Fin (d + 1) → L := Fin.cons r⁻¹ z'
    refine ⟨z, ?_, ?_⟩
    · intro j; refine Fin.cases (inv_ne_zero hr_ne) hz' j
    · rw [Fin.prod_univ_succ]
      have hz0 : z 0 = r⁻¹ := rfl
      have htail : (∏ i : Fin d, linearRootFactor (z i.succ)) =
          ∏ i : Fin d, linearRootFactor (z' i) :=
        Finset.prod_congr rfl fun i _ => rfl
      rw [hz0, htail, ← hq_prod, hfac]

private theorem split_gBar_along_roots {L : Type*} [Field L] [IsAlgClosed L]
    {d : ℕ} (z : Fin d → L) :
    ∀ (gam : ℕ) (g : Polynomial L),
      g.natDegree = gam → g.eval 0 ≠ 0 →
      (∀ r : L, g.eval r = 0 → (∏ j : Fin d, linearRootFactor (z j)).eval r = 0) →
        ∃ (cLead : L) (kap : Fin d → ℕ),
          cLead ≠ 0 ∧ (∑ j : Fin d, kap j) = gam ∧
          g = Polynomial.C cLead * ∏ j : Fin d, linearRootFactor (z j) ^ kap j
  | 0, g, hdeg, hev0, _ => by
    refine ⟨g.coeff 0, fun _ => 0, ?_, by simp, ?_⟩
    · rwa [Polynomial.coeff_zero_eq_eval_zero]
    · simp only [pow_zero, Finset.prod_const_one, mul_one]
      exact Polynomial.eq_C_of_natDegree_eq_zero hdeg
  | gam + 1, g, hdeg, hev0, hroots => by
    have hne : g ≠ 0 := fun h0 => hev0 (by simp [h0])
    have hdeg_ne : g.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hne, hdeg]; exact Nat.cast_ne_zero.mpr (by omega)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root g hdeg_ne
    have hr_eval : g.eval r = 0 := hr
    have hr_ne : r ≠ 0 := fun h0 => hev0 (h0 ▸ hr_eval)
    have hh_r := hroots r hr_eval
    rw [Polynomial.eval_prod] at hh_r
    obtain ⟨j₀, _, hj₀_ev⟩ := Finset.prod_eq_zero_iff.mp hh_r
    have hzj₀ : z j₀ = r⁻¹ := by
      unfold linearRootFactor at hj₀_ev
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X] at hj₀_ev
      have hmul : z j₀ * r = 1 := (sub_eq_zero.mp hj₀_ev).symm
      exact eq_inv_of_mul_eq_one_left hmul
    obtain ⟨q₀, hq₀⟩ := Polynomial.dvd_iff_isRoot.mpr hr
    let q : Polynomial L := Polynomial.C (-r) * q₀
    have hfac : g = linearRootFactor (z j₀) * q := by
      rw [hq₀, hzj₀]; dsimp [q]; unfold linearRootFactor
      have hrinv : Polynomial.C r⁻¹ * Polynomial.C (-r) = -(1 : Polynomial L) := by
        rw [← Polynomial.C_mul, mul_neg, inv_mul_cancel₀ hr_ne, Polynomial.C_neg, Polynomial.C_1]
      calc (Polynomial.X - Polynomial.C r) * q₀
          = (Polynomial.C (-r) - (Polynomial.C r⁻¹ * Polynomial.C (-r)) * Polynomial.X) * q₀ := by
            rw [hrinv, Polynomial.C_neg]; ring
        _ = (1 - Polynomial.C r⁻¹ * Polynomial.X) * (Polynomial.C (-r) * q₀) := by rw [Polynomial.C_neg]; ring
    have hlin_ev0 : (linearRootFactor (z j₀)).eval 0 = 1 := by
      unfold linearRootFactor; simp
    have hq_ev0 : q.eval 0 ≠ 0 := by
      have h1 := congrArg (Polynomial.eval 0) hfac
      rw [Polynomial.eval_mul, hlin_ev0, one_mul] at h1
      rwa [← h1]
    have hq_ne : q ≠ 0 := fun h0 => hq_ev0 (by simp [h0])
    have hlin_ne : linearRootFactor (z j₀) ≠ 0 := fun h0 => by simp [h0] at hlin_ev0
    have hlin_deg : (linearRootFactor (z j₀)).natDegree = 1 :=
      natDegree_linearRootFactor (hzj₀ ▸ inv_ne_zero hr_ne)
    have hq_deg : q.natDegree = gam := by
      have hm := Polynomial.natDegree_mul hlin_ne hq_ne
      rw [← hfac, hdeg, hlin_deg] at hm; omega
    have hq_roots : ∀ s : L, q.eval s = 0 →
        (∏ j : Fin d, linearRootFactor (z j)).eval s = 0 := by
      intro s hs
      apply hroots s
      rw [hfac, Polynomial.eval_mul, hs, mul_zero]
    obtain ⟨cLead, kap', hcLead, hsum', hq_prod⟩ :=
      split_gBar_along_roots z gam q hq_deg hq_ev0 hq_roots
    let kap : Fin d → ℕ := fun j => if j = j₀ then kap' j + 1 else kap' j
    refine ⟨cLead, kap, hcLead, ?_, ?_⟩
    · have hsplit_sum :
          (∑ j : Fin d, kap j) = (∑ j : Fin d, kap' j) + 1 := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j₀),
          ← Finset.sum_erase_add _ _ (Finset.mem_univ j₀)]
        have heq_er :
            ∑ x ∈ Finset.univ.erase j₀, kap x =
              ∑ x ∈ Finset.univ.erase j₀, kap' x := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hne_j : x ≠ j₀ := (Finset.mem_erase.mp hx).1
          simp [kap, hne_j]
        rw [heq_er]
        simp [kap]
        omega
      rw [hsplit_sum, hsum']
    · rw [hfac, hq_prod]
      have hprod_step :
          linearRootFactor (z j₀) * (∏ j : Fin d, linearRootFactor (z j) ^ kap' j) =
            ∏ j : Fin d, linearRootFactor (z j) ^ kap j := by
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j₀),
          ← Finset.prod_erase_mul _ _ (Finset.mem_univ j₀)]
        have heq_er :
            ∏ x ∈ Finset.univ.erase j₀, linearRootFactor (z x) ^ kap' x =
              ∏ x ∈ Finset.univ.erase j₀, linearRootFactor (z x) ^ kap x := by
          refine Finset.prod_congr rfl fun x hx => ?_
          have hne_j : x ≠ j₀ := (Finset.mem_erase.mp hx).1
          simp [kap, hne_j]
        rw [heq_er]
        simp only [kap, ↓reduceIte, pow_succ]
        ring
      calc linearRootFactor (z j₀) *
            (Polynomial.C cLead * ∏ j : Fin d, linearRootFactor (z j) ^ kap' j)
          = Polynomial.C cLead *
              (linearRootFactor (z j₀) * ∏ j : Fin d, linearRootFactor (z j) ^ kap' j) := by ring
        _ = Polynomial.C cLead * ∏ j : Fin d, linearRootFactor (z j) ^ kap j := by
            rw [hprod_step]

/-- **Unconditional Algebraic-Closure Wronskian Partition Extraction
(`exists_validMultiRootPartition_of_reducedWronskianPair`)**:
over **every** characteristic-zero field `K` (not assumed algebraically closed!), every
`IsReducedWronskianPair ρ σ rPrime sPrime gBar hTilde` in `Polynomial K` with
`hTilde.natDegree = d` (`1 ≤ d`) and `gBar.natDegree = gam` admits a multiplicity vector
`kap : Fin d → ℕ` summing to `gam` that satisfies `ValidMultiRootPartition ρ σ rPrime sPrime d kap`. -/
theorem exists_validMultiRootPartition_of_reducedWronskianPair
    {K : Type*} [Field K] [CharZero K]
    {ρ σ rPrime sPrime : ℤ} {d gam : ℕ} (hd : 1 ≤ d)
    {gBar hTilde : Polynomial K}
    (hW : IsReducedWronskianPair ρ σ rPrime sPrime gBar hTilde)
    (hh_deg : hTilde.natDegree = d)
    (hg_deg : gBar.natDegree = gam) :
    ∃ kap : Fin d → ℕ,
      (∑ j : Fin d, kap j) = gam ∧
      ValidMultiRootPartition ρ σ rPrime sPrime d kap := by
  let L := AlgebraicClosure K
  let φ : K →+* L := algebraMap K L
  have : CharZero L := by
    refine ⟨fun a b hab => Nat.cast_injective (R := K) (φ.injective ?_)⟩
    simpa only [map_natCast] using hab
  let gL : Polynomial L := gBar.map φ
  let hL : Polynomial L := hTilde.map φ
  have hWL : IsReducedWronskianPair ρ σ rPrime sPrime gL hL :=
    map_isReducedWronskianPair φ hW
  have hhL_deg : hL.natDegree = d := by
    dsimp [hL]; rw [Polynomial.natDegree_map_eq_of_injective φ.injective, hh_deg]
  have hgL_deg : gL.natDegree = gam := by
    dsimp [gL]; rw [Polynomial.natDegree_map_eq_of_injective φ.injective, hg_deg]
  obtain ⟨z, hz, hhL_eq⟩ := split_eval_zero_one_poly d hL hhL_deg hWL.hTilde_eval_zero
  have hroots_inc : ∀ r : L, gL.eval r = 0 →
      (∏ j : Fin d, linearRootFactor (z j)).eval r = 0 := by
    intro r hr
    rw [← hhL_eq]
    have hdvd_g : Polynomial.X - Polynomial.C r ∣ gL := Polynomial.dvd_iff_isRoot.mpr hr
    have hdvd_h : Polynomial.X - Polynomial.C r ∣ hL :=
      reducedWronskian_factor_gBar_dvd_hTilde hWL (Polynomial.irreducible_X_sub_C r) hdvd_g
    exact Polynomial.dvd_iff_isRoot.mp hdvd_h
  obtain ⟨cLead, kap, hcLead, hsum, hgL_eq⟩ :=
    split_gBar_along_roots z gam gL hgL_deg hWL.gBar_eval_zero_ne hroots_inc
  rw [hhL_eq, hgL_eq] at hWL
  exact ⟨kap, hsum, validMultiRootPartition_of_reducedWronskianPair hd hz hcLead hWL⟩

/-! #### 4B. Quantum Joseph Commutator Lemma and Quantum GGV Central Theorem on `FractionalWeyl l K` -/

open TruthMines.JacobianConjecture
open TruthMines.JacobianConjecture.LaurentPolyY

/-- Canonical unital `K`-algebra embedding `WeylAlgebra 1 K →ₐ[K] FractionalWeyl l K` induced by
any Heisenberg-Weyl pair `P, Q : FractionalWeyl l K` satisfying `Q * P - P * Q = 1`
(`weylX 0 ↦ P`, `weylD 0 ↦ Q`). -/
noncomputable def evalWeylPQ {K : Type*} [Field K] [CharZero K] {l : ℕ}
    (P Q : FractionalWeyl l K) (hcomm : Q * P - P * Q = 1) :
    WeylAlgebra 1 K →ₐ[K] FractionalWeyl l K :=
  weylAlgebraLift
    (fun _ => P)
    (fun _ => Q)
    (fun i j => by fin_cases i; fin_cases j; rfl)
    (fun i j => by fin_cases i; fin_cases j; rfl)
    (fun i => by fin_cases i; exact hcomm)
    (fun i j hij => by fin_cases i; fin_cases j; exact absurd rfl hij)

@[simp]
theorem evalWeylPQ_weylX {K : Type*} [Field K] [CharZero K] {l : ℕ}
    (P Q : FractionalWeyl l K) (hcomm : Q * P - P * Q = 1) :
    evalWeylPQ P Q hcomm (weylX 0) = P :=
  weylAlgebraLift_weylX _ _ _ _ _ _ 0

@[simp]
theorem evalWeylPQ_weylD {K : Type*} [Field K] [CharZero K] {l : ℕ}
    (P Q : FractionalWeyl l K) (hcomm : Q * P - P * Q = 1) :
    evalWeylPQ P Q hcomm (weylD 0) = Q :=
  weylAlgebraLift_weylD _ _ _ _ _ _ 0

theorem evalWeylPQ_injective {K : Type*} [Field K] [CharZero K] {l : ℕ}
    (P Q : FractionalWeyl l K) (hcomm : Q * P - P * Q = 1) :
    Function.Injective (evalWeylPQ P Q hcomm) := by
  let φ : WeylAlgebra 1 K →+* FractionalWeyl l K := (evalWeylPQ P Q hcomm).toRingHom
  rcases weylAlgebra_ideal_eq_bot_or_top (RingHom.ker φ) with hbot | htop
  · exact (RingHom.injective_iff_ker_eq_bot φ).mpr hbot
  · exfalso
    have hone : (1 : WeylAlgebra 1 K) ∈ RingHom.ker φ := by rw [htop]; trivial
    rw [RingHom.mem_ker, map_one] at hone
    have hone_val : (1 : Module.End K (LaurentVar K)) (laurentSingle 0 (1 : K)) =
        (0 : Module.End K (LaurentVar K)) (laurentSingle 0 (1 : K)) :=
      congrArg (fun T : FractionalWeyl l K => T.1 (laurentSingle 0 (1 : K))) hone
    have hcoeff := congrArg (fun f : LaurentVar K => f.coeff 0) hone_val
    simp [laurentSingle] at hcoeff

theorem evalWeylPQ_mem_adjoin {K : Type*} [Field K] [CharZero K] {l : ℕ}
    (P Q : FractionalWeyl l K) (hcomm : Q * P - P * Q = 1) (W : WeylAlgebra 1 K) :
    evalWeylPQ P Q hcomm W ∈ Algebra.adjoin K ({P, Q} : Set (FractionalWeyl l K)) := by
  let S : Subalgebra K (FractionalWeyl l K) :=
    Algebra.adjoin K ({P, Q} : Set (FractionalWeyl l K))
  let T : Subalgebra K (WeylAlgebra 1 K) := S.comap (evalWeylPQ P Q hcomm)
  have htop : T = ⊤ :=
    weylAlgebra_subalgebra_eq_top T
      (fun i => by
        fin_cases i
        change evalWeylPQ P Q hcomm (weylX 0) ∈ S
        rw [evalWeylPQ_weylX]
        exact Algebra.subset_adjoin (by simp))
      (fun i => by
        fin_cases i
        change evalWeylPQ P Q hcomm (weylD 0) ∈ S
        rw [evalWeylPQ_weylD]
        exact Algebra.subset_adjoin (by simp))
  have hW : W ∈ T := by rw [htop]; trivial
  exact hW

/-- Right-iterated operator commutator `iterOpComm P k G = [..[G, P].., P]` (`k` times). -/
def iterOpComm {R : Type*} [Ring R] (P : R) : ℕ → R → R
  | 0, G => G
  | k + 1, G => iterOpComm P k G * P - P * iterOpComm P k G

theorem iterOpComm_map {K : Type*} [CommRing K] {A B : Type*} [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B) (P : A) :
    ∀ (k : ℕ) (G : A), φ (iterOpComm P k G) = iterOpComm (φ P) k (φ G)
  | 0, _ => rfl
  | k + 1, G => by
    simp only [iterOpComm, map_sub, map_mul, iterOpComm_map φ P k G]

theorem iterOpComm_add {R : Type*} [Ring R] (P : R) (j : ℕ) :
    ∀ (i : ℕ) (G : R), iterOpComm P (j + i) G = iterOpComm P i (iterOpComm P j G)
  | 0, _ => rfl
  | i + 1, G => by
    rw [Nat.add_succ]
    simp only [iterOpComm, iterOpComm_add P j i G]

private theorem exists_iterOpComm_weylX_eq_zero {K : Type*} [Field K] [CharZero K]
    (W : WeylAlgebra 1 K) :
    ∃ N : ℕ, iterOpComm (weylX 0) N W = 0 := by
  rcases diffOpEval_surjective W with ⟨c₀, rfl⟩
  let dOrd : ((Fin 1 →₀ ℕ) →₀ MvPolynomial (Fin 1) K) → ℕ :=
    fun c => c.support.sup (fun β => β 0)
  suffices ∀ (m : ℕ) (c : (Fin 1 →₀ ℕ) →₀ MvPolynomial (Fin 1) K),
      dOrd c ≤ m → ∃ N : ℕ, iterOpComm (weylX 0) N (diffOpEval c) = 0 by
    exact this (dOrd c₀) c₀ le_rfl
  intro m
  induction m with
  | zero =>
    intro c hord
    refine ⟨1, ?_⟩
    change diffOpEval c * weylX 0 - weylX 0 * diffOpEval c = 0
    rw [← diffOpEval_mul_weylX_sub]
    have hsum0 : (c.sum fun β P => Finsupp.single (β - Finsupp.single 0 1) ((β 0 : K) • P)) = 0 := by
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun β hβ => ?_
      have hβ0 : β 0 = 0 :=
        Nat.eq_zero_of_le_zero ((Finset.le_sup (f := fun γ : Fin 1 →₀ ℕ => γ 0) hβ).trans hord)
      simp [hβ0]
    rw [hsum0, map_zero]
  | succ m ih =>
    intro c hord
    let c' : (Fin 1 →₀ ℕ) →₀ MvPolynomial (Fin 1) K :=
      c.sum fun β P => Finsupp.single (β - Finsupp.single 0 1) ((β 0 : K) • P)
    have hord' : dOrd c' ≤ m := by
      refine Finset.sup_le fun γ hγ => ?_
      have hγc : c' γ ≠ 0 := Finsupp.mem_support_iff.mp hγ
      dsimp [c'] at hγc
      rw [Finsupp.sum_apply] at hγc
      obtain ⟨β, hβ, hβ_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγc
      by_cases hβ0 : β 0 = 0
      · simp [hβ0] at hβ_ne
      · have heq : β - Finsupp.single 0 1 = γ := by
          by_contra hne; simp [hne] at hβ_ne
        have hle : β 0 ≤ m + 1 :=
          (Finset.le_sup (f := fun δ : Fin 1 →₀ ℕ => δ 0) hβ).trans hord
        rw [← heq, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
    obtain ⟨N, hN⟩ := ih c' hord'
    refine ⟨N + 1, ?_⟩
    have hstep : iterOpComm (weylX 0) (1 + N) (diffOpEval c) =
        iterOpComm (weylX 0) N (diffOpEval c * weylX 0 - weylX 0 * diffOpEval c) :=
      iterOpComm_add (weylX 0) 1 N (diffOpEval c)
    rw [Nat.add_comm N 1, hstep, ← diffOpEval_mul_weylX_sub]
    exact hN

/-- Shift invariant `i - l * j` preserved by every normal-ordering step in `FractionalWeyl l K`. -/
private def fracShift (l : ℕ) (p : ℤ × ℕ) : ℤ :=
  p.1 - (l : ℤ) * (p.2 : ℤ)

private theorem moyal_dpow_shift_invariant {K : Type*} [Field K] (l : ℕ) :
    ∀ (b : ℕ) (a : ℤ) (e : ℕ),
      ∃ S : LaurentPolyY K,
        fracD (K := K) l ^ b * (fracTMonom l a * fracD l ^ e) = fracDiffOpEval l S ∧
        ∀ r ∈ S.coeff.support, fracShift l r = a - (l : ℤ) * ((b + e : ℕ) : ℤ)
  | 0, a, e => by
    refine ⟨monom a e 1, by simp [fracDiffOpEval_monom], ?_⟩
    intro r hr
    have hrc := Finsupp.mem_support_iff.mp hr
    rw [coeff_monom] at hrc
    have heq : (a, e) = r := by by_contra hne; simp [hne] at hrc
    rw [← heq]; unfold fracShift; simp
  | k + 1, a, e => by
    obtain ⟨S₁, hS₁, hw₁⟩ := moyal_dpow_shift_invariant (K := K) l k a (e + 1)
    obtain ⟨S₂, hS₂, hw₂⟩ := moyal_dpow_shift_invariant (K := K) l k (a - (l : ℤ)) e
    refine ⟨S₁ + ((a : K) / (l : K)) • S₂, ?_, ?_⟩
    · have hstep :
          fracD (K := K) l ^ (k + 1) * (fracTMonom l a * fracD l ^ e) =
            fracD l ^ k * (fracTMonom l a * fracD l ^ (e + 1)) +
              ((a : K) / (l : K)) •
                (fracD l ^ k * (fracTMonom l (a - (l : ℤ)) * fracD l ^ e)) := by
        calc fracD (K := K) l ^ (k + 1) * (fracTMonom l a * fracD l ^ e)
            = fracD l ^ k * ((fracD l * fracTMonom l a) * fracD l ^ e) := by
              rw [pow_succ]; simp only [mul_assoc]
          _ = _ := by
              rw [fracD_mul_fracTMonom, add_mul, mul_assoc (fracTMonom l a), ← pow_succ',
                smul_mul_assoc, mul_add, mul_smul_comm]
      rw [hstep, hS₁, hS₂, ← map_smul, ← map_add]
    · intro r hr
      rcases Finset.mem_union.mp (Finsupp.support_add hr) with hr₁ | hr₂
      · have h1 := hw₁ r hr₁
        push_cast at h1 ⊢; linarith
      · have hr₂' : r ∈ S₂.coeff.support := by
          have hc : (((a : K) / (l : K)) • S₂).coeff r ≠ 0 := Finsupp.mem_support_iff.mp hr₂
          rw [coeff_smul] at hc
          exact Finsupp.mem_support_iff.mpr fun h0 => hc (by rw [h0, mul_zero])
        have h2 := hw₂ r hr₂'
        push_cast at h2 ⊢; linarith

private theorem fracShift_mem_support_mul {K : Type*} [Field K] [CharZero K]
    {l : ℕ} (hl : 1 ≤ l) (A B : FractionalWeyl l K) :
    ∀ r ∈ (fracSymbol l hl (A * B)).coeff.support,
      ∃ p ∈ (fracSymbol l hl A).coeff.support,
        ∃ q ∈ (fracSymbol l hl B).coeff.support,
          fracShift l r = fracShift l p + fracShift l q := by
  let PA := fracSymbol l hl A
  let PB := fracSymbol l hl B
  have hmul_eval : ∀ (a : ℤ) (U : LaurentPolyY K),
      fracTMonom l a * fracDiffOpEval l U = fracDiffOpEval l (monom a 0 1 * U) := by
    intro a U
    induction U using LaurentPolyY.induction_linear with
    | h0 => simp
    | hadd U₁ U₂ h₁ h₂ => rw [map_add, mul_add, mul_add, map_add, h₁, h₂]
    | hmonom i j c =>
      rw [monom_mul_monom, zero_add, one_mul, fracDiffOpEval_monom, fracDiffOpEval_monom,
        mul_smul_comm, ← mul_assoc, ← fracTMonom_add]
  have hAB :
      A * B =
        ∑ p ∈ PA.coeff.support, ∑ q ∈ PB.coeff.support,
          fracDiffOpEval l (monom p.1 p.2 (PA.coeff p)) *
            fracDiffOpEval l (monom q.1 q.2 (PB.coeff q)) := by
    conv_lhs =>
      rw [← fracDiffOpEval_fracSymbol l hl A, ← fracDiffOpEval_fracSymbol l hl B]
    change fracDiffOpEval l PA * fracDiffOpEval l PB = _
    conv_lhs => rw [LaurentPolyY.eq_sum_support PA, LaurentPolyY.eq_sum_support PB,
      map_sum, map_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
  intro r hr
  have hrc := Finsupp.mem_support_iff.mp hr
  rw [hAB, map_sum, coeff_sum] at hrc
  obtain ⟨p, hp, hp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrc
  rw [map_sum, coeff_sum] at hp_ne
  obtain ⟨q, hq, hpq_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp_ne
  obtain ⟨S₀, hS₀, hw₀⟩ := moyal_dpow_shift_invariant (K := K) l p.2 q.1 q.2
  have hmon_prod :
      fracSymbol l hl
        (fracDiffOpEval l (monom p.1 p.2 (PA.coeff p)) *
          fracDiffOpEval l (monom q.1 q.2 (PB.coeff q))) =
        (PA.coeff p * PB.coeff q) • (monom p.1 0 1 * S₀) := by
    rw [fracDiffOpEval_monom, fracDiffOpEval_monom, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_assoc (fracTMonom l p.1), hS₀, hmul_eval, ← map_smul, fracSymbol_fracDiffOpEval]
  rw [hmon_prod, coeff_smul] at hpq_ne
  have hrmul : r ∈ (monom p.1 0 (1 : K) * S₀).coeff.support :=
    Finsupp.mem_support_iff.mpr fun h0 => hpq_ne (by rw [h0, mul_zero])
  obtain ⟨u, hu, v, hv, rfl, -⟩ := exists_add_of_mem_support_mul hrmul
  have huc := Finsupp.mem_support_iff.mp hu
  rw [coeff_monom] at huc
  have hu_eq : (p.1, (0 : ℕ)) = u := by by_contra hne; simp [hne] at huc
  have hv_sh := hw₀ v hv
  refine ⟨p, hp, q, hq, ?_⟩
  rw [← hu_eq]
  unfold fracShift at hv_sh ⊢
  dsimp at hv_sh ⊢
  linarith

private theorem weylDMonom_single_zero {K : Type*} [CommRing K] :
    ∀ b : ℕ, weylDMonom (n := 1) (R := K) (Finsupp.single 0 b) = weylD 0 ^ b
  | 0 => by simp
  | b + 1 => by
    have hadd : Finsupp.single (0 : Fin 1) (b + 1) =
        Finsupp.single 0 b + Finsupp.single 0 1 := by
      rw [← Finsupp.single_add]
    rw [hadd, ← weylD_mul_weylDMonom, weylDMonom_single_zero b, pow_succ']

private theorem weylBoxSum_ne_zero {K : Type*} [Field K] [CharZero K]
    {A : Finset (ℕ × ℕ)} {f : ℕ × ℕ → K} {ab₀ : ℕ × ℕ}
    (hab₀ : ab₀ ∈ A) (hfab₀ : f ab₀ ≠ 0) :
    (∑ ab ∈ A, f ab • (weylX (n := 1) (R := K) 0 ^ ab.1 * weylD 0 ^ ab.2)) ≠ 0 := by
  have hterm : ∀ ab : ℕ × ℕ,
      f ab • (weylX (n := 1) (R := K) 0 ^ ab.1 * weylD 0 ^ ab.2) =
        diffOpEval (Finsupp.single (Finsupp.single 0 ab.2)
          (f ab • (MvPolynomial.X 0 ^ ab.1))) := by
    intro ab
    rw [diffOpEval_single, map_smul, map_pow, polyToWeyl_X, weylDMonom_single_zero,
      smul_mul_assoc]
  intro hzero
  have hsum_eq :
      diffOpEval (∑ ab ∈ A, Finsupp.single (Finsupp.single (0 : Fin 1) ab.2)
        (f ab • (MvPolynomial.X (0 : Fin 1) ^ ab.1 : MvPolynomial (Fin 1) K))) = 0 := by
    rw [map_sum]
    simpa only [hterm] using hzero
  have hc_zero := diffOpEval_injective (hsum_eq.trans (map_zero diffOpEval).symm)
  have hpoly_zero :=
    congrArg (fun c : (Fin 1 →₀ ℕ) →₀ MvPolynomial (Fin 1) K =>
      (c (Finsupp.single 0 ab₀.2)).coeff (Finsupp.single 0 ab₀.1)) hc_zero
  change ((∑ ab ∈ A, Finsupp.single (Finsupp.single (0 : Fin 1) ab.2) (f ab • (MvPolynomial.X (0 : Fin 1) ^ ab.1 : MvPolynomial (Fin 1) K))) (Finsupp.single 0 ab₀.2)).coeff (Finsupp.single 0 ab₀.1) = 0 at hpoly_zero
  rw [Finsupp.finsetSum_apply, MvPolynomial.coeff_sum, Finset.sum_eq_single ab₀] at hpoly_zero
  · simp only [Finsupp.single_eq_same, MvPolynomial.coeff_smul, smul_eq_mul,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ↓reduceIte,
      mul_one] at hpoly_zero
    exact hfab₀ hpoly_zero
  · intro ab _ hab_ne
    rw [Finsupp.single_apply]
    split_ifs with hb_eq
    · have hb : ab.2 = ab₀.2 := by
        have h1 := congrArg (fun γ : Fin 1 →₀ ℕ => γ 0) hb_eq
        simpa using h1.symm.symm
      have ha_ne : Finsupp.single (0 : Fin 1) ab.1 ≠ Finsupp.single 0 ab₀.1 := by
        intro ha_eq
        have ha : ab.1 = ab₀.1 := by
          have h1 := congrArg (fun γ : Fin 1 →₀ ℕ => γ 0) ha_eq
          simpa using h1
        exact hab_ne (Prod.ext ha hb)
      simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ha_ne]
    · simp
  · intro hn; exact absurd hab₀ hn

private theorem equal_weight_comm_proportional_of_pos_rho
    {K : Type*} [Field K] [CharZero K]
    {ρ σL w dB : ℤ} (hρ : 0 < ρ) (hdB : 0 < dB)
    {U V B : LaurentPolyY K} (hV0 : V ≠ 0) (hB0 : B ≠ 0)
    (hU : IsWeightedHomog ρ σL w U) (hV : IsWeightedHomog ρ σL w V)
    (hB : IsWeightedHomog ρ σL dB B)
    (hUB : laurentBracket U B = 0) (hVB : laurentBracket V B = 0) :
    ∃ lam : K, U = C lam * V := by
  have hρ_ne : ρ ≠ 0 := by omega
  let u := dehomX U
  let v := dehomX V
  let b := dehomX B
  have hv_ne : v ≠ 0 := fun h0 => hV0
    (dehomX_injective_of_isWeightedHomog hρ_ne hV (isWeightedHomog_zero ρ σL w)
      (by simpa [v] using h0))
  have hb_ne : b ≠ 0 := fun h0 => hB0
    (dehomX_injective_of_isWeightedHomog hρ_ne hB (isWeightedHomog_zero ρ σL dB)
      (by simpa [b] using h0))
  have hu_br := dehomX_laurentBracket_of_isWeightedHomog hU hB
  rw [hUB, map_zero, mul_zero] at hu_br
  have hv_br := dehomX_laurentBracket_of_isWeightedHomog hV hB
  rw [hVB, map_zero, mul_zero] at hv_br
  have hdBK_ne : Polynomial.C (dB : K) ≠ (0 : Polynomial K) :=
    Polynomial.C_ne_zero.mpr (Int.cast_ne_zero.mpr (by omega))
  have hwron : u.derivative * v = u * v.derivative := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (mul_ne_zero hdBK_ne hb_ne)
    rw [mul_zero]
    dsimp [u, v, b]
    linear_combination (dehomX V) * hu_br - (dehomX U) * hv_br
  obtain ⟨lam, hlam⟩ := eq_C_mul_of_derivative_wronskian hv_ne hwron
  refine ⟨lam, ?_⟩
  apply dehomX_injective_of_isWeightedHomog hρ_ne hU (isWeightedHomog_C_mul lam hV)
  rw [map_mul, dehomX_C]
  exact hlam

private theorem weight_pow_le_posBound {K : Type*} [Field K] [CharZero K]
    {l : ℕ} (hl : 1 ≤ l) {ρ σ : ℤ} (hsum : 0 < ρ + σ)
    (A : FractionalWeyl l K) {M : ℤ} (hM0 : 0 ≤ M)
    (hA : ∀ p ∈ (fracSymbol l hl A).coeff.support, weight ρ ((l : ℤ) * σ) p ≤ M) :
    ∀ (k : ℕ), ∀ r ∈ (fracSymbol l hl (A ^ k)).coeff.support,
      weight ρ ((l : ℤ) * σ) r ≤ (k : ℤ) * M
  | 0, r, hr => by
    rw [pow_zero, fracSymbol_one] at hr
    have hrc := Finsupp.mem_support_iff.mp hr
    rw [coeff_monom] at hrc
    have heq : ((0 : ℤ), (0 : ℕ)) = r := by by_contra hne; simp [hne] at hrc
    rw [← heq]; unfold weight; simp
  | k + 1, r, hr => by
    rw [pow_succ] at hr
    have hle := (fracSymbol_mul_top hl hsum (A ^ k) A).1 r hr
    by_cases hAk0 : fracSymbol l hl (A ^ k) = 0
    · exfalso
      have h0 : A ^ k = 0 := by
        rw [← fracDiffOpEval_fracSymbol l hl (A ^ k), hAk0, map_zero]
      rw [h0, zero_mul, map_zero] at hr; simp at hr
    · by_cases hA0 : fracSymbol l hl A = 0
      · exfalso
        have h0 : A = 0 := by rw [← fracDiffOpEval_fracSymbol l hl A, hA0, map_zero]
        rw [h0, mul_zero, map_zero] at hr; simp at hr
      · have hv1 : vWeight ρ ((l : ℤ) * σ) (fracSymbol l hl (A ^ k)) ≤ (k : ℤ) * M :=
          vWeight_le_of_bound hAk0 (weight_pow_le_posBound hl hsum A hM0 hA k)
        have hv2 : vWeight ρ ((l : ℤ) * σ) (fracSymbol l hl A) ≤ M :=
          vWeight_le_of_bound hA0 hA
        push_cast; linarith

private theorem fracShift_pow_ge_negBound {K : Type*} [Field K] [CharZero K]
    {l : ℕ} (hl : 1 ≤ l) (A : FractionalWeyl l K) {sMin : ℤ} (hs0 : sMin ≤ 0)
    (hA : ∀ p ∈ (fracSymbol l hl A).coeff.support, sMin ≤ fracShift l p) :
    ∀ (k : ℕ), ∀ r ∈ (fracSymbol l hl (A ^ k)).coeff.support,
      (k : ℤ) * sMin ≤ fracShift l r
  | 0, r, hr => by
    rw [pow_zero, fracSymbol_one] at hr
    have hrc := Finsupp.mem_support_iff.mp hr
    rw [coeff_monom] at hrc
    have heq : ((0 : ℤ), (0 : ℕ)) = r := by by_contra hne; simp [hne] at hrc
    rw [← heq]; unfold fracShift; simp
  | k + 1, r, hr => by
    rw [pow_succ] at hr
    obtain ⟨p, hp, q, hq, hsh⟩ := fracShift_mem_support_mul hl (A ^ k) A r hr
    have h1 := fracShift_pow_ge_negBound hl A hs0 hA k p hp
    have h2 := hA q hq
    push_cast; linarith

/-- **Quantum Joseph Commutator Lemma (`fractionalWeyl_joseph_commutator_lemma`)**:
for any `1 ≤ l`, `(ρ, σ)` with `0 < ρ` and `0 < ρ + σ`, and any Heisenberg-Weyl operator pair
`P, Q : FractionalWeyl l K` satisfying `Q * P - P * Q = 1` and
`0 < vWeight ρ (l * σ) (fracSymbol l hl P)`, there exists `G₀ ∈ Algebra.adjoin K {P, Q}` (`G₀ ≠ 0`)
such that `fracCommSymbol l (ℓ(G₀)) (ℓ(P)) ≠ 0`,
`fracCommSymbol l (fracCommSymbol l (ℓ(G₀)) (ℓ(P))) (ℓ(P)) = 0`, and for every `i ≥ 1`,
`fracCommSymbol l (ℓ(iterOpComm P i G₀)) (ℓ(P)) = 0`. -/
theorem fractionalWeyl_joseph_commutator_lemma {K : Type*} [Field K] [CharZero K]
    {l : ℕ} (hl : 1 ≤ l) {ρ σ : ℤ} (hρ : 0 < ρ) (hsum : 0 < ρ + σ)
    {P Q : FractionalWeyl l K} (hcomm : Q * P - P * Q = 1)
    (hvP : 0 < vWeight ρ ((l : ℤ) * σ) (fracSymbol l hl P)) :
    let σL : ℤ := (l : ℤ) * σ
    ∃ W₀ : WeylAlgebra 1 K,
      let G₀ := evalWeylPQ P Q hcomm W₀
      G₀ ∈ Algebra.adjoin K ({P, Q} : Set (FractionalWeyl l K)) ∧
      G₀ ≠ 0 ∧
      fracCommSymbol l (leadForm ρ σL (fracSymbol l hl G₀))
        (leadForm ρ σL (fracSymbol l hl P)) ≠ 0 ∧
      fracCommSymbol l
        (fracCommSymbol l (leadForm ρ σL (fracSymbol l hl G₀))
          (leadForm ρ σL (fracSymbol l hl P)))
        (leadForm ρ σL (fracSymbol l hl P)) = 0 ∧
      ∀ i : ℕ, 1 ≤ i →
        fracCommSymbol l (leadForm ρ σL (fracSymbol l hl (iterOpComm P i G₀)))
          (leadForm ρ σL (fracSymbol l hl P)) = 0 := by
  let σL : ℤ := (l : ℤ) * σ
  let φ := evalWeylPQ P Q hcomm
  have hφ_inj : Function.Injective φ := evalWeylPQ_injective P Q hcomm
  let SP := fracSymbol l hl P
  let SQ := fracSymbol l hl Q
  have hSP_ne : SP ≠ 0 := by
    intro h0; dsimp [SP] at h0; rw [h0] at hvP; unfold vWeight at hvP; simp at hvP
  have hLP_ne : leadForm ρ σL SP ≠ 0 := leadForm_ne_zero ρ σL hSP_ne
  -- Step 1: Existence of `W : WeylAlgebra 1 K` whose leading symbol does not commute with `ℓ(P)`.
  have hexists_nc :
      ∃ W : WeylAlgebra 1 K,
        fracCommSymbol l (leadForm ρ σL (fracSymbol l hl (φ W))) (leadForm ρ σL SP) ≠ 0 := by
    by_contra h_all
    push Not at h_all
    let MP : ℤ := Nat.cast (SP.coeff.support.sup fun p : ℤ × ℕ => (weight ρ σL p).toNat)
    let MQ : ℤ := Nat.cast (SQ.coeff.support.sup fun p : ℤ × ℕ => (weight ρ σL p).toNat)
    let M₀ : ℤ := MP + MQ
    let sP : ℤ := -Nat.cast (SP.coeff.support.sup fun p : ℤ × ℕ => (-fracShift l p).toNat)
    let sQ : ℤ := -Nat.cast (SQ.coeff.support.sup fun p : ℤ × ℕ => (-fracShift l p).toNat)
    let m₀ : ℤ := ρ * (sP + sQ)
    have hMP_ge : ∀ p ∈ SP.coeff.support, weight ρ σL p ≤ MP := fun p hp => by
      have h1 := Finset.le_sup (f := fun q => (weight ρ σL q).toNat) hp
      dsimp [MP]; omega
    have hMQ_ge : ∀ p ∈ SQ.coeff.support, weight ρ σL p ≤ MQ := fun p hp => by
      have h1 := Finset.le_sup (f := fun q => (weight ρ σL q).toNat) hp
      dsimp [MQ]; omega
    have hsP_le : ∀ p ∈ SP.coeff.support, sP ≤ fracShift l p := fun p hp => by
      have h1 := Finset.le_sup (f := fun q => (-fracShift l q).toNat) hp
      dsimp [sP]; omega
    have hsQ_le : ∀ p ∈ SQ.coeff.support, sQ ≤ fracShift l p := fun p hp => by
      have h1 := Finset.le_sup (f := fun q => (-fracShift l q).toNat) hp
      dsimp [sQ]; omega
    have hM₀_nonneg : 0 ≤ M₀ := by dsimp [M₀, MP, MQ]; omega
    have hm₀_nonpos : m₀ ≤ 0 := by
      have h1 : sP + sQ ≤ 0 := by dsimp [sP, sQ]; omega
      dsimp [m₀]; nlinarith
    let D : ℕ := (M₀ - m₀).toNat
    have hDZ : (D : ℤ) = M₀ - m₀ := Int.toNat_of_nonneg (by omega)
    let t : ℕ := D + 1
    let box : Finset (ℕ × ℕ) := Finset.range (t + 1) ×ˢ Finset.range (t + 1)
    let boxOp (A : Finset (ℕ × ℕ)) (f : ℕ × ℕ → K) : WeylAlgebra 1 K :=
      ∑ ab ∈ A, f ab • (weylX 0 ^ ab.1 * weylD 0 ^ ab.2)
    have hbox_bounds :
        ∀ {A : Finset (ℕ × ℕ)} (_ : A ⊆ box) (f : ℕ × ℕ → K),
          ∀ r ∈ (fracSymbol l hl (φ (boxOp A f))).coeff.support,
            m₀ * (t : ℤ) ≤ weight ρ σL r ∧ weight ρ σL r ≤ M₀ * (t : ℤ) := by
      intro A hAsub f r hr
      have hrc := Finsupp.mem_support_iff.mp hr
      dsimp [boxOp] at hrc
      rw [map_sum, map_sum, coeff_sum] at hrc
      obtain ⟨ab, hab, hab_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrc
      have hab_box := Finset.mem_product.mp (hAsub hab)
      have ha_le : ab.1 ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hab_box.1)
      have hb_le : ab.2 ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hab_box.2)
      have hφ_mon : φ (f ab • (weylX 0 ^ ab.1 * weylD 0 ^ ab.2)) =
          f ab • (P ^ ab.1 * Q ^ ab.2) := by
        rw [map_smul, map_mul, map_pow, map_pow]
        dsimp [φ]; rw [evalWeylPQ_weylX, evalWeylPQ_weylD]
      rw [hφ_mon, map_smul, coeff_smul] at hab_ne
      have hr_pq : r ∈ (fracSymbol l hl (P ^ ab.1 * Q ^ ab.2)).coeff.support :=
        Finsupp.mem_support_iff.mpr fun h0 => hab_ne (by rw [h0, mul_zero])
      -- Upper bound:
      have hup : weight ρ σL r ≤ M₀ * (t : ℤ) := by
        have h1 := (fracSymbol_mul_top hl hsum (P ^ ab.1) (Q ^ ab.2)).1 r hr_pq
        by_cases hPa0 : fracSymbol l hl (P ^ ab.1) = 0
        · exfalso
          have h0 : P ^ ab.1 = 0 := by
            rw [← fracDiffOpEval_fracSymbol l hl (P ^ ab.1), hPa0, map_zero]
          rw [h0, zero_mul, map_zero] at hr_pq; simp at hr_pq
        · by_cases hQb0 : fracSymbol l hl (Q ^ ab.2) = 0
          · exfalso
            have h0 : Q ^ ab.2 = 0 := by
              rw [← fracDiffOpEval_fracSymbol l hl (Q ^ ab.2), hQb0, map_zero]
            rw [h0, mul_zero, map_zero] at hr_pq; simp at hr_pq
          · have hv1 : vWeight ρ σL (fracSymbol l hl (P ^ ab.1)) ≤ (ab.1 : ℤ) * MP :=
              vWeight_le_of_bound hPa0
                (weight_pow_le_posBound hl hsum P (by dsimp [MP]; omega) hMP_ge ab.1)
            have hv2 : vWeight ρ σL (fracSymbol l hl (Q ^ ab.2)) ≤ (ab.2 : ℤ) * MQ :=
              vWeight_le_of_bound hQb0
                (weight_pow_le_posBound hl hsum Q (by dsimp [MQ]; omega) hMQ_ge ab.2)
            have haMP : (ab.1 : ℤ) * MP ≤ (t : ℤ) * MP :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast ha_le) (by dsimp [MP]; omega)
            have hbMQ : (ab.2 : ℤ) * MQ ≤ (t : ℤ) * MQ :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hb_le) (by dsimp [MQ]; omega)
            dsimp [M₀]; linarith
      -- Lower bound:
      have hlo : m₀ * (t : ℤ) ≤ weight ρ σL r := by
        obtain ⟨p, hp, q, hq, hsh⟩ := fracShift_mem_support_mul hl (P ^ ab.1) (Q ^ ab.2) r hr_pq
        have hp_sh := fracShift_pow_ge_negBound hl P (by dsimp [sP]; omega) hsP_le ab.1 p hp
        have hq_sh := fracShift_pow_ge_negBound hl Q (by dsimp [sQ]; omega) hsQ_le ab.2 q hq
        have ha_sP : (t : ℤ) * sP ≤ (ab.1 : ℤ) * sP :=
          mul_le_mul_of_nonpos_right (by exact_mod_cast ha_le) (by dsimp [sP]; omega)
        have hb_sQ : (t : ℤ) * sQ ≤ (ab.2 : ℤ) * sQ :=
          mul_le_mul_of_nonpos_right (by exact_mod_cast hb_le) (by dsimp [sQ]; omega)
        have hr_sh : (sP + sQ) * (t : ℤ) ≤ fracShift l r := by linarith
        have hw_decomp : weight ρ σL r =
            ρ * fracShift l r + (l : ℤ) * (ρ + σ) * (r.2 : ℤ) := by
          unfold weight fracShift; dsimp [σL]; ring
        have hnonneg_y : 0 ≤ (l : ℤ) * (ρ + σ) * (r.2 : ℤ) :=
          mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
        have hρ_mul : ρ * ((sP + sQ) * (t : ℤ)) ≤ ρ * fracShift l r :=
          mul_le_mul_of_nonneg_left hr_sh (by omega)
        dsimp [m₀]; linarith
      exact ⟨hlo, hup⟩
    -- Peel `(M₀ - m₀) * t + 1` dimensions by induction on `n`:
    have peel :
        ∀ (n : ℕ) (A : Finset (ℕ × ℕ)), A ⊆ box → n < A.card →
          ∃ f : ℕ × ℕ → K,
            (∃ ab ∈ A, f ab ≠ 0) ∧
            vWeight ρ σL (fracSymbol l hl (φ (boxOp A f))) ≤ M₀ * (t : ℤ) - (n : ℤ) := by
      intro n
      induction n with
      | zero =>
        intro A hAsub hcard
        obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega)
        let f : ℕ × ℕ → K := fun ab => if ab = a₀ then 1 else 0
        have hw_ne : boxOp A f ≠ 0 :=
          weylBoxSum_ne_zero ha₀ (by simp [f])
        have hsym_ne : fracSymbol l hl (φ (boxOp A f)) ≠ 0 := by
          intro h0
          apply hw_ne
          apply hφ_inj
          rw [map_zero, ← fracDiffOpEval_fracSymbol l hl (φ (boxOp A f)), h0, map_zero]
        refine ⟨f, ⟨a₀, ha₀, by simp [f]⟩, ?_⟩
        simpa using vWeight_le_of_bound hsym_ne fun r hr => (hbox_bounds hAsub f r hr).2
      | succ n ih =>
        intro A hAsub hcard
        obtain ⟨f₁, ⟨ab₁, hab₁, hfab₁⟩, hv₁⟩ := ih A hAsub (by omega)
        by_cases hstrict₁ :
            vWeight ρ σL (fracSymbol l hl (φ (boxOp A f₁))) ≤ M₀ * (t : ℤ) - ((n + 1 : ℕ) : ℤ)
        · exact ⟨f₁, ⟨ab₁, hab₁, hfab₁⟩, hstrict₁⟩
        · have hv₁_eq :
              vWeight ρ σL (fracSymbol l hl (φ (boxOp A f₁))) = M₀ * (t : ℤ) - (n : ℤ) := by
            push_cast at hstrict₁; omega
          let A' : Finset (ℕ × ℕ) := A.erase ab₁
          have hA'sub : A' ⊆ box := (Finset.erase_subset ab₁ A).trans hAsub
          have hcard' : n < A'.card := by
            rw [Finset.card_erase_of_mem hab₁]; omega
          obtain ⟨f₂, ⟨ab₂, hab₂_er, hfab₂⟩, hv₂⟩ := ih A' hA'sub hcard'
          let g₂ : ℕ × ℕ → K := fun ab => if ab ∈ A' then f₂ ab else 0
          have hg₂_eq : boxOp A g₂ = boxOp A' f₂ := by
            dsimp [boxOp, g₂]
            simp only [ite_smul, zero_smul]
            rw [← Finset.sum_filter]
            have hfilt : A.filter (fun ab => ab ∈ A') = A' :=
              Finset.filter_mem_eq_inter.trans
                (Finset.inter_eq_right.mpr (Finset.erase_subset ab₁ A))
            rw [hfilt]
          by_cases hstrict₂ :
              vWeight ρ σL (fracSymbol l hl (φ (boxOp A' f₂))) ≤ M₀ * (t : ℤ) - ((n + 1 : ℕ) : ℤ)
          · refine ⟨g₂, ⟨ab₂, Finset.mem_of_mem_erase hab₂_er, by simp [g₂, hab₂_er, hfab₂]⟩, ?_⟩
            rwa [hg₂_eq]
          · have hv₂_eq :
                vWeight ρ σL (fracSymbol l hl (φ (boxOp A' f₂))) = M₀ * (t : ℤ) - (n : ℤ) := by
              push_cast at hstrict₂; omega
            let z₁ := fracSymbol l hl (φ (boxOp A f₁))
            let z₂ := fracSymbol l hl (φ (boxOp A' f₂))
            have hz₁_ne : z₁ ≠ 0 := by
              intro h0
              exact weylBoxSum_ne_zero hab₁ hfab₁
                (hφ_inj (by
                  dsimp [z₁] at h0; rw [map_zero, ← fracDiffOpEval_fracSymbol l hl (φ (boxOp A f₁)), h0, map_zero]))
            have hz₂_ne : z₂ ≠ 0 := by
              intro h0
              exact weylBoxSum_ne_zero hab₂_er hfab₂
                (hφ_inj (by
                  dsimp [z₂] at h0; rw [map_zero, ← fracDiffOpEval_fracSymbol l hl (φ (boxOp A' f₂)), h0, map_zero]))
            have hbr₁ : laurentBracket (leadForm ρ σL z₁) (leadForm ρ σL SP) = 0 :=
              (fracCommSymbol_eq_zero_iff hl _ _).mp (h_all (boxOp A f₁))
            have hbr₂ : laurentBracket (leadForm ρ σL z₂) (leadForm ρ σL SP) = 0 :=
              (fracCommSymbol_eq_zero_iff hl _ _).mp (h_all (boxOp A' f₂))
            have hhom₁ : IsWeightedHomog ρ σL (M₀ * (t : ℤ) - (n : ℤ)) (leadForm ρ σL z₁) :=
              hv₁_eq ▸ leadForm_isWeightedHomog ρ σL z₁
            have hhom₂ : IsWeightedHomog ρ σL (M₀ * (t : ℤ) - (n : ℤ)) (leadForm ρ σL z₂) :=
              hv₂_eq ▸ leadForm_isWeightedHomog ρ σL z₂
            obtain ⟨lam, hlam⟩ :=
              equal_weight_comm_proportional_of_pos_rho hρ hvP
                (leadForm_ne_zero ρ σL hz₂_ne) hLP_ne
                hhom₁ hhom₂ (leadForm_isWeightedHomog ρ σL SP) hbr₁ hbr₂
            let f : ℕ × ℕ → K := fun ab => f₁ ab - lam * g₂ ab
            have hfab₁' : f ab₁ ≠ 0 := by
              have hg₂_ab₁ : g₂ ab₁ = 0 := by simp [g₂, A']
              dsimp [f]; rw [hg₂_ab₁, mul_zero, sub_zero]; exact hfab₁
            have hbox_sub : boxOp A f = boxOp A f₁ - lam • boxOp A' f₂ := by
              rw [← hg₂_eq]
              dsimp [boxOp, f]
              rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun ab _ => ?_
              rw [sub_smul, mul_smul]
            have hz_ne : fracSymbol l hl (φ (boxOp A f)) ≠ 0 := by
              intro h0
              exact weylBoxSum_ne_zero hab₁ hfab₁'
                (hφ_inj (by
                  rw [map_zero, ← fracDiffOpEval_fracSymbol l hl (φ (boxOp A f)), h0, map_zero]))
            have hz_eq : fracSymbol l hl (φ (boxOp A f)) = z₁ - C lam * z₂ := by
              rw [hbox_sub, map_sub, map_smul, map_sub, map_smul, C_mul_eq_smul]
            refine ⟨f, ⟨ab₁, hab₁, hfab₁'⟩, ?_⟩
            refine vWeight_le_of_bound hz_ne fun r hr => ?_
            rw [hz_eq] at hr
            have hrc : (z₁ - C lam * z₂).coeff r ≠ 0 := Finsupp.mem_support_iff.mp hr
            have hle_b : weight ρ σL r ≤ M₀ * (t : ℤ) - (n : ℤ) := by
              rw [coeff_sub, coeff_C_mul] at hrc
              by_cases hr1 : z₁.coeff r ≠ 0
              · exact hv₁_eq ▸ weight_le_vWeight (Finsupp.mem_support_iff.mpr hr1)
              · push Not at hr1
                have hr2 : z₂.coeff r ≠ 0 := fun h0 => hrc (by simp [hr1, h0])
                exact hv₂_eq ▸ weight_le_vWeight (Finsupp.mem_support_iff.mpr hr2)
            have hne_b : weight ρ σL r ≠ M₀ * (t : ℤ) - (n : ℤ) := by
              intro hw_eq
              have htop0 :
                  (homogPart ρ σL (M₀ * (t : ℤ) - (n : ℤ)) (z₁ - C lam * z₂)).coeff r = 0 := by
                rw [homogPart_sub]
                have hp1 : homogPart ρ σL (M₀ * (t : ℤ) - (n : ℤ)) z₁ = leadForm ρ σL z₁ := by
                  unfold leadForm; rw [hv₁_eq]
                have hp2 : homogPart ρ σL (M₀ * (t : ℤ) - (n : ℤ)) (C lam * z₂) =
                    C lam * leadForm ρ σL z₂ := by
                  apply ext_coeff; intro i j
                  rw [coeff_homogPart, coeff_C_mul, coeff_C_mul, coeff_leadForm, hv₂_eq]
                  split_ifs <;> ring
                rw [hp1, hp2, hlam, sub_self, coeff_zero]
              rw [coeff_homogPart] at htop0
              simp only [hw_eq, ↓reduceIte] at htop0
              exact hrc htop0
            omega
    let n_big : ℕ := D * t + 1
    have hbox_card : box.card = (t + 1) * (t + 1) := by simp [box, Finset.card_product]
    have hn_lt : n_big < box.card := by rw [hbox_card]; dsimp [n_big, t]; nlinarith
    obtain ⟨f_bad, ⟨ab_bad, hab_bad, hfab_bad⟩, hv_bad⟩ :=
      peel n_big box (Finset.Subset.refl _) hn_lt
    have hz_bad_ne : fracSymbol l hl (φ (boxOp box f_bad)) ≠ 0 := by
      intro h0
      exact weylBoxSum_ne_zero hab_bad hfab_bad
        (hφ_inj (by
          rw [map_zero, ← fracDiffOpEval_fracSymbol l hl (φ (boxOp box f_bad)), h0, map_zero]))
    obtain ⟨r₀, hr₀, hwr₀⟩ := exists_mem_support_weight_eq_vWeight ρ σL hz_bad_ne
    have hlo : m₀ * (t : ℤ) ≤ vWeight ρ σL (fracSymbol l hl (φ (boxOp box f_bad))) :=
      hwr₀ ▸ (hbox_bounds (Finset.Subset.refl _) f_bad r₀ hr₀).1
    have hhi : M₀ * (t : ℤ) - (n_big : ℤ) = m₀ * (t : ℤ) - 1 := by
      dsimp [n_big]; rw [hDZ]; ring
    linarith
  -- Step 2: Take the last index `j < N` where `fracCommSymbol l (ℓ(seq j)) (ℓ(P)) ≠ 0`.
  obtain ⟨W, hW_nc⟩ := hexists_nc
  obtain ⟨N, hN_zero⟩ := exists_iterOpComm_weylX_eq_zero W
  let seqW (k : ℕ) : WeylAlgebra 1 K := iterOpComm (weylX 0) k W
  have hφ_seq : ∀ k : ℕ, φ (seqW k) = iterOpComm P k (φ W) := fun k => by
    dsimp [seqW, φ]
    rw [iterOpComm_map, evalWeylPQ_weylX]
  have hN_pos : 1 ≤ N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    have hW0 : W = 0 := by simpa [seqW, hN0, iterOpComm] using hN_zero
    rw [hW0, map_zero, map_zero] at hW_nc
    have hL0 : leadForm ρ σL (0 : LaurentPolyY K) = 0 := by
      apply ext_coeff; intro i j; simp [coeff_leadForm]
    rw [hL0, fracCommSymbol_zero_left] at hW_nc
    exact hW_nc rfl
  let good : Finset ℕ := (Finset.range N).filter fun k =>
    fracCommSymbol l (leadForm ρ σL (fracSymbol l hl (φ (seqW k)))) (leadForm ρ σL SP) ≠ 0
  have h0_mem : 0 ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hW_nc⟩
  let j : ℕ := good.max' ⟨0, h0_mem⟩
  have hj_mem : j ∈ good := Finset.max'_mem good ⟨0, h0_mem⟩
  have hj_nc :
      fracCommSymbol l (leadForm ρ σL (fracSymbol l hl (φ (seqW j)))) (leadForm ρ σL SP) ≠ 0 :=
    (Finset.mem_filter.mp hj_mem).2
  have hnext_zero : ∀ m : ℕ, j < m →
      fracCommSymbol l (leadForm ρ σL (fracSymbol l hl (φ (seqW m)))) (leadForm ρ σL SP) = 0 := by
    intro m hm
    by_cases hmN : m < N
    · by_contra hne
      exact absurd (Finset.le_max' good m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmN, hne⟩))
        (by omega)
    · have hzero_m : seqW m = 0 := by
        have htail : ∀ d : ℕ, seqW (N + d) = 0 := by
          intro d
          induction d with
          | zero => simpa [seqW] using hN_zero
          | succ d ih =>
            change seqW (N + d) * weylX 0 - weylX 0 * seqW (N + d) = 0
            rw [ih, zero_mul, mul_zero, sub_self]
        simpa [show N + (m - N) = m by omega] using htail (m - N)
      rw [hzero_m, map_zero, map_zero]
      have hL0 : leadForm ρ σL (0 : LaurentPolyY K) = 0 := by
        apply ext_coeff; intro i j; simp [coeff_leadForm]
      rw [hL0, fracCommSymbol_zero_left]
  refine ⟨seqW j, evalWeylPQ_mem_adjoin P Q hcomm (seqW j), ?_, hj_nc, ?_, ?_⟩
  · intro h0
    rw [h0, map_zero] at hj_nc
    have hL0 : leadForm ρ σL (0 : LaurentPolyY K) = 0 := by
      apply ext_coeff; intro i j; simp [coeff_leadForm]
    rw [hL0, fracCommSymbol_zero_left] at hj_nc
    exact hj_nc rfl
  · -- `leadForm (φ (seqW (j + 1))) = fracCommSymbol l (leadForm (φ (seqW j))) (leadForm P)`:
    have hstep_op : φ (seqW (j + 1)) = φ (seqW j) * P - P * φ (seqW j) := by
      change φ (seqW j * weylX 0 - weylX 0 * seqW j) = _
      rw [map_sub, map_mul, map_mul]
      dsimp [φ]; rw [evalWeylPQ_weylX]
    obtain ⟨hsupp_le, htop_eq⟩ := fracSymbol_comm_top hl hsum (φ (seqW j)) P
    change homogPart ρ σL _ (fracSymbol l hl (φ (seqW j) * P - P * φ (seqW j))) =
      fracCommSymbol l (leadForm ρ σL (fracSymbol l hl (φ (seqW j)))) (leadForm ρ σL SP) at htop_eq
    have htop_ne : homogPart ρ σL
        (vWeight ρ σL (fracSymbol l hl (φ (seqW j))) + vWeight ρ σL SP - (l : ℤ) * (ρ + σ))
        (fracSymbol l hl (φ (seqW j) * P - P * φ (seqW j))) ≠ 0 := by
      rwa [htop_eq]
    obtain ⟨_, _, hlead_eq⟩ := vWeight_eq_of_homogPart_ne_zero hsupp_le htop_ne
    rw [htop_eq, ← hstep_op] at hlead_eq
    rw [← hlead_eq]
    exact hnext_zero (j + 1) (by omega)
  · intro i hi
    have hshift : iterOpComm P i (φ (seqW j)) = φ (seqW (j + i)) := by
      rw [hφ_seq j, ← iterOpComm_add P j i (φ W), ← hφ_seq (j + i)]
    rw [hshift]
    exact hnext_zero (j + i) (by omega)

/-- **Quantum GGV Central Theorem (`fractionalWeyl_central_theorem`)**:
directly from any Heisenberg-Weyl operator pair `P, Q : FractionalWeyl l K` (`1 ≤ l`) satisfying
`Q * P - P * Q = 1` and `0 < vWeight ρ (l * σ) (fracSymbol l hl P)` (`0 < ρ`, `0 < ρ + σ`),
produces `G₀ ∈ Algebra.adjoin K {P, Q}` (`G₀ ≠ 0`) and a nonzero `(ρ, l * σ)`-homogeneous
`F : LaurentPolyY K` of weight `l * (ρ + σ)` such that
`fracCommSymbol l (ℓ(G₀)) (ℓ(P)) * F = ℓ(G₀) * ℓ(P)`, `fracCommSymbol l F (ℓ(P)) = ℓ(P)`, and
`∃ p ∈ F.coeff.support, p.2 ≤ 1` (`jStart ∈ {0, 1}`). -/
theorem fractionalWeyl_central_theorem {K : Type*} [Field K] [CharZero K]
    {l : ℕ} (hl : 1 ≤ l) {ρ σ : ℤ} (hρ : 0 < ρ) (hsum : 0 < ρ + σ)
    {P Q : FractionalWeyl l K} (hcomm : Q * P - P * Q = 1)
    (hvP : 0 < vWeight ρ ((l : ℤ) * σ) (fracSymbol l hl P)) :
    let σL : ℤ := (l : ℤ) * σ
    ∃ G₀ ∈ Algebra.adjoin K ({P, Q} : Set (FractionalWeyl l K)),
      G₀ ≠ 0 ∧
      ∃ F : LaurentPolyY K,
        F ≠ 0 ∧
        IsWeightedHomog ρ σL ((l : ℤ) * (ρ + σ)) F ∧
        fracCommSymbol l (leadForm ρ σL (fracSymbol l hl G₀))
          (leadForm ρ σL (fracSymbol l hl P)) * F =
          leadForm ρ σL (fracSymbol l hl G₀) * leadForm ρ σL (fracSymbol l hl P) ∧
        fracCommSymbol l F (leadForm ρ σL (fracSymbol l hl P)) =
          leadForm ρ σL (fracSymbol l hl P) ∧
        (∃ p ∈ F.coeff.support, p.2 ≤ 1) := by
  let σL : ℤ := (l : ℤ) * σ
  obtain ⟨W₀, hG₀_adj, hG₀_ne, hG₀_nc, hG₀_comm2, -⟩ :=
    fractionalWeyl_joseph_commutator_lemma hl hρ hsum hcomm hvP
  let G₀ := evalWeylPQ P Q hcomm W₀
  have hSG₀_ne : fracSymbol l hl G₀ ≠ 0 := fun h0 => hG₀_ne
    (by dsimp [G₀] at h0 ⊢; rw [← fracDiffOpEval_fracSymbol l hl (evalWeylPQ P Q hcomm W₀), h0, map_zero])
  have hSP_ne : fracSymbol l hl P ≠ 0 := by
    intro h0; rw [h0] at hvP; unfold vWeight at hvP; simp at hvP
  obtain ⟨F, hF_ne, hF_hom, hDF, hFP, hstart⟩ :=
    fractional_homogeneous_joseph_lemma hl hρ hsum hvP
      (leadForm_ne_zero ρ σL hSG₀_ne) (leadForm_ne_zero ρ σL hSP_ne)
      (leadForm_isWeightedHomog ρ σL (fracSymbol l hl G₀))
      (leadForm_isWeightedHomog ρ σL (fracSymbol l hl P))
      hG₀_nc hG₀_comm2
  exact ⟨G₀, hG₀_adj, hG₀_ne, F, hF_ne, hF_hom, hDF, hFP, hstart⟩


/-! #### 4C. Total `(1, 1)`-Degree on `WeylAlgebra 1 K` and Crossing-Face Wronskian Reduction -/

/-- Normal-ordered polynomial symbol `Ψ^{(1)}(A) ∈ LaurentPolyY K` of `A : WeylAlgebra 1 K`. -/
noncomputable def weylSym1 {K : Type*} [Field K] [CharZero K] (A : WeylAlgebra 1 K) :
    LaurentPolyY K :=
  fracSymbol 1 (by decide) (weylToFractional 1 (by decide) A)

theorem weylSym1_add {K : Type*} [Field K] [CharZero K] (A B : WeylAlgebra 1 K) :
    weylSym1 (A + B) = weylSym1 A + weylSym1 B := by
  unfold weylSym1; rw [map_add, map_add]

@[simp]
theorem weylSym1_zero {K : Type*} [Field K] [CharZero K] :
    weylSym1 (0 : WeylAlgebra 1 K) = 0 := by
  unfold weylSym1; rw [map_zero, map_zero]

@[simp]
theorem weylSym1_one {K : Type*} [Field K] [CharZero K] :
    weylSym1 (1 : WeylAlgebra 1 K) = monom 0 0 1 := by
  unfold weylSym1; rw [map_one, fracSymbol_one]

theorem weylSym1_eq_zero_iff {K : Type*} [Field K] [CharZero K] (A : WeylAlgebra 1 K) :
    weylSym1 A = 0 ↔ A = 0 := by
  constructor
  · intro h0
    unfold weylSym1 at h0
    apply weylToFractional_injective 1 (by decide)
    rw [map_zero, ← fracDiffOpEval_fracSymbol 1 (by decide) (weylToFractional 1 (by decide) A),
      h0, map_zero]
  · intro h0; subst h0; exact weylSym1_zero

private theorem fracXFull_one_pow {K : Type*} [Field K] :
    ∀ k : ℕ, fracXFull (K := K) 1 ^ k = fracTMonom 1 (k : ℤ)
  | 0 => by rw [pow_zero, Int.natCast_zero, fracTMonom_zero]
  | k + 1 => by
    rw [pow_succ, fracXFull_one_pow k]
    unfold fracXFull
    rw [← fracTMonom_add]
    push_cast; rfl

theorem isPolynomialSupport_weylSym1 {K : Type*} [Field K] [CharZero K]
    (A : WeylAlgebra 1 K) :
    IsPolynomialSupport (weylSym1 A) := by
  have hpol_add : ∀ {U V : LaurentPolyY K},
      IsPolynomialSupport U → IsPolynomialSupport V → IsPolynomialSupport (U + V) := by
    intro U V hU hV p hp
    rcases Finset.mem_union.mp (Finsupp.support_add hp) with hpU | hpV
    · exact hU p hpU
    · exact hV p hpV
  rcases diffOpEval_surjective A with ⟨c, rfl⟩
  induction c using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, weylSym1_zero]
    intro p hp; simp at hp
  | add f g hf hg =>
    rw [map_add, weylSym1_add]
    exact hpol_add hf hg
  | single β P =>
    induction P using MvPolynomial.induction_on' with
    | add P₁ P₂ h₁ h₂ =>
      have hsplit : Finsupp.single β (P₁ + P₂) = Finsupp.single β P₁ + Finsupp.single β P₂ :=
        Finsupp.single_add β P₁ P₂
      rw [hsplit, map_add, weylSym1_add]
      exact hpol_add h₁ h₂
    | monomial d r =>
      have hβ : β = Finsupp.single 0 (β 0) := Finsupp.ext fun i => by fin_cases i; simp
      have hd : d = Finsupp.single 0 (d 0) := Finsupp.ext fun i => by fin_cases i; simp
      have hmonP : MvPolynomial.monomial d r = r • (MvPolynomial.X (0 : Fin 1) ^ (d 0)) := by
        conv_lhs => rw [hd]
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      have hsym :
          weylSym1 (diffOpEval (Finsupp.single β (MvPolynomial.monomial d r))) =
            monom (d 0 : ℤ) (β 0) r := by
        conv_lhs => rw [hβ]
        rw [hmonP, diffOpEval_single, map_smul, map_pow, polyToWeyl_X,
          weylDMonom_single_zero, smul_mul_assoc]
        unfold weylSym1
        rw [map_smul, map_mul, map_pow, map_pow, weylToFractional_weylX, weylToFractional_weylD,
          fracXFull_one_pow, ← fracDiffOpEval_monom, fracSymbol_fracDiffOpEval]
      rw [hsym]
      intro p hp
      have hpc := Finsupp.mem_support_iff.mp hp
      rw [coeff_monom] at hpc
      have heq : ((d 0 : ℤ), β 0) = p := by by_contra hne; simp [hne] at hpc
      rw [← heq]; dsimp; omega

/-- Standard `(1, 1)`-total degree (`max_{X^i D^j ∈ supp(A)} (i + j)`) of `A : WeylAlgebra 1 K`. -/
noncomputable def weylTotalDeg {K : Type*} [Field K] [CharZero K] (A : WeylAlgebra 1 K) : ℕ :=
  (vWeight 1 1 (weylSym1 A)).toNat

theorem mem_support_weylSym1_sum_le_weylTotalDeg {K : Type*} [Field K] [CharZero K]
    {A : WeylAlgebra 1 K} {p : ℤ × ℕ} (hp : p ∈ (weylSym1 A).coeff.support) :
    0 ≤ p.1 ∧ p.1 + (p.2 : ℤ) ≤ (weylTotalDeg A : ℤ) := by
  have hp1 : 0 ≤ p.1 := isPolynomialSupport_weylSym1 A p hp
  have hw : weight 1 1 p ≤ vWeight 1 1 (weylSym1 A) := weight_le_vWeight hp
  have hwt_eq : weight 1 1 p = p.1 + (p.2 : ℤ) := by unfold weight; ring
  have hv_nn : 0 ≤ vWeight 1 1 (weylSym1 A) := by linarith
  unfold weylTotalDeg
  rw [Int.toNat_of_nonneg hv_nn]
  exact ⟨hp1, by linarith⟩

private theorem dvd_of_pow_dvd_pow_ufd {K : Type*} [Field K] {A B : Polynomial K}
    {m : ℕ} (hm : 1 ≤ m) (hB : B ≠ 0) (hdvd : A ^ m ∣ B ^ m) :
    A ∣ B := by
  by_cases hA : A = 0
  · subst hA
    rw [zero_pow (by omega)] at hdvd
    exact absurd (zero_dvd_iff.mp hdvd) (pow_ne_zero m hB)
  · rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hA hB,
      Multiset.le_iff_count]
    have hle :=
      (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (pow_ne_zero m hA) (pow_ne_zero m hB)).mp hdvd
    rw [Multiset.le_iff_count] at hle
    intro π
    have hπ := hle π
    rw [UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_pow,
      Multiset.count_nsmul, Multiset.count_nsmul] at hπ
    exact Nat.le_of_mul_le_mul_left hπ (by omega)

private theorem poly_pow_min_support {K : Type*} [Field K] {r : Polynomial K}
    {k₁ : ℕ} (hmin : ∀ k ∈ r.support, k₁ ≤ k) :
    ∀ (e : ℕ),
      (∀ a ∈ (r ^ e).support, e * k₁ ≤ a) ∧
      (r ^ e).coeff (e * k₁) = r.coeff k₁ ^ e
  | 0 => by
    refine ⟨?_, by simp⟩
    intro a ha
    simp
  | e + 1 => by
    obtain ⟨hge_e, hcoeff_e⟩ := poly_pow_min_support hmin e
    refine ⟨?_, ?_⟩
    · intro a ha
      rw [pow_succ] at ha
      have hne : (r ^ e * r).coeff a ≠ 0 := Polynomial.mem_support_iff.mp ha
      rw [Polynomial.coeff_mul] at hne
      obtain ⟨uv, huv_anti, huv_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hu : e * k₁ ≤ uv.1 :=
        hge_e uv.1 (Polynomial.mem_support_iff.mpr (left_ne_zero_of_mul huv_ne))
      have hv : k₁ ≤ uv.2 :=
        hmin uv.2 (Polynomial.mem_support_iff.mpr (right_ne_zero_of_mul huv_ne))
      have hsum : uv.1 + uv.2 = a := Finset.mem_antidiagonal.mp huv_anti
      nlinarith
    · rw [pow_succ, Polynomial.coeff_mul]
      have hmem : (e * k₁, k₁) ∈ Finset.antidiagonal ((e + 1) * k₁) := by
        rw [Finset.mem_antidiagonal]; ring
      rw [Finset.sum_eq_single (e * k₁, k₁)]
      · dsimp; rw [hcoeff_e, pow_succ]
      · intro uv huv hne_uv
        have hsum : uv.1 + uv.2 = (e + 1) * k₁ := Finset.mem_antidiagonal.mp huv
        by_cases hu0 : (r ^ e).coeff uv.1 = 0
        · rw [hu0, zero_mul]
        · by_cases hv0 : r.coeff uv.2 = 0
          · rw [hv0, mul_zero]
          · have hu : e * k₁ ≤ uv.1 := hge_e uv.1 (Polynomial.mem_support_iff.mpr hu0)
            have hv : k₁ ≤ uv.2 := hmin uv.2 (Polynomial.mem_support_iff.mpr hv0)
            exfalso; apply hne_uv
            exact Prod.ext (by nlinarith) (by nlinarith)
      · intro hn; exact absurd hmem hn

private theorem poly_pow_first_bad_coeff {K : Type*} [Field K]
    {r : Polynomial K} {ρ σ wR : ℤ} {k₁ k₀ : ℕ}
    (hmin : ∀ k ∈ r.support, k₁ ≤ k)
    (hlt : k₁ < k₀)
    (hk₁_dvd : ρ ∣ (wR - σ * (k₁ : ℤ)))
    (hbelow_dvd : ∀ k ∈ r.support, k < k₀ → ρ ∣ (wR - σ * (k : ℤ)))
    (hk₀_ndvd : ¬ (ρ ∣ (wR - σ * (k₀ : ℤ)))) :
    ∀ (e : ℕ), 1 ≤ e →
      (∀ a ∈ (r ^ e).support, a < (e - 1) * k₁ + k₀ →
        ρ ∣ ((e : ℤ) * wR - σ * (a : ℤ))) ∧
      (r ^ e).coeff ((e - 1) * k₁ + k₀) = (e : K) * r.coeff k₁ ^ (e - 1) * r.coeff k₀
  | 0, he => absurd he (by omega)
  | 1, _ => by
    simp only [pow_one, Nat.sub_self, zero_mul, zero_add, one_mul, Nat.cast_one, pow_zero]
    exact ⟨hbelow_dvd, trivial⟩
  | e + 2, _ => by
    obtain ⟨hdvd_prev, hcoeff_prev⟩ :=
      poly_pow_first_bad_coeff hmin hlt hk₁_dvd hbelow_dvd hk₀_ndvd (e + 1) (by omega)
    obtain ⟨hge_prev, hmin_prev⟩ := poly_pow_min_support hmin (e + 1)
    have he2 : e + 2 - 1 = e + 1 := by omega
    simp only [Nat.add_sub_cancel, he2] at hdvd_prev hcoeff_prev ⊢
    refine ⟨?_, ?_⟩
    · intro a ha ha_lt
      have hne : (r ^ (e + 1) * r).coeff a ≠ 0 := by
        rw [← pow_succ]; exact Polynomial.mem_support_iff.mp ha
      rw [Polynomial.coeff_mul] at hne
      obtain ⟨uv, huv_anti, huv_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hsum : uv.1 + uv.2 = a := Finset.mem_antidiagonal.mp huv_anti
      have hu_supp : uv.1 ∈ (r ^ (e + 1)).support :=
        Polynomial.mem_support_iff.mpr (left_ne_zero_of_mul huv_ne)
      have hv_supp : uv.2 ∈ r.support :=
        Polynomial.mem_support_iff.mpr (right_ne_zero_of_mul huv_ne)
      have hu_ge : (e + 1) * k₁ ≤ uv.1 := hge_prev uv.1 hu_supp
      have hv_ge : k₁ ≤ uv.2 := hmin uv.2 hv_supp
      have hu_lt : uv.1 < e * k₁ + k₀ := by nlinarith
      have hv_lt : uv.2 < k₀ := by nlinarith
      have hd1 := hdvd_prev uv.1 hu_supp hu_lt
      have hd2 := hbelow_dvd uv.2 hv_supp hv_lt
      have hd_add := dvd_add hd1 hd2
      have hrew : ((e + 1 : ℕ) : ℤ) * wR - σ * (uv.1 : ℤ) + (wR - σ * (uv.2 : ℤ)) =
          ((e + 2 : ℕ) : ℤ) * wR - σ * (a : ℤ) := by
        have hsumZ : (uv.1 : ℤ) + (uv.2 : ℤ) = (a : ℤ) := by exact_mod_cast hsum
        push_cast; linear_combination -σ * hsumZ
      rwa [hrew] at hd_add
    · rw [show e + 2 = (e + 1) + 1 from rfl, pow_succ r (e + 1), Polynomial.coeff_mul]
      let p₁ : ℕ × ℕ := (e * k₁ + k₀, k₁)
      let p₂ : ℕ × ℕ := ((e + 1) * k₁, k₀)
      have hp₁_ne_p₂ : p₁ ≠ p₂ := by
        intro heq; have h2 : k₁ = k₀ := (Prod.mk.inj heq).2; omega
      have hsub : ({p₁, p₂} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal ((e + 1) * k₁ + k₀) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_antidiagonal]
        rcases hx with rfl | rfl
        · dsimp [p₁]; ring
        · dsimp [p₂]
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hp₁_ne_p₂]
        dsimp [p₁, p₂]
        rw [hcoeff_prev, hmin_prev]
        push_cast; ring
      · intro uv huv hnot_pair
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot_pair
        have hsum : uv.1 + uv.2 = (e + 1) * k₁ + k₀ := Finset.mem_antidiagonal.mp huv
        by_cases hu0 : (r ^ (e + 1)).coeff uv.1 = 0
        · rw [hu0, zero_mul]
        · by_cases hv0 : r.coeff uv.2 = 0
          · rw [hv0, mul_zero]
          · exfalso
            have hu_supp : uv.1 ∈ (r ^ (e + 1)).support := Polynomial.mem_support_iff.mpr hu0
            have hv_supp : uv.2 ∈ r.support := Polynomial.mem_support_iff.mpr hv0
            have hu_ge : (e + 1) * k₁ ≤ uv.1 := hge_prev uv.1 hu_supp
            have hv_ge : k₁ ≤ uv.2 := hmin uv.2 hv_supp
            have hp1_def : p₁ = (e * k₁ + k₀, k₁) := rfl
            have hp2_def : p₂ = ((e + 1) * k₁, k₀) := rfl
            rw [hp1_def, hp2_def] at hnot_pair
            have hsum_exp : uv.1 + uv.2 = e * k₁ + k₁ + k₀ := by rw [Nat.add_mul, one_mul] at hsum; omega
            have hu_gt : (e + 1) * k₁ < uv.1 := by
              by_contra hle
              have heq1 : uv.1 = (e + 1) * k₁ := by omega
              exact hnot_pair.2 (Prod.ext heq1 (by omega))
            have hv_gt : k₁ < uv.2 := by
              by_contra hle
              have heq2 : uv.2 = k₁ := by omega
              exact hnot_pair.1 (Prod.ext (by omega) heq2)
            have hu_lt : uv.1 < e * k₁ + k₀ := by omega
            have hv_lt : uv.2 < k₀ := by omega
            have hd1 := hdvd_prev uv.1 hu_supp hu_lt
            have hd2 := hbelow_dvd uv.2 hv_supp hv_lt
            have hd_sum := dvd_add hd1 hd2
            have hd_k1 : ρ ∣ (((e + 1 : ℕ) : ℤ) * (wR - σ * (k₁ : ℤ))) :=
              dvd_mul_of_dvd_right hk₁_dvd _
            have hd_sub := dvd_sub hd_sum hd_k1
            have hrew :
                (((e + 1 : ℕ) : ℤ) * wR - σ * (uv.1 : ℤ) + (wR - σ * (uv.2 : ℤ))) -
                  ((e + 1 : ℕ) : ℤ) * (wR - σ * (k₁ : ℤ)) =
                wR - σ * (k₀ : ℤ) := by
              have hsumZ : (uv.1 : ℤ) + (uv.2 : ℤ) = ((e + 1 : ℕ) : ℤ) * (k₁ : ℤ) + (k₀ : ℤ) := by
                exact_mod_cast hsum
              push_cast at hsumZ ⊢; linear_combination -σ * hsumZ
            rw [hrew] at hd_sub
            exact hk₀_ndvd hd_sub

private theorem proportional_power_factorization_of_comm_leadForm
    {K : Type*} [Field K] [CharZero K]
    {ρ σ dP dQ : ℤ} {m n : ℕ}
    (hρ : 0 < ρ) (hσ : σ < 0)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hcop : Nat.Coprime m n)
    (hdP : 0 < dP) (hprop : (n : ℤ) * dP = (m : ℤ) * dQ)
    {LP LQ : LaurentPolyY K} (hLP0 : LP ≠ 0) (hLQ0 : LQ ≠ 0)
    (hLP : IsWeightedHomog ρ σ dP LP) (hLQ : IsWeightedHomog ρ σ dQ LQ)
    (hbr : laurentBracket LQ LP = 0) :
    ∃ (R : LaurentPolyY K) (wR : ℤ) (cP cQ : K),
      R ≠ 0 ∧ IsPolynomialSupport R ∧ 0 < wR ∧ IsWeightedHomog ρ σ wR R ∧
      dP = (m : ℤ) * wR ∧ dQ = (n : ℤ) * wR ∧
      cP ≠ 0 ∧ cQ ≠ 0 ∧ LP = C cP * R ^ m ∧ LQ = C cQ * R ^ n := by
  have hρ_ne : ρ ≠ 0 := by omega
  have hbez := Int.gcd_eq_gcd_ab (m : ℤ) (n : ℤ)
  have hgcd_mn : Int.gcd (m : ℤ) (n : ℤ) = 1 := by simpa using hcop
  rw [hgcd_mn, Nat.cast_one] at hbez
  let aZ := Int.gcdA (m : ℤ) (n : ℤ)
  let bZ := Int.gcdB (m : ℤ) (n : ℤ)
  let kShift : ℤ := |aZ| + |bZ| + 1
  let uZ : ℤ := aZ + kShift * (n : ℤ)
  let vZ : ℤ := kShift * (m : ℤ) - bZ
  have hmZ : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hnZ : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hk_pos : 0 ≤ |aZ| + |bZ| + 1 := by
    have := abs_nonneg aZ; have := abs_nonneg bZ; linarith
  have huZ_pos : 1 ≤ uZ := by
    have h1 : -|aZ| ≤ aZ := neg_abs_le aZ
    have h2 : kShift * 2 ≤ kShift * (n : ℤ) := mul_le_mul_of_nonneg_left hnZ hk_pos
    have h3 : 0 ≤ |bZ| := abs_nonneg bZ
    have h4 : kShift * 2 = 2 * |aZ| + 2 * |bZ| + 2 := by dsimp [kShift]; ring
    change 1 ≤ aZ + kShift * (n : ℤ); linarith
  have hvZ_pos : 1 ≤ vZ := by
    have h1 : bZ ≤ |bZ| := le_abs_self bZ
    have h2 : kShift * 2 ≤ kShift * (m : ℤ) := mul_le_mul_of_nonneg_left hmZ hk_pos
    have h3 : 0 ≤ |aZ| := abs_nonneg aZ
    have h4 : kShift * 2 = 2 * |aZ| + 2 * |bZ| + 2 := by dsimp [kShift]; ring
    change 1 ≤ kShift * (m : ℤ) - bZ; linarith
  have huv_bez : (m : ℤ) * uZ - (n : ℤ) * vZ = 1 := by
    dsimp [uZ, vZ, aZ, bZ]; linear_combination -hbez
  let uBez : ℕ := uZ.toNat
  let vBez : ℕ := vZ.toNat
  have huBezZ : (uBez : ℤ) = uZ := Int.toNat_of_nonneg (by omega)
  have hvBezZ : (vBez : ℤ) = vZ := Int.toNat_of_nonneg (by omega)
  have huv_nat : uBez * m = vBez * n + 1 := by
    have hZ : (uBez : ℤ) * (m : ℤ) = (vBez : ℤ) * (n : ℤ) + 1 := by
      rw [huBezZ, hvBezZ]; linarith
    exact_mod_cast hZ
  let wR : ℤ := uZ * dP - vZ * dQ
  have hdP_eq : dP = (m : ℤ) * wR := by
    dsimp [wR]; linear_combination -dP * huv_bez - vZ * hprop
  have hdQ_eq : dQ = (n : ℤ) * wR := by
    apply mul_left_cancel₀ (show (m : ℤ) ≠ 0 by omega)
    dsimp [wR]; linear_combination -(m : ℤ) * dQ * huv_bez - (m : ℤ) * uZ * hprop
  have hwR_pos : 0 < wR := by nlinarith
  let p : Polynomial K := dehomX LP
  let q : Polynomial K := dehomX LQ
  have hp_ne : p ≠ 0 := fun h0 => hLP0
    (dehomX_injective_of_isWeightedHomog hρ_ne hLP (isWeightedHomog_zero ρ σ dP)
      (by simpa [p] using h0))
  have hq_ne : q ≠ 0 := fun h0 => hLQ0
    (dehomX_injective_of_isWeightedHomog hρ_ne hLQ (isWeightedHomog_zero ρ σ dQ)
      (by simpa [q] using h0))
  have hdehom_br := dehomX_laurentBracket_of_isWeightedHomog hLQ hLP
  rw [hbr, map_zero, mul_zero, hdP_eq, hdQ_eq] at hdehom_br
  have hwRK_ne : Polynomial.C (wR : K) ≠ (0 : Polynomial K) :=
    Polynomial.C_ne_zero.mpr (Int.cast_ne_zero.mpr (by omega))
  have hqp_deriv :
      Polynomial.C (n : K) * q * p.derivative = Polynomial.C (m : K) * q.derivative * p := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ hwRK_ne
    rw [mul_zero]
    dsimp [p, q]
    have hCn : Polynomial.C (((n : ℤ) * wR : ℤ) : K) =
        Polynomial.C (wR : K) * Polynomial.C (n : K) := by
      rw [← Polynomial.C_mul]; congr 1; push_cast; ring
    have hCm : Polynomial.C (((m : ℤ) * wR : ℤ) : K) =
        Polynomial.C (wR : K) * Polynomial.C (m : K) := by
      rw [← Polynomial.C_mul]; congr 1; push_cast; ring
    rw [hCn, hCm] at hdehom_br
    linear_combination -hdehom_br
  have hpow_wron : (p ^ n).derivative * (q ^ m) = (p ^ n) * (q ^ m).derivative := by
    rcases Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega) with ⟨m', rfl⟩
    rcases Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega) with ⟨n', rfl⟩
    rw [Polynomial.derivative_pow, Polynomial.derivative_pow]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hqp_deriv ⊢
    have h1 : p ^ (n' + 1) = p ^ n' * p := pow_succ p n'
    have h2 : q ^ (m' + 1) = q ^ m' * q := pow_succ q m'
    rw [h1, h2]
    linear_combination (p ^ n' * q ^ m') * hqp_deriv
  obtain ⟨μ, hμ_eq⟩ := eq_C_mul_of_derivative_wronskian (pow_ne_zero m hq_ne) hpow_wron
  have hμ_ne : μ ≠ 0 := fun h0 => by
    rw [h0, Polynomial.C_0, zero_mul] at hμ_eq
    exact pow_ne_zero n hp_ne hμ_eq
  have hpow_rel : (p ^ uBez) ^ m = (q ^ vBez) ^ m * (Polynomial.C (μ ^ vBez) * p) := by
    have h1 : (p ^ uBez) ^ m = p ^ (vBez * n) * p := by
      rw [← pow_mul, huv_nat, pow_succ]
    have h2 : p ^ (vBez * n) = (p ^ n) ^ vBez := by rw [← pow_mul, mul_comm]
    have h3 : (Polynomial.C μ * q ^ m) ^ vBez = Polynomial.C (μ ^ vBez) * (q ^ vBez) ^ m := by
      rw [mul_pow, ← Polynomial.C_pow, ← pow_mul, ← pow_mul, mul_comm m vBez]
    rw [h1, h2, hμ_eq, h3]; ring
  have hdvd_qp : q ^ vBez ∣ p ^ uBez :=
    dvd_of_pow_dvd_pow_ufd (by omega) (pow_ne_zero uBez hp_ne) ⟨_, hpow_rel⟩
  rcases hdvd_qp with ⟨r, hr_eq⟩
  have hr_ne : r ≠ 0 := right_ne_zero_of_mul (hr_eq ▸ pow_ne_zero uBez hp_ne)
  have hrm_eq : r ^ m = Polynomial.C (μ ^ vBez) * p := by
    apply mul_left_cancel₀ (pow_ne_zero m (pow_ne_zero vBez hq_ne))
    calc (q ^ vBez) ^ m * r ^ m = (q ^ vBez * r) ^ m := (mul_pow _ _ _).symm
      _ = (p ^ uBez) ^ m := by rw [← hr_eq]
      _ = (q ^ vBez) ^ m * (Polynomial.C (μ ^ vBez) * p) := hpow_rel
  let cP : K := (μ ^ vBez)⁻¹
  have hcP_ne : cP ≠ 0 := inv_ne_zero (pow_ne_zero vBez hμ_ne)
  have hp_fac : p = Polynomial.C cP * r ^ m := by
    dsimp [cP]
    rw [hrm_eq, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ (pow_ne_zero vBez hμ_ne),
      Polynomial.C_1, one_mul]
  -- Deduce `q = C cQ * r ^ n` via `normalizedFactors`:
  have hqm_eq : Polynomial.C (cP ^ n * μ⁻¹) * (r ^ n) ^ m = q ^ m := by
    apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hμ_ne)
    rw [← hμ_eq, hp_fac, mul_pow, ← Polynomial.C_pow, ← pow_mul, ← pow_mul, mul_comm m n]
    rw [← mul_assoc, ← Polynomial.C_mul]
    have hmul_c : μ * (cP ^ n * μ⁻¹) = cP ^ n := by
      rw [mul_comm μ, mul_assoc, inv_mul_cancel₀ hμ_ne, mul_one]
    rw [hmul_c]
  have hcPm_ne : cP ^ n * μ⁻¹ ≠ 0 := mul_ne_zero (pow_ne_zero n hcP_ne) (inv_ne_zero hμ_ne)
  have hdvd_rq : (r ^ n) ^ m ∣ q ^ m :=
    ⟨Polynomial.C (cP ^ n * μ⁻¹), by rw [mul_comm, hqm_eq]⟩
  have hdvd_qr : q ^ m ∣ (r ^ n) ^ m :=
    ⟨Polynomial.C ((cP ^ n * μ⁻¹)⁻¹), by
      calc (r ^ n) ^ m
          = (Polynomial.C (cP ^ n * μ⁻¹) * Polynomial.C (cP ^ n * μ⁻¹)⁻¹) * (r ^ n) ^ m := by
            rw [← Polynomial.C_mul, mul_inv_cancel₀ hcPm_ne, Polynomial.C_1, one_mul]
        _ = (Polynomial.C (cP ^ n * μ⁻¹) * (r ^ n) ^ m) * Polynomial.C (cP ^ n * μ⁻¹)⁻¹ := by ring
        _ = q ^ m * Polynomial.C (cP ^ n * μ⁻¹)⁻¹ := by rw [hqm_eq]⟩
  have hnf_eq :
      UniqueFactorizationMonoid.normalizedFactors (r ^ n) =
        UniqueFactorizationMonoid.normalizedFactors q := by
    have h1 : UniqueFactorizationMonoid.normalizedFactors ((r ^ n) ^ m) =
        UniqueFactorizationMonoid.normalizedFactors (q ^ m) :=
      le_antisymm
        ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          (pow_ne_zero m (pow_ne_zero n hr_ne)) (pow_ne_zero m hq_ne)).mp hdvd_rq)
        ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          (pow_ne_zero m hq_ne) (pow_ne_zero m (pow_ne_zero n hr_ne))).mp hdvd_qr)
    rw [UniqueFactorizationMonoid.normalizedFactors_pow (x := r ^ n) m,
      UniqueFactorizationMonoid.normalizedFactors_pow (x := q) m] at h1
    ext π
    have h2 := congrArg (Multiset.count π) h1
    rw [Multiset.count_nsmul, Multiset.count_nsmul] at h2
    exact Nat.eq_of_mul_eq_mul_left (show 0 < m by omega) h2
  have hassoc_q : Associated (r ^ n) q :=
    (UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors
      (pow_ne_zero n hr_ne) hq_ne).mpr hnf_eq
  rcases hassoc_q with ⟨uUnit, huUnit⟩
  have huUnit_ne : (uUnit : Polynomial K) ≠ 0 := uUnit.ne_zero
  have huUnit_deg : (uUnit : Polynomial K).natDegree = 0 := by
    have hmul1 : (uUnit : Polynomial K) * (↑uUnit⁻¹ : Polynomial K) = 1 := Units.mul_inv uUnit
    have hdeg1 := congrArg Polynomial.natDegree hmul1
    rw [Polynomial.natDegree_mul huUnit_ne (uUnit⁻¹).ne_zero, Polynomial.natDegree_one] at hdeg1
    omega
  let cQ : K := (uUnit : Polynomial K).coeff 0
  have huUnit_C : (uUnit : Polynomial K) = Polynomial.C cQ :=
    Polynomial.eq_C_of_natDegree_eq_zero huUnit_deg
  have hcQ_ne : cQ ≠ 0 := fun h0 => huUnit_ne (by rw [huUnit_C, h0, Polynomial.C_0])
  have hq_fac : q = Polynomial.C cQ * r ^ n := by
    rw [← huUnit, huUnit_C, mul_comm]
  -- Lift `r` to `(ρ, σ)`-homogeneous `R ∈ LaurentPolyY K` of weight `wR`:
  have hsupp_div : ∀ {H : LaurentPolyY K} {d : ℤ}, IsWeightedHomog ρ σ d H →
      ∀ k ∈ (dehomX H).support, ρ ∣ (d - σ * (k : ℤ)) := by
    intro H d hH k hk
    have hkne : (dehomX H).coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk
    by_contra hndvd
    apply hkne
    refine coeff_dehomX_eq_zero_of_no_point hH k fun i hwi => ?_
    exfalso; exact hndvd ⟨i, by unfold weight at hwi; linarith⟩
  have hr_supp_ne : r.support.Nonempty := Polynomial.support_nonempty.mpr hr_ne
  let k₁ : ℕ := r.support.min' hr_supp_ne
  have hk₁_mem : k₁ ∈ r.support := Finset.min'_mem r.support hr_supp_ne
  have hk₁_min : ∀ k ∈ r.support, k₁ ≤ k := fun k hk => Finset.min'_le r.support k hk
  have hk₁_dvd : ρ ∣ (wR - σ * (k₁ : ℤ)) := by
    have hpm : m * k₁ ∈ p.support := by
      rw [Polynomial.mem_support_iff, hp_fac, Polynomial.coeff_C_mul,
        (poly_pow_min_support hk₁_min m).2]
      exact mul_ne_zero hcP_ne (pow_ne_zero m (Polynomial.mem_support_iff.mp hk₁_mem))
    have hqn : n * k₁ ∈ q.support := by
      rw [Polynomial.mem_support_iff, hq_fac, Polynomial.coeff_C_mul,
        (poly_pow_min_support hk₁_min n).2]
      exact mul_ne_zero hcQ_ne (pow_ne_zero n (Polynomial.mem_support_iff.mp hk₁_mem))
    have hdm := hsupp_div (hdP_eq ▸ hLP) (m * k₁) hpm
    have hdn := hsupp_div (hdQ_eq ▸ hLQ) (n * k₁) hqn
    rcases hdm with ⟨xm, hxm⟩
    rcases hdn with ⟨xn, hxn⟩
    refine ⟨uZ * xm - vZ * xn, ?_⟩
    have hcast_m : ((m * k₁ : ℕ) : ℤ) = (m : ℤ) * (k₁ : ℤ) := Nat.cast_mul m k₁
    have hcast_n : ((n * k₁ : ℕ) : ℤ) = (n : ℤ) * (k₁ : ℤ) := Nat.cast_mul n k₁
    rw [hcast_m] at hxm; rw [hcast_n] at hxn
    linear_combination -(wR - σ * (k₁ : ℤ)) * huv_bez + uZ * hxm - vZ * hxn
  have hr_div : ∀ k ∈ r.support, ρ ∣ (wR - σ * (k : ℤ)) := by
    by_contra hbad
    push Not at hbad
    let badSet : Finset ℕ := r.support.filter fun k => ¬ (ρ ∣ (wR - σ * (k : ℤ)))
    have hbad_ne : badSet.Nonempty := by
      rcases hbad with ⟨k, hk, hnd⟩
      exact ⟨k, Finset.mem_filter.mpr ⟨hk, hnd⟩⟩
    let k₀ : ℕ := badSet.min' hbad_ne
    have hk₀_bad : k₀ ∈ badSet := Finset.min'_mem badSet hbad_ne
    have hk₀_supp : k₀ ∈ r.support := (Finset.mem_filter.mp hk₀_bad).1
    have hk₀_ndvd : ¬ (ρ ∣ (wR - σ * (k₀ : ℤ))) := (Finset.mem_filter.mp hk₀_bad).2
    have hk₁_lt_k₀ : k₁ < k₀ := by
      have hle := hk₁_min k₀ hk₀_supp
      have hne : k₁ ≠ k₀ := fun heq => hk₀_ndvd (heq ▸ hk₁_dvd)
      omega
    have hbelow : ∀ k ∈ r.support, k < k₀ → ρ ∣ (wR - σ * (k : ℤ)) := by
      intro k hk hlt
      by_contra hnd
      exact not_le_of_gt hlt (Finset.min'_le badSet k (Finset.mem_filter.mpr ⟨hk, hnd⟩))
    have hc_bad :=
      (poly_pow_first_bad_coeff hk₁_min hk₁_lt_k₀ hk₁_dvd hbelow hk₀_ndvd m (by omega)).2
    have hmem_p : (m - 1) * k₁ + k₀ ∈ p.support := by
      rw [Polynomial.mem_support_iff, hp_fac, Polynomial.coeff_C_mul, hc_bad]
      have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact mul_ne_zero hcP_ne
        (mul_ne_zero (mul_ne_zero hmK (pow_ne_zero _ (Polynomial.mem_support_iff.mp hk₁_mem)))
          (Polynomial.mem_support_iff.mp hk₀_supp))
    have hd_p := hsupp_div (hdP_eq ▸ hLP) ((m - 1) * k₁ + k₀) hmem_p
    have hd_sub := dvd_sub hd_p (dvd_mul_of_dvd_right hk₁_dvd ((m - 1 : ℕ) : ℤ))
    have hrew :
        ((m : ℤ) * wR - σ * (((m - 1) * k₁ + k₀ : ℕ) : ℤ)) -
          ((m - 1 : ℕ) : ℤ) * (wR - σ * (k₁ : ℤ)) =
        wR - σ * (k₀ : ℤ) := by
      have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
      push_cast; rw [hm1]; ring
    rw [hrew] at hd_sub
    exact hk₀_ndvd hd_sub
  let R : LaurentPolyY K :=
    ∑ k ∈ r.support, monom ((wR - σ * (k : ℤ)) / ρ) k (r.coeff k)
  have hR_hom : IsWeightedHomog ρ σ wR R := by
    intro pt hpt
    have hpc := Finsupp.mem_support_iff.mp hpt
    dsimp [R] at hpc
    rw [coeff_sum] at hpc
    obtain ⟨k, hk, hkne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpc
    rw [coeff_monom] at hkne
    have heq : (((wR - σ * (k : ℤ)) / ρ), k) = pt := by by_contra hne; simp [hne] at hkne
    rw [← heq]; unfold weight; dsimp
    have hmul := Int.mul_ediv_cancel' (hr_div k hk)
    linarith
  have hdehom_R : dehomX R = r := by
    dsimp [R]; rw [map_sum]
    conv_rhs => rw [r.as_sum_support]
    refine Finset.sum_congr rfl fun k _ => dehomX_monom _ _ _
  have hR_ne : R ≠ 0 := fun h0 => hr_ne (by rw [← hdehom_R, h0, map_zero])
  have hR_poly : IsPolynomialSupport R := by
    intro pt hpt
    have hw := hR_hom pt hpt
    unfold weight at hw
    have hj_nn : 0 ≤ (pt.2 : ℤ) := Int.natCast_nonneg pt.2
    have hσj_le : σ * (pt.2 : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) hj_nn
    have hρi_pos : 0 < ρ * pt.1 := by linarith
    nlinarith
  have hpow_hom : ∀ e : ℕ, IsWeightedHomog ρ σ ((e : ℤ) * wR) (R ^ e) := by
    intro e
    induction e with
    | zero =>
      simp only [pow_zero, Int.natCast_zero, zero_mul]
      intro pt hpt
      rw [one_eq_monom] at hpt
      have hpc := Finsupp.mem_support_iff.mp hpt
      rw [coeff_monom] at hpc
      have heq : ((0 : ℤ), (0 : ℕ)) = pt := by by_contra hne; simp [hne] at hpc
      rw [← heq]; unfold weight; simp
    | succ e ih =>
      rw [pow_succ]
      have hm_hom := isWeightedHomog_mul ih hR_hom
      have hcast : (e : ℤ) * wR + wR = ((e + 1 : ℕ) : ℤ) * wR := by push_cast; ring
      rwa [hcast] at hm_hom
  have hLP_eq : LP = C cP * R ^ m := by
    apply dehomX_injective_of_isWeightedHomog hρ_ne hLP
      (hdP_eq ▸ isWeightedHomog_C_mul cP (hpow_hom m))
    rw [map_mul, dehomX_C, map_pow, hdehom_R]
    exact hp_fac
  have hLQ_eq : LQ = C cQ * R ^ n := by
    apply dehomX_injective_of_isWeightedHomog hρ_ne hLQ
      (hdQ_eq ▸ isWeightedHomog_C_mul cQ (hpow_hom n))
    rw [map_mul, dehomX_C, map_pow, hdehom_R]
    exact hq_fac
  exact ⟨R, wR, cP, cQ, hR_ne, hR_poly, hwR_pos, hR_hom, hdP_eq, hdQ_eq,
    hcP_ne, hcQ_ne, hLP_eq, hLQ_eq⟩

private theorem laurentBracket_pow_right_nat {K : Type*} [CommRing K]
    (F R : LaurentPolyY K) :
    ∀ e : ℕ, laurentBracket F (R ^ (e + 1)) =
      C ((e + 1 : ℕ) : K) * R ^ e * laurentBracket F R
  | 0 => by simp
  | e + 1 => by
    have hsplit : R ^ (e + 1 + 1) = R ^ (e + 1) * R := pow_succ R (e + 1)
    rw [hsplit, laurentBracket_mul_right, laurentBracket_pow_right_nat F R e]
    have hC : C ((e + 1 + 1 : ℕ) : K) = C ((e + 1 : ℕ) : K) + 1 := by
      rw [C_eq_monom, C_eq_monom, one_eq_monom]; apply ext_coeff; intro i j
      rw [coeff_add, coeff_monom, coeff_monom, coeff_monom]; split_ifs <;> push_cast <;> ring
    rw [hC, pow_succ R e]
    ring

private theorem poly_comp_X_pow_eq {K : Type*} [CommRing K]
    {p : Polynomial K} {s₀ b γ : ℕ} (hb : 1 ≤ b)
    (hsupp : ∀ k ∈ p.support, s₀ ≤ k ∧ k ≤ s₀ + γ * b ∧ b ∣ (k - s₀)) :
    let g : Polynomial K :=
      ∑ i ∈ Finset.range (γ + 1), Polynomial.monomial i (p.coeff (s₀ + i * b))
    p = Polynomial.X ^ s₀ * g.comp (Polynomial.X ^ b) := by
  intro g
  have hg_coeff : ∀ i : ℕ, g.coeff i = if i ≤ γ then p.coeff (s₀ + i * b) else 0 := by
    intro i
    dsimp [g]
    rw [Polynomial.finsetSum_coeff]
    by_cases hi : i ≤ γ
    · rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ hji; simp [Polynomial.coeff_monomial, hji]
      · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
    · simp only [hi, ↓reduceIte]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hji : j ≠ i := by have := Finset.mem_range.mp hj; omega
      simp [Polynomial.coeff_monomial, hji]
  have hcomp_eq : g.comp (Polynomial.X ^ b) =
      ∑ i ∈ Finset.range (γ + 1), Polynomial.monomial (i * b) (p.coeff (s₀ + i * b)) := by
    dsimp [g]
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.monomial_comp, ← Polynomial.C_mul_X_pow_eq_monomial,
      ← pow_mul, mul_comm b i]
  ext k
  rw [hcomp_eq, Polynomial.coeff_X_pow_mul', Polynomial.finsetSum_coeff]
  split_ifs with hks
  · by_cases hdvd : b ∣ (k - s₀)
    · rcases hdvd with ⟨i, hi_eq⟩
      have hi_mul : i * b = k - s₀ := by rw [mul_comm]; exact hi_eq.symm
      by_cases hi_le : i ≤ γ
      · rw [Finset.sum_eq_single i]
        · simp only [Polynomial.coeff_monomial, hi_mul, ↓reduceIte]
          congr 1; omega
        · intro j _ hji
          have hne_jb : j * b ≠ k - s₀ := by
            intro heq; apply hji
            exact Nat.eq_of_mul_eq_mul_right hb (heq.trans hi_mul.symm)
          simp [Polynomial.coeff_monomial, hne_jb]
        · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
      · rw [Finset.sum_eq_zero]
        · by_contra hne
          have ⟨_, hk_hi, _⟩ := hsupp k (Polynomial.mem_support_iff.mpr hne)
          have h1 : i * b ≤ γ * b := by omega
          have : i ≤ γ := Nat.le_of_mul_le_mul_right h1 hb
          omega
        · intro j hj
          have hj_le : j ≤ γ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hne_jb : j * b ≠ k - s₀ := by
            intro heq
            have : j = i := Nat.eq_of_mul_eq_mul_right hb (heq.trans hi_mul.symm)
            omega
          simp [Polynomial.coeff_monomial, hne_jb]
    · rw [Finset.sum_eq_zero]
      · by_contra hne
        exact hdvd (hsupp k (Polynomial.mem_support_iff.mpr hne)).2.2
      · intro j _
        have hne_jb : j * b ≠ k - s₀ := fun heq => hdvd ⟨j, by rw [← heq, mul_comm]⟩
        simp [Polynomial.coeff_monomial, hne_jb]
  · by_contra hne
    exact hks (hsupp k (Polynomial.mem_support_iff.mpr hne)).1

private theorem comp_X_pow_injective {K : Type*} [CommRing K] {b : ℕ} (hb : 1 ≤ b) :
    Function.Injective (fun P : Polynomial K => P.comp (Polynomial.X ^ b)) := by
  have hcoeff : ∀ (P : Polynomial K) (i : ℕ),
      (P.comp (Polynomial.X ^ b)).coeff (i * b) = P.coeff i := by
    intro P i
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ h₁ h₂ =>
      rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, h₁, h₂]
    | monomial n a =>
      rw [Polynomial.monomial_comp, ← pow_mul, mul_comm b n,
        Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
      by_cases hni : n = i
      · subst hni; simp
      · have hmul_ne : n * b ≠ i * b := fun heq => hni (Nat.eq_of_mul_eq_mul_right hb heq)
        simp [hni, hmul_ne]
  intro P Q hPQ
  change P.comp (Polynomial.X ^ b) = Q.comp (Polynomial.X ^ b) at hPQ
  ext i
  rw [← hcoeff P i, ← hcoeff Q i, hPQ]

private theorem homog_coeff_dehomX {K : Type*} [Field K]
    {ρ σ dH : ℤ} (hρ : 0 < ρ) {H : LaurentPolyY K} (hH : IsWeightedHomog ρ σ dH H)
    {pt : ℤ × ℕ} (hpt : pt ∈ H.coeff.support) :
    (dehomX H).coeff pt.2 = H.coeff pt := by
  conv_lhs => rw [LaurentPolyY.eq_sum_support H, map_sum]
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single pt]
  · rw [dehomX_monom, Polynomial.coeff_monomial]; simp
  · intro q hq hq_ne
    rw [dehomX_monom, Polynomial.coeff_monomial]
    have hq2_ne : q.2 ≠ pt.2 := by
      intro heq2
      have hw1 := hH q hq
      have hw2 := hH pt hpt
      unfold weight at hw1 hw2
      rw [heq2] at hw1
      have h1 : q.1 = pt.1 := mul_left_cancel₀ (show ρ ≠ 0 by omega) (by linarith)
      exact hq_ne (Prod.ext h1 heq2)
    simp [hq2_ne]
  · intro hn; exact absurd hpt hn

private theorem homog_exists_of_mem_dehomX_support {K : Type*} [Field K]
    {H : LaurentPolyY K} {k : ℕ} (hk : k ∈ (dehomX H).support) :
    ∃ pt ∈ H.coeff.support, pt.2 = k := by
  have hne : (dehomX H).coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk
  rw [LaurentPolyY.eq_sum_support H, map_sum, Polynomial.finsetSum_coeff] at hne
  obtain ⟨pt, hpt, hpt_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [dehomX_monom, Polynomial.coeff_monomial] at hpt_ne
  have heq : pt.2 = k := by by_contra hne2; simp [hne2] at hpt_ne
  exact ⟨pt, hpt, heq⟩

private theorem natDegree_eq_of_zero_above {K : Type*} [Semiring K]
    {p : Polynomial K} {N : ℕ} (hzero : ∀ k : ℕ, N < k → p.coeff k = 0)
    (hne : p.coeff N ≠ 0) : p.natDegree = N := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hp0 : p ≠ 0 := fun h => hne (by simp [h])
    exact Polynomial.leadingCoeff_ne_zero.mpr hp0 (hzero p.natDegree hgt)
  · exact Polynomial.le_natDegree_of_ne_zero hne

private theorem dehomogenize_crossing_wronskian_pair
    {K : Type*} [Field K] [CharZero K]
    {ρ σ wR : ℤ} {R F₁ : LaurentPolyY K}
    {r' s' v f₂ d γ b a : ℕ}
    (hρ : 0 < ρ) (hsum : 0 < ρ + σ) (hd_pos : 1 ≤ d) (hb_pos : 1 ≤ b)
    (hbZ : (b : ℤ) = ρ) (haZ : (a : ℤ) = -σ) (hcop_ba : Nat.Coprime b a)
    (hs'_lt_r' : s' < r') (hγ_mul : γ * b = v - s') (hs'_lt_v : s' < v)
    (hbd1 : b * d = f₂ - 1)
    (_hR_poly : IsPolynomialSupport R) (hR_hom : IsWeightedHomog ρ σ wR R)
    (hwR_st : ρ * (r' : ℤ) + σ * (s' : ℤ) = wR)
    (hs'_mem_r : s' ∈ (dehomX R).support) (hv_mem_r : v ∈ (dehomX R).support)
    (hr_y_bounds : ∀ k ∈ (dehomX R).support, s' ≤ k ∧ k ≤ v)
    (hF₁_hom : IsWeightedHomog ρ σ (ρ + σ) F₁) (hF₁R_br : laurentBracket F₁ R = R)
    (hfPoly_supp : ∀ k ∈ (dehomX F₁).support, 1 ≤ k ∧ k ≤ 1 + d * b ∧ b ∣ (k - 1))
    (hf₂_mem : (dehomX F₁).coeff f₂ ≠ 0) :
    ∃ (gBar hTilde : Polynomial K) (kap : Fin d → ℕ),
      IsReducedWronskianPair ρ σ (r' : ℤ) (s' : ℤ) gBar hTilde ∧
      hTilde.natDegree = d ∧ gBar.natDegree = γ ∧
      (∑ j : Fin d, kap j) = γ ∧
      ValidMultiRootPartition ρ σ (r' : ℤ) (s' : ℤ) d kap ∧
      ValidGeneralWronskianPartition
        (ρ * (r' : ℤ) + σ * (s' : ℤ)) (ρ + σ) ((r' : ℤ) - (s' : ℤ)) d kap := by
  let rPoly := dehomX R
  let fPoly := dehomX F₁
  have hr_comp_supp : ∀ k ∈ rPoly.support, s' ≤ k ∧ k ≤ s' + γ * b ∧ b ∣ (k - s') := by
    intro k hk
    have ⟨hle1, hle2⟩ := hr_y_bounds k hk
    refine ⟨hle1, by omega, ?_⟩
    obtain ⟨pt, hpt, rfl⟩ := homog_exists_of_mem_dehomX_support hk
    have hw := hR_hom pt hpt; unfold weight at hw
    have hdiffZ : (b : ℤ) * (pt.1 - (r' : ℤ)) = (a : ℤ) * (((pt.2 - s' : ℕ) : ℤ)) := by
      have hc : ((pt.2 - s' : ℕ) : ℤ) = (pt.2 : ℤ) - (s' : ℤ) := by omega
      rw [hbZ, haZ, hc]; linear_combination hw - hwR_st
    have hr'_le : (r' : ℤ) ≤ pt.1 := by
      have h0 : 0 ≤ (a : ℤ) * (((pt.2 - s' : ℕ) : ℤ)) := mul_nonneg (by omega) (by omega)
      rw [← hdiffZ] at h0; nlinarith [h0, hb_pos]
    let dx : ℕ := (pt.1 - (r' : ℤ)).toNat
    have hdxZ : (dx : ℤ) = pt.1 - (r' : ℤ) := Int.toNat_of_nonneg (by omega)
    have hnat : b * dx = a * (pt.2 - s') := by
      have : (b : ℤ) * (dx : ℤ) = (a : ℤ) * (((pt.2 - s' : ℕ) : ℤ)) := by rw [hdxZ]; exact hdiffZ
      exact_mod_cast this
    exact hcop_ba.dvd_of_dvd_mul_left ⟨dx, by rw [← hnat, mul_comm]⟩
  let gBar : Polynomial K :=
    ∑ i ∈ Finset.range (γ + 1), Polynomial.monomial i (rPoly.coeff (s' + i * b))
  have hrPoly_comp : rPoly = Polynomial.X ^ s' * gBar.comp (Polynomial.X ^ b) :=
    poly_comp_X_pow_eq hb_pos hr_comp_supp
  have hgBar_coeff : ∀ i : ℕ, gBar.coeff i = if i ≤ γ then rPoly.coeff (s' + i * b) else 0 := by
    intro i; dsimp [gBar]; rw [Polynomial.finsetSum_coeff]
    by_cases hi : i ≤ γ
    · rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ hji; simp [Polynomial.coeff_monomial, hji]
      · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
    · simp only [hi, ↓reduceIte]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hji : j ≠ i := by have := Finset.mem_range.mp hj; omega
      simp [Polynomial.coeff_monomial, hji]
  have hgBar_ev0 : gBar.eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, hgBar_coeff 0]
    simp only [Nat.zero_le, ↓reduceIte, zero_mul, add_zero]
    exact Polynomial.mem_support_iff.mp hs'_mem_r
  have hgBar_deg : gBar.natDegree = γ :=
    natDegree_eq_of_zero_above
      (fun i hi => by rw [hgBar_coeff i]; simp [show ¬ i ≤ γ by omega])
      (by rw [hgBar_coeff γ, show s' + γ * b = v by omega]; simp only [le_refl, ↓reduceIte]; exact Polynomial.mem_support_iff.mp hv_mem_r)
  let hRaw : Polynomial K :=
    ∑ i ∈ Finset.range (d + 1), Polynomial.monomial i (fPoly.coeff (1 + i * b))
  have hfPoly_comp : fPoly = Polynomial.X * hRaw.comp (Polynomial.X ^ b) := by
    simpa only [pow_one] using poly_comp_X_pow_eq hb_pos hfPoly_supp
  have hhRaw_coeff : ∀ i : ℕ, hRaw.coeff i = if i ≤ d then fPoly.coeff (1 + i * b) else 0 := by
    intro i; dsimp [hRaw]; rw [Polynomial.finsetSum_coeff]
    by_cases hi : i ≤ d
    · rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ hji; simp [Polynomial.coeff_monomial, hji]
      · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
    · simp only [hi, ↓reduceIte]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hji : j ≠ i := by have := Finset.mem_range.mp hj; omega
      simp [Polynomial.coeff_monomial, hji]
  have hhRaw_deg : hRaw.natDegree = d :=
    natDegree_eq_of_zero_above
      (fun i hi => by rw [hhRaw_coeff i]; simp [show ¬ i ≤ d by omega])
      (by have hbd_pos : 1 ≤ b * d := Nat.mul_pos hb_pos hd_pos
          have hf₂_pos : 1 ≤ f₂ := by omega
          have h1db : 1 + d * b = f₂ := by rw [mul_comm d b]; omega
          rw [hhRaw_coeff d, h1db]; simp only [le_refl, ↓reduceIte]; exact hf₂_mem)
  have hXb_deriv : Polynomial.X * (Polynomial.X ^ b : Polynomial K).derivative =
      Polynomial.C (b : K) * Polynomial.X ^ b := by
    rcases Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega) with ⟨b', rfl⟩
    rw [Polynomial.derivative_pow, Polynomial.derivative_X, mul_one]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    have hpow : Polynomial.X * (Polynomial.X : Polynomial K) ^ b' = Polynomial.X ^ (b' + 1) :=
      (pow_succ' Polynomial.X b').symm
    calc Polynomial.X * (Polynomial.C ((b' + 1 : ℕ) : K) * Polynomial.X ^ b')
        = Polynomial.C ((b' + 1 : ℕ) : K) * (Polynomial.X * Polynomial.X ^ b') := by ring
      _ = Polynomial.C ((b' + 1 : ℕ) : K) * Polynomial.X ^ (b' + 1) := by rw [hpow]
  have hfPoly_deriv :
      fPoly.derivative =
        hRaw.comp (Polynomial.X ^ b) +
          Polynomial.C (b : K) * Polynomial.X ^ b * hRaw.derivative.comp (Polynomial.X ^ b) := by
    rw [hfPoly_comp, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
      Polynomial.derivative_comp]
    rw [← mul_assoc Polynomial.X, hXb_deriv]
  have hrPoly_X_deriv :
      Polynomial.X * rPoly.derivative =
        Polynomial.X ^ s' *
          (Polynomial.C (s' : K) * gBar.comp (Polynomial.X ^ b) +
            Polynomial.C (b : K) * Polynomial.X ^ b * gBar.derivative.comp (Polynomial.X ^ b)) := by
    rw [hrPoly_comp, Polynomial.derivative_mul, Polynomial.derivative_comp]
    generalize gBar.comp (Polynomial.X ^ b) = G
    generalize gBar.derivative.comp (Polynomial.X ^ b) = G'
    cases s' with
    | zero =>
      simp only [pow_zero, Polynomial.derivative_one, zero_mul, zero_add, one_mul,
        Nat.cast_zero, map_zero]
      rw [← mul_assoc Polynomial.X, hXb_deriv]
    | succ s₀ =>
      rw [Polynomial.derivative_pow, Polynomial.derivative_X, mul_one]
      simp only [Nat.add_sub_cancel]
      have hpow : Polynomial.X * (Polynomial.X : Polynomial K) ^ s₀ = Polynomial.X ^ (s₀ + 1) :=
        (pow_succ' Polynomial.X s₀).symm
      have halg : ∀ (X0 Xs0 Xs1 dXb C1 Cb : Polynomial K),
          X0 * Xs0 = Xs1 → X0 * dXb = Cb →
          X0 * (C1 * Xs0 * G + Xs1 * (dXb * G')) = Xs1 * (C1 * G + Cb * G') := by
        intro X0 Xs0 Xs1 dXb C1 Cb h1 h2
        calc X0 * (C1 * Xs0 * G + Xs1 * (dXb * G'))
            = C1 * (X0 * Xs0) * G + Xs1 * ((X0 * dXb) * G') := by ring
          _ = Xs1 * (C1 * G + Cb * G') := by rw [h1, h2]; ring
      exact halg _ _ _ _ _ _ hpow hXb_deriv
  have hdehom_F₁R := dehomX_laurentBracket_of_isWeightedHomog hF₁_hom hR_hom
  rw [hF₁R_br] at hdehom_F₁R
  change Polynomial.C (ρ : K) * rPoly =
    Polynomial.C ((ρ + σ : ℤ) : K) * fPoly * rPoly.derivative -
      Polynomial.C (wR : K) * fPoly.derivative * rPoly at hdehom_F₁R
  have hrew_f_dr :
      Polynomial.C ((ρ + σ : ℤ) : K) * fPoly * rPoly.derivative =
        Polynomial.C ((ρ + σ : ℤ) : K) * hRaw.comp (Polynomial.X ^ b) *
          (Polynomial.X * rPoly.derivative) := by
    rw [hfPoly_comp]; ring
  rw [hrew_f_dr, hrPoly_X_deriv, hfPoly_deriv] at hdehom_F₁R
  conv_lhs at hdehom_F₁R => rw [hrPoly_comp]
  conv_rhs at hdehom_F₁R => rw [hrPoly_comp]
  have hc_coeff :
      Polynomial.C ((ρ + σ : ℤ) : K) * Polynomial.C (s' : K) - Polynomial.C (wR : K) =
        Polynomial.C (b : K) * Polynomial.C (-(((r' : ℤ) - (s' : ℤ)) : K)) := by
    have hZ : (ρ + σ) * (s' : ℤ) - wR = (b : ℤ) * (-((r' : ℤ) - (s' : ℤ))) := by
      rw [hbZ, ← hwR_st]; ring
    have hK : ((ρ + σ : ℤ) : K) * (s' : K) - (wR : K) =
        (b : K) * (-(((r' : ℤ) - (s' : ℤ)) : K)) := by exact_mod_cast hZ
    simp only [← Polynomial.C_mul, ← Polynomial.C_sub]
    congr 1
  have hbK_eq_ρ : Polynomial.C (ρ : K) = Polynomial.C (b : K) := by
    congr 1; exact_mod_cast hbZ.symm
  rw [hbK_eq_ρ] at hdehom_F₁R
  have hbC_ne : Polynomial.C (b : K) ≠ (0 : Polynomial K) :=
    Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hXs_ne : (Polynomial.X : Polynomial K) ^ s' ≠ 0 := pow_ne_zero s' Polynomial.X_ne_zero
  have hcomp_ode :
      gBar.comp (Polynomial.X ^ b) =
        (Polynomial.C (-(((r' : ℤ) - (s' : ℤ)) : K)) * gBar * hRaw +
          Polynomial.X *
            (Polynomial.C ((ρ + σ : ℤ) : K) * gBar.derivative * hRaw -
              Polynomial.C (wR : K) * hRaw.derivative * gBar)).comp (Polynomial.X ^ b) := by
    simp only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_comp]
    apply mul_left_cancel₀ hXs_ne
    apply mul_left_cancel₀ hbC_ne
    generalize gBar.comp (Polynomial.X ^ b) = G at hdehom_F₁R ⊢
    generalize gBar.derivative.comp (Polynomial.X ^ b) = G' at hdehom_F₁R ⊢
    generalize hRaw.comp (Polynomial.X ^ b) = H at hdehom_F₁R ⊢
    generalize hRaw.derivative.comp (Polynomial.X ^ b) = H' at hdehom_F₁R ⊢
    linear_combination hdehom_F₁R + Polynomial.X ^ s' * G * H * hc_coeff
  have hZ_ode : gBar =
      Polynomial.C (-(((r' : ℤ) - (s' : ℤ)) : K)) * gBar * hRaw +
        Polynomial.X *
          (Polynomial.C ((ρ + σ : ℤ) : K) * gBar.derivative * hRaw -
            Polynomial.C (wR : K) * hRaw.derivative * gBar) :=
    comp_X_pow_injective hb_pos hcomp_ode
  have hcScale_ev0 : -(((r' : ℤ) - (s' : ℤ)) : K) * hRaw.eval 0 = 1 := by
    have hev0 := congrArg (Polynomial.eval 0) hZ_ode
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      zero_mul, add_zero] at hev0
    apply mul_left_cancel₀ hgBar_ev0
    generalize gBar.eval 0 = g0 at hev0 ⊢
    generalize hRaw.eval 0 = h0 at hev0 ⊢
    linear_combination -hev0
  let cScale : K := -(((r' : ℤ) - (s' : ℤ)) : K)
  have hcScale_ne : cScale ≠ 0 := by
    dsimp [cScale]
    have hdiff_ne : ((r' : ℤ) - (s' : ℤ)) ≠ 0 := by omega
    exact neg_ne_zero.mpr (by exact_mod_cast hdiff_ne)
  let hTilde : Polynomial K := Polynomial.C cScale * hRaw
  have hhTilde_ev0 : hTilde.eval 0 = 1 := by
    dsimp [hTilde, cScale]; rw [Polynomial.eval_mul, Polynomial.eval_C]; exact hcScale_ev0
  have hhTilde_deg : hTilde.natDegree = d := by
    dsimp [hTilde]; rw [Polynomial.natDegree_C_mul hcScale_ne, hhRaw_deg]
  have hwron_pair : IsReducedWronskianPair ρ σ (r' : ℤ) (s' : ℤ) gBar hTilde :=
    { sum_pos := hsum
      diff_pos := by exact_mod_cast hs'_lt_r'
      gBar_eval_zero_ne := hgBar_ev0
      hTilde_eval_zero := hhTilde_ev0
      wronskian_eq := by
        dsimp [hTilde]
        rw [Polynomial.derivative_C_mul]
        rw [← hwR_st] at hZ_ode
        have hcNeg : Polynomial.C (((r' : ℤ) - (s' : ℤ) : ℤ) : K) = -Polynomial.C cScale := by
          dsimp [cScale]; push_cast; rw [Polynomial.C_neg, neg_neg]
        rw [hcNeg]
        generalize gBar.derivative = dg at hZ_ode ⊢
        generalize hRaw.derivative = dh at hZ_ode ⊢
        generalize gBar = g0 at hZ_ode ⊢
        generalize hRaw = h0 at hZ_ode ⊢
        linear_combination Polynomial.C cScale * hZ_ode }
  obtain ⟨kap, hkap_sum, hvalid_part⟩ :=
    exists_validMultiRootPartition_of_reducedWronskianPair hd_pos hwron_pair hhTilde_deg hgBar_deg
  have hwR_pos : 0 < ρ * (r' : ℤ) + σ * (s' : ℤ) := by
    have h1 : ρ * (r' : ℤ) + σ * (s' : ℤ) =
        ρ * ((r' : ℤ) - (s' : ℤ)) + (ρ + σ) * (s' : ℤ) := by ring
    have h2 : ρ ≤ ρ * ((r' : ℤ) - (s' : ℤ)) :=
      le_mul_of_one_le_right (le_of_lt hρ) (by omega)
    have h3 : 0 ≤ (ρ + σ) * (s' : ℤ) := mul_nonneg (by omega) (by omega)
    linarith only [h1, h2, h3, hρ]
  exact ⟨gBar, hTilde, kap, hwron_pair, hhTilde_deg, hgBar_deg, hkap_sum,
    hvalid_part, hvalid_part.toGeneral hwR_pos⟩

/-- **Operator-Level Crossing-Face Multi-Root Wronskian Reduction on `WeylAlgebra 1 K`
(`weylAlgebra_crossing_face_wronskian_reduction`)**:
for any characteristic-zero field `K`, any Heisenberg-Weyl pair `P0, Q0 : WeylAlgebra 1 K`
satisfying `Q0 * P0 - P0 * Q0 = 1` with `(1, 1)`-degrees `weylTotalDeg P0 = m * B` and
`weylTotalDeg Q0 = n * B` (`2 ≤ m`, `2 ≤ n`, `Nat.Coprime m n`, so
`B = Nat.gcd (weylTotalDeg P0) (weylTotalDeg Q0)`), and any diagonal-crossing direction `(ρ, σ)`
(`0 < ρ`, `σ < 0`, `0 < ρ + σ`, `Int.gcd ρ σ = 1`) with proportional `(ρ, σ)`-valuations and face
endpoints `stP` below the diagonal (`stP.2 < stP.1`) and `enP` above the diagonal (`enP.1 < enP.2`),
machine-checks UFD power factorization `R^m, R^n`, the degree GCD inequality `u + v ≤ B`, the
polynomial Joseph generator `F`, the dehomogenized `IsReducedWronskianPair`, and the resulting
`ValidMultiRootPartition` and `ValidGeneralWronskianPartition`. -/
theorem weylAlgebra_crossing_face_wronskian_reduction
    {K : Type*} [Field K] [CharZero K]
    {P0 Q0 : WeylAlgebra 1 K} (hcomm : Q0 * P0 - P0 * Q0 = 1)
    {m n B : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hcop : Nat.Coprime m n)
    (hdegP : weylTotalDeg P0 = m * B) (hdegQ : weylTotalDeg Q0 = n * B)
    {ρ σ : ℤ} (hρ : 0 < ρ) (hσ : σ < 0) (hsum : 0 < ρ + σ) (hgcd : Int.gcd ρ σ = 1)
    (hprop : (n : ℤ) * vWeight ρ σ (weylSym1 P0) = (m : ℤ) * vWeight ρ σ (weylSym1 Q0))
    {stP enP : ℤ × ℤ} (hendP : IsFaceEndpoints ρ σ (weylSym1 P0) stP enP)
    (hst_below : stP.2 < stP.1) (hen_above : enP.1 < enP.2) :
    B = Nat.gcd (weylTotalDeg P0) (weylTotalDeg Q0) ∧
    ∃ (R F : LaurentPolyY K) (r' s' u v f₁ f₂ d γ : ℕ)
      (gBar hTilde : Polynomial K) (kap : Fin d → ℕ),
      IsPolynomialSupport R ∧ IsPolynomialSupport F ∧
      (∃ cP cQ : K, cP ≠ 0 ∧ cQ ≠ 0 ∧
        leadForm ρ σ (weylSym1 P0) = C cP * R ^ m ∧
        leadForm ρ σ (weylSym1 Q0) = C cQ * R ^ n) ∧
      IsFaceEndpoints ρ σ R (r', s') (u, v) ∧
      s' < r' ∧
      stP = (((m * r' : ℕ) : ℤ), ((m * s' : ℕ) : ℤ)) ∧
      enP = (((m * u : ℕ) : ℤ), ((m * v : ℕ) : ℤ)) ∧
      u + v ≤ B ∧
      u + v ≤ Nat.gcd (weylTotalDeg P0) (weylTotalDeg Q0) ∧
      IsWeightedHomog ρ σ (ρ + σ) F ∧
      laurentBracket F (leadForm ρ σ (weylSym1 P0)) = leadForm ρ σ (weylSym1 P0) ∧
      IsFaceEndpoints ρ σ F (1, 1) (f₁, f₂) ∧
      2 ≤ f₁ ∧ f₁ < u ∧ 3 ≤ u ∧ u < v ∧ 1 < Nat.gcd u v ∧ f₁ * v = f₂ * u ∧
      d = Nat.gcd (f₁ - 1) (f₂ - 1) ∧ 1 ≤ d ∧
      ρ * (d : ℤ) = (f₂ : ℤ) - 1 ∧ σ * (d : ℤ) = -((f₁ : ℤ) - 1) ∧
      ρ * (γ : ℤ) = (v : ℤ) - (s' : ℤ) ∧ (u : ℤ) = (r' : ℤ) - σ * (γ : ℤ) ∧
      IsReducedWronskianPair ρ σ (r' : ℤ) (s' : ℤ) gBar hTilde ∧
      hTilde.natDegree = d ∧ gBar.natDegree = γ ∧
      (∑ j : Fin d, kap j) = γ ∧
      ValidMultiRootPartition ρ σ (r' : ℤ) (s' : ℤ) d kap ∧
      ValidGeneralWronskianPartition
        (ρ * (r' : ℤ) + σ * (s' : ℤ)) (ρ + σ) ((r' : ℤ) - (s' : ℤ)) d kap := by
  have hB_gcd : B = Nat.gcd (weylTotalDeg P0) (weylTotalDeg Q0) := by
    rw [hdegP, hdegQ, Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]
  refine ⟨hB_gcd, ?_⟩
  let hl1 : 1 ≤ (1 : ℕ) := by decide
  let SP := weylSym1 P0
  let SQ := weylSym1 Q0
  let LP := leadForm ρ σ SP
  let LQ := leadForm ρ σ SQ
  let dP := vWeight ρ σ SP
  let dQ := vWeight ρ σ SQ
  obtain ⟨p_st, hp_st, hstP_eq, p_en, hp_en, henP_eq, hy_bndP⟩ :=
    (isFaceEndpoints_iff_yExtremal_of_rho_pos hρ _ _ _).mp hendP
  have hdP_eq_st : dP = ρ * stP.1 + σ * stP.2 := by
    have hw := leadForm_isWeightedHomog ρ σ SP p_st hp_st
    rw [← hstP_eq]; exact hw.symm
  have hstP2_nn : 0 ≤ stP.2 := by
    rw [← hstP_eq]; exact Int.natCast_nonneg p_st.2
  have hdP_pos : 0 < dP := by
    have h1 : ρ * stP.1 + σ * stP.2 = ρ * (stP.1 - stP.2) + (ρ + σ) * stP.2 := by ring
    have h2 : ρ ≤ ρ * (stP.1 - stP.2) := le_mul_of_one_le_right (le_of_lt hρ) (by omega)
    have h3 : 0 ≤ (ρ + σ) * stP.2 := mul_nonneg (by omega) hstP2_nn
    linarith only [hdP_eq_st, h1, h2, h3, hρ]
  have hdQ_pos : 0 < dQ := by
    have h1 : 0 < (n : ℤ) * dP := mul_pos (by omega) hdP_pos
    dsimp [dP, dQ, SP, SQ] at hprop hdP_pos h1 ⊢
    rw [hprop] at h1
    by_contra hle; have : (m : ℤ) * vWeight ρ σ (weylSym1 Q0) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega); omega
  have hSP_ne : SP ≠ 0 := by
    intro h0; dsimp [dP] at hdP_pos; rw [h0] at hdP_pos; unfold vWeight at hdP_pos; simp at hdP_pos
  have hSQ_ne : SQ ≠ 0 := by
    intro h0; dsimp [dQ] at hdQ_pos; rw [h0] at hdQ_pos; unfold vWeight at hdQ_pos; simp at hdQ_pos
  have hLP_ne : LP ≠ 0 := leadForm_ne_zero ρ σ hSP_ne
  have hLQ_ne : LQ ≠ 0 := leadForm_ne_zero ρ σ hSQ_ne
  -- Step 1: Automatic vanishing `laurentBracket LQ LP = 0` at any diagonal-crossing face (`σ < 0`).
  have hbr_QP : laurentBracket LQ LP = 0 := by
    by_contra hbr_ne
    have hfc_ne : fracCommSymbol 1 LQ LP ≠ 0 :=
      fun h0 => hbr_ne ((fracCommSymbol_eq_zero_iff hl1 LQ LP).mp h0)
    let P1 := weylToFractional 1 hl1 P0
    let Q1 := weylToFractional 1 hl1 Q0
    have hcomm1 : Q1 * P1 - P1 * Q1 = 1 := by
      dsimp [P1, Q1]; rw [← map_mul, ← map_mul, ← map_sub, hcomm, map_one]
    obtain ⟨hsupp_le, htop_eq⟩ := fracSymbol_comm_top hl1 hsum Q1 P1
    rw [hcomm1, fracSymbol_one] at hsupp_le htop_eq
    simp only [Nat.cast_one, one_mul] at hsupp_le htop_eq
    change (∀ r ∈ (monom 0 0 (1 : K)).coeff.support, weight ρ σ r ≤ dQ + dP - (ρ + σ)) at hsupp_le
    change homogPart ρ σ (dQ + dP - (ρ + σ)) (monom 0 0 (1 : K)) = fracCommSymbol 1 LQ LP at htop_eq
    have h00_mem : ((0 : ℤ), (0 : ℕ)) ∈ (monom 0 0 (1 : K)).coeff.support := by
      rw [Finsupp.mem_support_iff, coeff_monom_same]; exact one_ne_zero
    have hW_nn : 0 ≤ dQ + dP - (ρ + σ) := by
      have hw := hsupp_le (0, 0) h00_mem; unfold weight at hw; simpa using hw
    have hW_zero : dQ + dP - (ρ + σ) = 0 := by
      by_contra hne_w
      have hpos_w : 0 < dQ + dP - (ρ + σ) := by omega
      have hhom0 : homogPart ρ σ (dQ + dP - (ρ + σ)) (monom 0 0 (1 : K)) = 0 := by
        refine homogPart_eq_zero_of_lt fun r hr => ?_
        have hrc := Finsupp.mem_support_iff.mp hr
        rw [coeff_monom] at hrc
        have heq : ((0 : ℤ), (0 : ℕ)) = r := by by_contra hne; simp [hne] at hrc
        rw [← heq]; unfold weight; dsimp; linarith [hpos_w]
      rw [hhom0] at htop_eq
      exact hfc_ne htop_eq.symm
    have hhom1 : homogPart ρ σ 0 (monom 0 0 (1 : K)) = monom 0 0 1 := by
      refine homogPart_eq_self_of_isWeightedHomog fun r hr => ?_
      have hrc := Finsupp.mem_support_iff.mp hr; rw [coeff_monom] at hrc
      have heq : ((0 : ℤ), (0 : ℕ)) = r := by by_contra hne; simp [hne] at hrc
      rw [← heq]; unfold weight; simp
    rw [hW_zero, hhom1] at htop_eq
    have h00_fc : ((0 : ℤ), (0 : ℕ)) ∈ (fracCommSymbol 1 LQ LP).coeff.support := by
      rwa [← htop_eq]
    have hrc := Finsupp.mem_support_iff.mp h00_fc
    unfold fracCommSymbol at hrc
    simp only [Nat.cast_one, inv_one, sub_self, coeff_smul] at hrc
    have h00_br : ((0 : ℤ), (0 : ℕ)) ∈ (laurentBracket LQ LP).coeff.support := by
      rw [← one_eq_monom, one_mul] at hrc
      exact Finsupp.mem_support_iff.mpr fun h0 => hrc (by rw [h0, mul_zero])
    obtain ⟨q, hq, p, hp, _, hpq_eq, -⟩ := exists_pair_of_mem_support_laurentBracket h00_br
    have hp_sp : p ∈ SP.coeff.support := by
      have hc := Finsupp.mem_support_iff.mp hp; dsimp [LP] at hc; rw [coeff_leadForm] at hc
      exact Finsupp.mem_support_iff.mpr fun h0 => hc (by simp [h0])
    have hq_sq : q ∈ SQ.coeff.support := by
      have hc := Finsupp.mem_support_iff.mp hq; dsimp [LQ] at hc; rw [coeff_leadForm] at hc
      exact Finsupp.mem_support_iff.mpr fun h0 => hc (by simp [h0])
    have hp1_nn : 0 ≤ p.1 := isPolynomialSupport_weylSym1 P0 p hp_sp
    have hq1_nn : 0 ≤ q.1 := isPolynomialSupport_weylSym1 Q0 q hq_sq
    have hx_sum : q.1 + p.1 - 1 = 0 := (Prod.mk.inj hpq_eq).1
    have hwp := leadForm_isWeightedHomog ρ σ SP p hp
    have hwq := leadForm_isWeightedHomog ρ σ SQ q hq
    unfold weight at hwp hwq
    have hpq_x : p.1 = 0 ∨ q.1 = 0 := by omega
    rcases hpq_x with hp0 | hq0
    · rw [hp0, mul_zero, zero_add] at hwp
      have : σ * (p.2 : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      dsimp [dP, SP] at hdP_pos hwp; linarith only [hdP_pos, hwp, this]
    · rw [hq0, mul_zero, zero_add] at hwq
      have : σ * (q.2 : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      dsimp [dQ, SQ] at hdQ_pos hwq; linarith only [hdQ_pos, hwq, this]
  -- Step 2: Proportional UFD power factorization `LP = C cP * R^m`, `LQ = C cQ * R^n`, and `u + v ≤ B`.
  obtain ⟨R, wR, cP, cQ, hR_ne, hR_poly, hwR_pos, hR_hom, hdP_m, hdQ_n,
      hcP_ne, hcQ_ne, hLP_fac, hLQ_fac⟩ :=
    proportional_power_factorization_of_comm_leadForm hρ hσ hm hn hcop hdP_pos hprop
      hLP_ne hLQ_ne (leadForm_isWeightedHomog ρ σ SP) (leadForm_isWeightedHomog ρ σ SQ) hbr_QP
  have hLR_eq : leadForm ρ σ R = R := leadForm_eq_self_of_isWeightedHomog hR_hom
  obtain ⟨stR₀, enR₀, hendR₀⟩ := exists_isFaceEndpoints ρ σ hR_ne
  obtain ⟨pR_st, hpR_st, hstR₀_eq, pR_en, hpR_en, henR₀_eq, hy_bndR⟩ :=
    (isFaceEndpoints_iff_yExtremal_of_rho_pos hρ _ _ _).mp hendR₀
  rw [hLR_eq] at hpR_st hpR_en hy_bndR
  let r' : ℕ := pR_st.1.toNat
  let s' : ℕ := pR_st.2
  let u : ℕ := pR_en.1.toNat
  let v : ℕ := pR_en.2
  have hpR_st1 : (r' : ℤ) = pR_st.1 := Int.toNat_of_nonneg (hR_poly pR_st hpR_st)
  have hpR_en1 : (u : ℤ) = pR_en.1 := Int.toNat_of_nonneg (hR_poly pR_en hpR_en)
  have hstR_eq : stR₀ = ((r' : ℤ), (s' : ℤ)) := by
    rw [← hstR₀_eq, hpR_st1]
  have henR_eq : enR₀ = ((u : ℤ), (v : ℤ)) := by
    rw [← henR₀_eq, hpR_en1]
  have hendR : IsFaceEndpoints ρ σ R (r', s') (u, v) := by
    rwa [← hstR_eq, ← henR_eq]
  -- Relate `stP = (m * r', m * s')` and `enP = (m * u, m * v)` via `dehomX LP = C cP * (dehomX R)^m`:
  let rPoly := dehomX R
  have hrPoly_ne : rPoly ≠ 0 := fun h0 => hR_ne
    (dehomX_injective_of_isWeightedHomog (by omega) hR_hom (isWeightedHomog_zero ρ σ wR)
      (by simpa [rPoly] using h0))
  have hs'_mem_r : s' ∈ rPoly.support := by
    rw [Polynomial.mem_support_iff]
    dsimp [rPoly, s']
    rw [homog_coeff_dehomX hρ hR_hom hpR_st]
    exact Finsupp.mem_support_iff.mp hpR_st
  have hv_mem_r : v ∈ rPoly.support := by
    rw [Polynomial.mem_support_iff]
    dsimp [rPoly, v]
    rw [homog_coeff_dehomX hρ hR_hom hpR_en]
    exact Finsupp.mem_support_iff.mp hpR_en
  have hr_y_bounds : ∀ k ∈ rPoly.support, s' ≤ k ∧ k ≤ v := by
    intro k hk
    obtain ⟨pt, hpt, rfl⟩ := homog_exists_of_mem_dehomX_support hk
    exact hy_bndR pt hpt
  have hr_deg : rPoly.natDegree = v :=
    natDegree_eq_of_zero_above
      (fun k hk => by
        by_contra hne
        have := (hr_y_bounds k (Polynomial.mem_support_iff.mpr hne)).2; omega)
      (Polynomial.mem_support_iff.mp hv_mem_r)
  have hdehom_LP : dehomX LP = Polynomial.C cP * rPoly ^ m := by
    rw [hLP_fac, map_mul, dehomX_C, map_pow]
  have hms'_mem : m * s' ∈ (dehomX LP).support := by
    rw [Polynomial.mem_support_iff, hdehom_LP, Polynomial.coeff_C_mul,
      (poly_pow_min_support (fun k hk => (hr_y_bounds k hk).1) m).2]
    exact mul_ne_zero hcP_ne (pow_ne_zero m (Polynomial.mem_support_iff.mp hs'_mem_r))
  have hmv_deg : (dehomX LP).natDegree = m * v := by
    rw [hdehom_LP, Polynomial.natDegree_C_mul hcP_ne, Polynomial.natDegree_pow, hr_deg]
  have hmv_mem : m * v ∈ (dehomX LP).support := by
    rw [Polynomial.mem_support_iff, ← hmv_deg]
    exact Polynomial.leadingCoeff_ne_zero.mpr (by
      rw [hdehom_LP]; exact mul_ne_zero (Polynomial.C_ne_zero.mpr hcP_ne) (pow_ne_zero m hrPoly_ne))
  have hLP_y_bounds : ∀ pt ∈ LP.coeff.support, m * s' ≤ pt.2 ∧ pt.2 ≤ m * v := by
    intro pt hpt
    have hk_supp : pt.2 ∈ (dehomX LP).support := by
      rw [Polynomial.mem_support_iff, homog_coeff_dehomX hρ (leadForm_isWeightedHomog ρ σ SP) hpt]
      exact Finsupp.mem_support_iff.mp hpt
    refine ⟨?_, le_trans (Polynomial.le_natDegree_of_mem_supp pt.2 hk_supp) hmv_deg.le⟩
    rw [hdehom_LP] at hk_supp
    have hk_rm : pt.2 ∈ (rPoly ^ m).support := by
      rw [Polynomial.mem_support_iff] at hk_supp ⊢
      rw [Polynomial.coeff_C_mul] at hk_supp
      exact right_ne_zero_of_mul hk_supp
    exact (poly_pow_min_support (fun k hk => (hr_y_bounds k hk).1) m).1 pt.2 hk_rm
  have hp_st_y : p_st.2 = m * s' := by
    obtain ⟨pt, hpt, hpt2⟩ := homog_exists_of_mem_dehomX_support hms'_mem
    exact le_antisymm (hpt2 ▸ (hy_bndP pt hpt).1) (hLP_y_bounds p_st hp_st).1
  have hp_en_y : p_en.2 = m * v := by
    obtain ⟨pt, hpt, hpt2⟩ := homog_exists_of_mem_dehomX_support hmv_mem
    exact le_antisymm (hLP_y_bounds p_en hp_en).2 (hpt2 ▸ (hy_bndP pt hpt).2)
  have hwR_st : ρ * (r' : ℤ) + σ * (s' : ℤ) = wR := by
    have hw := hR_hom pR_st hpR_st; unfold weight at hw; rwa [← hpR_st1] at hw
  have hwR_en : ρ * (u : ℤ) + σ * (v : ℤ) = wR := by
    have hw := hR_hom pR_en hpR_en; unfold weight at hw; rwa [← hpR_en1] at hw
  have hp_st_x : p_st.1 = ((m * r' : ℕ) : ℤ) := by
    have hw := leadForm_isWeightedHomog ρ σ SP p_st hp_st
    unfold weight at hw
    change ρ * p_st.1 + σ * (p_st.2 : ℤ) = dP at hw
    rw [hp_st_y, hdP_m, ← hwR_st] at hw
    push_cast at hw ⊢
    exact mul_left_cancel₀ (show ρ ≠ 0 by omega) (by linarith [hw])
  have hp_en_x : p_en.1 = ((m * u : ℕ) : ℤ) := by
    have hw := leadForm_isWeightedHomog ρ σ SP p_en hp_en
    unfold weight at hw
    change ρ * p_en.1 + σ * (p_en.2 : ℤ) = dP at hw
    rw [hp_en_y, hdP_m, ← hwR_en] at hw
    push_cast at hw ⊢
    exact mul_left_cancel₀ (show ρ ≠ 0 by omega) (by linarith [hw])
  have hstP_mul : stP = (((m * r' : ℕ) : ℤ), ((m * s' : ℕ) : ℤ)) := by
    rw [← hstP_eq, hp_st_x, hp_st_y]
  have henP_mul : enP = (((m * u : ℕ) : ℤ), ((m * v : ℕ) : ℤ)) := by
    rw [← henP_eq, hp_en_x, hp_en_y]
  have hs'_lt_r' : s' < r' := by
    rw [hstP_mul] at hst_below; dsimp at hst_below
    have hnat : m * s' < m * r' := by exact_mod_cast hst_below
    exact Nat.lt_of_mul_lt_mul_left hnat
  have hu_lt_v : u < v := by
    rw [henP_mul] at hen_above; dsimp at hen_above
    have hnat : m * u < m * v := by exact_mod_cast hen_above
    exact Nat.lt_of_mul_lt_mul_left hnat
  have huv_le_B : u + v ≤ B := by
    have hp_en_sp : p_en ∈ SP.coeff.support := by
      have hc := Finsupp.mem_support_iff.mp hp_en
      rw [coeff_leadForm] at hc
      exact Finsupp.mem_support_iff.mpr fun h0 => hc (by dsimp [SP] at h0; simp [h0])
    have ⟨_, hsum_le⟩ := mem_support_weylSym1_sum_le_weylTotalDeg hp_en_sp
    rw [hp_en_x, hp_en_y, hdegP] at hsum_le
    have hnat : m * (u + v) ≤ m * B := by
      have h1 : m * u + m * v ≤ m * B := by exact_mod_cast hsum_le
      linarith
    exact Nat.le_of_mul_le_mul_left hnat (by omega)
  -- Step 3: Extract polynomial Joseph generator `F` via `fractionalWeyl_joseph_commutator_lemma`.
  let P1 := weylToFractional 1 hl1 P0
  let Q1 := weylToFractional 1 hl1 Q0
  have hcomm1 : Q1 * P1 - P1 * Q1 = 1 := by
    dsimp [P1, Q1]; rw [← map_mul, ← map_mul, ← map_sub, hcomm, map_one]
  have hvP1 : 0 < vWeight ρ ((1 : ℤ) * σ) (fracSymbol 1 hl1 P1) := by
    rw [one_mul]; exact hdP_pos
  obtain ⟨W₀, _, hG₀_ne, hG₀_nc, hG₀_comm2, -⟩ :=
    fractionalWeyl_joseph_commutator_lemma hl1 hρ hsum hcomm1 hvP1
  let ψ : WeylAlgebra 1 K →ₐ[K] WeylAlgebra 1 K :=
    weylAlgebraLift (fun _ => P0) (fun _ => Q0)
      (fun i j => by fin_cases i; fin_cases j; rfl)
      (fun i j => by fin_cases i; fin_cases j; rfl)
      (fun i => by fin_cases i; exact hcomm)
      (fun i j hij => by fin_cases i; fin_cases j; exact absurd rfl hij)
  have hcomp_eq : (weylToFractional 1 hl1).comp ψ = evalWeylPQ P1 Q1 hcomm1 :=
    weylAlgebraLift_unique _ _ _ _ _ _ ((weylToFractional 1 hl1).comp ψ)
      (fun i => by fin_cases i; simp [ψ, P1])
      (fun i => by fin_cases i; simp [ψ, Q1])
  have hG₀_sym : fracSymbol 1 hl1 (evalWeylPQ P1 Q1 hcomm1 W₀) = weylSym1 (ψ W₀) := by
    rw [← AlgHom.congr_fun hcomp_eq W₀]; rfl
  let SG₀ := weylSym1 (ψ W₀)
  have hSG₀_ne : SG₀ ≠ 0 := by
    intro h0; apply hG₀_ne
    dsimp [SG₀] at h0; rw [← fracDiffOpEval_fracSymbol 1 hl1 (evalWeylPQ P1 Q1 hcomm1 W₀), hG₀_sym, h0, map_zero]
  have hfc1 : ∀ U V : LaurentPolyY K, fracCommSymbol 1 U V = -laurentBracket U V := fun U V => by
    unfold fracCommSymbol
    simp [← one_eq_monom]
  simp only [Nat.cast_one, one_mul, hG₀_sym, hfc1] at hG₀_nc hG₀_comm2
  change -laurentBracket (leadForm ρ σ SG₀) LP ≠ 0 at hG₀_nc
  change -laurentBracket (-laurentBracket (leadForm ρ σ SG₀) LP) LP = 0 at hG₀_comm2
  have hbr_nc : laurentBracket (leadForm ρ σ SG₀) LP ≠ 0 := neg_ne_zero.mp hG₀_nc
  have hbr_comm2 : laurentBracket (laurentBracket (leadForm ρ σ SG₀) LP) LP = 0 := by
    have hneg_br : ∀ U V : LaurentPolyY K, laurentBracket (-U) V = -laurentBracket U V := fun U V =>
      sub_eq_zero.mp (by rw [sub_neg_eq_add, ← laurentBracket_add_left, neg_add_cancel, laurentBracket_zero_left])
    rw [hneg_br, neg_neg] at hG₀_comm2; exact hG₀_comm2
  obtain ⟨F, hF_ne, hF_hom, _, hFP_br, hF_poly_fn⟩ :=
    laurent_homogeneous_joseph_lemma hgcd hsum hdP_pos
      (leadForm_ne_zero ρ σ hSG₀_ne) hLP_ne
      (leadForm_isWeightedHomog ρ σ SG₀) (leadForm_isWeightedHomog ρ σ SP)
      hbr_nc hbr_comm2
  have hF_poly : IsPolynomialSupport F := by
    apply hF_poly_fn
    · intro pt hpt
      have hc := Finsupp.mem_support_iff.mp hpt; rw [coeff_leadForm] at hc
      exact isPolynomialSupport_weylSym1 (ψ W₀) pt
        (Finsupp.mem_support_iff.mpr fun h0 => hc (by dsimp [SG₀]; simp [h0]))
    · intro pt hpt
      have hc := Finsupp.mem_support_iff.mp hpt; dsimp [LP] at hc; rw [coeff_leadForm] at hc
      exact isPolynomialSupport_weylSym1 P0 pt
        (Finsupp.mem_support_iff.mpr fun h0 => hc (by dsimp [SP]; simp [h0]))
  -- Step 4: Determine `st(F) = (1, 1)`, `en(F) = (f₁, f₂)`, `d = gcd(f₁ - 1, f₂ - 1)`, `f₁ < u`, `γ`.
  have hF_supp_prop : ∀ pt ∈ F.coeff.support,
      1 ≤ pt.2 ∧ 1 ≤ pt.1 ∧ (1 < pt.2 → pt.1 < (pt.2 : ℤ)) := by
    intro pt hpt
    have hw := hF_hom pt hpt; unfold weight at hw
    have hi_nn : 0 ≤ pt.1 := hF_poly pt hpt
    have hj_pos : 1 ≤ pt.2 := by
      by_contra hj0
      have hj_z : pt.2 = 0 := by omega
      rw [hj_z, Int.natCast_zero, mul_zero, add_zero] at hw
      have hi1 : 1 ≤ pt.1 := by
        by_contra hle0
        have : ρ * pt.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hρ) (by omega)
        omega
      have hge_ρ : ρ ≤ ρ * pt.1 := le_mul_of_one_le_right (le_of_lt hρ) hi1
      omega
    have hi_pos : 1 ≤ pt.1 := by
      have h1 : ρ * (pt.1 - 1) = (-σ) * ((pt.2 : ℤ) - 1) := by linear_combination hw
      have h2 : 0 ≤ (-σ) * ((pt.2 : ℤ) - 1) := mul_nonneg (by omega) (by omega)
      by_contra hlt1
      have : ρ * (pt.1 - 1) < 0 := mul_neg_of_pos_of_neg hρ (by omega)
      omega
    refine ⟨hj_pos, hi_pos, fun hj_gt => ?_⟩
    have hdiff : ρ * ((pt.2 : ℤ) - pt.1) = (ρ + σ) * ((pt.2 : ℤ) - 1) := by linear_combination -hw
    have hpos_rhs : 0 < (ρ + σ) * ((pt.2 : ℤ) - 1) := mul_pos hsum (by omega)
    by_contra hge
    have : ρ * ((pt.2 : ℤ) - pt.1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hρ) (by omega)
    omega
  have hLF_eq : leadForm ρ σ F = F := leadForm_eq_self_of_isWeightedHomog hF_hom
  obtain ⟨stF, enF, hendF₀⟩ := exists_isFaceEndpoints ρ σ hF_ne
  obtain ⟨pF_st, hpF_st, hstF_eq, pF_en, hpF_en, henF_eq, hy_bndF⟩ :=
    (isFaceEndpoints_iff_yExtremal_of_rho_pos hρ _ _ _).mp hendF₀
  rw [hLF_eq] at hpF_st hpF_en hy_bndF
  have h25 := faceEndpoints_laurentBracket_iff (Or.inl (show ρ ≠ 0 by omega))
    hendF₀ hendP hendP (by rwa [hLF_eq])
  have hstF_11 : stF = (1, 1) := by
    by_cases hcol : CollinearOrigin stF stP
    · exfalso
      unfold CollinearOrigin at hcol
      rw [← hstF_eq] at hcol; dsimp at hcol
      have ⟨hj1, hi1, hlt_fn⟩ := hF_supp_prop pF_st hpF_st
      by_cases hj_eq1 : pF_st.2 = 1
      · have hw := hF_hom pF_st hpF_st; unfold weight at hw
        rw [hj_eq1, Int.natCast_one, mul_one] at hw
        have hi_eq1 : pF_st.1 = 1 := mul_left_cancel₀ (show ρ ≠ 0 by omega) (by linarith [hw])
        rw [hi_eq1, hj_eq1, Int.natCast_one] at hcol
        omega
      · have hlt : pF_st.1 < (pF_st.2 : ℤ) := hlt_fn (by omega)
        have hc1 : pF_st.1 * stP.2 ≤ (pF_st.2 : ℤ) * stP.2 :=
          mul_le_mul_of_nonneg_right (le_of_lt hlt) hstP2_nn
        have hc2 : (pF_st.2 : ℤ) * stP.2 < (pF_st.2 : ℤ) * stP.1 :=
          mul_lt_mul_of_pos_left hst_below (by omega)
        linarith only [hc1, hc2, hcol]
    · have heq := h25.1.mp hcol
      exact Prod.ext (by have := (Prod.mk.inj heq).1; omega)
        (by have := (Prod.mk.inj heq).2; omega)
  -- Derive `laurentBracket (C (m : K) * F) R = R` to apply `not_monomial_of_laurentBracket_eq_right`:
  have hm_pred : m = (m - 1) + 1 := by omega
  have hFR_rel : C (m : K) * laurentBracket F R = R := by
    have h1 : laurentBracket F LP = LP := hFP_br
    rw [hLP_fac, laurentBracket_C_mul_right] at h1
    have h2 : laurentBracket F (R ^ m) = R ^ m :=
      mul_left_cancel₀ (show C cP ≠ (0 : LaurentPolyY K) by
        intro h0; have := congrArg (fun U => U.coeff (0, 0)) h0; simp [C_eq_monom, hcP_ne] at this) h1
    conv_lhs at h2 => rw [hm_pred, laurentBracket_pow_right_nat]
    conv_rhs at h2 => rw [hm_pred, pow_succ]
    rw [← hm_pred] at h2
    have hmul_eq : R ^ (m - 1) * (C (m : K) * laurentBracket F R) = R ^ (m - 1) * R := by
      linear_combination h2
    exact mul_left_cancel₀ (pow_ne_zero (m - 1) hR_ne) hmul_eq
  let F₁ : LaurentPolyY K := C (m : K) * F
  have hmK_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hCm_ne : C (m : K) ≠ (0 : LaurentPolyY K) := by
    intro h0; have := congrArg (fun U => U.coeff (0, 0)) h0; simp [C_eq_monom, hmK_ne] at this
  have hF₁_hom : IsWeightedHomog ρ σ (ρ + σ) F₁ := isWeightedHomog_C_mul (m : K) hF_hom
  have hF₁R_br : laurentBracket F₁ R = R := by
    dsimp [F₁]; rw [laurentBracket_C_mul_left, hFR_rel]
  have hendF₁ : IsFaceEndpoints ρ σ F₁ stF enF := by
    rw [isFaceEndpoints_iff_yExtremal_of_rho_pos hρ _ _ _]
    have hLF₁ : leadForm ρ σ F₁ = F₁ := leadForm_eq_self_of_isWeightedHomog hF₁_hom
    rw [hLF₁]
    have hsupp_eq : F₁.coeff.support = F.coeff.support := by
      ext pt
      simp only [F₁, Finsupp.mem_support_iff, coeff_C_mul, mul_ne_zero_iff]
      exact ⟨fun h => h.2, fun h => ⟨hmK_ne, h⟩⟩
    rw [hsupp_eq]
    exact ⟨pF_st, hpF_st, hstF_eq, pF_en, hpF_en, henF_eq, hy_bndF⟩
  have hstR_ne_enR : ((r' : ℤ), (s' : ℤ)) ≠ ((u : ℤ), (v : ℤ)) := by
    intro heq
    have h1 : (r' : ℤ) = (u : ℤ) := (Prod.mk.inj heq).1
    have h2 : (s' : ℤ) = (v : ℤ) := (Prod.mk.inj heq).2
    omega
  have hstF_ne_enF : stF ≠ enF :=
    not_monomial_of_laurentBracket_eq_right (Or.inl (by omega)) (by omega)
      hF₁_hom hR_hom hF₁R_br hendF₁ hendR hstR_ne_enR
  have henF_ne_11 : enF ≠ (1, 1) := fun h11 => hstF_ne_enF (hstF_11.trans h11.symm)
  have hcol_en : CollinearOrigin enF enP := by
    by_contra hnot
    have heq := h25.2.mp hnot
    exact henF_ne_11 (Prod.ext (by have := (Prod.mk.inj heq).1; omega)
      (by have := (Prod.mk.inj heq).2; omega))
  let f₁ : ℕ := pF_en.1.toNat
  let f₂ : ℕ := pF_en.2
  have hpF_en1 : (f₁ : ℤ) = pF_en.1 := Int.toNat_of_nonneg (hF_poly pF_en hpF_en)
  have henF_nat : enF = ((f₁ : ℤ), (f₂ : ℤ)) := by rw [← henF_eq, hpF_en1]
  have hendF : IsFaceEndpoints ρ σ F (1, 1) (f₁, f₂) := by
    rwa [← hstF_11, ← henF_nat]
  have hwF_en : ρ * ((f₁ : ℤ) - 1) = (-σ) * ((f₂ : ℤ) - 1) := by
    have hw := hF_hom pF_en hpF_en; unfold weight at hw
    rw [← hpF_en1] at hw; dsimp [f₂] at hw ⊢; linear_combination hw
  have hf₂_gt1 : 1 < f₂ := by
    have hge1 : 1 ≤ f₂ := (hF_supp_prop pF_en hpF_en).1
    by_contra hle
    have hf21 : f₂ = 1 := by omega
    rw [hf21, Int.natCast_one, sub_self, mul_zero] at hwF_en
    have hf11 : (f₁ : ℤ) = 1 := by
      have := (mul_eq_zero.mp hwF_en).resolve_left (show ρ ≠ 0 by omega)
      omega
    apply henF_ne_11
    rw [henF_nat, hf11, hf21, Int.natCast_one]
  have hf₁_ge2 : 2 ≤ f₁ := by
    have hpos : 0 < (-σ) * ((f₂ : ℤ) - 1) := mul_pos (by omega) (by omega)
    rw [← hwF_en] at hpos
    have : 0 < (f₁ : ℤ) - 1 := by
      by_contra hle; have : ρ * ((f₁ : ℤ) - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hρ) (by omega); omega
    omega
  have hf₁v_eq : f₁ * v = f₂ * u := by
    unfold CollinearOrigin at hcol_en
    rw [henF_nat, henP_mul] at hcol_en; dsimp at hcol_en
    have hZ : (m : ℤ) * ((f₁ : ℤ) * (v : ℤ)) = (m : ℤ) * ((f₂ : ℤ) * (u : ℤ)) := by
      linear_combination hcol_en
    have hZ' : (f₁ : ℤ) * (v : ℤ) = (f₂ : ℤ) * (u : ℤ) :=
      mul_left_cancel₀ (show (m : ℤ) ≠ 0 by omega) hZ
    exact_mod_cast hZ'
  let b : ℕ := ρ.toNat
  let a : ℕ := (-σ).toNat
  have hbZ : (b : ℤ) = ρ := Int.toNat_of_nonneg (by omega)
  have haZ : (a : ℤ) = -σ := Int.toNat_of_nonneg (by omega)
  have hb_pos : 1 ≤ b := by omega
  have ha_pos : 1 ≤ a := by omega
  have hcop_ba : Nat.Coprime b a := by
    change Nat.gcd b a = 1
    have h1 : Nat.gcd b a = Int.gcd (b : ℤ) (a : ℤ) := rfl
    rw [h1, hbZ, haZ, Int.gcd_neg]; exact hgcd
  let d : ℕ := Nat.gcd (f₁ - 1) (f₂ - 1)
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 => by
    have := (Nat.gcd_eq_zero_iff.mp h0).1; omega
  have hwF_nat : b * (f₁ - 1) = a * (f₂ - 1) := by
    have hZ : (b : ℤ) * (((f₁ - 1 : ℕ) : ℤ)) = (a : ℤ) * (((f₂ - 1 : ℕ) : ℤ)) := by
      have hc1 : ((f₁ - 1 : ℕ) : ℤ) = (f₁ : ℤ) - 1 := by omega
      have hc2 : ((f₂ - 1 : ℕ) : ℤ) = (f₂ : ℤ) - 1 := by omega
      rw [hbZ, haZ, hc1, hc2]; exact hwF_en
    exact_mod_cast hZ
  have hbd_eq : b * d = f₂ - 1 ∧ a * d = f₁ - 1 := by
    let q₁ := (f₁ - 1) / d
    let q₂ := (f₂ - 1) / d
    have hq₁_mul : q₁ * d = f₁ - 1 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have hq₂_mul : q₂ * d = f₂ - 1 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    have hcop_q : Nat.Coprime q₁ q₂ := Nat.coprime_div_gcd_div_gcd hd_pos
    have hba_q : b * q₁ = a * q₂ := by
      apply Nat.eq_of_mul_eq_mul_right hd_pos
      calc (b * q₁) * d = b * (q₁ * d) := by ring
        _ = a * (q₂ * d) := by rw [hq₁_mul, hq₂_mul, hwF_nat]
        _ = (a * q₂) * d := by ring
    have hb_eq_q₂ : b = q₂ := Nat.dvd_antisymm
      (hcop_ba.dvd_of_dvd_mul_left ⟨q₁, by linarith [hba_q]⟩)
      (hcop_q.symm.dvd_of_dvd_mul_left ⟨a, by linarith [hba_q]⟩)
    have ha_eq_q₁ : a = q₁ := Nat.eq_of_mul_eq_mul_left (show 0 < b by omega)
      (by rw [← hb_eq_q₂] at hba_q; linarith [hba_q])
    exact ⟨hb_eq_q₂ ▸ hq₂_mul, ha_eq_q₁ ▸ hq₁_mul⟩
  have hρd_eq : ρ * (d : ℤ) = (f₂ : ℤ) - 1 := by
    have hZ : (b : ℤ) * (d : ℤ) = ((f₂ - 1 : ℕ) : ℤ) := by exact_mod_cast hbd_eq.1
    rw [← hbZ, hZ]; omega
  have hσd_eq : σ * (d : ℤ) = -((f₁ : ℤ) - 1) := by
    have hZ : (a : ℤ) * (d : ℤ) = ((f₁ - 1 : ℕ) : ℤ) := by exact_mod_cast hbd_eq.2
    have hc1 : ((f₁ - 1 : ℕ) : ℤ) = (f₁ : ℤ) - 1 := Int.ofNat_sub (by omega)
    rw [haZ, hc1] at hZ; linarith [hZ]
  have hs'_lt_v : s' < v := by
    have hid : (ρ + σ) * ((v : ℤ) - (s' : ℤ)) =
        ρ * (((v : ℤ) - (u : ℤ)) + ((r' : ℤ) - (s' : ℤ))) := by
      linear_combination hwR_en - hwR_st
    have hpos : 0 < ρ * (((v : ℤ) - (u : ℤ)) + ((r' : ℤ) - (s' : ℤ))) :=
      mul_pos hρ (by omega)
    rw [← hid] at hpos
    have : 0 < (v : ℤ) - (s' : ℤ) := by
      by_contra hle; have : (ρ + σ) * ((v : ℤ) - (s' : ℤ)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hsum) (by omega); omega
    omega
  have hr'_lt_u : r' < u := by
    have hdiff : ρ * ((u : ℤ) - (r' : ℤ)) = (-σ) * ((v : ℤ) - (s' : ℤ)) := by
      linear_combination hwR_en - hwR_st
    have hpos : 0 < (-σ) * ((v : ℤ) - (s' : ℤ)) := mul_pos (by omega) (by omega)
    rw [← hdiff] at hpos
    have : 0 < (u : ℤ) - (r' : ℤ) := by
      by_contra hle; have : ρ * ((u : ℤ) - (r' : ℤ)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hρ) (by omega); omega
    omega
  have hb_dvd_vs : b ∣ (v - s') := by
    have hnat : b * (u - r') = a * (v - s') := by
      have hZ : (b : ℤ) * (((u - r' : ℕ) : ℤ)) = (a : ℤ) * (((v - s' : ℕ) : ℤ)) := by
        have hc1 : ((u - r' : ℕ) : ℤ) = (u : ℤ) - (r' : ℤ) := by omega
        have hc2 : ((v - s' : ℕ) : ℤ) = (v : ℤ) - (s' : ℤ) := by omega
        rw [hbZ, haZ, hc1, hc2]; linear_combination hwR_en - hwR_st
      exact_mod_cast hZ
    exact hcop_ba.dvd_of_dvd_mul_left ⟨u - r', by rw [← hnat, mul_comm]⟩
  let γ : ℕ := (v - s') / b
  have hγ_mul : γ * b = v - s' := Nat.div_mul_cancel hb_dvd_vs
  have hγ_pos : 1 ≤ γ := Nat.pos_of_ne_zero fun hγ0 => by
    rw [hγ0, zero_mul] at hγ_mul; omega
  have hργ_eq : ρ * (γ : ℤ) = (v : ℤ) - (s' : ℤ) := by
    have hZ : (γ : ℤ) * (b : ℤ) = ((v - s' : ℕ) : ℤ) := by exact_mod_cast hγ_mul
    have hsub_vs : ((v - s' : ℕ) : ℤ) = (v : ℤ) - (s' : ℤ) := by omega
    rw [← hbZ]; linarith [hZ, hsub_vs]
  have hu_γ_eq : (u : ℤ) = (r' : ℤ) - σ * (γ : ℤ) := by
    apply mul_left_cancel₀ (show ρ ≠ 0 by omega)
    linear_combination hwR_en - hwR_st + σ * hργ_eq
  have hf₁_lt_u : f₁ < u := by
    have hwR_ge_ρ : ρ ≤ wR := by
      have h1 : wR = ρ * ((r' : ℤ) - (s' : ℤ)) + (ρ + σ) * (s' : ℤ) := by
        rw [← hwR_st]; ring
      have h2 : ρ ≤ ρ * ((r' : ℤ) - (s' : ℤ)) :=
        le_mul_of_one_le_right (le_of_lt hρ) (by omega)
      have h3 : 0 ≤ (ρ + σ) * (s' : ℤ) := mul_nonneg (by omega) (by omega)
      linarith only [h1, h2, h3]
    have hdwR : (d : ℤ) * wR = (v : ℤ) - (u : ℤ) := by
      have hf1vZ : (f₁ : ℤ) * (v : ℤ) = (f₂ : ℤ) * (u : ℤ) := by exact_mod_cast hf₁v_eq
      linear_combination -(d : ℤ) * hwR_en + (u : ℤ) * hρd_eq + (v : ℤ) * hσd_eq - hf1vZ
    have hvu_ge : (f₂ : ℤ) - 1 ≤ (v : ℤ) - (u : ℤ) := by
      have hmul_d : (d : ℤ) * ρ ≤ (d : ℤ) * wR :=
        mul_le_mul_of_nonneg_left hwR_ge_ρ (by omega)
      have hcomm_dr : ρ * (d : ℤ) = (d : ℤ) * ρ := mul_comm _ _
      linarith only [hmul_d, hcomm_dr, hdwR, hρd_eq]
    have hu_ge2 : 2 ≤ u := by omega
    have hf2_lt_v : f₂ < v := by omega
    have hmul_lt : f₁ * v < u * v := by
      rw [hf₁v_eq, mul_comm u v]; exact Nat.mul_lt_mul_of_pos_right hf2_lt_v (by omega)
    exact Nat.lt_of_mul_lt_mul_right hmul_lt
  have hu_ge3 : 3 ≤ u := by omega
  have hgcd_uv_gt1 : 1 < Nat.gcd u v := by
    have hg_pos : 1 ≤ Nat.gcd u v := Nat.pos_of_ne_zero fun h0 => by
      have := (Nat.gcd_eq_zero_iff.mp h0).1; omega
    by_contra hle
    have hcop_uv : Nat.Coprime u v := by change Nat.gcd u v = 1; omega
    have hu_dvd_f₁ : u ∣ f₁ := hcop_uv.dvd_of_dvd_mul_right ⟨f₂, by linarith [hf₁v_eq]⟩
    have := Nat.le_of_dvd (by omega) hu_dvd_f₁
    omega
  -- Step 5: Construct dehomogenized Wronskian polynomials via `dehomogenize_crossing_wronskian_pair`.
  have hf_comp_supp : ∀ k ∈ (dehomX F₁).support, 1 ≤ k ∧ k ≤ 1 + d * b ∧ b ∣ (k - 1) := by
    intro k hk
    obtain ⟨pt, hpt, rfl⟩ := homog_exists_of_mem_dehomX_support hk
    have hptF : pt ∈ F.coeff.support := by
      have hc := Finsupp.mem_support_iff.mp hpt; dsimp [F₁] at hc; rw [coeff_C_mul] at hc
      exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hc)
    have ⟨_, hle2⟩ := hy_bndF pt hptF
    have h1_le : 1 ≤ pt.2 := (hF_supp_prop pt hptF).1
    refine ⟨h1_le, by rw [mul_comm d b, hbd_eq.1]; have : pt.2 ≤ f₂ := hle2; omega, ?_⟩
    have hw := hF_hom pt hptF; unfold weight at hw
    have hp1_pos : 1 ≤ pt.1 := (hF_supp_prop pt hptF).2.1
    let dx : ℕ := (pt.1 - 1).toNat
    have hdxZ : (dx : ℤ) = pt.1 - 1 := Int.toNat_of_nonneg (by omega)
    have hnat : b * dx = a * (pt.2 - 1) := by
      have hZ : (b : ℤ) * (dx : ℤ) = (a : ℤ) * (((pt.2 - 1 : ℕ) : ℤ)) := by
        have hc : ((pt.2 - 1 : ℕ) : ℤ) = (pt.2 : ℤ) - 1 := by omega
        rw [hbZ, haZ, hdxZ, hc]; linarith [hw]
      exact_mod_cast hZ
    exact hcop_ba.dvd_of_dvd_mul_left ⟨dx, by rw [← hnat, mul_comm]⟩
  have hf₂_mem : (dehomX F₁).coeff f₂ ≠ 0 := by
    dsimp [F₁, f₂]
    rw [map_mul, dehomX_C, Polynomial.coeff_C_mul, homog_coeff_dehomX hρ hF_hom hpF_en]
    exact mul_ne_zero hmK_ne (Finsupp.mem_support_iff.mp hpF_en)
  obtain ⟨gBar, hTilde, kap, hwron_pair, hhTilde_deg, hgBar_deg, hkap_sum, hvalid_part, hgen_part⟩ :=
    dehomogenize_crossing_wronskian_pair hρ hsum hd_pos hb_pos hbZ haZ hcop_ba hs'_lt_r'
      hγ_mul hs'_lt_v hbd_eq.1 hR_poly hR_hom hwR_st hs'_mem_r hv_mem_r hr_y_bounds
      hF₁_hom hF₁R_br hf_comp_supp hf₂_mem
  exact ⟨R, F, r', s', u, v, f₁, f₂, d, γ, gBar, hTilde, kap,
    hR_poly, hF_poly, ⟨cP, cQ, hcP_ne, hcQ_ne, hLP_fac, hLQ_fac⟩,
    hendR, hs'_lt_r', hstP_mul, henP_mul, huv_le_B, hB_gcd ▸ huv_le_B,
    hF_hom, hFP_br, hendF, hf₁_ge2, hf₁_lt_u, hu_ge3, hu_lt_v, hgcd_uv_gt1, hf₁v_eq,
    rfl, hd_pos, hρd_eq, hσd_eq, hργ_eq, hu_γ_eq, hwron_pair, hhTilde_deg, hgBar_deg,
    hkap_sum, hvalid_part, hgen_part⟩

/-! #### 4D. Sharp Multi-Root Crossing-Face GCD Bounds, Excluded Sums, Sharpness Witnesses, and Operator-Level Fractional Leaf Rays -/

/-- **All-`d` Closed-Form Crossing-Corner Lower Bound
(`crossing_sharp_multiRoot_arithmetic_bound`)**:
at any diagonal-crossing corner `(u, v)` with collinear Joseph generator endpoint `(f₁, f₂)`
(`2 ≤ f₁ < u`, `u < v`, `f₁ * v = f₂ * u`) and direction `(ρ, σ)` (`0 < ρ`, `σ < 0`, `0 < ρ + σ`)
satisfying `ρ * d = f₂ - 1` and `σ * d = -(f₁ - 1)` (`1 ≤ d`), we have `6 * d + 3 ≤ u + v`, and
whenever `d` is even (`Even d`), `6 * d + 4 ≤ u + v`. -/
theorem crossing_sharp_multiRoot_arithmetic_bound
    {u v f₁ f₂ d : ℕ} {ρ σ : ℤ}
    (hd : 1 ≤ d) (hρ : 0 < ρ) (hσ : σ < 0) (hsum : 0 < ρ + σ)
    (hf₁ : 2 ≤ f₁) (hf₁_lt : f₁ < u) (_huv : u < v) (hcoll : f₁ * v = f₂ * u)
    (hρd : ρ * (d : ℤ) = (f₂ : ℤ) - 1) (hσd : σ * (d : ℤ) = -((f₁ : ℤ) - 1)) :
    6 * d + 3 ≤ u + v ∧ (Even d → 6 * d + 4 ≤ u + v) := by
  let a : ℕ := (-σ).toNat
  let b : ℕ := ρ.toNat
  have haZ : (a : ℤ) = -σ := Int.toNat_of_nonneg (by omega)
  have hbZ : (b : ℤ) = ρ := Int.toNat_of_nonneg (by omega)
  have ha_pos : 1 ≤ a := by omega
  have hab_lt : a + 1 ≤ b := by omega
  have hf₁_eq : f₁ = 1 + d * a := by
    have hZ : (f₁ : ℤ) = 1 + (d : ℤ) * (a : ℤ) := by rw [haZ]; linarith
    exact_mod_cast hZ
  have hf₂_eq : f₂ = 1 + d * b := by
    have hZ : (f₂ : ℤ) = 1 + (d : ℤ) * (b : ℤ) := by rw [hbZ]; linarith
    exact_mod_cast hZ
  let g : ℕ := Nat.gcd f₁ f₂
  have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero fun h0 => by
    have := (Nat.gcd_eq_zero_iff.mp h0).1; omega
  let u₀ : ℕ := f₁ / g
  let v₀ : ℕ := f₂ / g
  have hu₀_mul : u₀ * g = f₁ := Nat.div_mul_cancel (Nat.gcd_dvd_left f₁ f₂)
  have hv₀_mul : v₀ * g = f₂ := Nat.div_mul_cancel (Nat.gcd_dvd_right f₁ f₂)
  have hu₀_pos : 1 ≤ u₀ :=
    Nat.pos_of_ne_zero fun hu0 => by rw [hu0, zero_mul] at hu₀_mul; omega
  have hcop_uv0 : Nat.Coprime u₀ v₀ := Nat.coprime_div_gcd_div_gcd hg_pos
  have hu₀v_eq : u₀ * v = v₀ * u := by
    apply Nat.eq_of_mul_eq_mul_right hg_pos
    calc (u₀ * v) * g = (u₀ * g) * v := by ring
      _ = (v₀ * g) * u := by rw [hu₀_mul, hv₀_mul, hcoll]
      _ = (v₀ * u) * g := by ring
  obtain ⟨t, ht_u⟩ := hcop_uv0.dvd_of_dvd_mul_left ⟨v, by rw [← hu₀v_eq, mul_comm]⟩
  have hv_eq : v = v₀ * t := by
    apply Nat.eq_of_mul_eq_mul_left hu₀_pos
    rw [hu₀v_eq, ht_u]; ring
  have ht_ge : g + 1 ≤ t :=
    Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left (by rw [hu₀_mul, ← ht_u]; exact hf₁_lt))
  have hg_le_ba : g ≤ b - a := by
    have hlin : a * f₂ + (b - a) = b * f₁ := by
      have hZ : (a : ℤ) * (f₂ : ℤ) + ((b : ℤ) - (a : ℤ)) = (b : ℤ) * (f₁ : ℤ) := by
        rw [hf₁_eq, hf₂_eq]; push_cast; ring
      have hba : ((b - a : ℕ) : ℤ) = (b : ℤ) - (a : ℤ) := Int.ofNat_sub (le_of_lt (by omega : a < b))
      rw [← hba] at hZ
      exact_mod_cast hZ
    have hd1 : g ∣ b * f₁ := dvd_mul_of_dvd_right (Nat.gcd_dvd_left f₁ f₂) b
    have hd2 : g ∣ a * f₂ := dvd_mul_of_dvd_right (Nat.gcd_dvd_right f₁ f₂) a
    have hd_sub : g ∣ (b * f₁ - a * f₂) := Nat.dvd_sub hd1 hd2
    have hsub_eq : b * f₁ - a * f₂ = b - a := by omega
    rw [hsub_eq] at hd_sub
    exact Nat.le_of_dvd (by omega) hd_sub
  have hf_sum_ge : 2 + d * (2 + g) ≤ f₁ + f₂ := by
    have hab_ge : 2 + g ≤ a + b := by omega
    have hmul_le : d * (2 + g) ≤ d * (a + b) := Nat.mul_le_mul_left d hab_ge
    rw [hf₁_eq, hf₂_eq]; linarith [hmul_le]
  have hguv_eq : g * (u + v) = (f₁ + f₂) * t := by
    rw [ht_u, hv_eq, ← hu₀_mul, ← hv₀_mul]; ring
  have hguv_ge : (2 + d * (2 + g)) * (g + 1) ≤ g * (u + v) := by
    rw [hguv_eq]; exact Nat.mul_le_mul hf_sum_ge ht_ge
  by_cases hg1 : g = 1
  · rw [hg1] at hguv_ge
    exact ⟨by omega, fun _ => by omega⟩
  · by_cases hg2 : g = 2
    · refine ⟨by rw [hg2] at hguv_ge; omega, fun heven => ?_⟩
      exfalso
      rcases heven with ⟨k, rfl⟩
      have hdvd2 : 2 ∣ f₁ := hg2 ▸ Nat.gcd_dvd_left f₁ f₂
      rcases hdvd2 with ⟨q, hq⟩
      have hrew : f₁ = 1 + 2 * (k * a) := by rw [hf₁_eq]; ring
      rw [hrew] at hq; omega
    · by_cases hg3 : g = 3
      · rw [hg3] at hguv_ge
        refine ⟨by omega, fun heven => ?_⟩
        by_cases hd1 : d = 1
        · exfalso; rcases heven with ⟨k, hk⟩; omega
        · omega
      · have hg4 : 4 ≤ g := by omega
        rcases Nat.exists_eq_add_of_le hg4 with ⟨g', hg_eq⟩
        rcases Nat.exists_eq_add_of_le hd with ⟨d', hd_eq'⟩
        rw [hg_eq] at hguv_ge; rw [hd_eq'] at hguv_ge ⊢
        have hpoly :
            (4 + g') * (6 * (1 + d') + 4) ≤
              (2 + (1 + d') * (2 + (4 + g'))) * (4 + g' + 1) := by
          have h1 : 0 ≤ d' * (g' * g') := Nat.zero_le _
          have h2 : 0 ≤ d' * g' := Nat.zero_le _
          have h3 : 0 ≤ g' * g' := Nat.zero_le _
          linarith
        have htot : (4 + g') * (6 * (1 + d') + 4) ≤ (4 + g') * (u + v) :=
          le_trans hpoly hguv_ge
        have hge4 : 6 * (1 + d') + 4 ≤ u + v :=
          Nat.le_of_mul_le_mul_left htot (by omega)
        exact ⟨by omega, fun _ => hge4⟩

/-- **Sharp Universal Multi-Root Crossing-Face GCD Bound on `WeylAlgebra 1 K`
(`weylAlgebra_crossing_sharp_multiRoot_bound`)**:
for every characteristic-zero field `K`, every pair `P0, Q0 : WeylAlgebra 1 K` with
`Q0 * P0 - P0 * Q0 = 1`, `weylTotalDeg P0 = m * B`, `weylTotalDeg Q0 = n * B` (`2 ≤ m`, `2 ≤ n`,
`Nat.Coprime m n`), and every diagonal-crossing face `(ρ, σ)` of `P0`, the reduced corner `(u, v)`
and Joseph generator multiplicity `d = Nat.gcd (f₁ - 1) (f₂ - 1) ≥ 1` satisfy
`6 * d + 3 ≤ u + v ≤ Nat.gcd (weylTotalDeg P0) (weylTotalDeg Q0)` (and `6 * d + 4 ≤ u + v ≤ B`
whenever `Even d`). -/
theorem weylAlgebra_crossing_sharp_multiRoot_bound
    {K : Type*} [Field K] [CharZero K]
    {P0 Q0 : WeylAlgebra 1 K} (hcomm : Q0 * P0 - P0 * Q0 = 1)
    {m n B : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hcop : Nat.Coprime m n)
    (hdegP : weylTotalDeg P0 = m * B) (hdegQ : weylTotalDeg Q0 = n * B)
    {ρ σ : ℤ} (hρ : 0 < ρ) (hσ : σ < 0) (hsum : 0 < ρ + σ) (hgcd : Int.gcd ρ σ = 1)
    (hprop : (n : ℤ) * vWeight ρ σ (weylSym1 P0) = (m : ℤ) * vWeight ρ σ (weylSym1 Q0))
    {stP enP : ℤ × ℤ} (hendP : IsFaceEndpoints ρ σ (weylSym1 P0) stP enP)
    (hst_below : stP.2 < stP.1) (hen_above : enP.1 < enP.2) :
    ∃ (R F : LaurentPolyY K) (r' s' u v f₁ f₂ d : ℕ),
      IsFaceEndpoints ρ σ R (r', s') (u, v) ∧
      enP = (((m * u : ℕ) : ℤ), ((m * v : ℕ) : ℤ)) ∧
      IsFaceEndpoints ρ σ F (1, 1) (f₁, f₂) ∧
      d = Nat.gcd (f₁ - 1) (f₂ - 1) ∧ 1 ≤ d ∧
      6 * d + 3 ≤ u + v ∧
      u + v ≤ Nat.gcd (weylTotalDeg P0) (weylTotalDeg Q0) ∧
      (Even d → 6 * d + 4 ≤ u + v ∧ 6 * d + 4 ≤ Nat.gcd (weylTotalDeg P0) (weylTotalDeg Q0)) := by
  obtain ⟨_, R, F, r', s', u, v, f₁, f₂, d, _, _, _, _,
      _, _, _, hendR, _, _, henP_mul, _, huv_gcd, _, _, hendF,
      hf₁_ge2, hf₁_lt_u, _, hu_lt_v, _, hf₁v_eq, hd_eq, hd_pos, hρd_eq, hσd_eq, _⟩ :=
    weylAlgebra_crossing_face_wronskian_reduction hcomm hm hn hcop hdegP hdegQ
      hρ hσ hsum hgcd hprop hendP hst_below hen_above
  obtain ⟨hodd_bnd, heven_bnd⟩ :=
    crossing_sharp_multiRoot_arithmetic_bound hd_pos hρ hσ hsum hf₁_ge2 hf₁_lt_u hu_lt_v
      hf₁v_eq hρd_eq hσd_eq
  exact ⟨R, F, r', s', u, v, f₁, f₂, d, hendR, henP_mul, hendF, hd_eq, hd_pos,
    hodd_bnd, huv_gcd, fun hev => ⟨heven_bnd hev, le_trans (heven_bnd hev) huv_gcd⟩⟩

/-- Fuel-free finite multi-root residue-partition check at root count `d` and degree `γ`. -/
def validPartitionAtDimBool (wR wF negLhs : ℤ) (d γ : ℕ) : Bool :=
  if d = 0 then false
  else if d = 1 then
    decide (wR - wF * (γ : ℤ) = -negLhs ∧ wF * (γ : ℤ) ≠ wR)
  else if d = 2 then
    (List.range (γ + 1)).any fun k0 =>
      let k1 := γ - k0
      decide (2 * wR - wF * (γ : ℤ) = -negLhs ∧
        wF * (k0 : ℤ) ≠ wR ∧ wF * (k1 : ℤ) ≠ wR ∧
        wR - wF * (k0 : ℤ) ≠ -negLhs ∧ wR - wF * (k1 : ℤ) ≠ -negLhs)
  else if d = 3 then
    (List.range (γ + 1)).any fun k0 =>
      (List.range (γ - k0 + 1)).any fun k1 =>
        let k2 := γ - k0 - k1
        decide (3 * wR - wF * (γ : ℤ) = -negLhs ∧
          wF * (k0 : ℤ) ≠ wR ∧ wF * (k1 : ℤ) ≠ wR ∧ wF * (k2 : ℤ) ≠ wR ∧
          ¬ (wR - wF * (k0 : ℤ) = -negLhs ∧ wR - wF * (k1 : ℤ) = -negLhs) ∧
          ¬ (wR - wF * (k0 : ℤ) = -negLhs ∧ wR - wF * (k2 : ℤ) = -negLhs) ∧
          ¬ (wR - wF * (k1 : ℤ) = -negLhs ∧ wR - wF * (k2 : ℤ) = -negLhs))
  else true

private theorem validPartitionAtDimBool_eq_true_of_valid
    {ρ σ rPrime sPrime : ℤ} {d γ : ℕ} {kap : Fin d → ℕ}
    (hsum_kap : (∑ j : Fin d, kap j) = γ)
    (hP : ValidMultiRootPartition ρ σ rPrime sPrime d kap) :
    validPartitionAtDimBool (ρ * rPrime + σ * sPrime) (ρ + σ) (rPrime - sPrime) d γ = true := by
  let wR := ρ * rPrime + σ * sPrime
  let wF := ρ + σ
  let negLhs := rPrime - sPrime
  have hd_pos := hP.d_pos
  unfold validPartitionAtDimBool
  by_cases hd1 : d = 1
  · subst hd1
    simp only [one_ne_zero, ↓reduceIte, decide_eq_true_eq]
    rw [Fin.sum_univ_one] at hsum_kap
    have hres := hP.residue_sum
    rw [Fin.sum_univ_one, hsum_kap] at hres
    have hnz := hP.residue_ne_zero 0
    rw [hsum_kap] at hnz
    exact ⟨hres, hnz⟩
  · by_cases hd2 : d = 2
    · subst hd2
      simp only [OfNat.ofNat_ne_zero, (by decide : (2 : ℕ) ≠ 1), ↓reduceIte, List.any_eq_true,
        List.mem_range, decide_eq_true_eq]
      rw [Fin.sum_univ_two] at hsum_kap
      refine ⟨kap 0, by omega, ?_⟩
      have hk1 : γ - kap 0 = kap 1 := by omega
      rw [hk1]
      have hres := hP.residue_sum
      rw [Fin.sum_univ_two] at hres
      have hres' : 2 * wR - wF * (γ : ℤ) = -negLhs := by
        have hγZ : (γ : ℤ) = (kap 0 : ℤ) + (kap 1 : ℤ) := by exact_mod_cast hsum_kap.symm
        rw [hγZ]; dsimp [wR, wF, negLhs] at hres ⊢; linarith
      exact ⟨hres', hP.residue_ne_zero 0, hP.residue_ne_zero 1,
        hP.two_root_no_minus_one rfl 0, hP.two_root_no_minus_one rfl 1⟩
    · by_cases hd3 : d = 3
      · subst hd3
        simp only [OfNat.ofNat_ne_zero, (by decide : (3 : ℕ) ≠ 1), (by decide : (3 : ℕ) ≠ 2),
          ↓reduceIte, List.any_eq_true, List.mem_range, decide_eq_true_eq]
        rw [Fin.sum_univ_three] at hsum_kap
        refine ⟨kap 0, by omega, kap 1, by omega, ?_⟩
        have hk2 : γ - kap 0 - kap 1 = kap 2 := by omega
        rw [hk2]
        have hres := hP.residue_sum
        rw [Fin.sum_univ_three] at hres
        have hres' : 3 * wR - wF * (γ : ℤ) = -negLhs := by
          have hγZ : (γ : ℤ) = (kap 0 : ℤ) + (kap 1 : ℤ) + (kap 2 : ℤ) := by
            exact_mod_cast hsum_kap.symm
          rw [hγZ]; dsimp [wR, wF, negLhs] at hres ⊢; linarith
        exact ⟨hres', hP.residue_ne_zero 0, hP.residue_ne_zero 1, hP.residue_ne_zero 2,
          hP.three_root_no_double_minus_one rfl 0 1 (by decide),
          hP.three_root_no_double_minus_one rfl 0 2 (by decide),
          hP.three_root_no_double_minus_one rfl 1 2 (by decide)⟩
      · have hd0 : d ≠ 0 := by omega
        simp [hd0, hd1, hd2, hd3]

/-- Fuel-free finite decision function testing whether a crossing-corner sum `s = u + v` admits any
geometric and multi-root Wronskian candidate with `dMin ≤ d = Nat.gcd (f₁ - 1) (f₂ - 1)`. -/
def hasValidCrossingAtSumBool (dMin s : ℕ) : Bool :=
  (List.range s).any fun u =>
    let v := s - u
    if 3 ≤ u ∧ u < v ∧ 1 < Nat.gcd u v then
      (List.range u).any fun f₁ =>
        if 2 ≤ f₁ ∧ (f₁ * v) % u = 0 then
          let f₂ := (f₁ * v) / u
          let d := Nat.gcd (f₁ - 1) (f₂ - 1)
          let b := (f₂ - 1) / d
          let a := (f₁ - 1) / d
          if dMin ≤ d ∧ 1 ≤ b ∧ a < b then
            (List.range u).any fun s' =>
              if s' < v ∧ (v - s') % b = 0 then
                let γ := (v - s') / b
                if a * γ < u then
                  let r' := u - a * γ
                  if s' < r' then
                    validPartitionAtDimBool
                      ((b : ℤ) * (r' : ℤ) - (a : ℤ) * (s' : ℤ))
                      ((b : ℤ) - (a : ℤ))
                      ((r' : ℤ) - (s' : ℤ)) d γ
                  else false
                else false
              else false
          else false
        else false
    else false

private theorem hasValidCrossingAtSumBool_eq_true_of_crossing
    {r' s' u v f₁ f₂ d γ dMin : ℕ} {ρ σ : ℤ} {kap : Fin d → ℕ}
    (hdMin : dMin ≤ d) (hρ : 0 < ρ) (hσ : σ < 0) (hsum : 0 < ρ + σ)
    (hs'_lt_r' : s' < r') (hf₁_ge2 : 2 ≤ f₁) (hf₁_lt_u : f₁ < u)
    (hu_ge3 : 3 ≤ u) (hu_lt_v : u < v) (hgcd_uv : 1 < Nat.gcd u v)
    (hf₁v_eq : f₁ * v = f₂ * u) (hd_eq : d = Nat.gcd (f₁ - 1) (f₂ - 1)) (hd_pos : 1 ≤ d)
    (hρd : ρ * (d : ℤ) = (f₂ : ℤ) - 1) (hσd : σ * (d : ℤ) = -((f₁ : ℤ) - 1))
    (hργ : ρ * (γ : ℤ) = (v : ℤ) - (s' : ℤ)) (hu_γ : (u : ℤ) = (r' : ℤ) - σ * (γ : ℤ))
    (hkap_sum : (∑ j : Fin d, kap j) = γ)
    (hvalid : ValidMultiRootPartition ρ σ (r' : ℤ) (s' : ℤ) d kap) :
    hasValidCrossingAtSumBool dMin (u + v) = true := by
  unfold hasValidCrossingAtSumBool
  rw [List.any_eq_true]
  refine ⟨u, List.mem_range.mpr (by omega), ?_⟩
  have hv_sub : u + v - u = v := Nat.add_sub_cancel_left u v
  simp only [hv_sub, hu_ge3, hu_lt_v, hgcd_uv, and_self, ↓reduceIte, List.any_eq_true]
  have hf₁v_mod : (f₁ * v) % u = 0 := by rw [hf₁v_eq, Nat.mul_mod_left]
  have hf₂_div : (f₁ * v) / u = f₂ := by rw [hf₁v_eq, Nat.mul_div_left _ (by omega)]
  refine ⟨f₁, List.mem_range.mpr hf₁_lt_u, ?_⟩
  simp only [hf₁_ge2, hf₁v_mod, and_self, ↓reduceIte, hf₂_div, ← hd_eq]
  let b : ℕ := (f₂ - 1) / d
  let a : ℕ := (f₁ - 1) / d
  have hbZ : (b : ℤ) = ρ := by
    have hmul : b * d = f₂ - 1 := Nat.div_mul_cancel (hd_eq ▸ Nat.gcd_dvd_right _ _)
    have hZ : (b : ℤ) * (d : ℤ) = (f₂ : ℤ) - 1 := by
      have : ((f₂ - 1 : ℕ) : ℤ) = (f₂ : ℤ) - 1 := by
        have hf₂_pos : 1 ≤ f₂ := by nlinarith [hf₁v_eq, hf₁_ge2, hu_lt_v]
        omega
      rw [← this]; exact_mod_cast hmul
    exact mul_right_cancel₀ (show (d : ℤ) ≠ 0 by omega) (hZ.trans hρd.symm)
  have haZ : (a : ℤ) = -σ := by
    have hmul : a * d = f₁ - 1 := Nat.div_mul_cancel (hd_eq ▸ Nat.gcd_dvd_left _ _)
    have hZ : (a : ℤ) * (d : ℤ) = (f₁ : ℤ) - 1 := by
      have : ((f₁ - 1 : ℕ) : ℤ) = (f₁ : ℤ) - 1 := by omega
      rw [← this]; exact_mod_cast hmul
    exact mul_right_cancel₀ (show (d : ℤ) ≠ 0 by omega) (by linarith [hZ, hσd])
  have hb_pos : 1 ≤ b := by omega
  have hab_lt : a < b := by omega
  change (if dMin ≤ d ∧ 1 ≤ b ∧ a < b then _ else false) = true
  simp only [hdMin, hb_pos, hab_lt, and_self, ↓reduceIte, List.any_eq_true]
  have hs'_lt_u : s' < u := by
    have h1 : 0 ≤ (-σ) * (γ : ℤ) := mul_nonneg (by omega) (Int.natCast_nonneg γ)
    have h2 : (s' : ℤ) < (u : ℤ) := by linarith [h1, hu_γ, show (s' : ℤ) < (r' : ℤ) by omega]
    exact_mod_cast h2
  have hs'_lt_v : s' < v := by omega
  have hvs_nat : v - s' = b * γ := by
    have hZ : ((v - s' : ℕ) : ℤ) = (b : ℤ) * (γ : ℤ) := by
      rw [hbZ, hργ]; omega
    exact_mod_cast hZ
  have hvs_mod : (v - s') % b = 0 := by rw [hvs_nat, Nat.mul_mod_right]
  have hvs_div : (v - s') / b = γ := by rw [hvs_nat, Nat.mul_div_right _ (by omega)]
  have haγ_eq : r' + a * γ = u := by
    have hZ : (r' : ℤ) + (a : ℤ) * (γ : ℤ) = (u : ℤ) := by rw [haZ]; linarith [hu_γ]
    exact_mod_cast hZ
  have haγ_lt : a * γ < u := by omega
  have hr'_sub : u - a * γ = r' := by omega
  refine ⟨s', List.mem_range.mpr hs'_lt_u, ?_⟩
  change (if s' < v ∧ (v - s') % b = 0 then
    if a * ((v - s') / b) < u then
      if s' < u - a * ((v - s') / b) then
        validPartitionAtDimBool
          ((b : ℤ) * ((u - a * ((v - s') / b) : ℕ) : ℤ) - (a : ℤ) * (s' : ℤ))
          ((b : ℤ) - (a : ℤ)) (((u - a * ((v - s') / b) : ℕ) : ℤ) - (s' : ℤ)) d ((v - s') / b)
      else false
    else false
  else false) = true
  simp only [hs'_lt_v, hvs_mod, and_self, ↓reduceIte, hvs_div, haγ_lt, hr'_sub, hs'_lt_r']
  have hwR_eq : (b : ℤ) * (r' : ℤ) - (a : ℤ) * (s' : ℤ) = ρ * (r' : ℤ) + σ * (s' : ℤ) := by
    rw [hbZ, haZ]; ring
  have hwF_eq : (b : ℤ) - (a : ℤ) = ρ + σ := by rw [hbZ, haZ]; ring
  rw [hwR_eq, hwF_eq]
  exact validPartitionAtDimBool_eq_true_of_valid hkap_sum hvalid

private theorem excluded_sums_d1_cert :
    ([6, 7, 8, 11, 12, 13, 14, 17, 19, 23, 26, 29, 31] : List ℕ).all
      (fun s => !hasValidCrossingAtSumBool 1 s) = true := by decide

private theorem excluded_sums_d2_cert :
    ([15, 17, 18, 19, 20, 23, 26, 27, 29, 31] : List ℕ).all
      (fun s => !hasValidCrossingAtSumBool 2 s) = true := by decide

private theorem excluded_sums_d3_cert :
    ([23, 24, 26, 27, 29, 30, 31, 32] : List ℕ).all
      (fun s => !hasValidCrossingAtSumBool 3 s) = true := by decide

private theorem excluded_sums_d4_cert :
    ([27, 29, 30, 31, 32, 35] : List ℕ).all
      (fun s => !hasValidCrossingAtSumBool 4 s) = true := by decide

/-- **Operator-Level All-`d` Crossing-Sum Exclusion Theorem (`weylAlgebra_crossing_sum_excluded_13_values`)**:
for every characteristic-zero field `K`, every `P0, Q0 : WeylAlgebra 1 K` (`Q0 * P0 - P0 * Q0 = 1`)
with `weylTotalDeg P0 = m * B`, `weylTotalDeg Q0 = n * B` (`2 ≤ m, 2 ≤ n, Nat.Coprime m n`), and
every diagonal-crossing face `(ρ, σ)` (`d ≥ 1`), the reduced crossing-corner sum `u + v` never
lies in `{6, 7, 8, 11, 12, 13, 14, 17, 19, 23, 26, 29, 31}`. -/
theorem weylAlgebra_crossing_sum_excluded_13_values
    {K : Type*} [Field K] [CharZero K]
    {P0 Q0 : WeylAlgebra 1 K} (hcomm : Q0 * P0 - P0 * Q0 = 1)
    {m n B : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hcop : Nat.Coprime m n)
    (hdegP : weylTotalDeg P0 = m * B) (hdegQ : weylTotalDeg Q0 = n * B)
    {ρ σ : ℤ} (hρ : 0 < ρ) (hσ : σ < 0) (hsum : 0 < ρ + σ) (hgcd : Int.gcd ρ σ = 1)
    (hprop : (n : ℤ) * vWeight ρ σ (weylSym1 P0) = (m : ℤ) * vWeight ρ σ (weylSym1 Q0))
    {stP enP : ℤ × ℤ} (hendP : IsFaceEndpoints ρ σ (weylSym1 P0) stP enP)
    (hst_below : stP.2 < stP.1) (hen_above : enP.1 < enP.2) :
    ∃ (R : LaurentPolyY K) (r' s' u v : ℕ),
      IsFaceEndpoints ρ σ R (r', s') (u, v) ∧
      enP = (((m * u : ℕ) : ℤ), ((m * v : ℕ) : ℤ)) ∧
      u + v ≤ Nat.gcd (weylTotalDeg P0) (weylTotalDeg Q0) ∧
      u + v ∉ ({6, 7, 8, 11, 12, 13, 14, 17, 19, 23, 26, 29, 31} : Finset ℕ) := by
  obtain ⟨_, R, _, r', s', u, v, f₁, f₂, d, γ, _, _, kap,
      _, _, _, hendR, hs'_lt_r', _, henP_mul, _, huv_gcd, _, _, _,
      hf₁_ge2, hf₁_lt_u, hu_ge3, hu_lt_v, hgcd_uv, hf₁v_eq, hd_eq, hd_pos,
      hρd_eq, hσd_eq, hργ_eq, hu_γ_eq, _, _, _, hkap_sum, hvalid, _⟩ :=
    weylAlgebra_crossing_face_wronskian_reduction hcomm hm hn hcop hdegP hdegQ
      hρ hσ hsum hgcd hprop hendP hst_below hen_above
  have htrue :=
    hasValidCrossingAtSumBool_eq_true_of_crossing hd_pos hρ hσ hsum hs'_lt_r'
      hf₁_ge2 hf₁_lt_u hu_ge3 hu_lt_v hgcd_uv hf₁v_eq hd_eq hd_pos hρd_eq hσd_eq
      hργ_eq hu_γ_eq hkap_sum hvalid
  refine ⟨R, r', s', u, v, hendR, henP_mul, huv_gcd, fun hmem => ?_⟩
  have hmem_list : u + v ∈ ([6, 7, 8, 11, 12, 13, 14, 17, 19, 23, 26, 29, 31] : List ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hmem
  have hfalse := List.all_eq_true.mp excluded_sums_d1_cert (u + v) hmem_list
  rw [htrue] at hfalse; simp at hfalse

/-- **Operator-Level Multi-Root (`d ≥ 2`, `3`, `4`) Crossing-Face GCD Degree Bounds on
`WeylAlgebra 1 K` (`weylAlgebra_multiRoot_crossing_gcd_bounds`)**:
for every characteristic-zero field `K`, every `P0, Q0 : WeylAlgebra 1 K` (`Q0 * P0 - P0 * Q0 = 1`)
with `weylTotalDeg P0 = m * B`, `weylTotalDeg Q0 = n * B` (`2 ≤ m, 2 ≤ n, Nat.Coprime m n`), and
every diagonal-crossing face `(ρ, σ)` with Joseph generator multiplicity `d = Nat.gcd (f₁ - 1) (f₂ - 1)`:
- whenever `2 ≤ d` (the multi-root regime beyond Guccione–Guccione–Valqui Prop. 7.3(6)):
  `15 < u + v`, `15 < Nat.gcd (weylTotalDeg P0) (weylTotalDeg Q0)`, and
  `u + v ∉ {17, 18, 19, 20, 23, 26, 27, 29, 31}`;
- whenever `3 ≤ d`:
  `20 < u + v`, `20 < Nat.gcd (weylTotalDeg P0) (weylTotalDeg Q0)`, and
  `u + v ∉ {23, 24, 26, 27, 29, 30, 31, 32}`;
- whenever `4 ≤ d`:
  `27 < u + v`, `27 < Nat.gcd (weylTotalDeg P0) (weylTotalDeg Q0)`, and
  `u + v ∉ {29, 30, 31, 32, 35}`. -/
theorem weylAlgebra_multiRoot_crossing_gcd_bounds
    {K : Type*} [Field K] [CharZero K]
    {P0 Q0 : WeylAlgebra 1 K} (hcomm : Q0 * P0 - P0 * Q0 = 1)
    {m n B : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hcop : Nat.Coprime m n)
    (hdegP : weylTotalDeg P0 = m * B) (hdegQ : weylTotalDeg Q0 = n * B)
    {ρ σ : ℤ} (hρ : 0 < ρ) (hσ : σ < 0) (hsum : 0 < ρ + σ) (hgcd : Int.gcd ρ σ = 1)
    (hprop : (n : ℤ) * vWeight ρ σ (weylSym1 P0) = (m : ℤ) * vWeight ρ σ (weylSym1 Q0))
    {stP enP : ℤ × ℤ} (hendP : IsFaceEndpoints ρ σ (weylSym1 P0) stP enP)
    (hst_below : stP.2 < stP.1) (hen_above : enP.1 < enP.2) :
    ∃ (R F : LaurentPolyY K) (r' s' u v f₁ f₂ d : ℕ),
      IsFaceEndpoints ρ σ R (r', s') (u, v) ∧
      enP = (((m * u : ℕ) : ℤ), ((m * v : ℕ) : ℤ)) ∧
      IsFaceEndpoints ρ σ F (1, 1) (f₁, f₂) ∧
      d = Nat.gcd (f₁ - 1) (f₂ - 1) ∧ 1 ≤ d ∧
      6 * d + 3 ≤ u + v ∧
      u + v ≤ Nat.gcd (weylTotalDeg P0) (weylTotalDeg Q0) ∧
      (Even d → 6 * d + 4 ≤ u + v ∧ 6 * d + 4 ≤ Nat.gcd (weylTotalDeg P0) (weylTotalDeg Q0)) ∧
      u + v ∉ ({6, 7, 8, 11, 12, 13, 14, 17, 19, 23, 26, 29, 31} : Finset ℕ) ∧
      (2 ≤ d →
        15 < u + v ∧ 15 < Nat.gcd (weylTotalDeg P0) (weylTotalDeg Q0) ∧
        u + v ∉ ({17, 18, 19, 20, 23, 26, 27, 29, 31} : Finset ℕ)) ∧
      (3 ≤ d →
        20 < u + v ∧ 20 < Nat.gcd (weylTotalDeg P0) (weylTotalDeg Q0) ∧
        u + v ∉ ({23, 24, 26, 27, 29, 30, 31, 32} : Finset ℕ)) ∧
      (4 ≤ d →
        27 < u + v ∧ 27 < Nat.gcd (weylTotalDeg P0) (weylTotalDeg Q0) ∧
        u + v ∉ ({29, 30, 31, 32, 35} : Finset ℕ)) := by
  obtain ⟨_, R, F, r', s', u, v, f₁, f₂, d, γ, _, _, kap,
      _, _, _, hendR, hs'_lt_r', _, henP_mul, _, huv_gcd, _, _, hendF,
      hf₁_ge2, hf₁_lt_u, hu_ge3, hu_lt_v, hgcd_uv, hf₁v_eq, hd_eq, hd_pos,
      hρd_eq, hσd_eq, hργ_eq, hu_γ_eq, _, _, _, hkap_sum, hvalid, _⟩ :=
    weylAlgebra_crossing_face_wronskian_reduction hcomm hm hn hcop hdegP hdegQ
      hρ hσ hsum hgcd hprop hendP hst_below hen_above
  obtain ⟨hodd_bnd, heven_bnd⟩ :=
    crossing_sharp_multiRoot_arithmetic_bound hd_pos hρ hσ hsum hf₁_ge2 hf₁_lt_u hu_lt_v
      hf₁v_eq hρd_eq hσd_eq
  have ht1 :=
    hasValidCrossingAtSumBool_eq_true_of_crossing hd_pos hρ hσ hsum hs'_lt_r'
      hf₁_ge2 hf₁_lt_u hu_ge3 hu_lt_v hgcd_uv hf₁v_eq hd_eq hd_pos hρd_eq hσd_eq
      hργ_eq hu_γ_eq hkap_sum hvalid
  have hexcl1 : u + v ∉ ({6, 7, 8, 11, 12, 13, 14, 17, 19, 23, 26, 29, 31} : Finset ℕ) := by
    intro hmem
    have hmem_list : u + v ∈ ([6, 7, 8, 11, 12, 13, 14, 17, 19, 23, 26, 29, 31] : List ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hmem
    have hf := List.all_eq_true.mp excluded_sums_d1_cert (u + v) hmem_list
    rw [ht1] at hf; simp at hf
  refine ⟨R, F, r', s', u, v, f₁, f₂, d, hendR, henP_mul, hendF, hd_eq, hd_pos,
    hodd_bnd, huv_gcd, fun hev => ⟨heven_bnd hev, le_trans (heven_bnd hev) huv_gcd⟩,
    hexcl1, ?_, ?_, ?_⟩
  · intro hd2
    have ht2 :=
      hasValidCrossingAtSumBool_eq_true_of_crossing hd2 hρ hσ hsum hs'_lt_r'
        hf₁_ge2 hf₁_lt_u hu_ge3 hu_lt_v hgcd_uv hf₁v_eq hd_eq hd_pos hρd_eq hσd_eq
        hργ_eq hu_γ_eq hkap_sum hvalid
    have hne15 : u + v ≠ 15 := fun h15 => by
      have hf := List.all_eq_true.mp excluded_sums_d2_cert 15 (by simp)
      rw [← h15, ht2] at hf; simp at hf
    have hgt15 : 15 < u + v := by omega
    refine ⟨hgt15, lt_of_lt_of_le hgt15 huv_gcd, fun hmem => ?_⟩
    have hmem_list : u + v ∈ ([15, 17, 18, 19, 20, 23, 26, 27, 29, 31] : List ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact Or.inr hmem
    have hf := List.all_eq_true.mp excluded_sums_d2_cert (u + v) hmem_list
    rw [ht2] at hf; simp at hf
  · intro hd3
    have ht3 :=
      hasValidCrossingAtSumBool_eq_true_of_crossing hd3 hρ hσ hsum hs'_lt_r'
        hf₁_ge2 hf₁_lt_u hu_ge3 hu_lt_v hgcd_uv hf₁v_eq hd_eq hd_pos hρd_eq hσd_eq
        hργ_eq hu_γ_eq hkap_sum hvalid
    have hgt20 : 20 < u + v := by omega
    refine ⟨hgt20, lt_of_lt_of_le hgt20 huv_gcd, fun hmem => ?_⟩
    have hmem_list : u + v ∈ ([23, 24, 26, 27, 29, 30, 31, 32] : List ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hmem
    have hf := List.all_eq_true.mp excluded_sums_d3_cert (u + v) hmem_list
    rw [ht3] at hf; simp at hf
  · intro hd4
    have ht4 :=
      hasValidCrossingAtSumBool_eq_true_of_crossing hd4 hρ hσ hsum hs'_lt_r'
        hf₁_ge2 hf₁_lt_u hu_ge3 hu_lt_v hgcd_uv hf₁v_eq hd_eq hd_pos hρd_eq hσd_eq
        hργ_eq hu_γ_eq hkap_sum hvalid
    have hne27 : u + v ≠ 27 := fun h27 => by
      have hf := List.all_eq_true.mp excluded_sums_d4_cert 27 (by simp)
      rw [← h27, ht4] at hf; simp at hf
    have hgt27 : 27 < u + v := by omega
    refine ⟨hgt27, lt_of_lt_of_le hgt27 huv_gcd, fun hmem => ?_⟩
    have hmem_list : u + v ∈ ([27, 29, 30, 31, 32, 35] : List ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact Or.inr hmem
    have hf := List.all_eq_true.mp excluded_sums_d4_cert (u + v) hmem_list
    rw [ht4] at hf; simp at hf

/-- **Explicit Sharpness Witness at `d = 2, u + v = 16`
(`crossing_wronskian_sharpness_witness_sum_16`)**:
over every characteristic-zero field `K`, the explicit polynomials
`gBar(X) = (1 - 2 X)^2 (1 - X)` (`deg = 3 = (12 - 0) / 4`) and
`hTilde(X) = (1 - 2 X)(1 - X)` (`deg = 2 = gcd(3 - 1, 9 - 1)`) solve
`IsReducedWronskianPair 4 (-1) 1 0 gBar hTilde` corresponding to `(u, v) = (4, 12)` (`u + v = 16`),
certifying sharpness of the multi-root lower bound `15 < u + v` for `2 ≤ d`. -/
theorem crossing_wronskian_sharpness_witness_sum_16 {K : Type*} [Field K] [CharZero K] :
    ∃ gBar hTilde : Polynomial K,
      IsReducedWronskianPair 4 (-1) 1 0 gBar hTilde ∧
      hTilde.natDegree = 2 ∧ gBar.natDegree = 3 := by
  let l2 := linearRootFactor (2 : K)
  let l1 := linearRootFactor (1 : K)
  have h2_ne : (2 : K) ≠ 0 := two_ne_zero
  have h1_ne : (1 : K) ≠ 0 := one_ne_zero
  have hl2_deg : l2.natDegree = 1 := natDegree_linearRootFactor h2_ne
  have hl1_deg : l1.natDegree = 1 := natDegree_linearRootFactor h1_ne
  have hl2_ev0 : l2.eval 0 = 1 := by dsimp [l2]; unfold linearRootFactor; simp
  have hl1_ev0 : l1.eval 0 = 1 := by dsimp [l1]; unfold linearRootFactor; simp
  have hl2_ne : l2 ≠ 0 := fun h0 => by simp [h0] at hl2_ev0
  have hl1_ne : l1 ≠ 0 := fun h0 => by simp [h0] at hl1_ev0
  refine ⟨l2 ^ 2 * l1, l2 * l1, ?_, ?_, ?_⟩
  · refine
      { sum_pos := by omega
        diff_pos := by omega
        gBar_eval_zero_ne := by simp [hl2_ev0, hl1_ev0]
        hTilde_eval_zero := by simp [hl2_ev0, hl1_ev0]
        wronskian_eq := ?_ }
    dsimp [l2, l1]; unfold linearRootFactor
    simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
      Polynomial.derivative_one, Polynomial.derivative_X, Polynomial.derivative_C]
    push_cast
    simp only [map_one, map_ofNat]
    ring
  · rw [Polynomial.natDegree_mul hl2_ne hl1_ne, hl2_deg, hl1_deg]
  · rw [Polynomial.natDegree_mul (pow_ne_zero 2 hl2_ne) hl1_ne, Polynomial.natDegree_pow,
      hl2_deg, hl1_deg]

/-- **Explicit Sharpness Witness at `d = 3, u + v = 21`
(`crossing_wronskian_sharpness_witness_sum_21`)**:
over every characteristic-zero field `K`, the explicit polynomials
`gBar(X) = (1 - 3 X)^3 (1 - 3 X + 3 X^2)` (`deg = 5 = (15 - 0) / 3`) and
`hTilde(X) = (1 - 3 X)(1 - 3 X + 3 X^2)` (`deg = 3 = gcd(4 - 1, 10 - 1)`) solve
`IsReducedWronskianPair 3 (-1) 1 0 gBar hTilde` corresponding to `(u, v) = (6, 15)` (`u + v = 21`),
certifying sharpness of the three-root lower bound `20 < u + v` for `3 ≤ d`. -/
theorem crossing_wronskian_sharpness_witness_sum_21 {K : Type*} [Field K] [CharZero K] :
    ∃ gBar hTilde : Polynomial K,
      IsReducedWronskianPair 3 (-1) 1 0 gBar hTilde ∧
      hTilde.natDegree = 3 ∧ gBar.natDegree = 5 := by
  let l3 := linearRootFactor (3 : K)
  let q21 : Polynomial K := 1 - Polynomial.C 3 * Polynomial.X + Polynomial.C 3 * Polynomial.X ^ 2
  have h3_ne : (3 : K) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  have hl3_deg : l3.natDegree = 1 := natDegree_linearRootFactor h3_ne
  have hl3_ev0 : l3.eval 0 = 1 := by dsimp [l3]; unfold linearRootFactor; simp
  have hq_ev0 : q21.eval 0 = 1 := by dsimp [q21]; simp
  have hl3_ne : l3 ≠ 0 := fun h0 => by simp [h0] at hl3_ev0
  have hq_ne : q21 ≠ 0 := fun h0 => by simp [h0] at hq_ev0
  have hq_deg : q21.natDegree = 2 := by
    refine natDegree_eq_of_zero_above (fun k hk => ?_) ?_
    · dsimp [q21]
      rw [Polynomial.coeff_add, Polynomial.coeff_sub, ← Polynomial.C_1, Polynomial.coeff_C,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hk0 : k ≠ 0 := by omega
      have hk1 : 1 ≠ k := by omega
      have hk2 : k ≠ 2 := by omega
      simp [hk0, hk1, hk2]
    · dsimp [q21]
      rw [Polynomial.coeff_add, Polynomial.coeff_sub, ← Polynomial.C_1, Polynomial.coeff_C,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [h3_ne]
  refine ⟨l3 ^ 3 * q21, l3 * q21, ?_, ?_, ?_⟩
  · refine
      { sum_pos := by omega
        diff_pos := by omega
        gBar_eval_zero_ne := by simp [hl3_ev0, hq_ev0]
        hTilde_eval_zero := by simp [hl3_ev0, hq_ev0]
        wronskian_eq := ?_ }
    dsimp [l3, q21]; unfold linearRootFactor
    simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_add,
      Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X,
      Polynomial.derivative_C]
    push_cast
    simp only [map_one, map_ofNat]
    ring
  · rw [Polynomial.natDegree_mul hl3_ne hq_ne, hl3_deg, hq_deg]
  · rw [Polynomial.natDegree_mul (pow_ne_zero 3 hl3_ne) hq_ne, Polynomial.natDegree_pow,
      hl3_deg, hq_deg]

/-- **Operator-Level Nonvanishing Fractional Leaf Diophantine Ray Classification on
`WeylAlgebra 1 K` (`weylAlgebra_fractional_nonvanishing_rays`)**:
for any `P0, Q0 : WeylAlgebra 1 K` satisfying `Q0 * P0 - P0 * Q0 = 1`, any fractional Weyl
embedding `weylToFractional l hl` (`1 ≤ l`), any direction `(ρ', σ')` (`0 < ρ'`, `0 < ρ' + σ'`),
and any `2 ≤ m`, `2 ≤ n`, whenever `(weylToFractional l hl P0, weylToFractional l hl Q0)` has
proportional `(ρ', l * σ')`-valuations at `(vNext, cNum) ∈ {(3, 5), (5, 7), (4, 5)}` with
nonvanishing top commutator symbol, `{m, n}` is forced onto the corresponding one-parameter
Diophantine ray `{3 s + 1, 2 s + 1}`, `{5 s + 2, 2 s + 1}`, or `{4 s + 3, s + 1}` (`1 ≤ s`). -/
theorem weylAlgebra_fractional_nonvanishing_rays
    {K : Type*} [Field K] [CharZero K] {l : ℕ} (hl : 1 ≤ l)
    {P0 Q0 : WeylAlgebra 1 K} (hcomm : Q0 * P0 - P0 * Q0 = 1)
    {ρPrime σPrime : ℤ} (hρ : 0 < ρPrime) (hsum : 0 < ρPrime + σPrime)
    {m n vNext cNum : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hvP : vWeight ρPrime ((l : ℤ) * σPrime) (fracSymbol l hl (weylToFractional l hl P0)) =
      (m : ℤ) * (ρPrime * ((l : ℤ) * (vNext : ℤ) - (cNum : ℤ)) + (l : ℤ) * σPrime * (vNext : ℤ)))
    (hvQ : vWeight ρPrime ((l : ℤ) * σPrime) (fracSymbol l hl (weylToFractional l hl Q0)) =
      (n : ℤ) * (ρPrime * ((l : ℤ) * (vNext : ℤ) - (cNum : ℤ)) + (l : ℤ) * σPrime * (vNext : ℤ)))
    (hnonvan :
      fracCommSymbol l
        (leadForm ρPrime ((l : ℤ) * σPrime) (fracSymbol l hl (weylToFractional l hl Q0)))
        (leadForm ρPrime ((l : ℤ) * σPrime) (fracSymbol l hl (weylToFractional l hl P0))) ≠ 0) :
    (vNext = 3 ∧ cNum = 5 →
      ∃ s : ℕ, 1 ≤ s ∧ ((m = 3 * s + 1 ∧ n = 2 * s + 1) ∨ (m = 2 * s + 1 ∧ n = 3 * s + 1))) ∧
    (vNext = 5 ∧ cNum = 7 →
      ∃ s : ℕ, 1 ≤ s ∧ ((m = 5 * s + 2 ∧ n = 2 * s + 1) ∨ (m = 2 * s + 1 ∧ n = 5 * s + 2))) ∧
    (vNext = 4 ∧ cNum = 5 →
      ∃ s : ℕ, 1 ≤ s ∧ ((m = 4 * s + 3 ∧ n = s + 1) ∨ (m = s + 1 ∧ n = 4 * s + 3))) := by
  have hcomm_l :
      weylToFractional l hl Q0 * weylToFractional l hl P0 -
        weylToFractional l hl P0 * weylToFractional l hl Q0 = 1 := by
    rw [← map_mul, ← map_mul, ← map_sub, hcomm, map_one]
  have extract : 1 ≤ vNext → 1 ≤ cNum →
      ∃ kNat : ℕ, 1 ≤ kNat ∧ kNat * vNext < cNum ∧
        (kNat * ((m + n) * vNext - 1) = m * cNum ∨
         kNat * ((m + n) * vNext - 1) = n * cNum) := by
    intro hv1 hc1
    obtain ⟨_, _, ⟨kInt, hk_pos, hdiophZ⟩, _⟩ :=
      quantum_nonvanishing_bracket_diophantine_obstruction hl hcomm_l hρ hsum
        (by exact_mod_cast hm) (by exact_mod_cast hn)
        (by exact_mod_cast hv1) (by exact_mod_cast hc1)
        hvP hvQ hnonvan
    let kNat : ℕ := kInt.toNat
    have hkZ : (kNat : ℤ) = kInt := Int.toNat_of_nonneg (by omega)
    have hmn_pos : 1 ≤ (m + n) * vNext := Nat.mul_pos (by omega) hv1
    have hsubZ : (((m + n) * vNext - 1 : ℕ) : ℤ) = ((m : ℤ) + (n : ℤ)) * (vNext : ℤ) - 1 := by
      push_cast [Nat.cast_sub hmn_pos]; ring
    have hdiophN :
        kNat * ((m + n) * vNext - 1) = m * cNum ∨
          kNat * ((m + n) * vNext - 1) = n * cNum := by
      rcases hdiophZ with hL | hR
      · left
        have : (kNat : ℤ) * (((m + n) * vNext - 1 : ℕ) : ℤ) = (m : ℤ) * (cNum : ℤ) := by
          rw [hkZ, hsubZ]; exact hL
        exact_mod_cast this
      · right
        have : (kNat : ℤ) * (((m + n) * vNext - 1 : ℕ) : ℤ) = (n : ℤ) * (cNum : ℤ) := by
          rw [hkZ, hsubZ]; exact hR
        exact_mod_cast this
    have hk_lt : kNat * vNext < cNum := by
      have hk1_nat : 1 ≤ kNat := by omega
      rcases hdiophN with hL | hR
      · have hnv2 : 2 ≤ n * vNext := le_trans (by omega : 2 ≤ n * 1) (Nat.mul_le_mul_left n hv1)
        have hknv2 : kNat * 2 ≤ kNat * (n * vNext) := Nat.mul_le_mul_left kNat hnv2
        have hexp : kNat * ((m + n) * vNext) = m * (kNat * vNext) + kNat * (n * vNext) := by ring
        have h1 : m * (kNat * vNext) < kNat * ((m + n) * vNext - 1) := by
          have hsub : kNat * ((m + n) * vNext - 1) + kNat = kNat * ((m + n) * vNext) := by
            calc kNat * ((m + n) * vNext - 1) + kNat = kNat * (((m + n) * vNext - 1) + 1) := by ring
              _ = kNat * ((m + n) * vNext) := by rw [Nat.sub_add_cancel hmn_pos]
          linarith [hexp, hsub, hknv2, hk1_nat]
        rw [hL] at h1
        exact Nat.lt_of_mul_lt_mul_left h1
      · have hmv2 : 2 ≤ m * vNext := le_trans (by omega : 2 ≤ m * 1) (Nat.mul_le_mul_left m hv1)
        have hkmv2 : kNat * 2 ≤ kNat * (m * vNext) := Nat.mul_le_mul_left kNat hmv2
        have hexp : kNat * ((m + n) * vNext) = n * (kNat * vNext) + kNat * (m * vNext) := by ring
        have h1 : n * (kNat * vNext) < kNat * ((m + n) * vNext - 1) := by
          have hsub : kNat * ((m + n) * vNext - 1) + kNat = kNat * ((m + n) * vNext) := by
            calc kNat * ((m + n) * vNext - 1) + kNat = kNat * (((m + n) * vNext - 1) + 1) := by ring
              _ = kNat * ((m + n) * vNext) := by rw [Nat.sub_add_cancel hmn_pos]
          linarith [hexp, hsub, hkmv2, hk1_nat]
        rw [hR] at h1
        exact Nat.lt_of_mul_lt_mul_left h1
    exact ⟨kNat, by omega, hk_lt, hdiophN⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩
    obtain ⟨kNat, hk1, hk_lt, hd⟩ := extract (by omega) (by omega)
    exact nonvanishing_ray_3_5 hm hn hk1 hk_lt hd
  · rintro ⟨rfl, rfl⟩
    obtain ⟨kNat, hk1, hk_lt, hd⟩ := extract (by omega) (by omega)
    exact nonvanishing_ray_5_7 hm hn hk1 hk_lt hd
  · rintro ⟨rfl, rfl⟩
    obtain ⟨kNat, hk1, hk_lt, hd⟩ := extract (by omega) (by omega)
    exact nonvanishing_ray_4_5 hm hn hk1 hk_lt hd

end OperatorLevelCrossingFaceDegreeBounds

end TruthMines.DixmierConjecture
