/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BeyondEndoscopySymPower.ArchimedeanResidue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Explicit finite-interval estimates for the symmetric-square residue

All approximations below use rational Taylor polynomials together with
the proven Euler–Maclaurin remainder. The final finite interval
inequalities are checked by the Lean kernel; they bound the whole compact
interval, and are combined with the analytic estimates near zero and at
infinity.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Results.BeyondEndoscopySymPower

open Complex Filter MeasureTheory Set
open scoped BigOperators Topology ComplexConjugate
noncomputable section

private def qLog (n : ℕ) : ℚ :=
  match n with
  | 1 => 0
  | 2 => 693147/1000000
  | 3 => 1098612/1000000
  | 4 => 1386294/1000000
  | 5 => 1609438/1000000
  | 6 => 1791759/1000000
  | 7 => 1945910/1000000
  | 8 => 2079442/1000000
  | 9 => 2197225/1000000
  | 10 => 2302585/1000000
  | 11 => 2397895/1000000
  | 12 => 2484907/1000000
  | _ => 0

private def realExpPoly (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 24, x^j/(j.factorial : ℝ)

private theorem realExpPoly_error {x : ℝ} (hx : |x| ≤ 4) :
    |Real.exp x - realExpPoly x| ≤ 2*|x|^24/((24:ℕ).factorial : ℝ) := by
  have h := Complex.exp_bound' (x := (x : ℂ)) (n := 24)
    (by rw [Complex.norm_real]; norm_num; linarith)
  have he : (∑ j ∈ Finset.range 24, (x : ℂ)^j/(j.factorial : ℂ)) =
      ((realExpPoly x : ℝ) : ℂ) := by
    unfold realExpPoly
    push_cast
    rfl
  rw [he, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real,
    Complex.norm_real] at h
  convert h using 1 <;> ring

private theorem qLog_error {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 12) :
    |Real.log (n : ℝ) - (qLog n : ℝ)| ≤ 1/1000000 := by
  have h₁ : |(qLog n : ℝ) - 1/1000000| ≤ 4 := by
    interval_cases n <;> norm_num [qLog]
  have h₂ : |(qLog n : ℝ) + 1/1000000| ≤ 4 := by
    interval_cases n <;> norm_num [qLog]
  have e₁ := realExpPoly_error h₁
  have e₂ := realExpPoly_error h₂
  have hlo : Real.exp ((qLog n : ℝ)-1/1000000) ≤ (n : ℝ) := by
    have h := (abs_le.mp e₁).2
    suffices realExpPoly ((qLog n : ℝ)-1/1000000) +
        2*|(qLog n : ℝ)-1/1000000|^24/((24:ℕ).factorial:ℝ) ≤ (n : ℝ) by linarith
    interval_cases n <;> norm_num [qLog,realExpPoly,Finset.sum_range_succ]
  have hhi : (n : ℝ) ≤ Real.exp ((qLog n : ℝ)+1/1000000) := by
    have h := (abs_le.mp e₂).1
    suffices (n : ℝ) ≤ realExpPoly ((qLog n : ℝ)+1/1000000) -
        2*|(qLog n : ℝ)+1/1000000|^24/((24:ℕ).factorial:ℝ) by linarith
    interval_cases n <;> norm_num [qLog,realExpPoly,Finset.sum_range_succ]
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hloglo := (Real.le_log_iff_exp_le hp).mpr hlo
  have hloghi := (Real.log_le_iff_le_exp hp).mpr hhi
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private def qPi : ℚ := 314159265/100000000

private theorem qPi_error : |Real.pi-(qPi:ℝ)| ≤ 1/100000000 := by
  apply abs_le.mpr
  norm_num [qPi]
  constructor <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20]

private def phaseIndex (y : ℚ) (n : ℕ) : ℤ :=
  ⌊((-y*qLog n)+qPi)/(2*qPi)⌋

private def phaseQ (y : ℚ) (n : ℕ) : ℚ :=
  -y*qLog n - (phaseIndex y n : ℚ)*(2*qPi)

private theorem phaseIndex_le {y : ℚ} (hy : 0≤y) (hy' : y≤32)
    {n : ℕ} (hn : 1≤n) (hn' : n≤12) :
    |phaseIndex y n| ≤ 20 := by
  have h₀ : 0 ≤ qLog n := by interval_cases n <;> norm_num [qLog]
  have h₁ : qLog n ≤ 5/2 := by interval_cases n <;> norm_num [qLog]
  have hlo := Int.floor_le ((-y*qLog n+qPi)/(2*qPi))
  have hhi := Int.lt_floor_add_one ((-y*qLog n+qPi)/(2*qPi))
  unfold phaseIndex
  apply abs_le.mpr
  constructor
  · have hprod := mul_le_mul hy' h₁ h₀ (by norm_num : (0:ℚ)≤32)
    have hlow : (-20:ℚ) ≤ (((⌊(-y*qLog n+qPi)/(2*qPi)⌋:ℤ):ℚ)) := by
      have h := (lt_div_iff₀ (by norm_num [qPi] : (0:ℚ)<2*qPi)).mpr
        (show (-19:ℚ)*(2*qPi) < -y*qLog n+qPi by norm_num [qPi]; linarith)
      linarith
    exact_mod_cast hlow
  · have hhigh : (((⌊(-y*qLog n+qPi)/(2*qPi)⌋:ℤ):ℚ)) ≤ 20 := by
      have h := (div_le_iff₀ (by norm_num [qPi] : (0:ℚ)<2*qPi)).mpr
        (show -y*qLog n+qPi≤(20:ℚ)*(2*qPi) by norm_num [qPi]; nlinarith)
      exact hlo.trans h
    exact_mod_cast hhigh

private theorem phaseQ_abs_le (y : ℚ) (n : ℕ) : |phaseQ y n| ≤ 4 := by
  have hlo := Int.floor_le ((-y*qLog n+qPi)/(2*qPi))
  have hhi := Int.lt_floor_add_one ((-y*qLog n+qPi)/(2*qPi))
  apply abs_le.mpr
  unfold phaseQ phaseIndex
  have h₀ := (le_div_iff₀ (by norm_num [qPi] : (0:ℚ)<2*qPi)).mp hlo
  have h₁ := (div_lt_iff₀ (by norm_num [qPi] : (0:ℚ)<2*qPi)).mp hhi
  norm_num [qPi] at *
  constructor <;> linarith

private abbrev QPlane := ℚ × ℚ
private def qval (z : QPlane) : ℂ := ((z.1 : ℚ) : ℂ) + I*((z.2:ℚ):ℂ)
private def qscale (a : ℚ) (z : QPlane) : QPlane := (a*z.1,a*z.2)
private def qmul (z w : QPlane) : QPlane :=
  (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1)
private def qNormSq (z : QPlane) : ℚ := z.1^2+z.2^2

private lemma qval_add (z w : QPlane) : qval (z+w) = qval z+qval w := by
  cases z; cases w; simp [qval]; push_cast; ring

private lemma qval_scale (a : ℚ) (z : QPlane) : qval (qscale a z) = (a:ℂ)*qval z := by
  simp [qval,qscale]; push_cast; ring

private lemma qval_mul (z w : QPlane) : qval (qmul z w) = qval z*qval w := by
  simp [qval,qmul]; push_cast; linear_combination -(z.2:ℂ)*(w.2:ℂ)*I_sq

private lemma qval_sum {ι : Type*} (S : Finset ι) (f : ι→QPlane) :
    qval (∑ i∈S, f i) = ∑ i∈S, qval (f i) := by
  induction S using Finset.cons_induction with
  | empty => simp [qval]
  | cons i S hi ih => rw [Finset.sum_cons,Finset.sum_cons,qval_add,ih]

private lemma qval_normSq (z : QPlane) : ‖qval z‖^2 = (qNormSq z : ℝ) := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [qNormSq,qval,Complex.normSq_apply,pow_two]

private def qCos (x : ℚ) : ℚ :=
  ∑ j∈Finset.range 12, (-1:ℚ)^j*x^(2*j)/((2*j).factorial : ℚ)

private def qSin (x : ℚ) : ℚ :=
  ∑ j∈Finset.range 12, (-1:ℚ)^j*x^(2*j+1)/((2*j+1).factorial : ℚ)

private def qExpPhase (y : ℚ) (n : ℕ) : QPlane :=
  (qCos (phaseQ y n),qSin (phaseQ y n))

private theorem qval_cos_sin_poly (x : ℚ) :
    qval (qCos x,qSin x) = ∑ j∈Finset.range 24, (I*(x:ℂ))^j/(j.factorial : ℂ) := by
  unfold qval qCos qSin
  push_cast
  have h (n : ℕ) :
      (∑ j∈Finset.range n, (-1:ℂ)^j*(x:ℂ)^(2*j)/((2*j).factorial:ℂ)) +
      I*(∑ j∈Finset.range n, (-1:ℂ)^j*(x:ℂ)^(2*j+1)/((2*j+1).factorial:ℂ)) =
        ∑ j∈Finset.range (2*n), (I*(x:ℂ))^j/(j.factorial:ℂ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ,show 2*(n+1)=2*n+1+1 by omega,
        Finset.sum_range_succ,Finset.sum_range_succ]
      rw [show (I*(x:ℂ))^(2*n) = (-1:ℂ)^n*(x:ℂ)^(2*n) by rw [mul_pow,pow_mul I 2 n,I_sq],
        show (I*(x:ℂ))^(2*n+1) = I*((-1:ℂ)^n*(x:ℂ)^(2*n+1)) by
          rw [pow_succ,mul_pow,pow_mul I 2 n,I_sq,pow_succ (x:ℂ)]; ring]
      linear_combination ih
  simpa using h 12

private theorem exp_I_lipschitz (x y : ℝ) :
    ‖Complex.exp (I*(x:ℂ))-Complex.exp (I*(y:ℂ))‖ ≤ |x-y| := by
  have h : Complex.exp (I*(x:ℂ))-Complex.exp (I*(y:ℂ)) =
      Complex.exp (I*(y:ℂ))*(Complex.exp (I*((x-y:ℝ):ℂ))-1) := by
    rw [mul_sub,← Complex.exp_add]
    congr 1
    · congr 1; push_cast; ring
    · ring
  rw [h,norm_mul,Complex.norm_exp_I_mul_ofReal,one_mul]
  simpa [Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=x-y))

private theorem qExpPhase_error {y : ℚ} (hy : 0≤y) (hy' : y≤32)
    {n : ℕ} (hn : 1≤n) (hn' : n≤12) :
    ‖Complex.exp (I*(-(y:ℝ)*Real.log (n:ℝ):ℝ)) - qval (qExpPhase y n)‖ ≤
      1/10000 := by
  let k := phaseIndex y n
  let p := phaseQ y n
  have hk := phaseIndex_le hy hy' hn hn'
  have hp := phaseQ_abs_le y n
  have hphase : |(-(y:ℝ)*Real.log (n:ℝ) - (k:ℝ)*(2*Real.pi))-(p:ℝ)| ≤ 1/20000 := by
    have hl := qLog_error hn hn'
    have hπ := qPi_error
    have hyR : |(y:ℝ)| ≤ 32 := by rw [abs_of_nonneg (by exact_mod_cast hy)]; exact_mod_cast hy'
    have hkR : |(k:ℝ)| ≤ 20 := by exact_mod_cast hk
    have he : -(y:ℝ)*Real.log (n:ℝ)-(k:ℝ)*(2*Real.pi)-(p:ℝ) =
      -(y:ℝ)*(Real.log (n:ℝ)-(qLog n:ℝ)) - 2*(k:ℝ)*(Real.pi-(qPi:ℝ)) := by
      dsimp [p,phaseQ,k]; push_cast; ring
    rw [he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_of_nonneg (by norm_num:(0:ℝ)≤2)]
    have h1 := mul_le_mul hyR hl (abs_nonneg _) (by norm_num)
    have h2 := mul_le_mul hkR hπ (abs_nonneg _) (by norm_num)
    nlinarith
  have hperiod : Complex.exp (I*(-(y:ℝ)*Real.log (n:ℝ):ℝ)) =
      Complex.exp (I*((-(y:ℝ)*Real.log (n:ℝ)-(k:ℝ)*(2*Real.pi):ℝ):ℂ)) := by
    have h := Complex.exp_int_mul_two_pi_mul_I k
    rw [show I*(-(y:ℝ)*Real.log (n:ℝ):ℝ) =
      I*((-(y:ℝ)*Real.log (n:ℝ)-(k:ℝ)*(2*Real.pi):ℝ):ℂ) +
        (k:ℂ)*(2*(Real.pi:ℂ)*I) by push_cast; ring,
      Complex.exp_add,h,mul_one]
  rw [hperiod]
  have happrox := Complex.exp_bound' (x := I*(p:ℂ)) (n := 24) (by
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_ratCast]
    have hpr : (|p| : ℝ) ≤ 4 := by exact_mod_cast hp
    norm_num
    linarith)
  rw [show qval (qExpPhase y n) = ∑ j∈Finset.range 24, (I*(p:ℂ))^j/(j.factorial:ℂ) by
    exact qval_cos_sin_poly p]
  have hpr : ‖I*(p:ℂ)‖≤4 := by
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_ratCast]
    exact_mod_cast hp
  have happrox' : ‖Complex.exp (I*(p:ℂ)) -
      ∑ j∈Finset.range 24, (I*(p:ℂ))^j/(j.factorial:ℂ)‖ ≤ 1/1000000 := by
    refine happrox.trans ?_
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hpr 24
    norm_num at *
    linarith
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add ((exp_I_lipschitz _ _).trans hphase) happrox').trans
    (by norm_num))

private def eNative (y : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (I*((-y*Real.log (n:ℝ):ℝ):ℂ))

private def finiteZeta (y : ℝ) : ℂ :=
  (∑ j ∈ Finset.range 11, (1/((j+1:ℕ):ℂ))*eNative y (j+1)) +
    eNative y 12 * (-I/(y:ℂ)+1/24)

private def finiteZetaSlope (y : ℝ) : ℂ :=
  (∑ j ∈ Finset.range 11, (-I*((Real.log (j+1:ℕ):ℝ):ℂ)/((j+1:ℕ):ℂ))*
      eNative y (j+1)) +
    eNative y 12 * ((-(Real.log (12:ℝ):ℂ)/(y:ℂ)) +
      I*(1/(y:ℂ)^2-(Real.log (12:ℝ):ℂ)/24))

private def qZeta (y : ℚ) : QPlane :=
  (∑ j∈Finset.range 11, qscale (1/(j+1:ℕ)) (qExpPhase y (j+1))) +
    qmul (qExpPhase y 12) (1/24,-1/y)

private def qSlope (y : ℚ) : QPlane :=
  (∑ j∈Finset.range 11, qmul (0,-qLog (j+1)/(j+1:ℕ)) (qExpPhase y (j+1))) +
    qmul (qExpPhase y 12) (-qLog 12/y,1/y^2-qLog 12/24)

private theorem qval_Zeta (y : ℚ) :
    qval (qZeta y) =
      (∑ j∈Finset.range 11, (1/((j+1:ℕ):ℂ))*qval (qExpPhase y (j+1))) +
        qval (qExpPhase y 12)*(-I/(y:ℂ)+1/24) := by
  rw [qZeta,qval_add,qval_sum,qval_mul]
  simp_rw [qval_scale]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    norm_cast
  · congr 1
    unfold qval
    push_cast
    ring

private theorem qval_Slope (y : ℚ) :
    qval (qSlope y) =
      (∑ j∈Finset.range 11, (-I*(qLog (j+1):ℂ)/((j+1:ℕ):ℂ))*
        qval (qExpPhase y (j+1))) +
      qval (qExpPhase y 12)*((-(qLog 12:ℂ)/(y:ℂ))+
        I*(1/(y:ℂ)^2-(qLog 12:ℂ)/24)) := by
  rw [qSlope,qval_add,qval_sum,qval_mul]
  simp_rw [qval_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    congr 1
    unfold qval
    push_cast
    ring
  · congr 1
    unfold qval
    push_cast
    ring

private theorem eNative_norm (y : ℝ) (n : ℕ) : ‖eNative y n‖=1 := by
  exact Complex.norm_exp_I_mul_ofReal _

private theorem qExp_norm_le {y : ℚ} (hy : 0≤y) (hy' : y≤32)
    {n : ℕ} (hn : 1≤n) (hn' : n≤12) : ‖qval (qExpPhase y n)‖ ≤ 1+1/10000 := by
  have h := qExpPhase_error hy hy' hn hn'
  change ‖eNative (y:ℝ) n - qval (qExpPhase y n)‖ ≤ _ at h
  calc
    ‖qval (qExpPhase y n)‖ ≤ ‖qval (qExpPhase y n)-eNative (y:ℝ) n‖+‖eNative (y:ℝ) n‖ := by
      have h := norm_add_le (qval (qExpPhase y n)-eNative (y:ℝ) n) (eNative (y:ℝ) n)
      rwa [sub_add_cancel] at h
    _ ≤ 1+1/10000 := by rw [norm_sub_rev,eNative_norm]; linarith

private theorem log_nat_le_two_half {n : ℕ} (hn : 1≤n) (hn' : n≤12) :
    0≤Real.log (n:ℝ) ∧ Real.log (n:ℝ)≤5/2 := by
  have h := qLog_error hn hn'
  have hu : (qLog n:ℝ)+1/1000000 ≤ 5/2 := by interval_cases n <;> norm_num [qLog]
  refine ⟨Real.log_nonneg (by exact_mod_cast hn),?_⟩
  linarith [(abs_le.mp h).2]

private theorem finiteHarmonic_le :
    (∑ j∈Finset.range 11, 1/((j+1:ℕ):ℝ)) ≤ 4 := by
  norm_num [Finset.sum_range_succ]

private theorem finiteLogSquare_le :
    ∑ j∈Finset.range 11, (Real.log ((j+1:ℕ):ℝ))^2/((j+1:ℕ):ℝ) ≤ 6 := by
  calc
    ∑ j∈Finset.range 11, (Real.log ((j+1:ℕ):ℝ))^2/((j+1:ℕ):ℝ) ≤
        ∑ j∈Finset.range 11, ((qLog (j+1):ℝ)+1/1000000)^2/((j+1:ℕ):ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j+1 ≤ 12 := by have := Finset.mem_range.mp hj; omega
      have hb := qLog_error (by omega : 1≤j+1) hj'
      have hl := (log_nat_le_two_half (by omega : 1≤j+1) hj').1
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ hl (by linarith [(abs_le.mp hb).2]) 2
    _ ≤ 6 := by norm_num [Finset.sum_range_succ,qLog]

private theorem finiteZeta_error {y : ℝ} (hy : 0<y) :
    ‖riemannZeta (1+I*(y:ℂ)) - finiteZeta y‖ ≤
      (y^2+5/2)/(12*12*11) := by
  let s : ℂ := 1+I*(y:ℂ)
  have hs : s.re=1 := by simp [s]
  have hsne : s≠1 := by intro h; have := congrArg Complex.im h; simp [s] at this; linarith
  have hpow (n : ℕ) (hn : 0<n) :
      (((n:ℝ):ℂ)^(-s)) = (1/(n:ℂ))*eNative y n := by
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    rw [show -s = (-1:ℂ)+I*((-y:ℝ):ℂ) by dsimp [s]; push_cast; ring,
      cpow_add _ _ (ofReal_ne_zero.mpr hn'.ne'),Complex.cpow_neg_one,
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr hn'.ne'),← Complex.ofReal_log hn'.le]
    unfold eNative
    rw [show (Real.log (n:ℝ):ℂ)*(I*((-y:ℝ):ℂ)) = I*((-y*Real.log (n:ℝ):ℝ):ℂ) by
      push_cast; ring]
    push_cast
    ring
  have hpow12 : (((12:ℝ):ℂ)^(1-s)) = eNative y 12 := by
    rw [show 1-s = I*((-y:ℝ):ℂ) by dsimp [s]; push_cast; ring,
      cpow_def_of_ne_zero (by norm_num),← Complex.ofReal_log (by norm_num : (0:ℝ)≤12)]
    unfold eNative
    norm_num
    congr 1
    ring
  have h := riemannZeta_eq_trapezoid_cutoff 12 (by omega) (s := s)
    (by rw [hs]; norm_num) hsne
  have he : riemannZeta s - finiteZeta y =
      (s*(s+1)/2)*∑' m : ℕ, trapezoidTerm (m+11) s := by
    rw [h]
    simp only [show (12:ℕ)-1=11 by rfl, hpow12]
    have hp₁ : (12:ℂ)^(1-s) = eNative y 12 := by simpa using hpow12
    have hp₂ : (12:ℂ)^(-s) = (1/(12:ℂ))*eNative y 12 := by simpa using hpow 12 (by omega)
    rw [show s-1 = I*(y:ℂ) by dsimp [s]; ring,hp₁,hp₂]
    unfold finiteZeta
    have hh : (∑ j∈Finset.range 11, (((j+1:ℝ):ℂ)^(-s))) =
        ∑ j∈Finset.range 11,(1/((j+1:ℕ):ℂ))*eNative y (j+1) := by
      apply Finset.sum_congr rfl
      intro j _
      exact_mod_cast hpow (j+1) (by omega)
    rw [hh]
    have hi : I ≠ 0 := I_ne_zero
    have hyc : (y:ℂ)≠0 := ofReal_ne_zero.mpr hy.ne'
    field_simp [hi,hyc]
    ring
  change ‖riemannZeta s - finiteZeta y‖ ≤ _
  rw [he,norm_mul,norm_div,norm_mul]
  have hs₀ : ‖s‖^2=1+y^2 := by rw [← Complex.normSq_eq_norm_sq]; simp [s,Complex.normSq_apply] <;> ring
  have hs₁ : ‖s+1‖^2=4+y^2 := by rw [← Complex.normSq_eq_norm_sq]; simp [s,Complex.normSq_apply] <;> ring
  have hprod : ‖s‖*‖s+1‖ ≤ y^2+5/2 := by nlinarith [sq_nonneg (‖s‖-‖s+1‖)]
  have htail := norm_trapezoid_tail_le (N:=12) (by omega) (s:=s) (by rw [hs]; norm_num)
  rw [hs] at htail
  norm_num [Real.rpow_neg_one] at htail
  norm_num [Complex.norm_ofNat]
  calc ‖s‖*‖s+1‖/2 * ‖∑' m : ℕ,trapezoidTerm (m+11) s‖ ≤
      (y^2+5/2)/2 * (1/(6*12*11)) :=
      mul_le_mul (div_le_div_of_nonneg_right hprod (by norm_num))
        (by norm_num; exact htail) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem norm_product_error (u v a b : ℂ) :
    ‖u*v-a*b‖ ≤ ‖u‖*‖v-b‖+‖u-a‖*‖b‖ := by
  rw [show u*v-a*b = u*(v-b)+(u-a)*b by ring]
  exact (norm_add_le _ _).trans (by rw [norm_mul,norm_mul])

private theorem finiteZeta_approx_error {y : ℚ} (hy : (1/2:ℚ)≤y) (hy' : y≤32) :
    ‖finiteZeta (y:ℝ) - qval (qZeta y)‖ ≤ 1/1000 := by
  have hyR : (1/2:ℝ)≤y := by
    have h : ((1/2:ℚ):ℝ)≤(y:ℝ) := by exact_mod_cast hy
    simpa using h
  have hy0 : (0:ℚ)≤y := by linarith
  rw [qval_Zeta,finiteZeta]
  have hsum : ‖(∑ j∈Finset.range 11,(1/((j+1:ℕ):ℂ))*eNative (y:ℝ) (j+1)) -
      ∑ j∈Finset.range 11,(1/((j+1:ℕ):ℂ))*qval (qExpPhase y (j+1))‖ ≤
        4/10000 := by
    rw [← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      ∑ j∈Finset.range 11,
          ‖(1/((j+1:ℕ):ℂ))*eNative (y:ℝ) (j+1) -
            (1/((j+1:ℕ):ℂ))*qval (qExpPhase y (j+1))‖ ≤
        ∑ j∈Finset.range 11, (1/((j+1:ℕ):ℝ))*(1/10000) := by
        apply Finset.sum_le_sum
        intro j hj
        have h := qExpPhase_error hy0 hy' (n:=j+1) (by omega)
          (by have := Finset.mem_range.mp hj; omega)
        rw [← mul_sub,norm_mul,norm_div,norm_one,Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ _ := by rw [← Finset.sum_mul]; linarith [finiteHarmonic_le]
  have hvertex : ‖eNative (y:ℝ) 12 * (-I/((y:ℝ):ℂ)+1/24) -
      qval (qExpPhase y 12)*(-I/(y:ℂ)+1/24)‖ ≤ (2+1/24)*(1/10000) := by
    rw [← show ((y:ℝ):ℂ)=(y:ℂ) by norm_cast,← sub_mul,norm_mul]
    have h := qExpPhase_error hy0 hy' (n:=12) (by omega) (by omega)
    have hb : ‖-I/((y:ℝ):ℂ)+1/24‖ ≤ (2:ℝ)+1/24 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_div,norm_neg,Complex.norm_I,Complex.norm_real,Real.norm_of_nonneg (by linarith),
        show ‖(1/24:ℂ)‖ = 1/24 by norm_num]
      have h := (div_le_iff₀ (by linarith : (0:ℝ)<y)).mpr (show (1:ℝ)≤2*(y:ℝ) by linarith)
      linarith
    exact (mul_le_mul h hb (norm_nonneg _) (by norm_num)).trans (by ring_nf; norm_num)
  rw [show (∑ j∈Finset.range 11,(1/((j+1:ℕ):ℂ))*eNative (y:ℝ) (j+1)) +
    eNative (y:ℝ) 12*(-I/((y:ℝ):ℂ)+1/24) -
    ((∑ j∈Finset.range 11,(1/((j+1:ℕ):ℂ))*qval (qExpPhase y (j+1))) +
      qval (qExpPhase y 12)*(-I/(y:ℂ)+1/24)) =
    ((∑ j∈Finset.range 11,(1/((j+1:ℕ):ℂ))*eNative (y:ℝ) (j+1)) -
      (∑ j∈Finset.range 11,(1/((j+1:ℕ):ℂ))*qval (qExpPhase y (j+1)))) +
    (eNative (y:ℝ) 12*(-I/((y:ℝ):ℂ)+1/24) -
      qval (qExpPhase y 12)*(-I/(y:ℂ)+1/24)) by ring]
  exact (norm_add_le _ _).trans ((add_le_add hsum hvertex).trans (by norm_num))

end

end TruthMines.Results.BeyondEndoscopySymPower
