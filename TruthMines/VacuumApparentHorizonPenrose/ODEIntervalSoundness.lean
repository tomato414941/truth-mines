module

public import TruthMines.VacuumApparentHorizonPenrose.AxisymmetricVacuumODE

/-!
# Rigorous Fixed-Point `Jet4` + Metzler ODE Interval-Enclosure Soundness

This module defines the pure integer (`SCALE = 10^24`, `TDEN = 10^6`) degree-4 normalized-Taylor
(`Jet4`) and 4-subinterval affine Metzler first-crossing ODE verifier (`checkSeg`, `checkChain`,
and rational query checkers) and proves their mathematical soundness over `ℝ` with zero axioms,
zero `sorry`, and zero `native_decide`.
-/

@[expose] public section

open Finset Filter Metric Set
open scoped ContDiff Real Topology

namespace TruthMines.VacuumApparentHorizonPenrose

/-! ### 1. Fixed-point (`SCALE = 10^24`) interval arithmetic and soundness -/

def odeScale : Int := 1000000000000000000000000
def odeTDen : Int := 1000000
def odeCollar : Int := 100000000000000000

@[simp] lemma odeScale_pos_int : (0 : Int) < odeScale := by decide
lemma odeScale_pos : (0 : ℝ) < (odeScale : ℝ) := by unfold odeScale; norm_num
lemma odeTDen_pos : (0 : ℝ) < (odeTDen : ℝ) := by unfold odeTDen; norm_num

@[inline] def floordiv (a d : Int) : Int := a / d
@[inline] def ceildiv (a d : Int) : Int := -((-a) / d)

lemma floordiv_mul_le (a : Int) {d : Int} (hd : 0 < d) :
    (floordiv a d : ℝ) * (d : ℝ) ≤ (a : ℝ) := by
  unfold floordiv
  exact_mod_cast Int.ediv_mul_le a hd.ne'

lemma le_ceildiv_mul (a : Int) {d : Int} (hd : 0 < d) :
    (a : ℝ) ≤ (ceildiv a d : ℝ) * (d : ℝ) := by
  unfold ceildiv
  have h := Int.ediv_mul_le (-a) hd.ne'
  have hcast : (((-a) / d : Int) : ℝ) * (d : ℝ) ≤ ((-a : Int) : ℝ) := by exact_mod_cast h
  push_cast at hcast ⊢
  linarith

/-- Scaled integer interval `[lo / odeScale, hi / odeScale]`. -/
structure Iv where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- Real membership `x ∈ [I.lo / S, I.hi / S]`, written division-free as `lo ≤ x * S ≤ hi`. -/
def Iv.Mem (I : Iv) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ x * (odeScale : ℝ) ∧ x * (odeScale : ℝ) ≤ (I.hi : ℝ)

def ivZero : Iv := ⟨0, 0⟩
def ivOne : Iv := ⟨odeScale, odeScale⟩

@[inline] def ivConst (num den : Int) : Iv :=
  ⟨floordiv (num * odeScale) den, ceildiv (num * odeScale) den⟩

@[inline] def ivAdd (a b : Iv) : Iv :=
  ⟨a.lo + b.lo, a.hi + b.hi⟩

@[inline] def ivSub (a b : Iv) : Iv :=
  ⟨a.lo - b.hi, a.hi - b.lo⟩

@[inline] def ivNeg (a : Iv) : Iv :=
  ⟨-a.hi, -a.lo⟩

def ivCmul (num den : Int) (a : Iv) : Iv :=
  if 0 ≤ num then
    ⟨floordiv (num * a.lo) den, ceildiv (num * a.hi) den⟩
  else
    ⟨floordiv (num * a.hi) den, ceildiv (num * a.lo) den⟩

def min4Int (a b c d : Int) : Int :=
  min (min a b) (min c d)

def max4Int (a b c d : Int) : Int :=
  max (max a b) (max c d)

def ivMul (a b : Iv) : Iv :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨floordiv (min4Int p1 p2 p3 p4) odeScale, ceildiv (max4Int p1 p2 p3 p4) odeScale⟩

def ivSq (a : Iv) : Iv :=
  if 0 ≤ a.lo then
    ⟨floordiv (a.lo * a.lo) odeScale, ceildiv (a.hi * a.hi) odeScale⟩
  else if a.hi ≤ 0 then
    ⟨floordiv (a.hi * a.hi) odeScale, ceildiv (a.lo * a.lo) odeScale⟩
  else
    let m := max (-a.lo) a.hi
    ⟨0, ceildiv (m * m) odeScale⟩

def ivDivPos (a b : Iv) : Iv :=
  let loDen := if 0 ≤ a.lo then b.hi else b.lo
  let hiDen := if 0 ≤ a.hi then b.lo else b.hi
  ⟨floordiv (a.lo * odeScale) loDen, ceildiv (a.hi * odeScale) hiDen⟩

@[inline] def ivHull (a b : Iv) : Iv :=
  ⟨min a.lo b.lo, max a.hi b.hi⟩

@[inline] def ivAbsHi (a : Iv) : Int :=
  max (-a.lo) a.hi

lemma ivZero_mem : ivZero.Mem 0 := by
  simp [Iv.Mem, ivZero]

lemma ivOne_mem : ivOne.Mem 1 := by
  simp [Iv.Mem, ivOne]

lemma ivConst_mem (num : Int) {den : Int} (hden : 0 < den) :
    (ivConst num den).Mem ((num : ℝ) / (den : ℝ)) := by
  have hd_r : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  unfold ivConst Iv.Mem
  dsimp only
  constructor
  · have h := floordiv_mul_le (num * odeScale) hden
    push_cast at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hd_r]
    linarith
  · have h := le_ceildiv_mul (num * odeScale) hden
    push_cast at h
    rw [div_mul_eq_mul_div, div_le_iff₀ hd_r]
    linarith

lemma ivAdd_mem {a b : Iv} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) :
    (ivAdd a b).Mem (x + y) := by
  unfold ivAdd Iv.Mem at *
  dsimp only; push_cast
  exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩

lemma ivSub_mem {a b : Iv} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) :
    (ivSub a b).Mem (x - y) := by
  unfold ivSub Iv.Mem at *
  dsimp only; push_cast
  exact ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

lemma ivNeg_mem {a : Iv} {x : ℝ} (ha : a.Mem x) :
    (ivNeg a).Mem (-x) := by
  unfold ivNeg Iv.Mem at *
  dsimp only; push_cast
  exact ⟨by linarith [ha.2], by linarith [ha.1]⟩

lemma ivCmul_mem (num : Int) {den : Int} (hden : 0 < den) {a : Iv} {x : ℝ} (ha : a.Mem x) :
    (ivCmul num den a).Mem (((num : ℝ) / (den : ℝ)) * x) := by
  have hd_r : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  unfold ivCmul Iv.Mem at *
  split_ifs with hnum
  · have hn_r : (0 : ℝ) ≤ (num : ℝ) := by exact_mod_cast hnum
    dsimp only
    constructor
    · have h1 := floordiv_mul_le (num * a.lo) hden
      push_cast at h1
      have h2 : (num : ℝ) * (a.lo : ℝ) ≤ (num : ℝ) * (x * (odeScale : ℝ)) :=
        mul_le_mul_of_nonneg_left ha.1 hn_r
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hd_r]
      linarith
    · have h1 := le_ceildiv_mul (num * a.hi) hden
      push_cast at h1
      have h2 : (num : ℝ) * (x * (odeScale : ℝ)) ≤ (num : ℝ) * (a.hi : ℝ) :=
        mul_le_mul_of_nonneg_left ha.2 hn_r
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hd_r]
      linarith
  · push Not at hnum
    have hn_r : (num : ℝ) ≤ 0 := by exact_mod_cast hnum.le
    dsimp only
    constructor
    · have h1 := floordiv_mul_le (num * a.hi) hden
      push_cast at h1
      have h2 : (num : ℝ) * (a.hi : ℝ) ≤ (num : ℝ) * (x * (odeScale : ℝ)) :=
        mul_le_mul_of_nonpos_left ha.2 hn_r
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hd_r]
      linarith
    · have h1 := le_ceildiv_mul (num * a.lo) hden
      push_cast at h1
      have h2 : (num : ℝ) * (x * (odeScale : ℝ)) ≤ (num : ℝ) * (a.lo : ℝ) :=
        mul_le_mul_of_nonpos_left ha.1 hn_r
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hd_r]
      linarith

private lemma bilinear_in_corners {x x0 x1 y y0 y1 : ℝ}
    (hx : x0 ≤ x ∧ x ≤ x1) (hy : y0 ≤ y ∧ y ≤ y1) :
    min (min (x0 * y0) (x0 * y1)) (min (x1 * y0) (x1 * y1)) ≤ x * y ∧
    x * y ≤ max (max (x0 * y0) (x0 * y1)) (max (x1 * y0) (x1 * y1)) := by
  have hy_bounds : min (x * y0) (x * y1) ≤ x * y ∧ x * y ≤ max (x * y0) (x * y1) := by
    rcases le_or_gt 0 x with hx_nn | hx_neg
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy.1 hx_nn),
        (mul_le_mul_of_nonneg_left hy.2 hx_nn).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy.2 hx_neg.le),
        (mul_le_mul_of_nonpos_left hy.1 hx_neg.le).trans (le_max_left _ _)⟩
  have hc0 : min (x0 * y0) (x1 * y0) ≤ x * y0 ∧ x * y0 ≤ max (x0 * y0) (x1 * y0) := by
    rcases le_or_gt 0 y0 with hy0 | hy0
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx.1 hy0),
        (mul_le_mul_of_nonneg_right hx.2 hy0).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx.2 hy0.le),
        (mul_le_mul_of_nonpos_right hx.1 hy0.le).trans (le_max_left _ _)⟩
  have hc1 : min (x0 * y1) (x1 * y1) ≤ x * y1 ∧ x * y1 ≤ max (x0 * y1) (x1 * y1) := by
    rcases le_or_gt 0 y1 with hy1 | hy1
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx.1 hy1),
        (mul_le_mul_of_nonneg_right hx.2 hy1).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx.2 hy1.le),
        (mul_le_mul_of_nonpos_right hx.1 hy1.le).trans (le_max_left _ _)⟩
  constructor
  · refine le_trans ?_ hy_bounds.1
    refine le_min ?_ ?_
    · exact (le_min ((min_le_left _ _).trans (min_le_left _ _))
        ((min_le_right _ _).trans (min_le_left _ _))).trans hc0.1
    · exact (le_min ((min_le_left _ _).trans (min_le_right _ _))
        ((min_le_right _ _).trans (min_le_right _ _))).trans hc1.1
  · refine hy_bounds.2.trans ?_
    refine max_le ?_ ?_
    · exact hc0.2.trans (max_le ((le_max_left _ _).trans (le_max_left _ _))
        ((le_max_left _ _).trans (le_max_right _ _)))
    · exact hc1.2.trans (max_le ((le_max_right _ _).trans (le_max_left _ _))
        ((le_max_right _ _).trans (le_max_right _ _)))

lemma ivMul_mem {a b : Iv} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) :
    (ivMul a b).Mem (x * y) := by
  have hS : (0 : ℝ) < (odeScale : ℝ) := odeScale_pos
  have hcorn := bilinear_in_corners (x := x * (odeScale : ℝ)) (y := y * (odeScale : ℝ)) ha hb
  have hprod : (x * (odeScale : ℝ)) * (y * (odeScale : ℝ)) =
      (x * y * (odeScale : ℝ)) * (odeScale : ℝ) := by ring
  rw [hprod] at hcorn
  unfold ivMul Iv.Mem min4Int max4Int
  dsimp only
  constructor
  · have h1 := floordiv_mul_le
      (min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))) odeScale_pos_int
    push_cast at h1
    have h2 := h1.trans hcorn.1
    exact le_of_mul_le_mul_right h2 hS
  · have h1 := le_ceildiv_mul
      (max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))) odeScale_pos_int
    push_cast at h1
    have h2 := hcorn.2.trans h1
    exact le_of_mul_le_mul_right h2 hS

lemma ivSq_mem {a : Iv} {x : ℝ} (ha : a.Mem x) :
    (ivSq a).Mem (x ^ 2) := by
  have hS : (0 : ℝ) < (odeScale : ℝ) := odeScale_pos
  let X := x * (odeScale : ℝ)
  have hX2 : X ^ 2 = (x ^ 2 * (odeScale : ℝ)) * (odeScale : ℝ) := by dsimp [X]; ring
  unfold ivSq Iv.Mem
  split_ifs with hlo hhi
  · have hlo_r : (0 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast hlo
    dsimp only
    constructor
    · have h1 := floordiv_mul_le (a.lo * a.lo) odeScale_pos_int
      push_cast at h1
      have h2 : (a.lo : ℝ) * (a.lo : ℝ) ≤ X ^ 2 := by dsimp [X]; nlinarith [ha.1]
      rw [hX2] at h2
      exact le_of_mul_le_mul_right (h1.trans h2) hS
    · have h1 := le_ceildiv_mul (a.hi * a.hi) odeScale_pos_int
      push_cast at h1
      have h2 : X ^ 2 ≤ (a.hi : ℝ) * (a.hi : ℝ) := by dsimp [X]; nlinarith [ha.1, ha.2]
      rw [hX2] at h2
      exact le_of_mul_le_mul_right (h2.trans h1) hS
  · have hhi_r : (a.hi : ℝ) ≤ 0 := by exact_mod_cast hhi
    dsimp only
    constructor
    · have h1 := floordiv_mul_le (a.hi * a.hi) odeScale_pos_int
      push_cast at h1
      have h2 : (a.hi : ℝ) * (a.hi : ℝ) ≤ X ^ 2 := by dsimp [X]; nlinarith [ha.2]
      rw [hX2] at h2
      exact le_of_mul_le_mul_right (h1.trans h2) hS
    · have h1 := le_ceildiv_mul (a.lo * a.lo) odeScale_pos_int
      push_cast at h1
      have h2 : X ^ 2 ≤ (a.lo : ℝ) * (a.lo : ℝ) := by dsimp [X]; nlinarith [ha.1, ha.2]
      rw [hX2] at h2
      exact le_of_mul_le_mul_right (h2.trans h1) hS
  · dsimp only
    constructor
    · push_cast
      exact mul_nonneg (sq_nonneg x) hS.le
    · let m : Int := max (-a.lo) a.hi
      have h1 := le_ceildiv_mul (m * m) odeScale_pos_int
      have hm_abs : |X| ≤ (m : ℝ) := by
        rw [abs_le]
        have hm1 : (-m : ℝ) ≤ (a.lo : ℝ) := by
          have : -a.lo ≤ m := le_max_left _ _
          have hc : ((-a.lo : Int) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
          push_cast at hc; linarith
        have hm2 : (a.hi : ℝ) ≤ (m : ℝ) := by
          have : a.hi ≤ m := le_max_right _ _
          exact_mod_cast this
        exact ⟨hm1.trans ha.1, ha.2.trans hm2⟩
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := (abs_nonneg X).trans hm_abs
      have h2 : X ^ 2 ≤ (m : ℝ) * (m : ℝ) := by
        have := pow_le_pow_left₀ (abs_nonneg X) hm_abs 2
        nlinarith [sq_abs X]
      push_cast at h1
      rw [hX2] at h2
      exact le_of_mul_le_mul_right (h2.trans h1) hS

lemma ivDivPos_mem {a b : Iv} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) (hblo : 0 < b.lo) :
    (ivDivPos a b).Mem (x / y) := by
  have hS : (0 : ℝ) < (odeScale : ℝ) := odeScale_pos
  have hblo_r : (0 : ℝ) < (b.lo : ℝ) := by exact_mod_cast hblo
  have hyS_pos : 0 < y * (odeScale : ℝ) := lt_of_lt_of_le hblo_r hb.1
  have hy_pos : 0 < y := pos_of_mul_pos_left hyS_pos hS.le
  have hbhi : 0 < b.hi :=
    lt_of_lt_of_le hblo (by exact_mod_cast (hb.1.trans hb.2))
  unfold ivDivPos Iv.Mem
  dsimp only
  constructor
  · split_ifs with halo
    · have h1 := floordiv_mul_le (a.lo * odeScale) hbhi
      have halo_r : (0 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast halo
      have hbhi_r : (0 : ℝ) < (b.hi : ℝ) := by exact_mod_cast hbhi
      push_cast at h1
      rw [div_mul_eq_mul_div, le_div_iff₀ hy_pos]
      have h2 : (floordiv (a.lo * odeScale) b.hi : ℝ) * (y * (odeScale : ℝ)) ≤
          (floordiv (a.lo * odeScale) b.hi : ℝ) * (b.hi : ℝ) := by
        have hfl_nn : (0 : ℝ) ≤ (floordiv (a.lo * odeScale) b.hi : ℝ) := by
          have : 0 ≤ (a.lo * odeScale) / b.hi :=
            Int.ediv_nonneg (mul_nonneg halo odeScale_pos_int.le) hbhi.le
          exact_mod_cast this
        exact mul_le_mul_of_nonneg_left hb.2 hfl_nn
      nlinarith [ha.1, h1, h2]
    · push Not at halo
      have h1 := floordiv_mul_le (a.lo * odeScale) hblo
      push_cast at h1
      rw [div_mul_eq_mul_div, le_div_iff₀ hy_pos]
      have hfl_neg : (floordiv (a.lo * odeScale) b.lo : ℝ) ≤ 0 := by
        have hnum_neg : a.lo * odeScale < 0 := mul_neg_of_neg_of_pos halo odeScale_pos_int
        have : (a.lo * odeScale) / b.lo ≤ 0 := by
          by_contra hgt
          push Not at hgt
          have := Int.ediv_mul_le (a.lo * odeScale) hblo.ne'
          nlinarith
        exact_mod_cast this
      have h2 : (floordiv (a.lo * odeScale) b.lo : ℝ) * (y * (odeScale : ℝ)) ≤
          (floordiv (a.lo * odeScale) b.lo : ℝ) * (b.lo : ℝ) :=
        mul_le_mul_of_nonpos_left hb.1 hfl_neg
      nlinarith [ha.1, h1, h2]
  · split_ifs with hahi
    · have h1 := le_ceildiv_mul (a.hi * odeScale) hblo
      have hahi_r : (0 : ℝ) ≤ (a.hi : ℝ) := by exact_mod_cast hahi
      push_cast at h1
      rw [div_mul_eq_mul_div, div_le_iff₀ hy_pos]
      have hcl_nn : (0 : ℝ) ≤ (ceildiv (a.hi * odeScale) b.lo : ℝ) := by
        have h0 : (0 : ℝ) ≤ (a.hi : ℝ) * (odeScale : ℝ) := by positivity
        nlinarith [h0, h1, hblo_r]
      have h2 : (ceildiv (a.hi * odeScale) b.lo : ℝ) * (b.lo : ℝ) ≤
          (ceildiv (a.hi * odeScale) b.lo : ℝ) * (y * (odeScale : ℝ)) :=
        mul_le_mul_of_nonneg_left hb.1 hcl_nn
      nlinarith [ha.2, h1, h2]
    · push Not at hahi
      have h1 := le_ceildiv_mul (a.hi * odeScale) hbhi
      have hbhi_r : (0 : ℝ) < (b.hi : ℝ) := by exact_mod_cast hbhi
      push_cast at h1
      rw [div_mul_eq_mul_div, div_le_iff₀ hy_pos]
      have hcl_np : (ceildiv (a.hi * odeScale) b.hi : ℝ) ≤ 0 := by
        unfold ceildiv
        have hnn : 0 ≤ -(a.hi * odeScale) := by
          have : a.hi * odeScale < 0 := mul_neg_of_neg_of_pos hahi odeScale_pos_int
          omega
        have : 0 ≤ (-(a.hi * odeScale)) / b.hi := Int.ediv_nonneg hnn hbhi.le
        have hc : (0 : ℝ) ≤ (((-(a.hi * odeScale)) / b.hi : Int) : ℝ) := by exact_mod_cast this
        push_cast; linarith
      have h2 : (ceildiv (a.hi * odeScale) b.hi : ℝ) * (b.hi : ℝ) ≤
          (ceildiv (a.hi * odeScale) b.hi : ℝ) * (y * (odeScale : ℝ)) :=
        mul_le_mul_of_nonpos_left hb.2 hcl_np
      nlinarith [ha.2, h1, h2]

lemma ivHull_mem_left {a b : Iv} {x : ℝ} (ha : a.Mem x) : (ivHull a b).Mem x := by
  unfold ivHull Iv.Mem at *
  dsimp only
  have h1 : ((min a.lo b.lo : Int) : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast min_le_left a.lo b.lo
  have h2 : (a.hi : ℝ) ≤ ((max a.hi b.hi : Int) : ℝ) := by exact_mod_cast le_max_left a.hi b.hi
  exact ⟨h1.trans ha.1, ha.2.trans h2⟩

lemma ivHull_mem_right {a b : Iv} {x : ℝ} (hb : b.Mem x) : (ivHull a b).Mem x := by
  unfold ivHull Iv.Mem at *
  dsimp only
  have h1 : ((min a.lo b.lo : Int) : ℝ) ≤ (b.lo : ℝ) := by exact_mod_cast min_le_right a.lo b.lo
  have h2 : (b.hi : ℝ) ≤ ((max a.hi b.hi : Int) : ℝ) := by exact_mod_cast le_max_right a.hi b.hi
  exact ⟨h1.trans hb.1, hb.2.trans h2⟩

lemma ivAbsHi_spec {a : Iv} {x : ℝ} (ha : a.Mem x) :
    |x| * (odeScale : ℝ) ≤ (ivAbsHi a : ℝ) := by
  have hS : (0 : ℝ) < (odeScale : ℝ) := odeScale_pos
  have heq : |x| * (odeScale : ℝ) = |x * (odeScale : ℝ)| := by
    rw [abs_mul, abs_of_pos hS]
  rw [heq, abs_le]
  unfold ivAbsHi
  have h1 : (-max (-a.lo) a.hi : Int) ≤ a.lo := by omega
  have h2 : a.hi ≤ max (-a.lo) a.hi := le_max_right _ _
  have hr1 : -(max (-a.lo) a.hi : Int) ≤ (a.lo : ℝ) := by exact_mod_cast h1
  have hr2 : (a.hi : ℝ) ≤ ((max (-a.lo) a.hi : Int) : ℝ) := by exact_mod_cast h2
  exact ⟨by linarith [ha.1], ha.2.trans hr2⟩

/-! ### 2. Repeated-squaring exponential `ivExpNegPos30` (`k = 30`) and soundness -/

def sqFloorLoop : Nat → Int → Int
  | 0, p => p
  | n + 1, p => sqFloorLoop n (floordiv (p * p) odeScale)

def odeTwo30 : Int := 1073741824

def ivExpNegPos30 (z : Iv) : Iv :=
  let p0 := odeScale + floordiv z.lo odeTwo30
  let p := sqFloorLoop 30 p0
  let hi := ceildiv (odeScale * odeScale) p
  let sub := ceildiv z.hi odeTwo30
  let lo := if odeScale ≤ sub then 0 else sqFloorLoop 30 (odeScale - sub)
  ⟨lo, hi⟩

private lemma sqFloorLoop_ge_scale : ∀ (n : Nat) {p : Int}, odeScale ≤ p →
    odeScale ≤ sqFloorLoop n p
  | 0, _, hp => hp
  | n + 1, p, hp => by
    apply sqFloorLoop_ge_scale n
    unfold floordiv
    have hmul : odeScale * odeScale ≤ p * p :=
      mul_le_mul hp hp odeScale_pos_int.le (odeScale_pos_int.le.trans hp)
    have hdiv := Int.ediv_le_ediv odeScale_pos_int hmul
    rwa [Int.mul_ediv_cancel _ odeScale_pos_int.ne'] at hdiv

private lemma sqFloorLoop_nonneg : ∀ (n : Nat) {p : Int}, 0 ≤ p →
    0 ≤ sqFloorLoop n p
  | 0, _, hp => hp
  | n + 1, p, _hp =>
    sqFloorLoop_nonneg n (Int.ediv_nonneg (mul_self_nonneg p) odeScale_pos_int.le)

private lemma sqFloorLoop_le_pow : ∀ (n : Nat) {p : Int} {v : ℝ},
    0 ≤ p → (p : ℝ) ≤ (odeScale : ℝ) * v →
    (sqFloorLoop n p : ℝ) ≤ (odeScale : ℝ) * v ^ (2 ^ n)
  | 0, p, v, _, hpv => by unfold sqFloorLoop; simpa using hpv
  | n + 1, p, v, hp, hpv => by
    have hS : (0 : ℝ) < (odeScale : ℝ) := odeScale_pos
    have hp_r : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    let p1 := floordiv (p * p) odeScale
    have hp1_nn : 0 ≤ p1 := Int.ediv_nonneg (mul_self_nonneg p) odeScale_pos_int.le
    have h1 := floordiv_mul_le (p * p) odeScale_pos_int
    push_cast at h1
    have h2 : (p : ℝ) * (p : ℝ) ≤ ((odeScale : ℝ) * v) * ((odeScale : ℝ) * v) :=
      mul_le_mul hpv hpv hp_r (le_trans hp_r hpv)
    have h3 : (p1 : ℝ) * (odeScale : ℝ) ≤ ((odeScale : ℝ) * v ^ 2) * (odeScale : ℝ) := by
      calc (p1 : ℝ) * (odeScale : ℝ) ≤ (p : ℝ) * (p : ℝ) := h1
        _ ≤ ((odeScale : ℝ) * v) * ((odeScale : ℝ) * v) := h2
        _ = ((odeScale : ℝ) * v ^ 2) * (odeScale : ℝ) := by ring
    have hp1_le : (p1 : ℝ) ≤ (odeScale : ℝ) * v ^ 2 := le_of_mul_le_mul_right h3 hS
    have hrec := sqFloorLoop_le_pow n hp1_nn hp1_le
    unfold sqFloorLoop
    have hpow : (v ^ 2) ^ (2 ^ n) = v ^ (2 ^ (n + 1)) := by
      rw [← pow_mul, pow_succ']
    rwa [hpow] at hrec

lemma ivExpNegPos30_mem {z : Iv} {x : ℝ} (hz : z.Mem x) (hzlo : 0 < z.lo) :
    (ivExpNegPos30 z).Mem (Real.exp (-x)) := by
  have hS : (0 : ℝ) < (odeScale : ℝ) := odeScale_pos
  have h2_30_int : (0 : Int) < odeTwo30 := by decide
  have h2_30_eq : (odeTwo30 : ℝ) = (2 : ℝ) ^ (30 : Nat) := by unfold odeTwo30; norm_num
  have h2_30_pos : (0 : ℝ) < (2 : ℝ) ^ (30 : Nat) := by positivity
  unfold ivExpNegPos30 Iv.Mem
  dsimp only
  constructor
  · split_ifs with hsub
    · push_cast; positivity
    · push Not at hsub
      let sub := ceildiv z.hi odeTwo30
      let q0 := odeScale - sub
      have hq0_pos : 0 < q0 := by dsimp [q0, sub]; omega
      have hsub_ge := le_ceildiv_mul z.hi h2_30_int
      rw [h2_30_eq] at hsub_ge
      have hx_le : x / (2 : ℝ) ^ (30 : Nat) ≤ (sub : ℝ) / (odeScale : ℝ) := by
        rw [div_le_div_iff₀ h2_30_pos hS]
        calc x * (odeScale : ℝ) ≤ (z.hi : ℝ) := hz.2
          _ ≤ (sub : ℝ) * (2 : ℝ) ^ (30 : Nat) := hsub_ge
      have hq0_le : (q0 : ℝ) ≤ (odeScale : ℝ) * Real.exp (-x / (2 : ℝ) ^ (30 : Nat)) := by
        have h1 : (q0 : ℝ) / (odeScale : ℝ) ≤ 1 - x / (2 : ℝ) ^ (30 : Nat) := by
          dsimp [q0]; push_cast
          rw [sub_div, div_self hS.ne']
          linarith
        have h2 : 1 - x / (2 : ℝ) ^ (30 : Nat) ≤ Real.exp (-x / (2 : ℝ) ^ (30 : Nat)) := by
          linarith [Real.add_one_le_exp (-x / (2 : ℝ) ^ (30 : Nat))]
        have h3 := h1.trans h2
        rwa [div_le_iff₀ hS, mul_comm] at h3
      have hloop := sqFloorLoop_le_pow 30 hq0_pos.le hq0_le
      have hexp_pow : (Real.exp (-x / (2 : ℝ) ^ (30 : Nat))) ^ (2 ^ (30 : Nat)) =
          Real.exp (-x) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [hexp_pow, mul_comm] at hloop
      exact hloop
  · let p0 := odeScale + floordiv z.lo odeTwo30
    have hfl_nn : 0 ≤ floordiv z.lo odeTwo30 :=
      Int.ediv_nonneg hzlo.le h2_30_int.le
    have hp0_ge : odeScale ≤ p0 := by dsimp [p0]; omega
    let p := sqFloorLoop 30 p0
    have hp_ge : odeScale ≤ p := sqFloorLoop_ge_scale 30 hp0_ge
    have hp_pos : 0 < p := lt_of_lt_of_le odeScale_pos_int hp_ge
    have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
    have hfl_le := floordiv_mul_le z.lo h2_30_int
    rw [h2_30_eq] at hfl_le
    have hp0_le : (p0 : ℝ) ≤ (odeScale : ℝ) * Real.exp (x / (2 : ℝ) ^ (30 : Nat)) := by
      have h1 : (floordiv z.lo odeTwo30 : ℝ) ≤ (x * (odeScale : ℝ)) / (2 : ℝ) ^ (30 : Nat) := by
        rw [le_div_iff₀ h2_30_pos]
        exact hfl_le.trans hz.1
      have h2 : (p0 : ℝ) ≤ (odeScale : ℝ) * (1 + x / (2 : ℝ) ^ (30 : Nat)) := by
        dsimp [p0]; push_cast; linarith
      have h3 : 1 + x / (2 : ℝ) ^ (30 : Nat) ≤ Real.exp (x / (2 : ℝ) ^ (30 : Nat)) := by
        linarith [Real.add_one_le_exp (x / (2 : ℝ) ^ (30 : Nat))]
      exact h2.trans (mul_le_mul_of_nonneg_left h3 hS.le)
    have hloop := sqFloorLoop_le_pow 30 (odeScale_pos_int.le.trans hp0_ge) hp0_le
    have hexp_pow : (Real.exp (x / (2 : ℝ) ^ (30 : Nat))) ^ (2 ^ (30 : Nat)) =
        Real.exp x := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hexp_pow] at hloop
    have hceil := le_ceildiv_mul (odeScale * odeScale) hp_pos
    push_cast at hceil
    have hexp_inv : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
    rw [hexp_inv, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos x)]
    calc (odeScale : ℝ) = ((odeScale : ℝ) * (odeScale : ℝ)) / (odeScale : ℝ) := by
          field_simp [hS.ne']
      _ ≤ ((ceildiv (odeScale * odeScale) p : ℝ) * (p : ℝ)) / (odeScale : ℝ) :=
          div_le_div_of_nonneg_right hceil hS.le
      _ = (ceildiv (odeScale * odeScale) p : ℝ) * ((p : ℝ) / (odeScale : ℝ)) := by ring
      _ ≤ (ceildiv (odeScale * odeScale) p : ℝ) * Real.exp x := by
          have hp_div : (p : ℝ) / (odeScale : ℝ) ≤ Real.exp x := by
            rw [div_le_iff₀ hS]; linarith
          have hceil_nn : (0 : ℝ) ≤ (ceildiv (odeScale * odeScale) p : ℝ) := by
            have : (0 : ℝ) < (odeScale : ℝ) * (odeScale : ℝ) := mul_pos hS hS
            nlinarith
          exact mul_le_mul_of_nonneg_left hp_div hceil_nn

/-! ### 3. Normalized degree-4 Taylor jets (`Jet4`, `IsNormalizedJet4On`) and Taylor bound -/

/-- Interval 5-tuple enclosing `(g(t), g'(t), g''(t)/2, g'''(t)/6, g''''(t)/24)`. -/
structure Jet4 where
  c0 : Iv
  c1 : Iv
  c2 : Iv
  c3 : Iv
  c4 : Iv
  deriving DecidableEq, Repr

/-- Pointwise membership of a real 5-tuple `f : Fin 5 → ℝ → ℝ` at `t` inside `J : Jet4`. -/
def Jet4.MemAt (J : Jet4) (f : Fin 5 → ℝ → ℝ) (t : ℝ) : Prop :=
  J.c0.Mem (f 0 t) ∧ J.c1.Mem (f 1 t) ∧ J.c2.Mem (f 2 t) ∧ J.c3.Mem (f 3 t) ∧ J.c4.Mem (f 4 t)

/-- A 5-tuple `f : Fin 5 → ℝ → ℝ` is a normalized degree-4 Taylor jet on `U` if
`(f 0)' = f 1`, `(f 1)' = 2 * f 2`, `(f 2)' = 3 * f 3`, and `(f 3)' = 4 * f 4` on `U`. -/
structure IsNormalizedJet4On (f : Fin 5 → ℝ → ℝ) (U : Set ℝ) : Prop where
  d0 : ∀ t ∈ U, HasDerivAt (f 0) (f 1 t) t
  d1 : ∀ t ∈ U, HasDerivAt (f 1) (2 * f 2 t) t
  d2 : ∀ t ∈ U, HasDerivAt (f 2) (3 * f 3 t) t
  d3 : ∀ t ∈ U, HasDerivAt (f 3) (4 * f 4 t) t

@[inline] def j4Const (num den : Int) : Jet4 :=
  ⟨ivConst num den, ivZero, ivZero, ivZero, ivZero⟩

@[inline] def j4Add (a b : Jet4) : Jet4 :=
  ⟨ivAdd a.c0 b.c0, ivAdd a.c1 b.c1, ivAdd a.c2 b.c2, ivAdd a.c3 b.c3, ivAdd a.c4 b.c4⟩

@[inline] def j4Sub (a b : Jet4) : Jet4 :=
  ⟨ivSub a.c0 b.c0, ivSub a.c1 b.c1, ivSub a.c2 b.c2, ivSub a.c3 b.c3, ivSub a.c4 b.c4⟩

@[inline] def j4Neg (a : Jet4) : Jet4 :=
  ⟨ivNeg a.c0, ivNeg a.c1, ivNeg a.c2, ivNeg a.c3, ivNeg a.c4⟩

def j4Cmul (num den : Int) (a : Jet4) : Jet4 :=
  ⟨ivCmul num den a.c0, ivCmul num den a.c1, ivCmul num den a.c2,
   ivCmul num den a.c3, ivCmul num den a.c4⟩

def j4Mul (a b : Jet4) : Jet4 :=
  let m0 := ivMul a.c0 b.c0
  let m1 := ivAdd (ivMul a.c0 b.c1) (ivMul a.c1 b.c0)
  let m2 := ivAdd (ivAdd (ivMul a.c0 b.c2) (ivMul a.c1 b.c1)) (ivMul a.c2 b.c0)
  let m3 := ivAdd (ivAdd (ivAdd (ivMul a.c0 b.c3) (ivMul a.c1 b.c2)) (ivMul a.c2 b.c1))
    (ivMul a.c3 b.c0)
  let m4 := ivAdd (ivAdd (ivAdd (ivAdd (ivMul a.c0 b.c4) (ivMul a.c1 b.c3)) (ivMul a.c2 b.c2))
    (ivMul a.c3 b.c1)) (ivMul a.c4 b.c0)
  ⟨m0, m1, m2, m3, m4⟩

def j4Sq (a : Jet4) : Jet4 :=
  j4Mul a a

def j4InvPos (a : Jet4) : Jet4 :=
  let c0 := ivDivPos ivOne a.c0
  let c1 := ivNeg (ivDivPos (ivMul a.c1 c0) a.c0)
  let c2 := ivNeg (ivDivPos (ivAdd (ivMul a.c1 c1) (ivMul a.c2 c0)) a.c0)
  let c3 := ivNeg (ivDivPos (ivAdd (ivAdd (ivMul a.c1 c2) (ivMul a.c2 c1)) (ivMul a.c3 c0)) a.c0)
  let c4 := ivNeg (ivDivPos (ivAdd (ivAdd (ivAdd (ivMul a.c1 c3) (ivMul a.c2 c2)) (ivMul a.c3 c1))
    (ivMul a.c4 c0)) a.c0)
  ⟨c0, c1, c2, c3, c4⟩

@[inline] def ivHull5 (a b : Jet4) : Jet4 :=
  ⟨ivHull a.c0 b.c0, ivHull a.c1 b.c1, ivHull a.c2 b.c2, ivHull a.c3 b.c3, ivHull a.c4 b.c4⟩

/-- Real-function jet constructors mirroring `j4Const, j4Add, j4Sub, j4Neg, j4Cmul, j4Mul, j4InvPos`
and Horner composition `j4Comp`. -/
noncomputable def rJet4Const (c : ℝ) : Fin 5 → ℝ → ℝ :=
  ![fun _ => c, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0]

noncomputable def rJet4Add (a b : Fin 5 → ℝ → ℝ) : Fin 5 → ℝ → ℝ :=
  fun k t => a k t + b k t

noncomputable def rJet4Sub (a b : Fin 5 → ℝ → ℝ) : Fin 5 → ℝ → ℝ :=
  fun k t => a k t - b k t

noncomputable def rJet4Neg (a : Fin 5 → ℝ → ℝ) : Fin 5 → ℝ → ℝ :=
  fun k t => -(a k t)

noncomputable def rJet4Cmul (c : ℝ) (a : Fin 5 → ℝ → ℝ) : Fin 5 → ℝ → ℝ :=
  fun k t => c * a k t

noncomputable def rJet4Mul (a b : Fin 5 → ℝ → ℝ) : Fin 5 → ℝ → ℝ :=
  ![fun t => a 0 t * b 0 t,
    fun t => a 0 t * b 1 t + a 1 t * b 0 t,
    fun t => a 0 t * b 2 t + a 1 t * b 1 t + a 2 t * b 0 t,
    fun t => a 0 t * b 3 t + a 1 t * b 2 t + a 2 t * b 1 t + a 3 t * b 0 t,
    fun t => a 0 t * b 4 t + a 1 t * b 3 t + a 2 t * b 2 t + a 3 t * b 1 t + a 4 t * b 0 t]

noncomputable def rJet4Inv (a : Fin 5 → ℝ → ℝ) : Fin 5 → ℝ → ℝ :=
  let c0 := fun t => 1 / a 0 t
  let c1 := fun t => -((a 1 t * c0 t) / a 0 t)
  let c2 := fun t => -((a 1 t * c1 t + a 2 t * c0 t) / a 0 t)
  let c3 := fun t => -((a 1 t * c2 t + a 2 t * c1 t + a 3 t * c0 t) / a 0 t)
  let c4 := fun t => -((a 1 t * c3 t + a 2 t * c2 t + a 3 t * c1 t + a 4 t * c0 t) / a 0 t)
  ![c0, c1, c2, c3, c4]

noncomputable def rJet4Comp (g u : Fin 5 → ℝ → ℝ) : Fin 5 → ℝ → ℝ :=
  ![fun t => g 0 (u 0 t),
    fun t => g 1 (u 0 t) * u 1 t,
    fun t => g 1 (u 0 t) * u 2 t + g 2 (u 0 t) * (u 1 t) ^ 2,
    fun t => g 1 (u 0 t) * u 3 t + 2 * g 2 (u 0 t) * u 1 t * u 2 t + g 3 (u 0 t) * (u 1 t) ^ 3,
    fun t => g 1 (u 0 t) * u 4 t + g 2 (u 0 t) * (2 * u 1 t * u 3 t + (u 2 t) ^ 2) +
      3 * g 3 (u 0 t) * (u 1 t) ^ 2 * u 2 t + g 4 (u 0 t) * (u 1 t) ^ 4]

lemma isNormalizedJet4On_const (c : ℝ) (U : Set ℝ) :
    IsNormalizedJet4On (rJet4Const c) U where
  d0 t _ := hasDerivAt_const t c
  d1 t _ := (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp [rJet4Const])
  d2 t _ := (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp [rJet4Const])
  d3 t _ := (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp [rJet4Const])

lemma isNormalizedJet4On_add {a b : Fin 5 → ℝ → ℝ} {U : Set ℝ}
    (ha : IsNormalizedJet4On a U) (hb : IsNormalizedJet4On b U) :
    IsNormalizedJet4On (rJet4Add a b) U where
  d0 t ht := (ha.d0 t ht).add (hb.d0 t ht)
  d1 t ht := ((ha.d1 t ht).add (hb.d1 t ht)).congr_deriv (by dsimp [rJet4Add]; ring)
  d2 t ht := ((ha.d2 t ht).add (hb.d2 t ht)).congr_deriv (by dsimp [rJet4Add]; ring)
  d3 t ht := ((ha.d3 t ht).add (hb.d3 t ht)).congr_deriv (by dsimp [rJet4Add]; ring)

lemma isNormalizedJet4On_sub {a b : Fin 5 → ℝ → ℝ} {U : Set ℝ}
    (ha : IsNormalizedJet4On a U) (hb : IsNormalizedJet4On b U) :
    IsNormalizedJet4On (rJet4Sub a b) U where
  d0 t ht := (ha.d0 t ht).sub (hb.d0 t ht)
  d1 t ht := ((ha.d1 t ht).sub (hb.d1 t ht)).congr_deriv (by dsimp [rJet4Sub]; ring)
  d2 t ht := ((ha.d2 t ht).sub (hb.d2 t ht)).congr_deriv (by dsimp [rJet4Sub]; ring)
  d3 t ht := ((ha.d3 t ht).sub (hb.d3 t ht)).congr_deriv (by dsimp [rJet4Sub]; ring)

lemma isNormalizedJet4On_neg {a : Fin 5 → ℝ → ℝ} {U : Set ℝ}
    (ha : IsNormalizedJet4On a U) :
    IsNormalizedJet4On (rJet4Neg a) U where
  d0 t ht := (ha.d0 t ht).neg
  d1 t ht := (ha.d1 t ht).neg.congr_deriv (by dsimp [rJet4Neg]; ring)
  d2 t ht := (ha.d2 t ht).neg.congr_deriv (by dsimp [rJet4Neg]; ring)
  d3 t ht := (ha.d3 t ht).neg.congr_deriv (by dsimp [rJet4Neg]; ring)

lemma isNormalizedJet4On_cmul (c : ℝ) {a : Fin 5 → ℝ → ℝ} {U : Set ℝ}
    (ha : IsNormalizedJet4On a U) :
    IsNormalizedJet4On (rJet4Cmul c a) U where
  d0 t ht := (ha.d0 t ht).const_mul c
  d1 t ht := ((ha.d1 t ht).const_mul c).congr_deriv (by dsimp [rJet4Cmul]; ring)
  d2 t ht := ((ha.d2 t ht).const_mul c).congr_deriv (by dsimp [rJet4Cmul]; ring)
  d3 t ht := ((ha.d3 t ht).const_mul c).congr_deriv (by dsimp [rJet4Cmul]; ring)

lemma isNormalizedJet4On_mul {a b : Fin 5 → ℝ → ℝ} {U : Set ℝ}
    (ha : IsNormalizedJet4On a U) (hb : IsNormalizedJet4On b U) :
    IsNormalizedJet4On (rJet4Mul a b) U where
  d0 t ht := by
    change HasDerivAt (fun s => a 0 s * b 0 s) (a 0 t * b 1 t + a 1 t * b 0 t) t
    exact ((ha.d0 t ht).mul (hb.d0 t ht)).congr_deriv (by ring)
  d1 t ht := by
    change HasDerivAt (fun s => a 0 s * b 1 s + a 1 s * b 0 s)
      (2 * (a 0 t * b 2 t + a 1 t * b 1 t + a 2 t * b 0 t)) t
    exact (((ha.d0 t ht).mul (hb.d1 t ht)).add
      ((ha.d1 t ht).mul (hb.d0 t ht))).congr_deriv (by ring)
  d2 t ht := by
    change HasDerivAt (fun s => a 0 s * b 2 s + a 1 s * b 1 s + a 2 s * b 0 s)
      (3 * (a 0 t * b 3 t + a 1 t * b 2 t + a 2 t * b 1 t + a 3 t * b 0 t)) t
    exact ((((ha.d0 t ht).mul (hb.d2 t ht)).add
      ((ha.d1 t ht).mul (hb.d1 t ht))).add
      ((ha.d2 t ht).mul (hb.d0 t ht))).congr_deriv (by ring)
  d3 t ht := by
    change HasDerivAt
      (fun s => a 0 s * b 3 s + a 1 s * b 2 s + a 2 s * b 1 s + a 3 s * b 0 s)
      (4 * (a 0 t * b 4 t + a 1 t * b 3 t + a 2 t * b 2 t + a 3 t * b 1 t + a 4 t * b 0 t)) t
    exact (((((ha.d0 t ht).mul (hb.d3 t ht)).add
      ((ha.d1 t ht).mul (hb.d2 t ht))).add
      ((ha.d2 t ht).mul (hb.d1 t ht))).add
      ((ha.d3 t ht).mul (hb.d0 t ht))).congr_deriv (by ring)

lemma isNormalizedJet4On_inv {a : Fin 5 → ℝ → ℝ} {U : Set ℝ}
    (ha : IsNormalizedJet4On a U) (hne : ∀ t ∈ U, a 0 t ≠ 0) :
    IsNormalizedJet4On (rJet4Inv a) U := by
  let c := rJet4Inv a
  have hc0 : ∀ t ∈ U, HasDerivAt (c 0) (c 1 t) t := by
    intro t ht
    have h0 := hne t ht
    change HasDerivAt (fun s => 1 / a 0 s) (-((a 1 t * (1 / a 0 t)) / a 0 t)) t
    have h1 := (hasDerivAt_const t (1 : ℝ)).div (ha.d0 t ht) h0
    exact h1.congr_deriv (by field_simp [h0]; ring)
  have hc1 : ∀ t ∈ U, HasDerivAt (c 1) (2 * c 2 t) t := by
    intro t ht
    have h0 := hne t ht
    have hnum := (ha.d1 t ht).mul (hc0 t ht)
    have hq := (hnum.div (ha.d0 t ht) h0).neg
    refine hq.congr_deriv ?_
    dsimp [c, rJet4Inv]; field_simp [h0]; ring
  have hc2 : ∀ t ∈ U, HasDerivAt (c 2) (3 * c 3 t) t := by
    intro t ht
    have h0 := hne t ht
    have hnum := ((ha.d1 t ht).mul (hc1 t ht)).add ((ha.d2 t ht).mul (hc0 t ht))
    have hq := (hnum.div (ha.d0 t ht) h0).neg
    refine hq.congr_deriv ?_
    dsimp [c, rJet4Inv]; field_simp [h0]; ring
  have hc3 : ∀ t ∈ U, HasDerivAt (c 3) (4 * c 4 t) t := by
    intro t ht
    have h0 := hne t ht
    have hnum := (((ha.d1 t ht).mul (hc2 t ht)).add ((ha.d2 t ht).mul (hc1 t ht))).add
      ((ha.d3 t ht).mul (hc0 t ht))
    have hq := (hnum.div (ha.d0 t ht) h0).neg
    refine hq.congr_deriv ?_
    dsimp [c, rJet4Inv]; field_simp [h0]; ring
  exact ⟨hc0, hc1, hc2, hc3⟩

lemma isNormalizedJet4On_comp {g u : Fin 5 → ℝ → ℝ} {V U : Set ℝ}
    (hg : IsNormalizedJet4On g V) (hu : IsNormalizedJet4On u U)
    (hmaps : ∀ t ∈ U, u 0 t ∈ V) :
    IsNormalizedJet4On (rJet4Comp g u) U where
  d0 t ht := by
    change HasDerivAt (fun s => g 0 (u 0 s)) (g 1 (u 0 t) * u 1 t) t
    exact (hg.d0 (u 0 t) (hmaps t ht)).comp t (hu.d0 t ht)
  d1 t ht := by
    have hgu1 : HasDerivAt (fun s => g 1 (u 0 s)) (2 * g 2 (u 0 t) * u 1 t) t :=
      (hg.d1 (u 0 t) (hmaps t ht)).comp t (hu.d0 t ht)
    change HasDerivAt (fun s => g 1 (u 0 s) * u 1 s)
      (2 * (g 1 (u 0 t) * u 2 t + g 2 (u 0 t) * (u 1 t) ^ 2)) t
    exact (hgu1.mul (hu.d1 t ht)).congr_deriv (by ring)
  d2 t ht := by
    have hgu1 : HasDerivAt (fun s => g 1 (u 0 s)) (2 * g 2 (u 0 t) * u 1 t) t :=
      (hg.d1 (u 0 t) (hmaps t ht)).comp t (hu.d0 t ht)
    have hgu2 : HasDerivAt (fun s => g 2 (u 0 s)) (3 * g 3 (u 0 t) * u 1 t) t :=
      (hg.d2 (u 0 t) (hmaps t ht)).comp t (hu.d0 t ht)
    have hu1_sq : HasDerivAt (fun s => (u 1 s) ^ 2) (2 * u 1 t * (2 * u 2 t)) t := by
      have hp := (hu.d1 t ht).pow 2
      exact hp.congr_deriv (by norm_num)
    change HasDerivAt (fun s => g 1 (u 0 s) * u 2 s + g 2 (u 0 s) * (u 1 s) ^ 2)
      (3 * (g 1 (u 0 t) * u 3 t + 2 * g 2 (u 0 t) * u 1 t * u 2 t + g 3 (u 0 t) * (u 1 t) ^ 3)) t
    exact ((hgu1.mul (hu.d2 t ht)).add (hgu2.mul hu1_sq)).congr_deriv (by ring)
  d3 t ht := by
    have hgu1 : HasDerivAt (fun s => g 1 (u 0 s)) (2 * g 2 (u 0 t) * u 1 t) t :=
      (hg.d1 (u 0 t) (hmaps t ht)).comp t (hu.d0 t ht)
    have hgu2 : HasDerivAt (fun s => g 2 (u 0 s)) (3 * g 3 (u 0 t) * u 1 t) t :=
      (hg.d2 (u 0 t) (hmaps t ht)).comp t (hu.d0 t ht)
    have hgu3 : HasDerivAt (fun s => g 3 (u 0 s)) (4 * g 4 (u 0 t) * u 1 t) t :=
      (hg.d3 (u 0 t) (hmaps t ht)).comp t (hu.d0 t ht)
    have hu1_cu : HasDerivAt (fun s => (u 1 s) ^ 3) (3 * (u 1 t) ^ 2 * (2 * u 2 t)) t := by
      have hp := (hu.d1 t ht).pow 3
      exact hp.congr_deriv (by norm_num)
    have hm1 : HasDerivAt (fun s => g 1 (u 0 s) * u 3 s) _ t := hgu1.mul (hu.d3 t ht)
    have hm2a : HasDerivAt (fun s => 2 * g 2 (u 0 s) * u 1 s) _ t :=
      (hgu2.const_mul 2).mul (hu.d1 t ht)
    have hm2 : HasDerivAt (fun s => 2 * g 2 (u 0 s) * u 1 s * u 2 s) _ t :=
      hm2a.mul (hu.d2 t ht)
    have hm3 : HasDerivAt (fun s => g 3 (u 0 s) * (u 1 s) ^ 3) _ t := hgu3.mul hu1_cu
    change HasDerivAt
      (fun s => g 1 (u 0 s) * u 3 s + 2 * g 2 (u 0 s) * u 1 s * u 2 s + g 3 (u 0 s) * (u 1 s) ^ 3)
      (4 * (g 1 (u 0 t) * u 4 t + g 2 (u 0 t) * (2 * u 1 t * u 3 t + (u 2 t) ^ 2) +
        3 * g 3 (u 0 t) * (u 1 t) ^ 2 * u 2 t + g 4 (u 0 t) * (u 1 t) ^ 4)) t
    exact ((hm1.add hm2).add hm3).congr_deriv (by ring)

lemma j4Const_memAt (num : Int) {den : Int} (hden : 0 < den) (t : ℝ) :
    (j4Const num den).MemAt (rJet4Const ((num : ℝ) / (den : ℝ))) t :=
  ⟨ivConst_mem num hden, ivZero_mem, ivZero_mem, ivZero_mem, ivZero_mem⟩

lemma j4Add_memAt {A B : Jet4} {a b : Fin 5 → ℝ → ℝ} {t : ℝ}
    (ha : A.MemAt a t) (hb : B.MemAt b t) :
    (j4Add A B).MemAt (rJet4Add a b) t :=
  ⟨ivAdd_mem ha.1 hb.1, ivAdd_mem ha.2.1 hb.2.1, ivAdd_mem ha.2.2.1 hb.2.2.1,
   ivAdd_mem ha.2.2.2.1 hb.2.2.2.1, ivAdd_mem ha.2.2.2.2 hb.2.2.2.2⟩

lemma j4Sub_memAt {A B : Jet4} {a b : Fin 5 → ℝ → ℝ} {t : ℝ}
    (ha : A.MemAt a t) (hb : B.MemAt b t) :
    (j4Sub A B).MemAt (rJet4Sub a b) t :=
  ⟨ivSub_mem ha.1 hb.1, ivSub_mem ha.2.1 hb.2.1, ivSub_mem ha.2.2.1 hb.2.2.1,
   ivSub_mem ha.2.2.2.1 hb.2.2.2.1, ivSub_mem ha.2.2.2.2 hb.2.2.2.2⟩

lemma j4Neg_memAt {A : Jet4} {a : Fin 5 → ℝ → ℝ} {t : ℝ} (ha : A.MemAt a t) :
    (j4Neg A).MemAt (rJet4Neg a) t :=
  ⟨ivNeg_mem ha.1, ivNeg_mem ha.2.1, ivNeg_mem ha.2.2.1, ivNeg_mem ha.2.2.2.1, ivNeg_mem ha.2.2.2.2⟩

lemma j4Cmul_memAt (num : Int) {den : Int} (hden : 0 < den) {A : Jet4} {a : Fin 5 → ℝ → ℝ} {t : ℝ}
    (ha : A.MemAt a t) :
    (j4Cmul num den A).MemAt (rJet4Cmul ((num : ℝ) / (den : ℝ)) a) t :=
  ⟨ivCmul_mem num hden ha.1, ivCmul_mem num hden ha.2.1, ivCmul_mem num hden ha.2.2.1,
   ivCmul_mem num hden ha.2.2.2.1, ivCmul_mem num hden ha.2.2.2.2⟩

lemma j4Mul_memAt {A B : Jet4} {a b : Fin 5 → ℝ → ℝ} {t : ℝ}
    (ha : A.MemAt a t) (hb : B.MemAt b t) :
    (j4Mul A B).MemAt (rJet4Mul a b) t := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := ha
  obtain ⟨b0, b1, b2, b3, b4⟩ := hb
  refine ⟨ivMul_mem a0 b0,
    ivAdd_mem (ivMul_mem a0 b1) (ivMul_mem a1 b0),
    ivAdd_mem (ivAdd_mem (ivMul_mem a0 b2) (ivMul_mem a1 b1)) (ivMul_mem a2 b0),
    ivAdd_mem (ivAdd_mem (ivAdd_mem (ivMul_mem a0 b3) (ivMul_mem a1 b2)) (ivMul_mem a2 b1))
      (ivMul_mem a3 b0),
    ivAdd_mem (ivAdd_mem (ivAdd_mem (ivAdd_mem (ivMul_mem a0 b4) (ivMul_mem a1 b3))
      (ivMul_mem a2 b2)) (ivMul_mem a3 b1)) (ivMul_mem a4 b0)⟩

lemma j4InvPos_memAt {A : Jet4} {a : Fin 5 → ℝ → ℝ} {t : ℝ}
    (ha : A.MemAt a t) (hpos : 0 < A.c0.lo) :
    (j4InvPos A).MemAt (rJet4Inv a) t := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := ha
  have mc0 := ivDivPos_mem ivOne_mem a0 hpos
  have mc1 := ivNeg_mem (ivDivPos_mem (ivMul_mem a1 mc0) a0 hpos)
  have mc2 := ivNeg_mem (ivDivPos_mem (ivAdd_mem (ivMul_mem a1 mc1) (ivMul_mem a2 mc0)) a0 hpos)
  have mc3 := ivNeg_mem (ivDivPos_mem (ivAdd_mem (ivAdd_mem (ivMul_mem a1 mc2) (ivMul_mem a2 mc1))
    (ivMul_mem a3 mc0)) a0 hpos)
  have mc4 := ivNeg_mem (ivDivPos_mem (ivAdd_mem (ivAdd_mem (ivAdd_mem (ivMul_mem a1 mc3)
    (ivMul_mem a2 mc2)) (ivMul_mem a3 mc1)) (ivMul_mem a4 mc0)) a0 hpos)
  exact ⟨mc0, mc1, mc2, mc3, mc4⟩

lemma ivHull5_memAt_left {A B : Jet4} {a : Fin 5 → ℝ → ℝ} {t : ℝ} (ha : A.MemAt a t) :
    (ivHull5 A B).MemAt a t :=
  ⟨ivHull_mem_left ha.1, ivHull_mem_left ha.2.1, ivHull_mem_left ha.2.2.1,
   ivHull_mem_left ha.2.2.2.1, ivHull_mem_left ha.2.2.2.2⟩

lemma ivHull5_memAt_right {A B : Jet4} {b : Fin 5 → ℝ → ℝ} {t : ℝ} (hb : B.MemAt b t) :
    (ivHull5 A B).MemAt b t :=
  ⟨ivHull_mem_right hb.1, ivHull_mem_right hb.2.1, ivHull_mem_right hb.2.2.1,
   ivHull_mem_right hb.2.2.2.1, ivHull_mem_right hb.2.2.2.2⟩

/-- 3rd-order Taylor bound with 4th-derivative remainder for any `IsNormalizedJet4On` tuple `h`
on `[ta, tb]`: `|h 0 t| ≤ |h 0 tm| + |h 1 tm| |t - tm| + |h 2 tm| |t - tm|² + |h 3 tm| |t - tm|³
+ R4 * |t - tm|⁴` whenever `|h 4 u| ≤ R4` on `[ta, tb]`. -/
lemma jet4_taylor_abs_bound {h : Fin 5 → ℝ → ℝ} {ta tb tm R4 : ℝ}
    (hjet : IsNormalizedJet4On h (Icc ta tb))
    (htm : tm ∈ Icc ta tb) (_hR4_nn : 0 ≤ R4)
    (h4_bound : ∀ u ∈ Icc ta tb, |h 4 u| ≤ R4) :
    ∀ t ∈ Icc ta tb,
      |h 0 t| ≤ |h 0 tm| + |h 1 tm| * |t - tm| + |h 2 tm| * |t - tm| ^ 2 +
        |h 3 tm| * |t - tm| ^ 3 + R4 * |t - tm| ^ 4 := by
  -- Helper for `tm ≤ t` (then apply to reflected `s ↦ h_refl (-s)` for `t < tm`!)
  have h_right : ∀ {g : Fin 5 → ℝ → ℝ} {a b : ℝ},
      a ≤ b → IsNormalizedJet4On g (Icc a b) → (∀ u ∈ Icc a b, |g 4 u| ≤ R4) →
      |g 0 b - (g 0 a + g 1 a * (b - a) + g 2 a * (b - a) ^ 2 + g 3 a * (b - a) ^ 3)| ≤
        R4 * (b - a) ^ 4 := by
    intro g a b hab hgj hg4
    have hcont3 : ContinuousOn (g 3) (Icc a b) := fun u hu =>
      (hgj.d3 u hu).continuousAt.continuousWithinAt
    have hcont2 : ContinuousOn (g 2) (Icc a b) := fun u hu =>
      (hgj.d2 u hu).continuousAt.continuousWithinAt
    have hcont1 : ContinuousOn (g 1) (Icc a b) := fun u hu =>
      (hgj.d1 u hu).continuousAt.continuousWithinAt
    have hcont0 : ContinuousOn (g 0) (Icc a b) := fun u hu =>
      (hgj.d0 u hu).continuousAt.continuousWithinAt
    -- Step 1: `|g 3 u - g 3 a| ≤ 4 * R4 * (u - a)` for `u ∈ [a, b]`
    have hb3 : ∀ u ∈ Icc a b, |g 3 u - g 3 a| ≤ 4 * R4 * (u - a) := by
      intro u hu
      have hsub : Icc a u ⊆ Icc a b := Icc_subset_Icc_right hu.2
      have hm_hi : MonotoneOn (fun s => 4 * R4 * (s - a) - (g 3 s - g 3 a)) (Icc a u) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc a u)
        · exact ((continuousOn_id.sub continuousOn_const).const_mul (4 * R4)).sub
            ((hcont3.mono hsub).sub continuousOn_const)
        · intro s hs
          have hmem : s ∈ Icc a b := hsub (interior_subset hs)
          exact ((((hasDerivAt_id s).sub_const a).const_mul (4 * R4)).sub
            ((hgj.d3 s hmem).sub_const (g 3 a))).differentiableAt.differentiableWithinAt
        · intro s hs
          have hmem : s ∈ Icc a b := hsub (interior_subset hs)
          have hd : HasDerivAt (fun v => 4 * R4 * (v - a) - (g 3 v - g 3 a)) _ s :=
            (((hasDerivAt_id s).sub_const a).const_mul (4 * R4)).sub
              ((hgj.d3 s hmem).sub_const (g 3 a))
          rw [hd.deriv]
          linarith [(abs_le.mp (hg4 s hmem)).2]
      have hm_lo : MonotoneOn (fun s => 4 * R4 * (s - a) + (g 3 s - g 3 a)) (Icc a u) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc a u)
        · exact ((continuousOn_id.sub continuousOn_const).const_mul (4 * R4)).add
            ((hcont3.mono hsub).sub continuousOn_const)
        · intro s hs
          have hmem : s ∈ Icc a b := hsub (interior_subset hs)
          exact ((((hasDerivAt_id s).sub_const a).const_mul (4 * R4)).add
            ((hgj.d3 s hmem).sub_const (g 3 a))).differentiableAt.differentiableWithinAt
        · intro s hs
          have hmem : s ∈ Icc a b := hsub (interior_subset hs)
          have hd : HasDerivAt (fun v => 4 * R4 * (v - a) + (g 3 v - g 3 a)) _ s :=
            (((hasDerivAt_id s).sub_const a).const_mul (4 * R4)).add
              ((hgj.d3 s hmem).sub_const (g 3 a))
          rw [hd.deriv]
          linarith [(abs_le.mp (hg4 s hmem)).1]
      have h1 := hm_hi (left_mem_Icc.mpr hu.1) (right_mem_Icc.mpr hu.1) hu.1
      have h2 := hm_lo (left_mem_Icc.mpr hu.1) (right_mem_Icc.mpr hu.1) hu.1
      dsimp only at h1 h2
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    -- Step 2: `|g 2 u - g 2 a - 3 * g 3 a * (u - a)| ≤ 6 * R4 * (u - a)^2`
    have hb2 : ∀ u ∈ Icc a b,
        |g 2 u - g 2 a - 3 * g 3 a * (u - a)| ≤ 6 * R4 * (u - a) ^ 2 := by
      intro u hu
      have hsub : Icc a u ⊆ Icc a b := Icc_subset_Icc_right hu.2
      let E2 : ℝ → ℝ := fun s => g 2 s - g 2 a - 3 * g 3 a * (s - a)
      have hdE2 : ∀ s ∈ Icc a b, HasDerivAt E2 (3 * (g 3 s - g 3 a)) s := by
        intro s hs
        dsimp [E2]
        exact (((hgj.d2 s hs).sub_const (g 2 a)).sub
          (((hasDerivAt_id s).sub_const a).const_mul (3 * g 3 a))).congr_deriv (by ring)
      have hdP2 : ∀ s : ℝ, HasDerivAt (fun v => 6 * R4 * (v - a) ^ 2) (12 * R4 * (s - a)) s := by
        intro s
        exact ((((hasDerivAt_id s).sub_const a).pow 2).const_mul (6 * R4)).congr_deriv
          (by norm_num; ring)
      have hcE2 : ContinuousOn E2 (Icc a u) :=
        (((hcont2.mono hsub).sub continuousOn_const).sub
          ((continuousOn_id.sub continuousOn_const).const_mul _))
      have hcP2 : ContinuousOn (fun v => 6 * R4 * (v - a) ^ 2) (Icc a u) :=
        ((continuousOn_id.sub continuousOn_const).pow 2).const_mul _
      have hm_hi : MonotoneOn (fun s => 6 * R4 * (s - a) ^ 2 - E2 s) (Icc a u) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc a u) (hcP2.sub hcE2)
        · intro s hs; exact ((hdP2 s).sub (hdE2 s (hsub (interior_subset hs)))).differentiableAt.differentiableWithinAt
        · intro s hs
          have hmem := hsub (interior_subset hs)
          rw [((hdP2 s).sub (hdE2 s hmem)).deriv]
          linarith [(abs_le.mp (hb3 s hmem)).2]
      have hm_lo : MonotoneOn (fun s => 6 * R4 * (s - a) ^ 2 + E2 s) (Icc a u) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc a u) (hcP2.add hcE2)
        · intro s hs; exact ((hdP2 s).add (hdE2 s (hsub (interior_subset hs)))).differentiableAt.differentiableWithinAt
        · intro s hs
          have hmem := hsub (interior_subset hs)
          rw [((hdP2 s).add (hdE2 s hmem)).deriv]
          linarith [(abs_le.mp (hb3 s hmem)).1]
      have h1 := hm_hi (left_mem_Icc.mpr hu.1) (right_mem_Icc.mpr hu.1) hu.1
      have h2 := hm_lo (left_mem_Icc.mpr hu.1) (right_mem_Icc.mpr hu.1) hu.1
      dsimp [E2] at h1 h2
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    -- Step 3: `|g 1 u - g 1 a - 2 * g 2 a * (u - a) - 3 * g 3 a * (u - a)^2| ≤ 4 * R4 * (u - a)^3`
    have hb1 : ∀ u ∈ Icc a b,
        |g 1 u - g 1 a - 2 * g 2 a * (u - a) - 3 * g 3 a * (u - a) ^ 2| ≤
          4 * R4 * (u - a) ^ 3 := by
      intro u hu
      have hsub : Icc a u ⊆ Icc a b := Icc_subset_Icc_right hu.2
      let E1 : ℝ → ℝ := fun s =>
        g 1 s - g 1 a - 2 * g 2 a * (s - a) - 3 * g 3 a * (s - a) ^ 2
      have hdE1 : ∀ s ∈ Icc a b, HasDerivAt E1
          (2 * (g 2 s - g 2 a - 3 * g 3 a * (s - a))) s := by
        intro s hs
        dsimp [E1]
        exact ((((hgj.d1 s hs).sub_const (g 1 a)).sub
          (((hasDerivAt_id s).sub_const a).const_mul (2 * g 2 a))).sub
          ((((hasDerivAt_id s).sub_const a).pow 2).const_mul (3 * g 3 a))).congr_deriv
          (by norm_num; ring)
      have hdP1 : ∀ s : ℝ, HasDerivAt (fun v => 4 * R4 * (v - a) ^ 3)
          (12 * R4 * (s - a) ^ 2) s := by
        intro s
        exact ((((hasDerivAt_id s).sub_const a).pow 3).const_mul (4 * R4)).congr_deriv
          (by norm_num; ring)
      have hcE1 : ContinuousOn E1 (Icc a u) :=
        ((((hcont1.mono hsub).sub continuousOn_const).sub
          ((continuousOn_id.sub continuousOn_const).const_mul _)).sub
          (((continuousOn_id.sub continuousOn_const).pow 2).const_mul _))
      have hcP1 : ContinuousOn (fun v => 4 * R4 * (v - a) ^ 3) (Icc a u) :=
        ((continuousOn_id.sub continuousOn_const).pow 3).const_mul _
      have hm_hi : MonotoneOn (fun s => 4 * R4 * (s - a) ^ 3 - E1 s) (Icc a u) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc a u) (hcP1.sub hcE1)
        · intro s hs; exact ((hdP1 s).sub (hdE1 s (hsub (interior_subset hs)))).differentiableAt.differentiableWithinAt
        · intro s hs
          have hmem := hsub (interior_subset hs)
          rw [((hdP1 s).sub (hdE1 s hmem)).deriv]
          linarith [(abs_le.mp (hb2 s hmem)).2]
      have hm_lo : MonotoneOn (fun s => 4 * R4 * (s - a) ^ 3 + E1 s) (Icc a u) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc a u) (hcP1.add hcE1)
        · intro s hs; exact ((hdP1 s).add (hdE1 s (hsub (interior_subset hs)))).differentiableAt.differentiableWithinAt
        · intro s hs
          have hmem := hsub (interior_subset hs)
          rw [((hdP1 s).add (hdE1 s hmem)).deriv]
          linarith [(abs_le.mp (hb2 s hmem)).1]
      have h1 := hm_hi (left_mem_Icc.mpr hu.1) (right_mem_Icc.mpr hu.1) hu.1
      have h2 := hm_lo (left_mem_Icc.mpr hu.1) (right_mem_Icc.mpr hu.1) hu.1
      dsimp [E1] at h1 h2
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    -- Step 4: `|g 0 b - (g 0 a + g 1 a (b - a) + g 2 a (b - a)^2 + g 3 a (b - a)^3)| ≤ R4 (b - a)^4`
    let E0 : ℝ → ℝ := fun s =>
      g 0 s - (g 0 a + g 1 a * (s - a) + g 2 a * (s - a) ^ 2 + g 3 a * (s - a) ^ 3)
    have hdE0 : ∀ s ∈ Icc a b, HasDerivAt E0
        (g 1 s - g 1 a - 2 * g 2 a * (s - a) - 3 * g 3 a * (s - a) ^ 2) s := by
      intro s hs
      dsimp [E0]
      have hpoly := (((hasDerivAt_const s (g 0 a)).add
        (((hasDerivAt_id s).sub_const a).const_mul (g 1 a))).add
        ((((hasDerivAt_id s).sub_const a).pow 2).const_mul (g 2 a))).add
        ((((hasDerivAt_id s).sub_const a).pow 3).const_mul (g 3 a))
      exact ((hgj.d0 s hs).sub hpoly).congr_deriv (by norm_num; ring)
    have hdP0 : ∀ s : ℝ, HasDerivAt (fun v => R4 * (v - a) ^ 4)
        (4 * R4 * (s - a) ^ 3) s := by
      intro s
      exact ((((hasDerivAt_id s).sub_const a).pow 4).const_mul R4).congr_deriv
        (by norm_num; ring)
    have hcE0 : ContinuousOn E0 (Icc a b) :=
      hcont0.sub (((continuousOn_const.add ((continuousOn_id.sub continuousOn_const).const_mul _)).add
        (((continuousOn_id.sub continuousOn_const).pow 2).const_mul _)).add
        (((continuousOn_id.sub continuousOn_const).pow 3).const_mul _))
    have hcP0 : ContinuousOn (fun v => R4 * (v - a) ^ 4) (Icc a b) :=
      ((continuousOn_id.sub continuousOn_const).pow 4).const_mul _
    have hm_hi : MonotoneOn (fun s => R4 * (s - a) ^ 4 - E0 s) (Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a b) (hcP0.sub hcE0)
      · intro s hs; exact ((hdP0 s).sub (hdE0 s (interior_subset hs))).differentiableAt.differentiableWithinAt
      · intro s hs
        have hmem := interior_subset hs
        rw [((hdP0 s).sub (hdE0 s hmem)).deriv]
        linarith [(abs_le.mp (hb1 s hmem)).2]
    have hm_lo : MonotoneOn (fun s => R4 * (s - a) ^ 4 + E0 s) (Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a b) (hcP0.add hcE0)
      · intro s hs; exact ((hdP0 s).add (hdE0 s (interior_subset hs))).differentiableAt.differentiableWithinAt
      · intro s hs
        have hmem := interior_subset hs
        rw [((hdP0 s).add (hdE0 s hmem)).deriv]
        linarith [(abs_le.mp (hb1 s hmem)).1]
    have h1 := hm_hi (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    have h2 := hm_lo (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    dsimp [E0] at h1 h2
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  intro t ht
  have hrem : |h 0 t - (h 0 tm + h 1 tm * (t - tm) + h 2 tm * (t - tm) ^ 2 +
      h 3 tm * (t - tm) ^ 3)| ≤ R4 * |t - tm| ^ 4 := by
    rcases le_or_gt tm t with hle | hgt
    · have hsub : Icc tm t ⊆ Icc ta tb := Icc_subset_Icc htm.1 ht.2
      have hjet_sub : IsNormalizedJet4On h (Icc tm t) :=
        ⟨fun s hs => hjet.d0 s (hsub hs), fun s hs => hjet.d1 s (hsub hs),
         fun s hs => hjet.d2 s (hsub hs), fun s hs => hjet.d3 s (hsub hs)⟩
      have hr := h_right hle hjet_sub fun u hu => h4_bound u (hsub hu)
      rwa [abs_of_nonneg (sub_nonneg.mpr hle)]
    · -- Reflected jet `g k s := (-1)^k * h k (-s)` on `[-tm, -t]`!
      let g : Fin 5 → ℝ → ℝ :=
        ![fun s => h 0 (-s), fun s => -h 1 (-s), fun s => h 2 (-s),
          fun s => -h 3 (-s), fun s => h 4 (-s)]
      have hmap : ∀ s ∈ Icc (-tm) (-t), -s ∈ Icc ta tb := fun s hs =>
        ⟨by linarith [ht.1, hs.2], by linarith [htm.2, hs.1]⟩
      have hgj : IsNormalizedJet4On g (Icc (-tm) (-t)) := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro s hs
        · change HasDerivAt (fun v => h 0 (-v)) (-h 1 (-s)) s
          exact ((hjet.d0 (-s) (hmap s hs)).comp s (hasDerivAt_neg s)).congr_deriv (by ring)
        · change HasDerivAt (fun v => -h 1 (-v)) (2 * h 2 (-s)) s
          exact (((hjet.d1 (-s) (hmap s hs)).comp s (hasDerivAt_neg s)).neg).congr_deriv (by ring)
        · change HasDerivAt (fun v => h 2 (-v)) (3 * (-h 3 (-s))) s
          exact ((hjet.d2 (-s) (hmap s hs)).comp s (hasDerivAt_neg s)).congr_deriv (by ring)
        · change HasDerivAt (fun v => -h 3 (-v)) (4 * h 4 (-s)) s
          exact (((hjet.d3 (-s) (hmap s hs)).comp s (hasDerivAt_neg s)).neg).congr_deriv (by ring)
      have hr := h_right (by linarith : -tm ≤ -t) hgj fun u hu => h4_bound (-u) (hmap u hu)
      have heq1 : g 0 (-t) - (g 0 (-tm) + g 1 (-tm) * (-t - -tm) + g 2 (-tm) * (-t - -tm) ^ 2 +
          g 3 (-tm) * (-t - -tm) ^ 3) =
          h 0 t - (h 0 tm + h 1 tm * (t - tm) + h 2 tm * (t - tm) ^ 2 +
            h 3 tm * (t - tm) ^ 3) := by
        change h 0 (- -t) - (h 0 (- -tm) + (-h 1 (- -tm)) * (-t - -tm) +
          h 2 (- -tm) * (-t - -tm) ^ 2 + (-h 3 (- -tm)) * (-t - -tm) ^ 3) = _
        rw [neg_neg, neg_neg]
        ring
      have heq2 : (-t - -tm) ^ 4 = |t - tm| ^ 4 := by
        rw [abs_of_neg (sub_neg.mpr hgt)]; ring
      rwa [heq1, heq2] at hr
  let P3 := h 0 tm + h 1 tm * (t - tm) + h 2 tm * (t - tm) ^ 2 + h 3 tm * (t - tm) ^ 3
  have htri : |h 0 t| ≤ |P3| + |h 0 t - P3| := by
    have := abs_add_le P3 (h 0 t - P3)
    simpa using this
  have hP3 : |P3| ≤ |h 0 tm| + |h 1 tm| * |t - tm| + |h 2 tm| * |t - tm| ^ 2 +
      |h 3 tm| * |t - tm| ^ 3 := by
    dsimp [P3]
    have t1 := abs_add_le (h 0 tm + h 1 tm * (t - tm) + h 2 tm * (t - tm) ^ 2)
      (h 3 tm * (t - tm) ^ 3)
    have t2 := abs_add_le (h 0 tm + h 1 tm * (t - tm)) (h 2 tm * (t - tm) ^ 2)
    have t3 := abs_add_le (h 0 tm) (h 1 tm * (t - tm))
    rw [abs_mul, abs_pow] at t1 t2
    rw [abs_mul] at t3
    linarith
  linarith

/-! ### 4. Horner composition `j4Horner4`, `ivTauJet4_30`, `j4AxSCtrl`, `j4Rhs`, and `checkChain` -/

def j4Scalar (s : Iv) : Jet4 :=
  ⟨s, ivZero, ivZero, ivZero, ivZero⟩

def j4Horner4 (t0 t1 t2 t3 t4 : Iv) (du : Jet4) : Jet4 :=
  let acc0 := j4Scalar t4
  let acc1 := j4Add (j4Scalar t3) (j4Mul du acc0)
  let acc2 := j4Add (j4Scalar t2) (j4Mul du acc1)
  let acc3 := j4Add (j4Scalar t1) (j4Mul du acc2)
  j4Add (j4Scalar t0) (j4Mul du acc3)

lemma j4Horner4_memAt_comp {T U_iv : Jet4} {g u : Fin 5 → ℝ → ℝ} {t : ℝ}
    (hT : T.MemAt g (u 0 t)) (hU : Jet4.MemAt U_iv u t) :
    (j4Horner4 T.c0 T.c1 T.c2 T.c3 T.c4
      ⟨ivZero, U_iv.c1, U_iv.c2, U_iv.c3, U_iv.c4⟩).MemAt (rJet4Comp g u) t := by
  let du_iv : Jet4 := ⟨ivZero, U_iv.c1, U_iv.c2, U_iv.c3, U_iv.c4⟩
  let du_r : Fin 5 → ℝ → ℝ := ![fun _ => 0, u 1, u 2, u 3, u 4]
  have hdu : du_iv.MemAt du_r t := ⟨ivZero_mem, hU.2.1, hU.2.2.1, hU.2.2.2.1, hU.2.2.2.2⟩
  let sc (k : Fin 5) : Fin 5 → ℝ → ℝ := rJet4Const (g k (u 0 t))
  have hsc0 : (j4Scalar T.c0).MemAt (sc 0) t :=
    ⟨hT.1, ivZero_mem, ivZero_mem, ivZero_mem, ivZero_mem⟩
  have hsc1 : (j4Scalar T.c1).MemAt (sc 1) t :=
    ⟨hT.2.1, ivZero_mem, ivZero_mem, ivZero_mem, ivZero_mem⟩
  have hsc2 : (j4Scalar T.c2).MemAt (sc 2) t :=
    ⟨hT.2.2.1, ivZero_mem, ivZero_mem, ivZero_mem, ivZero_mem⟩
  have hsc3 : (j4Scalar T.c3).MemAt (sc 3) t :=
    ⟨hT.2.2.2.1, ivZero_mem, ivZero_mem, ivZero_mem, ivZero_mem⟩
  have hsc4 : (j4Scalar T.c4).MemAt (sc 4) t :=
    ⟨hT.2.2.2.2, ivZero_mem, ivZero_mem, ivZero_mem, ivZero_mem⟩
  have hm := j4Add_memAt hsc0 (j4Mul_memAt hdu
    (j4Add_memAt hsc1 (j4Mul_memAt hdu
      (j4Add_memAt hsc2 (j4Mul_memAt hdu
        (j4Add_memAt hsc3 (j4Mul_memAt hdu hsc4)))))))
  unfold j4Horner4
  obtain ⟨m0, m1, m2, m3, m4⟩ := hm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · convert m0 using 1; dsimp [rJet4Comp, rJet4Add, rJet4Mul, sc, rJet4Const, du_r]; ring
  · convert m1 using 1; dsimp [rJet4Comp, rJet4Add, rJet4Mul, sc, rJet4Const, du_r]; ring
  · convert m2 using 1; dsimp [rJet4Comp, rJet4Add, rJet4Mul, sc, rJet4Const, du_r]; ring
  · convert m3 using 1; dsimp [rJet4Comp, rJet4Add, rJet4Mul, sc, rJet4Const, du_r]; ring
  · convert m4 using 1; dsimp [rJet4Comp, rJet4Add, rJet4Mul, sc, rJet4Const, du_r]; ring

/-- Monotone endpoint interval enclosure of `Real.smoothTransition (xInt / odeScale)`. -/
def ivTauMono30 (xInt : Int) : Iv :=
  let invX := ivDivPos ivOne ⟨xInt, xInt⟩
  let invY := ivDivPos ivOne ⟨odeScale - xInt, odeScale - xInt⟩
  let e1 := ivExpNegPos30 invX
  let e2 := ivExpNegPos30 invY
  let esum := ivAdd e1 e2
  if esum.lo ≤ 0 then ⟨0, odeScale⟩
  else
    let tm := ivDivPos e1 esum
    ⟨max 0 tm.lo, min odeScale tm.hi⟩

/-- Direct piece-hull + algebraic `Jet4` enclosure of `Real.smoothTransition` matching
`iv_tau_jet4_30` in `save_certs.py` bit-for-bit. -/
def ivTauJet4_30 (xIv : Iv) : Jet4 :=
  let loCut := floordiv odeScale 60
  let hiCut := floordiv (59 * odeScale) 60
  let p0 : Option Jet4 :=
    if xIv.lo ≤ 0 then some ⟨ivZero, ivZero, ivZero, ivZero, ivZero⟩ else none
  let p1 : Option Jet4 :=
    if 0 < xIv.hi ∧ xIv.lo < loCut then
      some ⟨⟨0, odeCollar⟩, ⟨0, odeCollar⟩, ⟨-odeCollar, odeCollar⟩,
            ⟨-odeCollar, odeCollar⟩, ⟨-odeCollar, odeCollar⟩⟩
    else none
  let p2 : Option Jet4 :=
    if loCut ≤ xIv.hi ∧ xIv.lo ≤ hiCut then
      let a := max loCut xIv.lo
      let b := min hiCut xIv.hi
      let ta := ivTauMono30 a
      let tb := if a < b then ivTauMono30 b else ta
      let s0 : Iv := ⟨ta.lo, tb.hi⟩
      let invX := ivDivPos ivOne ⟨a, b⟩
      let invY := ivDivPos ivOne ⟨odeScale - b, odeScale - a⟩
      let ix2 := ivSq invX
      let ix3 := ivMul ix2 invX
      let ix4 := ivSq ix2
      let ix5 := ivMul ix4 invX
      let iy2 := ivSq invY
      let iy3 := ivMul iy2 invY
      let iy4 := ivSq iy2
      let iy5 := ivMul iy4 invY
      let dphi : Jet4 :=
        ⟨ivZero, ivAdd iy2 ix2, ivSub iy3 ix3, ivAdd iy4 ix4, ivSub iy5 ix5⟩
      let oneSubS0 := ivSub ivOne s0
      let oneSub2S0 := ivSub ivOne (ivCmul 2 1 s0)
      let s1 := ivMul s0 oneSubS0
      let s2 := ivCmul 1 2 (ivMul s1 oneSub2S0)
      let s3 := ivCmul 1 3 (ivSub (ivMul s2 oneSub2S0) (ivSq s1))
      let s4 := ivCmul 1 4 (ivSub (ivMul s3 oneSub2S0) (ivCmul 2 1 (ivMul s1 s2)))
      some (j4Horner4 s0 s1 s2 s3 s4 dphi)
    else none
  let p3 : Option Jet4 :=
    if hiCut < xIv.hi ∧ xIv.lo < odeScale then
      some ⟨⟨odeScale - odeCollar, odeScale⟩, ⟨0, odeCollar⟩, ⟨-odeCollar, odeCollar⟩,
            ⟨-odeCollar, odeCollar⟩, ⟨-odeCollar, odeCollar⟩⟩
    else none
  let p4 : Option Jet4 :=
    if odeScale ≤ xIv.hi then some ⟨ivOne, ivZero, ivZero, ivZero, ivZero⟩ else none
  let mergeOpt (acc : Option Jet4) (nxt : Option Jet4) : Option Jet4 :=
    match acc, nxt with
    | none, y => y
    | some x, none => some x
    | some x, some y => some (ivHull5 x y)
  match mergeOpt (mergeOpt (mergeOpt (mergeOpt p0 p1) p2) p3) p4 with
  | some res => res
  | none => ⟨⟨0, odeScale⟩, ivZero, ivZero, ivZero, ivZero⟩

def j4CompTau (u : Jet4) : Jet4 :=
  let t := ivTauJet4_30 u.c0
  j4Horner4 t.c0 t.c1 t.c2 t.c3 t.c4 ⟨ivZero, u.c1, u.c2, u.c3, u.c4⟩

def j4AxSCtrl (rho B : Jet4) : Jet4 :=
  let uG := j4Add (j4Cmul (-20) 7 B) (j4Const (-22) 7)
  let gNeg := j4CompTau uG
  let uWo := j4Add (j4Cmul (-20) 9 B) (j4Const (-35) 9)
  let wOut := j4CompTau uWo
  let linO1 := j4Cmul (-9) 5 B
  let linO2 := j4Add (j4Const 36 25) (j4Cmul 23 5 B)
  let sOut := j4Mul gNeg (j4Add linO1 (j4Mul wOut linO2))
  let uTi := j4Add (j4Cmul (-25) 2 rho) (j4Const (-7) 4)
  let tIn := j4CompTau uTi
  let uWi := j4Add (j4Cmul 20 9 B) (j4Const (-30) 9)
  let wIn := j4CompTau uWi
  let linI2 := j4Add (j4Const 7 50) (j4Cmul (-14) 5 B)
  let sIn := j4Mul tIn (j4Add (j4Const 13 10) (j4Mul wIn linI2))
  j4Add sOut sIn

/-- Flat 5-vector type (zero `Fin` overhead in `decide`). -/
structure V5 (α : Type) where
  x0 : α
  x1 : α
  x2 : α
  x3 : α
  x4 : α
  deriving DecidableEq, Repr

@[inline] def V5.get {α : Type} (v : V5 α) : Fin 5 → α
  | ⟨0, _⟩ => v.x0
  | ⟨1, _⟩ => v.x1
  | ⟨2, _⟩ => v.x2
  | ⟨3, _⟩ => v.x3
  | ⟨4, _⟩ => v.x4

def j4Rhs (rho : Jet4) (y : V5 Jet4) : V5 Jet4 :=
  let r := y.x0; let rp := y.x1; let d := y.x2; let q0 := y.x3; let B := y.x4
  let S := j4AxSCtrl rho B
  let B2 := j4Sq B
  let S2 := j4Sq S
  let A2 := j4Cmul 1 4 (j4Sub (j4Sub S2 (j4Cmul 4 1 B2)) (j4Const 1 1))
  let A0 := j4Add
    (j4Mul (j4Sub (j4Cmul (-1) 1 A2) (j4Const 1 2)) q0)
    (j4Mul (j4Sub B2 (j4Cmul 1 2 S2)) d)
  let qd := j4Add q0 d
  let J0 := j4Sub
    (j4Cmul 2 1 (j4Mul B2 (j4Mul q0 qd)))
    (j4Cmul 1 2 (j4Mul S2 (j4Sq qd)))
  let invR := j4InvPos r
  let dr := rp
  let drp := j4Add
    (j4Cmul 1 2 (j4Mul (j4Sub (j4Const 1 1) (j4Sq rp)) invR))
    (j4Cmul 1 4 (j4Mul r J0))
  let dd := j4Mul
    (j4Mul d invR)
    (j4Add
      (j4Mul (j4Sub (j4Add (j4Cmul (-2) 1 B2) (j4Cmul 1 2 S2)) (j4Const 3 2)) rp)
      (j4Cmul 3 1 B))
  let dq0 := j4Mul
    (j4Sub (j4Mul (j4Sub (j4Cmul 2 1 A0) q0) rp) (j4Mul B d))
    invR
  let B3 := j4Mul B2 B
  let numBRp := j4Sub (j4Sub (j4Cmul 2 1 B3) (j4Cmul 1 2 (j4Mul B S2))) (j4Cmul 3 2 B)
  let numB := j4Sub
    (j4Sub (j4Sub (j4Sub (j4Mul numBRp rp) B2) (j4Cmul 1 2 S2)) (j4Cmul 2 1 S))
    (j4Const 1 2)
  let dB := j4Mul numB invR
  ⟨dr, drp, dd, dq0, dB⟩

/-- Scaled degree-4 polynomial `P(u) = (c0 + c1 u + c2 u² + c3 u³ + c4 u⁴) / odeScale`. -/
structure Poly4 where
  p0 : Int
  p1 : Int
  p2 : Int
  p3 : Int
  p4 : Int
  deriving DecidableEq, Repr

@[inline] def polyEndVal (p : Poly4) : Int :=
  p.p0 + p.p1 + p.p2 + p.p3 + p.p4

def evalPolyJet4AndDP (poly : Poly4) (uIv : Iv) (hNum hDen : Int) : Jet4 × Jet4 :=
  let duDt := ivConst hDen hNum
  let uJ4 : Jet4 := ⟨uIv, duDt, ivZero, ivZero, ivZero⟩
  let acc0 := j4Scalar ⟨poly.p4, poly.p4⟩
  let acc1 := j4Add (j4Scalar ⟨poly.p3, poly.p3⟩) (j4Mul uJ4 acc0)
  let acc2 := j4Add (j4Scalar ⟨poly.p2, poly.p2⟩) (j4Mul uJ4 acc1)
  let acc3 := j4Add (j4Scalar ⟨poly.p1, poly.p1⟩) (j4Mul uJ4 acc2)
  let acc := j4Add (j4Scalar ⟨poly.p0, poly.p0⟩) (j4Mul uJ4 acc3)
  let dP : Jet4 := ⟨acc.c1, ivCmul 2 1 acc.c2, ivCmul 3 1 acc.c3, ivCmul 4 1 acc.c4, ivZero⟩
  (acc, dP)

@[inline] def ivTauDTau30 (xIv : Iv) : Iv × Iv :=
  let j := ivTauJet4_30 xIv
  (j.c0, j.c1)

def ivSAndDSB (rhoIv BIv : Iv) : Iv × Iv :=
  let uG := ivAdd (ivCmul (-20) 7 BIv) (ivConst (-22) 7)
  let (g, dgU) := ivTauDTau30 uG
  let dg := ivCmul (-20) 7 dgU
  let uWo := ivAdd (ivCmul (-20) 9 BIv) (ivConst (-35) 9)
  let (wo, dwoU) := ivTauDTau30 uWo
  let dwo := ivCmul (-20) 9 dwoU
  let linO1 := ivCmul (-9) 5 BIv
  let linO2 := ivAdd (ivConst 36 25) (ivCmul 23 5 BIv)
  let innerO := ivAdd linO1 (ivMul wo linO2)
  let dinnerO := ivAdd (ivConst (-9) 5) (ivAdd (ivMul dwo linO2) (ivCmul 23 5 wo))
  let sOut := ivMul g innerO
  let dsOut := ivAdd (ivMul dg innerO) (ivMul g dinnerO)
  let uTi := ivAdd (ivCmul (-25) 2 rhoIv) (ivConst (-7) 4)
  let (ti, _) := ivTauDTau30 uTi
  let uWi := ivAdd (ivCmul 20 9 BIv) (ivConst (-30) 9)
  let (wi, dwiU) := ivTauDTau30 uWi
  let dwi := ivCmul 20 9 dwiU
  let linI2 := ivAdd (ivConst 7 50) (ivCmul (-14) 5 BIv)
  let innerI := ivAdd (ivConst 13 10) (ivMul wi linI2)
  let dinnerI := ivAdd (ivMul dwi linI2) (ivCmul (-14) 5 wi)
  let sIn := ivMul ti innerI
  let dsIn := ivMul ti dinnerI
  (ivAdd sOut sIn, ivAdd dsOut dsIn)

def ivJacOnly (rhoIv : Iv) (yIv : V5 Iv) : V5 (V5 Iv) :=
  let r := yIv.x0; let rp := yIv.x1; let d := yIv.x2; let q0 := yIv.x3; let B := yIv.x4
  let (S, dSB) := ivSAndDSB rhoIv B
  let z := ivZero
  let one := ivOne
  let invR := ivDivPos one r
  let invR2 := ivSq invR
  let B2 := ivSq B
  let S2 := ivSq S
  let qd := ivAdd q0 d
  let qd2 := ivSq qd
  let J0 := ivSub (ivCmul 2 1 (ivMul B2 (ivMul q0 qd))) (ivCmul 1 2 (ivMul S2 qd2))
  let J0_d := ivSub (ivCmul 2 1 (ivMul B2 q0)) (ivMul S2 qd)
  let J0_q0 := ivSub (ivCmul 2 1 (ivMul B2 (ivAdd (ivCmul 2 1 q0) d))) (ivMul S2 qd)
  let J0_B := ivSub (ivCmul 4 1 (ivMul B (ivMul q0 qd))) (ivMul (ivMul S dSB) qd2)
  let row0 : V5 Iv := ⟨z, one, z, z, z⟩
  let j10 := ivAdd (ivCmul (-1) 2 (ivMul (ivSub one (ivSq rp)) invR2)) (ivCmul 1 4 J0)
  let j11 := ivNeg (ivMul rp invR)
  let j12 := ivCmul 1 4 (ivMul r J0_d)
  let j13 := ivCmul 1 4 (ivMul r J0_q0)
  let j14 := ivCmul 1 4 (ivMul r J0_B)
  let row1 : V5 Iv := ⟨j10, j11, j12, j13, j14⟩
  let c2Rp := ivSub (ivAdd (ivCmul (-2) 1 B2) (ivCmul 1 2 S2)) (ivConst 3 2)
  let G2 := ivAdd (ivMul c2Rp rp) (ivCmul 3 1 B)
  let dInvR := ivMul d invR
  let j20 := ivNeg (ivMul (ivMul d invR2) G2)
  let j21 := ivMul dInvR c2Rp
  let j22 := ivMul invR G2
  let dc2B := ivAdd (ivCmul (-4) 1 B) (ivMul S dSB)
  let j24 := ivMul dInvR (ivAdd (ivMul dc2B rp) (ivConst 3 1))
  let row2 : V5 Iv := ⟨j20, j21, j22, z, j24⟩
  let c3Q := ivCmul 1 2 (ivSub (ivSub (ivCmul 4 1 B2) S2) (ivConst 3 1))
  let c3D := ivSub (ivCmul 2 1 B2) S2
  let twoA0Q := ivAdd (ivMul c3Q q0) (ivMul c3D d)
  let num3 := ivSub (ivMul twoA0Q rp) (ivMul B d)
  let j30 := ivNeg (ivMul num3 invR2)
  let j31 := ivMul twoA0Q invR
  let j32 := ivMul (ivSub (ivMul c3D rp) B) invR
  let j33 := ivMul (ivMul c3Q rp) invR
  let dc3Q := ivSub (ivCmul 4 1 B) (ivMul S dSB)
  let dc3D := ivSub (ivCmul 4 1 B) (ivCmul 2 1 (ivMul S dSB))
  let dnum3B := ivSub (ivMul (ivAdd (ivMul dc3Q q0) (ivMul dc3D d)) rp) d
  let j34 := ivMul dnum3B invR
  let row3 : V5 Iv := ⟨j30, j31, j32, j33, j34⟩
  let B3 := ivMul B2 B
  let c4Rp := ivSub (ivSub (ivCmul 2 1 B3) (ivCmul 1 2 (ivMul B S2))) (ivCmul 3 2 B)
  let num4 := ivSub (ivSub (ivSub (ivSub (ivMul c4Rp rp) B2) (ivCmul 1 2 S2)) (ivCmul 2 1 S))
    (ivConst 1 2)
  let j40 := ivNeg (ivMul num4 invR2)
  let j41 := ivMul c4Rp invR
  let dc4Rp := ivSub
    (ivSub (ivCmul 6 1 B2) (ivCmul 1 2 (ivAdd S2 (ivCmul 2 1 (ivMul B (ivMul S dSB))))))
    (ivConst 3 2)
  let dnum4B := ivSub (ivSub (ivMul dc4Rp rp) (ivCmul 2 1 B)) (ivMul (ivAdd S (ivConst 2 1)) dSB)
  let j44 := ivMul dnum4B invR
  let row4 : V5 Iv := ⟨j40, j41, z, z, j44⟩
  ⟨row0, row1, row2, row3, row4⟩

/-- Certified segment record storing `t0, t1`, the 5 degree-4 polynomial approximations,
and the 4 certified sub-interval error bounds `e1, e2, e3, e4`. -/
structure SegCert where
  t0 : Int
  t1 : Int
  polys : V5 Poly4
  e1 : V5 Int
  e2 : V5 Int
  e3 : V5 Int
  e4 : V5 Int
  deriving DecidableEq, Repr

@[inline] def subTube5 (Piv : V5 Jet4) (eHi : V5 Int) : V5 Iv :=
  ⟨⟨Piv.x0.c0.lo - eHi.x0, Piv.x0.c0.hi + eHi.x0⟩,
   ⟨Piv.x1.c0.lo - eHi.x1, Piv.x1.c0.hi + eHi.x1⟩,
   ⟨Piv.x2.c0.lo - eHi.x2, Piv.x2.c0.hi + eHi.x2⟩,
   ⟨Piv.x3.c0.lo - eHi.x3, Piv.x3.c0.hi + eHi.x3⟩,
   ⟨Piv.x4.c0.lo - eHi.x4, Piv.x4.c0.hi + eHi.x4⟩⟩

def checkRowMetzler (signDir dsNum dsDen dt1 dt2 dt3 dt4 : Int)
    (dPmid Fmid Fiv : Jet4) (jRow : V5 Iv) (jDiag : Iv)
    (eLoI eHiI eCurI eNextI : Int) (offSum : Int) : Bool :=
  let sF0 := if signDir == 1 then Fmid.c0 else ivNeg Fmid.c0
  let sF1 := if signDir == 1 then Fmid.c1 else ivNeg Fmid.c1
  let sF2 := if signDir == 1 then Fmid.c2 else ivNeg Fmid.c2
  let sF3 := if signDir == 1 then Fmid.c3 else ivNeg Fmid.c3
  let sF4 := if signDir == 1 then Fiv.c4 else ivNeg Fiv.c4
  let r0 := ivAbsHi (ivSub dPmid.c0 sF0)
  let r1 := ivAbsHi (ivSub dPmid.c1 sF1)
  let r2 := ivAbsHi (ivSub dPmid.c2 sF2)
  let r3 := ivAbsHi (ivSub dPmid.c3 sF3)
  let r4 := ivAbsHi (ivSub ivZero sF4)
  let resI := r0 + ceildiv (r1 * dt1) odeScale + ceildiv (r2 * dt2) odeScale +
              ceildiv (r3 * dt3) odeScale + ceildiv (r4 * dt4) odeScale
  let jii := if signDir == 1 then jDiag.hi else -jDiag.lo
  let diag := if jii ≤ 0 then -floordiv ((-jii) * eLoI) odeScale
              else ceildiv (jii * eHiI) odeScale
  let _ := jRow
  decide ((diag + offSum + resI) * dsNum < (eNextI - eCurI) * dsDen)

def checkSub (t0Int hInt m signDir : Int) (polys : V5 Poly4) (eCur eNext : V5 Int) : Bool :=
  let dsNum := hInt
  let dsDen := odeTDen * 4
  let dt1 := (ivConst dsNum (2 * dsDen)).hi
  let dt2 := ceildiv (dt1 * dt1) odeScale
  let dt3 := ceildiv (dt2 * dt1) odeScale
  let dt4 := ceildiv (dt2 * dt2) odeScale
  let uIv : Iv := ⟨(ivConst m 4).lo, (ivConst (m + 1) 4).hi⟩
  let uMid := ivConst (2 * m + 1) 8
  let r1n := signDir * (t0Int * 4 + m * hInt)
  let r2n := signDir * (t0Int * 4 + (m + 1) * hInt)
  let rlo := min r1n r2n
  let rhi := max r1n r2n
  let rhoIv : Iv := ⟨floordiv (rlo * odeScale) dsDen, ceildiv (rhi * odeScale) dsDen⟩
  let rhoMid := ivConst (signDir * (2 * t0Int * 4 + (2 * m + 1) * hInt)) (2 * dsDen)
  let drho : Iv := ⟨signDir * odeScale, signDir * odeScale⟩
  let (pm0, dpm0) := evalPolyJet4AndDP polys.x0 uMid hInt odeTDen
  let (pm1, dpm1) := evalPolyJet4AndDP polys.x1 uMid hInt odeTDen
  let (pm2, dpm2) := evalPolyJet4AndDP polys.x2 uMid hInt odeTDen
  let (pm3, dpm3) := evalPolyJet4AndDP polys.x3 uMid hInt odeTDen
  let (pm4, dpm4) := evalPolyJet4AndDP polys.x4 uMid hInt odeTDen
  let (piv0, _) := evalPolyJet4AndDP polys.x0 uIv hInt odeTDen
  let (piv1, _) := evalPolyJet4AndDP polys.x1 uIv hInt odeTDen
  let (piv2, _) := evalPolyJet4AndDP polys.x2 uIv hInt odeTDen
  let (piv3, _) := evalPolyJet4AndDP polys.x3 uIv hInt odeTDen
  let (piv4, _) := evalPolyJet4AndDP polys.x4 uIv hInt odeTDen
  if !(decide (0 < pm0.c0.lo ∧ 0 < piv0.c0.lo)) then false
  else
    let Pmid : V5 Jet4 := ⟨pm0, pm1, pm2, pm3, pm4⟩
    let Piv : V5 Jet4 := ⟨piv0, piv1, piv2, piv3, piv4⟩
    let eHi : V5 Int :=
      ⟨max eCur.x0 eNext.x0, max eCur.x1 eNext.x1, max eCur.x2 eNext.x2,
       max eCur.x3 eNext.x3, max eCur.x4 eNext.x4⟩
    let eLo : V5 Int :=
      ⟨min eCur.x0 eNext.x0, min eCur.x1 eNext.x1, min eCur.x2 eNext.x2,
       min eCur.x3 eNext.x3, min eCur.x4 eNext.x4⟩
    if !(decide (0 < eLo.x0 ∧ 0 < eLo.x1 ∧ 0 < eLo.x2 ∧ 0 < eLo.x3 ∧ 0 < eLo.x4)) then false
    else
      let yTube := subTube5 Piv eHi
      if !(decide (7 * odeScale ≤ 50 * yTube.x0.lo ∧ yTube.x0.hi ≤ 10 * odeScale ∧
          -4 * odeScale ≤ yTube.x1.lo ∧ yTube.x1.hi ≤ 4 * odeScale ∧
          -15 * odeScale ≤ yTube.x2.lo ∧ yTube.x2.hi ≤ 15 * odeScale ∧
          -30 * odeScale ≤ yTube.x3.lo ∧ yTube.x3.hi ≤ 30 * odeScale ∧
          -10 * odeScale ≤ yTube.x4.lo ∧ yTube.x4.hi ≤ 10 * odeScale)) then false
      else
        let Fmid := j4Rhs ⟨rhoMid, drho, ivZero, ivZero, ivZero⟩ Pmid
        let Fiv := j4Rhs ⟨rhoIv, drho, ivZero, ivZero, ivZero⟩ Piv
        let Jm := ivJacOnly rhoIv yTube
        let cTerm (jiv : Iv) (eh : Int) : Int := ceildiv (ivAbsHi jiv * eh) odeScale
        let off0 := cTerm Jm.x0.x1 eHi.x1 + cTerm Jm.x0.x2 eHi.x2 +
                    cTerm Jm.x0.x3 eHi.x3 + cTerm Jm.x0.x4 eHi.x4
        let off1 := cTerm Jm.x1.x0 eHi.x0 + cTerm Jm.x1.x2 eHi.x2 +
                    cTerm Jm.x1.x3 eHi.x3 + cTerm Jm.x1.x4 eHi.x4
        let off2 := cTerm Jm.x2.x0 eHi.x0 + cTerm Jm.x2.x1 eHi.x1 +
                    cTerm Jm.x2.x3 eHi.x3 + cTerm Jm.x2.x4 eHi.x4
        let off3 := cTerm Jm.x3.x0 eHi.x0 + cTerm Jm.x3.x1 eHi.x1 +
                    cTerm Jm.x3.x2 eHi.x2 + cTerm Jm.x3.x4 eHi.x4
        let off4 := cTerm Jm.x4.x0 eHi.x0 + cTerm Jm.x4.x1 eHi.x1 +
                    cTerm Jm.x4.x2 eHi.x2 + cTerm Jm.x4.x3 eHi.x3
        checkRowMetzler signDir dsNum dsDen dt1 dt2 dt3 dt4 dpm0 Fmid.x0 Fiv.x0 Jm.x0 Jm.x0.x0
            eLo.x0 eHi.x0 eCur.x0 eNext.x0 off0 &&
        checkRowMetzler signDir dsNum dsDen dt1 dt2 dt3 dt4 dpm1 Fmid.x1 Fiv.x1 Jm.x1 Jm.x1.x1
            eLo.x1 eHi.x1 eCur.x1 eNext.x1 off1 &&
        checkRowMetzler signDir dsNum dsDen dt1 dt2 dt3 dt4 dpm2 Fmid.x2 Fiv.x2 Jm.x2 Jm.x2.x2
            eLo.x2 eHi.x2 eCur.x2 eNext.x2 off2 &&
        checkRowMetzler signDir dsNum dsDen dt1 dt2 dt3 dt4 dpm3 Fmid.x3 Fiv.x3 Jm.x3 Jm.x3.x3
            eLo.x3 eHi.x3 eCur.x3 eNext.x3 off3 &&
        checkRowMetzler signDir dsNum dsDen dt1 dt2 dt3 dt4 dpm4 Fmid.x4 Fiv.x4 Jm.x4 Jm.x4.x4
            eLo.x4 eHi.x4 eCur.x4 eNext.x4 off4

def checkSeg (signDir tPrev : Int) (prevEnd prevE : V5 Int) (seg : SegCert) :
    Option (Int × V5 Int × V5 Int) :=
  let hInt := seg.t1 - seg.t0
  if !(decide (seg.t0 == tPrev ∧ 0 < hInt)) then none
  else
    let eInit : V5 Int :=
      ⟨prevE.x0 + (prevEnd.x0 - seg.polys.x0.p0).natAbs,
       prevE.x1 + (prevEnd.x1 - seg.polys.x1.p0).natAbs,
       prevE.x2 + (prevEnd.x2 - seg.polys.x2.p0).natAbs,
       prevE.x3 + (prevEnd.x3 - seg.polys.x3.p0).natAbs,
       prevE.x4 + (prevEnd.x4 - seg.polys.x4.p0).natAbs⟩
    if checkSub seg.t0 hInt 0 signDir seg.polys eInit seg.e1 &&
       checkSub seg.t0 hInt 1 signDir seg.polys seg.e1 seg.e2 &&
       checkSub seg.t0 hInt 2 signDir seg.polys seg.e2 seg.e3 &&
       checkSub seg.t0 hInt 3 signDir seg.polys seg.e3 seg.e4 then
      let endVal : V5 Int :=
        ⟨polyEndVal seg.polys.x0, polyEndVal seg.polys.x1, polyEndVal seg.polys.x2,
         polyEndVal seg.polys.x3, polyEndVal seg.polys.x4⟩
      some (seg.t1, endVal, seg.e4)
    else none

def checkSegList (signDir tCur : Int) (curEnd curE : V5 Int) :
    List SegCert → Option (Int × V5 Int × V5 Int)
  | [] => some (tCur, curEnd, curE)
  | seg :: rest =>
    match checkSeg signDir tCur curEnd curE seg with
    | none => none
    | some (tNext, nextEnd, nextE) => checkSegList signDir tNext nextEnd nextE rest

end TruthMines.VacuumApparentHorizonPenrose
