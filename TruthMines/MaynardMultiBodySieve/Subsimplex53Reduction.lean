import TruthMines.MaynardMultiBodySieve.MultiBodyCorrelations
import TruthMines.TwinPrimeActiveTubeBounds.SimplexPolynomials

/-!
# 2D Sub-Simplex Dual-Weight Reduction for `M_{53} ≤ (53 / 52) log 53 - 1 / 10000`

Connects the infinite-dimensional dual-weight sub-simplex coercivity theorem
`standardMaynardConstant_le_of_subsimplexDualWeights` (`SubsimplexDefect.lean`) to the explicit
29-term symmetric rational-polynomial 2D dual weight on `R_2` verified by outward-rounded Taylor
interval branch-and-bound in `certificates/maynard-multibody-sieve/` (Claim `subsimplex-defect-53`).

All 1D marginal fiber integrals of the 29-term dual weight `subsimplex53DualG` are evaluated in
closed rational-logarithmic form inside the Lean 4 kernel via FTC, reducing the `L^2(R_{53})`
bound `M_{53} ≤ (53 / 52) log 53 - 1 / 10000` (with zero out-of-basis truncation error) to two
pointwise positivity inequalities on the 2D triangle `R_2`.
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory
open TruthMines.TwinPrimeActiveTubeBounds

namespace TruthMines.MaynardMultiBodySieve

/-- Specification of one symmetrized 2D rational or polynomial dual-weight basis term on `R_2`,
matching `witness_subsimplex53.json`. -/
structure Subsimplex2DTerm where
  /-- `true` for rational pole channel `(1 + p u)⁻¹`, `false` for monomial `u ^ p`. -/
  isRat : Bool
  /-- First pole scale `a` or exponent `i`. -/
  p1 : ℕ
  /-- Second pole scale `b` or exponent `j`. -/
  p2 : ℕ
  /-- Rational coefficient `num / den`. -/
  coeff : ℝ

/-- 1D dual-weight basis function `(1 + p u)⁻¹` (`isRat = true`) or `u ^ p` (`isRat = false`). -/
noncomputable def evalSubsimplexBasis1D (isRat : Bool) (p : ℕ) (u : ℝ) : ℝ :=
  if isRat then (1 + (p : ℝ) * u)⁻¹ else u ^ p

/-- Exact closed-form 1D integral `∫_0^L evalSubsimplexBasis1D isRat p u du` for `0 ≤ L`. -/
noncomputable def intSubsimplexBasis1D (isRat : Bool) (p : ℕ) (L : ℝ) : ℝ :=
  if isRat then
    if p = 0 then L else Real.log (1 + (p : ℝ) * L) / (p : ℝ)
  else
    L ^ (p + 1) / ((p : ℝ) + 1)

lemma continuousOn_evalSubsimplexBasis1D_Ici (isRat : Bool) (p : ℕ) :
    ContinuousOn (evalSubsimplexBasis1D isRat p) (Set.Ici (0 : ℝ)) := by
  unfold evalSubsimplexBasis1D
  cases isRat
  · simpa using (continuous_pow p).continuousOn
  · exact continuousOn_rationalChannel_Ici (A := (p : ℝ)) (Nat.cast_nonneg p)

lemma continuousOn_intSubsimplexBasis1D_Ici (isRat : Bool) (p : ℕ) :
    ContinuousOn (intSubsimplexBasis1D isRat p) (Set.Ici (0 : ℝ)) := by
  unfold intSubsimplexBasis1D
  cases isRat
  · simpa using ((continuous_pow (p + 1)).div_const ((p : ℝ) + 1)).continuousOn
  · simp only [↓reduceIte]
    by_cases hp : p = 0
    · subst hp
      exact continuousOn_id
    · simp only [hp, ↓reduceIte]
      have hlog : ContinuousOn (fun L : ℝ => Real.log (1 + (p : ℝ) * L)) (Set.Ici (0 : ℝ)) :=
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).log
          (fun L hL => by
            have hL0 : 0 ≤ L := hL
            have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
            exact ne_of_gt (by dsimp; nlinarith))
      exact hlog.div_const (p : ℝ)

/-- Exact FTC evaluation of the 1D basis fiber integral `∫_0^L φ(u) du` for `0 ≤ L`. -/
theorem intervalIntegral_evalSubsimplexBasis1D (isRat : Bool) (p : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    (∫ u in (0 : ℝ)..L, evalSubsimplexBasis1D isRat p u) = intSubsimplexBasis1D isRat p L := by
  unfold evalSubsimplexBasis1D intSubsimplexBasis1D
  cases isRat
  · simpa using intervalIntegral_pow_zero_left p L
  · simp only [↓reduceIte]
    by_cases hp : p = 0
    · subst hp
      simp [intervalIntegral.integral_const]
    · simp only [hp, ↓reduceIte]
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
      have hkern := rationalCollarKernel_zero_one (A := (p : ℝ)) hp_pos hL
      unfold rationalCollarKernel rationalChannel at hkern
      simpa using hkern

/-- Pointwise evaluation of a symmetrized 2D basis term at `(x, y) ∈ R_2`, matching the matrix
symmetrization `c_mat[i1][i2]` in `verify_subsimplex53.cpp` and `independent_verify53.py`. -/
noncomputable def evalSubsimplex2DTerm (t : Subsimplex2DTerm) (x y : ℝ) : ℝ :=
  if t.p1 = t.p2 then
    t.coeff * evalSubsimplexBasis1D t.isRat t.p1 x * evalSubsimplexBasis1D t.isRat t.p1 y
  else
    t.coeff * (evalSubsimplexBasis1D t.isRat t.p1 x * evalSubsimplexBasis1D t.isRat t.p2 y +
      evalSubsimplexBasis1D t.isRat t.p2 x * evalSubsimplexBasis1D t.isRat t.p1 y)

lemma evalSubsimplex2DTerm_comm (t : Subsimplex2DTerm) (x y : ℝ) :
    evalSubsimplex2DTerm t y x = evalSubsimplex2DTerm t x y := by
  unfold evalSubsimplex2DTerm
  by_cases h : t.p1 = t.p2
  · simp only [h, ↓reduceIte]; ring
  · simp only [h, ↓reduceIte]; ring

/-- Closed-form 1D marginal fiber integral `∫_0^{1 - s} evalSubsimplex2DTerm t u s du` for `s ∈ [0, 1]`. -/
noncomputable def marginalSubsimplex2DTerm (t : Subsimplex2DTerm) (s : ℝ) : ℝ :=
  if t.p1 = t.p2 then
    t.coeff * intSubsimplexBasis1D t.isRat t.p1 (1 - s) * evalSubsimplexBasis1D t.isRat t.p1 s
  else
    t.coeff * (intSubsimplexBasis1D t.isRat t.p1 (1 - s) * evalSubsimplexBasis1D t.isRat t.p2 s +
      intSubsimplexBasis1D t.isRat t.p2 (1 - s) * evalSubsimplexBasis1D t.isRat t.p1 s)

lemma intervalIntegral_evalSubsimplex2DTerm (t : Subsimplex2DTerm) {s : ℝ}
    (_hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∫ u in (0 : ℝ)..(1 - s), evalSubsimplex2DTerm t u s) = marginalSubsimplex2DTerm t s := by
  have hL : 0 ≤ 1 - s := by linarith
  unfold evalSubsimplex2DTerm marginalSubsimplex2DTerm
  by_cases h : t.p1 = t.p2
  · simp only [h, ↓reduceIte]
    have hfn : (fun u : ℝ =>
        t.coeff * evalSubsimplexBasis1D t.isRat t.p2 u * evalSubsimplexBasis1D t.isRat t.p2 s) =
        fun u : ℝ =>
          (t.coeff * evalSubsimplexBasis1D t.isRat t.p2 s) * evalSubsimplexBasis1D t.isRat t.p2 u := by
      ext u; ring
    rw [hfn, intervalIntegral.integral_const_mul,
      intervalIntegral_evalSubsimplexBasis1D t.isRat t.p2 hL]
    ring
  · simp only [h, ↓reduceIte]
    have hc1 : IntervalIntegrable
        (fun u : ℝ => evalSubsimplexBasis1D t.isRat t.p1 u * evalSubsimplexBasis1D t.isRat t.p2 s)
        volume 0 (1 - s) :=
      (((continuousOn_evalSubsimplexBasis1D_Ici t.isRat t.p1).mono
        (fun u hu => hu.1)).mul continuousOn_const).intervalIntegrable_of_Icc hL
    have hc2 : IntervalIntegrable
        (fun u : ℝ => evalSubsimplexBasis1D t.isRat t.p2 u * evalSubsimplexBasis1D t.isRat t.p1 s)
        volume 0 (1 - s) :=
      (((continuousOn_evalSubsimplexBasis1D_Ici t.isRat t.p2).mono
        (fun u hu => hu.1)).mul continuousOn_const).intervalIntegrable_of_Icc hL
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hc1 hc2]
    simp_rw [intervalIntegral.integral_mul_const,
      intervalIntegral_evalSubsimplexBasis1D t.isRat t.p1 hL,
      intervalIntegral_evalSubsimplexBasis1D t.isRat t.p2 hL]

/-- Explicit 29-term 2D dual-weight specification from `witness_subsimplex53.json`. -/
noncomputable def subsimplex53Terms : List Subsimplex2DTerm := [
  { isRat := true, p1 := 0, p2 := 0, coeff := (-258586 : ℝ) / 1000000 },
  { isRat := true, p1 := 0, p2 := 4, coeff := (97755 : ℝ) / 1000000 },
  { isRat := true, p1 := 0, p2 := 14, coeff := (87926 : ℝ) / 1000000 },
  { isRat := true, p1 := 0, p2 := 32, coeff := (-676526 : ℝ) / 1000000 },
  { isRat := true, p1 := 0, p2 := 52, coeff := (828171 : ℝ) / 1000000 },
  { isRat := true, p1 := 0, p2 := 90, coeff := (-283790 : ℝ) / 1000000 },
  { isRat := true, p1 := 4, p2 := 4, coeff := (-251653 : ℝ) / 1000000 },
  { isRat := true, p1 := 4, p2 := 14, coeff := (-291254 : ℝ) / 1000000 },
  { isRat := true, p1 := 4, p2 := 32, coeff := (5975543 : ℝ) / 1000000 },
  { isRat := true, p1 := 4, p2 := 52, coeff := (-8238771 : ℝ) / 1000000 },
  { isRat := true, p1 := 4, p2 := 90, coeff := (2944166 : ℝ) / 1000000 },
  { isRat := true, p1 := 14, p2 := 14, coeff := (-542302 : ℝ) / 1000000 },
  { isRat := true, p1 := 14, p2 := 32, coeff := (-9061706 : ℝ) / 1000000 },
  { isRat := true, p1 := 14, p2 := 52, coeff := (20000000 : ℝ) / 1000000 },
  { isRat := true, p1 := 14, p2 := 90, coeff := (-8369255 : ℝ) / 1000000 },
  { isRat := true, p1 := 32, p2 := 32, coeff := (-20000000 : ℝ) / 1000000 },
  { isRat := true, p1 := 32, p2 := 52, coeff := (20000000 : ℝ) / 1000000 },
  { isRat := true, p1 := 32, p2 := 90, coeff := (295679 : ℝ) / 1000000 },
  { isRat := true, p1 := 52, p2 := 52, coeff := (20000000 : ℝ) / 1000000 },
  { isRat := true, p1 := 52, p2 := 90, coeff := (20000000 : ℝ) / 1000000 },
  { isRat := true, p1 := 90, p2 := 90, coeff := (-10698745 : ℝ) / 1000000 },
  { isRat := false, p1 := 0, p2 := 1, coeff := (510798 : ℝ) / 1000000 },
  { isRat := false, p1 := 0, p2 := 2, coeff := (-818577 : ℝ) / 1000000 },
  { isRat := false, p1 := 0, p2 := 3, coeff := (709258 : ℝ) / 1000000 },
  { isRat := false, p1 := 0, p2 := 4, coeff := (-256375 : ℝ) / 1000000 },
  { isRat := false, p1 := 1, p2 := 1, coeff := (-784636 : ℝ) / 1000000 },
  { isRat := false, p1 := 1, p2 := 2, coeff := (786616 : ℝ) / 1000000 },
  { isRat := false, p1 := 1, p2 := 3, coeff := (-320906 : ℝ) / 1000000 },
  { isRat := false, p1 := 2, p2 := 2, coeff := (-334701 : ℝ) / 1000000 }
]

/-- 2D symmetric dual weight `G(x_0, x_1)` on `R_2` for `N = 52` (`k = 53`). -/
noncomputable def subsimplex53DualG (x : Fin 2 → ℝ) : ℝ :=
  (subsimplex53Terms.map (fun t => evalSubsimplex2DTerm t (x 0) (x 1))).sum

/-- Closed-form 1D marginal fiber function `M(s_0) = ∫_0^{1 - s_0} G(u, s_0) du` on `R_1`. -/
noncomputable def subsimplex53DualM (s : Fin 1 → ℝ) : ℝ :=
  (subsimplex53Terms.map (fun t => marginalSubsimplex2DTerm t (s 0))).sum

lemma continuousOn_subsimplex53DualG :
    ContinuousOn subsimplex53DualG (standardSimplex 2) := by
  have hterm : ∀ t : Subsimplex2DTerm,
      ContinuousOn (fun x : Fin 2 → ℝ => evalSubsimplex2DTerm t (x 0) (x 1))
        (standardSimplex 2) := by
    intro t
    have hx0 : ∀ a : ℕ, ContinuousOn
        (fun x : Fin 2 → ℝ => evalSubsimplexBasis1D t.isRat a (x 0)) (standardSimplex 2) :=
      fun a => (continuousOn_evalSubsimplexBasis1D_Ici t.isRat a).comp
        (continuous_apply 0).continuousOn (fun x hx => hx.1 0)
    have hx1 : ∀ a : ℕ, ContinuousOn
        (fun x : Fin 2 → ℝ => evalSubsimplexBasis1D t.isRat a (x 1)) (standardSimplex 2) :=
      fun a => (continuousOn_evalSubsimplexBasis1D_Ici t.isRat a).comp
        (continuous_apply 1).continuousOn (fun x hx => hx.1 1)
    unfold evalSubsimplex2DTerm
    by_cases hp : t.p1 = t.p2
    · simp only [hp, ↓reduceIte]
      exact (continuousOn_const.mul (hx0 t.p2)).mul (hx1 t.p2)
    · simp only [hp, ↓reduceIte]
      exact continuousOn_const.mul (((hx0 t.p1).mul (hx1 t.p2)).add ((hx0 t.p2).mul (hx1 t.p1)))
  unfold subsimplex53DualG
  suffices hlist : ∀ L : List Subsimplex2DTerm,
      ContinuousOn (fun x : Fin 2 → ℝ => (L.map (fun t => evalSubsimplex2DTerm t (x 0) (x 1))).sum)
        (standardSimplex 2) from hlist subsimplex53Terms
  intro L
  induction L with
  | nil => simpa using continuousOn_const
  | cons t rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hterm t).add ih

lemma continuousOn_subsimplex53DualM :
    ContinuousOn subsimplex53DualM (standardSimplex 1) := by
  have hs_map : Set.MapsTo (fun s : Fin 1 → ℝ => 1 - s 0) (standardSimplex 1) (Set.Ici (0 : ℝ)) := by
    intro s hs
    have hsum := hs.2
    rw [Fin.sum_univ_one] at hsum
    change 0 ≤ 1 - s 0
    linarith
  have hterm : ∀ t : Subsimplex2DTerm,
      ContinuousOn (fun s : Fin 1 → ℝ => marginalSubsimplex2DTerm t (s 0))
        (standardSimplex 1) := by
    intro t
    have hev : ∀ a : ℕ, ContinuousOn
        (fun s : Fin 1 → ℝ => evalSubsimplexBasis1D t.isRat a (s 0)) (standardSimplex 1) :=
      fun a => (continuousOn_evalSubsimplexBasis1D_Ici t.isRat a).comp
        (continuous_apply 0).continuousOn (fun s hs => hs.1 0)
    have hint : ∀ a : ℕ, ContinuousOn
        (fun s : Fin 1 → ℝ => intSubsimplexBasis1D t.isRat a (1 - s 0)) (standardSimplex 1) :=
      fun a => (continuousOn_intSubsimplexBasis1D_Ici t.isRat a).comp
        (continuous_const.sub (continuous_apply 0)).continuousOn hs_map
    unfold marginalSubsimplex2DTerm
    by_cases hp : t.p1 = t.p2
    · simp only [hp, ↓reduceIte]
      exact (continuousOn_const.mul (hint t.p2)).mul (hev t.p2)
    · simp only [hp, ↓reduceIte]
      exact continuousOn_const.mul (((hint t.p1).mul (hev t.p2)).add ((hint t.p2).mul (hev t.p1)))
  unfold subsimplex53DualM
  suffices hlist : ∀ L : List Subsimplex2DTerm,
      ContinuousOn (fun s : Fin 1 → ℝ => (L.map (fun t => marginalSubsimplex2DTerm t (s 0))).sum)
        (standardSimplex 1) from hlist subsimplex53Terms
  intro L
  induction L with
  | nil => simpa using continuousOn_const
  | cons t rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hterm t).add ih

/-- Exact closed-form evaluation of both 1D marginal fiber integrals of `subsimplex53DualG`. -/
theorem marginalFiberIntegral_subsimplex53DualG (i : Fin 2) {s : Fin 1 → ℝ}
    (hs : s ∈ standardSimplex 1) :
    marginalFiberIntegral 1 i subsimplex53DualG s = subsimplex53DualM s := by
  have hs0 : 0 ≤ s 0 := hs.1 0
  have hs1 : s 0 ≤ 1 := by
    have hsum := hs.2
    rwa [Fin.sum_univ_one] at hsum
  have hL : 0 ≤ 1 - s 0 := by linarith
  unfold marginalFiberIntegral subsimplex53DualG subsimplex53DualM
  rw [Fin.sum_univ_one]
  have halign : ∀ u : ℝ,
      (subsimplex53Terms.map (fun t =>
          evalSubsimplex2DTerm t (Fin.insertNth (α := fun _ => ℝ) i u s 0) (Fin.insertNth (α := fun _ => ℝ) i u s 1))).sum =
        (subsimplex53Terms.map (fun t => evalSubsimplex2DTerm t u (s 0))).sum := by
    intro u
    congr 1
    refine List.map_congr_left (fun t _ => ?_)
    fin_cases i
    · rfl
    · exact (evalSubsimplex2DTerm_comm t (s 0) u).symm
  simp_rw [halign]
  suffices hlist : ∀ L : List Subsimplex2DTerm,
      (∫ u in (0 : ℝ)..(1 - s 0), (L.map (fun t => evalSubsimplex2DTerm t u (s 0))).sum) =
        (L.map (fun t => marginalSubsimplex2DTerm t (s 0))).sum from hlist subsimplex53Terms
  intro L
  induction L with
  | nil => simp
  | cons t rest ih =>
      have ht_int : IntervalIntegrable (fun u : ℝ => evalSubsimplex2DTerm t u (s 0))
          volume 0 (1 - s 0) := by
        have h1 : ContinuousOn (fun u : ℝ => evalSubsimplexBasis1D t.isRat t.p1 u)
            (Set.Icc (0 : ℝ) (1 - s 0)) :=
          (continuousOn_evalSubsimplexBasis1D_Ici t.isRat t.p1).mono (fun u hu => hu.1)
        have h2 : ContinuousOn (fun u : ℝ => evalSubsimplexBasis1D t.isRat t.p2 u)
            (Set.Icc (0 : ℝ) (1 - s 0)) :=
          (continuousOn_evalSubsimplexBasis1D_Ici t.isRat t.p2).mono (fun u hu => hu.1)
        unfold evalSubsimplex2DTerm
        by_cases hp : t.p1 = t.p2
        · simp only [hp, ↓reduceIte]
          exact ((continuousOn_const.mul h2).mul continuousOn_const).intervalIntegrable_of_Icc hL
        · simp only [hp, ↓reduceIte]
          exact (continuousOn_const.mul
            ((h1.mul continuousOn_const).add
              (h2.mul continuousOn_const))).intervalIntegrable_of_Icc hL
      have hrest_int : IntervalIntegrable
          (fun u : ℝ => (rest.map (fun t' => evalSubsimplex2DTerm t' u (s 0))).sum)
          volume 0 (1 - s 0) := by
        clear ih ht_int t
        induction rest with
        | nil => exact continuousOn_const.intervalIntegrable_of_Icc hL
        | cons t' rs ihrs =>
            have h1 : ContinuousOn (fun u : ℝ => evalSubsimplexBasis1D t'.isRat t'.p1 u)
                (Set.Icc (0 : ℝ) (1 - s 0)) :=
              (continuousOn_evalSubsimplexBasis1D_Ici t'.isRat t'.p1).mono (fun u hu => hu.1)
            have h2 : ContinuousOn (fun u : ℝ => evalSubsimplexBasis1D t'.isRat t'.p2 u)
                (Set.Icc (0 : ℝ) (1 - s 0)) :=
              (continuousOn_evalSubsimplexBasis1D_Ici t'.isRat t'.p2).mono (fun u hu => hu.1)
            have ht'_int : IntervalIntegrable (fun u : ℝ => evalSubsimplex2DTerm t' u (s 0))
                volume 0 (1 - s 0) := by
              unfold evalSubsimplex2DTerm
              by_cases hp : t'.p1 = t'.p2
              · simp only [hp, ↓reduceIte]
                exact ((continuousOn_const.mul h2).mul continuousOn_const).intervalIntegrable_of_Icc hL
              · simp only [hp, ↓reduceIte]
                exact (continuousOn_const.mul
                  ((h1.mul continuousOn_const).add
                    (h2.mul continuousOn_const))).intervalIntegrable_of_Icc hL
            simp only [List.map_cons, List.sum_cons]
            exact ht'_int.add ihrs
      simp only [List.map_cons, List.sum_cons]
      rw [intervalIntegral.integral_add ht_int hrest_int,
        intervalIntegral_evalSubsimplex2DTerm t hs0 hs1, ih]

/-- Finite 2D interval-arithmetic certificate obligation on `R_2` discharged by
`certificates/maynard-multibody-sieve/` (`verify_subsimplex53.cpp` and `independent_verify53.py`):
`G(x) > 0` and `(polymathWeight 52 1 x - 1/10000) * G(x) - M(x_{-0}) - M(x_{-1}) ≥ 0` on `R_2`. -/
def Subsimplex52PointwiseCert : Prop :=
  (∀ x ∈ standardSimplex 2, 0 < subsimplex53DualG x) ∧
    (∀ x ∈ standardSimplex 2,
      0 ≤ (polymathWeight 52 1 x - (1 : ℝ) / 10000) * subsimplex53DualG x -
        subsimplex53DualM (deletedCoord (0 : Fin 2) x) -
        subsimplex53DualM (deletedCoord (1 : Fin 2) x))

/-- **End-to-End `k = 53` Sub-Simplex Upper Bound (`M_{53} ≤ (53 / 52) log 53 - 1 / 10000`)**:
Transfers `Subsimplex52PointwiseCert` on `R_2` to the full infinite-dimensional `L^2(R_{53})`
supremum `standardMaynardConstant 52` with zero out-of-basis truncation error, strictly improving
Polymath8b Corollary 6.4 (`(53 / 52) log 53 ≈ 4.04664368`) at `k = 53`. -/
theorem standardMaynardConstant_52_le_of_pointwiseCert (hCert : Subsimplex52PointwiseCert) :
    standardMaynardConstant 52 ≤
      ((53 : ℝ) / 52) * Real.log 53 - (1 : ℝ) / 10000 := by
  have hbound := standardMaynardConstant_le_of_subsimplexDualWeights
    (N := 52) (m := 1) (by omega) (by omega) (γ := (1 : ℝ) / 10000) (by norm_num)
    (fun _ => subsimplex53DualG) (fun _ => subsimplex53DualM)
    (fun _ => continuousOn_subsimplex53DualG)
    (fun _ x hx => hCert.1 x hx)
    (fun _ => continuousOn_subsimplex53DualM)
    (fun i s hs => (marginalFiberIntegral_subsimplex53DualG i hs).le)
    (fun x hx => by
      have hG := hCert.1 x hx
      have hgap := hCert.2 x hx
      rw [Fin.sum_univ_two, ← add_div, div_le_iff₀ hG]
      linarith)
  norm_num at hbound ⊢
  exact hbound

end TruthMines.MaynardMultiBodySieve
