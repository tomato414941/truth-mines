module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import TruthMines.BlackHoleUniqueness.NHEKLinearized
public import TruthMines.BlackHoleUniqueness.WeylErnstPotentials

/-!
# Exact 4D pure-vacuum Einstein verification for all-multipole distorted extremal Kerr

Proves that for every `a₀ > 0`, `N : ℕ`, and arbitrary multipole sequence `q : ℕ → ℝ`, the
division-free two-sided horizon metric `distortedExtremalKerrMetric4 a₀ N q` is an open-domain
`C^∞` 4D Lorentzian (`(-, +, +, +)`) solution of the pure-vacuum Einstein equations
`ricci4 (distortedExtremalKerrMetric4 a₀ N q) = 0` across `distortedExtremalKerrDomain4 a₀ N q`:

1. **Exact Weyl–Ernst rational representation & horizon determinant factorization**:
   Relates the division-free `expSlope` entries of `distortedExtremalKerrMetric4` to
   `(X, C, S, Â, B̂, C̃, D̃, e^{2U}, e^{2V})` with `Â D̃ = (1 - y²) B̂² - 4 C̃²` and `Â ≠ 0 → B̂ > 0`.
2. **Smoothness and global 4D Lorentzian signature on `distortedExtremalKerrDomain4`**:
   Proves `IsOpen`, `ContDiffOn ℝ ⊤`, and `IsLorentzianMetric4` across `{r = 0}` and `{Â = 0}`.
3. **General Weyl–Papapetrou 4D Ricci reduction & Weyl–Ernst PDE verification**:
   Reduces all 16 components of `ricci4 (weylPapapetrouMetric4 f w M)` to the 5 scalar Ernst /
   twist / quadrature equations, and discharges all 5 for `(f_WE, w_WE, M_WE)` via
   `WeylErnstPotentials.lean`.
4. **Two-sided Eddington–Finkelstein diffeomorphism pullback & analytic isolated-zero continuation**:
   Pulls back `ricci4 = 0` via `ricci4_pullback_on` on `{r ≠ 0, Â ≠ 0}` and extends by continuity
   across `{r = 0} ∪ {Â = 0}` using `AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero`
   anchored at `Â(0, y) = -a₀²(1 - y²) ≠ 0`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff Topology

namespace TruthMines.BlackHoleUniqueness

/-! ### 1. Imaginary Ernst polynomial identity and Weyl–Ernst building blocks -/

/-- Imaginary part of the complex Ernst polynomial numerator identity under `C² - S² - a₀² = 0`. -/
lemma ernst_im_Z_eq_zero (a₀ r y X C S Ur Uy Urr Ury : ℝ)
    (hCS : C ^ 2 - S ^ 2 - a₀ ^ 2 = 0) :
    let rPhir := y * r * Ur + (1 - y ^ 2) * Uy
    let Phiy := -r * Ur + y * Uy
    let rXr := X - 2 * a₀ * (1 - y ^ 2) * Phiy
    let Xy := 2 * a₀ * rPhir
    let rCr := 2 * S * rPhir
    let Cy := 2 * S * Phiy
    let rSr := 2 * C * rPhir
    let Sy := 2 * C * Phiy
    let Ah := X ^ 2 - (1 - y ^ 2) * C ^ 2
    let Ap := X ^ 2 + (1 - y ^ 2) * C ^ 2
    let Wr0 := 2 * (r * Ur * Ap + a₀ * X)
    let Wr1 := 2 * X * (2 * C * (1 - y ^ 2) * Uy - S)
    let Wy0 := 2 * (Uy * Ap - C * S)
    let Wy1 := -2 * C * (2 * r * Ur * X + a₀)
    let mUyy := -(r ^ 2 * Urr + 2 * r * Ur) + 2 * y * Uy
    let rDrAp := 2 * X * rXr + 2 * (1 - y ^ 2) * C * rCr
    let mDyAp := (1 - y ^ 2) * (2 * X * Xy - 2 * y * C ^ 2 + 2 * (1 - y ^ 2) * C * Cy)
    let rDrWr0 := 2 * ((Ur + r * Urr) * r * Ap + r * Ur * rDrAp + a₀ * rXr)
    let rDrWr1 := 2 * rXr * (2 * C * (1 - y ^ 2) * Uy - S) +
      2 * X * (2 * rCr * (1 - y ^ 2) * Uy + 2 * C * (1 - y ^ 2) * (r * Ury) - rSr)
    let mDyWy0 := 2 * (mUyy * Ap + Uy * mDyAp - (1 - y ^ 2) * (Cy * S + C * Sy))
    let mDyWy1 := -2 * (1 - y ^ 2) * Cy * (2 * r * Ur * X + a₀) -
      2 * C * (2 * r * (1 - y ^ 2) * Ury * X + 2 * r * Ur * (1 - y ^ 2) * Xy)
    let b1 := X + a₀
    let b2 := -(y * C + S)
    let rDrb1 := rXr
    let rDrb2 := -(y * rCr + rSr)
    let mDyb1 := (1 - y ^ 2) * Xy
    let mDyb2 := -(1 - y ^ 2) * (C + y * Cy + Sy)
    let sq0 := (Wr0 ^ 2 - Wr1 ^ 2) + (1 - y ^ 2) * (Wy0 ^ 2 - Wy1 ^ 2)
    let sq1 := 2 * Wr0 * Wr1 + (1 - y ^ 2) * (2 * Wy0 * Wy1)
    let tr1 := ((1 + 2 * r * Ur) * Wr0 + rDrWr0) * b2 +
      ((1 + 2 * r * Ur) * Wr1 + rDrWr1) * b1 - 2 * (Wr0 * rDrb2 + Wr1 * rDrb1)
    let ty1 := ((2 * (1 - y ^ 2) * Uy - 2 * y) * Wy0 + mDyWy0) * b2 +
      ((2 * (1 - y ^ 2) * Uy - 2 * y) * Wy1 + mDyWy1) * b1 -
      2 * (Wy0 * mDyb2 + Wy1 * mDyb1)
    Ah * (tr1 + ty1) - (b1 * sq1 - b2 * sq0) = 0 := by
  dsimp only
  linear_combination
    ((((C ^ 3) * (((Ur ^ 2) * (r ^ 2) * ((-8 * (y ^ 5)) + (16 * (y ^ 3)) + (-8 * y))) +
      (Ur * r * ((4 * (y ^ 5)) + (-8 * (y ^ 3)) + (4 * y))) +
      ((Uy ^ 2) * ((8 * (y ^ 7)) + (-24 * (y ^ 5)) + (24 * (y ^ 3)) + (-8 * y))) +
      (Uy * ((-4 * (y ^ 6)) + (4 * (y ^ 4)) + (4 * (y ^ 2)) + (-4))))) +
    ((C ^ 2) * S * ((Ur * r * ((-4 * (y ^ 4)) + (8 * (y ^ 2)) + (-4))) +
      (Uy * ((4 * (y ^ 5)) + (-8 * (y ^ 3)) + (4 * y))) + ((-4 * (y ^ 2)) + 4))) +
    (C * (X ^ 2) * (((Ur ^ 2) * (r ^ 2) * ((-8 * (y ^ 3)) + (8 * y))) +
      (Ur * r * ((4 * (y ^ 3)) + (-4 * y))) +
      ((Uy ^ 2) * ((8 * (y ^ 5)) + (-16 * (y ^ 3)) + (8 * y))) +
      (Uy * ((-4 * (y ^ 4)) + 4)))) +
    (S * (X ^ 2) * ((Ur * r * ((-4 * (y ^ 2)) + 4)) +
      (Uy * ((4 * (y ^ 3)) + (-4 * y))) + (-4))))) * hCS

/-- Shifted radial Ernst variable `X(r, y) = r + 2 a₀ Σ(r, y)`. -/
def weylErnstX (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  r + 2 * a₀ * weylPotentialSigma N q r y

/-- Hyperbolic cosine factor `C(r, y) = (1/2) a₀ (e^{2Φ} + e^{-2Φ})`. -/
def weylErnstC (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * a₀ *
    (Real.exp (2 * weylPotentialPhi N q r y) + Real.exp (-2 * weylPotentialPhi N q r y))

/-- Hyperbolic sine factor `S(r, y) = (1/2) a₀ (e^{2Φ} - e^{-2Φ})`. -/
def weylErnstS (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * a₀ *
    (Real.exp (2 * weylPotentialPhi N q r y) - Real.exp (-2 * weylPotentialPhi N q r y))

/-- Ergosurface numerator `Â(r, y) = X² - (1 - y²) C²`. -/
def weylErnstA (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  (weylErnstX a₀ N q r y) ^ 2 - (1 - y ^ 2) * (weylErnstC a₀ N q r y) ^ 2

/-- Frame-dragging numerator `C̃(r, y) = a₀ (1 - y²) C + X (C + y S)`. -/
def weylErnstCt (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  a₀ * (1 - y ^ 2) * weylErnstC a₀ N q r y +
    weylErnstX a₀ N q r y * (weylErnstC a₀ N q r y + y * weylErnstS a₀ N q r y)

/-- Division-free quotient `D̃(r, y)` satisfying `Â D̃ = (1 - y²) B̂² - 4 C̃²`. -/
def weylErnstDt (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  (-(1 / 4 : ℝ) * a₀ ^ 2 *
      ((1 + y) ^ 4 * Real.exp (4 * weylPotentialPhi N q r y) +
       (1 - y) ^ 4 * Real.exp (-4 * weylPotentialPhi N q r y))) +
    (1 - y ^ 2) * ((2 * a₀ + weylErnstX a₀ N q r y) ^ 2 - (1 / 2 : ℝ) * a₀ ^ 2 * (1 - y ^ 2))

/-- Ernst twist numerator `Ĵ(r, y) = 2 X S - 2 a₀ y C`. -/
def weylErnstJ (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  2 * weylErnstX a₀ N q r y * weylErnstS a₀ N q r y -
    2 * a₀ * y * weylErnstC a₀ N q r y

/-- Maximal open two-sided horizon domain `Ω_DEK = {x = (v, r, y, φ) ∈ ℝ⁴ | |y| < 1 ∧ B̂(r, y) > 0}`
on which `distortedExtremalKerrMetric4 a₀ N q` is smooth, Lorentzian, and vacuum. -/
def distortedExtremalKerrDomain4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) : Set Vec4 :=
  {x : Vec4 | |x 2| < 1 ∧ 0 < distortedExtremalKerrB a₀ N q (x 1) (x 2)}

/-- Exact closed-form, division-free two-sided `C^∞` 4D distorted extremal Kerr metric in
horizon-adapted coordinates `x = (v, r, y, φ)` (`r = 0` is the degenerate Killing horizon,
`r > 0` exterior, `r < 0` interior, `y = cos θ`, `φ` `2π`-periodic axis-regular angle):
written without `1/r` or ergosurface `1/Â` divisions via `expSlope`. -/
def distortedExtremalKerrMetric4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (x : Vec4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let y := x 2
  let u2 := weylReducedU N q r y
  let p2 := weylReducedPhi N q r y
  let s2 := weylReducedSigma N q r y
  let v4 := weylReducedV N q r y
  let Phi := r ^ 2 * p2
  let U := r ^ 2 * u2
  let V := r ^ 4 * v4
  let sh := p2 * (expSlope Phi + expSlope (-Phi))
  let ch := Real.exp Phi + Real.exp (-Phi)
  let up := 2 * u2 * expSlope (2 * U)
  let vp := 2 * v4 * expSlope (2 * V)
  let EpEM := 2 + r ^ 4 * sh ^ 2
  let EmEM := r ^ 2 * sh * ch
  let AK := -a₀ ^ 2 * (1 - y ^ 2) + r ^ 2
  let BK := a₀ ^ 2 * y ^ 2 + (a₀ + r) ^ 2
  let CtK := a₀ * (a₀ * (1 - y ^ 2) + r)
  let dA3 := (1 / 4 : ℝ) * a₀ ^ 2 * (y ^ 2 - 1) * r * sh ^ 2 * (4 + r ^ 4 * sh ^ 2) +
    4 * a₀ * s2 * (1 + a₀ * r * s2)
  let dB := (1 / 4 : ℝ) * a₀ ^ 2 * (y * r ^ 2 * sh ^ 2 + sh * ch) *
      (4 * y + y * r ^ 4 * sh ^ 2 + r ^ 2 * sh * ch) +
    4 * a₀ * s2 * (a₀ + r + a₀ * r ^ 2 * s2)
  let dCt := (1 / 2 : ℝ) * a₀ * (a₀ * (1 - y ^ 2) * r ^ 2 * sh ^ 2 +
      r * (r ^ 2 * sh ^ 2 + y * sh * ch) + 2 * a₀ * s2 * (EpEM + y * EmEM))
  let dDt := -(1 / 4 : ℝ) * a₀ ^ 2 * ((1 / 2 : ℝ) * ((1 + y) ^ 4 + (1 - y) ^ 4) *
      r ^ 2 * sh ^ 2 * (4 + r ^ 4 * sh ^ 2) + 4 * y * (1 + y ^ 2) * EpEM * sh * ch) +
    (1 - y ^ 2) * 4 * a₀ * s2 * (2 * a₀ + r + a₀ * r ^ 2 * s2)
  let EUs := 1 + r ^ 2 * up
  let EVs := 1 + r ^ 4 * vp
  let Bs := BK + r ^ 2 * dB
  let den := EUs * Bs
  let f00 := -a₀ ^ 2 * r ^ 2 * (a₀ ^ 2 * (y ^ 4 + 6 * y ^ 2 - 3) +
      (4 * a₀ * r + r ^ 2) * (y ^ 2 - 1)) + a₀ ^ 2 * dDt * r ^ 4
  let f01 := a₀ ^ 2 * (y ^ 2 + 1) * BK - a₀ ^ 2 * dDt * r ^ 2 +
    2 * a₀ * r ^ 2 * (2 * a₀ + r) * (EUs * dCt + up * CtK)
  let f03 := -a₀ * r * (y ^ 2 - 1) * (4 * a₀ ^ 3 + a₀ ^ 2 * r * (y ^ 2 + 7) +
      4 * a₀ * r ^ 2 + r ^ 3) + a₀ * dDt * r ^ 4 +
    4 * a₀ ^ 2 * r ^ 3 * (EUs * dCt + up * CtK)
  let f11 := a₀ ^ 2 * dDt - dA3 * r * (2 * a₀ + r) ^ 2 * EUs ^ 2 +
    (2 * BK * dB + r ^ 2 * dB ^ 2) * EVs + BK ^ 2 * r ^ 2 * vp -
    4 * a₀ * (2 * a₀ + r) * (EUs * dCt + up * CtK) -
    up * (2 + r ^ 2 * up) * AK * (2 * a₀ + r) ^ 2
  let f13 := a₀ * (y ^ 2 - 1) * BK - a₀ * dDt * r ^ 2 -
    2 * a₀ * r ^ 2 * (2 * a₀ + r) * EUs ^ 2 * dA3 -
    2 * a₀ * up * (2 + r ^ 2 * up) * r * (2 * a₀ + r) * AK +
    2 * r * (-2 * a₀ ^ 2 + 2 * a₀ * r + r ^ 2) * (EUs * dCt + up * CtK)
  let f33 := -(y ^ 2 - 1) * (4 * a₀ ^ 4 + 8 * a₀ ^ 3 * r + a₀ ^ 2 * r ^ 2 * (y ^ 2 + 7) +
      4 * a₀ * r ^ 3 + r ^ 4) + dDt * r ^ 4 -
    4 * a₀ ^ 2 * r ^ 3 * EUs ^ 2 * dA3 -
    4 * a₀ ^ 2 * r ^ 2 * up * (2 + r ^ 2 * up) * AK +
    8 * a₀ * r ^ 3 * (EUs * dCt + up * CtK)
  !![f00 / den, f01 / den, 0,                             f03 / den;
     f01 / den, f11 / den, 0,                             f13 / den;
     0,         0,         Bs * EVs / (EUs * (1 - y ^ 2)), 0;
     f03 / den, f13 / den, 0,                             f33 / den]

/-- Exact extremal Kerr spacetime (`q = 0`) in horizon-adapted two-sided coordinates `(v, r, y, φ)`. -/
def extremalKerrMetric4 (a₀ : ℝ) : Sym2Field4 :=
  distortedExtremalKerrMetric4 a₀ 2 (fun _ => 0)

lemma weylErnst_CS_sq (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    (weylErnstC a₀ N q r y) ^ 2 - (weylErnstS a₀ N q r y) ^ 2 - a₀ ^ 2 = 0 := by
  unfold weylErnstC weylErnstS
  set E := Real.exp (weylPotentialPhi N q r y)
  set Ei := Real.exp (-weylPotentialPhi N q r y)
  have hE2 : Real.exp (2 * weylPotentialPhi N q r y) = E ^ 2 := by
    dsimp [E]; rw [sq, ← Real.exp_add]; ring_nf
  have hEi2 : Real.exp (-2 * weylPotentialPhi N q r y) = Ei ^ 2 := by
    dsimp [Ei]; rw [sq, ← Real.exp_add]; ring_nf
  have hEEi : E * Ei - 1 = 0 := by
    dsimp [E, Ei]; rw [← Real.exp_add]; simp
  rw [hE2, hEi2]
  linear_combination (a₀ ^ 2 * (E * Ei + 1)) * hEEi

lemma distortedExtremalKerrB_eq_Bh (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    distortedExtremalKerrB a₀ N q r y =
      (weylErnstX a₀ N q r y + a₀) ^ 2 +
        (y * weylErnstC a₀ N q r y + weylErnstS a₀ N q r y) ^ 2 := by
  unfold distortedExtremalKerrB weylErnstX weylErnstC weylErnstS
  ring

lemma distortedExtremalKerrB_nonneg (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    0 ≤ distortedExtremalKerrB a₀ N q r y := by
  rw [distortedExtremalKerrB_eq_Bh]
  positivity

lemma distortedExtremalKerrB_pos_of_A_ne_zero {a₀ : ℝ} {N : ℕ} {q : ℕ → ℝ} {r y : ℝ}
    (hA : weylErnstA a₀ N q r y ≠ 0) :
    0 < distortedExtremalKerrB a₀ N q r y := by
  refine lt_of_le_of_ne (distortedExtremalKerrB_nonneg a₀ N q r y) fun h0 => hA ?_
  have hB0 : (weylErnstX a₀ N q r y + a₀) ^ 2 +
      (y * weylErnstC a₀ N q r y + weylErnstS a₀ N q r y) ^ 2 = 0 := by
    rw [← distortedExtremalKerrB_eq_Bh, ← h0]
  have h1 : weylErnstX a₀ N q r y + a₀ = 0 := by
    nlinarith [sq_nonneg (weylErnstX a₀ N q r y + a₀),
      sq_nonneg (y * weylErnstC a₀ N q r y + weylErnstS a₀ N q r y)]
  have h2 : y * weylErnstC a₀ N q r y + weylErnstS a₀ N q r y = 0 := by
    nlinarith [sq_nonneg (weylErnstX a₀ N q r y + a₀),
      sq_nonneg (y * weylErnstC a₀ N q r y + weylErnstS a₀ N q r y)]
  have hCS := weylErnst_CS_sq a₀ N q r y
  unfold weylErnstA
  linear_combination
    (weylErnstX a₀ N q r y - a₀) * h1 - hCS +
      (y * weylErnstC a₀ N q r y - weylErnstS a₀ N q r y) * h2

lemma weylErnst_A_Dt_eq (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    weylErnstA a₀ N q r y * weylErnstDt a₀ N q r y =
      (1 - y ^ 2) * (distortedExtremalKerrB a₀ N q r y) ^ 2 -
        4 * (weylErnstCt a₀ N q r y) ^ 2 := by
  rw [distortedExtremalKerrB_eq_Bh]
  unfold weylErnstA weylErnstDt weylErnstCt weylErnstC weylErnstS weylErnstX
  set Phi := weylPotentialPhi N q r y
  set Sig := weylPotentialSigma N q r y
  set E := Real.exp Phi
  set Ei := Real.exp (-Phi)
  have hE2 : Real.exp (2 * Phi) = E ^ 2 := by
    dsimp [E]; rw [← Real.exp_nat_mul]; push_cast; rfl
  have hEi2 : Real.exp (-2 * Phi) = Ei ^ 2 := by
    dsimp [Ei]; rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hE4 : Real.exp (4 * Phi) = E ^ 4 := by
    dsimp [E]; rw [← Real.exp_nat_mul]; push_cast; rfl
  have hEi4 : Real.exp (-4 * Phi) = Ei ^ 4 := by
    dsimp [Ei]; rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hEEi : E * Ei - 1 = 0 := by
    dsimp [E, Ei]; rw [← Real.exp_add]; simp
  rw [hE2, hEi2, hE4, hEi4]
  linear_combination
    (a₀ ^ 2 * (y - 1) * (y + 1) * (E * Ei + 1) *
      ((E ^ 4 * a₀ ^ 2 * (y ^ 4 - 6 * y ^ 2 - 8 * y - 3)) +
       (2 * E ^ 2 * Ei ^ 2 * a₀ ^ 2 * (y ^ 4 - 6 * y ^ 2 + 1)) +
       (Ei ^ 4 * a₀ ^ 2 * (y ^ 4 - 6 * y ^ 2 + 8 * y - 3)) +
       (16 * Sig ^ 2 * a₀ ^ 2 * (y ^ 2 - 5) - 64 * Sig * a₀ ^ 2 +
        16 * Sig * a₀ * r * (y ^ 2 - 5) - 8 * a₀ ^ 2 - 32 * a₀ * r +
        4 * r ^ 2 * (y ^ 2 - 5))) / 8) * hEEi

/-- Exact rational entries of `distortedExtremalKerrMetric4 a₀ N q x` in terms of
`(Â, B̂, C̃, D̃, e^{2U}, e^{2V})`, valid for all `x ∈ ℝ⁴` (including `r = 0` and `Â = 0`). -/
theorem distortedExtremalKerrMetric4_entries (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (x : Vec4) :
    let r := x 1
    let y := x 2
    let EU2 := Real.exp (2 * weylPotentialU N q r y)
    let EV2 := Real.exp (2 * weylPotentialV N q r y)
    let Ah := weylErnstA a₀ N q r y
    let Bh := distortedExtremalKerrB a₀ N q r y
    let Ct := weylErnstCt a₀ N q r y
    let Dt := weylErnstDt a₀ N q r y
    let den := EU2 * Bh
    let G := distortedExtremalKerrMetric4 a₀ N q x
    G 0 0 = a₀ ^ 2 * r ^ 2 * Dt / den ∧
    G 0 1 = a₀ * (2 * (2 * a₀ + r) * EU2 * Ct - a₀ * Dt) / den ∧
    G 1 0 = a₀ * (2 * (2 * a₀ + r) * EU2 * Ct - a₀ * Dt) / den ∧
    G 0 3 = a₀ * r * (4 * a₀ * EU2 * Ct + r * Dt) / den ∧
    G 3 0 = a₀ * r * (4 * a₀ * EU2 * Ct + r * Dt) / den ∧
    G 2 2 = Bh * EV2 / (EU2 * (1 - y ^ 2)) ∧
    G 3 3 = (r ^ 2 * Dt - 4 * a₀ ^ 2 * EU2 ^ 2 * Ah + 8 * a₀ * r * EU2 * Ct) / den ∧
    r * G 1 3 = (-a₀ * r * Dt - 2 * a₀ * (2 * a₀ + r) * EU2 ^ 2 * Ah +
      2 * (-2 * a₀ ^ 2 + 2 * a₀ * r + r ^ 2) * EU2 * Ct) / den ∧
    r * G 3 1 = (-a₀ * r * Dt - 2 * a₀ * (2 * a₀ + r) * EU2 ^ 2 * Ah +
      2 * (-2 * a₀ ^ 2 + 2 * a₀ * r + r ^ 2) * EU2 * Ct) / den ∧
    r ^ 2 * G 1 1 = (a₀ ^ 2 * Dt + Bh ^ 2 * EV2 - (2 * a₀ + r) ^ 2 * EU2 ^ 2 * Ah -
      4 * a₀ * (2 * a₀ + r) * EU2 * Ct) / den ∧
    G 0 2 = 0 ∧ G 2 0 = 0 ∧ G 1 2 = 0 ∧ G 2 1 = 0 ∧ G 2 3 = 0 ∧ G 3 2 = 0 := by
  dsimp only
  set r := x 1
  set y := x 2
  set u2 := weylReducedU N q r y
  set p2 := weylReducedPhi N q r y
  set s2 := weylReducedSigma N q r y
  set v4 := weylReducedV N q r y
  set Phi := r ^ 2 * p2
  set U := r ^ 2 * u2
  set V := r ^ 4 * v4
  have hPhi_eq : weylPotentialPhi N q r y = Phi := weylPotentialPhi_eq_r_sq_mul N q r y
  have hU_eq : weylPotentialU N q r y = U := weylPotentialU_eq_r_sq_mul N q r y
  have hV_eq : weylPotentialV N q r y = V := weylPotentialV_eq_r_pow4_mul N q r y
  have hSig_eq : weylPotentialSigma N q r y = r ^ 2 * s2 :=
    weylPotentialSigma_eq_r_sq_mul N q r y
  set sh := p2 * (expSlope Phi + expSlope (-Phi))
  set ch := Real.exp Phi + Real.exp (-Phi)
  set up := 2 * u2 * expSlope (2 * U)
  set vp := 2 * v4 * expSlope (2 * V)
  set E := Real.exp Phi
  set Ei := Real.exp (-Phi)
  have hEEi : E * Ei - 1 = 0 := by dsimp [E, Ei]; rw [← Real.exp_add]; simp
  have hr2sh : r ^ 2 * sh = E - Ei := by
    dsimp [sh, E, Ei]
    have h1 := mul_expSlope Phi
    have h2 := mul_expSlope (-Phi)
    have hPhi1 : r ^ 2 * p2 * expSlope Phi = Phi * expSlope Phi := rfl
    have hPhi2 : r ^ 2 * p2 * expSlope (-Phi) = -((-Phi) * expSlope (-Phi)) := by
      dsimp [Phi]; ring
    calc
      r ^ 2 * (p2 * (expSlope Phi + expSlope (-Phi)))
        = r ^ 2 * p2 * expSlope Phi + r ^ 2 * p2 * expSlope (-Phi) := by ring
      _ = (Real.exp Phi - 1) + -(Real.exp (-Phi) - 1) := by rw [hPhi1, hPhi2, h1, h2]
      _ = Real.exp Phi - Real.exp (-Phi) := by ring
  have hEUs : 1 + r ^ 2 * up = Real.exp (2 * weylPotentialU N q r y) := by
    rw [hU_eq]; dsimp [up]
    have h1 := mul_expSlope (2 * U)
    have h2 : r ^ 2 * (2 * u2 * expSlope (2 * U)) = (2 * U) * expSlope (2 * U) := by
      dsimp [U]; ring
    linarith
  have hEVs : 1 + r ^ 4 * vp = Real.exp (2 * weylPotentialV N q r y) := by
    rw [hV_eq]; dsimp [vp]
    have h1 := mul_expSlope (2 * V)
    have h2 : r ^ 4 * (2 * v4 * expSlope (2 * V)) = (2 * V) * expSlope (2 * V) := by
      dsimp [V]; ring
    linarith
  have hE2 : Real.exp (2 * Phi) = E ^ 2 := by
    dsimp [E]; rw [← Real.exp_nat_mul]; push_cast; rfl
  have hEi2 : Real.exp (-2 * Phi) = Ei ^ 2 := by
    dsimp [Ei]; rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hE4 : Real.exp (4 * Phi) = E ^ 4 := by
    dsimp [E]; rw [← Real.exp_nat_mul]; push_cast; rfl
  have hEi4 : Real.exp (-4 * Phi) = Ei ^ 4 := by
    dsimp [Ei]; rw [← Real.exp_nat_mul]; push_cast; ring_nf
  set AK := -a₀ ^ 2 * (1 - y ^ 2) + r ^ 2
  set BK := a₀ ^ 2 * y ^ 2 + (a₀ + r) ^ 2
  set CtK := a₀ * (a₀ * (1 - y ^ 2) + r)
  set DtK := -a₀ ^ 2 * (y ^ 4 + 6 * y ^ 2 - 3) - (4 * a₀ * r + r ^ 2) * (y ^ 2 - 1)
  set EpEM := 2 + r ^ 4 * sh ^ 2
  set EmEM := r ^ 2 * sh * ch
  set dA3 := (1 / 4 : ℝ) * a₀ ^ 2 * (y ^ 2 - 1) * r * sh ^ 2 * (4 + r ^ 4 * sh ^ 2) +
    4 * a₀ * s2 * (1 + a₀ * r * s2)
  set dB := (1 / 4 : ℝ) * a₀ ^ 2 * (y * r ^ 2 * sh ^ 2 + sh * ch) *
      (4 * y + y * r ^ 4 * sh ^ 2 + r ^ 2 * sh * ch) +
    4 * a₀ * s2 * (a₀ + r + a₀ * r ^ 2 * s2)
  set dCt := (1 / 2 : ℝ) * a₀ * (a₀ * (1 - y ^ 2) * r ^ 2 * sh ^ 2 +
      r * (r ^ 2 * sh ^ 2 + y * sh * ch) + 2 * a₀ * s2 * (EpEM + y * EmEM))
  set dDt := -(1 / 4 : ℝ) * a₀ ^ 2 * ((1 / 2 : ℝ) * ((1 + y) ^ 4 + (1 - y) ^ 4) *
      r ^ 2 * sh ^ 2 * (4 + r ^ 4 * sh ^ 2) + 4 * y * (1 + y ^ 2) * EpEM * sh * ch) +
    (1 - y ^ 2) * 4 * a₀ * s2 * (2 * a₀ + r + a₀ * r ^ 2 * s2)
  have hr4sh2 : r ^ 4 * sh ^ 2 = (E - Ei) ^ 2 := by
    calc r ^ 4 * sh ^ 2 = (r ^ 2 * sh) ^ 2 := by ring
      _ = (E - Ei) ^ 2 := by rw [hr2sh]
  have hAh : weylErnstA a₀ N q r y = AK + r ^ 3 * dA3 := by
    unfold weylErnstA weylErnstX weylErnstC
    rw [hPhi_eq, hSig_eq, hE2, hEi2]
    have hsub : r ^ 3 * dA3 =
        (1 / 4 : ℝ) * a₀ ^ 2 * (y ^ 2 - 1) * (r ^ 4 * sh ^ 2) * (4 + (r ^ 4 * sh ^ 2)) +
          4 * a₀ * (r ^ 2 * s2) * (r + a₀ * (r ^ 2 * s2)) := by dsimp [dA3]; ring
    rw [hsub, hr4sh2]; dsimp [AK]
    linear_combination (a₀ ^ 2 * (y - 1) * (y + 1) * (E ^ 2 - E * Ei + Ei ^ 2 + 1)) * hEEi
  have hBh : distortedExtremalKerrB a₀ N q r y = BK + r ^ 2 * dB := by
    rw [distortedExtremalKerrB_eq_Bh]
    unfold weylErnstX weylErnstC weylErnstS
    rw [hPhi_eq, hSig_eq, hE2, hEi2]
    have hsub : r ^ 2 * dB =
        (1 / 4 : ℝ) * a₀ ^ 2 * (y * (r ^ 4 * sh ^ 2) + (r ^ 2 * sh) * ch) *
            (4 * y + y * (r ^ 4 * sh ^ 2) + (r ^ 2 * sh) * ch) +
          4 * a₀ * (r ^ 2 * s2) * (a₀ + r + a₀ * (r ^ 2 * s2)) := by dsimp [dB]; ring
    rw [hsub, hr4sh2, hr2sh]; dsimp [BK, ch, E, Ei]
    change ((r + 2 * a₀ * (r ^ 2 * s2) + a₀) ^ 2 +
        (y * ((1 / 2 : ℝ) * a₀ * (E ^ 2 + Ei ^ 2)) +
          (1 / 2 : ℝ) * a₀ * (E ^ 2 - Ei ^ 2)) ^ 2) =
      a₀ ^ 2 * y ^ 2 + (a₀ + r) ^ 2 +
        ((1 / 4 : ℝ) * a₀ ^ 2 * (y * (E - Ei) ^ 2 + (E - Ei) * (E + Ei)) *
            (4 * y + y * (E - Ei) ^ 2 + (E - Ei) * (E + Ei)) +
          4 * a₀ * (r ^ 2 * s2) * (a₀ + r + a₀ * (r ^ 2 * s2)))
    linear_combination (a₀ ^ 2 * y * (E ^ 2 * y + E ^ 2 - E * Ei * y + Ei ^ 2 * y - Ei ^ 2 + y)) * hEEi
  have hCt : weylErnstCt a₀ N q r y = CtK + r ^ 2 * dCt := by
    unfold weylErnstCt weylErnstX weylErnstC weylErnstS
    rw [hPhi_eq, hSig_eq, hE2, hEi2]
    have hsub : r ^ 2 * dCt =
        (1 / 2 : ℝ) * a₀ * (a₀ * (1 - y ^ 2) * (r ^ 4 * sh ^ 2) +
            r * ((r ^ 4 * sh ^ 2) + y * (r ^ 2 * sh) * ch) +
            2 * a₀ * (r ^ 2 * s2) * (2 + (r ^ 4 * sh ^ 2) + y * (r ^ 2 * sh) * ch)) := by
      dsimp [dCt, EpEM, EmEM]; ring
    rw [hsub, hr4sh2, hr2sh]; dsimp [CtK, ch, E, Ei]
    change a₀ * (1 - y ^ 2) * ((1 / 2 : ℝ) * a₀ * (E ^ 2 + Ei ^ 2)) +
        (r + 2 * a₀ * (r ^ 2 * s2)) *
          ((1 / 2 : ℝ) * a₀ * (E ^ 2 + Ei ^ 2) + y * ((1 / 2 : ℝ) * a₀ * (E ^ 2 - Ei ^ 2))) =
      a₀ * (a₀ * (1 - y ^ 2) + r) +
        (1 / 2 : ℝ) * a₀ * (a₀ * (1 - y ^ 2) * (E - Ei) ^ 2 +
          r * ((E - Ei) ^ 2 + y * (E - Ei) * (E + Ei)) +
          2 * a₀ * (r ^ 2 * s2) * (2 + (E - Ei) ^ 2 + y * (E - Ei) * (E + Ei)))
    linear_combination (-a₀ * (-2 * (r ^ 2 * s2) * a₀ + a₀ * y ^ 2 - a₀ - r)) * hEEi
  have hDt : weylErnstDt a₀ N q r y = DtK + r ^ 2 * dDt := by
    unfold weylErnstDt weylErnstX
    rw [hPhi_eq, hSig_eq, hE4, hEi4]
    have hsub : r ^ 2 * dDt =
        -(1 / 4 : ℝ) * a₀ ^ 2 * ((1 / 2 : ℝ) * ((1 + y) ^ 4 + (1 - y) ^ 4) *
            (r ^ 4 * sh ^ 2) * (4 + (r ^ 4 * sh ^ 2)) +
            4 * y * (1 + y ^ 2) * (2 + (r ^ 4 * sh ^ 2)) * (r ^ 2 * sh) * ch) +
          (1 - y ^ 2) * 4 * a₀ * (r ^ 2 * s2) * (2 * a₀ + r + a₀ * (r ^ 2 * s2)) := by
      dsimp [dDt, EpEM]; ring
    rw [hsub, hr4sh2, hr2sh]; dsimp [DtK, ch, E, Ei]
    change -(1 / 4 : ℝ) * a₀ ^ 2 * ((1 + y) ^ 4 * E ^ 4 + (1 - y) ^ 4 * Ei ^ 4) +
        (1 - y ^ 2) * ((2 * a₀ + (r + 2 * a₀ * (r ^ 2 * s2))) ^ 2 -
          (1 / 2 : ℝ) * a₀ ^ 2 * (1 - y ^ 2)) =
      (-a₀ ^ 2 * (y ^ 4 + 6 * y ^ 2 - 3) - (4 * a₀ * r + r ^ 2) * (y ^ 2 - 1)) +
        (-(1 / 4 : ℝ) * a₀ ^ 2 * ((1 / 2 : ℝ) * ((1 + y) ^ 4 + (1 - y) ^ 4) *
            (E - Ei) ^ 2 * (4 + (E - Ei) ^ 2) +
            4 * y * (1 + y ^ 2) * (2 + (E - Ei) ^ 2) * (E - Ei) * (E + Ei)) +
          (1 - y ^ 2) * 4 * a₀ * (r ^ 2 * s2) * (2 * a₀ + r + a₀ * (r ^ 2 * s2)))
    linear_combination
      (-a₀ ^ 2 * (2 * E ^ 2 * (y ^ 4 + 2 * y ^ 3 + 6 * y ^ 2 + 2 * y + 1) -
        3 * E * Ei * (y ^ 4 + 6 * y ^ 2 + 1) +
        2 * Ei ^ 2 * (y ^ 4 - 2 * y ^ 3 + 6 * y ^ 2 - 2 * y + 1) +
        (y ^ 4 + 6 * y ^ 2 + 1)) / 2) * hEEi
  unfold distortedExtremalKerrMetric4
  dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_fin_one]
  rw [← hEUs, ← hEVs, hAh, hBh, hCt, hDt]
  change (let EUs := 1 + r ^ 2 * up
    let EVs := 1 + r ^ 4 * vp
    let Bs := BK + r ^ 2 * dB
    let den := EUs * Bs
    let f00 := -a₀ ^ 2 * r ^ 2 * (a₀ ^ 2 * (y ^ 4 + 6 * y ^ 2 - 3) +
        (4 * a₀ * r + r ^ 2) * (y ^ 2 - 1)) + a₀ ^ 2 * dDt * r ^ 4
    let f01 := a₀ ^ 2 * (y ^ 2 + 1) * BK - a₀ ^ 2 * dDt * r ^ 2 +
      2 * a₀ * r ^ 2 * (2 * a₀ + r) * (EUs * dCt + up * CtK)
    let f03 := -a₀ * r * (y ^ 2 - 1) * (4 * a₀ ^ 3 + a₀ ^ 2 * r * (y ^ 2 + 7) +
        4 * a₀ * r ^ 2 + r ^ 3) + a₀ * dDt * r ^ 4 +
      4 * a₀ ^ 2 * r ^ 3 * (EUs * dCt + up * CtK)
    let f11 := a₀ ^ 2 * dDt - dA3 * r * (2 * a₀ + r) ^ 2 * EUs ^ 2 +
      (2 * BK * dB + r ^ 2 * dB ^ 2) * EVs + BK ^ 2 * r ^ 2 * vp -
      4 * a₀ * (2 * a₀ + r) * (EUs * dCt + up * CtK) -
      up * (2 + r ^ 2 * up) * AK * (2 * a₀ + r) ^ 2
    let f13 := a₀ * (y ^ 2 - 1) * BK - a₀ * dDt * r ^ 2 -
      2 * a₀ * r ^ 2 * (2 * a₀ + r) * EUs ^ 2 * dA3 -
      2 * a₀ * up * (2 + r ^ 2 * up) * r * (2 * a₀ + r) * AK +
      2 * r * (-2 * a₀ ^ 2 + 2 * a₀ * r + r ^ 2) * (EUs * dCt + up * CtK)
    let f33 := -(y ^ 2 - 1) * (4 * a₀ ^ 4 + 8 * a₀ ^ 3 * r + a₀ ^ 2 * r ^ 2 * (y ^ 2 + 7) +
        4 * a₀ * r ^ 3 + r ^ 4) + dDt * r ^ 4 -
      4 * a₀ ^ 2 * r ^ 3 * EUs ^ 2 * dA3 -
      4 * a₀ ^ 2 * r ^ 2 * up * (2 + r ^ 2 * up) * AK +
      8 * a₀ * r ^ 3 * (EUs * dCt + up * CtK)
    f00 / den = a₀ ^ 2 * r ^ 2 * (DtK + r ^ 2 * dDt) / den ∧
    f01 / den = a₀ * (2 * (2 * a₀ + r) * EUs * (CtK + r ^ 2 * dCt) -
      a₀ * (DtK + r ^ 2 * dDt)) / den ∧
    f01 / den = a₀ * (2 * (2 * a₀ + r) * EUs * (CtK + r ^ 2 * dCt) -
      a₀ * (DtK + r ^ 2 * dDt)) / den ∧
    f03 / den = a₀ * r * (4 * a₀ * EUs * (CtK + r ^ 2 * dCt) +
      r * (DtK + r ^ 2 * dDt)) / den ∧
    f03 / den = a₀ * r * (4 * a₀ * EUs * (CtK + r ^ 2 * dCt) +
      r * (DtK + r ^ 2 * dDt)) / den ∧
    Bs * EVs / (EUs * (1 - y ^ 2)) = Bs * EVs / (EUs * (1 - y ^ 2)) ∧
    f33 / den = (r ^ 2 * (DtK + r ^ 2 * dDt) - 4 * a₀ ^ 2 * EUs ^ 2 * (AK + r ^ 3 * dA3) +
      8 * a₀ * r * EUs * (CtK + r ^ 2 * dCt)) / den ∧
    r * (f13 / den) = (-a₀ * r * (DtK + r ^ 2 * dDt) -
      2 * a₀ * (2 * a₀ + r) * EUs ^ 2 * (AK + r ^ 3 * dA3) +
      2 * (-2 * a₀ ^ 2 + 2 * a₀ * r + r ^ 2) * EUs * (CtK + r ^ 2 * dCt)) / den ∧
    r * (f13 / den) = (-a₀ * r * (DtK + r ^ 2 * dDt) -
      2 * a₀ * (2 * a₀ + r) * EUs ^ 2 * (AK + r ^ 3 * dA3) +
      2 * (-2 * a₀ ^ 2 + 2 * a₀ * r + r ^ 2) * EUs * (CtK + r ^ 2 * dCt)) / den ∧
    r ^ 2 * (f11 / den) = (a₀ ^ 2 * (DtK + r ^ 2 * dDt) + Bs ^ 2 * EVs -
      (2 * a₀ + r) ^ 2 * EUs ^ 2 * (AK + r ^ 3 * dA3) -
      4 * a₀ * (2 * a₀ + r) * EUs * (CtK + r ^ 2 * dCt)) / den ∧
    (0 : ℝ) = 0 ∧ (0 : ℝ) = 0 ∧ (0 : ℝ) = 0 ∧ (0 : ℝ) = 0 ∧ (0 : ℝ) = 0 ∧ (0 : ℝ) = 0)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · congr 1; dsimp [DtK]; ring
  · congr 1; dsimp [AK, BK, CtK, DtK]; ring
  · congr 1; dsimp [AK, BK, CtK, DtK]; ring
  · congr 1; dsimp [AK, BK, CtK, DtK]; ring
  · congr 1; dsimp [AK, BK, CtK, DtK]; ring
  · congr 1; dsimp [AK, BK, CtK, DtK]; ring
  · rw [← mul_div_assoc]; congr 1; dsimp [AK, BK, CtK, DtK]; ring
  · rw [← mul_div_assoc]; congr 1; dsimp [AK, BK, CtK, DtK]; ring
  · rw [← mul_div_assoc]; congr 1; dsimp [AK, BK, CtK, DtK]; ring

/-! ### 2. Openness, `C^∞` smoothness, and 4D Lorentzian signature across `{r = 0}` and `{Â = 0}` -/

lemma contDiff_weylPotentialU_2d (N : ℕ) (q : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => weylPotentialU N q p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => weylPotentialU N q p.1 p.2) =
      fun p : ℝ × ℝ => p.1 ^ 2 * weylReducedU N q p.1 p.2 := by
    ext p; exact weylPotentialU_eq_r_sq_mul N q p.1 p.2
  rw [heq]
  exact (contDiff_fst.pow 2).mul (contDiff_weylReducedU N q)

lemma contDiff_weylPotentialPhi_2d (N : ℕ) (q : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => weylPotentialPhi N q p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => weylPotentialPhi N q p.1 p.2) =
      fun p : ℝ × ℝ => p.1 ^ 2 * weylReducedPhi N q p.1 p.2 := by
    ext p; exact weylPotentialPhi_eq_r_sq_mul N q p.1 p.2
  rw [heq]
  exact (contDiff_fst.pow 2).mul (contDiff_weylReducedPhi N q)

lemma contDiff_weylPotentialSigma_2d (N : ℕ) (q : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => weylPotentialSigma N q p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => weylPotentialSigma N q p.1 p.2) =
      fun p : ℝ × ℝ => p.1 ^ 2 * weylReducedSigma N q p.1 p.2 := by
    ext p; exact weylPotentialSigma_eq_r_sq_mul N q p.1 p.2
  rw [heq]
  exact (contDiff_fst.pow 2).mul (contDiff_weylReducedSigma N q)

lemma contDiff_weylPotentialV_2d (N : ℕ) (q : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => weylPotentialV N q p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => weylPotentialV N q p.1 p.2) =
      fun p : ℝ × ℝ => p.1 ^ 4 * weylReducedV N q p.1 p.2 := by
    ext p; exact weylPotentialV_eq_r_pow4_mul N q p.1 p.2
  rw [heq]
  exact (contDiff_fst.pow 4).mul (contDiff_weylReducedV N q)

lemma contDiff_distortedExtremalKerrB_2d (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => distortedExtremalKerrB a₀ N q p.1 p.2) := by
  unfold distortedExtremalKerrB
  have hPhi := contDiff_weylPotentialPhi_2d N q
  have hSig := contDiff_weylPotentialSigma_2d N q
  have hterm1 : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => (1 + p.2) * Real.exp (2 * weylPotentialPhi N q p.1 p.2) -
        (1 - p.2) * Real.exp (-2 * weylPotentialPhi N q p.1 p.2)) :=
    ((contDiff_const.add contDiff_snd).mul (Real.contDiff_exp.comp (contDiff_const.mul hPhi))).sub
      ((contDiff_const.sub contDiff_snd).mul (Real.contDiff_exp.comp (contDiff_const.mul hPhi)))
  have hterm2 : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => a₀ + p.1 + 2 * a₀ * weylPotentialSigma N q p.1 p.2) :=
    (contDiff_const.add contDiff_fst).add (contDiff_const.mul hSig)
  exact (contDiff_const.mul (hterm1.pow 2)).add (hterm2.pow 2)

lemma isOpen_distortedExtremalKerrDomain4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    IsOpen (distortedExtremalKerrDomain4 a₀ N q) := by
  have h1 : IsOpen {x : Vec4 | |x 2| < 1} :=
    isOpen_lt (continuous_abs.comp (coordCLM4 2).continuous) continuous_const
  have hpair : Continuous (fun x : Vec4 => (x 1, x 2)) :=
    (coordCLM4 1).continuous.prodMk (coordCLM4 2).continuous
  have hB : Continuous (fun x : Vec4 => distortedExtremalKerrB a₀ N q (x 1) (x 2)) :=
    (contDiff_distortedExtremalKerrB_2d a₀ N q).continuous.comp hpair
  exact h1.inter (isOpen_lt continuous_const hB)

lemma contDiffOn_distortedExtremalKerrMetric4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (μ ν : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => distortedExtremalKerrMetric4 a₀ N q x μ ν)
      (distortedExtremalKerrDomain4 a₀ N q) := by
  have hpair : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec4 => (x 1, x 2)) :=
    (contDiff_coord4 1).prodMk (contDiff_coord4 2)
  let r : Vec4 → ℝ := fun x => x 1
  let y : Vec4 → ℝ := fun x => x 2
  let u2 : Vec4 → ℝ := fun x => weylReducedU N q (r x) (y x)
  let p2 : Vec4 → ℝ := fun x => weylReducedPhi N q (r x) (y x)
  let s2 : Vec4 → ℝ := fun x => weylReducedSigma N q (r x) (y x)
  let v4 : Vec4 → ℝ := fun x => weylReducedV N q (r x) (y x)
  let Phi : Vec4 → ℝ := fun x => (r x) ^ 2 * p2 x
  let U : Vec4 → ℝ := fun x => (r x) ^ 2 * u2 x
  let V : Vec4 → ℝ := fun x => (r x) ^ 4 * v4 x
  let sh : Vec4 → ℝ := fun x => p2 x * (expSlope (Phi x) + expSlope (-Phi x))
  let ch : Vec4 → ℝ := fun x => Real.exp (Phi x) + Real.exp (-Phi x)
  let up : Vec4 → ℝ := fun x => 2 * u2 x * expSlope (2 * U x)
  let vp : Vec4 → ℝ := fun x => 2 * v4 x * expSlope (2 * V x)
  let EpEM : Vec4 → ℝ := fun x => 2 + (r x) ^ 4 * (sh x) ^ 2
  let EmEM : Vec4 → ℝ := fun x => (r x) ^ 2 * sh x * ch x
  let AK : Vec4 → ℝ := fun x => -a₀ ^ 2 * (1 - (y x) ^ 2) + (r x) ^ 2
  let BK : Vec4 → ℝ := fun x => a₀ ^ 2 * (y x) ^ 2 + (a₀ + r x) ^ 2
  let CtK : Vec4 → ℝ := fun x => a₀ * (a₀ * (1 - (y x) ^ 2) + r x)
  let dA3 : Vec4 → ℝ := fun x =>
    (1 / 4 : ℝ) * a₀ ^ 2 * ((y x) ^ 2 - 1) * r x * (sh x) ^ 2 * (4 + (r x) ^ 4 * (sh x) ^ 2) +
      4 * a₀ * s2 x * (1 + a₀ * r x * s2 x)
  let dB : Vec4 → ℝ := fun x =>
    (1 / 4 : ℝ) * a₀ ^ 2 * (y x * (r x) ^ 2 * (sh x) ^ 2 + sh x * ch x) *
        (4 * y x + y x * (r x) ^ 4 * (sh x) ^ 2 + (r x) ^ 2 * sh x * ch x) +
      4 * a₀ * s2 x * (a₀ + r x + a₀ * (r x) ^ 2 * s2 x)
  let dCt : Vec4 → ℝ := fun x =>
    (1 / 2 : ℝ) * a₀ * (a₀ * (1 - (y x) ^ 2) * (r x) ^ 2 * (sh x) ^ 2 +
        r x * ((r x) ^ 2 * (sh x) ^ 2 + y x * sh x * ch x) +
        2 * a₀ * s2 x * (EpEM x + y x * EmEM x))
  let dDt : Vec4 → ℝ := fun x =>
    -(1 / 4 : ℝ) * a₀ ^ 2 * ((1 / 2 : ℝ) * ((1 + y x) ^ 4 + (1 - y x) ^ 4) *
        (r x) ^ 2 * (sh x) ^ 2 * (4 + (r x) ^ 4 * (sh x) ^ 2) +
        4 * y x * (1 + (y x) ^ 2) * EpEM x * sh x * ch x) +
      (1 - (y x) ^ 2) * 4 * a₀ * s2 x * (2 * a₀ + r x + a₀ * (r x) ^ 2 * s2 x)
  let EUs : Vec4 → ℝ := fun x => 1 + (r x) ^ 2 * up x
  let EVs : Vec4 → ℝ := fun x => 1 + (r x) ^ 4 * vp x
  let Bs : Vec4 → ℝ := fun x => BK x + (r x) ^ 2 * dB x
  let den : Vec4 → ℝ := fun x => EUs x * Bs x
  let den2 : Vec4 → ℝ := fun x => EUs x * (1 - (y x) ^ 2)
  let combCt : Vec4 → ℝ := fun x => EUs x * dCt x + up x * CtK x
  let f00 : Vec4 → ℝ := fun x =>
    -a₀ ^ 2 * (r x) ^ 2 * (a₀ ^ 2 * ((y x) ^ 4 + 6 * (y x) ^ 2 - 3) +
        (4 * a₀ * r x + (r x) ^ 2) * ((y x) ^ 2 - 1)) + a₀ ^ 2 * dDt x * (r x) ^ 4
  let f01 : Vec4 → ℝ := fun x =>
    a₀ ^ 2 * ((y x) ^ 2 + 1) * BK x - a₀ ^ 2 * dDt x * (r x) ^ 2 +
      2 * a₀ * (r x) ^ 2 * (2 * a₀ + r x) * combCt x
  let f03 : Vec4 → ℝ := fun x =>
    -a₀ * r x * ((y x) ^ 2 - 1) * (4 * a₀ ^ 3 + a₀ ^ 2 * r x * ((y x) ^ 2 + 7) +
        4 * a₀ * (r x) ^ 2 + (r x) ^ 3) + a₀ * dDt x * (r x) ^ 4 +
      4 * a₀ ^ 2 * (r x) ^ 3 * combCt x
  let f11 : Vec4 → ℝ := fun x =>
    a₀ ^ 2 * dDt x - dA3 x * r x * (2 * a₀ + r x) ^ 2 * (EUs x) ^ 2 +
      (2 * BK x * dB x + (r x) ^ 2 * (dB x) ^ 2) * EVs x + (BK x) ^ 2 * (r x) ^ 2 * vp x -
      4 * a₀ * (2 * a₀ + r x) * combCt x -
      up x * (2 + (r x) ^ 2 * up x) * AK x * (2 * a₀ + r x) ^ 2
  let f13 : Vec4 → ℝ := fun x =>
    a₀ * ((y x) ^ 2 - 1) * BK x - a₀ * dDt x * (r x) ^ 2 -
      2 * a₀ * (r x) ^ 2 * (2 * a₀ + r x) * (EUs x) ^ 2 * dA3 x -
      2 * a₀ * up x * (2 + (r x) ^ 2 * up x) * r x * (2 * a₀ + r x) * AK x +
      2 * r x * (-2 * a₀ ^ 2 + 2 * a₀ * r x + (r x) ^ 2) * combCt x
  let f33 : Vec4 → ℝ := fun x =>
    -((y x) ^ 2 - 1) * (4 * a₀ ^ 4 + 8 * a₀ ^ 3 * r x + a₀ ^ 2 * (r x) ^ 2 * ((y x) ^ 2 + 7) +
        4 * a₀ * (r x) ^ 3 + (r x) ^ 4) + dDt x * (r x) ^ 4 -
      4 * a₀ ^ 2 * (r x) ^ 3 * (EUs x) ^ 2 * dA3 x -
      4 * a₀ ^ 2 * (r x) ^ 2 * up x * (2 + (r x) ^ 2 * up x) * AK x +
      8 * a₀ * (r x) ^ 3 * combCt x
  have hr : ContDiff ℝ (⊤ : ℕ∞) r := contDiff_coord4 1
  have hy : ContDiff ℝ (⊤ : ℕ∞) y := contDiff_coord4 2
  have hu2 : ContDiff ℝ (⊤ : ℕ∞) u2 := (contDiff_weylReducedU N q).comp hpair
  have hp2 : ContDiff ℝ (⊤ : ℕ∞) p2 := (contDiff_weylReducedPhi N q).comp hpair
  have hs2 : ContDiff ℝ (⊤ : ℕ∞) s2 := (contDiff_weylReducedSigma N q).comp hpair
  have hv4 : ContDiff ℝ (⊤ : ℕ∞) v4 := (contDiff_weylReducedV N q).comp hpair
  have hPhi : ContDiff ℝ (⊤ : ℕ∞) Phi := (hr.pow 2).mul hp2
  have hU : ContDiff ℝ (⊤ : ℕ∞) U := (hr.pow 2).mul hu2
  have hV : ContDiff ℝ (⊤ : ℕ∞) V := (hr.pow 4).mul hv4
  have hsh : ContDiff ℝ (⊤ : ℕ∞) sh :=
    hp2.mul ((contDiff_expSlope.comp hPhi).add (contDiff_expSlope.comp hPhi.neg))
  have hch : ContDiff ℝ (⊤ : ℕ∞) ch :=
    (Real.contDiff_exp.comp hPhi).add (Real.contDiff_exp.comp hPhi.neg)
  have hup : ContDiff ℝ (⊤ : ℕ∞) up :=
    (contDiff_const.mul hu2).mul (contDiff_expSlope.comp (contDiff_const.mul hU))
  have hvp : ContDiff ℝ (⊤ : ℕ∞) vp :=
    (contDiff_const.mul hv4).mul (contDiff_expSlope.comp (contDiff_const.mul hV))
  have hEpEM : ContDiff ℝ (⊤ : ℕ∞) EpEM := contDiff_const.add ((hr.pow 4).mul (hsh.pow 2))
  have hEmEM : ContDiff ℝ (⊤ : ℕ∞) EmEM := ((hr.pow 2).mul hsh).mul hch
  have hAK : ContDiff ℝ (⊤ : ℕ∞) AK :=
    (contDiff_const.mul (contDiff_const.sub (hy.pow 2))).add (hr.pow 2)
  have hBK : ContDiff ℝ (⊤ : ℕ∞) BK :=
    (contDiff_const.mul (hy.pow 2)).add ((contDiff_const.add hr).pow 2)
  have hCtK : ContDiff ℝ (⊤ : ℕ∞) CtK :=
    contDiff_const.mul ((contDiff_const.mul (contDiff_const.sub (hy.pow 2))).add hr)
  have hdA3 : ContDiff ℝ (⊤ : ℕ∞) dA3 :=
    (((((contDiff_const.mul ((hy.pow 2).sub contDiff_const)).mul hr).mul
      (hsh.pow 2)).mul (contDiff_const.add ((hr.pow 4).mul (hsh.pow 2)))).add
    ((contDiff_const.mul hs2).mul (contDiff_const.add ((contDiff_const.mul hr).mul hs2))))
  have hdB : ContDiff ℝ (⊤ : ℕ∞) dB :=
    ((contDiff_const.mul (((hy.mul (hr.pow 2)).mul (hsh.pow 2)).add (hsh.mul hch))).mul
      (((contDiff_const.mul hy).add ((hy.mul (hr.pow 4)).mul (hsh.pow 2))).add
        (((hr.pow 2).mul hsh).mul hch))).add
    ((contDiff_const.mul hs2).mul
      ((contDiff_const.add hr).add ((contDiff_const.mul (hr.pow 2)).mul hs2)))
  have hdCt : ContDiff ℝ (⊤ : ℕ∞) dCt := contDiff_const.mul
    (((((contDiff_const.mul (contDiff_const.sub (hy.pow 2))).mul (hr.pow 2)).mul (hsh.pow 2)).add
      (hr.mul (((hr.pow 2).mul (hsh.pow 2)).add ((hy.mul hsh).mul hch)))).add
    ((contDiff_const.mul hs2).mul (hEpEM.add (hy.mul hEmEM))))
  have hdDt : ContDiff ℝ (⊤ : ℕ∞) dDt :=
    (contDiff_const.mul
      (((((contDiff_const.mul (((contDiff_const.add hy).pow 4).add
          ((contDiff_const.sub hy).pow 4))).mul (hr.pow 2)).mul (hsh.pow 2)).mul
        (contDiff_const.add ((hr.pow 4).mul (hsh.pow 2)))).add
        (((((contDiff_const.mul hy).mul (contDiff_const.add (hy.pow 2))).mul hEpEM).mul hsh).mul hch))).add
    (((contDiff_const.sub (hy.pow 2)).mul (contDiff_const.mul hs2)).mul
      ((contDiff_const.add hr).add ((contDiff_const.mul (hr.pow 2)).mul hs2)))
  have hEUs : ContDiff ℝ (⊤ : ℕ∞) EUs := contDiff_const.add ((hr.pow 2).mul hup)
  have hEVs : ContDiff ℝ (⊤ : ℕ∞) EVs := contDiff_const.add ((hr.pow 4).mul hvp)
  have hBs : ContDiff ℝ (⊤ : ℕ∞) Bs := hBK.add ((hr.pow 2).mul hdB)
  have hden : ContDiff ℝ (⊤ : ℕ∞) den := hEUs.mul hBs
  have hden2 : ContDiff ℝ (⊤ : ℕ∞) den2 := hEUs.mul (contDiff_const.sub (hy.pow 2))
  have hcombCt : ContDiff ℝ (⊤ : ℕ∞) combCt := (hEUs.mul hdCt).add (hup.mul hCtK)
  have hf00 : ContDiff ℝ (⊤ : ℕ∞) f00 :=
    (((contDiff_const.mul (hr.pow 2)).mul
      ((contDiff_const.mul (((hy.pow 4).add (contDiff_const.mul (hy.pow 2))).sub contDiff_const)).add
        (((contDiff_const.mul hr).add (hr.pow 2)).mul ((hy.pow 2).sub contDiff_const)))).add
    ((contDiff_const.mul hdDt).mul (hr.pow 4)))
  have hf01 : ContDiff ℝ (⊤ : ℕ∞) f01 :=
    (((contDiff_const.mul ((hy.pow 2).add contDiff_const)).mul hBK).sub
      ((contDiff_const.mul hdDt).mul (hr.pow 2))).add
    ((((contDiff_const.mul (hr.pow 2)).mul (contDiff_const.add hr)).mul hcombCt))
  have hf03 : ContDiff ℝ (⊤ : ℕ∞) f03 :=
    (((((contDiff_const.mul hr).mul ((hy.pow 2).sub contDiff_const)).mul
      ((((contDiff_const.add ((contDiff_const.mul hr).mul ((hy.pow 2).add contDiff_const))).add
        (contDiff_const.mul (hr.pow 2))).add (hr.pow 3)))).add
      ((contDiff_const.mul hdDt).mul (hr.pow 4))).add
    (((contDiff_const.mul (hr.pow 3)).mul hcombCt)))
  have hf11 : ContDiff ℝ (⊤ : ℕ∞) f11 :=
    ((((((contDiff_const.mul hdDt).sub
      (((hdA3.mul hr).mul ((contDiff_const.add hr).pow 2)).mul (hEUs.pow 2))).add
      ((((contDiff_const.mul hBK).mul hdB).add ((hr.pow 2).mul (hdB.pow 2))).mul hEVs)).add
      (((hBK.pow 2).mul (hr.pow 2)).mul hvp)).sub
      (((contDiff_const.mul (contDiff_const.add hr)).mul hcombCt))).sub
    ((((hup.mul (contDiff_const.add ((hr.pow 2).mul hup))).mul hAK).mul
      ((contDiff_const.add hr).pow 2))))
  have hf13 : ContDiff ℝ (⊤ : ℕ∞) f13 :=
    ((((((contDiff_const.mul ((hy.pow 2).sub contDiff_const)).mul hBK).sub
      ((contDiff_const.mul hdDt).mul (hr.pow 2))).sub
      (((((contDiff_const.mul (hr.pow 2)).mul (contDiff_const.add hr)).mul
        (hEUs.pow 2)).mul hdA3))).sub
      ((((((contDiff_const.mul hup).mul (contDiff_const.add ((hr.pow 2).mul hup))).mul hr).mul
        (contDiff_const.add hr)).mul hAK))).add
    ((((contDiff_const.mul hr).mul
      ((contDiff_const.add (contDiff_const.mul hr)).add (hr.pow 2))).mul hcombCt)))
  have hf33 : ContDiff ℝ (⊤ : ℕ∞) f33 :=
    (((((((hy.pow 2).sub contDiff_const).neg.mul
      ((((contDiff_const.add (contDiff_const.mul hr)).add
        (((contDiff_const.mul (hr.pow 2)).mul ((hy.pow 2).add contDiff_const)))).add
        (contDiff_const.mul (hr.pow 3))).add (hr.pow 4))).add
      (hdDt.mul (hr.pow 4))).sub
      ((((contDiff_const.mul (hr.pow 3)).mul (hEUs.pow 2)).mul hdA3))).sub
      (((((contDiff_const.mul (hr.pow 2)).mul hup).mul
        (contDiff_const.add ((hr.pow 2).mul hup))).mul hAK))).add
    (((contDiff_const.mul (hr.pow 3)).mul hcombCt)))
  have hEUs_eq : ∀ x : Vec4, EUs x = Real.exp (2 * weylPotentialU N q (x 1) (x 2)) := by
    intro x
    dsimp [EUs, up, U, u2, r, y]
    rw [weylPotentialU_eq_r_sq_mul]
    have hm := mul_expSlope (2 * ((x 1) ^ 2 * weylReducedU N q (x 1) (x 2)))
    linarith
  have hEVs_eq : ∀ x : Vec4, EVs x = Real.exp (2 * weylPotentialV N q (x 1) (x 2)) := by
    intro x
    dsimp [EVs, vp, V, v4, r, y]
    rw [weylPotentialV_eq_r_pow4_mul]
    have hm := mul_expSlope (2 * ((x 1) ^ 4 * weylReducedV N q (x 1) (x 2)))
    linarith
  have hden2_ne : ∀ x ∈ distortedExtremalKerrDomain4 a₀ N q, den2 x ≠ 0 := by
    intro x hx
    dsimp [den2]
    rw [hEUs_eq x]
    have hy1 : 1 - (y x) ^ 2 ≠ 0 := by have hlt := abs_lt.mp hx.1; dsimp [y]; nlinarith
    exact mul_ne_zero (Real.exp_ne_zero _) hy1
  have hden_ne : ∀ x ∈ distortedExtremalKerrDomain4 a₀ N q, den x ≠ 0 := by
    intro x hx
    have hent := (distortedExtremalKerrMetric4_entries a₀ N q x).2.2.2.2.2.1
    have hg22 : distortedExtremalKerrMetric4 a₀ N q x 2 2 = Bs x * EVs x / den2 x := rfl
    rw [hg22, hEUs_eq x, hEVs_eq x] at hent
    dsimp [den2] at hent
    rw [hEUs_eq x] at hent
    have hy1 : 1 - (x 2) ^ 2 ≠ 0 := by have hlt := abs_lt.mp hx.1; nlinarith
    have heu : Real.exp (2 * weylPotentialU N q (x 1) (x 2)) ≠ 0 := Real.exp_ne_zero _
    have hev : Real.exp (2 * weylPotentialV N q (x 1) (x 2)) ≠ 0 := Real.exp_ne_zero _
    have hBs_eq : Bs x = distortedExtremalKerrB a₀ N q (x 1) (x 2) := by
      dsimp [y] at hent
      have hmul : Real.exp (2 * weylPotentialU N q (x 1) (x 2)) * (1 - (x 2) ^ 2) ≠ 0 :=
        mul_ne_zero heu hy1
      have h1 := (div_left_inj' hmul).mp hent
      exact mul_right_cancel₀ hev h1
    dsimp [den]
    rw [hEUs_eq x, hBs_eq]
    exact mul_ne_zero heu (ne_of_gt hx.2)
  revert μ ν
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    dsimp only [distortedExtremalKerrMetric4, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_fin_one]
  · exact hf00.contDiffOn.div hden.contDiffOn hden_ne
  · exact hf01.contDiffOn.div hden.contDiffOn hden_ne
  · exact contDiffOn_const
  · exact hf03.contDiffOn.div hden.contDiffOn hden_ne
  · exact hf01.contDiffOn.div hden.contDiffOn hden_ne
  · exact hf11.contDiffOn.div hden.contDiffOn hden_ne
  · exact contDiffOn_const
  · exact hf13.contDiffOn.div hden.contDiffOn hden_ne
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact (hBs.mul hEVs).contDiffOn.div hden2.contDiffOn hden2_ne
  · exact contDiffOn_const
  · exact hf03.contDiffOn.div hden.contDiffOn hden_ne
  · exact hf13.contDiffOn.div hden.contDiffOn hden_ne
  · exact contDiffOn_const
  · exact hf33.contDiffOn.div hden.contDiffOn hden_ne

lemma isSymm_distortedExtremalKerrMetric4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (x : Vec4) :
    (distortedExtremalKerrMetric4 a₀ N q x).IsSymm := by
  ext i j
  revert i j
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    simp [distortedExtremalKerrMetric4]

/-- `4 × 4` block matrix `(0, 3) ⊕ (1) ⊕ (2)` with indefinite `2 × 2` block `p s - q₀² < 0` and
positive diagonal entries `g₁ > 0, g₂ > 0` has Lorentzian signature `(-, +, +, +)`. -/
lemma isLorentzianMatrix4_block211 {p q₀ s g₁ g₂ : ℝ}
    (hdet2 : p * s - q₀ ^ 2 < 0) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) :
    IsLorentzianMatrix4
      !![p,  0,  0,  q₀;
         0,  g₁, 0,  0;
         0,  0,  g₂, 0;
         q₀, 0,  0,  s] := by
  set M : Matrix (Fin 4) (Fin 4) ℝ :=
    !![p,  0,  0,  q₀;
       0,  g₁, 0,  0;
       0,  0,  g₂, 0;
       q₀, 0,  0,  s]
  have hneg_vec : ∃ u₀ u₃ : ℝ, p * u₀ ^ 2 + 2 * q₀ * u₀ * u₃ + s * u₃ ^ 2 < 0 := by
    rcases lt_trichotomy p 0 with hp | hp | hp
    · exact ⟨1, 0, by nlinarith⟩
    · have hq₀ : q₀ ≠ 0 := by intro h0; subst h0; subst hp; linarith
      refine ⟨-1 - s, 2 * q₀, ?_⟩
      subst hp
      have hq2 : 0 < q₀ ^ 2 := sq_pos_of_ne_zero hq₀
      nlinarith
    · refine ⟨-q₀, p, ?_⟩
      have : p * (-q₀) ^ 2 + 2 * q₀ * (-q₀) * p + s * p ^ 2 = p * (p * s - q₀ ^ 2) := by ring
      rw [this]; nlinarith
  have hpos_vec : ∃ u₀ u₃ : ℝ, 0 < p * u₀ ^ 2 + 2 * q₀ * u₀ * u₃ + s * u₃ ^ 2 := by
    rcases lt_trichotomy p 0 with hp | hp | hp
    · refine ⟨-q₀, p, ?_⟩
      have : p * (-q₀) ^ 2 + 2 * q₀ * (-q₀) * p + s * p ^ 2 = p * (p * s - q₀ ^ 2) := by ring
      rw [this]; nlinarith
    · have hq₀ : q₀ ≠ 0 := by intro h0; subst h0; subst hp; linarith
      refine ⟨1 - s, 2 * q₀, ?_⟩
      subst hp
      have hq2 : 0 < q₀ ^ 2 := sq_pos_of_ne_zero hq₀
      nlinarith
    · exact ⟨1, 0, by nlinarith⟩
  refine
    { isSymm := by
        ext i j; revert i j
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp [M]
      det_neg := by
        have hd : M.det = (p * s - q₀ ^ 2) * g₁ * g₂ := by
          rw [Matrix.det_succ_row_zero]
          simp [M, Fin.sum_univ_four, Fin.succAbove, Matrix.det_fin_three]
          ring
        rw [hd]
        have hg12 : 0 < g₁ * g₂ := mul_pos hg₁ hg₂
        nlinarith
      timelike_exists := by
        rcases hneg_vec with ⟨u₀, u₃, hu⟩
        refine ⟨u₀ • basisVec4 0 + u₃ • basisVec4 3, ?_⟩
        have hq : quadForm4 M (u₀ • basisVec4 0 + u₃ • basisVec4 3) =
            p * u₀ ^ 2 + 2 * q₀ * u₀ * u₃ + s * u₃ ^ 2 := by
          unfold quadForm4 bilinForm4
          simp only [M, Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            basisVec4_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
            Fin.isValue, ↓reduceIte, Fin.reduceEq]
          ring
        rw [hq]; exact hu
      spacelike3_exists := by
        rcases hpos_vec with ⟨u₀, u₃, hu⟩
        refine ⟨u₀ • basisVec4 0 + u₃ • basisVec4 3, basisVec4 1, basisVec4 2, ?_⟩
        intro c₁ c₂ c₃ hc
        have hq : quadForm4 M
            (c₁ • (u₀ • basisVec4 0 + u₃ • basisVec4 3) + c₂ • basisVec4 1 + c₃ • basisVec4 2) =
            c₁ ^ 2 * (p * u₀ ^ 2 + 2 * q₀ * u₀ * u₃ + s * u₃ ^ 2) + c₂ ^ 2 * g₁ + c₃ ^ 2 * g₂ := by
          unfold quadForm4 bilinForm4
          simp only [M, Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            basisVec4_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
            Fin.isValue, ↓reduceIte, Fin.reduceEq]
          ring
        rw [hq]
        rcases hc with h1 | h2 | h3
        · have : 0 < c₁ ^ 2 := sq_pos_of_ne_zero h1
          have : 0 ≤ c₂ ^ 2 * g₁ := by positivity
          have : 0 ≤ c₃ ^ 2 * g₂ := by positivity
          nlinarith
        · have : 0 < c₂ ^ 2 := sq_pos_of_ne_zero h2
          have : 0 ≤ c₁ ^ 2 * (p * u₀ ^ 2 + 2 * q₀ * u₀ * u₃ + s * u₃ ^ 2) :=
            mul_nonneg (sq_nonneg _) (le_of_lt hu)
          have : 0 ≤ c₃ ^ 2 * g₂ := by positivity
          nlinarith
        · have : 0 < c₃ ^ 2 := sq_pos_of_ne_zero h3
          have : 0 ≤ c₁ ^ 2 * (p * u₀ ^ 2 + 2 * q₀ * u₀ * u₃ + s * u₃ ^ 2) :=
            mul_nonneg (sq_nonneg _) (le_of_lt hu)
          have : 0 ≤ c₂ ^ 2 * g₁ := by positivity
          nlinarith }

/-- Null-horizon `4 × 4` matrix (`G_{00} = G_{03} = 0`, `G_{01} > 0, G_{22} > 0, G_{33} > 0`)
has Lorentzian signature `(-, +, +, +)`. -/
lemma isLorentzianMatrix4_null_horizon {g₀₁ g₁₁ g₁₃ g₂₂ g₃₃ : ℝ}
    (hg₀₁ : 0 < g₀₁) (hg₂₂ : 0 < g₂₂) (hg₃₃ : 0 < g₃₃) :
    IsLorentzianMatrix4
      !![0,   g₀₁, 0,   0;
         g₀₁, g₁₁, 0,   g₁₃;
         0,   0,   g₂₂, 0;
         0,   g₁₃, 0,   g₃₃] := by
  set M : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0,   g₀₁, 0,   0;
       g₀₁, g₁₁, 0,   g₁₃;
       0,   0,   g₂₂, 0;
       0,   g₁₃, 0,   g₃₃]
  have hg₀₁_ne : g₀₁ ≠ 0 := ne_of_gt hg₀₁
  have hg₃₃_ne : g₃₃ ≠ 0 := ne_of_gt hg₃₃
  refine
    { isSymm := by
        ext i j; revert i j
        refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp [M]
      det_neg := by
        have hd : M.det = -(g₀₁ ^ 2 * g₂₂ * g₃₃) := by
          rw [Matrix.det_succ_row_zero]
          simp [M, Fin.sum_univ_four, Fin.succAbove, Matrix.det_fin_three]
          ring
        rw [hd]
        have : 0 < g₀₁ ^ 2 * g₂₂ * g₃₃ := by positivity
        linarith
      timelike_exists := by
        let α := (-1 - g₁₁) / (2 * g₀₁)
        refine ⟨α • basisVec4 0 + basisVec4 1, ?_⟩
        have hq : quadForm4 M (α • basisVec4 0 + basisVec4 1) = -1 := by
          unfold quadForm4 bilinForm4
          simp only [M, Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            basisVec4_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
            Fin.isValue, ↓reduceIte, Fin.reduceEq]
          dsimp [α]; field_simp [hg₀₁_ne]; ring
        rw [hq]; norm_num
      spacelike3_exists := by
        let α := (1 - g₁₁ + g₁₃ ^ 2 / g₃₃) / (2 * g₀₁)
        let β := g₁₃ / g₃₃
        refine ⟨α • basisVec4 0 + basisVec4 1 - β • basisVec4 3, basisVec4 2, basisVec4 3, ?_⟩
        intro c₁ c₂ c₃ hc
        have hq : quadForm4 M
            (c₁ • (α • basisVec4 0 + basisVec4 1 - β • basisVec4 3) +
             c₂ • basisVec4 2 + c₃ • basisVec4 3) =
            c₁ ^ 2 + c₂ ^ 2 * g₂₂ + c₃ ^ 2 * g₃₃ := by
          unfold quadForm4 bilinForm4
          simp only [M, Fin.sum_univ_four, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
            smul_eq_mul, basisVec4_apply, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
            Matrix.tail_cons, Fin.isValue, ↓reduceIte, Fin.reduceEq]
          dsimp [α, β]; field_simp [hg₀₁_ne, hg₃₃_ne]; ring
        rw [hq]
        rcases hc with h1 | h2 | h3
        · have : 0 < c₁ ^ 2 := sq_pos_of_ne_zero h1
          have : 0 ≤ c₂ ^ 2 * g₂₂ := by positivity
          have : 0 ≤ c₃ ^ 2 * g₃₃ := by positivity
          linarith
        · have : 0 < c₂ ^ 2 := sq_pos_of_ne_zero h2
          have : 0 ≤ c₁ ^ 2 := sq_nonneg _
          have : 0 ≤ c₃ ^ 2 * g₃₃ := by positivity
          nlinarith
        · have : 0 < c₃ ^ 2 := sq_pos_of_ne_zero h3
          have : 0 ≤ c₁ ^ 2 := sq_nonneg _
          have : 0 ≤ c₂ ^ 2 * g₂₂ := by positivity
          nlinarith }

theorem isLorentzianMetric4_distortedExtremalKerr {a₀ : ℝ} (ha₀ : 0 < a₀)
    (N : ℕ) (q : ℕ → ℝ) :
    IsLorentzianMetric4 (distortedExtremalKerrMetric4 a₀ N q)
      (distortedExtremalKerrDomain4 a₀ N q) := by
  intro x hx
  have hent := distortedExtremalKerrMetric4_entries a₀ N q x
  dsimp only at hent
  rcases hent with ⟨h00, h01, h10, h03, h30, h22, h33, h13, h31, h11,
    h02, h20, h12, h21, h23, h32⟩
  set r := x 1
  set y := x 2
  have hy_pos : 0 < 1 - y ^ 2 := by have hlt := abs_lt.mp hx.1; nlinarith
  have hy_ne : 1 - y ^ 2 ≠ 0 := ne_of_gt hy_pos
  have hBh_pos : 0 < distortedExtremalKerrB a₀ N q r y := hx.2
  have hBh_ne : distortedExtremalKerrB a₀ N q r y ≠ 0 := ne_of_gt hBh_pos
  have hEU_pos : 0 < Real.exp (2 * weylPotentialU N q r y) := Real.exp_pos _
  have hEU_ne : Real.exp (2 * weylPotentialU N q r y) ≠ 0 := ne_of_gt hEU_pos
  have hEV_pos : 0 < Real.exp (2 * weylPotentialV N q r y) := Real.exp_pos _
  by_cases hr : r = 0
  · have hU0 : weylPotentialU N q 0 y = 0 := by rw [weylPotentialU_eq_r_sq_mul]; simp
    have hPhi0 : weylPotentialPhi N q 0 y = 0 := by rw [weylPotentialPhi_eq_r_sq_mul]; simp
    have hSig0 : weylPotentialSigma N q 0 y = 0 := by rw [weylPotentialSigma_eq_r_sq_mul]; simp
    have hAh0 : weylErnstA a₀ N q 0 y = -a₀ ^ 2 * (1 - y ^ 2) := by
      unfold weylErnstA weylErnstX weylErnstC; simp [hPhi0, hSig0]; ring
    have hBh0 : distortedExtremalKerrB a₀ N q 0 y = a₀ ^ 2 * (1 + y ^ 2) := by
      rw [distortedExtremalKerrB_eq_Bh]; unfold weylErnstX weylErnstC weylErnstS
      simp [hPhi0, hSig0]; ring
    have hCt0 : weylErnstCt a₀ N q 0 y = a₀ ^ 2 * (1 - y ^ 2) := by
      unfold weylErnstCt weylErnstX weylErnstC weylErnstS; simp [hPhi0, hSig0]; ring
    have hDt0 : weylErnstDt a₀ N q 0 y = -a₀ ^ 2 * (y ^ 4 + 6 * y ^ 2 - 3) := by
      unfold weylErnstDt weylErnstX; rw [hPhi0, hSig0]; simp; ring
    have h00_0 : distortedExtremalKerrMetric4 a₀ N q x 0 0 = 0 := by
      rw [h00, hr]; simp
    have h03_0 : distortedExtremalKerrMetric4 a₀ N q x 0 3 = 0 := by
      rw [h03, hr]; simp
    have h30_0 : distortedExtremalKerrMetric4 a₀ N q x 3 0 = 0 := by
      rw [h30, hr]; simp
    have h01_pos : 0 < distortedExtremalKerrMetric4 a₀ N q x 0 1 := by
      rw [h01, hr, hU0, hBh0, hCt0, hDt0]
      have h1y : 0 < 1 + y ^ 2 := by positivity
      have heq : a₀ * (2 * (2 * a₀ + 0) * Real.exp (2 * 0) * (a₀ ^ 2 * (1 - y ^ 2)) -
          a₀ * (-a₀ ^ 2 * (y ^ 4 + 6 * y ^ 2 - 3))) /
          (Real.exp (2 * 0) * (a₀ ^ 2 * (1 + y ^ 2))) = a₀ ^ 2 * (1 + y ^ 2) := by
        simp only [mul_zero, Real.exp_zero, add_zero]
        field_simp [ne_of_gt ha₀, ne_of_gt h1y]; ring
      rw [heq]; positivity
    have h22_pos : 0 < distortedExtremalKerrMetric4 a₀ N q x 2 2 := by
      rw [h22]; positivity
    have h33_pos : 0 < distortedExtremalKerrMetric4 a₀ N q x 3 3 := by
      rw [h33, hr, hU0, hAh0, hBh0]
      have h1y : 0 < 1 + y ^ 2 := by positivity
      have heq : (0 ^ 2 * weylErnstDt a₀ N q 0 y -
          4 * a₀ ^ 2 * Real.exp (2 * 0) ^ 2 * (-a₀ ^ 2 * (1 - y ^ 2)) +
          8 * a₀ * 0 * Real.exp (2 * 0) * weylErnstCt a₀ N q 0 y) /
          (Real.exp (2 * 0) * (a₀ ^ 2 * (1 + y ^ 2))) =
          4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2) := by
        simp only [mul_zero, Real.exp_zero]
        field_simp [ne_of_gt ha₀, ne_of_gt h1y]; ring
      rw [heq]; positivity
    have hmat : distortedExtremalKerrMetric4 a₀ N q x =
        !![0, distortedExtremalKerrMetric4 a₀ N q x 0 1, 0, 0;
           distortedExtremalKerrMetric4 a₀ N q x 0 1,
             distortedExtremalKerrMetric4 a₀ N q x 1 1, 0,
             distortedExtremalKerrMetric4 a₀ N q x 1 3;
           0, 0, distortedExtremalKerrMetric4 a₀ N q x 2 2, 0;
           0, distortedExtremalKerrMetric4 a₀ N q x 1 3, 0,
             distortedExtremalKerrMetric4 a₀ N q x 3 3] := by
      have hs := isSymm_distortedExtremalKerrMetric4 a₀ N q x
      have h10_eq : distortedExtremalKerrMetric4 a₀ N q x 1 0 =
          distortedExtremalKerrMetric4 a₀ N q x 0 1 := by
        rw [h10, h01]
      have h31_eq : distortedExtremalKerrMetric4 a₀ N q x 3 1 =
          distortedExtremalKerrMetric4 a₀ N q x 1 3 := by
        have := congr_fun (congr_fun hs 1) 3
        simpa [Matrix.transpose_apply] using this
      ext i j; revert i j
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp [h00_0, h03_0, h30_0, h02, h20, h12, h21, h23, h32, h10_eq, h31_eq]
    rw [hmat]
    exact isLorentzianMatrix4_null_horizon h01_pos h22_pos h33_pos
  · set EU2 := Real.exp (2 * weylPotentialU N q r y)
    set EV2 := Real.exp (2 * weylPotentialV N q r y)
    set Ah := weylErnstA a₀ N q r y
    set Bh := distortedExtremalKerrB a₀ N q r y
    set Ct := weylErnstCt a₀ N q r y
    set Dt := weylErnstDt a₀ N q r y
    set gReg : Matrix (Fin 4) (Fin 4) ℝ :=
      !![-EU2 * Ah / Bh, 0,                      0,                            2 * r * Ct / Bh;
         0,              Bh * EV2 / (EU2 * r ^ 2), 0,                            0;
         0,              0,                      Bh * EV2 / (EU2 * (1 - y ^ 2)), 0;
         2 * r * Ct / Bh, 0,                      0,                            r ^ 2 * Dt / (EU2 * Bh)]
    set Jwp : Matrix (Fin 4) (Fin 4) ℝ :=
      !![0,    -1 - 2 * a₀ / r, 0, -2 * a₀;
         0,    1,               0, 0;
         0,    0,               1, 0;
         -a₀,  a₀ / r ^ 2,      0, -1]
    have hdet2 : (-EU2 * Ah / Bh) * (r ^ 2 * Dt / (EU2 * Bh)) - (2 * r * Ct / Bh) ^ 2 < 0 := by
      have hid : Ah * Dt = (1 - y ^ 2) * Bh ^ 2 - 4 * Ct ^ 2 := weylErnst_A_Dt_eq a₀ N q r y
      have hcancel : (-EU2 * Ah / Bh) * (r ^ 2 * Dt / (EU2 * Bh)) =
          -(Ah * Dt) * r ^ 2 / Bh ^ 2 := by
        field_simp [hBh_ne, hEU_ne]
      have heq : (-EU2 * Ah / Bh) * (r ^ 2 * Dt / (EU2 * Bh)) - (2 * r * Ct / Bh) ^ 2 =
          -r ^ 2 * (1 - y ^ 2) := by
        rw [hcancel, hid]
        field_simp [hBh_ne]; ring
      rw [heq]
      have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
      nlinarith
    have hg1 : 0 < Bh * EV2 / (EU2 * r ^ 2) := by
      have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
      positivity
    have hg2 : 0 < Bh * EV2 / (EU2 * (1 - y ^ 2)) := by positivity
    have hLorReg : IsLorentzianMatrix4 gReg := isLorentzianMatrix4_block211 hdet2 hg1 hg2
    have hJdet : IsUnit Jwp.det := by
      rw [isUnit_iff_ne_zero]
      have hd : Jwp.det = -2 * a₀ ^ 2 := by
        rw [Matrix.det_succ_row_zero]
        simp [Jwp, Fin.sum_univ_four, Fin.succAbove, Matrix.det_fin_three]
        ring
      rw [hd]
      have : 0 < a₀ ^ 2 := sq_pos_of_ne_zero (ne_of_gt ha₀)
      linarith
    have hG13 : distortedExtremalKerrMetric4 a₀ N q x 1 3 =
        (-a₀ * r * Dt - 2 * a₀ * (2 * a₀ + r) * EU2 ^ 2 * Ah +
          2 * (-2 * a₀ ^ 2 + 2 * a₀ * r + r ^ 2) * EU2 * Ct) / (r * (EU2 * Bh)) := by
      apply mul_left_cancel₀ hr
      rw [h13]; field_simp [hr, hEU_ne, hBh_ne]
    have hG31 : distortedExtremalKerrMetric4 a₀ N q x 3 1 =
        distortedExtremalKerrMetric4 a₀ N q x 1 3 := by
      apply mul_left_cancel₀ hr; rw [h31, h13]
    have hG11 : distortedExtremalKerrMetric4 a₀ N q x 1 1 =
        (a₀ ^ 2 * Dt + Bh ^ 2 * EV2 - (2 * a₀ + r) ^ 2 * EU2 ^ 2 * Ah -
          4 * a₀ * (2 * a₀ + r) * EU2 * Ct) / (r ^ 2 * (EU2 * Bh)) := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hr)
      rw [h11]; field_simp [hr, hEU_ne, hBh_ne]
    have hconj : Jwp.transpose * gReg * Jwp = distortedExtremalKerrMetric4 a₀ N q x := by
      ext i j; revert i j
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Jwp, gReg,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue,
          h00, h01, h10, h03, h30, h22, h33, hG31, hG13, hG11,
          h02, h20, h12, h21, h23, h32] <;>
        (field_simp [hr, hEU_ne, hBh_ne, hy_ne]; try ring)
    rw [← hconj]
    exact isLorentzianMatrix4_conj hLorReg hJdet

end TruthMines.BlackHoleUniqueness
