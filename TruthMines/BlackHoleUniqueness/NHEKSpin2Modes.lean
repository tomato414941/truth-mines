module

public import TruthMines.BlackHoleUniqueness.LegendrePoly
public import TruthMines.BlackHoleUniqueness.NHEKLinearized

/-!
# Boost-Weighted Transverse Perturbation Templates and Spin-2 NHEK Profiles

Defines the boost-weighted Gaussian-null transverse perturbation template `nhekTransversePert4`
and the explicit rational-Legendre profiles `nhekSpin2EigenPert4` around the 4D Near-Horizon
Extremal Kerr metric `nhekMetric4`, used to express the all-16-component Gaussian-null leading
difference of a single-multipole distorted extremal Kerr collar against ingoing extremal Kerr.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace TruthMines.BlackHoleUniqueness

/-- Boost radial weight `w = (1, -1, 0, 0)` of the NHEK coordinates `(v, r, y, φ)`. -/
def nhekWeight : Fin 4 → ℤ :=
  ![1, -1, 0, 0]

/-- Homogeneous radial factor `r ^ n * r ^ k` (`n : ℕ, k : ℤ`) on `{r ≠ 0}`. -/
def nhekRadialPow (n : ℕ) (k : ℤ) (r : ℝ) : ℝ :=
  r ^ n * r ^ k

lemma nhekRadialPow_zero (n : ℕ) (r : ℝ) :
    nhekRadialPow n 0 r = r ^ n := by
  simp [nhekRadialPow]

lemma nhekRadialPow_one (n : ℕ) (r : ℝ) :
    nhekRadialPow n 1 r = r ^ (n + 1) := by
  simp [nhekRadialPow, pow_succ]

lemma nhekRadialPow_two (n : ℕ) (r : ℝ) :
    nhekRadialPow n 2 r = r ^ (n + 2) := by
  calc
    nhekRadialPow n 2 r = r ^ n * r ^ 2 := by simp [nhekRadialPow]
    _ = r ^ (n + 2) := (pow_add r n 2).symm

/-- Boost-homogeneous order-`n` Gaussian-null symmetric `(0, 2)` perturbation around NHEK:
- `H_{00} = r^{n+2} fn(y, φ)`
- `H_{02} = H_{20} = r^{n+1} hyn(y, φ)`
- `H_{03} = H_{30} = r^{n+1} hpn(y, φ)`
- `H_{22} = r^n g_{yy}(y) (q11(y, φ) + tau(y, φ)/2)`
- `H_{23} = H_{32} = r^n (2 a₀²) q12(y, φ)`
- `H_{33} = r^n g_{φφ}(y) (-q11(y, φ) + tau(y, φ)/2)`
- `H_{1,·} = H_{·,1} = 0`. -/
def nhekTransversePert4 (a₀ : ℝ) (n : ℕ)
    (fn hyn hpn tau q11 q12 : ℝ → ℝ → ℝ) (x : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let y := x 2
  let φ := x 3
  let gyy := extKerrGyy a₀ y
  let gpp := extKerrGpp a₀ y
  !![r ^ (n + 2) * fn y φ,  0, r ^ (n + 1) * hyn y φ,                 r ^ (n + 1) * hpn y φ;
     0,                     0, 0,                                      0;
     r ^ (n + 1) * hyn y φ, 0, r ^ n * gyy * (q11 y φ + tau y φ / 2), r ^ n * (2 * a₀ ^ 2) * q12 y φ;
     r ^ (n + 1) * hpn y φ, 0, r ^ n * (2 * a₀ ^ 2) * q12 y φ,        r ^ n * gpp * (-q11 y φ + tau y φ / 2)]

lemma contDiff_deriv_of_contDiff_top {u : ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv u) := by
  have heq : deriv u = fun x : ℝ => fderiv ℝ u x 1 := funext fun x => rfl
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (hu.fderiv_right (by simp))

/-- Degree-8 polynomial helper for 1D product-rule differentiation. -/
def poly8 (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℝ) (s : ℝ) : ℝ :=
  c0 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3 + c4 * s ^ 4 +
    c5 * s ^ 5 + c6 * s ^ 6 + c7 * s ^ 7 + c8 * s ^ 8

/-- Formal derivative of `poly8`. -/
def poly8' (c1 c2 c3 c4 c5 c6 c7 c8 : ℝ) (s : ℝ) : ℝ :=
  c1 + 2 * c2 * s + 3 * c3 * s ^ 2 + 4 * c4 * s ^ 3 +
    5 * c5 * s ^ 4 + 6 * c6 * s ^ 5 + 7 * c7 * s ^ 6 + 8 * c8 * s ^ 7

lemma hasDerivAt_poly8 (c0 c1 c2 c3 c4 c5 c6 c7 c8 y : ℝ) :
    HasDerivAt (poly8 c0 c1 c2 c3 c4 c5 c6 c7 c8) (poly8' c1 c2 c3 c4 c5 c6 c7 c8 y) y := by
  unfold poly8 poly8'
  have h1 := (hasDerivAt_id y).const_mul c1
  have h2 := (hasDerivAt_pow 2 y).const_mul c2
  have h3 := (hasDerivAt_pow 3 y).const_mul c3
  have h4 := (hasDerivAt_pow 4 y).const_mul c4
  have h5 := (hasDerivAt_pow 5 y).const_mul c5
  have h6 := (hasDerivAt_pow 6 y).const_mul c6
  have h7 := (hasDerivAt_pow 7 y).const_mul c7
  have h8 := (hasDerivAt_pow 8 y).const_mul c8
  convert ((((((((hasDerivAt_const y c0).fun_add h1).fun_add h2).fun_add h3).fun_add h4).fun_add
    h5).fun_add h6).fun_add h7).fun_add h8 using 1
  norm_num; ring

/-- Second derivative polynomial `P_n''(X)` of the `n`-th Legendre polynomial. -/
def nhekEigenP2Poly (n : ℕ) : Polynomial ℝ :=
  (legendrePoly n).derivative.derivative

/-- Third derivative polynomial `P_n'''(X)` of the `n`-th Legendre polynomial. -/
def nhekEigenP3Poly (n : ℕ) : Polynomial ℝ :=
  (legendrePoly n).derivative.derivative.derivative

/-- Polynomial numerator of `nhekEigenQ11 n c₁ c₂`. -/
def nhekEigenQ11NumPoly (n : ℕ) (c₁ c₂ : ℝ) : Polynomial ℝ :=
  (1 - X ^ 2) * ((1 - X ^ 2) * C c₁ - C (2 * c₂) * X) * nhekEigenP2Poly n

/-- Polynomial numerator of `nhekEigenQ12 n c₁ c₂`. -/
def nhekEigenQ12NumPoly (n : ℕ) (c₁ c₂ : ℝ) : Polynomial ℝ :=
  (1 - X ^ 2) * (C (2 * c₁) * X + (1 - X ^ 2) * C c₂) * nhekEigenP2Poly n

/-- Polynomial numerator of `nhekEigenHy a₀ n c₁ c₂`. -/
def nhekEigenHyNumPoly (n : ℕ) (c₁ c₂ : ℝ) : Polynomial ℝ :=
  ((-C (4 * (n : ℝ) + 8) * X ^ 3 + C (4 * (n : ℝ) + 10) * X - C 2 * X ^ 5) * C c₁ +
   (C (2 * (n : ℝ) - 2) * X ^ 4 - C (4 * (n : ℝ) + 16) * X ^ 2 + C (2 * (n : ℝ) + 2)) * C c₂) *
    nhekEigenP2Poly n +
  ((-X ^ 6 + X ^ 4 + X ^ 2 - 1) * C c₁ + (-C 2 * X ^ 5 + C 2 * X) * C c₂) *
    nhekEigenP3Poly n

/-- Polynomial numerator of `nhekEigenHp a₀ n c₁ c₂`. -/
def nhekEigenHpNumPoly (n : ℕ) (c₁ c₂ : ℝ) : Polynomial ℝ :=
  C 2 * (X ^ 2 - 1) *
    (((C (2 * (n : ℝ) - 2) * X ^ 4 - C (4 * (n : ℝ) + 16) * X ^ 2 + C (2 * (n : ℝ) + 2)) * C c₁ +
      (C (4 * (n : ℝ) + 8) * X ^ 3 - C (4 * (n : ℝ) + 10) * X + C 2 * X ^ 5) * C c₂) *
      nhekEigenP2Poly n +
     ((-C 2 * X ^ 5 + C 2 * X) * C c₁ + (X ^ 6 - X ^ 4 - X ^ 2 + 1) * C c₂) *
      nhekEigenP3Poly n)

/-- Polynomial numerator of `nhekEigenF a₀ n c₁ c₂`. -/
def nhekEigenFNumPoly (n : ℕ) (c₁ c₂ : ℝ) : Polynomial ℝ :=
  ((C (-(n : ℝ) ^ 2 - (n : ℝ) + 2) * X ^ 8 +
    C (4 * (n : ℝ) ^ 2 - 4 * (n : ℝ) - 24) * X ^ 6 +
    C (-10 * (n : ℝ) ^ 2 - 66 * (n : ℝ) - 92) * X ^ 4 +
    C (12 * (n : ℝ) ^ 2 + 84 * (n : ℝ) + 120) * X ^ 2 +
    C (-5 * (n : ℝ) ^ 2 - 13 * (n : ℝ) - 6)) * C c₁ +
   (C (-2 * (n : ℝ) ^ 2 + 6 * (n : ℝ) + 12) * X ^ 7 +
    C (6 * (n : ℝ) ^ 2 + 30 * (n : ℝ) + 12) * X ^ 5 +
    C (-14 * (n : ℝ) ^ 2 - 86 * (n : ℝ) - 140) * X ^ 3 +
    C (10 * (n : ℝ) ^ 2 + 50 * (n : ℝ) + 52) * X) * C c₂) *
    nhekEigenP2Poly n +
  ((-C (8 * ((n : ℝ) + 2)) * X * (X ^ 2 - 1) ^ 2 * (X ^ 2 + 1)) * C c₁ +
   (C (4 * (n : ℝ) + 6) * X ^ 8 - C (8 * (n : ℝ) + 20) * X ^ 6 +
    C (8 * (n : ℝ) + 20) * X ^ 2 - C (4 * (n : ℝ) + 6)) * C c₂) *
    nhekEigenP3Poly n

/-- Smooth 1D spin-2 profile `Q_{11}(y)` on `ℝ`. -/
def nhekEigenQ11 (n : ℕ) (c₁ c₂ y : ℝ) : ℝ :=
  (nhekEigenQ11NumPoly n c₁ c₂).eval y / (y ^ 2 + 1)

/-- Smooth 1D spin-2 profile `Q_{12}(y)` on `ℝ`. -/
def nhekEigenQ12 (n : ℕ) (c₁ c₂ y : ℝ) : ℝ :=
  (nhekEigenQ12NumPoly n c₁ c₂).eval y / (y ^ 2 + 1)

/-- Smooth 1D spin-2 profile `H_y(y)` on `ℝ`. -/
def nhekEigenHy (a₀ : ℝ) (n : ℕ) (c₁ c₂ y : ℝ) : ℝ :=
  (a₀ ^ 2 / ((n : ℝ) + 1)) * ((nhekEigenHyNumPoly n c₁ c₂).eval y / (y ^ 2 + 1))

/-- Smooth 1D spin-2 profile `H_φ(y)` on `ℝ`. -/
def nhekEigenHp (a₀ : ℝ) (n : ℕ) (c₁ c₂ y : ℝ) : ℝ :=
  (a₀ ^ 2 / ((n : ℝ) + 1)) * ((nhekEigenHpNumPoly n c₁ c₂).eval y / (y ^ 2 + 1) ^ 2)

/-- Smooth 1D spin-2 profile `F(y)` on `ℝ`. -/
def nhekEigenF (a₀ : ℝ) (n : ℕ) (c₁ c₂ y : ℝ) : ℝ :=
  (a₀ ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
    ((nhekEigenFNumPoly n c₁ c₂).eval y / (y ^ 2 + 1) ^ 2)

/-- Axisymmetric order-`n` (`n ≥ 2`) spin-2 Gaussian-null perturbation family `(c₁, c₂) ∈ ℝ²`
around `nhekMetric4 a₀`, where `c₁` parametrizes the electric mode and `c₂` parametrizes the
magnetic mode. -/
def nhekSpin2EigenPert4 (a₀ : ℝ) (n : ℕ) (c₁ c₂ : ℝ) : Sym2Field4 :=
  nhekTransversePert4 a₀ n
    (fun y _ => nhekEigenF a₀ n c₁ c₂ y)
    (fun y _ => nhekEigenHy a₀ n c₁ c₂ y)
    (fun y _ => nhekEigenHp a₀ n c₁ c₂ y)
    (fun _ _ => 0)
    (fun y _ => nhekEigenQ11 n c₁ c₂ y)
    (fun y _ => nhekEigenQ12 n c₁ c₂ y)

end TruthMines.BlackHoleUniqueness
