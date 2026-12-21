module

public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import TruthMines.BlackHoleUniqueness.NHEKLinearized
public import TruthMines.BlackHoleUniqueness.Palatini4
public import TruthMines.BlackHoleUniqueness.TransverseSpectrum

/-!
# All-order non-axisymmetric 4D linearized vacuum transverse classification around NHEK

This module connects the exact 4D Levi-Civita linearized Ricci operator `linearizedRicci4`
(`Palatini4.lean`) around the 4D Near-Horizon Extremal Kerr background `nhekMetric4 a₀`
(`NHEKLinearized.lean`) to the non-axisymmetric spin-2 transverse horizon spectral classification
(`TransverseSpectrum.lean`), proving Main Theorem 1:

1. **Non-axisymmetric `n = 1` transverse rigidity (`nhek_transverse_n1_rigidity`)**:
   without assuming axisymmetry (`∂_φ = 0`) or pole boundary conditions, a smooth `2π`-periodic
   trace-fixed (`τ₁ = 0`) order-`1` transverse deformation satisfies
   `linearizedRicci4 (nhekMetric4 a₀) H = 0` on `nhekDomain4` if and only if all five profile
   functions vanish on `[-1, 1] × ℝ` (hence `H = 0` on `nhekDomain4`).
2. **All-order `n ≥ 2` non-axisymmetric transverse classification
   (`nhek_transverse_higher_order_classification`, `nhekSpin2EigenPert4_unique`)**:
   without assuming axisymmetry, vanishing trace `τ_n = 0`, or pole boundary conditions, for every
   `n ≥ 2` a smooth `2π`-periodic order-`n` transverse deformation satisfies all 16 components of
   `linearizedRicci4 (nhekMetric4 a₀) H = 0` on `nhekDomain4` if and only if `τ_n = 0` and there
   exist unique `(c₁, c₂) ∈ ℝ²` such that `H` agrees on `nhekDomain4` with the globally pole-smooth
   axisymmetric 4D spin-2 eigenmode `nhekSpin2EigenPert4 a₀ n c₁ c₂`.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix Set Topology
open scoped ContDiff

namespace TruthMines.BlackHoleUniqueness

/-! ### 1. Boost radial weights and `r`–`(y, φ)` separation calculus -/

/-- Boost radial weight `w = (1, -1, 0, 0)` of the NHEK coordinates `(v, r, y, φ)`. -/
def nhekWeight : Fin 4 → ℤ :=
  ![1, -1, 0, 0]

/-- Homogeneous radial factor `r ^ n * r ^ k` (`n : ℕ, k : ℤ`) on `{r ≠ 0}`. -/
def nhekRadialPow (n : ℕ) (k : ℤ) (r : ℝ) : ℝ :=
  r ^ n * r ^ k

lemma nhekRadialPow_ne_zero (n : ℕ) (k : ℤ) {r : ℝ} (hr : r ≠ 0) :
    nhekRadialPow n k r ≠ 0 :=
  mul_ne_zero (pow_ne_zero n hr) (zpow_ne_zero k hr)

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

lemma nhekRadialPow_mul_zpow (n : ℕ) (k m : ℤ) {r : ℝ} (hr : r ≠ 0) :
    nhekRadialPow n k r * r ^ m = nhekRadialPow n (k + m) r := by
  unfold nhekRadialPow
  rw [mul_assoc, ← zpow_add₀ hr]

lemma zpow_mul_nhekRadialPow (n : ℕ) (m k : ℤ) {r : ℝ} (hr : r ≠ 0) :
    r ^ m * nhekRadialPow n k r = nhekRadialPow n (m + k) r := by
  rw [mul_comm, nhekRadialPow_mul_zpow n k m hr, add_comm]

lemma hasDerivAt_nhekRadialPow (n : ℕ) (k : ℤ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (nhekRadialPow n k) (((n : ℝ) + (k : ℝ)) * nhekRadialPow n (k - 1) r) r := by
  unfold nhekRadialPow
  have h1' : HasDerivAt (fun s : ℝ => s ^ n) ((n : ℝ) * r ^ (n - 1)) r :=
    hasDerivAt_pow n r
  have h2 : HasDerivAt (fun s : ℝ => s ^ k) ((k : ℝ) * r ^ (k - 1)) r :=
    hasDerivAt_zpow k r (Or.inl hr)
  convert h1'.fun_mul h2 using 1
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  · have hrn : r ^ (n - 1) * r ^ k = r ^ n * r ^ (k - 1) := by
      rw [← zpow_natCast r (n - 1), ← zpow_natCast r n, ← zpow_add₀ hr, ← zpow_add₀ hr]
      congr 1
      omega
    have hfirst : (n : ℝ) * (r ^ n * r ^ (k - 1)) = (n : ℝ) * r ^ (n - 1) * r ^ k := by
      rw [← hrn]; ring
    calc
      ((n : ℝ) + (k : ℝ)) * (r ^ n * r ^ (k - 1))
        = (n : ℝ) * (r ^ n * r ^ (k - 1)) + (k : ℝ) * (r ^ n * r ^ (k - 1)) := by ring
      _ = (n : ℝ) * r ^ (n - 1) * r ^ k + r ^ n * ((k : ℝ) * r ^ (k - 1)) := by
            rw [hfirst]; ring

lemma differentiableAt_2D_of_contDiffAt {G : ℝ → ℝ → ℝ} {y φ : ℝ}
    (hG : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry G) (y, φ)) :
    DifferentiableAt ℝ (Function.uncurry G) (y, φ) :=
  hG.differentiableAt (by simp)

lemma hasDerivAt_2D_y {G : ℝ → ℝ → ℝ} {y φ : ℝ}
    (hG : DifferentiableAt ℝ (Function.uncurry G) (y, φ)) :
    HasDerivAt (fun s => G s φ) (pderivY G y φ) y := by
  have hp : DifferentiableAt ℝ (fun s : ℝ => (s, φ)) y :=
    (differentiableAt_id : DifferentiableAt ℝ (fun s : ℝ => s) y).prodMk (differentiableAt_const φ)
  have hd : DifferentiableAt ℝ (fun s => (Function.uncurry G) (s, φ)) y := by
    simpa [Function.comp_def] using hG.comp y hp
  exact hd.hasDerivAt

lemma hasDerivAt_2D_phi {G : ℝ → ℝ → ℝ} {y φ : ℝ}
    (hG : DifferentiableAt ℝ (Function.uncurry G) (y, φ)) :
    HasDerivAt (fun s => G y s) (pderivPhi G y φ) φ := by
  have hp : DifferentiableAt ℝ (fun s : ℝ => (y, s)) φ :=
    (differentiableAt_const y).prodMk (differentiableAt_id : DifferentiableAt ℝ (fun s : ℝ => s) φ)
  have hd : DifferentiableAt ℝ (fun s => (Function.uncurry G) (y, s)) φ := by
    simpa [Function.comp_def] using hG.comp φ hp
  exact hd.hasDerivAt

lemma pderiv4_radialMul2D (n : ℕ) (k : ℤ) {G : ℝ → ℝ → ℝ} {x : Vec4}
    (hx1 : x 1 ≠ 0) (hG : DifferentiableAt ℝ (Function.uncurry G) (x 2, x 3)) (μ : Fin 4) :
    pderiv4 μ (fun z : Vec4 => nhekRadialPow n k (z 1) * G (z 2) (z 3)) x =
      if μ = 1 then ((n : ℝ) + (k : ℝ)) * nhekRadialPow n (k - 1) (x 1) * G (x 2) (x 3)
      else if μ = 2 then nhekRadialPow n k (x 1) * pderivY G (x 2) (x 3)
      else if μ = 3 then nhekRadialPow n k (x 1) * pderivPhi G (x 2) (x 3)
      else 0 := by
  have hR_diff : DifferentiableAt ℝ (fun z : Vec4 => nhekRadialPow n k (z 1)) x := by
    simpa [Function.comp_def] using
      (hasDerivAt_nhekRadialPow n k hx1).differentiableAt.comp x (differentiableAt_coord4 1 x)
  have hG_diff : DifferentiableAt ℝ (fun z : Vec4 => G (z 2) (z 3)) x := by
    simpa [Function.comp_def, Function.uncurry] using
      hG.comp x ((differentiableAt_coord4 2 x).prodMk (differentiableAt_coord4 3 x))
  have hprod : DifferentiableAt ℝ (fun z : Vec4 => nhekRadialPow n k (z 1) * G (z 2) (z 3)) x :=
    hR_diff.mul hG_diff
  revert μ
  refine forall_fin4 ?_ ?_ ?_ ?_
  · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    exact pderiv4_eq_zero_of_indep hprod fun t => by simp [basisVec4_apply]
  · simp only [Fin.isValue, ↓reduceIte]
    refine pderiv4_eq_of_hasDerivAt hprod ?_
    have hsh : (fun t : ℝ =>
        nhekRadialPow n k ((x + t • basisVec4 1) 1) *
          G ((x + t • basisVec4 1) 2) ((x + t • basisVec4 1) 3)) =
        fun t : ℝ => nhekRadialPow n k (x 1 + t) * G (x 2) (x 3) := by
      ext t; simp [basisVec4_apply]
    rw [hsh]
    have hd := hasDerivAt_nhekRadialPow n k hx1
    have h0 : x 1 + id (0 : ℝ) = x 1 := by simp
    rw [← h0] at hd
    have hc : HasDerivAt (fun t : ℝ => nhekRadialPow n k (x 1 + t))
        (((n : ℝ) + (k : ℝ)) * nhekRadialPow n (k - 1) (x 1)) 0 := by
      simpa [Function.comp_def] using hd.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (x 1))
    simpa using hc.mul_const (G (x 2) (x 3))
  · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    refine pderiv4_eq_of_hasDerivAt hprod ?_
    have hsh : (fun t : ℝ =>
        nhekRadialPow n k ((x + t • basisVec4 2) 1) *
          G ((x + t • basisVec4 2) 2) ((x + t • basisVec4 2) 3)) =
        fun t : ℝ => nhekRadialPow n k (x 1) * G (x 2 + t) (x 3) := by
      ext t; simp [basisVec4_apply]
    rw [hsh]
    have hd := hasDerivAt_2D_y hG
    have h0 : x 2 + id (0 : ℝ) = x 2 := by simp
    rw [← h0] at hd
    have hc : HasDerivAt (fun t : ℝ => G (x 2 + t) (x 3)) (pderivY G (x 2) (x 3)) 0 := by
      simpa [Function.comp_def] using hd.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (x 2))
    simpa using hc.const_mul (nhekRadialPow n k (x 1))
  · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    refine pderiv4_eq_of_hasDerivAt hprod ?_
    have hsh : (fun t : ℝ =>
        nhekRadialPow n k ((x + t • basisVec4 3) 1) *
          G ((x + t • basisVec4 3) 2) ((x + t • basisVec4 3) 3)) =
        fun t : ℝ => nhekRadialPow n k (x 1) * G (x 2) (x 3 + t) := by
      ext t; simp [basisVec4_apply]
    rw [hsh]
    have hd := hasDerivAt_2D_phi hG
    have h0 : x 3 + id (0 : ℝ) = x 3 := by simp
    rw [← h0] at hd
    have hc : HasDerivAt (fun t : ℝ => G (x 2) (x 3 + t)) (pderivPhi G (x 2) (x 3)) 0 := by
      simpa [Function.comp_def] using hd.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (x 3))
    simpa using hc.const_mul (nhekRadialPow n k (x 1))

/-! ### 2. Non-axisymmetric order-`n` transverse perturbation and 2D radial reduction -/

/-- General non-axisymmetric order-`n` boosted Gaussian-null transverse metric perturbation around
`nhekMetric4 a₀`:
- `H_{00} = r^(n+2) fn(y, φ)`
- `H_{02} = H_{20} = r^(n+1) hyn(y, φ)`, `H_{03} = H_{30} = r^(n+1) hpn(y, φ)`
- `H_{22} = r^n g_{yy}(y) (q11(y, φ) + τ(y, φ)/2)`
- `H_{23} = H_{32} = r^n (2 a₀²) q12(y, φ)`
- `H_{33} = r^n g_{φφ}(y) (-q11(y, φ) + τ(y, φ)/2)`
- `H_{1,·} = H_{·,1} = 0` (Gaussian-null gauge `g_{vr} = Γ₀(y), g_{rr} = g_{rA} = 0` preserved). -/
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

lemma isSymm_nhekTransversePert4 (a₀ : ℝ) (n : ℕ)
    (fn hyn hpn tau q11 q12 : ℝ → ℝ → ℝ) (x : Vec4) :
    (nhekTransversePert4 a₀ n fn hyn hpn tau q11 q12 x).IsSymm := by
  ext i j
  revert i j
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    simp [nhekTransversePert4]

lemma contDiffAt_nhekTransversePert4 (a₀ : ℝ) (n : ℕ)
    {fn hyn hpn tau q11 q12 : ℝ → ℝ → ℝ}
    (hfn : IsSmooth2D fn) (hhyn : IsSmooth2D hyn) (hhpn : IsSmooth2D hpn)
    (htau : IsSmooth2D tau) (hq11 : IsSmooth2D q11) (hq12 : IsSmooth2D q12)
    {x : Vec4} (hx : x ∈ nhekDomain4) (μ ν : Fin 4) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun z => nhekTransversePert4 a₀ n fn hyn hpn tau q11 q12 z μ ν) x := by
  have hr : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec4 => z 1) x := contDiffAt_coord4 1 x
  have hgyy : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec4 => extKerrGyy a₀ (z 2)) x :=
    contDiffAt_nhekMetric4 a₀ hx 2 2
  have hgpp : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec4 => extKerrGpp a₀ (z 2)) x :=
    contDiffAt_nhekMetric4 a₀ hx 3 3
  have cfn : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec4 => fn (z 2) (z 3)) x :=
    (contDiff_lift2DVec4 hfn).contDiffAt
  have chyn : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec4 => hyn (z 2) (z 3)) x :=
    (contDiff_lift2DVec4 hhyn).contDiffAt
  have chpn : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec4 => hpn (z 2) (z 3)) x :=
    (contDiff_lift2DVec4 hhpn).contDiffAt
  have ctau : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec4 => tau (z 2) (z 3)) x :=
    (contDiff_lift2DVec4 htau).contDiffAt
  have cq11 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec4 => q11 (z 2) (z 3)) x :=
    (contDiff_lift2DVec4 hq11).contDiffAt
  have cq12 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec4 => q12 (z 2) (z 3)) x :=
    (contDiff_lift2DVec4 hq12).contDiffAt
  revert μ ν
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
  · simp only [nhekTransversePert4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    first
    | exact contDiffAt_const
    | exact (hr.pow (n + 2)).mul cfn
    | exact (hr.pow (n + 1)).mul chyn
    | exact (hr.pow (n + 1)).mul chpn
    | exact ((hr.pow n).mul hgyy).mul (cq11.add (ctau.div_const 2))
    | exact ((hr.pow n).mul contDiffAt_const).mul cq12
    | exact ((hr.pow n).mul hgpp).mul (cq11.neg.add (ctau.div_const 2))

lemma contDiffOn_nhekTransversePert4 (a₀ : ℝ) (n : ℕ)
    {fn hyn hpn tau q11 q12 : ℝ → ℝ → ℝ}
    (hfn : IsSmooth2D fn) (hhyn : IsSmooth2D hyn) (hhpn : IsSmooth2D hpn)
    (htau : IsSmooth2D tau) (hq11 : IsSmooth2D q11) (hq12 : IsSmooth2D q12)
    (μ ν : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z => nhekTransversePert4 a₀ n fn hyn hpn tau q11 q12 z μ ν) nhekDomain4 :=
  fun _ hx => (contDiffAt_nhekTransversePert4 a₀ n hfn hhyn hhpn htau hq11 hq12 hx μ ν).contDiffWithinAt

lemma contDiffOn_nhekInvMat4 (a₀ : ℝ) (μ ν : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => nhekInvMat4 a₀ z μ ν) nhekDomain4 := by
  intro x hx
  have h1p : 1 + (x 2) ^ 2 ≠ 0 := ne_of_gt (one_add_sq_pos (x 2))
  have h1y : 1 - (x 2) ^ 2 ≠ 0 := ne_of_gt (one_sub_sq_pos_of_mem_nhekDomain4 hx)
  have hr : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec4 => z 1) x := contDiffAt_coord4 1 x
  have hy : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec4 => z 2) x := contDiffAt_coord4 2 x
  have h1p_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec4 => 1 + (z 2) ^ 2) x :=
    contDiffAt_const.add (hy.pow 2)
  have h1y_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec4 => 1 - (z 2) ^ 2) x :=
    contDiffAt_const.sub (hy.pow 2)
  -- Wait: at a₀ > 0, `extKerrGamma0 a₀ (x 2) ≠ 0`, `extKerrGyy a₀ (x 2) ≠ 0`, `extKerrGpp a₀ (x 2) ≠ 0`!
  -- Actually for any `a₀ : ℝ`, if `a₀ = 0` then `1 / 0 = 0` constant! Let's split `by_cases ha₀ : a₀ = 0`.
  by_cases ha₀ : a₀ = 0
  · subst ha₀
    have heq : (fun z : Vec4 => nhekInvMat4 0 z μ ν) = fun _ => 0 := by
      ext z; revert μ ν
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp [nhekInvMat4, extKerrGamma0, extKerrGyy, extKerrGpp]
    rw [heq]
    exact contDiffAt_const.contDiffWithinAt
  · have ha2 : a₀ ^ 2 ≠ 0 := pow_ne_zero 2 ha₀
    have hgam_ne : extKerrGamma0 a₀ (x 2) ≠ 0 := by unfold extKerrGamma0; exact mul_ne_zero ha2 h1p
    have hgyy_ne : extKerrGyy a₀ (x 2) ≠ 0 := by
      unfold extKerrGyy; exact div_ne_zero (mul_ne_zero ha2 h1p) h1y
    have hgpp_ne : extKerrGpp a₀ (x 2) ≠ 0 := by
      unfold extKerrGpp; exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha2) h1y) h1p
    have hgam_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec4 => extKerrGamma0 a₀ (z 2)) x :=
      contDiffAt_nhekMetric4 a₀ hx 0 1
    have hgyy_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec4 => extKerrGyy a₀ (z 2)) x :=
      contDiffAt_nhekMetric4 a₀ hx 2 2
    have hgpp_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec4 => extKerrGpp a₀ (z 2)) x :=
      contDiffAt_nhekMetric4 a₀ hx 3 3
    have hd : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => nhekInvMat4 a₀ z μ ν) x := by
      revert μ ν
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      · simp only [nhekInvMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        first
        | exact contDiffAt_const
        | exact contDiffAt_const.div hgam_cd hgam_ne
        | exact (hr.pow 2).div hgam_cd hgam_ne
        | exact hr.neg.div hgam_cd hgam_ne
        | exact contDiffAt_const.div hgyy_cd hgyy_ne
        | exact contDiffAt_const.div hgpp_cd hgpp_ne
    exact hd.contDiffWithinAt

lemma contDiffOn_palatiniRicci4_nhek {a₀ : ℝ} (ha₀ : 0 < a₀) {H : Sym2Field4}
    (hH : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => H z a b) nhekDomain4)
    (μ ν : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => palatiniRicci4 (nhekMetric4 a₀) H z μ ν) nhekDomain4 := by
  have hg₀ : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => nhekMetric4 a₀ z a b) nhekDomain4 :=
    contDiffOn_nhekMetric4 a₀
  have hkos : ∀ (T : Sym2Field4),
      (∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => T z a b) nhekDomain4) →
      ∀ α β γ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => koszulBracket4 T z α β γ) nhekDomain4 := by
    intro T hT α β γ
    unfold koszulBracket4
    exact ((contDiffOn_pderiv4_top α isOpen_nhekDomain4 (hT β γ)).add
      (contDiffOn_pderiv4_top β isOpen_nhekDomain4 (hT α γ))).sub
      (contDiffOn_pderiv4_top γ isOpen_nhekDomain4 (hT α β))
  have hdG : ∀ α β γ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z => linearizedChristoffel4 (nhekMetric4 a₀) H z α β γ) nhekDomain4 := by
    intro α β γ
    let F : Vec4 → ℝ := fun z =>
      (1 / 2 : ℝ) * ∑ ρ : Fin 4, nhekInvMat4 a₀ z α ρ * koszulBracket4 H z β γ ρ -
      (1 / 2 : ℝ) * ∑ ρ : Fin 4,
        (∑ r : Fin 4, ∑ s : Fin 4, nhekInvMat4 a₀ z α r * H z r s * nhekInvMat4 a₀ z s ρ) *
          koszulBracket4 (nhekMetric4 a₀) z β γ ρ
    have hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F nhekDomain4 := by
      refine (contDiffOn_const.mul (ContDiffOn.sum fun ρ _ =>
        (contDiffOn_nhekInvMat4 a₀ α ρ).mul (hkos H hH β γ ρ))).sub
        (contDiffOn_const.mul (ContDiffOn.sum fun ρ _ => ?_))
      refine (ContDiffOn.sum fun r _ => ContDiffOn.sum fun s _ =>
        ((contDiffOn_nhekInvMat4 a₀ α r).mul (hH r s)).mul (contDiffOn_nhekInvMat4 a₀ s ρ)).mul
        (hkos (nhekMetric4 a₀) hg₀ β γ ρ)
    refine hF_cd.congr fun z hz => ?_
    dsimp only [F, linearizedChristoffel4]
    simp only [inv_nhekMetric4 ha₀ hz]
  have hchr : ∀ α β γ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z => christoffel4 (nhekMetric4 a₀) z α β γ) nhekDomain4 := by
    intro α β γ
    let C : Vec4 → ℝ := fun z =>
      (1 / 2 : ℝ) * ∑ ρ : Fin 4, nhekInvMat4 a₀ z α ρ * koszulBracket4 (nhekMetric4 a₀) z β γ ρ
    have hC_cd : ContDiffOn ℝ (⊤ : ℕ∞) C nhekDomain4 :=
      contDiffOn_const.mul (ContDiffOn.sum fun ρ _ =>
        (contDiffOn_nhekInvMat4 a₀ α ρ).mul (hkos (nhekMetric4 a₀) hg₀ β γ ρ))
    refine hC_cd.congr fun z hz => ?_
    dsimp only [C, christoffel4, koszulBracket4]
    simp only [inv_nhekMetric4 ha₀ hz]
  unfold palatiniRicci4
  refine ContDiffOn.sum fun σ _ => ?_
  refine ((contDiffOn_pderiv4_top σ isOpen_nhekDomain4 (hdG σ ν μ)).sub
    (contDiffOn_pderiv4_top ν isOpen_nhekDomain4 (hdG σ σ μ))).add
    (ContDiffOn.sum fun lam _ => ?_)
  exact ((((hdG σ σ lam).mul (hchr lam ν μ)).add ((hchr σ σ lam).mul (hdG lam ν μ))).sub
    ((hdG σ ν lam).mul (hchr lam σ μ))).sub ((hchr σ ν lam).mul (hdG lam σ μ))

/-- 1D slice (`r = 1`) of `nhekInvMat4 a₀`. -/
def nhekInv1D (a₀ y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let gam0 := extKerrGamma0 a₀ y
  let gyy := extKerrGyy a₀ y
  let gpp := extKerrGpp a₀ y
  !![0,        1 / gam0, 0,       0;
     1 / gam0, 1 / gam0, 0,       -1 / gam0;
     0,        0,        1 / gyy, 0;
     0,        -1 / gam0, 0,      1 / gpp]

lemma nhekInvMat4_eq_zpow_mul_1D (a₀ : ℝ) (x : Vec4) (σ ρ : Fin 4) :
    nhekInvMat4 a₀ x σ ρ =
      (x 1) ^ (-nhekWeight σ - nhekWeight ρ) * nhekInv1D a₀ (x 2) σ ρ := by
  revert σ ρ
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
  · simp only [nhekInvMat4, nhekInv1D, nhekWeight, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    norm_num
    try ring

/-- 1D slice (`r = 1`) of `pderiv4 lam (nhekMetric4 a₀ · μ ν)`. -/
def nhekDG0_1D (a₀ y : ℝ) (lam μ ν : Fin 4) : ℝ :=
  let gam0 := extKerrGamma0 a₀ y
  let gpp := extKerrGpp a₀ y
  let dgam0 := 2 * a₀ ^ 2 * y
  let dgyy := 4 * a₀ ^ 2 * y / (1 - y ^ 2) ^ 2
  let dgpp := -16 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2
  match lam, μ, ν with
  | 1, 0, 0 => 2 * (-gam0 + gpp)
  | 1, 0, 3 | 1, 3, 0 => gpp
  | 2, 0, 0 => -dgam0 + dgpp
  | 2, 0, 1 | 2, 1, 0 => dgam0
  | 2, 0, 3 | 2, 3, 0 => dgpp
  | 2, 2, 2 => dgyy
  | 2, 3, 3 => dgpp
  | _, _, _ => 0

/-- 1D slice (`r = 1`) of `koszulBracket4 (nhekMetric4 a₀) · μ ν ρ`. -/
def nhekKoszulG0_1D (a₀ y : ℝ) (μ ν ρ : Fin 4) : ℝ :=
  nhekDG0_1D a₀ y μ ν ρ + nhekDG0_1D a₀ y ν μ ρ - nhekDG0_1D a₀ y ρ μ ν

lemma koszulBracket4_nhekMetric4_eq_zpow_mul_1D (a₀ : ℝ) {x : Vec4}
    (hx : x ∈ nhekDomain4) (μ ν ρ : Fin 4) :
    koszulBracket4 (nhekMetric4 a₀) x μ ν ρ =
      (x 1) ^ (nhekWeight μ + nhekWeight ν + nhekWeight ρ) * nhekKoszulG0_1D a₀ (x 2) μ ν ρ := by
  have hp : ∀ lam a b : Fin 4,
      pderiv4 lam (fun z => nhekMetric4 a₀ z a b) x =
        (x 1) ^ (nhekWeight lam + nhekWeight a + nhekWeight b) * nhekDG0_1D a₀ (x 2) lam a b := by
    intro lam a b
    rw [pderiv4_nhekMetric4 a₀ hx lam a b]
    revert lam a b
    refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      (simp only [nhekDG0_1D, nhekWeight, Matrix.cons_val_zero, Matrix.cons_val_one,
         Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons];
       norm_num; try ring)
  unfold koszulBracket4 nhekKoszulG0_1D
  rw [hp μ ν ρ, hp ν μ ρ, hp ρ μ ν]
  have h1 : nhekWeight ν + nhekWeight μ + nhekWeight ρ =
      nhekWeight μ + nhekWeight ν + nhekWeight ρ := by ring
  have h2 : nhekWeight ρ + nhekWeight μ + nhekWeight ν =
      nhekWeight μ + nhekWeight ν + nhekWeight ρ := by ring
  rw [h1, h2]
  ring

/-- 1D slice (`r = 1`) of `nhekChristoffel4`. -/
def nhekChristoffel1D (y : ℝ) (σ μ ν : Fin 4) : ℝ :=
  nhekChristoffel4 (mkVec4 0 1 y 0) σ μ ν

lemma nhekChristoffel4_eq_zpow_mul_1D (x : Vec4) (σ μ ν : Fin 4) :
    nhekChristoffel4 x σ μ ν =
      (x 1) ^ (nhekWeight μ + nhekWeight ν - nhekWeight σ) * nhekChristoffel1D (x 2) σ μ ν := by
  revert σ μ ν
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    (simp only [nhekChristoffel1D, nhekChristoffel4, nhekWeight, mkVec4_one, mkVec4_two,
       Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
       Matrix.head_cons, Matrix.tail_cons];
     norm_num; try ring)

/-- 2D slice (`r = 1`) of `nhekTransversePert4`. -/
def nhekPert2D (a₀ : ℝ) (fn hyn hpn tau q11 q12 : ℝ → ℝ → ℝ) (a b : Fin 4) (y φ : ℝ) : ℝ :=
  let gyy := extKerrGyy a₀ y
  let gpp := extKerrGpp a₀ y
  (!![fn y φ,  0, hyn y φ,                         hpn y φ;
      0,       0, 0,                               0;
      hyn y φ, 0, gyy * (q11 y φ + tau y φ / 2),   (2 * a₀ ^ 2) * q12 y φ;
      hpn y φ, 0, (2 * a₀ ^ 2) * q12 y φ,          gpp * (-q11 y φ + tau y φ / 2)] :
    Matrix (Fin 4) (Fin 4) ℝ) a b

lemma nhekTransversePert4_eq_radialMul2D (a₀ : ℝ) (n : ℕ)
    (fn hyn hpn tau q11 q12 : ℝ → ℝ → ℝ) (x : Vec4) (a b : Fin 4) :
    nhekTransversePert4 a₀ n fn hyn hpn tau q11 q12 x a b =
      nhekRadialPow n (nhekWeight a + nhekWeight b) (x 1) *
        nhekPert2D a₀ fn hyn hpn tau q11 q12 a b (x 2) (x 3) := by
  revert a b
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
  · simp only [nhekTransversePert4, nhekPert2D, nhekWeight, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    norm_num [nhekRadialPow_zero, nhekRadialPow_one, nhekRadialPow_two]
    try ring

lemma contDiffAt_nhekPert2D (a₀ : ℝ)
    {fn hyn hpn tau q11 q12 : ℝ → ℝ → ℝ}
    (hfn : IsSmooth2D fn) (hhyn : IsSmooth2D hyn) (hhpn : IsSmooth2D hpn)
    (htau : IsSmooth2D tau) (hq11 : IsSmooth2D q11) (hq12 : IsSmooth2D q12)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ : ℝ) (a b : Fin 4) :
    ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (nhekPert2D a₀ fn hyn hpn tau q11 q12 a b)) (y, φ) := by
  have h1y : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
  have h1p : 1 + y ^ 2 ≠ 0 := by positivity
  have cy : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1) (y, φ) := contDiff_fst.contDiffAt
  have cgyy : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => extKerrGyy a₀ p.1) (y, φ) :=
    (contDiffAt_const.mul (contDiffAt_const.add (cy.pow 2))).div
      (contDiffAt_const.sub (cy.pow 2)) h1y
  have cgpp : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => extKerrGpp a₀ p.1) (y, φ) :=
    (contDiffAt_const.mul (contDiffAt_const.sub (cy.pow 2))).div
      (contDiffAt_const.add (cy.pow 2)) h1p
  revert a b
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
  · change ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ =>
      nhekPert2D a₀ fn hyn hpn tau q11 q12 _ _ p.1 p.2) (y, φ)
    simp only [nhekPert2D, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    first
    | exact contDiffAt_const
    | exact hfn.contDiffAt
    | exact hhyn.contDiffAt
    | exact hhpn.contDiffAt
    | exact cgyy.mul (hq11.contDiffAt.add (htau.contDiffAt.div_const 2))
    | exact contDiffAt_const.mul hq12.contDiffAt
    | exact cgpp.mul (hq11.contDiffAt.neg.add (htau.contDiffAt.div_const 2))

/-- 2D slice (`r = 1`) of `pderiv4 u (nhekTransversePert4 · a b)`. -/
def nhekDPert2D (a₀ : ℝ) (n : ℕ) (fn hyn hpn tau q11 q12 : ℝ → ℝ → ℝ)
    (u a b : Fin 4) (y φ : ℝ) : ℝ :=
  if u = 1 then
    ((n : ℝ) + ((nhekWeight a + nhekWeight b : ℤ) : ℝ)) *
      nhekPert2D a₀ fn hyn hpn tau q11 q12 a b y φ
  else if u = 2 then
    pderivY (nhekPert2D a₀ fn hyn hpn tau q11 q12 a b) y φ
  else if u = 3 then
    pderivPhi (nhekPert2D a₀ fn hyn hpn tau q11 q12 a b) y φ
  else 0

/-- 2D slice (`r = 1`) of `koszulBracket4 (nhekTransversePert4 ...) · μ ν ρ`. -/
def nhekKoszulPert2D (a₀ : ℝ) (n : ℕ) (fn hyn hpn tau q11 q12 : ℝ → ℝ → ℝ)
    (μ ν ρ : Fin 4) (y φ : ℝ) : ℝ :=
  nhekDPert2D a₀ n fn hyn hpn tau q11 q12 μ ν ρ y φ +
  nhekDPert2D a₀ n fn hyn hpn tau q11 q12 ν μ ρ y φ -
  nhekDPert2D a₀ n fn hyn hpn tau q11 q12 ρ μ ν y φ

/-- 2D slice (`r = 1`) of `linearizedChristoffel4 (nhekMetric4 a₀) (nhekTransversePert4 ...)`. -/
def nhekLinChristoffel2D (a₀ : ℝ) (n : ℕ) (fn hyn hpn tau q11 q12 : ℝ → ℝ → ℝ)
    (σ μ ν : Fin 4) (y φ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ ρ : Fin 4,
    nhekInv1D a₀ y σ ρ * nhekKoszulPert2D a₀ n fn hyn hpn tau q11 q12 μ ν ρ y φ -
  (1 / 2 : ℝ) * ∑ ρ : Fin 4,
    (∑ p : Fin 4, ∑ q : Fin 4,
      nhekInv1D a₀ y σ p * nhekPert2D a₀ fn hyn hpn tau q11 q12 p q y φ * nhekInv1D a₀ y q ρ) *
    nhekKoszulG0_1D a₀ y μ ν ρ

lemma linearizedChristoffel4_nhekTransversePert4_eq_2D {a₀ : ℝ} (ha₀ : 0 < a₀) (n : ℕ)
    {fn hyn hpn tau q11 q12 : ℝ → ℝ → ℝ}
    (hfn : IsSmooth2D fn) (hhyn : IsSmooth2D hyn) (hhpn : IsSmooth2D hpn)
    (htau : IsSmooth2D tau) (hq11 : IsSmooth2D q11) (hq12 : IsSmooth2D q12)
    {x : Vec4} (hx : x ∈ nhekDomain4) (hx1 : x 1 ≠ 0) (σ μ ν : Fin 4) :
    linearizedChristoffel4 (nhekMetric4 a₀)
      (nhekTransversePert4 a₀ n fn hyn hpn tau q11 q12) x σ μ ν =
      nhekRadialPow n (nhekWeight μ + nhekWeight ν - nhekWeight σ) (x 1) *
        nhekLinChristoffel2D a₀ n fn hyn hpn tau q11 q12 σ μ ν (x 2) (x 3) := by
  have hy_Ioo : x 2 ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hx
  have hopen_off : IsOpen {z : Vec4 | z ∈ nhekDomain4 ∧ z 1 ≠ 0} :=
    isOpen_nhekDomain4.inter (isOpen_ne_fun (coordCLM4 1).continuous continuous_const)
  have hp_pert : ∀ u a b : Fin 4,
      pderiv4 u (fun z => nhekTransversePert4 a₀ n fn hyn hpn tau q11 q12 z a b) x =
        nhekRadialPow n (nhekWeight u + nhekWeight a + nhekWeight b) (x 1) *
          nhekDPert2D a₀ n fn hyn hpn tau q11 q12 u a b (x 2) (x 3) := by
    intro u a b
    have hev : (fun z => nhekTransversePert4 a₀ n fn hyn hpn tau q11 q12 z a b) =ᶠ[nhds x]
        (fun z => nhekRadialPow n (nhekWeight a + nhekWeight b) (z 1) *
          nhekPert2D a₀ fn hyn hpn tau q11 q12 a b (z 2) (z 3)) := by
      filter_upwards [hopen_off.mem_nhds ⟨hx, hx1⟩] with z _
      exact nhekTransversePert4_eq_radialMul2D a₀ n fn hyn hpn tau q11 q12 z a b
    rw [pderiv4_eq_of_eventuallyEq hev u]
    have hdiff := differentiableAt_2D_of_contDiffAt
      (contDiffAt_nhekPert2D a₀ hfn hhyn hhpn htau hq11 hq12 hy_Ioo (x 3) a b)
    rw [pderiv4_radialMul2D n (nhekWeight a + nhekWeight b) hx1 hdiff u]
    revert u
    refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    · simp only [nhekDPert2D, nhekWeight, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_add]
      try (have hw : (![1, -1, 0, 0] : Fin 4 → ℤ) a + (![1, -1, 0, 0] : Fin 4 → ℤ) b - 1 =
             -1 + (![1, -1, 0, 0] : Fin 4 → ℤ) a + (![1, -1, 0, 0] : Fin 4 → ℤ) b := by ring
           rw [hw])
      try ring
  have hkos_pert : ∀ ρ : Fin 4,
      koszulBracket4 (nhekTransversePert4 a₀ n fn hyn hpn tau q11 q12) x μ ν ρ =
        nhekRadialPow n (nhekWeight μ + nhekWeight ν + nhekWeight ρ) (x 1) *
          nhekKoszulPert2D a₀ n fn hyn hpn tau q11 q12 μ ν ρ (x 2) (x 3) := by
    intro ρ
    unfold koszulBracket4 nhekKoszulPert2D
    rw [hp_pert μ ν ρ, hp_pert ν μ ρ, hp_pert ρ μ ν]
    have h1 : nhekWeight ν + nhekWeight μ + nhekWeight ρ =
        nhekWeight μ + nhekWeight ν + nhekWeight ρ := by ring
    have h2 : nhekWeight ρ + nhekWeight μ + nhekWeight ν =
        nhekWeight μ + nhekWeight ν + nhekWeight ρ := by ring
    rw [h1, h2]
    ring
  unfold linearizedChristoffel4 nhekLinChristoffel2D
  simp only [inv_nhekMetric4 ha₀ hx]
  have hsum1 :
      (∑ ρ : Fin 4,
        nhekInvMat4 a₀ x σ ρ *
          koszulBracket4 (nhekTransversePert4 a₀ n fn hyn hpn tau q11 q12) x μ ν ρ) =
      nhekRadialPow n (nhekWeight μ + nhekWeight ν - nhekWeight σ) (x 1) *
        ∑ ρ : Fin 4,
          nhekInv1D a₀ (x 2) σ ρ *
            nhekKoszulPert2D a₀ n fn hyn hpn tau q11 q12 μ ν ρ (x 2) (x 3) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [nhekInvMat4_eq_zpow_mul_1D a₀ x σ ρ, hkos_pert ρ]
    calc
      ((x 1) ^ (-nhekWeight σ - nhekWeight ρ) * nhekInv1D a₀ (x 2) σ ρ) *
          (nhekRadialPow n (nhekWeight μ + nhekWeight ν + nhekWeight ρ) (x 1) *
            nhekKoszulPert2D a₀ n fn hyn hpn tau q11 q12 μ ν ρ (x 2) (x 3))
        = ((x 1) ^ (-nhekWeight σ - nhekWeight ρ) *
            nhekRadialPow n (nhekWeight μ + nhekWeight ν + nhekWeight ρ) (x 1)) *
          (nhekInv1D a₀ (x 2) σ ρ *
            nhekKoszulPert2D a₀ n fn hyn hpn tau q11 q12 μ ν ρ (x 2) (x 3)) := by ring
      _ = nhekRadialPow n (nhekWeight μ + nhekWeight ν - nhekWeight σ) (x 1) *
          (nhekInv1D a₀ (x 2) σ ρ *
            nhekKoszulPert2D a₀ n fn hyn hpn tau q11 q12 μ ν ρ (x 2) (x 3)) := by
            rw [zpow_mul_nhekRadialPow n _ _ hx1]
            have hw : (-nhekWeight σ - nhekWeight ρ) +
                (nhekWeight μ + nhekWeight ν + nhekWeight ρ) =
                nhekWeight μ + nhekWeight ν - nhekWeight σ := by ring
            rw [hw]
  have hsum2 :
      (∑ ρ : Fin 4,
        (∑ p : Fin 4, ∑ q : Fin 4,
          nhekInvMat4 a₀ x σ p *
            nhekTransversePert4 a₀ n fn hyn hpn tau q11 q12 x p q *
            nhekInvMat4 a₀ x q ρ) *
        koszulBracket4 (nhekMetric4 a₀) x μ ν ρ) =
      nhekRadialPow n (nhekWeight μ + nhekWeight ν - nhekWeight σ) (x 1) *
        ∑ ρ : Fin 4,
          (∑ p : Fin 4, ∑ q : Fin 4,
            nhekInv1D a₀ (x 2) σ p * nhekPert2D a₀ fn hyn hpn tau q11 q12 p q (x 2) (x 3) *
              nhekInv1D a₀ (x 2) q ρ) *
          nhekKoszulG0_1D a₀ (x 2) μ ν ρ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [koszulBracket4_nhekMetric4_eq_zpow_mul_1D a₀ hx μ ν ρ]
    have hinner :
        (∑ p : Fin 4, ∑ q : Fin 4,
          nhekInvMat4 a₀ x σ p *
            nhekTransversePert4 a₀ n fn hyn hpn tau q11 q12 x p q *
            nhekInvMat4 a₀ x q ρ) =
        nhekRadialPow n (-nhekWeight σ - nhekWeight ρ) (x 1) *
          ∑ p : Fin 4, ∑ q : Fin 4,
            nhekInv1D a₀ (x 2) σ p * nhekPert2D a₀ fn hyn hpn tau q11 q12 p q (x 2) (x 3) *
              nhekInv1D a₀ (x 2) q ρ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [nhekInvMat4_eq_zpow_mul_1D a₀ x σ p,
          nhekTransversePert4_eq_radialMul2D a₀ n fn hyn hpn tau q11 q12 x p q,
          nhekInvMat4_eq_zpow_mul_1D a₀ x q ρ]
      calc
        ((x 1) ^ (-nhekWeight σ - nhekWeight p) * nhekInv1D a₀ (x 2) σ p) *
            (nhekRadialPow n (nhekWeight p + nhekWeight q) (x 1) *
              nhekPert2D a₀ fn hyn hpn tau q11 q12 p q (x 2) (x 3)) *
            ((x 1) ^ (-nhekWeight q - nhekWeight ρ) * nhekInv1D a₀ (x 2) q ρ)
          = (((x 1) ^ (-nhekWeight σ - nhekWeight p) *
                nhekRadialPow n (nhekWeight p + nhekWeight q) (x 1)) *
              (x 1) ^ (-nhekWeight q - nhekWeight ρ)) *
            (nhekInv1D a₀ (x 2) σ p * nhekPert2D a₀ fn hyn hpn tau q11 q12 p q (x 2) (x 3) *
              nhekInv1D a₀ (x 2) q ρ) := by ring
        _ = nhekRadialPow n (-nhekWeight σ - nhekWeight ρ) (x 1) *
            (nhekInv1D a₀ (x 2) σ p * nhekPert2D a₀ fn hyn hpn tau q11 q12 p q (x 2) (x 3) *
              nhekInv1D a₀ (x 2) q ρ) := by
              rw [zpow_mul_nhekRadialPow n _ _ hx1, nhekRadialPow_mul_zpow n _ _ hx1]
              have hw : ((-nhekWeight σ - nhekWeight p) + (nhekWeight p + nhekWeight q)) +
                  (-nhekWeight q - nhekWeight ρ) = -nhekWeight σ - nhekWeight ρ := by ring
              rw [hw]
    rw [hinner]
    calc
      (nhekRadialPow n (-nhekWeight σ - nhekWeight ρ) (x 1) *
          ∑ p : Fin 4, ∑ q : Fin 4,
            nhekInv1D a₀ (x 2) σ p * nhekPert2D a₀ fn hyn hpn tau q11 q12 p q (x 2) (x 3) *
              nhekInv1D a₀ (x 2) q ρ) *
        ((x 1) ^ (nhekWeight μ + nhekWeight ν + nhekWeight ρ) * nhekKoszulG0_1D a₀ (x 2) μ ν ρ)
        = (nhekRadialPow n (-nhekWeight σ - nhekWeight ρ) (x 1) *
            (x 1) ^ (nhekWeight μ + nhekWeight ν + nhekWeight ρ)) *
          ((∑ p : Fin 4, ∑ q : Fin 4,
              nhekInv1D a₀ (x 2) σ p * nhekPert2D a₀ fn hyn hpn tau q11 q12 p q (x 2) (x 3) *
                nhekInv1D a₀ (x 2) q ρ) *
            nhekKoszulG0_1D a₀ (x 2) μ ν ρ) := by ring
      _ = nhekRadialPow n (nhekWeight μ + nhekWeight ν - nhekWeight σ) (x 1) *
          ((∑ p : Fin 4, ∑ q : Fin 4,
              nhekInv1D a₀ (x 2) σ p * nhekPert2D a₀ fn hyn hpn tau q11 q12 p q (x 2) (x 3) *
                nhekInv1D a₀ (x 2) q ρ) *
            nhekKoszulG0_1D a₀ (x 2) μ ν ρ) := by
            rw [nhekRadialPow_mul_zpow n _ _ hx1]
            have hw : (-nhekWeight σ - nhekWeight ρ) +
                (nhekWeight μ + nhekWeight ν + nhekWeight ρ) =
                nhekWeight μ + nhekWeight ν - nhekWeight σ := by ring
            rw [hw]
  rw [hsum1, hsum2]
  ring

/-- 2D (`r = 1`) slice of `palatiniRicci4 (nhekMetric4 a₀) H · μ ν` for any homogeneous radial
linearized connection `B σ μ ν (y, φ)`. -/
def nhekPalatini2D (n : ℕ) (B : Fin 4 → Fin 4 → Fin 4 → ℝ → ℝ → ℝ)
    (μ ν : Fin 4) (y φ : ℝ) : ℝ :=
  (((n : ℝ) + ((nhekWeight ν + nhekWeight μ + 1 : ℤ) : ℝ)) * B 1 ν μ y φ +
   pderivY (B 2 ν μ) y φ +
   pderivPhi (B 3 ν μ) y φ) -
  (∑ σ : Fin 4,
    if ν = 1 then ((n : ℝ) + (nhekWeight μ : ℝ)) * B σ σ μ y φ
    else if ν = 2 then pderivY (B σ σ μ) y φ
    else if ν = 3 then pderivPhi (B σ σ μ) y φ
    else 0) +
  ∑ σ : Fin 4, ∑ lam : Fin 4,
    (B σ σ lam y φ * nhekChristoffel1D y lam ν μ +
     nhekChristoffel1D y σ σ lam * B lam ν μ y φ -
     B σ ν lam y φ * nhekChristoffel1D y lam σ μ -
     nhekChristoffel1D y σ ν lam * B lam σ μ y φ)

lemma contDiffAt_nhekLinChristoffel2D {a₀ : ℝ} (ha₀ : 0 < a₀) (n : ℕ)
    {fn hyn hpn tau q11 q12 : ℝ → ℝ → ℝ}
    (hfn : IsSmooth2D fn) (hhyn : IsSmooth2D hyn) (hhpn : IsSmooth2D hpn)
    (htau : IsSmooth2D tau) (hq11 : IsSmooth2D q11) (hq12 : IsSmooth2D q12)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ : ℝ) (σ μ ν : Fin 4) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (Function.uncurry (nhekLinChristoffel2D a₀ n fn hyn hpn tau q11 q12 σ μ ν)) (y, φ) := by
  have hx_ref : mkVec4 0 1 y φ ∈ nhekDomain4 := by
    simp [nhekDomain4, abs_lt, hy.1, hy.2]
  let z2D : ℝ × ℝ → Vec4 := fun p => mkVec4 0 1 p.1 p.2
  have hz2D_cd : ContDiffAt ℝ (⊤ : ℕ∞) z2D (y, φ) := by
    have hEq : z2D = fun p : ℝ × ℝ =>
        (1 : ℝ) • basisVec4 1 + p.1 • basisVec4 2 + p.2 • basisVec4 3 := by
      ext p i; fin_cases i <;> simp [z2D, mkVec4, basisVec4_apply]
    rw [hEq]
    exact (contDiffAt_const.add (contDiff_fst.contDiffAt.smul contDiffAt_const)).add
      (contDiff_snd.contDiffAt.smul contDiffAt_const)
  have hdG_cd : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun z => linearizedChristoffel4 (nhekMetric4 a₀)
        (nhekTransversePert4 a₀ n fn hyn hpn tau q11 q12) z σ μ ν) (z2D (y, φ)) := by
    -- Reuse the open-domain smoothness of `linearizedChristoffel4` on `nhekDomain4`!
    have hH := contDiffOn_nhekTransversePert4 a₀ n hfn hhyn hhpn htau hq11 hq12
    have hg₀ := contDiffOn_nhekMetric4 a₀
    have hkos : ∀ (T : Sym2Field4),
        (∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => T z a b) nhekDomain4) →
        ∀ α β γ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => koszulBracket4 T z α β γ) nhekDomain4 :=
      fun T hT α β γ =>
        ((contDiffOn_pderiv4_top α isOpen_nhekDomain4 (hT β γ)).add
          (contDiffOn_pderiv4_top β isOpen_nhekDomain4 (hT α γ))).sub
          (contDiffOn_pderiv4_top γ isOpen_nhekDomain4 (hT α β))
    let F : Vec4 → ℝ := fun z =>
      (1 / 2 : ℝ) * ∑ ρ : Fin 4, nhekInvMat4 a₀ z σ ρ *
        koszulBracket4 (nhekTransversePert4 a₀ n fn hyn hpn tau q11 q12) z μ ν ρ -
      (1 / 2 : ℝ) * ∑ ρ : Fin 4,
        (∑ r : Fin 4, ∑ s : Fin 4, nhekInvMat4 a₀ z σ r *
          nhekTransversePert4 a₀ n fn hyn hpn tau q11 q12 z r s * nhekInvMat4 a₀ z s ρ) *
        koszulBracket4 (nhekMetric4 a₀) z μ ν ρ
    have hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F nhekDomain4 := by
      refine (contDiffOn_const.mul (ContDiffOn.sum fun ρ _ =>
        (contDiffOn_nhekInvMat4 a₀ σ ρ).mul (hkos _ hH μ ν ρ))).sub
        (contDiffOn_const.mul (ContDiffOn.sum fun ρ _ => ?_))
      refine (ContDiffOn.sum fun r _ => ContDiffOn.sum fun s _ =>
        ((contDiffOn_nhekInvMat4 a₀ σ r).mul (hH r s)).mul (contDiffOn_nhekInvMat4 a₀ s ρ)).mul
        (hkos _ hg₀ μ ν ρ)
    have hcongr : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z => linearizedChristoffel4 (nhekMetric4 a₀)
          (nhekTransversePert4 a₀ n fn hyn hpn tau q11 q12) z σ μ ν) nhekDomain4 := by
      refine hF_cd.congr fun z hz => ?_
      dsimp only [F, linearizedChristoffel4]; simp only [inv_nhekMetric4 ha₀ hz]
    exact hcongr.contDiffAt (isOpen_nhekDomain4.mem_nhds hx_ref)
  have hcomp : ContDiffAt ℝ (⊤ : ℕ∞)
      ((fun z => linearizedChristoffel4 (nhekMetric4 a₀)
        (nhekTransversePert4 a₀ n fn hyn hpn tau q11 q12) z σ μ ν) ∘ z2D) (y, φ) :=
    hdG_cd.comp (y, φ) hz2D_cd
  have hev : ((fun z => linearizedChristoffel4 (nhekMetric4 a₀)
      (nhekTransversePert4 a₀ n fn hyn hpn tau q11 q12) z σ μ ν) ∘ z2D) =ᶠ[nhds (y, φ)]
      Function.uncurry (nhekLinChristoffel2D a₀ n fn hyn hpn tau q11 q12 σ μ ν) := by
    have hopen2 : IsOpen {p : ℝ × ℝ | p.1 ∈ Ioo (-1 : ℝ) 1} :=
      isOpen_Ioo.preimage continuous_fst
    filter_upwards [hopen2.mem_nhds hy] with p hp
    have hz_mem : z2D p ∈ nhekDomain4 := by simp [z2D, nhekDomain4, abs_lt, hp.1, hp.2]
    have hz_ne : (z2D p) 1 ≠ 0 := by simp [z2D]
    change linearizedChristoffel4 (nhekMetric4 a₀)
      (nhekTransversePert4 a₀ n fn hyn hpn tau q11 q12) (z2D p) σ μ ν = _
    rw [linearizedChristoffel4_nhekTransversePert4_eq_2D ha₀ n hfn hhyn hhpn htau hq11 hq12
        hz_mem hz_ne σ μ ν]
    rcases p with ⟨py, pφ⟩
    simp [z2D, nhekRadialPow, Function.uncurry]
  exact hcomp.congr_of_eventuallyEq hev.symm

/-- **Master radial factorization theorem**: On `{x ∈ nhekDomain4 | x 1 ≠ 0}`, every component
`(μ, ν)` of `palatiniRicci4 (nhekMetric4 a₀) (nhekTransversePert4 ...)` factors into
`nhekRadialPow n (nhekWeight μ + nhekWeight ν) (x 1)` times the `r`-independent 2D expression
`nhekPalatini2D n (nhekLinChristoffel2D ...) μ ν (x 2) (x 3)`. -/
theorem palatiniRicci4_nhekTransversePert4_eq_2D {a₀ : ℝ} (ha₀ : 0 < a₀) (n : ℕ)
    {fn hyn hpn tau q11 q12 : ℝ → ℝ → ℝ}
    (hfn : IsSmooth2D fn) (hhyn : IsSmooth2D hyn) (hhpn : IsSmooth2D hpn)
    (htau : IsSmooth2D tau) (hq11 : IsSmooth2D q11) (hq12 : IsSmooth2D q12)
    {x : Vec4} (hx : x ∈ nhekDomain4) (hx1 : x 1 ≠ 0) (μ ν : Fin 4) :
    palatiniRicci4 (nhekMetric4 a₀)
      (nhekTransversePert4 a₀ n fn hyn hpn tau q11 q12) x μ ν =
      nhekRadialPow n (nhekWeight μ + nhekWeight ν) (x 1) *
        nhekPalatini2D n (nhekLinChristoffel2D a₀ n fn hyn hpn tau q11 q12) μ ν (x 2) (x 3) := by
  let B := nhekLinChristoffel2D a₀ n fn hyn hpn tau q11 q12
  let H := nhekTransversePert4 a₀ n fn hyn hpn tau q11 q12
  have hy_Ioo : x 2 ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hx
  have hopen_off : IsOpen {z : Vec4 | z ∈ nhekDomain4 ∧ z 1 ≠ 0} :=
    isOpen_nhekDomain4.inter (isOpen_ne_fun (coordCLM4 1).continuous continuous_const)
  have hd_B : ∀ α β γ : Fin 4,
      DifferentiableAt ℝ (Function.uncurry (B α β γ)) (x 2, x 3) := fun α β γ =>
    differentiableAt_2D_of_contDiffAt
      (contDiffAt_nhekLinChristoffel2D ha₀ n hfn hhyn hhpn htau hq11 hq12 hy_Ioo (x 3) α β γ)
  have hp_dG : ∀ u α β γ : Fin 4,
      pderiv4 u (fun z => linearizedChristoffel4 (nhekMetric4 a₀) H z α β γ) x =
        if u = 1 then
          ((n : ℝ) + ((nhekWeight β + nhekWeight γ - nhekWeight α : ℤ) : ℝ)) *
            nhekRadialPow n (nhekWeight β + nhekWeight γ - nhekWeight α - 1) (x 1) *
            B α β γ (x 2) (x 3)
        else if u = 2 then
          nhekRadialPow n (nhekWeight β + nhekWeight γ - nhekWeight α) (x 1) *
            pderivY (B α β γ) (x 2) (x 3)
        else if u = 3 then
          nhekRadialPow n (nhekWeight β + nhekWeight γ - nhekWeight α) (x 1) *
            pderivPhi (B α β γ) (x 2) (x 3)
        else 0 := by
    intro u α β γ
    have hev : (fun z => linearizedChristoffel4 (nhekMetric4 a₀) H z α β γ) =ᶠ[nhds x]
        (fun z => nhekRadialPow n (nhekWeight β + nhekWeight γ - nhekWeight α) (z 1) *
          B α β γ (z 2) (z 3)) := by
      filter_upwards [hopen_off.mem_nhds ⟨hx, hx1⟩] with z hz
      exact linearizedChristoffel4_nhekTransversePert4_eq_2D ha₀ n hfn hhyn hhpn htau hq11 hq12
        hz.1 hz.2 α β γ
    rw [pderiv4_eq_of_eventuallyEq hev u,
        pderiv4_radialMul2D n (nhekWeight β + nhekWeight γ - nhekWeight α) hx1 (hd_B α β γ) u]
  unfold palatiniRicci4 nhekPalatini2D
  have h1_sum :
      (∑ σ : Fin 4, pderiv4 σ (fun z => linearizedChristoffel4 (nhekMetric4 a₀) H z σ ν μ) x) =
      nhekRadialPow n (nhekWeight μ + nhekWeight ν) (x 1) *
        (((n : ℝ) + ((nhekWeight ν + nhekWeight μ + 1 : ℤ) : ℝ)) * B 1 ν μ (x 2) (x 3) +
         pderivY (B 2 ν μ) (x 2) (x 3) +
         pderivPhi (B 3 ν μ) (x 2) (x 3)) := by
    simp only [Fin.sum_univ_four, hp_dG, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    have hw1' : nhekWeight ν + nhekWeight μ - nhekWeight 1 - 1 = nhekWeight μ + nhekWeight ν := by
      simp [nhekWeight]; ring
    have hw1 : nhekWeight ν + nhekWeight μ - nhekWeight 1 = nhekWeight ν + nhekWeight μ + 1 := by
      simp [nhekWeight]
    have hw2 : nhekWeight ν + nhekWeight μ - nhekWeight 2 = nhekWeight μ + nhekWeight ν := by
      simp [nhekWeight]; ring
    have hw3 : nhekWeight ν + nhekWeight μ - nhekWeight 3 = nhekWeight μ + nhekWeight ν := by
      simp [nhekWeight]; ring
    rw [hw1', hw1, hw2, hw3]
    ring
  have h2_sum :
      (∑ σ : Fin 4, pderiv4 ν (fun z => linearizedChristoffel4 (nhekMetric4 a₀) H z σ σ μ) x) =
      nhekRadialPow n (nhekWeight μ + nhekWeight ν) (x 1) *
        ∑ σ : Fin 4,
          (if ν = 1 then ((n : ℝ) + (nhekWeight μ : ℝ)) * B σ σ μ (x 2) (x 3)
           else if ν = 2 then pderivY (B σ σ μ) (x 2) (x 3)
           else if ν = 3 then pderivPhi (B σ σ μ) (x 2) (x 3)
           else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hp_dG ν σ σ μ]
    have hw0 : nhekWeight σ + nhekWeight μ - nhekWeight σ = nhekWeight μ := by ring
    rw [hw0]
    fin_cases ν <;>
    · simp only [nhekWeight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        add_zero, mul_zero]
      try (have hw : (![1, -1, 0, 0] : Fin 4 → ℤ) μ - 1 =
             (![1, -1, 0, 0] : Fin 4 → ℤ) μ + -1 := by ring
           rw [hw])
      try ring
  have h3_sum :
      (∑ σ : Fin 4, ∑ lam : Fin 4,
        (linearizedChristoffel4 (nhekMetric4 a₀) H x σ σ lam *
           christoffel4 (nhekMetric4 a₀) x lam ν μ +
         christoffel4 (nhekMetric4 a₀) x σ σ lam *
           linearizedChristoffel4 (nhekMetric4 a₀) H x lam ν μ -
         linearizedChristoffel4 (nhekMetric4 a₀) H x σ ν lam *
           christoffel4 (nhekMetric4 a₀) x lam σ μ -
         christoffel4 (nhekMetric4 a₀) x σ ν lam *
           linearizedChristoffel4 (nhekMetric4 a₀) H x lam σ μ)) =
      nhekRadialPow n (nhekWeight μ + nhekWeight ν) (x 1) *
        ∑ σ : Fin 4, ∑ lam : Fin 4,
          (B σ σ lam (x 2) (x 3) * nhekChristoffel1D (x 2) lam ν μ +
           nhekChristoffel1D (x 2) σ σ lam * B lam ν μ (x 2) (x 3) -
           B σ ν lam (x 2) (x 3) * nhekChristoffel1D (x 2) lam σ μ -
           nhekChristoffel1D (x 2) σ ν lam * B lam σ μ (x 2) (x 3)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun lam _ => ?_
    dsimp only [H, B]
    simp only [christoffel4_nhekMetric4 ha₀ hx,
      linearizedChristoffel4_nhekTransversePert4_eq_2D ha₀ n hfn hhyn hhpn htau hq11 hq12 hx hx1,
      nhekChristoffel4_eq_zpow_mul_1D x]
    have hm1 : nhekRadialPow n (nhekWeight σ + nhekWeight lam - nhekWeight σ) (x 1) *
        (x 1) ^ (nhekWeight ν + nhekWeight μ - nhekWeight lam) =
        nhekRadialPow n (nhekWeight μ + nhekWeight ν) (x 1) := by
      rw [nhekRadialPow_mul_zpow n _ _ hx1]
      congr 1; ring
    have hm2 : (x 1) ^ (nhekWeight σ + nhekWeight lam - nhekWeight σ) *
        nhekRadialPow n (nhekWeight ν + nhekWeight μ - nhekWeight lam) (x 1) =
        nhekRadialPow n (nhekWeight μ + nhekWeight ν) (x 1) := by
      rw [zpow_mul_nhekRadialPow n _ _ hx1]
      congr 1; ring
    have hm3 : nhekRadialPow n (nhekWeight ν + nhekWeight lam - nhekWeight σ) (x 1) *
        (x 1) ^ (nhekWeight σ + nhekWeight μ - nhekWeight lam) =
        nhekRadialPow n (nhekWeight μ + nhekWeight ν) (x 1) := by
      rw [nhekRadialPow_mul_zpow n _ _ hx1]
      congr 1; ring
    have hm4 : (x 1) ^ (nhekWeight ν + nhekWeight lam - nhekWeight σ) *
        nhekRadialPow n (nhekWeight σ + nhekWeight μ - nhekWeight lam) (x 1) =
        nhekRadialPow n (nhekWeight μ + nhekWeight ν) (x 1) := by
      rw [zpow_mul_nhekRadialPow n _ _ hx1]
      congr 1; ring
    calc
      (nhekRadialPow n (nhekWeight σ + nhekWeight lam - nhekWeight σ) (x 1) * B σ σ lam (x 2) (x 3)) *
          ((x 1) ^ (nhekWeight ν + nhekWeight μ - nhekWeight lam) * nhekChristoffel1D (x 2) lam ν μ) +
        ((x 1) ^ (nhekWeight σ + nhekWeight lam - nhekWeight σ) * nhekChristoffel1D (x 2) σ σ lam) *
          (nhekRadialPow n (nhekWeight ν + nhekWeight μ - nhekWeight lam) (x 1) * B lam ν μ (x 2) (x 3)) -
        (nhekRadialPow n (nhekWeight ν + nhekWeight lam - nhekWeight σ) (x 1) * B σ ν lam (x 2) (x 3)) *
          ((x 1) ^ (nhekWeight σ + nhekWeight μ - nhekWeight lam) * nhekChristoffel1D (x 2) lam σ μ) -
        ((x 1) ^ (nhekWeight ν + nhekWeight lam - nhekWeight σ) * nhekChristoffel1D (x 2) σ ν lam) *
          (nhekRadialPow n (nhekWeight σ + nhekWeight μ - nhekWeight lam) (x 1) * B lam σ μ (x 2) (x 3))
        = (nhekRadialPow n (nhekWeight σ + nhekWeight lam - nhekWeight σ) (x 1) *
            (x 1) ^ (nhekWeight ν + nhekWeight μ - nhekWeight lam)) *
            (B σ σ lam (x 2) (x 3) * nhekChristoffel1D (x 2) lam ν μ) +
          ((x 1) ^ (nhekWeight σ + nhekWeight lam - nhekWeight σ) *
            nhekRadialPow n (nhekWeight ν + nhekWeight μ - nhekWeight lam) (x 1)) *
            (nhekChristoffel1D (x 2) σ σ lam * B lam ν μ (x 2) (x 3)) -
          (nhekRadialPow n (nhekWeight ν + nhekWeight lam - nhekWeight σ) (x 1) *
            (x 1) ^ (nhekWeight σ + nhekWeight μ - nhekWeight lam)) *
            (B σ ν lam (x 2) (x 3) * nhekChristoffel1D (x 2) lam σ μ) -
          ((x 1) ^ (nhekWeight ν + nhekWeight lam - nhekWeight σ) *
            nhekRadialPow n (nhekWeight σ + nhekWeight μ - nhekWeight lam) (x 1)) *
            (nhekChristoffel1D (x 2) σ ν lam * B lam σ μ (x 2) (x 3)) := by ring
      _ = _ := by rw [hm1, hm2, hm3, hm4]; ring
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h1_sum, h2_sum, h3_sum]
  ring


/-! ### 3. Non-axisymmetric 2D Palatini evaluation and spin-2 transverse reduction -/

lemma nhekChristoffel1D_vec (y : ℝ) (σ μ ν : Fin 4) :
    nhekChristoffel1D y σ μ ν =
      (![![![(y ^ 4 + 6 * y ^ 2 - 3) / (y ^ 2 + 1) ^ 2, 0, y / (y ^ 2 + 1),
             2 * (y ^ 2 - 1) / (y ^ 2 + 1) ^ 2],
           ![0, 0, 0, 0],
           ![y / (y ^ 2 + 1), 0, 0, 0],
           ![2 * (y ^ 2 - 1) / (y ^ 2 + 1) ^ 2, 0, 0, 0]],
         ![![(y ^ 4 + 6 * y ^ 2 - 3) / (y ^ 2 + 1) ^ 2,
             -(y ^ 4 + 4 * y ^ 2 - 1) / (y ^ 2 + 1) ^ 2, 0,
             2 * (y ^ 2 - 1) / (y ^ 2 + 1) ^ 2],
           ![-(y ^ 4 + 4 * y ^ 2 - 1) / (y ^ 2 + 1) ^ 2, 0, y / (y ^ 2 + 1),
             -2 * (y ^ 2 - 1) / (y ^ 2 + 1) ^ 2],
           ![0, y / (y ^ 2 + 1), 0, 0],
           ![2 * (y ^ 2 - 1) / (y ^ 2 + 1) ^ 2, -2 * (y ^ 2 - 1) / (y ^ 2 + 1) ^ 2, 0, 0]],
         ![![-y * (y ^ 2 - 1) * (y ^ 4 + 2 * y ^ 2 + 9) / (y ^ 2 + 1) ^ 3,
             y * (y ^ 2 - 1) / (y ^ 2 + 1), 0, -8 * y * (y ^ 2 - 1) / (y ^ 2 + 1) ^ 3],
           ![y * (y ^ 2 - 1) / (y ^ 2 + 1), 0, 0, 0],
           ![0, 0, -2 * y / ((y ^ 2 - 1) * (y ^ 2 + 1)), 0],
           ![-8 * y * (y ^ 2 - 1) / (y ^ 2 + 1) ^ 3, 0, 0,
             -8 * y * (y ^ 2 - 1) / (y ^ 2 + 1) ^ 3]],
         ![![-(y ^ 4 + 6 * y ^ 2 - 3) / (y ^ 2 + 1) ^ 2, 1 / 2,
             -y * (y ^ 2 - 3) / ((y ^ 2 - 1) * (y ^ 2 + 1)),
             -2 * (y ^ 2 - 1) / (y ^ 2 + 1) ^ 2],
           ![1 / 2, 0, 0, 0],
           ![-y * (y ^ 2 - 3) / ((y ^ 2 - 1) * (y ^ 2 + 1)), 0, 0,
             2 * y / ((y ^ 2 - 1) * (y ^ 2 + 1))],
           ![-2 * (y ^ 2 - 1) / (y ^ 2 + 1) ^ 2, 0, 2 * y / ((y ^ 2 - 1) * (y ^ 2 + 1)),
             0]]] :
        Fin 4 → Fin 4 → Fin 4 → ℝ) σ μ ν := by
  unfold nhekChristoffel1D
  rw [nhekChristoffel4_vec]
  revert σ μ ν
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    simp [mkVec4_one, mkVec4_two]

@[simp] lemma pderivY_zero (y φ : ℝ) : pderivY (fun _ _ : ℝ => (0 : ℝ)) y φ = 0 :=
  deriv_const y 0

@[simp] lemma pderivPhi_zero (y φ : ℝ) : pderivPhi (fun _ _ : ℝ => (0 : ℝ)) y φ = 0 :=
  deriv_const φ 0

lemma nhekDG0_1D_vec (a₀ y : ℝ) (lam μ ν : Fin 4) :
    nhekDG0_1D a₀ y lam μ ν =
      let gam0 := extKerrGamma0 a₀ y
      let gpp := extKerrGpp a₀ y
      let dgam0 := 2 * a₀ ^ 2 * y
      let dgyy := 4 * a₀ ^ 2 * y / (1 - y ^ 2) ^ 2
      let dgpp := -16 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2
      (![![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
         ![![2 * (-gam0 + gpp), 0, 0, gpp], ![0, 0, 0, 0], ![0, 0, 0, 0], ![gpp, 0, 0, 0]],
         ![![-dgam0 + dgpp, dgam0, 0, dgpp], ![dgam0, 0, 0, 0], ![0, 0, dgyy, 0],
           ![dgpp, 0, 0, dgpp]],
         ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]] :
        Fin 4 → Fin 4 → Fin 4 → ℝ) lam μ ν := by
  revert lam μ ν
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    refine forall_fin4 ?_ ?_ ?_ ?_ <;> rfl

lemma hasDerivAt_extKerrGyy_1D (a₀ : ℝ) {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (extKerrGyy a₀) (4 * a₀ ^ 2 * y / (1 - y ^ 2) ^ 2) y := by
  have h1y : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
  unfold extKerrGyy
  have hnum : HasDerivAt (fun s : ℝ => a₀ ^ 2 * (1 + s ^ 2)) (2 * a₀ ^ 2 * y) y := by
    convert (((hasDerivAt_const y (1 : ℝ)).fun_add (hasDerivAt_pow 2 y)).const_mul (a₀ ^ 2)) using 1
    ring
  have hden : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2 * y) y := hasDerivAt_one_sub_sq y
  convert hnum.div hden h1y using 1
  field_simp [h1y]; ring

lemma hasDerivAt_extKerrGpp_1D (a₀ y : ℝ) :
    HasDerivAt (extKerrGpp a₀) (-16 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2) y := by
  have h1p : 1 + y ^ 2 ≠ 0 := by positivity
  unfold extKerrGpp
  have hnum : HasDerivAt (fun s : ℝ => 4 * a₀ ^ 2 * (1 - s ^ 2)) (-8 * a₀ ^ 2 * y) y := by
    convert (hasDerivAt_one_sub_sq y).const_mul (4 * a₀ ^ 2) using 1
    ring
  have hden : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * y) y := by
    convert (hasDerivAt_const y (1 : ℝ)).fun_add (hasDerivAt_pow 2 y) using 1
    ring
  convert hnum.div hden h1p using 1
  field_simp [h1p]; ring

lemma pderivY_nhekPert2D (a₀ : ℝ)
    {fn hyn hpn tau q11 q12 : ℝ → ℝ → ℝ}
    (hhyn : IsSmooth2D hyn) (hhpn : IsSmooth2D hpn)
    (htau : IsSmooth2D tau) (hq11 : IsSmooth2D q11) (hq12 : IsSmooth2D q12)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ : ℝ) (a b : Fin 4) :
    pderivY (nhekPert2D a₀ fn hyn hpn tau q11 q12 a b) y φ =
      let gyy := extKerrGyy a₀ y
      let gpp := extKerrGpp a₀ y
      let dgyy := 4 * a₀ ^ 2 * y / (1 - y ^ 2) ^ 2
      let dgpp := -16 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2
      (!![pderivY fn y φ, 0, pderivY hyn y φ, pderivY hpn y φ;
          0, 0, 0, 0;
          pderivY hyn y φ, 0,
            dgyy * (q11 y φ + tau y φ / 2) + gyy * (pderivY q11 y φ + pderivY tau y φ / 2),
            (2 * a₀ ^ 2) * pderivY q12 y φ;
          pderivY hpn y φ, 0, (2 * a₀ ^ 2) * pderivY q12 y φ,
            dgpp * (-q11 y φ + tau y φ / 2) + gpp * (-pderivY q11 y φ + pderivY tau y φ / 2)] :
        Matrix (Fin 4) (Fin 4) ℝ) a b := by
  have _ := hhyn; have _ := hhpn
  revert a b
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
  · unfold pderivY
    simp only [nhekPert2D, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    try first
    | exact deriv_const y 0
    | (have hd := ((hasDerivAt_extKerrGyy_1D a₀ hy).fun_mul
         ((hasDerivAt_pderivY hq11 y φ).fun_add ((hasDerivAt_pderivY htau y φ).div_const 2)))
       exact hd.deriv)
    | (have hd := ((hasDerivAt_pderivY hq12 y φ).const_mul (2 * a₀ ^ 2))
       exact hd.deriv)
    | (have hd := ((hasDerivAt_extKerrGpp_1D a₀ y).fun_mul
         (((hasDerivAt_pderivY hq11 y φ).fun_neg).fun_add
           ((hasDerivAt_pderivY htau y φ).div_const 2)))
       exact hd.deriv)

lemma pderivPhi_nhekPert2D (a₀ : ℝ)
    {fn hyn hpn tau q11 q12 : ℝ → ℝ → ℝ}
    (htau : IsSmooth2D tau) (hq11 : IsSmooth2D q11) (hq12 : IsSmooth2D q12)
    (y φ : ℝ) (a b : Fin 4) :
    pderivPhi (nhekPert2D a₀ fn hyn hpn tau q11 q12 a b) y φ =
      let gyy := extKerrGyy a₀ y
      let gpp := extKerrGpp a₀ y
      (!![pderivPhi fn y φ, 0, pderivPhi hyn y φ, pderivPhi hpn y φ;
          0, 0, 0, 0;
          pderivPhi hyn y φ, 0, gyy * (pderivPhi q11 y φ + pderivPhi tau y φ / 2),
            (2 * a₀ ^ 2) * pderivPhi q12 y φ;
          pderivPhi hpn y φ, 0, (2 * a₀ ^ 2) * pderivPhi q12 y φ,
            gpp * (-pderivPhi q11 y φ + pderivPhi tau y φ / 2)] :
        Matrix (Fin 4) (Fin 4) ℝ) a b := by
  revert a b
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
  · unfold pderivPhi
    simp only [nhekPert2D, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    try first
    | exact deriv_const φ 0
    | (have hd := (((hasDerivAt_pderivPhi hq11 y φ).fun_add
         ((hasDerivAt_pderivPhi htau y φ).div_const 2)).const_mul (extKerrGyy a₀ y))
       exact hd.deriv)
    | (have hd := ((hasDerivAt_pderivPhi hq12 y φ).const_mul (2 * a₀ ^ 2))
       exact hd.deriv)
    | (have hd := ((((hasDerivAt_pderivPhi hq11 y φ).fun_neg).fun_add
         ((hasDerivAt_pderivPhi htau y φ).div_const 2)).const_mul (extKerrGpp a₀ y))
       exact hd.deriv)

/-- Helper tactic-friendly expansion of `nhekLinChristoffel2D` on `Ioo (-1) 1 × ℝ`. -/
lemma sum_nhekLinChristoffel2D_trace {a₀ : ℝ} (ha₀ : 0 < a₀) (n : ℕ)
    {fn hyn hpn tau q11 q12 : ℝ → ℝ → ℝ}
    (hhyn : IsSmooth2D hyn) (hhpn : IsSmooth2D hpn)
    (htau : IsSmooth2D tau) (hq11 : IsSmooth2D q11) (hq12 : IsSmooth2D q12)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ : ℝ) (μ : Fin 4) :
    (∑ σ : Fin 4, nhekLinChristoffel2D a₀ n fn hyn hpn tau q11 q12 σ σ μ y φ) =
      if μ = 1 then ((n : ℝ) / 2) * tau y φ
      else if μ = 2 then (1 / 2 : ℝ) * pderivY tau y φ
      else if μ = 3 then (1 / 2 : ℝ) * pderivPhi tau y φ
      else 0 := by
  have ha2 : a₀ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt ha₀)
  have h1p' : y ^ 2 + 1 ≠ 0 := by positivity
  have h1y' : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
  revert μ
  refine forall_fin4 ?_ ?_ ?_ ?_ <;>
  · unfold nhekLinChristoffel2D nhekKoszulPert2D nhekDPert2D nhekKoszulG0_1D
    simp only [Fin.sum_univ_four,
      pderivY_nhekPert2D a₀ hhyn hhpn htau hq11 hq12 hy φ,
      pderivPhi_nhekPert2D a₀ htau hq11 hq12 y φ,
      nhekInv1D, nhekPert2D, nhekDG0_1D_vec, nhekWeight,
      extKerrGamma0, extKerrGyy, extKerrGpp,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    generalize hP : y ^ 2 + 1 = P at h1p' ⊢
    have hP' : 1 + y ^ 2 = P := by linarith
    try rw [hP']
    generalize hM : 1 - y ^ 2 = M at h1y' ⊢
    field_simp [ha2, h1p', h1y']
    subst hP hM
    ring

/-- Component `(1, 1)` of `nhekPalatini2D`: `-n (n - 1) / 2 * τ(y, φ)` for every `n : ℕ`. -/
theorem nhekPalatini2D_11 {a₀ : ℝ} (ha₀ : 0 < a₀) (n : ℕ)
    {fn hyn hpn tau q11 q12 : ℝ → ℝ → ℝ}
    (hhyn : IsSmooth2D hyn) (hhpn : IsSmooth2D hpn)
    (htau : IsSmooth2D tau) (hq11 : IsSmooth2D q11) (hq12 : IsSmooth2D q12)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ : ℝ) :
    nhekPalatini2D n (nhekLinChristoffel2D a₀ n fn hyn hpn tau q11 q12) 1 1 y φ =
      -((n : ℝ) * ((n : ℝ) - 1) / 2) * tau y φ := by
  let B := nhekLinChristoffel2D a₀ n fn hyn hpn tau q11 q12
  have hB_11 : ∀ {s : ℝ}, s ∈ Ioo (-1 : ℝ) 1 → ∀ (t : ℝ) (σ : Fin 4), B σ 1 1 s t = 0 := by
    intro s hs t σ
    revert σ
    refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    · dsimp only [B]
      unfold nhekLinChristoffel2D nhekKoszulPert2D nhekDPert2D nhekKoszulG0_1D
      simp only [Fin.sum_univ_four,
        pderivY_nhekPert2D a₀ hhyn hhpn htau hq11 hq12 hs t,
        pderivPhi_nhekPert2D a₀ htau hq11 hq12 s t,
        nhekInv1D, nhekPert2D, nhekDG0_1D_vec, nhekWeight,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
  have hB_01 : ∀ lam : Fin 4, B 0 1 lam y φ = 0 ∧ B 0 lam 1 y φ = 0 := by
    intro lam
    revert lam
    refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    · constructor <;>
      · dsimp only [B]
        unfold nhekLinChristoffel2D nhekKoszulPert2D nhekDPert2D nhekKoszulG0_1D
        simp only [Fin.sum_univ_four,
          pderivY_nhekPert2D a₀ hhyn hhpn htau hq11 hq12 hy φ,
          pderivPhi_nhekPert2D a₀ htau hq11 hq12 y φ,
          nhekInv1D, nhekPert2D, nhekDG0_1D_vec, nhekWeight,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
  have hpy0 : pderivY (B 2 1 1) y φ = 0 := by
    unfold pderivY
    have hev : (fun s => B 2 1 1 s φ) =ᶠ[nhds y] (fun _ => (0 : ℝ)) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with s hs
      exact hB_11 hs φ 2
    rw [hev.deriv_eq, deriv_const]
  have hpp0 : pderivPhi (B 3 1 1) y φ = 0 := by
    unfold pderivPhi
    have heq : (fun t => B 3 1 1 y t) = fun _ => (0 : ℝ) := funext fun t => hB_11 hy t 3
    rw [heq, deriv_const]
  have htr : (∑ σ : Fin 4, ((n : ℝ) + (nhekWeight 1 : ℝ)) * B σ σ 1 y φ) =
      ((n : ℝ) - 1) * (((n : ℝ) / 2) * tau y φ) := by
    rw [← Finset.mul_sum]
    dsimp only [B]
    rw [sum_nhekLinChristoffel2D_trace ha₀ n (fn := fn) hhyn hhpn htau hq11 hq12 hy φ 1]
    simp only [nhekWeight, Matrix.cons_val_one, Matrix.cons_val_zero,
      Fin.isValue, ↓reduceIte, Int.cast_neg, Int.cast_one]
    ring
  unfold nhekPalatini2D
  change (((n : ℝ) + ((nhekWeight 1 + nhekWeight 1 + 1 : ℤ) : ℝ)) * B 1 1 1 y φ +
      pderivY (B 2 1 1) y φ + pderivPhi (B 3 1 1) y φ) -
    (∑ σ : Fin 4, ((n : ℝ) + (nhekWeight 1 : ℝ)) * B σ σ 1 y φ) +
    ∑ σ : Fin 4, ∑ lam : Fin 4,
      (B σ σ lam y φ * nhekChristoffel1D y lam 1 1 +
       nhekChristoffel1D y σ σ lam * B lam 1 1 y φ -
       B σ 1 lam y φ * nhekChristoffel1D y lam σ 1 -
       nhekChristoffel1D y σ 1 lam * B lam σ 1 y φ) = _
  rw [hB_11 hy φ 1, hpy0, hpp0, htr]
  have hquad0 :
      (∑ σ : Fin 4, ∑ lam : Fin 4,
        (B σ σ lam y φ * nhekChristoffel1D y lam 1 1 +
         nhekChristoffel1D y σ σ lam * B lam 1 1 y φ -
         B σ 1 lam y φ * nhekChristoffel1D y lam σ 1 -
         nhekChristoffel1D y σ 1 lam * B lam σ 1 y φ)) = 0 := by
    simp only [Fin.sum_univ_four, hB_11 hy φ, (hB_01 _).1, (hB_01 _).2,
      nhekChristoffel1D_vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul]
    ring
  rw [hquad0]
  ring

/-- Pure-`fn` component `(0, 1)` of `nhekPalatini2D` (`hyn = hpn = tau = q11 = q12 = 0`):
`((n + 1)(n + 2) / (2 a₀² (y² + 1))) fn(y, φ)`. -/
theorem nhekPalatini2D_pureFn_01 {a₀ : ℝ} (ha₀ : 0 < a₀) (n : ℕ)
    {fn : ℝ → ℝ → ℝ} (hfn : IsSmooth2D fn)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ : ℝ) :
    nhekPalatini2D n
      (nhekLinChristoffel2D a₀ n fn (fun _ _ => 0) (fun _ _ => 0)
        (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)) 0 1 y φ =
      ((n : ℝ) + 1) * ((n : ℝ) + 2) * fn y φ / (2 * a₀ ^ 2 * (y ^ 2 + 1)) := by
  have _ := hfn
  have ha2 : a₀ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt ha₀)
  have h1p' : y ^ 2 + 1 ≠ 0 := by positivity
  have h1y' : y ^ 2 - 1 ≠ 0 := by nlinarith [hy.1, hy.2]
  have hz2D : IsSmooth2D (fun _ _ : ℝ => (0 : ℝ)) := contDiff_const
  let B := nhekLinChristoffel2D a₀ n fn (fun _ _ => 0) (fun _ _ => 0)
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
  have hB2_10 : ∀ {s : ℝ}, s ∈ Ioo (-1 : ℝ) 1 → ∀ t : ℝ, B 2 1 0 s t = 0 := by
    intro s hs t
    dsimp only [B]
    unfold nhekLinChristoffel2D nhekKoszulPert2D nhekDPert2D nhekKoszulG0_1D
    simp only [Fin.sum_univ_four,
      pderivY_nhekPert2D a₀ hz2D hz2D hz2D hz2D hz2D hs t,
      pderivPhi_nhekPert2D a₀ hz2D hz2D hz2D s t,
      nhekInv1D, nhekPert2D, nhekDG0_1D_vec, nhekWeight,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    ring
  have hB3_10 : ∀ t : ℝ, B 3 1 0 y t = 0 := by
    intro t
    dsimp only [B]
    unfold nhekLinChristoffel2D nhekKoszulPert2D nhekDPert2D nhekKoszulG0_1D
    simp only [Fin.sum_univ_four,
      pderivY_nhekPert2D a₀ hz2D hz2D hz2D hz2D hz2D hy t,
      pderivPhi_nhekPert2D a₀ hz2D hz2D hz2D y t,
      nhekInv1D, nhekPert2D, nhekDG0_1D_vec, nhekWeight,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    ring
  have hpy0 : pderivY (B 2 1 0) y φ = 0 := by
    unfold pderivY
    have hev : (fun s => B 2 1 0 s φ) =ᶠ[nhds y] (fun _ => (0 : ℝ)) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with s hs
      exact hB2_10 hs φ
    rw [hev.deriv_eq, deriv_const]
  have hpp0 : pderivPhi (B 3 1 0) y φ = 0 := by
    unfold pderivPhi
    rw [funext hB3_10, deriv_const]
  have htr : (∑ σ : Fin 4, ((n : ℝ) + (nhekWeight 0 : ℝ)) * B σ σ 0 y φ) = 0 := by
    rw [← Finset.mul_sum]
    dsimp only [B]
    rw [sum_nhekLinChristoffel2D_trace ha₀ n (fn := fn) hz2D hz2D hz2D hz2D hz2D hy φ 0]
    simp
  unfold nhekPalatini2D
  change (((n : ℝ) + ((nhekWeight 1 + nhekWeight 0 + 1 : ℤ) : ℝ)) * B 1 1 0 y φ +
      pderivY (B 2 1 0) y φ + pderivPhi (B 3 1 0) y φ) -
    (∑ σ : Fin 4, ((n : ℝ) + (nhekWeight 0 : ℝ)) * B σ σ 0 y φ) +
    ∑ σ : Fin 4, ∑ lam : Fin 4,
      (B σ σ lam y φ * nhekChristoffel1D y lam 1 0 +
       nhekChristoffel1D y σ σ lam * B lam 1 0 y φ -
       B σ 1 lam y φ * nhekChristoffel1D y lam σ 0 -
       nhekChristoffel1D y σ 1 lam * B lam σ 0 y φ) = _
  rw [hpy0, hpp0, htr]
  dsimp only [B]
  unfold nhekLinChristoffel2D nhekKoszulPert2D nhekDPert2D nhekKoszulG0_1D
  simp only [Fin.sum_univ_four,
    pderivY_nhekPert2D a₀ hz2D hz2D hz2D hz2D hz2D hy φ,
    pderivPhi_nhekPert2D a₀ hz2D hz2D hz2D y φ,
    pderivY_zero, pderivPhi_zero,
    nhekInv1D, nhekPert2D, nhekDG0_1D_vec, nhekChristoffel1D_vec, nhekWeight,
    extKerrGamma0, extKerrGyy, extKerrGpp,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
  generalize hP : y ^ 2 + 1 = P at h1p' ⊢
  have hP' : 1 + y ^ 2 = P := by linarith
  try rw [hP']
  generalize hM : y ^ 2 - 1 = M at h1y' ⊢
  have hM' : 1 - y ^ 2 = -M := by linarith
  try rw [hM']
  field_simp [ha2, h1p', h1y']
  subst hP hM
  ring

/-- When `τ = 0`, the contracted linearized connection trace term in `nhekPalatini2D` vanishes for
every `(μ, ν)` on `(-1, 1) × ℝ`. -/
lemma sum_traceTerm_nhekLinChristoffel2D_tf_zero {a₀ : ℝ} (ha₀ : 0 < a₀) (n : ℕ)
    {fn hyn hpn q11 q12 : ℝ → ℝ → ℝ}
    (hfn : IsSmooth2D fn) (hhyn : IsSmooth2D hyn) (hhpn : IsSmooth2D hpn)
    (hq11 : IsSmooth2D q11) (hq12 : IsSmooth2D q12)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ : ℝ) (μ ν : Fin 4) :
    (∑ σ : Fin 4,
      if ν = 1 then ((n : ℝ) + (nhekWeight μ : ℝ)) *
        nhekLinChristoffel2D a₀ n fn hyn hpn (fun _ _ => 0) q11 q12 σ σ μ y φ
      else if ν = 2 then
        pderivY (nhekLinChristoffel2D a₀ n fn hyn hpn (fun _ _ => 0) q11 q12 σ σ μ) y φ
      else if ν = 3 then
        pderivPhi (nhekLinChristoffel2D a₀ n fn hyn hpn (fun _ _ => 0) q11 q12 σ σ μ) y φ
      else 0) = 0 := by
  have hz0 : IsSmooth2D (fun _ _ : ℝ => (0 : ℝ)) := contDiff_const
  let B := nhekLinChristoffel2D a₀ n fn hyn hpn (fun _ _ => 0) q11 q12
  have htr0 : ∀ {s : ℝ}, s ∈ Ioo (-1 : ℝ) 1 → ∀ t : ℝ, (∑ σ : Fin 4, B σ σ μ s t) = 0 := by
    intro s hs t
    have h := sum_nhekLinChristoffel2D_trace ha₀ n (fn := fn) hhyn hhpn hz0 hq11 hq12 hs t μ
    dsimp only [B]
    rw [h]
    split_ifs <;> simp
  fin_cases ν
  · simp
  · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte]
    change (∑ σ : Fin 4, ((n : ℝ) + (nhekWeight μ : ℝ)) * B σ σ μ y φ) = 0
    rw [← Finset.mul_sum, htr0 hy φ, mul_zero]
  · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    change (∑ σ : Fin 4, pderivY (B σ σ μ) y φ) = 0
    have hd : ∀ σ : Fin 4, HasDerivAt (fun s => B σ σ μ s φ) (pderivY (B σ σ μ) y φ) y :=
      fun σ => hasDerivAt_2D_y (differentiableAt_2D_of_contDiffAt
        (contDiffAt_nhekLinChristoffel2D ha₀ n hfn hhyn hhpn hz0 hq11 hq12 hy φ σ σ μ))
    have hsum_d : HasDerivAt (fun s => ∑ σ : Fin 4, B σ σ μ s φ)
        (∑ σ : Fin 4, pderivY (B σ σ μ) y φ) y :=
      HasDerivAt.fun_sum fun σ _ => hd σ
    have hev : (fun s => ∑ σ : Fin 4, B σ σ μ s φ) =ᶠ[nhds y] (fun _ => (0 : ℝ)) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with s hs
      exact htr0 hs φ
    rw [← hsum_d.deriv, hev.deriv_eq, deriv_const]
  · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    change (∑ σ : Fin 4, pderivPhi (B σ σ μ) y φ) = 0
    have hd : ∀ σ : Fin 4, HasDerivAt (fun t => B σ σ μ y t) (pderivPhi (B σ σ μ) y φ) φ :=
      fun σ => hasDerivAt_2D_phi (differentiableAt_2D_of_contDiffAt
        (contDiffAt_nhekLinChristoffel2D ha₀ n hfn hhyn hhpn hz0 hq11 hq12 hy φ σ σ μ))
    have hsum_d : HasDerivAt (fun t => ∑ σ : Fin 4, B σ σ μ y t)
        (∑ σ : Fin 4, pderivPhi (B σ σ μ) y φ) φ :=
      HasDerivAt.fun_sum fun σ _ => hd σ
    have heq : (fun t => ∑ σ : Fin 4, B σ σ μ y t) = fun _ => (0 : ℝ) :=
      funext fun t => htr0 hy t
    rw [← hsum_d.deriv, heq, deriv_const]

/-- Trace-free (`τ = 0`) component `(1, 2)` of `nhekPalatini2D`. -/
theorem nhekPalatini2D_tf_12 {a₀ : ℝ} (ha₀ : 0 < a₀) (n : ℕ)
    {fn hyn hpn q11 q12 : ℝ → ℝ → ℝ}
    (hfn : IsSmooth2D fn) (hhyn : IsSmooth2D hyn) (hhpn : IsSmooth2D hpn)
    (hq11 : IsSmooth2D q11) (hq12 : IsSmooth2D q12)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ : ℝ) :
    nhekPalatini2D n
      (nhekLinChristoffel2D a₀ n fn hyn hpn (fun _ _ => 0) q11 q12) 1 2 y φ =
      (n : ℝ) * (-4 * a₀ ^ 2 * (n : ℝ) * (y ^ 2 - 1) * q12 y φ +
          2 * a₀ ^ 2 * (y ^ 4 - 1) * pderivY q11 y φ -
          a₀ ^ 2 * (y ^ 2 + 1) ^ 2 * pderivPhi q12 y φ +
          8 * a₀ ^ 2 * y * q11 y φ +
          2 * ((n : ℝ) + 1) * (y ^ 2 - 1) * hyn y φ) /
        (4 * a₀ ^ 2 * (y ^ 2 - 1) * (y ^ 2 + 1)) := by
  have ha2 : a₀ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt ha₀)
  have h1p' : y ^ 2 + 1 ≠ 0 := by positivity
  have h1y' : y ^ 2 - 1 ≠ 0 := by nlinarith [hy.1, hy.2]
  have hz0 : IsSmooth2D (fun _ _ : ℝ => (0 : ℝ)) := contDiff_const
  let B := nhekLinChristoffel2D a₀ n fn hyn hpn (fun _ _ => 0) q11 q12
  have hB2_21 : ∀ {s : ℝ}, s ∈ Ioo (-1 : ℝ) 1 → ∀ t : ℝ,
      B 2 2 1 s t = (n : ℝ) * q11 s t / 2 := by
    intro s hs t
    have hs1p : s ^ 2 + 1 ≠ 0 := by positivity
    have hs1y : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
    dsimp only [B]
    unfold nhekLinChristoffel2D nhekKoszulPert2D nhekDPert2D nhekKoszulG0_1D
    simp only [Fin.sum_univ_four,
      pderivY_nhekPert2D a₀ hhyn hhpn hz0 hq11 hq12 hs t,
      pderivPhi_nhekPert2D a₀ hz0 hq11 hq12 s t,
      pderivY_zero, pderivPhi_zero,
      nhekInv1D, nhekPert2D, nhekDG0_1D_vec, nhekWeight,
      extKerrGamma0, extKerrGyy, extKerrGpp,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    generalize hP : s ^ 2 + 1 = P at hs1p ⊢
    have hP' : 1 + s ^ 2 = P := by linarith
    try rw [hP']
    generalize hM : 1 - s ^ 2 = M at hs1y ⊢
    field_simp [ha2, hs1p, hs1y]
    subst hP hM
    ring
  have hB3_21 : ∀ t : ℝ,
      B 3 2 1 y t = -(n : ℝ) * (y ^ 2 + 1) * q12 y t / (4 * (y ^ 2 - 1)) := by
    intro t
    dsimp only [B]
    unfold nhekLinChristoffel2D nhekKoszulPert2D nhekDPert2D nhekKoszulG0_1D
    simp only [Fin.sum_univ_four,
      pderivY_nhekPert2D a₀ hhyn hhpn hz0 hq11 hq12 hy t,
      pderivPhi_nhekPert2D a₀ hz0 hq11 hq12 y t,
      pderivY_zero, pderivPhi_zero,
      nhekInv1D, nhekPert2D, nhekDG0_1D_vec, nhekWeight,
      extKerrGamma0, extKerrGyy, extKerrGpp,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    generalize hP : y ^ 2 + 1 = P at h1p' ⊢
    have hP' : 1 + y ^ 2 = P := by linarith
    try rw [hP']
    generalize hM : y ^ 2 - 1 = M at h1y' ⊢
    have hM' : 1 - y ^ 2 = -M := by linarith
    try rw [hM']
    field_simp [ha2, h1p', h1y']
    subst hP hM
    ring
  have hpy : pderivY (B 2 2 1) y φ = (n : ℝ) * pderivY q11 y φ / 2 := by
    change deriv (fun s => B 2 2 1 s φ) y = _
    have hev : (fun s => B 2 2 1 s φ) =ᶠ[nhds y] (fun s => ((n : ℝ) / 2) * q11 s φ) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with s hs
      rw [hB2_21 hs φ]; ring
    rw [hev.deriv_eq, (((hasDerivAt_pderivY hq11 y φ).const_mul ((n : ℝ) / 2)).deriv)]
    ring
  have hpp : pderivPhi (B 3 2 1) y φ =
      -(n : ℝ) * (y ^ 2 + 1) * pderivPhi q12 y φ / (4 * (y ^ 2 - 1)) := by
    change deriv (fun t => B 3 2 1 y t) φ = _
    have heq : (fun t => B 3 2 1 y t) =
        fun t => (-(n : ℝ) * (y ^ 2 + 1) / (4 * (y ^ 2 - 1))) * q12 y t := by
      ext t; rw [hB3_21 t]; ring
    rw [heq, (((hasDerivAt_pderivPhi hq12 y φ).const_mul _).deriv)]
    ring
  have htr := sum_traceTerm_nhekLinChristoffel2D_tf_zero ha₀ n hfn hhyn hhpn hq11 hq12 hy φ 1 2
  unfold nhekPalatini2D
  change (((n : ℝ) + ((nhekWeight 2 + nhekWeight 1 + 1 : ℤ) : ℝ)) * B 1 2 1 y φ +
      pderivY (B 2 2 1) y φ + pderivPhi (B 3 2 1) y φ) - _ + _ = _
  rw [htr, sub_zero, hpy, hpp]
  dsimp only [B]
  unfold nhekLinChristoffel2D nhekKoszulPert2D nhekDPert2D nhekKoszulG0_1D
  simp only [Fin.sum_univ_four,
    pderivY_nhekPert2D a₀ hhyn hhpn hz0 hq11 hq12 hy φ,
    pderivPhi_nhekPert2D a₀ hz0 hq11 hq12 y φ,
    pderivY_zero, pderivPhi_zero,
    nhekInv1D, nhekPert2D, nhekDG0_1D_vec, nhekChristoffel1D_vec, nhekWeight,
    extKerrGamma0, extKerrGyy, extKerrGpp,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
  generalize hP : y ^ 2 + 1 = P at h1p' ⊢
  have hP' : 1 + y ^ 2 = P := by linarith
  try rw [hP']
  generalize hM : y ^ 2 - 1 = M at h1y' ⊢
  have hM' : 1 - y ^ 2 = -M := by linarith
  try rw [hM']
  field_simp [ha2, h1p', h1y']
  subst hP hM
  ring

/-- Trace-free (`τ = 0`) component `(1, 3)` of `nhekPalatini2D`. -/
theorem nhekPalatini2D_tf_13 {a₀ : ℝ} (ha₀ : 0 < a₀) (n : ℕ)
    {fn hyn hpn q11 q12 : ℝ → ℝ → ℝ}
    (hfn : IsSmooth2D fn) (hhyn : IsSmooth2D hyn) (hhpn : IsSmooth2D hpn)
    (hq11 : IsSmooth2D q11) (hq12 : IsSmooth2D q12)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ : ℝ) :
    nhekPalatini2D n
      (nhekLinChristoffel2D a₀ n fn hyn hpn (fun _ _ => 0) q11 q12) 1 3 y φ =
      (n : ℝ) * (-4 * a₀ ^ 2 * (n : ℝ) * (y ^ 2 - 1) * q11 y φ -
          a₀ ^ 2 * (y ^ 2 + 1) ^ 2 * pderivPhi q11 y φ -
          2 * a₀ ^ 2 * (y ^ 4 - 1) * pderivY q12 y φ -
          8 * a₀ ^ 2 * y * q12 y φ +
          ((n : ℝ) + 1) * (y ^ 2 + 1) * hpn y φ) /
        (2 * a₀ ^ 2 * (y ^ 2 + 1) ^ 2) := by
  have ha2 : a₀ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt ha₀)
  have h1p' : y ^ 2 + 1 ≠ 0 := by positivity
  have h1y' : y ^ 2 - 1 ≠ 0 := by nlinarith [hy.1, hy.2]
  have hz0 : IsSmooth2D (fun _ _ : ℝ => (0 : ℝ)) := contDiff_const
  let B := nhekLinChristoffel2D a₀ n fn hyn hpn (fun _ _ => 0) q11 q12
  have hB2_31 : ∀ {s : ℝ}, s ∈ Ioo (-1 : ℝ) 1 → ∀ t : ℝ,
      B 2 3 1 s t = (-(n : ℝ) * (s ^ 2 - 1) / (s ^ 2 + 1)) * q12 s t := by
    intro s hs t
    have hs1p : s ^ 2 + 1 ≠ 0 := by positivity
    have hs1y : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
    dsimp only [B]
    unfold nhekLinChristoffel2D nhekKoszulPert2D nhekDPert2D nhekKoszulG0_1D
    simp only [Fin.sum_univ_four,
      pderivY_nhekPert2D a₀ hhyn hhpn hz0 hq11 hq12 hs t,
      pderivPhi_nhekPert2D a₀ hz0 hq11 hq12 s t,
      pderivY_zero, pderivPhi_zero,
      nhekInv1D, nhekPert2D, nhekDG0_1D_vec, nhekWeight,
      extKerrGamma0, extKerrGyy, extKerrGpp,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    generalize hP : s ^ 2 + 1 = P at hs1p ⊢
    have hP' : 1 + s ^ 2 = P := by linarith
    try rw [hP']
    generalize hM : 1 - s ^ 2 = M at hs1y ⊢
    field_simp [ha2, hs1p, hs1y]
    subst hP hM
    ring
  have hB3_31 : ∀ t : ℝ, B 3 3 1 y t = -(n : ℝ) * q11 y t / 2 := by
    intro t
    dsimp only [B]
    unfold nhekLinChristoffel2D nhekKoszulPert2D nhekDPert2D nhekKoszulG0_1D
    simp only [Fin.sum_univ_four,
      pderivY_nhekPert2D a₀ hhyn hhpn hz0 hq11 hq12 hy t,
      pderivPhi_nhekPert2D a₀ hz0 hq11 hq12 y t,
      pderivY_zero, pderivPhi_zero,
      nhekInv1D, nhekPert2D, nhekDG0_1D_vec, nhekWeight,
      extKerrGamma0, extKerrGyy, extKerrGpp,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    generalize hP : y ^ 2 + 1 = P at h1p' ⊢
    have hP' : 1 + y ^ 2 = P := by linarith
    try rw [hP']
    generalize hM : y ^ 2 - 1 = M at h1y' ⊢
    have hM' : 1 - y ^ 2 = -M := by linarith
    try rw [hM']
    field_simp [ha2, h1p', h1y']
    subst hP hM
    ring
  have hpy : pderivY (B 2 3 1) y φ =
      (-4 * (n : ℝ) * y / (y ^ 2 + 1) ^ 2) * q12 y φ +
        (-(n : ℝ) * (y ^ 2 - 1) / (y ^ 2 + 1)) * pderivY q12 y φ := by
    change deriv (fun s => B 2 3 1 s φ) y = _
    have hev : (fun s => B 2 3 1 s φ) =ᶠ[nhds y]
        (fun s => (-(n : ℝ) * (s ^ 2 - 1) / (s ^ 2 + 1)) * q12 s φ) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with s hs
      exact hB2_31 hs φ
    have hrat : HasDerivAt (fun s : ℝ => -(n : ℝ) * (s ^ 2 - 1) / (s ^ 2 + 1))
        (-4 * (n : ℝ) * y / (y ^ 2 + 1) ^ 2) y := by
      have hn1 : HasDerivAt (fun s : ℝ => -(n : ℝ) * (s ^ 2 - 1)) (-(n : ℝ) * (2 * y)) y := by
        convert (((hasDerivAt_pow 2 y).sub_const (1 : ℝ)).const_mul (-(n : ℝ))) using 1; ring
      have hd1 : HasDerivAt (fun s : ℝ => s ^ 2 + 1) (2 * y) y := by
        convert ((hasDerivAt_pow 2 y).add_const (1 : ℝ)) using 1; ring
      convert hn1.div hd1 h1p' using 1
      field_simp [h1p']; ring
    rw [hev.deriv_eq, (hrat.fun_mul (hasDerivAt_pderivY hq12 y φ)).deriv]
  have hpp : pderivPhi (B 3 3 1) y φ = -(n : ℝ) * pderivPhi q11 y φ / 2 := by
    change deriv (fun t => B 3 3 1 y t) φ = _
    have heq : (fun t => B 3 3 1 y t) = fun t => (-(n : ℝ) / 2) * q11 y t := by
      ext t; rw [hB3_31 t]; ring
    rw [heq, (((hasDerivAt_pderivPhi hq11 y φ).const_mul _).deriv)]
    ring
  have htr := sum_traceTerm_nhekLinChristoffel2D_tf_zero ha₀ n hfn hhyn hhpn hq11 hq12 hy φ 1 3
  unfold nhekPalatini2D
  rw [htr, sub_zero, hpy, hpp]
  unfold nhekLinChristoffel2D nhekKoszulPert2D nhekDPert2D nhekKoszulG0_1D
  simp only [Fin.sum_univ_four,
    pderivY_nhekPert2D a₀ hhyn hhpn hz0 hq11 hq12 hy φ,
    pderivPhi_nhekPert2D a₀ hz0 hq11 hq12 y φ,
    pderivY_zero, pderivPhi_zero,
    nhekInv1D, nhekPert2D, nhekDG0_1D_vec, nhekChristoffel1D_vec, nhekWeight,
    extKerrGamma0, extKerrGyy, extKerrGpp,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
  generalize hP : y ^ 2 + 1 = P at h1p' ⊢
  have hP' : 1 + y ^ 2 = P := by linarith
  try rw [hP']
  generalize hM : y ^ 2 - 1 = M at h1y' ⊢
  have hM' : 1 - y ^ 2 = -M := by linarith
  try rw [hM']
  field_simp [ha2, h1p', h1y']
  subst hP hM
  ring

/-- Trace-free (`τ = 0`) rescaled component `2 (1 - y²) * nhekPalatini2D (2, 2)`. -/
theorem nhekPalatini2D_tf_22 {a₀ : ℝ} (ha₀ : 0 < a₀) (n : ℕ)
    {fn hyn hpn q11 q12 : ℝ → ℝ → ℝ}
    (hfn : IsSmooth2D fn) (hhyn : IsSmooth2D hyn) (hhpn : IsSmooth2D hpn)
    (hq11 : IsSmooth2D q11) (hq12 : IsSmooth2D q12)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ : ℝ) :
    2 * (1 - y ^ 2) *
      nhekPalatini2D n
        (nhekLinChristoffel2D a₀ n fn hyn hpn (fun _ _ => 0) q11 q12) 2 2 y φ =
      (1 - y ^ 2) * pderivY (pderivY q11) y φ -
      (2 * y * (y ^ 2 + 3) / (y ^ 2 + 1)) * pderivY q11 y φ -
      ((y ^ 2 + 1) ^ 2 / (4 * (1 - y ^ 2))) * pderivPhi (pderivPhi q11) y φ +
      (2 * (n : ℝ) + 1) * pderivPhi q11 y φ -
      (n : ℝ) * ((n : ℝ) + 1) * q11 y φ +
      (4 * ((n : ℝ) + 1) * (y ^ 2 - 1) / (y ^ 2 + 1)) * pderivY q12 y φ +
      (y ^ 2 + 1) * pderivY (pderivPhi q12) y φ +
      (2 * y / (y ^ 2 - 1)) * pderivPhi q12 y φ +
      (8 * y * ((n : ℝ) + 1) / (y ^ 2 + 1) ^ 2) * q12 y φ -
      (2 * ((n : ℝ) + 1) * (y ^ 2 - 1) / (a₀ ^ 2 * (y ^ 2 + 1))) * pderivY hyn y φ -
      (4 * y * ((n : ℝ) + 1) / (a₀ ^ 2 * (y ^ 2 + 1) ^ 2)) * hyn y φ := by
  have ha2 : a₀ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt ha₀)
  have h1p' : y ^ 2 + 1 ≠ 0 := by positivity
  have h1y' : y ^ 2 - 1 ≠ 0 := by nlinarith [hy.1, hy.2]
  have hz0 : IsSmooth2D (fun _ _ : ℝ => (0 : ℝ)) := contDiff_const
  let B := nhekLinChristoffel2D a₀ n fn hyn hpn (fun _ _ => 0) q11 q12
  have hB2_22 : ∀ {s : ℝ}, s ∈ Ioo (-1 : ℝ) 1 → ∀ t : ℝ,
      B 2 2 2 s t = (1 / 2 : ℝ) * pderivY q11 s t := by
    intro s hs t
    have hs1p : s ^ 2 + 1 ≠ 0 := by positivity
    have hs1y : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
    dsimp only [B]
    unfold nhekLinChristoffel2D nhekKoszulPert2D nhekDPert2D nhekKoszulG0_1D
    simp only [Fin.sum_univ_four,
      pderivY_nhekPert2D a₀ hhyn hhpn hz0 hq11 hq12 hs t,
      pderivPhi_nhekPert2D a₀ hz0 hq11 hq12 s t,
      pderivY_zero, pderivPhi_zero,
      nhekInv1D, nhekPert2D, nhekDG0_1D_vec, nhekWeight,
      extKerrGamma0, extKerrGyy, extKerrGpp,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    generalize hP : s ^ 2 + 1 = P at hs1p ⊢
    have hP' : 1 + s ^ 2 = P := by linarith
    try rw [hP']
    generalize hM : 1 - s ^ 2 = M at hs1y ⊢
    field_simp [ha2, hs1p, hs1y]
    subst hP hM
    ring
  have hB3_22 : ∀ t : ℝ,
      B 3 2 2 y t = -(1 / (8 * (y ^ 2 - 1) ^ 2)) *
        (4 * (n : ℝ) * (y ^ 2 - 1) * q11 y t +
         (y ^ 2 + 1) ^ 2 * pderivPhi q11 y t +
         4 * (y ^ 4 - 1) * pderivY q12 y t +
         8 * y * q12 y t) := by
    intro t
    dsimp only [B]
    unfold nhekLinChristoffel2D nhekKoszulPert2D nhekDPert2D nhekKoszulG0_1D
    simp only [Fin.sum_univ_four,
      pderivY_nhekPert2D a₀ hhyn hhpn hz0 hq11 hq12 hy t,
      pderivPhi_nhekPert2D a₀ hz0 hq11 hq12 y t,
      pderivY_zero, pderivPhi_zero,
      nhekInv1D, nhekPert2D, nhekDG0_1D_vec, nhekWeight,
      extKerrGamma0, extKerrGyy, extKerrGpp,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    generalize hP : y ^ 2 + 1 = P at h1p' ⊢
    have hP' : 1 + y ^ 2 = P := by linarith
    try rw [hP']
    generalize hM : y ^ 2 - 1 = M at h1y' ⊢
    have hM' : 1 - y ^ 2 = -M := by linarith
    try rw [hM']
    field_simp [ha2, h1p', h1y']
    subst hP hM
    ring
  have hpy : pderivY (B 2 2 2) y φ = (1 / 2 : ℝ) * pderivY (pderivY q11) y φ := by
    change deriv (fun s => B 2 2 2 s φ) y = (1 / 2 : ℝ) * pderivY (pderivY q11) y φ
    have hev : (fun s => B 2 2 2 s φ) =ᶠ[nhds y] (fun s => (1 / 2 : ℝ) * pderivY q11 s φ) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with s hs
      exact hB2_22 hs φ
    rw [hev.deriv_eq, (((hasDerivAt_pderivY (isSmooth2D_pderivY hq11) y φ).const_mul _).deriv)]
  have hpp : pderivPhi (B 3 2 2) y φ =
      -(1 / (8 * (y ^ 2 - 1) ^ 2)) *
        (4 * (n : ℝ) * (y ^ 2 - 1) * pderivPhi q11 y φ +
         (y ^ 2 + 1) ^ 2 * pderivPhi (pderivPhi q11) y φ +
         4 * (y ^ 4 - 1) * pderivY (pderivPhi q12) y φ +
         8 * y * pderivPhi q12 y φ) := by
    change deriv (fun t => B 3 2 2 y t) φ = _
    rw [funext hB3_22]
    have hd1 := (hasDerivAt_pderivPhi hq11 y φ).const_mul (4 * (n : ℝ) * (y ^ 2 - 1))
    have hd2 := (hasDerivAt_pderivPhi (isSmooth2D_pderivPhi hq11) y φ).const_mul ((y ^ 2 + 1) ^ 2)
    have hd3 := (hasDerivAt_pderivPhi (isSmooth2D_pderivY hq12) y φ).const_mul (4 * (y ^ 4 - 1))
    have hd4 := (hasDerivAt_pderivPhi hq12 y φ).const_mul (8 * y)
    have hsum := (((hd1.fun_add hd2).fun_add hd3).fun_add hd4).const_mul
      (-(1 / (8 * (y ^ 2 - 1) ^ 2)))
    rw [hsum.deriv, ← pderivY_pderivPhi_comm hq12 y φ]
  have htr := sum_traceTerm_nhekLinChristoffel2D_tf_zero ha₀ n hfn hhyn hhpn hq11 hq12 hy φ 2 2
  unfold nhekPalatini2D
  rw [htr, sub_zero, hpy, hpp]
  unfold nhekLinChristoffel2D nhekKoszulPert2D nhekDPert2D nhekKoszulG0_1D
  simp only [Fin.sum_univ_four,
    pderivY_nhekPert2D a₀ hhyn hhpn hz0 hq11 hq12 hy φ,
    pderivPhi_nhekPert2D a₀ hz0 hq11 hq12 y φ,
    pderivY_zero, pderivPhi_zero,
    nhekInv1D, nhekPert2D, nhekDG0_1D_vec, nhekChristoffel1D_vec, nhekWeight,
    extKerrGamma0, extKerrGyy, extKerrGpp,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
  generalize hP : y ^ 2 + 1 = P at h1p' ⊢
  have hP' : 1 + y ^ 2 = P := by linarith
  try rw [hP']
  generalize hM : y ^ 2 - 1 = M at h1y' ⊢
  have hM' : 1 - y ^ 2 = -M := by linarith
  try rw [hM']
  field_simp [ha2, h1p', h1y']
  subst hP hM
  ring

/-- Trace-free (`τ = 0`) rescaled component `(1 + y²) * nhekPalatini2D (2, 3)`. -/
theorem nhekPalatini2D_tf_23 {a₀ : ℝ} (ha₀ : 0 < a₀) (n : ℕ)
    {fn hyn hpn q11 q12 : ℝ → ℝ → ℝ}
    (hfn : IsSmooth2D fn) (hhyn : IsSmooth2D hyn) (hhpn : IsSmooth2D hpn)
    (hq11 : IsSmooth2D q11) (hq12 : IsSmooth2D q12)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ : ℝ) :
    (1 + y ^ 2) *
      nhekPalatini2D n
        (nhekLinChristoffel2D a₀ n fn hyn hpn (fun _ _ => 0) q11 q12) 2 3 y φ =
      -(2 * ((n : ℝ) + 1) * (y ^ 2 - 1) / (y ^ 2 + 1)) * pderivY q11 y φ +
      y * pderivPhi q11 y φ +
      (n : ℝ) * pderivPhi q12 y φ -
      (((n : ℝ) + 1) * ((n : ℝ) * (y ^ 2 + 1) ^ 2 + 4 * y ^ 2 - 4) / (y ^ 2 + 1) ^ 2) * q12 y φ +
      (((n : ℝ) + 1) / (2 * a₀ ^ 2)) * pderivPhi hyn y φ +
      (2 * ((n : ℝ) + 1) * (y ^ 2 - 1) / (a₀ ^ 2 * (y ^ 2 + 1) ^ 2)) * hyn y φ +
      (((n : ℝ) + 1) / (2 * a₀ ^ 2)) * pderivY hpn y φ -
      (2 * y * ((n : ℝ) + 1) / (a₀ ^ 2 * (y ^ 2 - 1) * (y ^ 2 + 1))) * hpn y φ := by
  have ha2 : a₀ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt ha₀)
  have h1p' : y ^ 2 + 1 ≠ 0 := by positivity
  have h1y' : y ^ 2 - 1 ≠ 0 := by nlinarith [hy.1, hy.2]
  have hz0 : IsSmooth2D (fun _ _ : ℝ => (0 : ℝ)) := contDiff_const
  let B := nhekLinChristoffel2D a₀ n fn hyn hpn (fun _ _ => 0) q11 q12
  have hB2_32 : ∀ {s : ℝ}, s ∈ Ioo (-1 : ℝ) 1 → ∀ t : ℝ,
      B 2 3 2 s t = (1 / 2 : ℝ) * pderivPhi q11 s t + (4 * s / (s ^ 2 + 1) ^ 2) * q12 s t := by
    intro s hs t
    have hs1p : s ^ 2 + 1 ≠ 0 := by positivity
    have hs1y : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
    dsimp only [B]
    unfold nhekLinChristoffel2D nhekKoszulPert2D nhekDPert2D nhekKoszulG0_1D
    simp only [Fin.sum_univ_four,
      pderivY_nhekPert2D a₀ hhyn hhpn hz0 hq11 hq12 hs t,
      pderivPhi_nhekPert2D a₀ hz0 hq11 hq12 s t,
      pderivY_zero, pderivPhi_zero,
      nhekInv1D, nhekPert2D, nhekDG0_1D_vec, nhekWeight,
      extKerrGamma0, extKerrGyy, extKerrGpp,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    generalize hP : s ^ 2 + 1 = P at hs1p ⊢
    have hP' : 1 + s ^ 2 = P := by linarith
    try rw [hP']
    generalize hM : 1 - s ^ 2 = M at hs1y ⊢
    field_simp [ha2, hs1p, hs1y]
    subst hP hM
    ring
  have hB3_32 : ∀ t : ℝ,
      B 3 3 2 y t = ((n : ℝ) / (y ^ 2 + 1)) * q12 y t - (1 / 2 : ℝ) * pderivY q11 y t := by
    intro t
    dsimp only [B]
    unfold nhekLinChristoffel2D nhekKoszulPert2D nhekDPert2D nhekKoszulG0_1D
    simp only [Fin.sum_univ_four,
      pderivY_nhekPert2D a₀ hhyn hhpn hz0 hq11 hq12 hy t,
      pderivPhi_nhekPert2D a₀ hz0 hq11 hq12 y t,
      pderivY_zero, pderivPhi_zero,
      nhekInv1D, nhekPert2D, nhekDG0_1D_vec, nhekWeight,
      extKerrGamma0, extKerrGyy, extKerrGpp,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    generalize hP : y ^ 2 + 1 = P at h1p' ⊢
    have hP' : 1 + y ^ 2 = P := by linarith
    try rw [hP']
    generalize hM : y ^ 2 - 1 = M at h1y' ⊢
    have hM' : 1 - y ^ 2 = -M := by linarith
    try rw [hM']
    field_simp [ha2, h1p', h1y']
    subst hP hM
    ring
  have hpy : pderivY (B 2 3 2) y φ =
      (1 / 2 : ℝ) * pderivY (pderivPhi q11) y φ +
        ((4 - 12 * y ^ 2) / (y ^ 2 + 1) ^ 3) * q12 y φ +
        (4 * y / (y ^ 2 + 1) ^ 2) * pderivY q12 y φ := by
    change deriv (fun s => B 2 3 2 s φ) y = _
    have hev : (fun s => B 2 3 2 s φ) =ᶠ[nhds y]
        (fun s => (1 / 2 : ℝ) * pderivPhi q11 s φ + (4 * s / (s ^ 2 + 1) ^ 2) * q12 s φ) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with s hs
      exact hB2_32 hs φ
    have hrat : HasDerivAt (fun s : ℝ => 4 * s / (s ^ 2 + 1) ^ 2)
        ((4 - 12 * y ^ 2) / (y ^ 2 + 1) ^ 3) y := by
      have hn1 : HasDerivAt (fun s : ℝ => 4 * s) 4 y := by
        simpa using (hasDerivAt_id y).const_mul (4 : ℝ)
      have hd1 : HasDerivAt (fun s : ℝ => (s ^ 2 + 1) ^ 2) (4 * y * (y ^ 2 + 1)) y := by
        have hbase : HasDerivAt (fun s : ℝ => s ^ 2 + 1) (2 * y) y := by
          convert ((hasDerivAt_pow 2 y).add_const (1 : ℝ)) using 1; ring
        convert hbase.fun_pow 2 using 1
        simp; ring
      convert hn1.div hd1 (pow_ne_zero 2 h1p') using 1
      field_simp [h1p']; ring
    have hd_all := ((hasDerivAt_pderivY (isSmooth2D_pderivPhi hq11) y φ).const_mul (1 / 2 : ℝ)).fun_add
      (hrat.fun_mul (hasDerivAt_pderivY hq12 y φ))
    rw [hev.deriv_eq, hd_all.deriv]
    ring
  have hpp : pderivPhi (B 3 3 2) y φ =
      ((n : ℝ) / (y ^ 2 + 1)) * pderivPhi q12 y φ -
        (1 / 2 : ℝ) * pderivY (pderivPhi q11) y φ := by
    change deriv (fun t => B 3 3 2 y t) φ = _
    rw [funext hB3_32]
    have hd_all := ((hasDerivAt_pderivPhi hq12 y φ).const_mul ((n : ℝ) / (y ^ 2 + 1))).fun_sub
      ((hasDerivAt_pderivPhi (isSmooth2D_pderivY hq11) y φ).const_mul (1 / 2 : ℝ))
    rw [hd_all.deriv, ← pderivY_pderivPhi_comm hq11 y φ]
  have htr := sum_traceTerm_nhekLinChristoffel2D_tf_zero ha₀ n hfn hhyn hhpn hq11 hq12 hy φ 2 3
  unfold nhekPalatini2D
  rw [htr, sub_zero, hpy, hpp]
  unfold nhekLinChristoffel2D nhekKoszulPert2D nhekDPert2D nhekKoszulG0_1D
  simp only [Fin.sum_univ_four,
    pderivY_nhekPert2D a₀ hhyn hhpn hz0 hq11 hq12 hy φ,
    pderivPhi_nhekPert2D a₀ hz0 hq11 hq12 y φ,
    pderivY_zero, pderivPhi_zero,
    nhekInv1D, nhekPert2D, nhekDG0_1D_vec, nhekChristoffel1D_vec, nhekWeight,
    extKerrGamma0, extKerrGyy, extKerrGpp,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
  generalize hP : y ^ 2 + 1 = P at h1p' ⊢
  have hP' : 1 + y ^ 2 = P := by linarith
  try rw [hP']
  generalize hM : y ^ 2 - 1 = M at h1y' ⊢
  have hM' : 1 - y ^ 2 = -M := by linarith
  try rw [hM']
  field_simp [ha2, h1p', h1y']
  subst hP hM
  ring

/-! #### Spin-2 rational `SO(2)` frame rotation `(q11, q12) ↔ (w₁, w₂)` -/

/-- First spin-2 rotated transverse horizon component
`w₁(y, φ) = ((1 - y²) q11(y, φ) + 2 y q12(y, φ)) / (1 + y²)`. -/
def nhekSpin2RotW1 (q11 q12 : ℝ → ℝ → ℝ) (y φ : ℝ) : ℝ :=
  ((1 - y ^ 2) * q11 y φ + 2 * y * q12 y φ) / (1 + y ^ 2)

/-- Second spin-2 rotated transverse horizon component
`w₂(y, φ) = (-2 y q11(y, φ) + (1 - y²) q12(y, φ)) / (1 + y²)`. -/
def nhekSpin2RotW2 (q11 q12 : ℝ → ℝ → ℝ) (y φ : ℝ) : ℝ :=
  (-2 * y * q11 y φ + (1 - y ^ 2) * q12 y φ) / (1 + y ^ 2)

/-- Inverse spin-2 rotation `q11 = ((1 - y²) w₁ - 2 y w₂) / (1 + y²)`. -/
def nhekSpin2InvQ11 (w₁ w₂ : ℝ → ℝ → ℝ) (y φ : ℝ) : ℝ :=
  ((1 - y ^ 2) * w₁ y φ - 2 * y * w₂ y φ) / (1 + y ^ 2)

/-- Inverse spin-2 rotation `q12 = (2 y w₁ + (1 - y²) w₂) / (1 + y²)`. -/
def nhekSpin2InvQ12 (w₁ w₂ : ℝ → ℝ → ℝ) (y φ : ℝ) : ℝ :=
  (2 * y * w₁ y φ + (1 - y ^ 2) * w₂ y φ) / (1 + y ^ 2)

lemma nhekSpin2Inv_rot (q11 q12 : ℝ → ℝ → ℝ) (y φ : ℝ) :
    nhekSpin2InvQ11 (nhekSpin2RotW1 q11 q12) (nhekSpin2RotW2 q11 q12) y φ = q11 y φ ∧
    nhekSpin2InvQ12 (nhekSpin2RotW1 q11 q12) (nhekSpin2RotW2 q11 q12) y φ = q12 y φ := by
  have h1p : 1 + y ^ 2 ≠ 0 := by positivity
  unfold nhekSpin2InvQ11 nhekSpin2InvQ12 nhekSpin2RotW1 nhekSpin2RotW2
  constructor <;> (field_simp [h1p]; ring)

lemma isSmooth2D_nhekSpin2RotW1 {q11 q12 : ℝ → ℝ → ℝ}
    (hq11 : IsSmooth2D q11) (hq12 : IsSmooth2D q12) :
    IsSmooth2D (nhekSpin2RotW1 q11 q12) := by
  unfold IsSmooth2D nhekSpin2RotW1
  change ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ =>
    ((1 - p.1 ^ 2) * Function.uncurry q11 p + 2 * p.1 * Function.uncurry q12 p) / (1 + p.1 ^ 2))
  exact (((contDiff_const.sub (contDiff_fst.pow 2)).mul hq11).add
    ((contDiff_const.mul contDiff_fst).mul hq12)).div
    (contDiff_const.add (contDiff_fst.pow 2)) fun p => by positivity

lemma isSmooth2D_nhekSpin2RotW2 {q11 q12 : ℝ → ℝ → ℝ}
    (hq11 : IsSmooth2D q11) (hq12 : IsSmooth2D q12) :
    IsSmooth2D (nhekSpin2RotW2 q11 q12) := by
  unfold IsSmooth2D nhekSpin2RotW2
  change ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ =>
    (-2 * p.1 * Function.uncurry q11 p + (1 - p.1 ^ 2) * Function.uncurry q12 p) / (1 + p.1 ^ 2))
  exact (((contDiff_const.mul contDiff_fst).mul hq11).add
    ((contDiff_const.sub (contDiff_fst.pow 2)).mul hq12)).div
    (contDiff_const.add (contDiff_fst.pow 2)) fun p => by positivity

lemma isPeriodic2Pi_nhekSpin2RotW1 {q11 q12 : ℝ → ℝ → ℝ}
    (h1 : IsPeriodic2Pi q11) (h2 : IsPeriodic2Pi q12) :
    IsPeriodic2Pi (nhekSpin2RotW1 q11 q12) := fun y φ => by
  simp [nhekSpin2RotW1, h1 y φ, h2 y φ]

lemma isPeriodic2Pi_nhekSpin2RotW2 {q11 q12 : ℝ → ℝ → ℝ}
    (h1 : IsPeriodic2Pi q11) (h2 : IsPeriodic2Pi q12) :
    IsPeriodic2Pi (nhekSpin2RotW2 q11 q12) := fun y φ => by
  simp [nhekSpin2RotW2, h1 y φ, h2 y φ]

/-- Unrotated first component `Op₁(u, v)` before the rational `SO(2)` spin-2 frame rotation. -/
def nhekUnrotatedSpin2Op1 (n : ℕ) (u v : ℝ → ℝ → ℝ) (y φ : ℝ) : ℝ :=
  -((1 - y ^ 2) * pderivY (pderivY u) y φ - 2 * y * pderivY u y φ) -
  ((1 + y ^ 2) ^ 2 / (4 * (1 - y ^ 2))) * pderivPhi (pderivPhi u) y φ +
  (2 * (n : ℝ) + 1) * pderivPhi u y φ +
  (8 * (1 + y ^ 4) / ((1 - y ^ 2) * (1 + y ^ 2) ^ 2) - (n : ℝ) * ((n : ℝ) + 1)) * u y φ -
  (4 * (1 - y ^ 2) / (1 + y ^ 2)) * pderivY v y φ -
  (2 * y * (3 - y ^ 2) / (1 - y ^ 2)) * pderivPhi v y φ +
  (8 * y / (1 + y ^ 2) ^ 2) * v y φ

lemma pderiv_nhekSpin2InvQ11 {w₁ w₂ : ℝ → ℝ → ℝ}
    (hw₁ : IsSmooth2D w₁) (hw₂ : IsSmooth2D w₂) (y φ : ℝ) :
    pderivPhi (nhekSpin2InvQ11 w₁ w₂) y φ =
      ((1 - y ^ 2) * pderivPhi w₁ y φ - 2 * y * pderivPhi w₂ y φ) / (1 + y ^ 2) ∧
    pderivPhi (pderivPhi (nhekSpin2InvQ11 w₁ w₂)) y φ =
      ((1 - y ^ 2) * pderivPhi (pderivPhi w₁) y φ -
        2 * y * pderivPhi (pderivPhi w₂) y φ) / (1 + y ^ 2) ∧
    pderivY (nhekSpin2InvQ11 w₁ w₂) y φ =
      ((-4 * y / (1 + y ^ 2) ^ 2) * w₁ y φ + ((1 - y ^ 2) / (1 + y ^ 2)) * pderivY w₁ y φ -
       (2 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2) * w₂ y φ -
       (2 * y / (1 + y ^ 2)) * pderivY w₂ y φ) ∧
    pderivY (pderivY (nhekSpin2InvQ11 w₁ w₂)) y φ =
      (((-4 + 12 * y ^ 2) / (1 + y ^ 2) ^ 3) * w₁ y φ +
       (2 * (-4 * y / (1 + y ^ 2) ^ 2)) * pderivY w₁ y φ +
       ((1 - y ^ 2) / (1 + y ^ 2)) * pderivY (pderivY w₁) y φ -
       ((4 * y ^ 3 - 12 * y) / (1 + y ^ 2) ^ 3) * w₂ y φ -
       (2 * (2 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2)) * pderivY w₂ y φ -
       (2 * y / (1 + y ^ 2)) * pderivY (pderivY w₂) y φ) := by
  have hc_d1 : ∀ s : ℝ, HasDerivAt (fun r : ℝ => (1 - r ^ 2) / (1 + r ^ 2))
      (-4 * s / (1 + s ^ 2) ^ 2) s := fun s => by
    have h1p : 1 + s ^ 2 ≠ 0 := by positivity
    have hd1 : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * s) s := by
      convert (hasDerivAt_const s (1 : ℝ)).fun_add (hasDerivAt_pow 2 s) using 1; ring
    convert (hasDerivAt_one_sub_sq s).div hd1 h1p using 1
    field_simp [h1p]; ring
  have hs_d1 : ∀ s : ℝ, HasDerivAt (fun r : ℝ => 2 * r / (1 + r ^ 2))
      (2 * (1 - s ^ 2) / (1 + s ^ 2) ^ 2) s := fun s => by
    have h1p : 1 + s ^ 2 ≠ 0 := by positivity
    have hn1 : HasDerivAt (fun r : ℝ => 2 * r) 2 s := by
      simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
    have hd1 : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * s) s := by
      convert (hasDerivAt_const s (1 : ℝ)).fun_add (hasDerivAt_pow 2 s) using 1; ring
    convert hn1.div hd1 h1p using 1
    field_simp [h1p]; ring
  have hc_d2 : HasDerivAt (fun r : ℝ => -4 * r / (1 + r ^ 2) ^ 2)
      ((-4 + 12 * y ^ 2) / (1 + y ^ 2) ^ 3) y := by
    have h1p : 1 + y ^ 2 ≠ 0 := by positivity
    have hn1 : HasDerivAt (fun r : ℝ => -4 * r) (-4) y := by
      simpa using (hasDerivAt_id y).const_mul (-4 : ℝ)
    have hd1 : HasDerivAt (fun r : ℝ => (1 + r ^ 2) ^ 2) (4 * y * (1 + y ^ 2)) y := by
      have hb : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * y) y := by
        convert (hasDerivAt_const y (1 : ℝ)).fun_add (hasDerivAt_pow 2 y) using 1; ring
      convert hb.fun_pow 2 using 1; simp; ring
    convert hn1.div hd1 (pow_ne_zero 2 h1p) using 1
    field_simp [h1p]; ring
  have hs_d2 : HasDerivAt (fun r : ℝ => 2 * (1 - r ^ 2) / (1 + r ^ 2) ^ 2)
      ((4 * y ^ 3 - 12 * y) / (1 + y ^ 2) ^ 3) y := by
    have h1p : 1 + y ^ 2 ≠ 0 := by positivity
    have hn1 : HasDerivAt (fun r : ℝ => 2 * (1 - r ^ 2)) (-4 * y) y := by
      convert (hasDerivAt_one_sub_sq y).const_mul (2 : ℝ) using 1; ring
    have hd1 : HasDerivAt (fun r : ℝ => (1 + r ^ 2) ^ 2) (4 * y * (1 + y ^ 2)) y := by
      have hb : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * y) y := by
        convert (hasDerivAt_const y (1 : ℝ)).fun_add (hasDerivAt_pow 2 y) using 1; ring
      convert hb.fun_pow 2 using 1; simp; ring
    convert hn1.div hd1 (pow_ne_zero 2 h1p) using 1
    field_simp [h1p]; ring
  have hp1_all : ∀ t : ℝ, pderivPhi (nhekSpin2InvQ11 w₁ w₂) y t =
      ((1 - y ^ 2) * pderivPhi w₁ y t - 2 * y * pderivPhi w₂ y t) / (1 + y ^ 2) := by
    intro t
    unfold pderivPhi nhekSpin2InvQ11
    have hd := ((((hasDerivAt_pderivPhi hw₁ y t).const_mul (1 - y ^ 2)).fun_sub
      ((hasDerivAt_pderivPhi hw₂ y t).const_mul (2 * y))).div_const (1 + y ^ 2))
    exact hd.deriv
  have hp2 : pderivPhi (pderivPhi (nhekSpin2InvQ11 w₁ w₂)) y φ =
      ((1 - y ^ 2) * pderivPhi (pderivPhi w₁) y φ -
        2 * y * pderivPhi (pderivPhi w₂) y φ) / (1 + y ^ 2) := by
    change deriv (fun t => pderivPhi (nhekSpin2InvQ11 w₁ w₂) y t) φ = _
    rw [funext hp1_all]
    have hd := ((((hasDerivAt_pderivPhi (isSmooth2D_pderivPhi hw₁) y φ).const_mul
      (1 - y ^ 2)).fun_sub
      ((hasDerivAt_pderivPhi (isSmooth2D_pderivPhi hw₂) y φ).const_mul
        (2 * y))).div_const (1 + y ^ 2))
    exact hd.deriv
  have hy1_all : ∀ s : ℝ, pderivY (nhekSpin2InvQ11 w₁ w₂) s φ =
      ((-4 * s / (1 + s ^ 2) ^ 2) * w₁ s φ + ((1 - s ^ 2) / (1 + s ^ 2)) * pderivY w₁ s φ -
       (2 * (1 - s ^ 2) / (1 + s ^ 2) ^ 2) * w₂ s φ -
       (2 * s / (1 + s ^ 2)) * pderivY w₂ s φ) := by
    intro s
    change deriv (fun r => nhekSpin2InvQ11 w₁ w₂ r φ) s = _
    have hrew : (fun r => nhekSpin2InvQ11 w₁ w₂ r φ) =
        fun r => ((1 - r ^ 2) / (1 + r ^ 2)) * w₁ r φ - (2 * r / (1 + r ^ 2)) * w₂ r φ := by
      ext r; unfold nhekSpin2InvQ11; ring
    rw [hrew]
    have hd := (((hc_d1 s).fun_mul (hasDerivAt_pderivY hw₁ s φ)).fun_sub
      ((hs_d1 s).fun_mul (hasDerivAt_pderivY hw₂ s φ)))
    rw [hd.deriv]; ring
  have hy2 : pderivY (pderivY (nhekSpin2InvQ11 w₁ w₂)) y φ =
      (((-4 + 12 * y ^ 2) / (1 + y ^ 2) ^ 3) * w₁ y φ +
       (2 * (-4 * y / (1 + y ^ 2) ^ 2)) * pderivY w₁ y φ +
       ((1 - y ^ 2) / (1 + y ^ 2)) * pderivY (pderivY w₁) y φ -
       ((4 * y ^ 3 - 12 * y) / (1 + y ^ 2) ^ 3) * w₂ y φ -
       (2 * (2 * (1 - y ^ 2) / (1 + y ^ 2) ^ 2)) * pderivY w₂ y φ -
       (2 * y / (1 + y ^ 2)) * pderivY (pderivY w₂) y φ) := by
    change deriv (fun s => pderivY (nhekSpin2InvQ11 w₁ w₂) s φ) y = _
    rw [funext hy1_all]
    have ht1 := hc_d2.fun_mul (hasDerivAt_pderivY hw₁ y φ)
    have ht2 := (hc_d1 y).fun_mul (hasDerivAt_pderivY (isSmooth2D_pderivY hw₁) y φ)
    have ht3 := hs_d2.fun_mul (hasDerivAt_pderivY hw₂ y φ)
    have ht4 := (hs_d1 y).fun_mul (hasDerivAt_pderivY (isSmooth2D_pderivY hw₂) y φ)
    have hd := (((ht1.fun_add ht2).fun_sub ht3).fun_sub ht4)
    rw [hd.deriv]; ring
  exact ⟨hp1_all φ, hp2, hy1_all y, hy2⟩

lemma nhekSpin2InvQ12_eq_Q11_rot (w₁ w₂ : ℝ → ℝ → ℝ) :
    nhekSpin2InvQ12 w₁ w₂ = nhekSpin2InvQ11 w₂ (fun s t => -w₁ s t) := by
  ext y φ; unfold nhekSpin2InvQ12 nhekSpin2InvQ11; ring

lemma nhekUnrotatedSpin2Op1_rotation_1 (n : ℕ) {w₁ w₂ : ℝ → ℝ → ℝ}
    (hw₁ : IsSmooth2D w₁) (hw₂ : IsSmooth2D w₂)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ : ℝ) :
    let q11 := nhekSpin2InvQ11 w₁ w₂
    let q12 := nhekSpin2InvQ12 w₁ w₂
    ((1 - y ^ 2) * nhekUnrotatedSpin2Op1 n q11 q12 y φ +
      2 * y * nhekUnrotatedSpin2Op1 n q12 (fun s t => -q11 s t) y φ) / (1 + y ^ 2) =
      nhekTransverseSpin2Op1 n w₁ w₂ y φ := by
  have h1p : 1 + y ^ 2 ≠ 0 := by positivity
  have h1y : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
  have hnw₁ : IsSmooth2D (fun s t => -w₁ s t) := hw₁.neg
  have hq1 := pderiv_nhekSpin2InvQ11 hw₁ hw₂ y φ
  have hq2 := pderiv_nhekSpin2InvQ11 hw₂ hnw₁ y φ
  have hneg_p1 : ∀ (f : ℝ → ℝ → ℝ) (s t : ℝ),
      IsSmooth2D f → pderivPhi (fun a b => -f a b) s t = -pderivPhi f s t := fun f s t hf =>
    ((hasDerivAt_pderivPhi hf s t).fun_neg).deriv
  have hneg_p2 : pderivPhi (pderivPhi (fun a b => -w₁ a b)) y φ =
      -pderivPhi (pderivPhi w₁) y φ := by
    change deriv (fun t => pderivPhi (fun a b => -w₁ a b) y t) φ = _
    have heq : (fun t => pderivPhi (fun a b => -w₁ a b) y t) = fun t => -pderivPhi w₁ y t :=
      funext fun t => hneg_p1 w₁ y t hw₁
    rw [heq, ((hasDerivAt_pderivPhi (isSmooth2D_pderivPhi hw₁) y φ).fun_neg).deriv]
  have hneg_y1 : ∀ (f : ℝ → ℝ → ℝ) (s t : ℝ),
      IsSmooth2D f → pderivY (fun a b => -f a b) s t = -pderivY f s t := fun f s t hf =>
    ((hasDerivAt_pderivY hf s t).fun_neg).deriv
  have hneg_y2 : pderivY (pderivY (fun a b => -w₁ a b)) y φ = -pderivY (pderivY w₁) y φ := by
    change deriv (fun s => pderivY (fun a b => -w₁ a b) s φ) y = _
    have heq : (fun s => pderivY (fun a b => -w₁ a b) s φ) = fun s => -pderivY w₁ s φ :=
      funext fun s => hneg_y1 w₁ s φ hw₁
    rw [heq, ((hasDerivAt_pderivY (isSmooth2D_pderivY hw₁) y φ).fun_neg).deriv]
  have hq11_sm : IsSmooth2D (nhekSpin2InvQ11 w₁ w₂) := by
    have hEq : nhekSpin2InvQ11 w₁ w₂ = nhekSpin2RotW1 w₁ (fun s t => -w₂ s t) := by
      ext s t; unfold nhekSpin2InvQ11 nhekSpin2RotW1; ring
    rw [hEq]
    exact isSmooth2D_nhekSpin2RotW1 hw₁ hw₂.neg
  dsimp only
  unfold nhekUnrotatedSpin2Op1 nhekTransverseSpin2Op1
  rw [hneg_y1 (nhekSpin2InvQ11 w₁ w₂) y φ hq11_sm,
      hneg_p1 (nhekSpin2InvQ11 w₁ w₂) y φ hq11_sm,
      nhekSpin2InvQ12_eq_Q11_rot w₁ w₂,
      hq1.1, hq1.2.1, hq1.2.2.1, hq1.2.2.2,
      hq2.1, hq2.2.1, hq2.2.2.1, hq2.2.2.2,
      hneg_p1 w₁ y φ hw₁, hneg_p2, hneg_y1 w₁ y φ hw₁, hneg_y2]
  unfold nhekSpin2InvQ11
  generalize hP : 1 + y ^ 2 = P at h1p ⊢
  generalize hM : 1 - y ^ 2 = M at h1y ⊢
  field_simp [h1p, h1y]
  subst hP hM
  ring

lemma nhekUnrotatedSpin2Op1_rotation_2 (n : ℕ) {w₁ w₂ : ℝ → ℝ → ℝ}
    (hw₁ : IsSmooth2D w₁) (hw₂ : IsSmooth2D w₂)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ : ℝ) :
    let q11 := nhekSpin2InvQ11 w₁ w₂
    let q12 := nhekSpin2InvQ12 w₁ w₂
    (-2 * y * nhekUnrotatedSpin2Op1 n q11 q12 y φ +
      (1 - y ^ 2) * nhekUnrotatedSpin2Op1 n q12 (fun s t => -q11 s t) y φ) / (1 + y ^ 2) =
      nhekTransverseSpin2Op2 n w₁ w₂ y φ := by
  have hnw₁ : IsSmooth2D (fun s t => -w₁ s t) := hw₁.neg
  have hrot := nhekUnrotatedSpin2Op1_rotation_1 n hw₂ hnw₁ hy φ
  dsimp only at hrot ⊢
  have hq11_eq : nhekSpin2InvQ11 w₂ (fun s t => -w₁ s t) = nhekSpin2InvQ12 w₁ w₂ :=
    (nhekSpin2InvQ12_eq_Q11_rot w₁ w₂).symm
  have hq12_eq : nhekSpin2InvQ12 w₂ (fun s t => -w₁ s t) =
      fun s t => -nhekSpin2InvQ11 w₁ w₂ s t := by
    ext s t; unfold nhekSpin2InvQ12 nhekSpin2InvQ11; ring
  have hneg_arg : (fun s t => -nhekSpin2InvQ11 w₂ (fun a b => -w₁ a b) s t) =
      fun s t => -nhekSpin2InvQ12 w₁ w₂ s t := by
    ext s t; rw [hq11_eq]
  rw [hneg_arg, hq11_eq, hq12_eq] at hrot
  have hq11_sm : IsSmooth2D (nhekSpin2InvQ11 w₁ w₂) := by
    have hEq : nhekSpin2InvQ11 w₁ w₂ = nhekSpin2RotW1 w₁ (fun s t => -w₂ s t) := by
      ext s t; unfold nhekSpin2InvQ11 nhekSpin2RotW1; ring
    rw [hEq]; exact isSmooth2D_nhekSpin2RotW1 hw₁ hw₂.neg
  have hq12_sm : IsSmooth2D (nhekSpin2InvQ12 w₁ w₂) := by
    rw [nhekSpin2InvQ12_eq_Q11_rot]
    have hEq : nhekSpin2InvQ11 w₂ (fun s t => -w₁ s t) =
        nhekSpin2RotW1 w₂ (fun s t => -(-w₁ s t)) := by
      ext s t; unfold nhekSpin2InvQ11 nhekSpin2RotW1; ring
    rw [hEq]; exact isSmooth2D_nhekSpin2RotW1 hw₂ hnw₁.neg
  have hop_neg :
      nhekUnrotatedSpin2Op1 n (fun s t => -nhekSpin2InvQ11 w₁ w₂ s t)
        (fun s t => -nhekSpin2InvQ12 w₁ w₂ s t) y φ =
      -nhekUnrotatedSpin2Op1 n (nhekSpin2InvQ11 w₁ w₂) (nhekSpin2InvQ12 w₁ w₂) y φ := by
    have hp1 : ∀ (f : ℝ → ℝ → ℝ) (s t : ℝ),
        IsSmooth2D f → pderivPhi (fun a b => -f a b) s t = -pderivPhi f s t := fun f s t hf =>
      ((hasDerivAt_pderivPhi hf s t).fun_neg).deriv
    have hp2 : pderivPhi (pderivPhi (fun a b => -nhekSpin2InvQ11 w₁ w₂ a b)) y φ =
        -pderivPhi (pderivPhi (nhekSpin2InvQ11 w₁ w₂)) y φ := by
      change deriv (fun t => pderivPhi (fun a b => -nhekSpin2InvQ11 w₁ w₂ a b) y t) φ = _
      rw [funext fun t => hp1 _ y t hq11_sm,
          ((hasDerivAt_pderivPhi (isSmooth2D_pderivPhi hq11_sm) y φ).fun_neg).deriv]
    have hy1 : ∀ (f : ℝ → ℝ → ℝ) (s t : ℝ),
        IsSmooth2D f → pderivY (fun a b => -f a b) s t = -pderivY f s t := fun f s t hf =>
      ((hasDerivAt_pderivY hf s t).fun_neg).deriv
    have hy2 : pderivY (pderivY (fun a b => -nhekSpin2InvQ11 w₁ w₂ a b)) y φ =
        -pderivY (pderivY (nhekSpin2InvQ11 w₁ w₂)) y φ := by
      change deriv (fun s => pderivY (fun a b => -nhekSpin2InvQ11 w₁ w₂ a b) s φ) y = _
      rw [funext fun s => hy1 _ s φ hq11_sm,
          ((hasDerivAt_pderivY (isSmooth2D_pderivY hq11_sm) y φ).fun_neg).deriv]
    unfold nhekUnrotatedSpin2Op1
    rw [hy1 _ y φ hq11_sm, hy2, hp1 _ y φ hq11_sm, hp2,
        hy1 _ y φ hq12_sm, hp1 _ y φ hq12_sm]
    ring
  rw [hop_neg] at hrot
  have hL2 : nhekTransverseSpin2Op1 n w₂ (fun s t => -w₁ s t) y φ =
      nhekTransverseSpin2Op2 n w₁ w₂ y φ := by
    have hp1 : pderivPhi (fun s t => -w₁ s t) y φ = -pderivPhi w₁ y φ :=
      ((hasDerivAt_pderivPhi hw₁ y φ).fun_neg).deriv
    unfold nhekTransverseSpin2Op1 nhekTransverseSpin2Op2
    rw [hp1]; ring
  rw [hL2] at hrot
  calc
    (-2 * y * nhekUnrotatedSpin2Op1 n (nhekSpin2InvQ11 w₁ w₂) (nhekSpin2InvQ12 w₁ w₂) y φ +
        (1 - y ^ 2) * nhekUnrotatedSpin2Op1 n (nhekSpin2InvQ12 w₁ w₂)
          (fun s t => -nhekSpin2InvQ11 w₁ w₂ s t) y φ) / (1 + y ^ 2)
      = ((1 - y ^ 2) * nhekUnrotatedSpin2Op1 n (nhekSpin2InvQ12 w₁ w₂)
          (fun s t => -nhekSpin2InvQ11 w₁ w₂ s t) y φ +
        2 * y * (-nhekUnrotatedSpin2Op1 n (nhekSpin2InvQ11 w₁ w₂)
          (nhekSpin2InvQ12 w₁ w₂) y φ)) / (1 + y ^ 2) := by ring
    _ = nhekTransverseSpin2Op2 n w₁ w₂ y φ := hrot

set_option maxHeartbeats 400000 in
/-- **Local interval equivalence between trace-free `(2, 2), (2, 3)` linearized Ricci components
and `nhekTransverseSpin2Op`** on `Ioo a₁ b₁ × ℝ` (`-1 ≤ a₁`, `b₁ ≤ 1`, `n ≥ 1`). -/
theorem nhekPalatini2D_tf_spin2Op_iff_Ioo {a₁ b₁ : ℝ} (ha₁ : -1 ≤ a₁) (hb₁ : b₁ ≤ 1)
    {a₀ : ℝ} (ha₀ : 0 < a₀) {n : ℕ} (hn : 1 ≤ n)
    {fn hyn hpn q11 q12 : ℝ → ℝ → ℝ}
    (hfn : IsSmooth2D fn) (hhyn : IsSmooth2D hyn) (hhpn : IsSmooth2D hpn)
    (hq11 : IsSmooth2D q11) (hq12 : IsSmooth2D q12)
    (h12 : ∀ y ∈ Ioo a₁ b₁, ∀ φ : ℝ,
      nhekPalatini2D n (nhekLinChristoffel2D a₀ n fn hyn hpn (fun _ _ => 0) q11 q12) 1 2 y φ = 0)
    (h13 : ∀ y ∈ Ioo a₁ b₁, ∀ φ : ℝ,
      nhekPalatini2D n (nhekLinChristoffel2D a₀ n fn hyn hpn (fun _ _ => 0) q11 q12) 1 3 y φ = 0) :
    (∀ y ∈ Ioo a₁ b₁, ∀ φ : ℝ,
      nhekPalatini2D n (nhekLinChristoffel2D a₀ n fn hyn hpn (fun _ _ => 0) q11 q12) 2 2 y φ = 0 ∧
      nhekPalatini2D n (nhekLinChristoffel2D a₀ n fn hyn hpn (fun _ _ => 0) q11 q12) 2 3 y φ = 0) ↔
    (∀ y ∈ Ioo a₁ b₁, ∀ φ : ℝ,
      nhekTransverseSpin2Op n (nhekSpin2RotW1 q11 q12) (nhekSpin2RotW2 q11 q12) y φ = (0, 0)) := by
  have hsub : ∀ {s : ℝ}, s ∈ Ioo a₁ b₁ → s ∈ Ioo (-1 : ℝ) 1 := fun hs =>
    ⟨lt_of_le_of_lt ha₁ hs.1, lt_of_lt_of_le hs.2 hb₁⟩
  have ha2 : a₀ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt ha₀)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let B := nhekLinChristoffel2D a₀ n fn hyn hpn (fun _ _ => 0) q11 q12
  let w₁ := nhekSpin2RotW1 q11 q12
  let w₂ := nhekSpin2RotW2 q11 q12
  have hw₁ : IsSmooth2D w₁ := isSmooth2D_nhekSpin2RotW1 hq11 hq12
  have hw₂ : IsSmooth2D w₂ := isSmooth2D_nhekSpin2RotW2 hq11 hq12
  have hq11_eq : q11 = nhekSpin2InvQ11 w₁ w₂ := by
    ext s t; exact ((nhekSpin2Inv_rot q11 q12 s t).1).symm
  have hq12_eq : q12 = nhekSpin2InvQ12 w₁ w₂ := by
    ext s t; exact ((nhekSpin2Inv_rot q11 q12 s t).2).symm
  -- Express `(n + 1) hyn` and `(n + 1) hpn` on `Ioo (-1) 1 × ℝ` from `h12` and `h13`:
  have hhyn_eq : ∀ {s : ℝ}, s ∈ Ioo a₁ b₁ → ∀ t : ℝ,
      ((n : ℝ) + 1) * hyn s t =
        2 * a₀ ^ 2 * (n : ℝ) * q12 s t -
        a₀ ^ 2 * (s ^ 2 + 1) * pderivY q11 s t +
        (a₀ ^ 2 * (s ^ 2 + 1) ^ 2 / (2 * (s ^ 2 - 1))) * pderivPhi q12 s t -
        (4 * a₀ ^ 2 * s / (s ^ 2 - 1)) * q11 s t := by
    intro s hs t
    have hs1p : s ^ 2 + 1 ≠ 0 := by positivity
    have hs1y : s ^ 2 - 1 ≠ 0 := by nlinarith [(hsub hs).1, (hsub hs).2]
    have h0 := h12 s hs t
    rw [nhekPalatini2D_tf_12 ha₀ n hfn hhyn hhpn hq11 hq12 (hsub hs) t] at h0
    have hnum0 : -4 * a₀ ^ 2 * (n : ℝ) * (s ^ 2 - 1) * q12 s t +
        2 * a₀ ^ 2 * (s ^ 4 - 1) * pderivY q11 s t -
        a₀ ^ 2 * (s ^ 2 + 1) ^ 2 * pderivPhi q12 s t +
        8 * a₀ ^ 2 * s * q11 s t +
        2 * ((n : ℝ) + 1) * (s ^ 2 - 1) * hyn s t = 0 := by
      have hden : 4 * a₀ ^ 2 * (s ^ 2 - 1) * (s ^ 2 + 1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha2) hs1y) hs1p
      have hmul := (div_eq_zero_iff.mp h0).resolve_right hden
      exact (mul_eq_zero.mp hmul).resolve_left hn_ne
    field_simp [hs1y]
    linear_combination hnum0
  have hhpn_eq : ∀ {s : ℝ}, s ∈ Ioo a₁ b₁ → ∀ t : ℝ,
      ((n : ℝ) + 1) * hpn s t =
        (4 * a₀ ^ 2 * (n : ℝ) * (s ^ 2 - 1) / (s ^ 2 + 1)) * q11 s t +
        a₀ ^ 2 * (s ^ 2 + 1) * pderivPhi q11 s t +
        2 * a₀ ^ 2 * (s ^ 2 - 1) * pderivY q12 s t +
        (8 * a₀ ^ 2 * s / (s ^ 2 + 1)) * q12 s t := by
    intro s hs t
    have hs1p : s ^ 2 + 1 ≠ 0 := by positivity
    have h0 := h13 s hs t
    rw [nhekPalatini2D_tf_13 ha₀ n hfn hhyn hhpn hq11 hq12 (hsub hs) t] at h0
    have hnum0 : -4 * a₀ ^ 2 * (n : ℝ) * (s ^ 2 - 1) * q11 s t -
        a₀ ^ 2 * (s ^ 2 + 1) ^ 2 * pderivPhi q11 s t -
        2 * a₀ ^ 2 * (s ^ 4 - 1) * pderivY q12 s t -
        8 * a₀ ^ 2 * s * q12 s t +
        ((n : ℝ) + 1) * (s ^ 2 + 1) * hpn s t = 0 := by
      have hden : 2 * a₀ ^ 2 * (s ^ 2 + 1) ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) ha2) (pow_ne_zero 2 hs1p)
      have hmul := (div_eq_zero_iff.mp h0).resolve_right hden
      exact (mul_eq_zero.mp hmul).resolve_left hn_ne
    field_simp [hs1p]
    linear_combination hnum0
  -- Key pointwise identity on `Ioo (-1) 1 × ℝ`:
  -- `2 (1 - y²) R22 = Op₁(q11, q12)` and `(1 + y²) R23 = Op₁(q12, -q11)`.
  have hT11 : ∀ {y : ℝ}, y ∈ Ioo a₁ b₁ → ∀ φ : ℝ,
      2 * (1 - y ^ 2) * nhekPalatini2D n B 2 2 y φ =
        nhekUnrotatedSpin2Op1 n q11 q12 y φ := by
    intro y hy φ
    have h1p' : y ^ 2 + 1 ≠ 0 := by positivity
    have h1y' : y ^ 2 - 1 ≠ 0 := by nlinarith [(hsub hy).1, (hsub hy).2]
    have hd_hyn : ((n : ℝ) + 1) * pderivY hyn y φ =
        2 * a₀ ^ 2 * (n : ℝ) * pderivY q12 y φ -
        (2 * a₀ ^ 2 * y * pderivY q11 y φ + a₀ ^ 2 * (y ^ 2 + 1) * pderivY (pderivY q11) y φ) +
        (((2 * a₀ ^ 2 * y * (y ^ 2 + 1) * (y ^ 2 - 3)) / (2 * (y ^ 2 - 1) ^ 2)) *
          pderivPhi q12 y φ +
         (a₀ ^ 2 * (y ^ 2 + 1) ^ 2 / (2 * (y ^ 2 - 1))) * pderivY (pderivPhi q12) y φ) -
        (((-4 * a₀ ^ 2 * (y ^ 2 + 1)) / (y ^ 2 - 1) ^ 2) * q11 y φ +
         (4 * a₀ ^ 2 * y / (y ^ 2 - 1)) * pderivY q11 y φ) := by
      have hlhs : ((n : ℝ) + 1) * pderivY hyn y φ =
          deriv (fun s => ((n : ℝ) + 1) * hyn s φ) y :=
        (((hasDerivAt_pderivY hhyn y φ).const_mul ((n : ℝ) + 1)).deriv).symm
      rw [hlhs]
      have hev : (fun s => ((n : ℝ) + 1) * hyn s φ) =ᶠ[nhds y]
          (fun s => 2 * a₀ ^ 2 * (n : ℝ) * q12 s φ -
            a₀ ^ 2 * (s ^ 2 + 1) * pderivY q11 s φ +
            (a₀ ^ 2 * (s ^ 2 + 1) ^ 2 / (2 * (s ^ 2 - 1))) * pderivPhi q12 s φ -
            (4 * a₀ ^ 2 * s / (s ^ 2 - 1)) * q11 s φ) := by
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with s hs
        exact hhyn_eq hs φ
      rw [hev.deriv_eq]
      have hd1 := (hasDerivAt_pderivY hq12 y φ).const_mul (2 * a₀ ^ 2 * (n : ℝ))
      have hp1 : HasDerivAt (fun s : ℝ => a₀ ^ 2 * (s ^ 2 + 1)) (2 * a₀ ^ 2 * y) y := by
        convert (((hasDerivAt_pow 2 y).add_const (1 : ℝ)).const_mul (a₀ ^ 2)) using 1; ring
      have hd2 := hp1.fun_mul (hasDerivAt_pderivY (isSmooth2D_pderivY hq11) y φ)
      have hr1 : HasDerivAt (fun s : ℝ => a₀ ^ 2 * (s ^ 2 + 1) ^ 2 / (2 * (s ^ 2 - 1)))
          ((2 * a₀ ^ 2 * y * (y ^ 2 + 1) * (y ^ 2 - 3)) / (2 * (y ^ 2 - 1) ^ 2)) y := by
        have hn1 : HasDerivAt (fun s : ℝ => a₀ ^ 2 * (s ^ 2 + 1) ^ 2)
            (4 * a₀ ^ 2 * y * (y ^ 2 + 1)) y := by
          have hb : HasDerivAt (fun s : ℝ => s ^ 2 + 1) (2 * y) y := by
            convert ((hasDerivAt_pow 2 y).add_const (1 : ℝ)) using 1; ring
          convert (hb.fun_pow 2).const_mul (a₀ ^ 2) using 1; simp; ring
        have hdn : HasDerivAt (fun s : ℝ => 2 * (s ^ 2 - 1)) (4 * y) y := by
          convert (((hasDerivAt_pow 2 y).sub_const (1 : ℝ)).const_mul (2 : ℝ)) using 1; ring
        convert hn1.div hdn (mul_ne_zero two_ne_zero h1y') using 1
        field_simp [h1y']; ring
      have hd3 := hr1.fun_mul (hasDerivAt_pderivY (isSmooth2D_pderivPhi hq12) y φ)
      have hr2 : HasDerivAt (fun s : ℝ => 4 * a₀ ^ 2 * s / (s ^ 2 - 1))
          ((-4 * a₀ ^ 2 * (y ^ 2 + 1)) / (y ^ 2 - 1) ^ 2) y := by
        have hn1 : HasDerivAt (fun s : ℝ => 4 * a₀ ^ 2 * s) (4 * a₀ ^ 2) y := by
          simpa using (hasDerivAt_id y).const_mul (4 * a₀ ^ 2)
        have hdn : HasDerivAt (fun s : ℝ => s ^ 2 - 1) (2 * y) y := by
          convert ((hasDerivAt_pow 2 y).sub_const (1 : ℝ)) using 1; ring
        convert hn1.div hdn h1y' using 1
        field_simp [h1y']; ring
      have hd4 := hr2.fun_mul (hasDerivAt_pderivY hq11 y φ)
      exact (((hd1.fun_sub hd2).fun_add hd3).fun_sub hd4).deriv
    dsimp only [B]
    rw [nhekPalatini2D_tf_22 ha₀ n hfn hhyn hhpn hq11 hq12 (hsub hy) φ]
    unfold nhekUnrotatedSpin2Op1
    have hrw1 : 2 * ((n : ℝ) + 1) * (y ^ 2 - 1) / (a₀ ^ 2 * (y ^ 2 + 1)) * pderivY hyn y φ =
        (2 * (y ^ 2 - 1) / (a₀ ^ 2 * (y ^ 2 + 1))) * (((n : ℝ) + 1) * pderivY hyn y φ) := by ring
    have hrw2 : 4 * y * ((n : ℝ) + 1) / (a₀ ^ 2 * (y ^ 2 + 1) ^ 2) * hyn y φ =
        (4 * y / (a₀ ^ 2 * (y ^ 2 + 1) ^ 2)) * (((n : ℝ) + 1) * hyn y φ) := by ring
    rw [hrw1, hrw2, hd_hyn, hhyn_eq hy φ]
    generalize hP : y ^ 2 + 1 = P at h1p' ⊢
    have hP' : 1 + y ^ 2 = P := by linarith
    rw [hP']
    generalize hM : y ^ 2 - 1 = M at h1y' ⊢
    have hM' : 1 - y ^ 2 = -M := by linarith
    have hM4 : y ^ 4 + 1 = M * P + 2 := by nlinarith [hP, hM]
    have hM4' : 1 + y ^ 4 = M * P + 2 := by linarith
    have hM3 : y ^ 2 - 3 = M - 2 := by linarith
    have hM3' : 3 - y ^ 2 = 2 - M := by linarith
    have hP3 : y ^ 2 + 3 = P + 2 := by linarith
    rw [hM', hM4', hM3, hM3', hP3]
    field_simp [ha2, h1p', h1y']
    subst hP hM
    ring
  have hT12 : ∀ {y : ℝ}, y ∈ Ioo a₁ b₁ → ∀ φ : ℝ,
      (1 + y ^ 2) * nhekPalatini2D n B 2 3 y φ =
        nhekUnrotatedSpin2Op1 n q12 (fun s t => -q11 s t) y φ := by
    intro y hy φ
    have h1p' : y ^ 2 + 1 ≠ 0 := by positivity
    have h1y' : y ^ 2 - 1 ≠ 0 := by nlinarith [(hsub hy).1, (hsub hy).2]
    have hp_hyn : ((n : ℝ) + 1) * pderivPhi hyn y φ =
        2 * a₀ ^ 2 * (n : ℝ) * pderivPhi q12 y φ -
        a₀ ^ 2 * (y ^ 2 + 1) * pderivY (pderivPhi q11) y φ +
        (a₀ ^ 2 * (y ^ 2 + 1) ^ 2 / (2 * (y ^ 2 - 1))) * pderivPhi (pderivPhi q12) y φ -
        (4 * a₀ ^ 2 * y / (y ^ 2 - 1)) * pderivPhi q11 y φ := by
      have hlhs : ((n : ℝ) + 1) * pderivPhi hyn y φ =
          deriv (fun t => ((n : ℝ) + 1) * hyn y t) φ :=
        (((hasDerivAt_pderivPhi hhyn y φ).const_mul ((n : ℝ) + 1)).deriv).symm
      rw [hlhs, funext fun t => hhyn_eq hy t]
      have hd1 := (hasDerivAt_pderivPhi hq12 y φ).const_mul (2 * a₀ ^ 2 * (n : ℝ))
      have hd2 := (hasDerivAt_pderivPhi (isSmooth2D_pderivY hq11) y φ).const_mul
        (a₀ ^ 2 * (y ^ 2 + 1))
      have hd3 := (hasDerivAt_pderivPhi (isSmooth2D_pderivPhi hq12) y φ).const_mul
        (a₀ ^ 2 * (y ^ 2 + 1) ^ 2 / (2 * (y ^ 2 - 1)))
      have hd4 := (hasDerivAt_pderivPhi hq11 y φ).const_mul (4 * a₀ ^ 2 * y / (y ^ 2 - 1))
      rw [(((hd1.fun_sub hd2).fun_add hd3).fun_sub hd4).deriv, pderivY_pderivPhi_comm hq11 y φ]
    have hd_hpn : ((n : ℝ) + 1) * pderivY hpn y φ =
        ((16 * a₀ ^ 2 * (n : ℝ) * y / (y ^ 2 + 1) ^ 2) * q11 y φ +
         (4 * a₀ ^ 2 * (n : ℝ) * (y ^ 2 - 1) / (y ^ 2 + 1)) * pderivY q11 y φ) +
        (2 * a₀ ^ 2 * y * pderivPhi q11 y φ +
         a₀ ^ 2 * (y ^ 2 + 1) * pderivY (pderivPhi q11) y φ) +
        (4 * a₀ ^ 2 * y * pderivY q12 y φ +
         2 * a₀ ^ 2 * (y ^ 2 - 1) * pderivY (pderivY q12) y φ) +
        (((8 * a₀ ^ 2 * (1 - y ^ 2)) / (y ^ 2 + 1) ^ 2) * q12 y φ +
         (8 * a₀ ^ 2 * y / (y ^ 2 + 1)) * pderivY q12 y φ) := by
      have hlhs : ((n : ℝ) + 1) * pderivY hpn y φ =
          deriv (fun s => ((n : ℝ) + 1) * hpn s φ) y :=
        (((hasDerivAt_pderivY hhpn y φ).const_mul ((n : ℝ) + 1)).deriv).symm
      rw [hlhs]
      have hev : (fun s => ((n : ℝ) + 1) * hpn s φ) =ᶠ[nhds y]
          (fun s => (4 * a₀ ^ 2 * (n : ℝ) * (s ^ 2 - 1) / (s ^ 2 + 1)) * q11 s φ +
            a₀ ^ 2 * (s ^ 2 + 1) * pderivPhi q11 s φ +
            2 * a₀ ^ 2 * (s ^ 2 - 1) * pderivY q12 s φ +
            (8 * a₀ ^ 2 * s / (s ^ 2 + 1)) * q12 s φ) := by
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with s hs
        exact hhpn_eq hs φ
      rw [hev.deriv_eq]
      have hr1 : HasDerivAt (fun s : ℝ => 4 * a₀ ^ 2 * (n : ℝ) * (s ^ 2 - 1) / (s ^ 2 + 1))
          (16 * a₀ ^ 2 * (n : ℝ) * y / (y ^ 2 + 1) ^ 2) y := by
        have hn1 : HasDerivAt (fun s : ℝ => 4 * a₀ ^ 2 * (n : ℝ) * (s ^ 2 - 1))
            (8 * a₀ ^ 2 * (n : ℝ) * y) y := by
          convert (((hasDerivAt_pow 2 y).sub_const (1 : ℝ)).const_mul
            (4 * a₀ ^ 2 * (n : ℝ))) using 1; ring
        have hdn : HasDerivAt (fun s : ℝ => s ^ 2 + 1) (2 * y) y := by
          convert ((hasDerivAt_pow 2 y).add_const (1 : ℝ)) using 1; ring
        convert hn1.div hdn h1p' using 1
        field_simp [h1p']; ring
      have hd1 := hr1.fun_mul (hasDerivAt_pderivY hq11 y φ)
      have hp1 : HasDerivAt (fun s : ℝ => a₀ ^ 2 * (s ^ 2 + 1)) (2 * a₀ ^ 2 * y) y := by
        convert (((hasDerivAt_pow 2 y).add_const (1 : ℝ)).const_mul (a₀ ^ 2)) using 1; ring
      have hd2 := hp1.fun_mul (hasDerivAt_pderivY (isSmooth2D_pderivPhi hq11) y φ)
      have hp2 : HasDerivAt (fun s : ℝ => 2 * a₀ ^ 2 * (s ^ 2 - 1)) (4 * a₀ ^ 2 * y) y := by
        convert (((hasDerivAt_pow 2 y).sub_const (1 : ℝ)).const_mul (2 * a₀ ^ 2)) using 1; ring
      have hd3 := hp2.fun_mul (hasDerivAt_pderivY (isSmooth2D_pderivY hq12) y φ)
      have hr2 : HasDerivAt (fun s : ℝ => 8 * a₀ ^ 2 * s / (s ^ 2 + 1))
          ((8 * a₀ ^ 2 * (1 - y ^ 2)) / (y ^ 2 + 1) ^ 2) y := by
        have hn1 : HasDerivAt (fun s : ℝ => 8 * a₀ ^ 2 * s) (8 * a₀ ^ 2) y := by
          simpa using (hasDerivAt_id y).const_mul (8 * a₀ ^ 2)
        have hdn : HasDerivAt (fun s : ℝ => s ^ 2 + 1) (2 * y) y := by
          convert ((hasDerivAt_pow 2 y).add_const (1 : ℝ)) using 1; ring
        convert hn1.div hdn h1p' using 1
        field_simp [h1p']; ring
      have hd4 := hr2.fun_mul (hasDerivAt_pderivY hq12 y φ)
      exact (((hd1.fun_add hd2).fun_add hd3).fun_add hd4).deriv
    have hny1 : pderivY (fun s t => -q11 s t) y φ = -pderivY q11 y φ :=
      ((hasDerivAt_pderivY hq11 y φ).fun_neg).deriv
    have hnp1 : pderivPhi (fun s t => -q11 s t) y φ = -pderivPhi q11 y φ :=
      ((hasDerivAt_pderivPhi hq11 y φ).fun_neg).deriv
    dsimp only [B]
    rw [nhekPalatini2D_tf_23 ha₀ n hfn hhyn hhpn hq11 hq12 (hsub hy) φ]
    unfold nhekUnrotatedSpin2Op1
    rw [hny1, hnp1]
    have hrw1 : ((n : ℝ) + 1) / (2 * a₀ ^ 2) * pderivPhi hyn y φ =
        (1 / (2 * a₀ ^ 2)) * (((n : ℝ) + 1) * pderivPhi hyn y φ) := by ring
    have hrw2 : 2 * ((n : ℝ) + 1) * (y ^ 2 - 1) / (a₀ ^ 2 * (y ^ 2 + 1) ^ 2) * hyn y φ =
        (2 * (y ^ 2 - 1) / (a₀ ^ 2 * (y ^ 2 + 1) ^ 2)) * (((n : ℝ) + 1) * hyn y φ) := by ring
    have hrw3 : ((n : ℝ) + 1) / (2 * a₀ ^ 2) * pderivY hpn y φ =
        (1 / (2 * a₀ ^ 2)) * (((n : ℝ) + 1) * pderivY hpn y φ) := by ring
    have hrw4 : 2 * y * ((n : ℝ) + 1) / (a₀ ^ 2 * (y ^ 2 - 1) * (y ^ 2 + 1)) * hpn y φ =
        (2 * y / (a₀ ^ 2 * (y ^ 2 - 1) * (y ^ 2 + 1))) * (((n : ℝ) + 1) * hpn y φ) := by ring
    rw [hrw1, hrw2, hrw3, hrw4, hp_hyn, hhyn_eq hy φ, hd_hpn, hhpn_eq hy φ]
    generalize hP : y ^ 2 + 1 = P at h1p' ⊢
    have hP' : 1 + y ^ 2 = P := by linarith
    try rw [hP']
    generalize hM : y ^ 2 - 1 = M at h1y' ⊢
    have hM' : 1 - y ^ 2 = -M := by linarith
    have hM4' : 1 + y ^ 4 = M * P + 2 := by nlinarith [hP, hM]
    have hM3' : 3 - y ^ 2 = 2 - M := by linarith
    have hMP : (n : ℝ) * P ^ 2 + 4 * y ^ 2 - 4 = (n : ℝ) * P ^ 2 + 4 * M := by linarith
    rw [hM', hM4', hM3', hMP]
    field_simp [ha2, h1p', h1y']
    subst hP hM
    ring
  -- Combine `hT11` and `hT12` with the invertible `SO(2)` rotation:
  constructor
  · intro h22_23 y hy φ
    have hrot1 := nhekUnrotatedSpin2Op1_rotation_1 n hw₁ hw₂ (hsub hy) φ
    have hrot2 := nhekUnrotatedSpin2Op1_rotation_2 n hw₁ hw₂ (hsub hy) φ
    dsimp only at hrot1 hrot2
    rw [← hq11_eq, ← hq12_eq, ← hT11 hy φ, ← hT12 hy φ,
        (h22_23 y hy φ).1, (h22_23 y hy φ).2] at hrot1 hrot2
    unfold nhekTransverseSpin2Op
    rw [← hrot1, ← hrot2]
    ext <;> simp
  · intro hspin y hy φ
    have h1p : 1 + y ^ 2 ≠ 0 := by positivity
    have h1y : 1 - y ^ 2 ≠ 0 := by nlinarith [(hsub hy).1, (hsub hy).2]
    have hrot1 := nhekUnrotatedSpin2Op1_rotation_1 n hw₁ hw₂ (hsub hy) φ
    have hrot2 := nhekUnrotatedSpin2Op1_rotation_2 n hw₁ hw₂ (hsub hy) φ
    dsimp only at hrot1 hrot2
    rw [← hq11_eq, ← hq12_eq, ← hT11 hy φ, ← hT12 hy φ] at hrot1 hrot2
    have hL1 : nhekTransverseSpin2Op1 n w₁ w₂ y φ = 0 := congr_arg Prod.fst (hspin y hy φ)
    have hL2 : nhekTransverseSpin2Op2 n w₁ w₂ y φ = 0 := congr_arg Prod.snd (hspin y hy φ)
    rw [hL1] at hrot1
    rw [hL2] at hrot2
    set X1 := 2 * (1 - y ^ 2) * nhekPalatini2D n B 2 2 y φ
    set X2 := (1 + y ^ 2) * nhekPalatini2D n B 2 3 y φ
    have he1 : (1 - y ^ 2) * X1 + 2 * y * X2 = 0 := (div_eq_zero_iff.mp hrot1).resolve_right h1p
    have he2 : -2 * y * X1 + (1 - y ^ 2) * X2 = 0 := (div_eq_zero_iff.mp hrot2).resolve_right h1p
    have hdet : (1 + y ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 h1p
    have hX1_mul : (1 + y ^ 2) ^ 2 * X1 = 0 := by
      linear_combination (1 - y ^ 2) * he1 - 2 * y * he2
    have hX2_mul : (1 + y ^ 2) ^ 2 * X2 = 0 := by
      linear_combination 2 * y * he1 + (1 - y ^ 2) * he2
    have hX1 : X1 = 0 := (mul_eq_zero.mp hX1_mul).resolve_left hdet
    have hX2 : X2 = 0 := (mul_eq_zero.mp hX2_mul).resolve_left hdet
    exact ⟨(mul_eq_zero.mp hX1).resolve_left (mul_ne_zero two_ne_zero h1y),
           (mul_eq_zero.mp hX2).resolve_left h1p⟩


/-- **Equivalence between trace-free `(2, 2), (2, 3)` linearized Ricci components and
`nhekTransverseSpin2Op`** whenever `(1, 2)` and `(1, 3)` vanish on `(-1, 1) × ℝ` (`n ≥ 1`). -/
theorem nhekPalatini2D_tf_spin2Op_iff {a₀ : ℝ} (ha₀ : 0 < a₀) {n : ℕ} (hn : 1 ≤ n)
    {fn hyn hpn q11 q12 : ℝ → ℝ → ℝ}
    (hfn : IsSmooth2D fn) (hhyn : IsSmooth2D hyn) (hhpn : IsSmooth2D hpn)
    (hq11 : IsSmooth2D q11) (hq12 : IsSmooth2D q12)
    (h12 : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
      nhekPalatini2D n (nhekLinChristoffel2D a₀ n fn hyn hpn (fun _ _ => 0) q11 q12) 1 2 y φ = 0)
    (h13 : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
      nhekPalatini2D n (nhekLinChristoffel2D a₀ n fn hyn hpn (fun _ _ => 0) q11 q12) 1 3 y φ = 0) :
    (∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
      nhekPalatini2D n (nhekLinChristoffel2D a₀ n fn hyn hpn (fun _ _ => 0) q11 q12) 2 2 y φ = 0 ∧
      nhekPalatini2D n (nhekLinChristoffel2D a₀ n fn hyn hpn (fun _ _ => 0) q11 q12) 2 3 y φ = 0) ↔
    (∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
      nhekTransverseSpin2Op n (nhekSpin2RotW1 q11 q12) (nhekSpin2RotW2 q11 q12) y φ = (0, 0)) :=
  nhekPalatini2D_tf_spin2Op_iff_Ioo (le_refl (-1)) (le_refl 1) ha₀ hn hfn hhyn hhpn hq11 hq12
    h12 h13

end TruthMines.BlackHoleUniqueness
