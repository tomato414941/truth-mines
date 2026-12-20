module

public import TruthMines.BlackHoleUniqueness.NHEKTransverse

/-!
# Globally smooth 4D spin-2 NHEK vacuum eigenmodes and all-order non-axisymmetric classification

This module completes Main Theorem 1 by:
1. Proving symmetry `nhekPalatini2D_tf_symm` of all trace-free (`τ = 0`) 2D linearized Ricci
   components around 4D NHEK, evaluating the remaining 5 axisymmetric components
   `(0, 0), (0, 1), (0, 2), (0, 3), (3, 3)`, and proving the 4 linearized contracted Bianchi
   identities (`nhekAxisymRicciCoeff_zero_of_primary`) showing that vanishing of the 5 primary
   components `(0, 1), (1, 2), (1, 3), (2, 2), (2, 3)` on `(-1, 1)` implies vanishing of all 16
   components `(μ, ν) ∈ Fin 4 × Fin 4`.
2. Constructing the globally pole-smooth 2-parameter family `nhekSpin2EigenPert4 a₀ n c₁ c₂` and
   proving `linearizedRicci4_nhekSpin2EigenPert4_eq_zero`: for every `a₀ > 0`, `n ≥ 2`, and
   `(c₁, c₂) ∈ ℝ²`, all 16 components of `linearizedRicci4 (nhekMetric4 a₀)` vanish identically on
   `nhekDomain4` (including across `{r = 0}`).
3. Proving the two flagship non-axisymmetric classification theorems:
   - **`nhek_transverse_n1_rigidity`**: at `n = 1`, every smooth `2π`-periodic trace-fixed
     (`τ₁ = 0`) non-axisymmetric transverse vacuum deformation vanishes identically (`iff`).
   - **`nhek_transverse_higher_order_classification`** and **`nhekSpin2EigenPert4_unique`**: at
     every order `n ≥ 2`, without assuming axisymmetry, `τ_n = 0`, or pole boundary conditions, a
     smooth `2π`-periodic transverse deformation solves all 16 components of
     `linearizedRicci4 (nhekMetric4 a₀) H = 0` on `nhekDomain4` if and only if `τ_n = 0` and there
     exist unique `(c₁, c₂) ∈ ℝ²` matching `nhekSpin2EigenPert4 a₀ n c₁ c₂`.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix Polynomial Set Topology
open scoped ContDiff

namespace TruthMines.BlackHoleUniqueness

/-! ### 1. Trace-free index symmetry and 1D rational derivative helpers -/

lemma nhekLinChristoffel2D_symm (a₀ : ℝ) (n : ℕ)
    (fn hyn hpn tau q11 q12 : ℝ → ℝ → ℝ) (σ μ ν : Fin 4) (y φ : ℝ) :
    nhekLinChristoffel2D a₀ n fn hyn hpn tau q11 q12 σ μ ν y φ =
      nhekLinChristoffel2D a₀ n fn hyn hpn tau q11 q12 σ ν μ y φ := by
  have hpert_symm : ∀ p q : Fin 4,
      nhekPert2D a₀ fn hyn hpn tau q11 q12 p q = nhekPert2D a₀ fn hyn hpn tau q11 q12 q p := by
    intro p q; ext s t
    revert p q
    refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp [nhekPert2D]
  have hdpert_symm : ∀ u p q : Fin 4,
      nhekDPert2D a₀ n fn hyn hpn tau q11 q12 u p q y φ =
        nhekDPert2D a₀ n fn hyn hpn tau q11 q12 u q p y φ := by
    intro u p q
    unfold nhekDPert2D
    rw [hpert_symm p q, add_comm (nhekWeight p) (nhekWeight q)]
  have hkos_pert_symm : ∀ ρ : Fin 4,
      nhekKoszulPert2D a₀ n fn hyn hpn tau q11 q12 μ ν ρ y φ =
        nhekKoszulPert2D a₀ n fn hyn hpn tau q11 q12 ν μ ρ y φ := by
    intro ρ
    unfold nhekKoszulPert2D
    rw [hdpert_symm ρ μ ν]
    ring
  have hdg0_symm : ∀ u p q : Fin 4, nhekDG0_1D a₀ y u p q = nhekDG0_1D a₀ y u q p := by
    intro u p q
    revert u p q
    refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> rfl
  have hkos_g0_symm : ∀ ρ : Fin 4,
      nhekKoszulG0_1D a₀ y μ ν ρ = nhekKoszulG0_1D a₀ y ν μ ρ := by
    intro ρ
    unfold nhekKoszulG0_1D
    rw [hdg0_symm ρ μ ν]
    ring
  unfold nhekLinChristoffel2D
  simp only [hkos_pert_symm, hkos_g0_symm]

lemma nhekChristoffel1D_symm (y : ℝ) (σ μ ν : Fin 4) :
    nhekChristoffel1D y σ μ ν = nhekChristoffel1D y σ ν μ := by
  revert σ μ ν
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    refine forall_fin4 ?_ ?_ ?_ ?_ <;> rfl

/-- Trace-free (`τ = 0`) symmetry `R_{μν} = R_{νμ}` of `nhekPalatini2D`. -/
lemma nhekPalatini2D_tf_symm {a₀ : ℝ} (ha₀ : 0 < a₀) (n : ℕ)
    {fn hyn hpn q11 q12 : ℝ → ℝ → ℝ}
    (hfn : IsSmooth2D fn) (hhyn : IsSmooth2D hyn) (hhpn : IsSmooth2D hpn)
    (hq11 : IsSmooth2D q11) (hq12 : IsSmooth2D q12)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ : ℝ) (μ ν : Fin 4) :
    nhekPalatini2D n (nhekLinChristoffel2D a₀ n fn hyn hpn (fun _ _ => 0) q11 q12) μ ν y φ =
      nhekPalatini2D n (nhekLinChristoffel2D a₀ n fn hyn hpn (fun _ _ => 0) q11 q12) ν μ y φ := by
  let B := nhekLinChristoffel2D a₀ n fn hyn hpn (fun _ _ => 0) q11 q12
  have hB_eq : ∀ σ : Fin 4, B σ ν μ = B σ μ ν := fun σ => by
    ext s t; exact nhekLinChristoffel2D_symm a₀ n fn hyn hpn (fun _ _ => 0) q11 q12 σ ν μ s t
  have htr1 := sum_traceTerm_nhekLinChristoffel2D_tf_zero ha₀ n hfn hhyn hhpn hq11 hq12 hy φ μ ν
  have htr2 := sum_traceTerm_nhekLinChristoffel2D_tf_zero ha₀ n hfn hhyn hhpn hq11 hq12 hy φ ν μ
  unfold nhekPalatini2D
  rw [htr1, htr2, sub_zero, sub_zero]
  change (((n : ℝ) + ((nhekWeight ν + nhekWeight μ + 1 : ℤ) : ℝ)) * B 1 ν μ y φ +
      pderivY (B 2 ν μ) y φ + pderivPhi (B 3 ν μ) y φ) +
    (∑ σ : Fin 4, ∑ lam : Fin 4,
      (B σ σ lam y φ * nhekChristoffel1D y lam ν μ +
       nhekChristoffel1D y σ σ lam * B lam ν μ y φ -
       B σ ν lam y φ * nhekChristoffel1D y lam σ μ -
       nhekChristoffel1D y σ ν lam * B lam σ μ y φ)) =
    (((n : ℝ) + ((nhekWeight μ + nhekWeight ν + 1 : ℤ) : ℝ)) * B 1 μ ν y φ +
      pderivY (B 2 μ ν) y φ + pderivPhi (B 3 μ ν) y φ) +
    (∑ σ : Fin 4, ∑ lam : Fin 4,
      (B σ σ lam y φ * nhekChristoffel1D y lam μ ν +
       nhekChristoffel1D y σ σ lam * B lam μ ν y φ -
       B σ μ lam y φ * nhekChristoffel1D y lam σ ν -
       nhekChristoffel1D y σ μ lam * B lam σ ν y φ))
  rw [hB_eq 1, hB_eq 2, hB_eq 3, add_comm (nhekWeight ν) (nhekWeight μ)]
  congr 1
  have hB_symm : ∀ σ a b : Fin 4, B σ a b y φ = B σ b a y φ := fun σ a b =>
    nhekLinChristoffel2D_symm a₀ n fn hyn hpn (fun _ _ => 0) q11 q12 σ a b y φ
  have hsum12 :
      (∑ σ : Fin 4, ∑ lam : Fin 4,
        (B σ σ lam y φ * nhekChristoffel1D y lam ν μ +
         nhekChristoffel1D y σ σ lam * B lam ν μ y φ)) =
      (∑ σ : Fin 4, ∑ lam : Fin 4,
        (B σ σ lam y φ * nhekChristoffel1D y lam μ ν +
         nhekChristoffel1D y σ σ lam * B lam μ ν y φ)) := by
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun lam _ => ?_
    rw [nhekChristoffel1D_symm y lam ν μ, hB_symm lam ν μ]
  have hsum34 :
      (∑ σ : Fin 4, ∑ lam : Fin 4,
        (B σ ν lam y φ * nhekChristoffel1D y lam σ μ +
         nhekChristoffel1D y σ ν lam * B lam σ μ y φ)) =
      (∑ σ : Fin 4, ∑ lam : Fin 4,
        (B σ μ lam y φ * nhekChristoffel1D y lam σ ν +
         nhekChristoffel1D y σ μ lam * B lam σ ν y φ)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun lam _ => ?_
    rw [hB_symm lam ν σ, nhekChristoffel1D_symm y σ lam μ,
        nhekChristoffel1D_symm y lam ν σ, hB_symm σ lam μ]
    ring
  have hsplit : ∀ (f g : Fin 4 → Fin 4 → ℝ),
      (∑ σ : Fin 4, ∑ lam : Fin 4, (f σ lam - g σ lam)) =
        (∑ σ : Fin 4, ∑ lam : Fin 4, f σ lam) - (∑ σ : Fin 4, ∑ lam : Fin 4, g σ lam) := by
    intro f g
    simp_rw [Finset.sum_sub_distrib]
  have hrwL :
      (∑ σ : Fin 4, ∑ lam : Fin 4,
        (B σ σ lam y φ * nhekChristoffel1D y lam ν μ +
         nhekChristoffel1D y σ σ lam * B lam ν μ y φ -
         B σ ν lam y φ * nhekChristoffel1D y lam σ μ -
         nhekChristoffel1D y σ ν lam * B lam σ μ y φ)) =
      (∑ σ : Fin 4, ∑ lam : Fin 4,
        (B σ σ lam y φ * nhekChristoffel1D y lam ν μ +
         nhekChristoffel1D y σ σ lam * B lam ν μ y φ)) -
      (∑ σ : Fin 4, ∑ lam : Fin 4,
        (B σ ν lam y φ * nhekChristoffel1D y lam σ μ +
         nhekChristoffel1D y σ ν lam * B lam σ μ y φ)) := by
    rw [← hsplit]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun lam _ => by ring
  have hrwR :
      (∑ σ : Fin 4, ∑ lam : Fin 4,
        (B σ σ lam y φ * nhekChristoffel1D y lam μ ν +
         nhekChristoffel1D y σ σ lam * B lam μ ν y φ -
         B σ μ lam y φ * nhekChristoffel1D y lam σ ν -
         nhekChristoffel1D y σ μ lam * B lam σ ν y φ)) =
      (∑ σ : Fin 4, ∑ lam : Fin 4,
        (B σ σ lam y φ * nhekChristoffel1D y lam μ ν +
         nhekChristoffel1D y σ σ lam * B lam μ ν y φ)) -
      (∑ σ : Fin 4, ∑ lam : Fin 4,
        (B σ μ lam y φ * nhekChristoffel1D y lam σ ν +
         nhekChristoffel1D y σ μ lam * B lam σ ν y φ)) := by
    rw [← hsplit]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun lam _ => by ring
  rw [hrwL, hrwR, hsum12, hsum34]

lemma hasDerivAt_div_sq_add_one_pow {N : ℝ → ℝ} {N' : ℝ} (k : ℕ) (y : ℝ)
    (hN : HasDerivAt N N' y) :
    HasDerivAt (fun s => N s / (s ^ 2 + 1) ^ k)
      ((N' * (y ^ 2 + 1) - 2 * (k : ℝ) * y * N y) / (y ^ 2 + 1) ^ (k + 1)) y := by
  have h1p : y ^ 2 + 1 ≠ 0 := by positivity
  have hbase : HasDerivAt (fun s : ℝ => s ^ 2 + 1) (2 * y) y := by
    convert ((hasDerivAt_pow 2 y).add_const (1 : ℝ)) using 1; ring
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hval : (N' * (y ^ 2 + 1) - 2 * ((0 : ℕ) : ℝ) * y * N y) / (y ^ 2 + 1) ^ (0 + 1) = N' := by
      field_simp [h1p]; ring
    rw [hval]
    simpa [pow_zero] using hN.div_const (1 : ℝ)
  · have hden : HasDerivAt (fun s : ℝ => (s ^ 2 + 1) ^ k)
        ((k : ℝ) * (y ^ 2 + 1) ^ (k - 1) * (2 * y)) y := hbase.fun_pow k
    convert hN.div hden (pow_ne_zero k h1p) using 1
    have hpow : (y ^ 2 + 1) ^ k = (y ^ 2 + 1) ^ (k - 1) * (y ^ 2 + 1) := by
      rw [← pow_succ]; congr 1; omega
    have hpow1 : (y ^ 2 + 1) ^ (k + 1) = (y ^ 2 + 1) ^ k * (y ^ 2 + 1) := pow_succ _ k
    rw [div_eq_div_iff (pow_ne_zero (k + 1) h1p) (pow_ne_zero 2 (pow_ne_zero k h1p)),
        hpow1, hpow]
    ring

lemma hasDerivAt_div_sq_sub_one_mul_sq_add_one_pow {N : ℝ → ℝ} {N' : ℝ} (k : ℕ)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (hN : HasDerivAt N N' y) :
    HasDerivAt (fun s => N s / ((s ^ 2 - 1) * (s ^ 2 + 1) ^ k))
      ((N' * (y ^ 2 - 1) * (y ^ 2 + 1) -
        N y * (2 * y * (y ^ 2 + 1) + 2 * (k : ℝ) * y * (y ^ 2 - 1))) /
        ((y ^ 2 - 1) ^ 2 * (y ^ 2 + 1) ^ (k + 1))) y := by
  have h1p : y ^ 2 + 1 ≠ 0 := by positivity
  have h1y : y ^ 2 - 1 ≠ 0 := by nlinarith [hy.1, hy.2]
  have hsub : HasDerivAt (fun s : ℝ => s ^ 2 - 1) (2 * y) y := by
    convert ((hasDerivAt_pow 2 y).sub_const (1 : ℝ)) using 1; ring
  have hquot1 := hasDerivAt_div_sq_add_one_pow k y hN
  have hEq : (fun s => N s / ((s ^ 2 - 1) * (s ^ 2 + 1) ^ k)) =
      fun s => (N s / (s ^ 2 + 1) ^ k) / (s ^ 2 - 1) := by
    ext s; rw [div_div, mul_comm]
  rw [hEq]
  convert hquot1.div hsub h1y using 1
  have hpow1 : (y ^ 2 + 1) ^ (k + 1) = (y ^ 2 + 1) ^ k * (y ^ 2 + 1) := pow_succ _ k
  rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 h1y) (pow_ne_zero (k + 1) h1p))
      (pow_ne_zero 2 h1y), hpow1]
  field_simp [h1p, h1y]
  ring

lemma isSmooth2D_lift1D {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    IsSmooth2D (fun y _ => g y) :=
  hg.comp contDiff_fst

lemma isPeriodic2Pi_lift1D (g : ℝ → ℝ) :
    IsPeriodic2Pi (fun y _ => g y) := fun _ _ => rfl

@[simp] lemma pderivPhi_lift1D (g : ℝ → ℝ) (y φ : ℝ) :
    pderivPhi (fun s _ => g s) y φ = 0 :=
  deriv_const φ (g y)

@[simp] lemma pderivY_lift1D (g : ℝ → ℝ) (y φ : ℝ) :
    pderivY (fun s _ => g s) y φ = deriv g y := rfl


lemma contDiff_deriv_of_contDiff_top {u : ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv u) :=
  (isSmooth2D_pderivY (isSmooth2D_lift1D hu)).comp
    (contDiff_id.prodMk (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : ℝ => (0 : ℝ)))

lemma hasDerivAt_of_contDiff_top {u : ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (y : ℝ) :
    HasDerivAt u (deriv u y) y :=
  ((hu.differentiable (by simp)) y).hasDerivAt

/-- Degree-8 polynomial template for uniform mechanical 1D product-rule differentiation. -/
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

lemma hasDerivAt_poly8_mul {u : ℝ → ℝ} {u' : ℝ}
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 y : ℝ) (hu : HasDerivAt u u' y) :
    HasDerivAt (fun s => poly8 c0 c1 c2 c3 c4 c5 c6 c7 c8 s * u s)
      (poly8' c1 c2 c3 c4 c5 c6 c7 c8 y * u y + poly8 c0 c1 c2 c3 c4 c5 c6 c7 c8 y * u') y :=
  (hasDerivAt_poly8 c0 c1 c2 c3 c4 c5 c6 c7 c8 y).fun_mul hu

/-! ### 2. Axisymmetric 2D linearized Ricci numerators and contracted Bianchi propagation -/

/-- Axisymmetric trace-free (`τ = 0`) 2D linearized Christoffel tensor lifted from 1D profile
functions `(F, Hy, Hp, Q11, Q12)`. -/
def nhekAxisymB (a₀ : ℝ) (n : ℕ) (F Hy Hp Q11 Q12 : ℝ → ℝ) :
    Fin 4 → Fin 4 → Fin 4 → ℝ → ℝ → ℝ :=
  nhekLinChristoffel2D a₀ n
    (fun y _ => F y) (fun y _ => Hy y) (fun y _ => Hp y) (fun _ _ => 0)
    (fun y _ => Q11 y) (fun y _ => Q12 y)

/-- Axisymmetric trace-free (`τ = 0`) 1D linearized Ricci matrix `(μ, ν) ↦ A_{μν}(y)` evaluated
at `φ = 0` (independent of `φ`). -/
def nhekAxisymRicci (a₀ : ℝ) (n : ℕ) (F Hy Hp Q11 Q12 : ℝ → ℝ)
    (μ ν : Fin 4) (y : ℝ) : ℝ :=
  nhekPalatini2D n (nhekAxisymB a₀ n F Hy Hp Q11 Q12) μ ν y 0

lemma nhekAxisymB_indep_phi (a₀ : ℝ) (n : ℕ) (F Hy Hp Q11 Q12 : ℝ → ℝ)
    (σ α β : Fin 4) (y φ : ℝ) :
    nhekAxisymB a₀ n F Hy Hp Q11 Q12 σ α β y φ =
      nhekAxisymB a₀ n F Hy Hp Q11 Q12 σ α β y 0 := by
  have hp_phi : ∀ a b : Fin 4, ∀ s t : ℝ,
      nhekPert2D a₀ (fun r _ => F r) (fun r _ => Hy r) (fun r _ => Hp r)
        (fun _ _ => 0) (fun r _ => Q11 r) (fun r _ => Q12 r) a b s t =
      nhekPert2D a₀ (fun r _ => F r) (fun r _ => Hy r) (fun r _ => Hp r)
        (fun _ _ => 0) (fun r _ => Q11 r) (fun r _ => Q12 r) a b s 0 := by
    intro a b s t
    revert a b
    refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> rfl
  have hpy : ∀ a b : Fin 4,
      pderivY (nhekPert2D a₀ (fun r _ => F r) (fun r _ => Hy r) (fun r _ => Hp r)
        (fun _ _ => 0) (fun r _ => Q11 r) (fun r _ => Q12 r) a b) y φ =
      pderivY (nhekPert2D a₀ (fun r _ => F r) (fun r _ => Hy r) (fun r _ => Hp r)
        (fun _ _ => 0) (fun r _ => Q11 r) (fun r _ => Q12 r) a b) y 0 := by
    intro a b
    unfold pderivY
    have heq : (fun s => nhekPert2D a₀ (fun r _ => F r) (fun r _ => Hy r) (fun r _ => Hp r)
        (fun _ _ => 0) (fun r _ => Q11 r) (fun r _ => Q12 r) a b s φ) =
      fun s => nhekPert2D a₀ (fun r _ => F r) (fun r _ => Hy r) (fun r _ => Hp r)
        (fun _ _ => 0) (fun r _ => Q11 r) (fun r _ => Q12 r) a b s 0 :=
      funext fun s => hp_phi a b s φ
    rw [heq]
  have hpp : ∀ a b : Fin 4, ∀ t : ℝ,
      pderivPhi (nhekPert2D a₀ (fun r _ => F r) (fun r _ => Hy r) (fun r _ => Hp r)
        (fun _ _ => 0) (fun r _ => Q11 r) (fun r _ => Q12 r) a b) y t = 0 := by
    intro a b t
    unfold pderivPhi
    have heq : (fun u => nhekPert2D a₀ (fun r _ => F r) (fun r _ => Hy r) (fun r _ => Hp r)
        (fun _ _ => 0) (fun r _ => Q11 r) (fun r _ => Q12 r) a b y u) =
      fun _ => nhekPert2D a₀ (fun r _ => F r) (fun r _ => Hy r) (fun r _ => Hp r)
        (fun _ _ => 0) (fun r _ => Q11 r) (fun r _ => Q12 r) a b y 0 :=
      funext fun u => hp_phi a b y u
    rw [heq, deriv_const]
  unfold nhekAxisymB nhekLinChristoffel2D nhekKoszulPert2D nhekDPert2D
  simp only [hp_phi _ _ y φ, hpy, hpp _ _ φ, hpp _ _ 0]

lemma pderivPhi_nhekAxisymB (a₀ : ℝ) (n : ℕ) (F Hy Hp Q11 Q12 : ℝ → ℝ)
    (σ α β : Fin 4) (y φ : ℝ) :
    pderivPhi (nhekAxisymB a₀ n F Hy Hp Q11 Q12 σ α β) y φ = 0 := by
  unfold pderivPhi
  have heq : (fun t => nhekAxisymB a₀ n F Hy Hp Q11 Q12 σ α β y t) =
      fun _ => nhekAxisymB a₀ n F Hy Hp Q11 Q12 σ α β y 0 :=
    funext fun t => nhekAxisymB_indep_phi a₀ n F Hy Hp Q11 Q12 σ α β y t
  rw [heq, deriv_const]

lemma nhekPalatini2D_nhekAxisymB_eq (a₀ : ℝ) (n : ℕ) (F Hy Hp Q11 Q12 : ℝ → ℝ)
    (μ ν : Fin 4) (y φ : ℝ) :
    nhekPalatini2D n (nhekAxisymB a₀ n F Hy Hp Q11 Q12) μ ν y φ =
      nhekAxisymRicci a₀ n F Hy Hp Q11 Q12 μ ν y := by
  let B := nhekAxisymB a₀ n F Hy Hp Q11 Q12
  have hpy : ∀ σ α β : Fin 4, pderivY (B σ α β) y φ = pderivY (B σ α β) y 0 := by
    intro σ α β
    unfold pderivY
    have heq : (fun s => B σ α β s φ) = fun s => B σ α β s 0 :=
      funext fun s => nhekAxisymB_indep_phi a₀ n F Hy Hp Q11 Q12 σ α β s φ
    rw [heq]
  unfold nhekAxisymRicci nhekPalatini2D
  change (((n : ℝ) + ((nhekWeight ν + nhekWeight μ + 1 : ℤ) : ℝ)) * B 1 ν μ y φ +
      pderivY (B 2 ν μ) y φ + pderivPhi (B 3 ν μ) y φ) -
    (∑ σ : Fin 4,
      if ν = 1 then ((n : ℝ) + (nhekWeight μ : ℝ)) * B σ σ μ y φ
      else if ν = 2 then pderivY (B σ σ μ) y φ
      else if ν = 3 then pderivPhi (B σ σ μ) y φ
      else 0) +
    (∑ σ : Fin 4, ∑ lam : Fin 4,
      (B σ σ lam y φ * nhekChristoffel1D y lam ν μ +
       nhekChristoffel1D y σ σ lam * B lam ν μ y φ -
       B σ ν lam y φ * nhekChristoffel1D y lam σ μ -
       nhekChristoffel1D y σ ν lam * B lam σ μ y φ)) =
    (((n : ℝ) + ((nhekWeight ν + nhekWeight μ + 1 : ℤ) : ℝ)) * B 1 ν μ y 0 +
      pderivY (B 2 ν μ) y 0 + pderivPhi (B 3 ν μ) y 0) -
    (∑ σ : Fin 4,
      if ν = 1 then ((n : ℝ) + (nhekWeight μ : ℝ)) * B σ σ μ y 0
      else if ν = 2 then pderivY (B σ σ μ) y 0
      else if ν = 3 then pderivPhi (B σ σ μ) y 0
      else 0) +
    (∑ σ : Fin 4, ∑ lam : Fin 4,
      (B σ σ lam y 0 * nhekChristoffel1D y lam ν μ +
       nhekChristoffel1D y σ σ lam * B lam ν μ y 0 -
       B σ ν lam y 0 * nhekChristoffel1D y lam σ μ -
       nhekChristoffel1D y σ ν lam * B lam σ μ y 0))
  dsimp only [B] at hpy ⊢
  simp only [nhekAxisymB_indep_phi a₀ n F Hy Hp Q11 Q12 _ _ _ y φ, hpy,
    pderivPhi_nhekAxisymB]

/-- Polynomial numerators `N_{ab}(y)` of the 9 nontrivial upper-triangular components of
`nhekAxisymRicci a₀ n F Hy Hp Q11 Q12`. -/
def nhekAxisymNum12 (a₀ : ℝ) (n : ℕ) (Hy Q11 Q12 : ℝ → ℝ) (y : ℝ) : ℝ :=
  a₀ ^ 2 * (n : ℝ) * (y ^ 4 - 1) * deriv Q11 y +
  4 * a₀ ^ 2 * (n : ℝ) * y * Q11 y -
  2 * a₀ ^ 2 * (n : ℝ) ^ 2 * (y ^ 2 - 1) * Q12 y +
  (n : ℝ) * ((n : ℝ) + 1) * (y ^ 2 - 1) * Hy y

def nhekAxisymNum13 (a₀ : ℝ) (n : ℕ) (Hp Q11 Q12 : ℝ → ℝ) (y : ℝ) : ℝ :=
  -2 * a₀ ^ 2 * (n : ℝ) * (y ^ 4 - 1) * deriv Q12 y -
  8 * a₀ ^ 2 * (n : ℝ) * y * Q12 y -
  4 * a₀ ^ 2 * (n : ℝ) ^ 2 * (y ^ 2 - 1) * Q11 y +
  (n : ℝ) * ((n : ℝ) + 1) * (y ^ 2 + 1) * Hp y

def nhekAxisymNum22 (a₀ : ℝ) (n : ℕ) (Hy Q11 Q12 : ℝ → ℝ) (y : ℝ) : ℝ :=
  a₀ ^ 2 * (y ^ 2 - 1) * (y ^ 2 + 1) ^ 2 * deriv (deriv Q11) y +
  2 * a₀ ^ 2 * y * (y ^ 2 + 1) * (y ^ 2 + 3) * deriv Q11 y +
  a₀ ^ 2 * (n : ℝ) * ((n : ℝ) + 1) * (y ^ 2 + 1) ^ 2 * Q11 y -
  4 * a₀ ^ 2 * ((n : ℝ) + 1) * (y ^ 4 - 1) * deriv Q12 y -
  8 * a₀ ^ 2 * ((n : ℝ) + 1) * y * Q12 y +
  2 * ((n : ℝ) + 1) * (y ^ 4 - 1) * deriv Hy y +
  4 * ((n : ℝ) + 1) * y * Hy y

def nhekAxisymNum23 (a₀ : ℝ) (n : ℕ) (Hy Hp Q11 Q12 : ℝ → ℝ) (y : ℝ) : ℝ :=
  -4 * a₀ ^ 2 * ((n : ℝ) + 1) * (y ^ 2 - 1) ^ 2 * (y ^ 2 + 1) * deriv Q11 y -
  2 * a₀ ^ 2 * (y ^ 2 - 1) *
    ((n : ℝ) * ((n : ℝ) + 1) * (y ^ 2 + 1) ^ 2 + 4 * ((n : ℝ) + 1) * (y ^ 2 - 1)) * Q12 y +
  4 * ((n : ℝ) + 1) * (y ^ 2 - 1) ^ 2 * Hy y +
  ((n : ℝ) + 1) * (y ^ 2 - 1) * (y ^ 2 + 1) ^ 2 * deriv Hp y -
  4 * ((n : ℝ) + 1) * y * (y ^ 2 + 1) * Hp y

def nhekAxisymNum01 (a₀ : ℝ) (n : ℕ) (F Hy Hp Q11 Q12 : ℝ → ℝ) (y : ℝ) : ℝ :=
  -2 * a₀ ^ 2 * y * (y ^ 4 - 1) * deriv Q11 y +
  (4 * a₀ ^ 2 * (n : ℝ) * (y ^ 2 - 1) - 2 * a₀ ^ 2 * (y ^ 2 + 1) ^ 2) * Q11 y +
  2 * a₀ ^ 2 * (y ^ 4 - 1) * deriv Q12 y +
  4 * a₀ ^ 2 * y * (((n : ℝ) + 1) * y ^ 2 - ((n : ℝ) - 1)) * Q12 y -
  ((n : ℝ) + 1) * (y ^ 4 - 1) * deriv Hy y -
  2 * ((n : ℝ) + 1) * y * (y ^ 2 + 1) * Hy y -
  ((n : ℝ) + 1) * ((n : ℝ) + 2) * (y ^ 2 + 1) * Hp y +
  ((n : ℝ) + 1) * ((n : ℝ) + 2) * (y ^ 2 + 1) * F y

def nhekAxisymNum33 (a₀ : ℝ) (n : ℕ) (Hy Hp Q11 Q12 : ℝ → ℝ) (y : ℝ) : ℝ :=
  2 * a₀ ^ 2 * (y ^ 4 - 1) ^ 2 * deriv (deriv Q11) y +
  4 * a₀ ^ 2 * y * (y ^ 2 - 1) * (y ^ 2 + 1) * (y ^ 2 + 3) * deriv Q11 y -
  2 * a₀ ^ 2 * (y ^ 2 - 1) *
    ((n : ℝ) * ((n : ℝ) + 1) * (y ^ 2 + 1) ^ 2 + 8 * (n : ℝ) * (y ^ 2 - 1) + 8 * (y ^ 2 - 1)) *
      Q11 y -
  16 * a₀ ^ 2 * ((n : ℝ) + 1) * y * (y ^ 2 - 1) * Q12 y +
  8 * ((n : ℝ) + 1) * y * (y ^ 2 - 1) * Hy y +
  4 * ((n : ℝ) + 1) * (y ^ 4 - 1) * Hp y

def nhekAxisymNum02 (a₀ : ℝ) (n : ℕ) (F Hy Hp Q11 Q12 : ℝ → ℝ) (y : ℝ) : ℝ :=
  -8 * a₀ ^ 2 * ((n : ℝ) + 2) * y * (y ^ 2 - 1) * (y ^ 2 - 3) * Q11 y -
  2 * a₀ ^ 2 * ((n : ℝ) + 2) * (y ^ 2 - 1) * (y ^ 4 + 6 * y ^ 2 - 3) * Q12 y +
  (-(n : ℝ) * ((n : ℝ) + 1) * (y ^ 2 - 1) * (y ^ 2 + 1) ^ 2 +
    4 * (n : ℝ) * (y ^ 2 - 1) ^ 2 + 2 * (y ^ 2 - 1) * (y ^ 4 + 6 * y ^ 2 - 3)) * Hy y -
  ((n : ℝ) + 2) * (y ^ 2 - 1) * (y ^ 2 + 1) ^ 2 * deriv Hp y +
  4 * ((n : ℝ) + 2) * y * (y ^ 4 - y ^ 2 - 2) * Hp y +
  ((n : ℝ) + 2) * (y ^ 2 - 1) * (y ^ 2 + 1) ^ 2 * deriv F y -
  2 * ((n : ℝ) + 2) * y * (y ^ 4 - 1) * F y

def nhekAxisymNum03 (a₀ : ℝ) (n : ℕ) (Hy Hp Q11 Q12 : ℝ → ℝ) (y : ℝ) : ℝ :=
  8 * a₀ ^ 2 * y * (y ^ 2 - 1) ^ 2 * (y ^ 2 + 1) * deriv Q11 y -
  4 * a₀ ^ 2 * (y ^ 2 - 1) * ((n : ℝ) * (y ^ 4 + 10 * y ^ 2 - 7) + 8 * (y ^ 2 - 1)) * Q11 y -
  8 * a₀ ^ 2 * (y ^ 2 - 1) ^ 2 * (y ^ 2 + 1) * deriv Q12 y +
  16 * a₀ ^ 2 * y * (y ^ 2 - 1) * (-2 * (n : ℝ) + y ^ 2 - 7) * Q12 y +
  4 * (y ^ 2 - 1) ^ 2 * (y ^ 2 + 1) * deriv Hy y +
  8 * y * (y ^ 2 - 1) * (2 * (n : ℝ) - y ^ 2 + 7) * Hy y +
  (y ^ 2 - 1) * (y ^ 2 + 1) ^ 3 * deriv (deriv Hp) y +
  (-(n : ℝ) * ((n : ℝ) + 1) * (y ^ 2 + 1) ^ 3 +
    8 * (n : ℝ) * (y ^ 4 - 1) + 4 * (5 * y ^ 4 + 2 * y ^ 2 - 3)) * Hp y

def nhekAxisymNum00 (a₀ : ℝ) (n : ℕ) (F Hy Hp Q11 Q12 : ℝ → ℝ) (y : ℝ) : ℝ :=
  2 * a₀ ^ 2 * y * (y ^ 4 - 1) * (y ^ 4 + 2 * y ^ 2 + 9) * deriv Q11 y +
  (-8 * a₀ ^ 2 * (n : ℝ) * (y ^ 2 - 1) * (y ^ 4 + 6 * y ^ 2 - 3) +
    2 * a₀ ^ 2 * (y ^ 8 + 8 * y ^ 6 - 78 * y ^ 4 + 144 * y ^ 2 - 27)) * Q11 y -
  4 * a₀ ^ 2 * (y ^ 4 - 1) * (y ^ 4 + 6 * y ^ 2 - 3) * deriv Q12 y +
  (-4 * a₀ ^ 2 * (n : ℝ) * y * (y ^ 2 - 1) * (y ^ 4 + 2 * y ^ 2 + 9) -
    4 * a₀ ^ 2 * y * (y ^ 6 - 3 * y ^ 4 + 63 * y ^ 2 - 45)) * Q12 y +
  2 * (y ^ 4 - 1) * (y ^ 4 + 6 * y ^ 2 - 3) * deriv Hy y +
  (2 * (n : ℝ) * y * (y ^ 2 - 1) * (y ^ 4 + 2 * y ^ 2 + 9) +
    2 * y * (y ^ 6 - 3 * y ^ 4 + 63 * y ^ 2 - 45)) * Hy y +
  4 * y * (y ^ 2 + 1) * (y ^ 4 - 2 * y ^ 2 - 3) * deriv Hp y +
  (2 * (n : ℝ) * (y ^ 6 + 7 * y ^ 4 + 3 * y ^ 2 - 3) -
    2 * (y ^ 6 - 29 * y ^ 4 - 21 * y ^ 2 + 9)) * Hp y +
  (y ^ 2 - 1) * (y ^ 2 + 1) ^ 3 * deriv (deriv F) y -
  2 * y * (y ^ 2 + 1) * (y ^ 4 - 2 * y ^ 2 - 3) * deriv F y +
  (-(n : ℝ) * ((n : ℝ) + 3) * (y ^ 2 + 1) ^ 3 - 16 * y ^ 2 * (y ^ 2 + 1)) * F y

lemma nhekAxisymRicci_11_12_13_22_23 {a₀ : ℝ} (ha₀ : 0 < a₀) (n : ℕ)
    {F Hy Hp Q11 Q12 : ℝ → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hHy : ContDiff ℝ (⊤ : ℕ∞) Hy)
    (hHp : ContDiff ℝ (⊤ : ℕ∞) Hp)
    (hQ11 : ContDiff ℝ (⊤ : ℕ∞) Q11) (hQ12 : ContDiff ℝ (⊤ : ℕ∞) Q12)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    nhekAxisymRicci a₀ n F Hy Hp Q11 Q12 1 1 y = 0 ∧
    nhekAxisymRicci a₀ n F Hy Hp Q11 Q12 1 2 y =
      nhekAxisymNum12 a₀ n Hy Q11 Q12 y / (2 * a₀ ^ 2 * (y ^ 2 - 1) * (y ^ 2 + 1)) ∧
    nhekAxisymRicci a₀ n F Hy Hp Q11 Q12 1 3 y =
      nhekAxisymNum13 a₀ n Hp Q11 Q12 y / (2 * a₀ ^ 2 * (y ^ 2 + 1) ^ 2) ∧
    nhekAxisymRicci a₀ n F Hy Hp Q11 Q12 2 2 y =
      nhekAxisymNum22 a₀ n Hy Q11 Q12 y / (2 * a₀ ^ 2 * (y ^ 2 - 1) * (y ^ 2 + 1) ^ 2) ∧
    nhekAxisymRicci a₀ n F Hy Hp Q11 Q12 2 3 y =
      nhekAxisymNum23 a₀ n Hy Hp Q11 Q12 y / (2 * a₀ ^ 2 * (y ^ 2 - 1) * (y ^ 2 + 1) ^ 3) := by
  have ha2 : a₀ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt ha₀)
  have h1p : y ^ 2 + 1 ≠ 0 := by positivity
  have h1y : y ^ 2 - 1 ≠ 0 := by nlinarith [hy.1, hy.2]
  have h1y' : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
  have h1p' : 1 + y ^ 2 ≠ 0 := by positivity
  have hF2 := isSmooth2D_lift1D hF
  have hHy2 := isSmooth2D_lift1D hHy
  have hHp2 := isSmooth2D_lift1D hHp
  have hQ11_2 := isSmooth2D_lift1D hQ11
  have hQ12_2 := isSmooth2D_lift1D hQ12
  have hz0 : IsSmooth2D (fun _ _ : ℝ => (0 : ℝ)) := contDiff_const
  have hpphi2_0 : ∀ g : ℝ → ℝ, pderivPhi (pderivPhi (fun s _ => g s)) y 0 = 0 := by
    intro g; unfold pderivPhi
    simp only [deriv_const]
  have hpy_pphi_0 : ∀ g : ℝ → ℝ, pderivY (pderivPhi (fun s _ => g s)) y 0 = 0 := by
    intro g; unfold pderivY
    simp only [pderivPhi_lift1D, deriv_const]
  have hpy2 : ∀ g : ℝ → ℝ, pderivY (pderivY (fun s _ => g s)) y 0 = deriv (deriv g) y :=
    fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold nhekAxisymRicci nhekAxisymB
    rw [nhekPalatini2D_11 ha₀ n hHy2 hHp2 hz0 hQ11_2 hQ12_2 hy 0]; ring
  · unfold nhekAxisymRicci nhekAxisymB nhekAxisymNum12
    rw [nhekPalatini2D_tf_12 ha₀ n hF2 hHy2 hHp2 hQ11_2 hQ12_2 hy 0,
        pderivY_lift1D, pderivPhi_lift1D]
    field_simp [ha2, h1p, h1y]; ring
  · unfold nhekAxisymRicci nhekAxisymB nhekAxisymNum13
    rw [nhekPalatini2D_tf_13 ha₀ n hF2 hHy2 hHp2 hQ11_2 hQ12_2 hy 0,
        pderivY_lift1D, pderivPhi_lift1D]
    field_simp [ha2, h1p]; ring
  · unfold nhekAxisymRicci nhekAxisymB nhekAxisymNum22
    have h22 := nhekPalatini2D_tf_22 ha₀ n hF2 hHy2 hHp2 hQ11_2 hQ12_2 hy 0
    rw [hpy2, hpphi2_0, hpy_pphi_0, pderivY_lift1D, pderivPhi_lift1D,
        pderivY_lift1D, pderivPhi_lift1D, pderivY_lift1D] at h22
    have heq : nhekPalatini2D n (nhekLinChristoffel2D a₀ n (fun y _ => F y) (fun y _ => Hy y)
        (fun y _ => Hp y) (fun _ _ => 0) (fun y _ => Q11 y) (fun y _ => Q12 y)) 2 2 y 0 =
        (2 * (1 - y ^ 2) * nhekPalatini2D n (nhekLinChristoffel2D a₀ n (fun y _ => F y)
          (fun y _ => Hy y) (fun y _ => Hp y) (fun _ _ => 0) (fun y _ => Q11 y)
          (fun y _ => Q12 y)) 2 2 y 0) / (2 * (1 - y ^ 2)) := by
      field_simp [h1y']
    rw [heq, h22]
    generalize hP : y ^ 2 + 1 = P at h1p ⊢
    generalize hM : y ^ 2 - 1 = M at h1y ⊢
    have hM' : 1 - y ^ 2 = -M := by linarith
    have hM4 : y ^ 4 - 1 = M * P := by nlinarith [hP, hM]
    have hP3 : y ^ 2 + 3 = P + 2 := by linarith
    rw [hM', hM4, hP3]
    field_simp [ha2, h1p, h1y, h1y']
    subst hP hM; ring
  · unfold nhekAxisymRicci nhekAxisymB nhekAxisymNum23
    have h23 := nhekPalatini2D_tf_23 ha₀ n hF2 hHy2 hHp2 hQ11_2 hQ12_2 hy 0
    rw [pderivY_lift1D, pderivPhi_lift1D, pderivPhi_lift1D, pderivPhi_lift1D, pderivY_lift1D] at h23
    have heq : nhekPalatini2D n (nhekLinChristoffel2D a₀ n (fun y _ => F y) (fun y _ => Hy y)
        (fun y _ => Hp y) (fun _ _ => 0) (fun y _ => Q11 y) (fun y _ => Q12 y)) 2 3 y 0 =
        ((1 + y ^ 2) * nhekPalatini2D n (nhekLinChristoffel2D a₀ n (fun y _ => F y)
          (fun y _ => Hy y) (fun y _ => Hp y) (fun _ _ => 0) (fun y _ => Q11 y)
          (fun y _ => Q12 y)) 2 3 y 0) / (1 + y ^ 2) := by
      field_simp [h1p']
    rw [heq, h23]
    generalize hP : y ^ 2 + 1 = P at h1p ⊢
    have hP' : 1 + y ^ 2 = P := by linarith
    try rw [hP']
    generalize hM : y ^ 2 - 1 = M at h1y ⊢
    have hMP : (n : ℝ) * P ^ 2 + 4 * y ^ 2 - 4 = (n : ℝ) * P ^ 2 + 4 * M := by linarith
    rw [hMP]
    field_simp [ha2, h1p, h1y]
    subst hP hM; ring

set_option maxHeartbeats 800000 in
lemma nhekAxisymRicci_01_33_02_03_00 {a₀ : ℝ} (ha₀ : 0 < a₀) (n : ℕ)
    {F Hy Hp Q11 Q12 : ℝ → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hHy : ContDiff ℝ (⊤ : ℕ∞) Hy)
    (hHp : ContDiff ℝ (⊤ : ℕ∞) Hp)
    (hQ11 : ContDiff ℝ (⊤ : ℕ∞) Q11) (hQ12 : ContDiff ℝ (⊤ : ℕ∞) Q12)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    nhekAxisymRicci a₀ n F Hy Hp Q11 Q12 0 1 y =
      nhekAxisymNum01 a₀ n F Hy Hp Q11 Q12 y / (2 * a₀ ^ 2 * (y ^ 2 + 1) ^ 2) ∧
    nhekAxisymRicci a₀ n F Hy Hp Q11 Q12 3 3 y =
      nhekAxisymNum33 a₀ n Hy Hp Q11 Q12 y / (a₀ ^ 2 * (y ^ 2 + 1) ^ 4) ∧
    nhekAxisymRicci a₀ n F Hy Hp Q11 Q12 0 2 y =
      nhekAxisymNum02 a₀ n F Hy Hp Q11 Q12 y / (2 * a₀ ^ 2 * (y ^ 2 - 1) * (y ^ 2 + 1) ^ 3) ∧
    nhekAxisymRicci a₀ n F Hy Hp Q11 Q12 0 3 y =
      nhekAxisymNum03 a₀ n Hy Hp Q11 Q12 y / (2 * a₀ ^ 2 * (y ^ 2 + 1) ^ 4) ∧
    nhekAxisymRicci a₀ n F Hy Hp Q11 Q12 0 0 y =
      nhekAxisymNum00 a₀ n F Hy Hp Q11 Q12 y / (2 * a₀ ^ 2 * (y ^ 2 + 1) ^ 4) := by
  have ha2 : a₀ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt ha₀)
  have h1p : y ^ 2 + 1 ≠ 0 := by positivity
  have h1y : y ^ 2 - 1 ≠ 0 := by nlinarith [hy.1, hy.2]
  have h1y' : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
  have hF2 := isSmooth2D_lift1D hF
  have hHy2 := isSmooth2D_lift1D hHy
  have hHp2 := isSmooth2D_lift1D hHp
  have hQ11_2 := isSmooth2D_lift1D hQ11
  have hQ12_2 := isSmooth2D_lift1D hQ12
  have hz0 : IsSmooth2D (fun _ _ : ℝ => (0 : ℝ)) := contDiff_const
  let B := nhekAxisymB a₀ n F Hy Hp Q11 Q12
  have hdF2 := hasDerivAt_of_contDiff_top (contDiff_deriv_of_contDiff_top hF) y
  have hdHy1 := hasDerivAt_of_contDiff_top hHy y
  have hdHp2 := hasDerivAt_of_contDiff_top (contDiff_deriv_of_contDiff_top hHp) y
  have hdQ11_1 := hasDerivAt_of_contDiff_top hQ11 y
  have hdQ11_2 := hasDerivAt_of_contDiff_top (contDiff_deriv_of_contDiff_top hQ11) y
  have hdQ12_1 := hasDerivAt_of_contDiff_top hQ12 y
  have hpy_10 : pderivY (B 2 1 0) y 0 =
      (((poly8' (2 * a₀ ^ 2) 0 (-2 * a₀ ^ 2) 0 0 0 0 0 y * Q11 y +
          poly8 0 (2 * a₀ ^ 2) 0 (-2 * a₀ ^ 2) 0 0 0 0 0 y * deriv Q11 y +
         (poly8' 0 (2 * a₀ ^ 2) 0 0 0 0 0 0 y * Q12 y +
          poly8 (-2 * a₀ ^ 2) 0 (2 * a₀ ^ 2) 0 0 0 0 0 0 y * deriv Q12 y) +
         (poly8' 0 (-(n : ℝ) - 1) 0 0 0 0 0 0 y * Hy y +
          poly8 ((n : ℝ) + 1) 0 (-(n : ℝ) - 1) 0 0 0 0 0 0 y * deriv Hy y)) * (y ^ 2 + 1) -
        2 * ((1 : ℕ) : ℝ) * y *
          (poly8 0 (2 * a₀ ^ 2) 0 (-2 * a₀ ^ 2) 0 0 0 0 0 y * Q11 y +
           poly8 (-2 * a₀ ^ 2) 0 (2 * a₀ ^ 2) 0 0 0 0 0 0 y * Q12 y +
           poly8 ((n : ℝ) + 1) 0 (-(n : ℝ) - 1) 0 0 0 0 0 0 y * Hy y)) /
        (y ^ 2 + 1) ^ (1 + 1)) / (2 * a₀ ^ 2) := by
    change deriv (fun s => B 2 1 0 s 0) y = _
    have hev : (fun s => B 2 1 0 s 0) =ᶠ[nhds y]
        fun s => ((poly8 0 (2 * a₀ ^ 2) 0 (-2 * a₀ ^ 2) 0 0 0 0 0 s * Q11 s +
          poly8 (-2 * a₀ ^ 2) 0 (2 * a₀ ^ 2) 0 0 0 0 0 0 s * Q12 s +
          poly8 ((n : ℝ) + 1) 0 (-(n : ℝ) - 1) 0 0 0 0 0 0 s * Hy s) /
          (s ^ 2 + 1) ^ 1) / (2 * a₀ ^ 2) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with s hs
      have hs1p : s ^ 2 + 1 ≠ 0 := by positivity
      have hs1y : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
      dsimp only [B]
      unfold nhekAxisymB nhekLinChristoffel2D nhekKoszulPert2D nhekDPert2D nhekKoszulG0_1D
      simp only [Fin.sum_univ_four,
        pderivY_nhekPert2D a₀ hHy2 hHp2 hz0 hQ11_2 hQ12_2 hs 0,
        pderivPhi_nhekPert2D a₀ hz0 hQ11_2 hQ12_2 s 0,
        pderivY_lift1D, pderivPhi_lift1D, deriv_const,
        nhekInv1D, nhekPert2D, nhekDG0_1D_vec, nhekWeight, poly8,
        extKerrGamma0, extKerrGyy, extKerrGpp,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      generalize hP : s ^ 2 + 1 = P at hs1p ⊢
      have hP' : 1 + s ^ 2 = P := by linarith
      try rw [hP']
      generalize hM : 1 - s ^ 2 = M at hs1y ⊢
      field_simp [ha2, hs1p, hs1y]; subst hP hM; ring
    rw [hev.deriv_eq]
    have hdN := ((hasDerivAt_poly8_mul 0 (2 * a₀ ^ 2) 0 (-2 * a₀ ^ 2) 0 0 0 0 0 y hdQ11_1).fun_add
      (hasDerivAt_poly8_mul (-2 * a₀ ^ 2) 0 (2 * a₀ ^ 2) 0 0 0 0 0 0 y hdQ12_1)).fun_add
      (hasDerivAt_poly8_mul ((n : ℝ) + 1) 0 (-(n : ℝ) - 1) 0 0 0 0 0 0 y hdHy1)
    exact ((hasDerivAt_div_sq_add_one_pow 1 y hdN).div_const (2 * a₀ ^ 2)).deriv
  have hpy_33 : pderivY (B 2 3 3) y 0 =
      ((poly8' 0 (-2) 0 (-2) 0 2 0 0 y * deriv Q11 y +
        poly8 2 0 (-2) 0 (-2) 0 2 0 0 y * deriv (deriv Q11) y +
       (poly8' (-16) 0 16 0 0 0 0 0 y * Q11 y +
        poly8 0 (-16) 0 16 0 0 0 0 0 y * deriv Q11 y)) * (y ^ 2 + 1) -
      2 * ((3 : ℕ) : ℝ) * y *
        (poly8 2 0 (-2) 0 (-2) 0 2 0 0 y * deriv Q11 y +
         poly8 0 (-16) 0 16 0 0 0 0 0 y * Q11 y)) / (y ^ 2 + 1) ^ (3 + 1) := by
    change deriv (fun s => B 2 3 3 s 0) y = _
    have hev : (fun s => B 2 3 3 s 0) =ᶠ[nhds y]
        fun s => (poly8 2 0 (-2) 0 (-2) 0 2 0 0 s * deriv Q11 s +
          poly8 0 (-16) 0 16 0 0 0 0 0 s * Q11 s) / (s ^ 2 + 1) ^ 3 := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with s hs
      have hs1p : s ^ 2 + 1 ≠ 0 := by positivity
      have hs1y : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
      dsimp only [B]
      unfold nhekAxisymB nhekLinChristoffel2D nhekKoszulPert2D nhekDPert2D nhekKoszulG0_1D
      simp only [Fin.sum_univ_four,
        pderivY_nhekPert2D a₀ hHy2 hHp2 hz0 hQ11_2 hQ12_2 hs 0,
        pderivPhi_nhekPert2D a₀ hz0 hQ11_2 hQ12_2 s 0,
        pderivY_lift1D, pderivPhi_lift1D, deriv_const,
        nhekInv1D, nhekPert2D, nhekDG0_1D_vec, nhekWeight, poly8,
        extKerrGamma0, extKerrGyy, extKerrGpp,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      generalize hP : s ^ 2 + 1 = P at hs1p ⊢
      have hP' : 1 + s ^ 2 = P := by linarith
      try rw [hP']
      generalize hM : 1 - s ^ 2 = M at hs1y ⊢
      field_simp [ha2, hs1p, hs1y]; subst hP hM; ring
    rw [hev.deriv_eq]
    have hdN := (hasDerivAt_poly8_mul 2 0 (-2) 0 (-2) 0 2 0 0 y hdQ11_2).fun_add
      (hasDerivAt_poly8_mul 0 (-16) 0 16 0 0 0 0 0 y hdQ11_1)
    exact (hasDerivAt_div_sq_add_one_pow 3 y hdN).deriv
  have hpy_20 : pderivY (B 2 2 0) y 0 =
      (((poly8' (6 * a₀ ^ 2) 0 (-2 * a₀ ^ 2) 0 0 0 0 0 y * Q12 y +
         poly8 0 (6 * a₀ ^ 2) 0 (-2 * a₀ ^ 2) 0 0 0 0 0 y * deriv Q12 y +
        (poly8' (-1) 0 1 0 0 0 0 0 y * Hy y +
         poly8 0 (-1) 0 1 0 0 0 0 0 y * deriv Hy y)) * (y ^ 2 + 1) -
        2 * ((2 : ℕ) : ℝ) * y *
          (poly8 0 (6 * a₀ ^ 2) 0 (-2 * a₀ ^ 2) 0 0 0 0 0 y * Q12 y +
           poly8 0 (-1) 0 1 0 0 0 0 0 y * Hy y)) /
        (y ^ 2 + 1) ^ (2 + 1)) / (a₀ ^ 2) := by
    change deriv (fun s => B 2 2 0 s 0) y = _
    have hev : (fun s => B 2 2 0 s 0) =ᶠ[nhds y]
        fun s => ((poly8 0 (6 * a₀ ^ 2) 0 (-2 * a₀ ^ 2) 0 0 0 0 0 s * Q12 s +
          poly8 0 (-1) 0 1 0 0 0 0 0 s * Hy s) / (s ^ 2 + 1) ^ 2) / (a₀ ^ 2) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with s hs
      have hs1p : s ^ 2 + 1 ≠ 0 := by positivity
      have hs1y : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
      dsimp only [B]
      unfold nhekAxisymB nhekLinChristoffel2D nhekKoszulPert2D nhekDPert2D nhekKoszulG0_1D
      simp only [Fin.sum_univ_four,
        pderivY_nhekPert2D a₀ hHy2 hHp2 hz0 hQ11_2 hQ12_2 hs 0,
        pderivPhi_nhekPert2D a₀ hz0 hQ11_2 hQ12_2 s 0,
        pderivY_lift1D, pderivPhi_lift1D, deriv_const,
        nhekInv1D, nhekPert2D, nhekDG0_1D_vec, nhekWeight, poly8,
        extKerrGamma0, extKerrGyy, extKerrGpp,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      generalize hP : s ^ 2 + 1 = P at hs1p ⊢
      have hP' : 1 + s ^ 2 = P := by linarith
      try rw [hP']
      generalize hM : 1 - s ^ 2 = M at hs1y ⊢
      field_simp [ha2, hs1p, hs1y]; subst hP hM; ring
    rw [hev.deriv_eq]
    have hdN := (hasDerivAt_poly8_mul 0 (6 * a₀ ^ 2) 0 (-2 * a₀ ^ 2) 0 0 0 0 0 y hdQ12_1).fun_add
      (hasDerivAt_poly8_mul 0 (-1) 0 1 0 0 0 0 0 y hdHy1)
    exact ((hasDerivAt_div_sq_add_one_pow 2 y hdN).div_const (a₀ ^ 2)).deriv
  have hpy_30 : pderivY (B 2 3 0) y 0 =
      (((poly8' 0 (16 * a₀ ^ 2) 0 (-8 * a₀ ^ 2) 0 0 0 0 y * Q12 y +
         poly8 (-8 * a₀ ^ 2) 0 (16 * a₀ ^ 2) 0 (-8 * a₀ ^ 2) 0 0 0 0 y * deriv Q12 y +
        (poly8' (-16 * a₀ ^ 2) 0 (16 * a₀ ^ 2) 0 0 0 0 0 y * Q11 y +
         poly8 0 (-16 * a₀ ^ 2) 0 (16 * a₀ ^ 2) 0 0 0 0 0 y * deriv Q11 y) +
        (poly8' 0 (-1) 0 1 0 1 0 0 y * deriv Hp y +
         poly8 (-1) 0 (-1) 0 1 0 1 0 0 y * deriv (deriv Hp) y) +
        (poly8' 0 (-8) 0 4 0 0 0 0 y * Hy y +
         poly8 4 0 (-8) 0 4 0 0 0 0 y * deriv Hy y)) * (y ^ 2 + 1) -
        2 * ((3 : ℕ) : ℝ) * y *
          (poly8 (-8 * a₀ ^ 2) 0 (16 * a₀ ^ 2) 0 (-8 * a₀ ^ 2) 0 0 0 0 y * Q12 y +
           poly8 0 (-16 * a₀ ^ 2) 0 (16 * a₀ ^ 2) 0 0 0 0 0 y * Q11 y +
           poly8 (-1) 0 (-1) 0 1 0 1 0 0 y * deriv Hp y +
           poly8 4 0 (-8) 0 4 0 0 0 0 y * Hy y)) /
        (y ^ 2 + 1) ^ (3 + 1)) / (2 * a₀ ^ 2) := by
    change deriv (fun s => B 2 3 0 s 0) y = _
    have hev : (fun s => B 2 3 0 s 0) =ᶠ[nhds y]
        fun s => ((poly8 (-8 * a₀ ^ 2) 0 (16 * a₀ ^ 2) 0 (-8 * a₀ ^ 2) 0 0 0 0 s * Q12 s +
          poly8 0 (-16 * a₀ ^ 2) 0 (16 * a₀ ^ 2) 0 0 0 0 0 s * Q11 s +
          poly8 (-1) 0 (-1) 0 1 0 1 0 0 s * deriv Hp s +
          poly8 4 0 (-8) 0 4 0 0 0 0 s * Hy s) / (s ^ 2 + 1) ^ 3) / (2 * a₀ ^ 2) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with s hs
      have hs1p : s ^ 2 + 1 ≠ 0 := by positivity
      have hs1y : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
      dsimp only [B]
      unfold nhekAxisymB nhekLinChristoffel2D nhekKoszulPert2D nhekDPert2D nhekKoszulG0_1D
      simp only [Fin.sum_univ_four,
        pderivY_nhekPert2D a₀ hHy2 hHp2 hz0 hQ11_2 hQ12_2 hs 0,
        pderivPhi_nhekPert2D a₀ hz0 hQ11_2 hQ12_2 s 0,
        pderivY_lift1D, pderivPhi_lift1D, deriv_const,
        nhekInv1D, nhekPert2D, nhekDG0_1D_vec, nhekWeight, poly8,
        extKerrGamma0, extKerrGyy, extKerrGpp,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      generalize hP : s ^ 2 + 1 = P at hs1p ⊢
      have hP' : 1 + s ^ 2 = P := by linarith
      try rw [hP']
      generalize hM : 1 - s ^ 2 = M at hs1y ⊢
      field_simp [ha2, hs1p, hs1y]; subst hP hM; ring
    rw [hev.deriv_eq]
    have hdN := (((hasDerivAt_poly8_mul (-8 * a₀ ^ 2) 0 (16 * a₀ ^ 2) 0 (-8 * a₀ ^ 2) 0 0 0 0 y
      hdQ12_1).fun_add
      (hasDerivAt_poly8_mul 0 (-16 * a₀ ^ 2) 0 (16 * a₀ ^ 2) 0 0 0 0 0 y hdQ11_1)).fun_add
      (hasDerivAt_poly8_mul (-1) 0 (-1) 0 1 0 1 0 0 y hdHp2)).fun_add
      (hasDerivAt_poly8_mul 4 0 (-8) 0 4 0 0 0 0 y hdHy1)
    exact ((hasDerivAt_div_sq_add_one_pow 3 y hdN).div_const (2 * a₀ ^ 2)).deriv
  have hpy_00 : pderivY (B 2 0 0) y 0 =
      (((poly8' (-18 * a₀ ^ 2) 0 (14 * a₀ ^ 2) 0 (2 * a₀ ^ 2) 0 (2 * a₀ ^ 2) 0 y * Q11 y +
         poly8 0 (-18 * a₀ ^ 2) 0 (14 * a₀ ^ 2) 0 (2 * a₀ ^ 2) 0 (2 * a₀ ^ 2) 0 y * deriv Q11 y +
        (poly8' 0 (36 * a₀ ^ 2) 0 (-20 * a₀ ^ 2) 0 (-4 * a₀ ^ 2) 0 0 y * Q12 y +
         poly8 (-12 * a₀ ^ 2) 0 (36 * a₀ ^ 2) 0 (-20 * a₀ ^ 2) 0 (-4 * a₀ ^ 2) 0 0 y *
           deriv Q12 y) +
        (poly8' 0 (-18) 0 10 0 2 0 0 y * Hy y +
         poly8 6 0 (-18) 0 10 0 2 0 0 y * deriv Hy y) +
        (poly8' 0 (-1) 0 1 0 1 0 0 y * deriv F y +
         poly8 (-1) 0 (-1) 0 1 0 1 0 0 y * deriv (deriv F) y)) * (y ^ 2 + 1) -
        2 * ((3 : ℕ) : ℝ) * y *
          (poly8 0 (-18 * a₀ ^ 2) 0 (14 * a₀ ^ 2) 0 (2 * a₀ ^ 2) 0 (2 * a₀ ^ 2) 0 y * Q11 y +
           poly8 (-12 * a₀ ^ 2) 0 (36 * a₀ ^ 2) 0 (-20 * a₀ ^ 2) 0 (-4 * a₀ ^ 2) 0 0 y * Q12 y +
           poly8 6 0 (-18) 0 10 0 2 0 0 y * Hy y +
           poly8 (-1) 0 (-1) 0 1 0 1 0 0 y * deriv F y)) /
        (y ^ 2 + 1) ^ (3 + 1)) / (2 * a₀ ^ 2) := by
    change deriv (fun s => B 2 0 0 s 0) y = _
    have hev : (fun s => B 2 0 0 s 0) =ᶠ[nhds y]
        fun s => ((poly8 0 (-18 * a₀ ^ 2) 0 (14 * a₀ ^ 2) 0 (2 * a₀ ^ 2) 0 (2 * a₀ ^ 2) 0 s *
            Q11 s +
          poly8 (-12 * a₀ ^ 2) 0 (36 * a₀ ^ 2) 0 (-20 * a₀ ^ 2) 0 (-4 * a₀ ^ 2) 0 0 s * Q12 s +
          poly8 6 0 (-18) 0 10 0 2 0 0 s * Hy s +
          poly8 (-1) 0 (-1) 0 1 0 1 0 0 s * deriv F s) / (s ^ 2 + 1) ^ 3) / (2 * a₀ ^ 2) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with s hs
      have hs1p : s ^ 2 + 1 ≠ 0 := by positivity
      have hs1y : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
      dsimp only [B]
      unfold nhekAxisymB nhekLinChristoffel2D nhekKoszulPert2D nhekDPert2D nhekKoszulG0_1D
      simp only [Fin.sum_univ_four,
        pderivY_nhekPert2D a₀ hHy2 hHp2 hz0 hQ11_2 hQ12_2 hs 0,
        pderivPhi_nhekPert2D a₀ hz0 hQ11_2 hQ12_2 s 0,
        pderivY_lift1D, pderivPhi_lift1D, deriv_const,
        nhekInv1D, nhekPert2D, nhekDG0_1D_vec, nhekWeight, poly8,
        extKerrGamma0, extKerrGyy, extKerrGpp,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      generalize hP : s ^ 2 + 1 = P at hs1p ⊢
      have hP' : 1 + s ^ 2 = P := by linarith
      try rw [hP']
      generalize hM : 1 - s ^ 2 = M at hs1y ⊢
      field_simp [ha2, hs1p, hs1y]; subst hP hM; ring
    rw [hev.deriv_eq]
    have hdN := (((hasDerivAt_poly8_mul 0 (-18 * a₀ ^ 2) 0 (14 * a₀ ^ 2) 0 (2 * a₀ ^ 2) 0
      (2 * a₀ ^ 2) 0 y hdQ11_1).fun_add
      (hasDerivAt_poly8_mul (-12 * a₀ ^ 2) 0 (36 * a₀ ^ 2) 0 (-20 * a₀ ^ 2) 0 (-4 * a₀ ^ 2) 0 0 y
        hdQ12_1)).fun_add
      (hasDerivAt_poly8_mul 6 0 (-18) 0 10 0 2 0 0 y hdHy1)).fun_add
      (hasDerivAt_poly8_mul (-1) 0 (-1) 0 1 0 1 0 0 y hdF2)
    exact ((hasDerivAt_div_sq_add_one_pow 3 y hdN).div_const (2 * a₀ ^ 2)).deriv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold nhekAxisymRicci nhekPalatini2D nhekAxisymB
    rw [sum_traceTerm_nhekLinChristoffel2D_tf_zero ha₀ n hF2 hHy2 hHp2 hQ11_2 hQ12_2 hy 0 0 1,
        sub_zero]
    change (((n : ℝ) + ((nhekWeight 1 + nhekWeight 0 + 1 : ℤ) : ℝ)) * B 1 1 0 y 0 +
        pderivY (B 2 1 0) y 0 + pderivPhi (B 3 1 0) y 0) +
      (∑ σ : Fin 4, ∑ lam : Fin 4,
        (B σ σ lam y 0 * nhekChristoffel1D y lam 1 0 +
         nhekChristoffel1D y σ σ lam * B lam 1 0 y 0 -
         B σ 1 lam y 0 * nhekChristoffel1D y lam σ 0 -
         nhekChristoffel1D y σ 1 lam * B lam σ 0 y 0)) = _
    rw [hpy_10]; dsimp only [B]; rw [pderivPhi_nhekAxisymB]
    unfold nhekAxisymB nhekLinChristoffel2D nhekKoszulPert2D nhekDPert2D nhekKoszulG0_1D
      nhekAxisymNum01 poly8 poly8'
    simp only [Fin.sum_univ_four,
      pderivY_nhekPert2D a₀ hHy2 hHp2 hz0 hQ11_2 hQ12_2 hy 0,
      pderivPhi_nhekPert2D a₀ hz0 hQ11_2 hQ12_2 y 0,
      pderivY_lift1D, pderivPhi_lift1D, deriv_const,
      nhekChristoffel1D_vec, nhekInv1D, nhekPert2D, nhekDG0_1D_vec, nhekWeight,
      extKerrGamma0, extKerrGyy, extKerrGpp,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    generalize hP : y ^ 2 + 1 = P at h1p ⊢
    generalize hM : 1 - y ^ 2 = M at h1y' ⊢
    field_simp [ha2, h1p, h1y']; subst hP hM; ring
  · unfold nhekAxisymRicci nhekPalatini2D nhekAxisymB
    rw [sum_traceTerm_nhekLinChristoffel2D_tf_zero ha₀ n hF2 hHy2 hHp2 hQ11_2 hQ12_2 hy 0 3 3,
        sub_zero]
    change (((n : ℝ) + ((nhekWeight 3 + nhekWeight 3 + 1 : ℤ) : ℝ)) * B 1 3 3 y 0 +
        pderivY (B 2 3 3) y 0 + pderivPhi (B 3 3 3) y 0) +
      (∑ σ : Fin 4, ∑ lam : Fin 4,
        (B σ σ lam y 0 * nhekChristoffel1D y lam 3 3 +
         nhekChristoffel1D y σ σ lam * B lam 3 3 y 0 -
         B σ 3 lam y 0 * nhekChristoffel1D y lam σ 3 -
         nhekChristoffel1D y σ 3 lam * B lam σ 3 y 0)) = _
    rw [hpy_33]; dsimp only [B]; rw [pderivPhi_nhekAxisymB]
    unfold nhekAxisymB nhekLinChristoffel2D nhekKoszulPert2D nhekDPert2D nhekKoszulG0_1D
      nhekAxisymNum33 poly8 poly8'
    simp only [Fin.sum_univ_four,
      pderivY_nhekPert2D a₀ hHy2 hHp2 hz0 hQ11_2 hQ12_2 hy 0,
      pderivPhi_nhekPert2D a₀ hz0 hQ11_2 hQ12_2 y 0,
      pderivY_lift1D, pderivPhi_lift1D, deriv_const,
      nhekChristoffel1D_vec, nhekInv1D, nhekPert2D, nhekDG0_1D_vec, nhekWeight,
      extKerrGamma0, extKerrGyy, extKerrGpp,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    generalize hP : y ^ 2 + 1 = P at h1p ⊢
    generalize hM : 1 - y ^ 2 = M at h1y' ⊢
    field_simp [ha2, h1p, h1y']; subst hP hM; ring
  · unfold nhekAxisymRicci nhekPalatini2D nhekAxisymB
    rw [sum_traceTerm_nhekLinChristoffel2D_tf_zero ha₀ n hF2 hHy2 hHp2 hQ11_2 hQ12_2 hy 0 0 2,
        sub_zero]
    change (((n : ℝ) + ((nhekWeight 2 + nhekWeight 0 + 1 : ℤ) : ℝ)) * B 1 2 0 y 0 +
        pderivY (B 2 2 0) y 0 + pderivPhi (B 3 2 0) y 0) +
      (∑ σ : Fin 4, ∑ lam : Fin 4,
        (B σ σ lam y 0 * nhekChristoffel1D y lam 2 0 +
         nhekChristoffel1D y σ σ lam * B lam 2 0 y 0 -
         B σ 2 lam y 0 * nhekChristoffel1D y lam σ 0 -
         nhekChristoffel1D y σ 2 lam * B lam σ 0 y 0)) = _
    rw [hpy_20]; dsimp only [B]; rw [pderivPhi_nhekAxisymB]
    unfold nhekAxisymB nhekLinChristoffel2D nhekKoszulPert2D nhekDPert2D nhekKoszulG0_1D
      nhekAxisymNum02 poly8 poly8'
    simp only [Fin.sum_univ_four,
      pderivY_nhekPert2D a₀ hHy2 hHp2 hz0 hQ11_2 hQ12_2 hy 0,
      pderivPhi_nhekPert2D a₀ hz0 hQ11_2 hQ12_2 y 0,
      pderivY_lift1D, pderivPhi_lift1D, deriv_const,
      nhekChristoffel1D_vec, nhekInv1D, nhekPert2D, nhekDG0_1D_vec, nhekWeight,
      extKerrGamma0, extKerrGyy, extKerrGpp,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    generalize hP : y ^ 2 + 1 = P at h1p ⊢
    generalize hM : y ^ 2 - 1 = M at h1y ⊢
    have hM' : 1 - y ^ 2 = -M := by linarith
    try rw [hM']
    have hnM : -M ≠ 0 := neg_ne_zero.mpr h1y
    field_simp [ha2, h1p, h1y, hnM]; subst hP hM; ring
  · unfold nhekAxisymRicci nhekPalatini2D nhekAxisymB
    rw [sum_traceTerm_nhekLinChristoffel2D_tf_zero ha₀ n hF2 hHy2 hHp2 hQ11_2 hQ12_2 hy 0 0 3,
        sub_zero]
    change (((n : ℝ) + ((nhekWeight 3 + nhekWeight 0 + 1 : ℤ) : ℝ)) * B 1 3 0 y 0 +
        pderivY (B 2 3 0) y 0 + pderivPhi (B 3 3 0) y 0) +
      (∑ σ : Fin 4, ∑ lam : Fin 4,
        (B σ σ lam y 0 * nhekChristoffel1D y lam 3 0 +
         nhekChristoffel1D y σ σ lam * B lam 3 0 y 0 -
         B σ 3 lam y 0 * nhekChristoffel1D y lam σ 0 -
         nhekChristoffel1D y σ 3 lam * B lam σ 0 y 0)) = _
    rw [hpy_30]; dsimp only [B]; rw [pderivPhi_nhekAxisymB]
    unfold nhekAxisymB nhekLinChristoffel2D nhekKoszulPert2D nhekDPert2D nhekKoszulG0_1D
      nhekAxisymNum03 poly8 poly8'
    simp only [Fin.sum_univ_four,
      pderivY_nhekPert2D a₀ hHy2 hHp2 hz0 hQ11_2 hQ12_2 hy 0,
      pderivPhi_nhekPert2D a₀ hz0 hQ11_2 hQ12_2 y 0,
      pderivY_lift1D, pderivPhi_lift1D, deriv_const,
      nhekChristoffel1D_vec, nhekInv1D, nhekPert2D, nhekDG0_1D_vec, nhekWeight,
      extKerrGamma0, extKerrGyy, extKerrGpp,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    generalize hP : y ^ 2 + 1 = P at h1p ⊢
    generalize hM : 1 - y ^ 2 = M at h1y' ⊢
    field_simp [ha2, h1p, h1y']; subst hP hM; ring
  · unfold nhekAxisymRicci nhekPalatini2D nhekAxisymB
    rw [sum_traceTerm_nhekLinChristoffel2D_tf_zero ha₀ n hF2 hHy2 hHp2 hQ11_2 hQ12_2 hy 0 0 0,
        sub_zero]
    change (((n : ℝ) + ((nhekWeight 0 + nhekWeight 0 + 1 : ℤ) : ℝ)) * B 1 0 0 y 0 +
        pderivY (B 2 0 0) y 0 + pderivPhi (B 3 0 0) y 0) +
      (∑ σ : Fin 4, ∑ lam : Fin 4,
        (B σ σ lam y 0 * nhekChristoffel1D y lam 0 0 +
         nhekChristoffel1D y σ σ lam * B lam 0 0 y 0 -
         B σ 0 lam y 0 * nhekChristoffel1D y lam σ 0 -
         nhekChristoffel1D y σ 0 lam * B lam σ 0 y 0)) = _
    rw [hpy_00]; dsimp only [B]; rw [pderivPhi_nhekAxisymB]
    unfold nhekAxisymB nhekLinChristoffel2D nhekKoszulPert2D nhekDPert2D nhekKoszulG0_1D
      nhekAxisymNum00 poly8 poly8'
    simp only [Fin.sum_univ_four,
      pderivY_nhekPert2D a₀ hHy2 hHp2 hz0 hQ11_2 hQ12_2 hy 0,
      pderivPhi_nhekPert2D a₀ hz0 hQ11_2 hQ12_2 y 0,
      pderivY_lift1D, pderivPhi_lift1D, deriv_const,
      nhekChristoffel1D_vec, nhekInv1D, nhekPert2D, nhekDG0_1D_vec, nhekWeight,
      extKerrGamma0, extKerrGyy, extKerrGpp,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    generalize hP : y ^ 2 + 1 = P at h1p ⊢
    generalize hM : 1 - y ^ 2 = M at h1y' ⊢
    field_simp [ha2, h1p, h1y']; subst hP hM; ring

/-- The four polynomial linearized contracted Bianchi identities for `nhekAxisymNum*`. -/
lemma nhekAxisymNum_bianchi (a₀ : ℝ) (n : ℕ) {F Hy Hp Q11 Q12 : ℝ → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hHy : ContDiff ℝ (⊤ : ℕ∞) Hy)
    (hHp : ContDiff ℝ (⊤ : ℕ∞) Hp)
    (hQ11 : ContDiff ℝ (⊤ : ℕ∞) Q11) (hQ12 : ContDiff ℝ (⊤ : ℕ∞) Q12) (y : ℝ) :
    (2 * (n : ℝ) * (y ^ 2 - 1) * nhekAxisymNum22 a₀ n Hy Q11 Q12 y +
      (n : ℝ) * nhekAxisymNum33 a₀ n Hy Hp Q11 Q12 y -
      4 * (y ^ 4 - 1) * deriv (nhekAxisymNum12 a₀ n Hy Q11 Q12) y +
      8 * y * (y ^ 2 - 1) * nhekAxisymNum12 a₀ n Hy Q11 Q12 y -
      4 * (y ^ 2 - 1) * nhekAxisymNum13 a₀ n Hp Q11 Q12 y = 0) ∧
    (-((n : ℝ) + 1) * (y ^ 2 + 1) ^ 2 * nhekAxisymNum13 a₀ n Hp Q11 Q12 y -
      ((n : ℝ) + 1) * nhekAxisymNum03 a₀ n Hy Hp Q11 Q12 y +
      2 * ((n : ℝ) + 1) * nhekAxisymNum33 a₀ n Hy Hp Q11 Q12 y +
      (y ^ 2 + 1) * deriv (nhekAxisymNum23 a₀ n Hy Hp Q11 Q12) y -
      6 * y * nhekAxisymNum23 a₀ n Hy Hp Q11 Q12 y = 0) ∧
    (-4 * ((n : ℝ) + 1) * (y ^ 2 + 1) ^ 2 * nhekAxisymNum12 a₀ n Hy Q11 Q12 y -
      4 * ((n : ℝ) + 1) * nhekAxisymNum02 a₀ n F Hy Hp Q11 Q12 y +
      4 * ((n : ℝ) + 1) * nhekAxisymNum23 a₀ n Hy Hp Q11 Q12 y +
      4 * (y ^ 4 - 1) * deriv (nhekAxisymNum01 a₀ n F Hy Hp Q11 Q12) y -
      16 * y * (y ^ 2 - 1) * nhekAxisymNum01 a₀ n F Hy Hp Q11 Q12 y -
      4 * (y ^ 4 - 1) * deriv (nhekAxisymNum13 a₀ n Hp Q11 Q12) y +
      16 * y * (y ^ 2 - 1) * nhekAxisymNum13 a₀ n Hp Q11 Q12 y +
      2 * (y ^ 4 - 1) * deriv (nhekAxisymNum22 a₀ n Hy Q11 Q12) y -
      4 * y * (y ^ 2 - 3) * nhekAxisymNum22 a₀ n Hy Q11 Q12 y -
      (y ^ 2 + 1) * deriv (nhekAxisymNum33 a₀ n Hy Hp Q11 Q12) y +
      8 * y * nhekAxisymNum33 a₀ n Hy Hp Q11 Q12 y = 0) ∧
    (-((n : ℝ) + 2) * (y ^ 2 + 1) ^ 2 * nhekAxisymNum01 a₀ n F Hy Hp Q11 Q12 y -
      ((n : ℝ) + 2) * nhekAxisymNum00 a₀ n F Hy Hp Q11 Q12 y +
      ((n : ℝ) + 2) * nhekAxisymNum03 a₀ n Hy Hp Q11 Q12 y +
      (y ^ 2 + 1) * deriv (nhekAxisymNum02 a₀ n F Hy Hp Q11 Q12) y -
      6 * y * nhekAxisymNum02 a₀ n F Hy Hp Q11 Q12 y = 0) := by
  have hdF1 := hasDerivAt_of_contDiff_top hF y
  have hdF2 := hasDerivAt_of_contDiff_top (contDiff_deriv_of_contDiff_top hF) y
  have hdHy1 := hasDerivAt_of_contDiff_top hHy y
  have hdHy2 := hasDerivAt_of_contDiff_top (contDiff_deriv_of_contDiff_top hHy) y
  have hdHp1 := hasDerivAt_of_contDiff_top hHp y
  have hdHp2 := hasDerivAt_of_contDiff_top (contDiff_deriv_of_contDiff_top hHp) y
  have hdQ11_1 := hasDerivAt_of_contDiff_top hQ11 y
  have hdQ11_2 := hasDerivAt_of_contDiff_top (contDiff_deriv_of_contDiff_top hQ11) y
  have hdQ11_3 := hasDerivAt_of_contDiff_top
    (contDiff_deriv_of_contDiff_top (contDiff_deriv_of_contDiff_top hQ11)) y
  have hdQ12_1 := hasDerivAt_of_contDiff_top hQ12 y
  have hdQ12_2 := hasDerivAt_of_contDiff_top (contDiff_deriv_of_contDiff_top hQ12) y
  have hd_N12 : deriv (nhekAxisymNum12 a₀ n Hy Q11 Q12) y =
      (poly8' 0 0 0 (a₀ ^ 2 * (n : ℝ)) 0 0 0 0 y * deriv Q11 y +
       poly8 (-a₀ ^ 2 * (n : ℝ)) 0 0 0 (a₀ ^ 2 * (n : ℝ)) 0 0 0 0 y * deriv (deriv Q11) y) +
      (poly8' (4 * a₀ ^ 2 * (n : ℝ)) 0 0 0 0 0 0 0 y * Q11 y +
       poly8 0 (4 * a₀ ^ 2 * (n : ℝ)) 0 0 0 0 0 0 0 y * deriv Q11 y) +
      (poly8' 0 (-2 * a₀ ^ 2 * (n : ℝ) ^ 2) 0 0 0 0 0 0 y * Q12 y +
       poly8 (2 * a₀ ^ 2 * (n : ℝ) ^ 2) 0 (-2 * a₀ ^ 2 * (n : ℝ) ^ 2) 0 0 0 0 0 0 y *
         deriv Q12 y) +
      (poly8' 0 ((n : ℝ) ^ 2 + (n : ℝ)) 0 0 0 0 0 0 y * Hy y +
       poly8 (-(n : ℝ) ^ 2 - (n : ℝ)) 0 ((n : ℝ) ^ 2 + (n : ℝ)) 0 0 0 0 0 0 y * deriv Hy y) := by
    have hEq : nhekAxisymNum12 a₀ n Hy Q11 Q12 =
        fun s => poly8 (-a₀ ^ 2 * (n : ℝ)) 0 0 0 (a₀ ^ 2 * (n : ℝ)) 0 0 0 0 s * deriv Q11 s +
          poly8 0 (4 * a₀ ^ 2 * (n : ℝ)) 0 0 0 0 0 0 0 s * Q11 s +
          poly8 (2 * a₀ ^ 2 * (n : ℝ) ^ 2) 0 (-2 * a₀ ^ 2 * (n : ℝ) ^ 2) 0 0 0 0 0 0 s * Q12 s +
          poly8 (-(n : ℝ) ^ 2 - (n : ℝ)) 0 ((n : ℝ) ^ 2 + (n : ℝ)) 0 0 0 0 0 0 s * Hy s := by
      ext s; unfold nhekAxisymNum12 poly8; ring
    rw [hEq]
    exact ((((hasDerivAt_poly8_mul (-a₀ ^ 2 * (n : ℝ)) 0 0 0 (a₀ ^ 2 * (n : ℝ)) 0 0 0 0 y
      hdQ11_2).fun_add
      (hasDerivAt_poly8_mul 0 (4 * a₀ ^ 2 * (n : ℝ)) 0 0 0 0 0 0 0 y hdQ11_1)).fun_add
      (hasDerivAt_poly8_mul (2 * a₀ ^ 2 * (n : ℝ) ^ 2) 0 (-2 * a₀ ^ 2 * (n : ℝ) ^ 2) 0 0 0 0 0 0 y
        hdQ12_1)).fun_add
      (hasDerivAt_poly8_mul (-(n : ℝ) ^ 2 - (n : ℝ)) 0 ((n : ℝ) ^ 2 + (n : ℝ)) 0 0 0 0 0 0 y
        hdHy1)).deriv
  have hd_N13 : deriv (nhekAxisymNum13 a₀ n Hp Q11 Q12) y =
      (poly8' 0 0 0 (-2 * a₀ ^ 2 * (n : ℝ)) 0 0 0 0 y * deriv Q12 y +
       poly8 (2 * a₀ ^ 2 * (n : ℝ)) 0 0 0 (-2 * a₀ ^ 2 * (n : ℝ)) 0 0 0 0 y *
         deriv (deriv Q12) y) +
      (poly8' (-8 * a₀ ^ 2 * (n : ℝ)) 0 0 0 0 0 0 0 y * Q12 y +
       poly8 0 (-8 * a₀ ^ 2 * (n : ℝ)) 0 0 0 0 0 0 0 y * deriv Q12 y) +
      (poly8' 0 (-4 * a₀ ^ 2 * (n : ℝ) ^ 2) 0 0 0 0 0 0 y * Q11 y +
       poly8 (4 * a₀ ^ 2 * (n : ℝ) ^ 2) 0 (-4 * a₀ ^ 2 * (n : ℝ) ^ 2) 0 0 0 0 0 0 y *
         deriv Q11 y) +
      (poly8' 0 ((n : ℝ) ^ 2 + (n : ℝ)) 0 0 0 0 0 0 y * Hp y +
       poly8 ((n : ℝ) ^ 2 + (n : ℝ)) 0 ((n : ℝ) ^ 2 + (n : ℝ)) 0 0 0 0 0 0 y * deriv Hp y) := by
    have hEq : nhekAxisymNum13 a₀ n Hp Q11 Q12 =
        fun s => poly8 (2 * a₀ ^ 2 * (n : ℝ)) 0 0 0 (-2 * a₀ ^ 2 * (n : ℝ)) 0 0 0 0 s *
            deriv Q12 s +
          poly8 0 (-8 * a₀ ^ 2 * (n : ℝ)) 0 0 0 0 0 0 0 s * Q12 s +
          poly8 (4 * a₀ ^ 2 * (n : ℝ) ^ 2) 0 (-4 * a₀ ^ 2 * (n : ℝ) ^ 2) 0 0 0 0 0 0 s * Q11 s +
          poly8 ((n : ℝ) ^ 2 + (n : ℝ)) 0 ((n : ℝ) ^ 2 + (n : ℝ)) 0 0 0 0 0 0 s * Hp s := by
      ext s; unfold nhekAxisymNum13 poly8; ring
    rw [hEq]
    exact ((((hasDerivAt_poly8_mul (2 * a₀ ^ 2 * (n : ℝ)) 0 0 0 (-2 * a₀ ^ 2 * (n : ℝ)) 0 0 0 0 y
      hdQ12_2).fun_add
      (hasDerivAt_poly8_mul 0 (-8 * a₀ ^ 2 * (n : ℝ)) 0 0 0 0 0 0 0 y hdQ12_1)).fun_add
      (hasDerivAt_poly8_mul (4 * a₀ ^ 2 * (n : ℝ) ^ 2) 0 (-4 * a₀ ^ 2 * (n : ℝ) ^ 2) 0 0 0 0 0 0 y
        hdQ11_1)).fun_add
      (hasDerivAt_poly8_mul ((n : ℝ) ^ 2 + (n : ℝ)) 0 ((n : ℝ) ^ 2 + (n : ℝ)) 0 0 0 0 0 0 y
        hdHp1)).deriv
  have hd_N22 : deriv (nhekAxisymNum22 a₀ n Hy Q11 Q12) y =
      (poly8' 0 (-a₀ ^ 2) 0 (a₀ ^ 2) 0 (a₀ ^ 2) 0 0 y * deriv (deriv Q11) y +
       poly8 (-a₀ ^ 2) 0 (-a₀ ^ 2) 0 (a₀ ^ 2) 0 (a₀ ^ 2) 0 0 y *
         deriv (deriv (deriv Q11)) y) +
      (poly8' (6 * a₀ ^ 2) 0 (8 * a₀ ^ 2) 0 (2 * a₀ ^ 2) 0 0 0 y * deriv Q11 y +
       poly8 0 (6 * a₀ ^ 2) 0 (8 * a₀ ^ 2) 0 (2 * a₀ ^ 2) 0 0 0 y * deriv (deriv Q11) y) +
      (poly8' 0 (2 * a₀ ^ 2 * (n : ℝ) ^ 2 + 2 * a₀ ^ 2 * (n : ℝ)) 0
         (a₀ ^ 2 * (n : ℝ) ^ 2 + a₀ ^ 2 * (n : ℝ)) 0 0 0 0 y * Q11 y +
       poly8 (a₀ ^ 2 * (n : ℝ) ^ 2 + a₀ ^ 2 * (n : ℝ)) 0
         (2 * a₀ ^ 2 * (n : ℝ) ^ 2 + 2 * a₀ ^ 2 * (n : ℝ)) 0
         (a₀ ^ 2 * (n : ℝ) ^ 2 + a₀ ^ 2 * (n : ℝ)) 0 0 0 0 y * deriv Q11 y) +
      (poly8' 0 0 0 (-4 * a₀ ^ 2 * (n : ℝ) - 4 * a₀ ^ 2) 0 0 0 0 y * deriv Q12 y +
       poly8 (4 * a₀ ^ 2 * (n : ℝ) + 4 * a₀ ^ 2) 0 0 0 (-4 * a₀ ^ 2 * (n : ℝ) - 4 * a₀ ^ 2)
         0 0 0 0 y * deriv (deriv Q12) y) +
      (poly8' (-8 * a₀ ^ 2 * (n : ℝ) - 8 * a₀ ^ 2) 0 0 0 0 0 0 0 y * Q12 y +
       poly8 0 (-8 * a₀ ^ 2 * (n : ℝ) - 8 * a₀ ^ 2) 0 0 0 0 0 0 0 y * deriv Q12 y) +
      (poly8' 0 0 0 (2 * (n : ℝ) + 2) 0 0 0 0 y * deriv Hy y +
       poly8 (-2 * (n : ℝ) - 2) 0 0 0 (2 * (n : ℝ) + 2) 0 0 0 0 y * deriv (deriv Hy) y) +
      (poly8' (4 * (n : ℝ) + 4) 0 0 0 0 0 0 0 y * Hy y +
       poly8 0 (4 * (n : ℝ) + 4) 0 0 0 0 0 0 0 y * deriv Hy y) := by
    have hEq : nhekAxisymNum22 a₀ n Hy Q11 Q12 =
        fun s => poly8 (-a₀ ^ 2) 0 (-a₀ ^ 2) 0 (a₀ ^ 2) 0 (a₀ ^ 2) 0 0 s *
            deriv (deriv Q11) s +
          poly8 0 (6 * a₀ ^ 2) 0 (8 * a₀ ^ 2) 0 (2 * a₀ ^ 2) 0 0 0 s * deriv Q11 s +
          poly8 (a₀ ^ 2 * (n : ℝ) ^ 2 + a₀ ^ 2 * (n : ℝ)) 0
            (2 * a₀ ^ 2 * (n : ℝ) ^ 2 + 2 * a₀ ^ 2 * (n : ℝ)) 0
            (a₀ ^ 2 * (n : ℝ) ^ 2 + a₀ ^ 2 * (n : ℝ)) 0 0 0 0 s * Q11 s +
          poly8 (4 * a₀ ^ 2 * (n : ℝ) + 4 * a₀ ^ 2) 0 0 0
            (-4 * a₀ ^ 2 * (n : ℝ) - 4 * a₀ ^ 2) 0 0 0 0 s * deriv Q12 s +
          poly8 0 (-8 * a₀ ^ 2 * (n : ℝ) - 8 * a₀ ^ 2) 0 0 0 0 0 0 0 s * Q12 s +
          poly8 (-2 * (n : ℝ) - 2) 0 0 0 (2 * (n : ℝ) + 2) 0 0 0 0 s * deriv Hy s +
          poly8 0 (4 * (n : ℝ) + 4) 0 0 0 0 0 0 0 s * Hy s := by
      ext s; unfold nhekAxisymNum22 poly8; ring
    rw [hEq]
    exact (((((((hasDerivAt_poly8_mul (-a₀ ^ 2) 0 (-a₀ ^ 2) 0 (a₀ ^ 2) 0 (a₀ ^ 2) 0 0 y
      hdQ11_3).fun_add
      (hasDerivAt_poly8_mul 0 (6 * a₀ ^ 2) 0 (8 * a₀ ^ 2) 0 (2 * a₀ ^ 2) 0 0 0 y hdQ11_2)).fun_add
      (hasDerivAt_poly8_mul (a₀ ^ 2 * (n : ℝ) ^ 2 + a₀ ^ 2 * (n : ℝ)) 0
        (2 * a₀ ^ 2 * (n : ℝ) ^ 2 + 2 * a₀ ^ 2 * (n : ℝ)) 0
        (a₀ ^ 2 * (n : ℝ) ^ 2 + a₀ ^ 2 * (n : ℝ)) 0 0 0 0 y hdQ11_1)).fun_add
      (hasDerivAt_poly8_mul (4 * a₀ ^ 2 * (n : ℝ) + 4 * a₀ ^ 2) 0 0 0
        (-4 * a₀ ^ 2 * (n : ℝ) - 4 * a₀ ^ 2) 0 0 0 0 y hdQ12_2)).fun_add
      (hasDerivAt_poly8_mul 0 (-8 * a₀ ^ 2 * (n : ℝ) - 8 * a₀ ^ 2) 0 0 0 0 0 0 0 y
        hdQ12_1)).fun_add
      (hasDerivAt_poly8_mul (-2 * (n : ℝ) - 2) 0 0 0 (2 * (n : ℝ) + 2) 0 0 0 0 y
        hdHy2)).fun_add
      (hasDerivAt_poly8_mul 0 (4 * (n : ℝ) + 4) 0 0 0 0 0 0 0 y hdHy1)).deriv
  have hd_N23 : deriv (nhekAxisymNum23 a₀ n Hy Hp Q11 Q12) y =
      (poly8' 0 (4 * a₀ ^ 2 * (n : ℝ) + 4 * a₀ ^ 2) 0 (4 * a₀ ^ 2 * (n : ℝ) + 4 * a₀ ^ 2) 0
         (-4 * a₀ ^ 2 * (n : ℝ) - 4 * a₀ ^ 2) 0 0 y * deriv Q11 y +
       poly8 (-4 * a₀ ^ 2 * (n : ℝ) - 4 * a₀ ^ 2) 0 (4 * a₀ ^ 2 * (n : ℝ) + 4 * a₀ ^ 2) 0
         (4 * a₀ ^ 2 * (n : ℝ) + 4 * a₀ ^ 2) 0 (-4 * a₀ ^ 2 * (n : ℝ) - 4 * a₀ ^ 2) 0 0 y *
         deriv (deriv Q11) y) +
      (poly8' 0 (2 * a₀ ^ 2 * (n : ℝ) ^ 2 + 18 * a₀ ^ 2 * (n : ℝ) + 16 * a₀ ^ 2) 0
         (-2 * a₀ ^ 2 * (n : ℝ) ^ 2 - 10 * a₀ ^ 2 * (n : ℝ) - 8 * a₀ ^ 2) 0
         (-2 * a₀ ^ 2 * (n : ℝ) ^ 2 - 2 * a₀ ^ 2 * (n : ℝ)) 0 0 y * Q12 y +
       poly8 (2 * a₀ ^ 2 * (n : ℝ) ^ 2 - 6 * a₀ ^ 2 * (n : ℝ) - 8 * a₀ ^ 2) 0
         (2 * a₀ ^ 2 * (n : ℝ) ^ 2 + 18 * a₀ ^ 2 * (n : ℝ) + 16 * a₀ ^ 2) 0
         (-2 * a₀ ^ 2 * (n : ℝ) ^ 2 - 10 * a₀ ^ 2 * (n : ℝ) - 8 * a₀ ^ 2) 0
         (-2 * a₀ ^ 2 * (n : ℝ) ^ 2 - 2 * a₀ ^ 2 * (n : ℝ)) 0 0 y * deriv Q12 y) +
      (poly8' 0 (-8 * (n : ℝ) - 8) 0 (4 * (n : ℝ) + 4) 0 0 0 0 y * Hy y +
       poly8 (4 * (n : ℝ) + 4) 0 (-8 * (n : ℝ) - 8) 0 (4 * (n : ℝ) + 4) 0 0 0 0 y *
         deriv Hy y) +
      (poly8' 0 (-(n : ℝ) - 1) 0 ((n : ℝ) + 1) 0 ((n : ℝ) + 1) 0 0 y * deriv Hp y +
       poly8 (-(n : ℝ) - 1) 0 (-(n : ℝ) - 1) 0 ((n : ℝ) + 1) 0 ((n : ℝ) + 1) 0 0 y *
         deriv (deriv Hp) y) +
      (poly8' (-4 * (n : ℝ) - 4) 0 (-4 * (n : ℝ) - 4) 0 0 0 0 0 y * Hp y +
       poly8 0 (-4 * (n : ℝ) - 4) 0 (-4 * (n : ℝ) - 4) 0 0 0 0 0 y * deriv Hp y) := by
    have hEq : nhekAxisymNum23 a₀ n Hy Hp Q11 Q12 =
        fun s => poly8 (-4 * a₀ ^ 2 * (n : ℝ) - 4 * a₀ ^ 2) 0 (4 * a₀ ^ 2 * (n : ℝ) + 4 * a₀ ^ 2)
            0 (4 * a₀ ^ 2 * (n : ℝ) + 4 * a₀ ^ 2) 0 (-4 * a₀ ^ 2 * (n : ℝ) - 4 * a₀ ^ 2) 0 0 s *
            deriv Q11 s +
          poly8 (2 * a₀ ^ 2 * (n : ℝ) ^ 2 - 6 * a₀ ^ 2 * (n : ℝ) - 8 * a₀ ^ 2) 0
            (2 * a₀ ^ 2 * (n : ℝ) ^ 2 + 18 * a₀ ^ 2 * (n : ℝ) + 16 * a₀ ^ 2) 0
            (-2 * a₀ ^ 2 * (n : ℝ) ^ 2 - 10 * a₀ ^ 2 * (n : ℝ) - 8 * a₀ ^ 2) 0
            (-2 * a₀ ^ 2 * (n : ℝ) ^ 2 - 2 * a₀ ^ 2 * (n : ℝ)) 0 0 s * Q12 s +
          poly8 (4 * (n : ℝ) + 4) 0 (-8 * (n : ℝ) - 8) 0 (4 * (n : ℝ) + 4) 0 0 0 0 s * Hy s +
          poly8 (-(n : ℝ) - 1) 0 (-(n : ℝ) - 1) 0 ((n : ℝ) + 1) 0 ((n : ℝ) + 1) 0 0 s *
            deriv Hp s +
          poly8 0 (-4 * (n : ℝ) - 4) 0 (-4 * (n : ℝ) - 4) 0 0 0 0 0 s * Hp s := by
      ext s; unfold nhekAxisymNum23 poly8; ring
    rw [hEq]
    exact (((((hasDerivAt_poly8_mul (-4 * a₀ ^ 2 * (n : ℝ) - 4 * a₀ ^ 2) 0
      (4 * a₀ ^ 2 * (n : ℝ) + 4 * a₀ ^ 2) 0 (4 * a₀ ^ 2 * (n : ℝ) + 4 * a₀ ^ 2) 0
      (-4 * a₀ ^ 2 * (n : ℝ) - 4 * a₀ ^ 2) 0 0 y hdQ11_2).fun_add
      (hasDerivAt_poly8_mul (2 * a₀ ^ 2 * (n : ℝ) ^ 2 - 6 * a₀ ^ 2 * (n : ℝ) - 8 * a₀ ^ 2) 0
        (2 * a₀ ^ 2 * (n : ℝ) ^ 2 + 18 * a₀ ^ 2 * (n : ℝ) + 16 * a₀ ^ 2) 0
        (-2 * a₀ ^ 2 * (n : ℝ) ^ 2 - 10 * a₀ ^ 2 * (n : ℝ) - 8 * a₀ ^ 2) 0
        (-2 * a₀ ^ 2 * (n : ℝ) ^ 2 - 2 * a₀ ^ 2 * (n : ℝ)) 0 0 y hdQ12_1)).fun_add
      (hasDerivAt_poly8_mul (4 * (n : ℝ) + 4) 0 (-8 * (n : ℝ) - 8) 0 (4 * (n : ℝ) + 4)
        0 0 0 0 y hdHy1)).fun_add
      (hasDerivAt_poly8_mul (-(n : ℝ) - 1) 0 (-(n : ℝ) - 1) 0 ((n : ℝ) + 1) 0 ((n : ℝ) + 1)
        0 0 y hdHp2)).fun_add
      (hasDerivAt_poly8_mul 0 (-4 * (n : ℝ) - 4) 0 (-4 * (n : ℝ) - 4) 0 0 0 0 0 y hdHp1)).deriv
  have hd_N01 : deriv (nhekAxisymNum01 a₀ n F Hy Hp Q11 Q12) y =
      (poly8' (2 * a₀ ^ 2) 0 0 0 (-2 * a₀ ^ 2) 0 0 0 y * deriv Q11 y +
       poly8 0 (2 * a₀ ^ 2) 0 0 0 (-2 * a₀ ^ 2) 0 0 0 y * deriv (deriv Q11) y) +
      (poly8' 0 (4 * a₀ ^ 2 * (n : ℝ) - 4 * a₀ ^ 2) 0 (-2 * a₀ ^ 2) 0 0 0 0 y * Q11 y +
       poly8 (-4 * a₀ ^ 2 * (n : ℝ) - 2 * a₀ ^ 2) 0 (4 * a₀ ^ 2 * (n : ℝ) - 4 * a₀ ^ 2) 0
         (-2 * a₀ ^ 2) 0 0 0 0 y * deriv Q11 y) +
      (poly8' 0 0 0 (2 * a₀ ^ 2) 0 0 0 0 y * deriv Q12 y +
       poly8 (-2 * a₀ ^ 2) 0 0 0 (2 * a₀ ^ 2) 0 0 0 0 y * deriv (deriv Q12) y) +
      (poly8' (-4 * a₀ ^ 2 * (n : ℝ) + 4 * a₀ ^ 2) 0 (4 * a₀ ^ 2 * (n : ℝ) + 4 * a₀ ^ 2)
         0 0 0 0 0 y * Q12 y +
       poly8 0 (-4 * a₀ ^ 2 * (n : ℝ) + 4 * a₀ ^ 2) 0 (4 * a₀ ^ 2 * (n : ℝ) + 4 * a₀ ^ 2)
         0 0 0 0 0 y * deriv Q12 y) +
      (poly8' 0 0 0 (-(n : ℝ) - 1) 0 0 0 0 y * deriv Hy y +
       poly8 ((n : ℝ) + 1) 0 0 0 (-(n : ℝ) - 1) 0 0 0 0 y * deriv (deriv Hy) y) +
      (poly8' (-2 * (n : ℝ) - 2) 0 (-2 * (n : ℝ) - 2) 0 0 0 0 0 y * Hy y +
       poly8 0 (-2 * (n : ℝ) - 2) 0 (-2 * (n : ℝ) - 2) 0 0 0 0 0 y * deriv Hy y) +
      (poly8' 0 (-(n : ℝ) ^ 2 - 3 * (n : ℝ) - 2) 0 0 0 0 0 0 y * Hp y +
       poly8 (-(n : ℝ) ^ 2 - 3 * (n : ℝ) - 2) 0 (-(n : ℝ) ^ 2 - 3 * (n : ℝ) - 2)
         0 0 0 0 0 0 y * deriv Hp y) +
      (poly8' 0 ((n : ℝ) ^ 2 + 3 * (n : ℝ) + 2) 0 0 0 0 0 0 y * F y +
       poly8 ((n : ℝ) ^ 2 + 3 * (n : ℝ) + 2) 0 ((n : ℝ) ^ 2 + 3 * (n : ℝ) + 2)
         0 0 0 0 0 0 y * deriv F y) := by
    have hEq : nhekAxisymNum01 a₀ n F Hy Hp Q11 Q12 =
        fun s => poly8 0 (2 * a₀ ^ 2) 0 0 0 (-2 * a₀ ^ 2) 0 0 0 s * deriv Q11 s +
          poly8 (-4 * a₀ ^ 2 * (n : ℝ) - 2 * a₀ ^ 2) 0 (4 * a₀ ^ 2 * (n : ℝ) - 4 * a₀ ^ 2) 0
            (-2 * a₀ ^ 2) 0 0 0 0 s * Q11 s +
          poly8 (-2 * a₀ ^ 2) 0 0 0 (2 * a₀ ^ 2) 0 0 0 0 s * deriv Q12 s +
          poly8 0 (-4 * a₀ ^ 2 * (n : ℝ) + 4 * a₀ ^ 2) 0 (4 * a₀ ^ 2 * (n : ℝ) + 4 * a₀ ^ 2)
            0 0 0 0 0 s * Q12 s +
          poly8 ((n : ℝ) + 1) 0 0 0 (-(n : ℝ) - 1) 0 0 0 0 s * deriv Hy s +
          poly8 0 (-2 * (n : ℝ) - 2) 0 (-2 * (n : ℝ) - 2) 0 0 0 0 0 s * Hy s +
          poly8 (-(n : ℝ) ^ 2 - 3 * (n : ℝ) - 2) 0 (-(n : ℝ) ^ 2 - 3 * (n : ℝ) - 2)
            0 0 0 0 0 0 s * Hp s +
          poly8 ((n : ℝ) ^ 2 + 3 * (n : ℝ) + 2) 0 ((n : ℝ) ^ 2 + 3 * (n : ℝ) + 2)
            0 0 0 0 0 0 s * F s := by
      ext s; unfold nhekAxisymNum01 poly8; ring
    rw [hEq]
    exact ((((((((hasDerivAt_poly8_mul 0 (2 * a₀ ^ 2) 0 0 0 (-2 * a₀ ^ 2) 0 0 0 y
      hdQ11_2).fun_add
      (hasDerivAt_poly8_mul (-4 * a₀ ^ 2 * (n : ℝ) - 2 * a₀ ^ 2) 0
        (4 * a₀ ^ 2 * (n : ℝ) - 4 * a₀ ^ 2) 0 (-2 * a₀ ^ 2) 0 0 0 0 y hdQ11_1)).fun_add
      (hasDerivAt_poly8_mul (-2 * a₀ ^ 2) 0 0 0 (2 * a₀ ^ 2) 0 0 0 0 y hdQ12_2)).fun_add
      (hasDerivAt_poly8_mul 0 (-4 * a₀ ^ 2 * (n : ℝ) + 4 * a₀ ^ 2) 0
        (4 * a₀ ^ 2 * (n : ℝ) + 4 * a₀ ^ 2) 0 0 0 0 0 y hdQ12_1)).fun_add
      (hasDerivAt_poly8_mul ((n : ℝ) + 1) 0 0 0 (-(n : ℝ) - 1) 0 0 0 0 y hdHy2)).fun_add
      (hasDerivAt_poly8_mul 0 (-2 * (n : ℝ) - 2) 0 (-2 * (n : ℝ) - 2) 0 0 0 0 0 y
        hdHy1)).fun_add
      (hasDerivAt_poly8_mul (-(n : ℝ) ^ 2 - 3 * (n : ℝ) - 2) 0
        (-(n : ℝ) ^ 2 - 3 * (n : ℝ) - 2) 0 0 0 0 0 0 y hdHp1)).fun_add
      (hasDerivAt_poly8_mul ((n : ℝ) ^ 2 + 3 * (n : ℝ) + 2) 0
        ((n : ℝ) ^ 2 + 3 * (n : ℝ) + 2) 0 0 0 0 0 0 y hdF1)).deriv
  have hd_N33 : deriv (nhekAxisymNum33 a₀ n Hy Hp Q11 Q12) y =
      (poly8' 0 0 0 (-4 * a₀ ^ 2) 0 0 0 (2 * a₀ ^ 2) y * deriv (deriv Q11) y +
       poly8 (2 * a₀ ^ 2) 0 0 0 (-4 * a₀ ^ 2) 0 0 0 (2 * a₀ ^ 2) y *
         deriv (deriv (deriv Q11)) y) +
      (poly8' (-12 * a₀ ^ 2) 0 (-4 * a₀ ^ 2) 0 (12 * a₀ ^ 2) 0 (4 * a₀ ^ 2) 0 y * deriv Q11 y +
       poly8 0 (-12 * a₀ ^ 2) 0 (-4 * a₀ ^ 2) 0 (12 * a₀ ^ 2) 0 (4 * a₀ ^ 2) 0 y *
         deriv (deriv Q11) y) +
      (poly8' 0 (2 * a₀ ^ 2 * (n : ℝ) ^ 2 + 34 * a₀ ^ 2 * (n : ℝ) + 32 * a₀ ^ 2) 0
         (-2 * a₀ ^ 2 * (n : ℝ) ^ 2 - 18 * a₀ ^ 2 * (n : ℝ) - 16 * a₀ ^ 2) 0
         (-2 * a₀ ^ 2 * (n : ℝ) ^ 2 - 2 * a₀ ^ 2 * (n : ℝ)) 0 0 y * Q11 y +
       poly8 (2 * a₀ ^ 2 * (n : ℝ) ^ 2 - 14 * a₀ ^ 2 * (n : ℝ) - 16 * a₀ ^ 2) 0
         (2 * a₀ ^ 2 * (n : ℝ) ^ 2 + 34 * a₀ ^ 2 * (n : ℝ) + 32 * a₀ ^ 2) 0
         (-2 * a₀ ^ 2 * (n : ℝ) ^ 2 - 18 * a₀ ^ 2 * (n : ℝ) - 16 * a₀ ^ 2) 0
         (-2 * a₀ ^ 2 * (n : ℝ) ^ 2 - 2 * a₀ ^ 2 * (n : ℝ)) 0 0 y * deriv Q11 y) +
      (poly8' (16 * a₀ ^ 2 * (n : ℝ) + 16 * a₀ ^ 2) 0 (-16 * a₀ ^ 2 * (n : ℝ) - 16 * a₀ ^ 2)
         0 0 0 0 0 y * Q12 y +
       poly8 0 (16 * a₀ ^ 2 * (n : ℝ) + 16 * a₀ ^ 2) 0 (-16 * a₀ ^ 2 * (n : ℝ) - 16 * a₀ ^ 2)
         0 0 0 0 0 y * deriv Q12 y) +
      (poly8' (-8 * (n : ℝ) - 8) 0 (8 * (n : ℝ) + 8) 0 0 0 0 0 y * Hy y +
       poly8 0 (-8 * (n : ℝ) - 8) 0 (8 * (n : ℝ) + 8) 0 0 0 0 0 y * deriv Hy y) +
      (poly8' 0 0 0 (4 * (n : ℝ) + 4) 0 0 0 0 y * Hp y +
       poly8 (-4 * (n : ℝ) - 4) 0 0 0 (4 * (n : ℝ) + 4) 0 0 0 0 y * deriv Hp y) := by
    have hEq : nhekAxisymNum33 a₀ n Hy Hp Q11 Q12 =
        fun s => poly8 (2 * a₀ ^ 2) 0 0 0 (-4 * a₀ ^ 2) 0 0 0 (2 * a₀ ^ 2) s *
            deriv (deriv Q11) s +
          poly8 0 (-12 * a₀ ^ 2) 0 (-4 * a₀ ^ 2) 0 (12 * a₀ ^ 2) 0 (4 * a₀ ^ 2) 0 s *
            deriv Q11 s +
          poly8 (2 * a₀ ^ 2 * (n : ℝ) ^ 2 - 14 * a₀ ^ 2 * (n : ℝ) - 16 * a₀ ^ 2) 0
            (2 * a₀ ^ 2 * (n : ℝ) ^ 2 + 34 * a₀ ^ 2 * (n : ℝ) + 32 * a₀ ^ 2) 0
            (-2 * a₀ ^ 2 * (n : ℝ) ^ 2 - 18 * a₀ ^ 2 * (n : ℝ) - 16 * a₀ ^ 2) 0
            (-2 * a₀ ^ 2 * (n : ℝ) ^ 2 - 2 * a₀ ^ 2 * (n : ℝ)) 0 0 s * Q11 s +
          poly8 0 (16 * a₀ ^ 2 * (n : ℝ) + 16 * a₀ ^ 2) 0
            (-16 * a₀ ^ 2 * (n : ℝ) - 16 * a₀ ^ 2) 0 0 0 0 0 s * Q12 s +
          poly8 0 (-8 * (n : ℝ) - 8) 0 (8 * (n : ℝ) + 8) 0 0 0 0 0 s * Hy s +
          poly8 (-4 * (n : ℝ) - 4) 0 0 0 (4 * (n : ℝ) + 4) 0 0 0 0 s * Hp s := by
      ext s; unfold nhekAxisymNum33 poly8; ring
    rw [hEq]
    exact ((((((hasDerivAt_poly8_mul (2 * a₀ ^ 2) 0 0 0 (-4 * a₀ ^ 2) 0 0 0 (2 * a₀ ^ 2) y
      hdQ11_3).fun_add
      (hasDerivAt_poly8_mul 0 (-12 * a₀ ^ 2) 0 (-4 * a₀ ^ 2) 0 (12 * a₀ ^ 2) 0 (4 * a₀ ^ 2) 0 y
        hdQ11_2)).fun_add
      (hasDerivAt_poly8_mul (2 * a₀ ^ 2 * (n : ℝ) ^ 2 - 14 * a₀ ^ 2 * (n : ℝ) - 16 * a₀ ^ 2) 0
        (2 * a₀ ^ 2 * (n : ℝ) ^ 2 + 34 * a₀ ^ 2 * (n : ℝ) + 32 * a₀ ^ 2) 0
        (-2 * a₀ ^ 2 * (n : ℝ) ^ 2 - 18 * a₀ ^ 2 * (n : ℝ) - 16 * a₀ ^ 2) 0
        (-2 * a₀ ^ 2 * (n : ℝ) ^ 2 - 2 * a₀ ^ 2 * (n : ℝ)) 0 0 y hdQ11_1)).fun_add
      (hasDerivAt_poly8_mul 0 (16 * a₀ ^ 2 * (n : ℝ) + 16 * a₀ ^ 2) 0
        (-16 * a₀ ^ 2 * (n : ℝ) - 16 * a₀ ^ 2) 0 0 0 0 0 y hdQ12_1)).fun_add
      (hasDerivAt_poly8_mul 0 (-8 * (n : ℝ) - 8) 0 (8 * (n : ℝ) + 8) 0 0 0 0 0 y
        hdHy1)).fun_add
      (hasDerivAt_poly8_mul (-4 * (n : ℝ) - 4) 0 0 0 (4 * (n : ℝ) + 4) 0 0 0 0 y hdHp1)).deriv
  have hd_N02 : deriv (nhekAxisymNum02 a₀ n F Hy Hp Q11 Q12) y =
      (poly8' (-24 * a₀ ^ 2 * (n : ℝ) - 48 * a₀ ^ 2) 0 (32 * a₀ ^ 2 * (n : ℝ) + 64 * a₀ ^ 2) 0
         (-8 * a₀ ^ 2 * (n : ℝ) - 16 * a₀ ^ 2) 0 0 0 y * Q11 y +
       poly8 0 (-24 * a₀ ^ 2 * (n : ℝ) - 48 * a₀ ^ 2) 0 (32 * a₀ ^ 2 * (n : ℝ) + 64 * a₀ ^ 2) 0
         (-8 * a₀ ^ 2 * (n : ℝ) - 16 * a₀ ^ 2) 0 0 0 y * deriv Q11 y) +
      (poly8' 0 (18 * a₀ ^ 2 * (n : ℝ) + 36 * a₀ ^ 2) 0 (-10 * a₀ ^ 2 * (n : ℝ) - 20 * a₀ ^ 2) 0
         (-2 * a₀ ^ 2 * (n : ℝ) - 4 * a₀ ^ 2) 0 0 y * Q12 y +
       poly8 (-6 * a₀ ^ 2 * (n : ℝ) - 12 * a₀ ^ 2) 0 (18 * a₀ ^ 2 * (n : ℝ) + 36 * a₀ ^ 2) 0
         (-10 * a₀ ^ 2 * (n : ℝ) - 20 * a₀ ^ 2) 0 (-2 * a₀ ^ 2 * (n : ℝ) - 4 * a₀ ^ 2) 0 0 y *
         deriv Q12 y) +
      (poly8' 0 ((n : ℝ) ^ 2 - 7 * (n : ℝ) - 18) 0 (-(n : ℝ) ^ 2 + 3 * (n : ℝ) + 10) 0
         (-(n : ℝ) ^ 2 - (n : ℝ) + 2) 0 0 y * Hy y +
       poly8 ((n : ℝ) ^ 2 + 5 * (n : ℝ) + 6) 0 ((n : ℝ) ^ 2 - 7 * (n : ℝ) - 18) 0
         (-(n : ℝ) ^ 2 + 3 * (n : ℝ) + 10) 0 (-(n : ℝ) ^ 2 - (n : ℝ) + 2) 0 0 y * deriv Hy y) +
      (poly8' 0 ((n : ℝ) + 2) 0 (-(n : ℝ) - 2) 0 (-(n : ℝ) - 2) 0 0 y * deriv Hp y +
       poly8 ((n : ℝ) + 2) 0 ((n : ℝ) + 2) 0 (-(n : ℝ) - 2) 0 (-(n : ℝ) - 2) 0 0 y *
         deriv (deriv Hp) y) +
      (poly8' (-8 * (n : ℝ) - 16) 0 (-4 * (n : ℝ) - 8) 0 (4 * (n : ℝ) + 8) 0 0 0 y * Hp y +
       poly8 0 (-8 * (n : ℝ) - 16) 0 (-4 * (n : ℝ) - 8) 0 (4 * (n : ℝ) + 8) 0 0 0 y *
         deriv Hp y) +
      (poly8' 0 (-(n : ℝ) - 2) 0 ((n : ℝ) + 2) 0 ((n : ℝ) + 2) 0 0 y * deriv F y +
       poly8 (-(n : ℝ) - 2) 0 (-(n : ℝ) - 2) 0 ((n : ℝ) + 2) 0 ((n : ℝ) + 2) 0 0 y *
         deriv (deriv F) y) +
      (poly8' (2 * (n : ℝ) + 4) 0 0 0 (-2 * (n : ℝ) - 4) 0 0 0 y * F y +
       poly8 0 (2 * (n : ℝ) + 4) 0 0 0 (-2 * (n : ℝ) - 4) 0 0 0 y * deriv F y) := by
    have hEq : nhekAxisymNum02 a₀ n F Hy Hp Q11 Q12 =
        fun s => poly8 0 (-24 * a₀ ^ 2 * (n : ℝ) - 48 * a₀ ^ 2) 0
            (32 * a₀ ^ 2 * (n : ℝ) + 64 * a₀ ^ 2) 0 (-8 * a₀ ^ 2 * (n : ℝ) - 16 * a₀ ^ 2)
            0 0 0 s * Q11 s +
          poly8 (-6 * a₀ ^ 2 * (n : ℝ) - 12 * a₀ ^ 2) 0 (18 * a₀ ^ 2 * (n : ℝ) + 36 * a₀ ^ 2) 0
            (-10 * a₀ ^ 2 * (n : ℝ) - 20 * a₀ ^ 2) 0 (-2 * a₀ ^ 2 * (n : ℝ) - 4 * a₀ ^ 2)
            0 0 s * Q12 s +
          poly8 ((n : ℝ) ^ 2 + 5 * (n : ℝ) + 6) 0 ((n : ℝ) ^ 2 - 7 * (n : ℝ) - 18) 0
            (-(n : ℝ) ^ 2 + 3 * (n : ℝ) + 10) 0 (-(n : ℝ) ^ 2 - (n : ℝ) + 2) 0 0 s * Hy s +
          poly8 ((n : ℝ) + 2) 0 ((n : ℝ) + 2) 0 (-(n : ℝ) - 2) 0 (-(n : ℝ) - 2) 0 0 s *
            deriv Hp s +
          poly8 0 (-8 * (n : ℝ) - 16) 0 (-4 * (n : ℝ) - 8) 0 (4 * (n : ℝ) + 8) 0 0 0 s * Hp s +
          poly8 (-(n : ℝ) - 2) 0 (-(n : ℝ) - 2) 0 ((n : ℝ) + 2) 0 ((n : ℝ) + 2) 0 0 s *
            deriv F s +
          poly8 0 (2 * (n : ℝ) + 4) 0 0 0 (-2 * (n : ℝ) - 4) 0 0 0 s * F s := by
      ext s; unfold nhekAxisymNum02 poly8; ring
    rw [hEq]
    exact (((((((hasDerivAt_poly8_mul 0 (-24 * a₀ ^ 2 * (n : ℝ) - 48 * a₀ ^ 2) 0
      (32 * a₀ ^ 2 * (n : ℝ) + 64 * a₀ ^ 2) 0 (-8 * a₀ ^ 2 * (n : ℝ) - 16 * a₀ ^ 2) 0 0 0 y
      hdQ11_1).fun_add
      (hasDerivAt_poly8_mul (-6 * a₀ ^ 2 * (n : ℝ) - 12 * a₀ ^ 2) 0
        (18 * a₀ ^ 2 * (n : ℝ) + 36 * a₀ ^ 2) 0 (-10 * a₀ ^ 2 * (n : ℝ) - 20 * a₀ ^ 2) 0
        (-2 * a₀ ^ 2 * (n : ℝ) - 4 * a₀ ^ 2) 0 0 y hdQ12_1)).fun_add
      (hasDerivAt_poly8_mul ((n : ℝ) ^ 2 + 5 * (n : ℝ) + 6) 0 ((n : ℝ) ^ 2 - 7 * (n : ℝ) - 18) 0
        (-(n : ℝ) ^ 2 + 3 * (n : ℝ) + 10) 0 (-(n : ℝ) ^ 2 - (n : ℝ) + 2) 0 0 y hdHy1)).fun_add
      (hasDerivAt_poly8_mul ((n : ℝ) + 2) 0 ((n : ℝ) + 2) 0 (-(n : ℝ) - 2) 0 (-(n : ℝ) - 2)
        0 0 y hdHp2)).fun_add
      (hasDerivAt_poly8_mul 0 (-8 * (n : ℝ) - 16) 0 (-4 * (n : ℝ) - 8) 0 (4 * (n : ℝ) + 8)
        0 0 0 y hdHp1)).fun_add
      (hasDerivAt_poly8_mul (-(n : ℝ) - 2) 0 (-(n : ℝ) - 2) 0 ((n : ℝ) + 2) 0 ((n : ℝ) + 2)
        0 0 y hdF2)).fun_add
      (hasDerivAt_poly8_mul 0 (2 * (n : ℝ) + 4) 0 0 0 (-2 * (n : ℝ) - 4) 0 0 0 y hdF1)).deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hd_N12]
    unfold nhekAxisymNum22 nhekAxisymNum33 nhekAxisymNum12 nhekAxisymNum13 poly8 poly8'; ring
  · rw [hd_N23]
    unfold nhekAxisymNum13 nhekAxisymNum03 nhekAxisymNum33 nhekAxisymNum23 poly8 poly8'; ring
  · rw [hd_N01, hd_N13, hd_N22, hd_N33]
    unfold nhekAxisymNum12 nhekAxisymNum02 nhekAxisymNum23 nhekAxisymNum01 nhekAxisymNum13
      nhekAxisymNum22 nhekAxisymNum33 poly8 poly8'; ring
  · rw [hd_N02]
    unfold nhekAxisymNum01 nhekAxisymNum00 nhekAxisymNum03 nhekAxisymNum02 poly8 poly8'; ring

lemma deriv_eq_zero_on_Ioo {g : ℝ → ℝ} (hg : ∀ s ∈ Ioo (-1 : ℝ) 1, g s = 0)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) : deriv g y = 0 := by
  have hev : g =ᶠ[nhds y] fun _ => (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with s hs
    exact hg s hs
  rw [hev.deriv_eq, deriv_const]

/-- **Contracted Bianchi propagation for axisymmetric trace-free NHEK perturbations**:
For `a₀ > 0` and `n ≥ 1`, if the 5 primary components `(0, 1), (1, 2), (1, 3), (2, 2), (2, 3)` of
`nhekAxisymRicci` vanish on `(-1, 1)`, then all 16 components `(μ, ν) ∈ Fin 4 × Fin 4` of
`nhekPalatini2D n (nhekAxisymB a₀ n F Hy Hp Q11 Q12)` vanish identically on `(-1, 1) × ℝ`. -/
theorem nhekAxisymRicci_eq_zero_of_primary {a₀ : ℝ} (ha₀ : 0 < a₀) {n : ℕ} (hn : 1 ≤ n)
    {F Hy Hp Q11 Q12 : ℝ → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hHy : ContDiff ℝ (⊤ : ℕ∞) Hy)
    (hHp : ContDiff ℝ (⊤ : ℕ∞) Hp)
    (hQ11 : ContDiff ℝ (⊤ : ℕ∞) Q11) (hQ12 : ContDiff ℝ (⊤ : ℕ∞) Q12)
    (h01 : ∀ y ∈ Ioo (-1 : ℝ) 1, nhekAxisymRicci a₀ n F Hy Hp Q11 Q12 0 1 y = 0)
    (h12 : ∀ y ∈ Ioo (-1 : ℝ) 1, nhekAxisymRicci a₀ n F Hy Hp Q11 Q12 1 2 y = 0)
    (h13 : ∀ y ∈ Ioo (-1 : ℝ) 1, nhekAxisymRicci a₀ n F Hy Hp Q11 Q12 1 3 y = 0)
    (h22 : ∀ y ∈ Ioo (-1 : ℝ) 1, nhekAxisymRicci a₀ n F Hy Hp Q11 Q12 2 2 y = 0)
    (h23 : ∀ y ∈ Ioo (-1 : ℝ) 1, nhekAxisymRicci a₀ n F Hy Hp Q11 Q12 2 3 y = 0) :
    ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ, ∀ μ ν : Fin 4,
      nhekPalatini2D n (nhekAxisymB a₀ n F Hy Hp Q11 Q12) μ ν y φ = 0 := by
  have ha2 : a₀ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt ha₀)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hN12 : ∀ s ∈ Ioo (-1 : ℝ) 1, nhekAxisymNum12 a₀ n Hy Q11 Q12 s = 0 := by
    intro s hs
    have hs1p : s ^ 2 + 1 ≠ 0 := by positivity
    have hs1y : s ^ 2 - 1 ≠ 0 := by nlinarith [hs.1, hs.2]
    have h0 := h12 s hs
    rw [(nhekAxisymRicci_11_12_13_22_23 ha₀ n hF hHy hHp hQ11 hQ12 hs).2.1] at h0
    exact (div_eq_zero_iff.mp h0).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha2) hs1y) hs1p)
  have hN13 : ∀ s ∈ Ioo (-1 : ℝ) 1, nhekAxisymNum13 a₀ n Hp Q11 Q12 s = 0 := by
    intro s hs
    have hs1p : s ^ 2 + 1 ≠ 0 := by positivity
    have h0 := h13 s hs
    rw [(nhekAxisymRicci_11_12_13_22_23 ha₀ n hF hHy hHp hQ11 hQ12 hs).2.2.1] at h0
    exact (div_eq_zero_iff.mp h0).resolve_right
      (mul_ne_zero (mul_ne_zero two_ne_zero ha2) (pow_ne_zero 2 hs1p))
  have hN22 : ∀ s ∈ Ioo (-1 : ℝ) 1, nhekAxisymNum22 a₀ n Hy Q11 Q12 s = 0 := by
    intro s hs
    have hs1p : s ^ 2 + 1 ≠ 0 := by positivity
    have hs1y : s ^ 2 - 1 ≠ 0 := by nlinarith [hs.1, hs.2]
    have h0 := h22 s hs
    rw [(nhekAxisymRicci_11_12_13_22_23 ha₀ n hF hHy hHp hQ11 hQ12 hs).2.2.2.1] at h0
    exact (div_eq_zero_iff.mp h0).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha2) hs1y) (pow_ne_zero 2 hs1p))
  have hN23 : ∀ s ∈ Ioo (-1 : ℝ) 1, nhekAxisymNum23 a₀ n Hy Hp Q11 Q12 s = 0 := by
    intro s hs
    have hs1p : s ^ 2 + 1 ≠ 0 := by positivity
    have hs1y : s ^ 2 - 1 ≠ 0 := by nlinarith [hs.1, hs.2]
    have h0 := h23 s hs
    rw [(nhekAxisymRicci_11_12_13_22_23 ha₀ n hF hHy hHp hQ11 hQ12 hs).2.2.2.2] at h0
    exact (div_eq_zero_iff.mp h0).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha2) hs1y) (pow_ne_zero 3 hs1p))
  have hN01 : ∀ s ∈ Ioo (-1 : ℝ) 1, nhekAxisymNum01 a₀ n F Hy Hp Q11 Q12 s = 0 := by
    intro s hs
    have hs1p : s ^ 2 + 1 ≠ 0 := by positivity
    have h0 := h01 s hs
    rw [(nhekAxisymRicci_01_33_02_03_00 ha₀ n hF hHy hHp hQ11 hQ12 hs).1] at h0
    exact (div_eq_zero_iff.mp h0).resolve_right
      (mul_ne_zero (mul_ne_zero two_ne_zero ha2) (pow_ne_zero 2 hs1p))
  have hN33 : ∀ s ∈ Ioo (-1 : ℝ) 1, nhekAxisymNum33 a₀ n Hy Hp Q11 Q12 s = 0 := by
    intro s hs
    have hb := (nhekAxisymNum_bianchi a₀ n hF hHy hHp hQ11 hQ12 s).1
    rw [hN22 s hs, deriv_eq_zero_on_Ioo hN12 hs, hN12 s hs, hN13 s hs] at hb
    have hmul : (n : ℝ) * nhekAxisymNum33 a₀ n Hy Hp Q11 Q12 s = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hn0
  have hN03 : ∀ s ∈ Ioo (-1 : ℝ) 1, nhekAxisymNum03 a₀ n Hy Hp Q11 Q12 s = 0 := by
    intro s hs
    have hb := (nhekAxisymNum_bianchi a₀ n hF hHy hHp hQ11 hQ12 s).2.1
    rw [hN13 s hs, hN33 s hs, deriv_eq_zero_on_Ioo hN23 hs, hN23 s hs] at hb
    have hmul : ((n : ℝ) + 1) * nhekAxisymNum03 a₀ n Hy Hp Q11 Q12 s = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hn1
  have hN02 : ∀ s ∈ Ioo (-1 : ℝ) 1, nhekAxisymNum02 a₀ n F Hy Hp Q11 Q12 s = 0 := by
    intro s hs
    have hb := (nhekAxisymNum_bianchi a₀ n hF hHy hHp hQ11 hQ12 s).2.2.1
    rw [hN12 s hs, hN23 s hs, deriv_eq_zero_on_Ioo hN01 hs, hN01 s hs,
        deriv_eq_zero_on_Ioo hN13 hs, hN13 s hs, deriv_eq_zero_on_Ioo hN22 hs, hN22 s hs,
        deriv_eq_zero_on_Ioo hN33 hs, hN33 s hs] at hb
    have hmul : (4 * ((n : ℝ) + 1)) * nhekAxisymNum02 a₀ n F Hy Hp Q11 Q12 s = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hn1)
  have hN00 : ∀ s ∈ Ioo (-1 : ℝ) 1, nhekAxisymNum00 a₀ n F Hy Hp Q11 Q12 s = 0 := by
    intro s hs
    have hb := (nhekAxisymNum_bianchi a₀ n hF hHy hHp hQ11 hQ12 s).2.2.2
    rw [hN01 s hs, hN03 s hs, deriv_eq_zero_on_Ioo hN02 hs, hN02 s hs] at hb
    have hmul : ((n : ℝ) + 2) * nhekAxisymNum00 a₀ n F Hy Hp Q11 Q12 s = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hn2
  intro y hy φ μ ν
  rw [nhekPalatini2D_nhekAxisymB_eq]
  have hsymm : ∀ a b : Fin 4,
      nhekAxisymRicci a₀ n F Hy Hp Q11 Q12 a b y =
        nhekAxisymRicci a₀ n F Hy Hp Q11 Q12 b a y := fun a b =>
    nhekPalatini2D_tf_symm ha₀ n (isSmooth2D_lift1D hF) (isSmooth2D_lift1D hHy)
      (isSmooth2D_lift1D hHp) (isSmooth2D_lift1D hQ11) (isSmooth2D_lift1D hQ12) hy 0 a b
  have h1 := nhekAxisymRicci_11_12_13_22_23 ha₀ n hF hHy hHp hQ11 hQ12 hy
  have h2 := nhekAxisymRicci_01_33_02_03_00 ha₀ n hF hHy hHp hQ11 hQ12 hy
  have hr33 : nhekAxisymRicci a₀ n F Hy Hp Q11 Q12 3 3 y = 0 := by
    rw [h2.2.1, hN33 y hy, zero_div]
  have hr02 : nhekAxisymRicci a₀ n F Hy Hp Q11 Q12 0 2 y = 0 := by
    rw [h2.2.2.1, hN02 y hy, zero_div]
  have hr03 : nhekAxisymRicci a₀ n F Hy Hp Q11 Q12 0 3 y = 0 := by
    rw [h2.2.2.2.1, hN03 y hy, zero_div]
  have hr00 : nhekAxisymRicci a₀ n F Hy Hp Q11 Q12 0 0 y = 0 := by
    rw [h2.2.2.2.2, hN00 y hy, zero_div]
  revert μ ν
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_
  · exact hr00
  · exact h01 y hy
  · exact hr02
  · exact hr03
  · rw [hsymm 1 0]; exact h01 y hy
  · exact h1.1
  · exact h12 y hy
  · exact h13 y hy
  · rw [hsymm 2 0]; exact hr02
  · rw [hsymm 2 1]; exact h12 y hy
  · exact h22 y hy
  · exact h23 y hy
  · rw [hsymm 3 0]; exact hr03
  · rw [hsymm 3 1]; exact h13 y hy
  · rw [hsymm 3 2]; exact h23 y hy
  · exact hr33

/-! ### 3. Globally pole-smooth 4D spin-2 NHEK vacuum eigenmodes (`dim_ℝ = 2` for every `n ≥ 2`) -/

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

/-- Globally smooth 1D eigenmode profile `Q_{11}(y)` on `ℝ` (vanishing at `y = ±1`). -/
def nhekEigenQ11 (n : ℕ) (c₁ c₂ y : ℝ) : ℝ :=
  (nhekEigenQ11NumPoly n c₁ c₂).eval y / (y ^ 2 + 1)

/-- Globally smooth 1D eigenmode profile `Q_{12}(y)` on `ℝ` (vanishing at `y = ±1`). -/
def nhekEigenQ12 (n : ℕ) (c₁ c₂ y : ℝ) : ℝ :=
  (nhekEigenQ12NumPoly n c₁ c₂).eval y / (y ^ 2 + 1)

/-- Globally smooth 1D eigenmode profile `H_y(y)` on `ℝ` (vanishing at `y = ±1`). -/
def nhekEigenHy (a₀ : ℝ) (n : ℕ) (c₁ c₂ y : ℝ) : ℝ :=
  (a₀ ^ 2 / ((n : ℝ) + 1)) * ((nhekEigenHyNumPoly n c₁ c₂).eval y / (y ^ 2 + 1))

/-- Globally smooth 1D eigenmode profile `H_φ(y)` on `ℝ` (vanishing at `y = ±1`). -/
def nhekEigenHp (a₀ : ℝ) (n : ℕ) (c₁ c₂ y : ℝ) : ℝ :=
  (a₀ ^ 2 / ((n : ℝ) + 1)) * ((nhekEigenHpNumPoly n c₁ c₂).eval y / (y ^ 2 + 1) ^ 2)

/-- Globally smooth 1D eigenmode profile `F(y)` on `ℝ`. -/
def nhekEigenF (a₀ : ℝ) (n : ℕ) (c₁ c₂ y : ℝ) : ℝ :=
  (a₀ ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
    ((nhekEigenFNumPoly n c₁ c₂).eval y / (y ^ 2 + 1) ^ 2)

/-- The globally pole-smooth 2-parameter family `(c₁, c₂) ∈ ℝ²` of axisymmetric order-`n` 4D
transverse vacuum eigenmodes on `nhekDomain4`: `c₁` parametrizes the electric (even-parity,
Weyl–Ernst multipole-realizable) spin-2 mode and `c₂` parametrizes the magnetic (odd-parity,
twist-odd) spin-2 mode. -/
def nhekSpin2EigenPert4 (a₀ : ℝ) (n : ℕ) (c₁ c₂ : ℝ) : Sym2Field4 :=
  nhekTransversePert4 a₀ n
    (fun y _ => nhekEigenF a₀ n c₁ c₂ y)
    (fun y _ => nhekEigenHy a₀ n c₁ c₂ y)
    (fun y _ => nhekEigenHp a₀ n c₁ c₂ y)
    (fun _ _ => 0)
    (fun y _ => nhekEigenQ11 n c₁ c₂ y)
    (fun y _ => nhekEigenQ12 n c₁ c₂ y)

lemma contDiff_eval_div_sq_add_one_pow (p : Polynomial ℝ) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => p.eval y / (y ^ 2 + 1) ^ k) := by
  have hden : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => (y ^ 2 + 1) ^ k) :=
    (((contDiff_id : ContDiff ℝ (⊤ : ℕ∞) fun y : ℝ => y).pow 2).add contDiff_const).pow k
  exact (contDiff_eval_poly p).div hden (fun y => pow_ne_zero k (by positivity))

lemma contDiff_nhekEigenQ11 (n : ℕ) (c₁ c₂ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (nhekEigenQ11 n c₁ c₂) := by
  have hEq : nhekEigenQ11 n c₁ c₂ =
      fun y => (nhekEigenQ11NumPoly n c₁ c₂).eval y / (y ^ 2 + 1) ^ 1 := by
    ext y; simp [nhekEigenQ11]
  rw [hEq]; exact contDiff_eval_div_sq_add_one_pow _ 1

lemma contDiff_nhekEigenQ12 (n : ℕ) (c₁ c₂ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (nhekEigenQ12 n c₁ c₂) := by
  have hEq : nhekEigenQ12 n c₁ c₂ =
      fun y => (nhekEigenQ12NumPoly n c₁ c₂).eval y / (y ^ 2 + 1) ^ 1 := by
    ext y; simp [nhekEigenQ12]
  rw [hEq]; exact contDiff_eval_div_sq_add_one_pow _ 1

lemma contDiff_nhekEigenHy (a₀ : ℝ) (n : ℕ) (c₁ c₂ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (nhekEigenHy a₀ n c₁ c₂) := by
  have hEq : nhekEigenHy a₀ n c₁ c₂ =
      fun y => (a₀ ^ 2 / ((n : ℝ) + 1)) *
        ((nhekEigenHyNumPoly n c₁ c₂).eval y / (y ^ 2 + 1) ^ 1) := by
    ext y; simp [nhekEigenHy]
  rw [hEq]; exact contDiff_const.mul (contDiff_eval_div_sq_add_one_pow _ 1)

lemma contDiff_nhekEigenHp (a₀ : ℝ) (n : ℕ) (c₁ c₂ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (nhekEigenHp a₀ n c₁ c₂) :=
  contDiff_const.mul (contDiff_eval_div_sq_add_one_pow _ 2)

lemma contDiff_nhekEigenF (a₀ : ℝ) (n : ℕ) (c₁ c₂ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (nhekEigenF a₀ n c₁ c₂) :=
  contDiff_const.mul (contDiff_eval_div_sq_add_one_pow _ 2)

lemma nhekSpin2Rot_nhekEigenQ (n : ℕ) (c₁ c₂ y φ : ℝ) :
    nhekSpin2RotW1 (fun s _ => nhekEigenQ11 n c₁ c₂ s) (fun s _ => nhekEigenQ12 n c₁ c₂ s) y φ =
      c₁ * spin2LegendreMode n y ∧
    nhekSpin2RotW2 (fun s _ => nhekEigenQ11 n c₁ c₂ s) (fun s _ => nhekEigenQ12 n c₁ c₂ s) y φ =
      c₂ * spin2LegendreMode n y := by
  have h1p : y ^ 2 + 1 ≠ 0 := by positivity
  have h1p' : 1 + y ^ 2 ≠ 0 := by positivity
  have hmode : spin2LegendreMode n y = (1 - y ^ 2) * (nhekEigenP2Poly n).eval y := by
    rw [spin2LegendreMode_eq_eval]
    unfold spin2LegendrePoly nhekEigenP2Poly
    simp [eval_mul, eval_sub, eval_one, eval_pow, eval_X]
  unfold nhekSpin2RotW1 nhekSpin2RotW2 nhekEigenQ11 nhekEigenQ12
    nhekEigenQ11NumPoly nhekEigenQ12NumPoly
  rw [hmode]
  simp only [eval_mul, eval_add, eval_sub, eval_one, eval_pow, eval_X, eval_C]
  constructor <;> (field_simp [h1p, h1p']; ring)

lemma nhekEigenQ_eq_nhekSpin2Inv (n : ℕ) (c₁ c₂ y φ : ℝ) :
    nhekEigenQ11 n c₁ c₂ y =
      nhekSpin2InvQ11 (fun s _ => c₁ * spin2LegendreMode n s)
        (fun s _ => c₂ * spin2LegendreMode n s) y φ ∧
    nhekEigenQ12 n c₁ c₂ y =
      nhekSpin2InvQ12 (fun s _ => c₁ * spin2LegendreMode n s)
        (fun s _ => c₂ * spin2LegendreMode n s) y φ := by
  have hrot := nhekSpin2Rot_nhekEigenQ n c₁ c₂ y φ
  have hinv := nhekSpin2Inv_rot
    (fun s _ => nhekEigenQ11 n c₁ c₂ s) (fun s _ => nhekEigenQ12 n c₁ c₂ s) y φ
  unfold nhekSpin2InvQ11 nhekSpin2InvQ12 at hinv ⊢
  dsimp only at hinv ⊢
  rw [← hrot.1, ← hrot.2]
  exact ⟨hinv.1.symm, hinv.2.symm⟩

/-- **Exact 16-component linearized Einstein vacuum satisfaction of `nhekSpin2EigenPert4`**:
For every `a₀ > 0`, `n ≥ 2`, and `(c₁, c₂) ∈ ℝ²`, all 16 components `(μ, ν) ∈ Fin 4 × Fin 4` of
`linearizedRicci4 (nhekMetric4 a₀) (nhekSpin2EigenPert4 a₀ n c₁ c₂)` vanish identically on the
entire two-sided horizon collar `nhekDomain4` (including across `{r = 0}`). -/
theorem linearizedRicci4_nhekSpin2EigenPert4_eq_zero {a₀ : ℝ} (ha₀ : 0 < a₀)
    {n : ℕ} (hn : 2 ≤ n) (c₁ c₂ : ℝ) :
    ∀ x ∈ nhekDomain4, ∀ μ ν : Fin 4,
      linearizedRicci4 (nhekMetric4 a₀) (nhekSpin2EigenPert4 a₀ n c₁ c₂) x μ ν = 0 := by
  let F := nhekEigenF a₀ n c₁ c₂
  let Hy := nhekEigenHy a₀ n c₁ c₂
  let Hp := nhekEigenHp a₀ n c₁ c₂
  let Q11 := nhekEigenQ11 n c₁ c₂
  let Q12 := nhekEigenQ12 n c₁ c₂
  have hF := contDiff_nhekEigenF a₀ n c₁ c₂
  have hHy := contDiff_nhekEigenHy a₀ n c₁ c₂
  have hHp := contDiff_nhekEigenHp a₀ n c₁ c₂
  have hQ11 := contDiff_nhekEigenQ11 n c₁ c₂
  have hQ12 := contDiff_nhekEigenQ12 n c₁ c₂
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hd_Q11 : ∀ y : ℝ, deriv Q11 y =
      ((nhekEigenQ11NumPoly n c₁ c₂).derivative.eval y * (y ^ 2 + 1) -
        2 * y * (nhekEigenQ11NumPoly n c₁ c₂).eval y) / (y ^ 2 + 1) ^ 2 := by
    intro y
    have hd := hasDerivAt_div_sq_add_one_pow 1 y ((nhekEigenQ11NumPoly n c₁ c₂).hasDerivAt y)
    have hEq : Q11 = fun s => (nhekEigenQ11NumPoly n c₁ c₂).eval s / (s ^ 2 + 1) ^ 1 := by
      ext s; simp [Q11, nhekEigenQ11]
    rw [hEq, hd.deriv]; ring
  have hd_Q12 : ∀ y : ℝ, deriv Q12 y =
      ((nhekEigenQ12NumPoly n c₁ c₂).derivative.eval y * (y ^ 2 + 1) -
        2 * y * (nhekEigenQ12NumPoly n c₁ c₂).eval y) / (y ^ 2 + 1) ^ 2 := by
    intro y
    have hd := hasDerivAt_div_sq_add_one_pow 1 y ((nhekEigenQ12NumPoly n c₁ c₂).hasDerivAt y)
    have hEq : Q12 = fun s => (nhekEigenQ12NumPoly n c₁ c₂).eval s / (s ^ 2 + 1) ^ 1 := by
      ext s; simp [Q12, nhekEigenQ12]
    rw [hEq, hd.deriv]; ring
  have hd_Hy : ∀ y : ℝ, ((n : ℝ) + 1) * deriv Hy y =
      a₀ ^ 2 * (((nhekEigenHyNumPoly n c₁ c₂).derivative.eval y * (y ^ 2 + 1) -
        2 * y * (nhekEigenHyNumPoly n c₁ c₂).eval y) / (y ^ 2 + 1) ^ 2) := by
    intro y
    have hd := (hasDerivAt_div_sq_add_one_pow 1 y
      ((nhekEigenHyNumPoly n c₁ c₂).hasDerivAt y)).const_mul (a₀ ^ 2 / ((n : ℝ) + 1))
    have hEq : Hy = fun s => (a₀ ^ 2 / ((n : ℝ) + 1)) *
        ((nhekEigenHyNumPoly n c₁ c₂).eval s / (s ^ 2 + 1) ^ 1) := by
      ext s; simp [Hy, nhekEigenHy]
    rw [hEq, hd.deriv]
    field_simp [hn1]; ring
  have hP2_deriv : (nhekEigenP2Poly n).derivative = nhekEigenP3Poly n := rfl
  -- Check `h12`, `h13`, `h01`:
  have h12 : ∀ y ∈ Ioo (-1 : ℝ) 1, nhekAxisymRicci a₀ n F Hy Hp Q11 Q12 1 2 y = 0 := by
    intro y hy
    have h1p : y ^ 2 + 1 ≠ 0 := by positivity
    rw [(nhekAxisymRicci_11_12_13_22_23 ha₀ n hF hHy hHp hQ11 hQ12 hy).2.1]
    suffices hnum : nhekAxisymNum12 a₀ n Hy Q11 Q12 y = 0 by rw [hnum, zero_div]
    unfold nhekAxisymNum12
    have hHy_mul : (n : ℝ) * ((n : ℝ) + 1) * (y ^ 2 - 1) * Hy y =
        (n : ℝ) * (y ^ 2 - 1) * (((n : ℝ) + 1) * Hy y) := by ring
    have hHy_val : ((n : ℝ) + 1) * Hy y =
        a₀ ^ 2 * ((nhekEigenHyNumPoly n c₁ c₂).eval y / (y ^ 2 + 1)) := by
      dsimp only [Hy]; unfold nhekEigenHy; field_simp [hn1]
    rw [hd_Q11 y, hHy_mul, hHy_val]
    dsimp only [Q11, Q12]
    unfold nhekEigenQ11 nhekEigenQ12 nhekEigenQ11NumPoly nhekEigenQ12NumPoly nhekEigenHyNumPoly
    simp only [derivative_mul, derivative_sub, derivative_pow,
      derivative_X, derivative_C, derivative_one, hP2_deriv, eval_mul, eval_add, eval_sub,
      eval_neg, eval_pow, eval_X, eval_C, eval_one, eval_zero, Nat.cast_ofNat]
    field_simp [h1p]; ring
  have h13 : ∀ y ∈ Ioo (-1 : ℝ) 1, nhekAxisymRicci a₀ n F Hy Hp Q11 Q12 1 3 y = 0 := by
    intro y hy
    have h1p : y ^ 2 + 1 ≠ 0 := by positivity
    rw [(nhekAxisymRicci_11_12_13_22_23 ha₀ n hF hHy hHp hQ11 hQ12 hy).2.2.1]
    suffices hnum : nhekAxisymNum13 a₀ n Hp Q11 Q12 y = 0 by rw [hnum, zero_div]
    unfold nhekAxisymNum13
    have hHp_mul : (n : ℝ) * ((n : ℝ) + 1) * (y ^ 2 + 1) * Hp y =
        (n : ℝ) * (y ^ 2 + 1) * (((n : ℝ) + 1) * Hp y) := by ring
    have hHp_val : ((n : ℝ) + 1) * Hp y =
        a₀ ^ 2 * ((nhekEigenHpNumPoly n c₁ c₂).eval y / (y ^ 2 + 1) ^ 2) := by
      dsimp only [Hp]; unfold nhekEigenHp; field_simp [hn1]
    rw [hd_Q12 y, hHp_mul, hHp_val]
    dsimp only [Q11, Q12]
    unfold nhekEigenQ11 nhekEigenQ12 nhekEigenQ12NumPoly nhekEigenQ11NumPoly nhekEigenHpNumPoly
    simp only [derivative_mul, derivative_add, derivative_sub, derivative_pow,
      derivative_X, derivative_C, derivative_one, hP2_deriv, eval_mul, eval_add, eval_sub,
      eval_neg, eval_pow, eval_X, eval_C, eval_one, eval_zero, Nat.cast_ofNat]
    field_simp [h1p]; ring
  have h01 : ∀ y ∈ Ioo (-1 : ℝ) 1, nhekAxisymRicci a₀ n F Hy Hp Q11 Q12 0 1 y = 0 := by
    intro y hy
    have h1p : y ^ 2 + 1 ≠ 0 := by positivity
    rw [(nhekAxisymRicci_01_33_02_03_00 ha₀ n hF hHy hHp hQ11 hQ12 hy).1]
    suffices hnum : nhekAxisymNum01 a₀ n F Hy Hp Q11 Q12 y = 0 by rw [hnum, zero_div]
    have hode2 : (1 - y ^ 2) * (nhekEigenP3Poly n).derivative.eval y -
        6 * y * (nhekEigenP3Poly n).eval y +
        ((n : ℝ) * ((n : ℝ) + 1) - 6) * (nhekEigenP2Poly n).eval y = 0 := by
      have hp := congr_arg (Polynomial.eval y) (legendrePoly_ode_deriv2 n)
      unfold nhekEigenP3Poly nhekEigenP2Poly
      simpa only [eval_add, eval_sub, eval_mul, eval_one, eval_pow, eval_X, eval_C, eval_zero]
        using hp
    have hP4 : (1 - y ^ 2) * (nhekEigenP3Poly n).derivative.eval y =
        6 * y * (nhekEigenP3Poly n).eval y -
          ((n : ℝ) * ((n : ℝ) + 1) - 6) * (nhekEigenP2Poly n).eval y := by
      linarith [hode2]
    have hHy_d_eval : (nhekEigenHyNumPoly n c₁ c₂).derivative.eval y =
        ((-3 * (4 * (n : ℝ) + 8) * y ^ 2 + (4 * (n : ℝ) + 10) - 10 * y ^ 4) * c₁ +
         (4 * (2 * (n : ℝ) - 2) * y ^ 3 - 2 * (4 * (n : ℝ) + 16) * y) * c₂) *
          (nhekEigenP2Poly n).eval y +
        ((-(4 * (n : ℝ) + 8) * y ^ 3 + (4 * (n : ℝ) + 10) * y - 2 * y ^ 5) * c₁ +
         ((2 * (n : ℝ) - 2) * y ^ 4 - (4 * (n : ℝ) + 16) * y ^ 2 + (2 * (n : ℝ) + 2)) * c₂) *
          (nhekEigenP3Poly n).eval y +
        ((-6 * y ^ 5 + 4 * y ^ 3 + 2 * y) * c₁ + (-10 * y ^ 4 + 2) * c₂) *
          (nhekEigenP3Poly n).eval y +
        ((y ^ 4 - 1) * c₁ + 2 * y * (y ^ 2 + 1) * c₂) *
          (6 * y * (nhekEigenP3Poly n).eval y -
            ((n : ℝ) * ((n : ℝ) + 1) - 6) * (nhekEigenP2Poly n).eval y) := by
      unfold nhekEigenHyNumPoly
      simp only [derivative_mul, derivative_add, derivative_sub, derivative_neg,
        derivative_pow, derivative_X, derivative_C, derivative_one, hP2_deriv, eval_mul, eval_add,
        eval_sub, eval_neg, eval_pow, eval_X, eval_C, eval_one, eval_zero, Nat.cast_ofNat]
      linear_combination ((y ^ 4 - 1) * c₁ + 2 * y * (y ^ 2 + 1) * c₂) * hP4
    unfold nhekAxisymNum01
    have hHyd_mul : ((n : ℝ) + 1) * (y ^ 4 - 1) * deriv Hy y =
        (y ^ 4 - 1) * (((n : ℝ) + 1) * deriv Hy y) := by ring
    have hHy_mul : 2 * ((n : ℝ) + 1) * y * (y ^ 2 + 1) * Hy y =
        2 * y * (y ^ 2 + 1) * (((n : ℝ) + 1) * Hy y) := by ring
    have hHy_val : ((n : ℝ) + 1) * Hy y =
        a₀ ^ 2 * ((nhekEigenHyNumPoly n c₁ c₂).eval y / (y ^ 2 + 1)) := by
      dsimp only [Hy]; unfold nhekEigenHy; field_simp [hn1]
    have hHp_val : ((n : ℝ) + 1) * ((n : ℝ) + 2) * (y ^ 2 + 1) * Hp y =
        a₀ ^ 2 * ((n : ℝ) + 2) * (y ^ 2 + 1) *
          ((nhekEigenHpNumPoly n c₁ c₂).eval y / (y ^ 2 + 1) ^ 2) := by
      dsimp only [Hp]; unfold nhekEigenHp; field_simp [hn1]
    have hF_val : ((n : ℝ) + 1) * ((n : ℝ) + 2) * (y ^ 2 + 1) * F y =
        a₀ ^ 2 * (y ^ 2 + 1) * ((nhekEigenFNumPoly n c₁ c₂).eval y / (y ^ 2 + 1) ^ 2) := by
      dsimp only [F]; unfold nhekEigenF; field_simp [hn1, hn2]
    rw [hd_Q11 y, hd_Q12 y, hHyd_mul, hd_Hy y, hHy_d_eval, hHy_mul, hHy_val, hHp_val, hF_val]
    dsimp only [Q11, Q12]
    unfold nhekEigenQ11 nhekEigenQ12 nhekEigenQ11NumPoly nhekEigenQ12NumPoly
      nhekEigenHyNumPoly nhekEigenHpNumPoly nhekEigenFNumPoly
    simp only [derivative_mul, derivative_add, derivative_sub, derivative_pow,
      derivative_X, derivative_C, derivative_one, hP2_deriv, eval_mul, eval_add, eval_sub,
      eval_neg, eval_pow, eval_X, eval_C, eval_one, eval_zero, Nat.cast_ofNat]
    generalize hP : y ^ 2 + 1 = P at h1p ⊢
    field_simp [h1p]; subst hP; ring
  -- Deduce `h22` and `h23` from `nhekTransverseSpin2Op_higher_iff` and `nhekPalatini2D_tf_spin2Op_iff`:
  have h12_2D : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
      nhekPalatini2D n (nhekAxisymB a₀ n F Hy Hp Q11 Q12) 1 2 y φ = 0 := by
    intro y hy φ; rw [nhekPalatini2D_nhekAxisymB_eq]; exact h12 y hy
  have h13_2D : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
      nhekPalatini2D n (nhekAxisymB a₀ n F Hy Hp Q11 Q12) 1 3 y φ = 0 := by
    intro y hy φ; rw [nhekPalatini2D_nhekAxisymB_eq]; exact h13 y hy
  have hw1_sm : IsSmooth2D (nhekSpin2RotW1 (fun s _ => Q11 s) (fun s _ => Q12 s)) :=
    isSmooth2D_nhekSpin2RotW1 (isSmooth2D_lift1D hQ11) (isSmooth2D_lift1D hQ12)
  have hw2_sm : IsSmooth2D (nhekSpin2RotW2 (fun s _ => Q11 s) (fun s _ => Q12 s)) :=
    isSmooth2D_nhekSpin2RotW2 (isSmooth2D_lift1D hQ11) (isSmooth2D_lift1D hQ12)
  have hw1_per : IsPeriodic2Pi (nhekSpin2RotW1 (fun s _ => Q11 s) (fun s _ => Q12 s)) :=
    isPeriodic2Pi_nhekSpin2RotW1 (isPeriodic2Pi_lift1D Q11) (isPeriodic2Pi_lift1D Q12)
  have hw2_per : IsPeriodic2Pi (nhekSpin2RotW2 (fun s _ => Q11 s) (fun s _ => Q12 s)) :=
    isPeriodic2Pi_nhekSpin2RotW2 (isPeriodic2Pi_lift1D Q11) (isPeriodic2Pi_lift1D Q12)
  have hspin : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
      nhekTransverseSpin2Op n
        (nhekSpin2RotW1 (fun s _ => Q11 s) (fun s _ => Q12 s))
        (nhekSpin2RotW2 (fun s _ => Q11 s) (fun s _ => Q12 s)) y φ = (0, 0) :=
    (nhekTransverseSpin2Op_higher_iff hn hw1_sm hw2_sm hw1_per hw2_per).mpr
      ⟨c₁, c₂, fun y _ φ => nhekSpin2Rot_nhekEigenQ n c₁ c₂ y φ⟩
  have h22_23 := (nhekPalatini2D_tf_spin2Op_iff ha₀ (by omega)
    (isSmooth2D_lift1D hF) (isSmooth2D_lift1D hHy) (isSmooth2D_lift1D hHp)
    (isSmooth2D_lift1D hQ11) (isSmooth2D_lift1D hQ12) h12_2D h13_2D).mpr hspin
  have h22 : ∀ y ∈ Ioo (-1 : ℝ) 1, nhekAxisymRicci a₀ n F Hy Hp Q11 Q12 2 2 y = 0 :=
    fun y hy => (h22_23 y hy 0).1
  have h23 : ∀ y ∈ Ioo (-1 : ℝ) 1, nhekAxisymRicci a₀ n F Hy Hp Q11 Q12 2 3 y = 0 :=
    fun y hy => (h22_23 y hy 0).2
  have hall_2D := nhekAxisymRicci_eq_zero_of_primary ha₀ (by omega)
    hF hHy hHp hQ11 hQ12 h01 h12 h13 h22 h23
  -- Lift from `Ioo (-1) 1 × ℝ` to `{x ∈ nhekDomain4 | x 1 ≠ 0}`, extend across `{x 1 = 0}`,
  -- and convert `palatiniRicci4` to `linearizedRicci4`:
  have hz0 : IsSmooth2D (fun _ _ : ℝ => (0 : ℝ)) := contDiff_const
  have hH_cd : ∀ a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => nhekSpin2EigenPert4 a₀ n c₁ c₂ z a b) nhekDomain4 :=
    contDiffOn_nhekTransversePert4 a₀ n
      (isSmooth2D_lift1D hF) (isSmooth2D_lift1D hHy) (isSmooth2D_lift1D hHp)
      hz0 (isSmooth2D_lift1D hQ11) (isSmooth2D_lift1D hQ12)
  have hpal_zero : ∀ x ∈ nhekDomain4, ∀ μ ν : Fin 4,
      palatiniRicci4 (nhekMetric4 a₀) (nhekSpin2EigenPert4 a₀ n c₁ c₂) x μ ν = 0 := by
    intro x hx μ ν
    refine eq_zero_on_of_eq_zero_off_coord_zero4 1 isOpen_nhekDomain4
      (contDiffOn_palatiniRicci4_nhek ha₀ hH_cd μ ν).continuousOn (fun z hz hz1 => ?_) x hx
    unfold nhekSpin2EigenPert4
    rw [palatiniRicci4_nhekTransversePert4_eq_2D ha₀ n
      (isSmooth2D_lift1D hF) (isSmooth2D_lift1D hHy) (isSmooth2D_lift1D hHp)
      hz0
      (isSmooth2D_lift1D hQ11) (isSmooth2D_lift1D hQ12) hz hz1 μ ν]
    change nhekRadialPow n (nhekWeight μ + nhekWeight ν) (z 1) *
      nhekPalatini2D n (nhekAxisymB a₀ n F Hy Hp Q11 Q12) μ ν (z 2) (z 3) = 0
    rw [hall_2D (z 2) (abs_lt.mp hz) (z 3) μ ν, mul_zero]
  intro x hx μ ν
  rw [linearizedRicci4_eq_palatiniRicci4 isOpen_nhekDomain4 hx
    (fun a b => (contDiffOn_nhekMetric4 a₀ a b).of_le (by simp))
    (fun a b => (hH_cd a b).of_le (by simp))
    (ne_of_lt (isLorentzianMetric4_nhekMetric4 ha₀ x hx).det_neg) μ ν]
  exact hpal_zero x hx μ ν

/-! ### 4. Flagship non-axisymmetric `n = 1` rigidity and all-order `n ≥ 2` classification -/

/-- Local congruence of `nhekPalatini2D` on `(-1, 1) × ℝ`. -/
lemma nhekPalatini2D_congr_Ioo (a₀ : ℝ) (n : ℕ)
    {fn₁ hyn₁ hpn₁ tau₁ q11₁ q12₁ fn₂ hyn₂ hpn₂ tau₂ q11₂ q12₂ : ℝ → ℝ → ℝ}
    (hfn : ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ t : ℝ, fn₁ s t = fn₂ s t)
    (hhyn : ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ t : ℝ, hyn₁ s t = hyn₂ s t)
    (hhpn : ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ t : ℝ, hpn₁ s t = hpn₂ s t)
    (htau : ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ t : ℝ, tau₁ s t = tau₂ s t)
    (hq11 : ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ t : ℝ, q11₁ s t = q11₂ s t)
    (hq12 : ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ t : ℝ, q12₁ s t = q12₂ s t)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ : ℝ) (μ ν : Fin 4) :
    nhekPalatini2D n (nhekLinChristoffel2D a₀ n fn₁ hyn₁ hpn₁ tau₁ q11₁ q12₁) μ ν y φ =
      nhekPalatini2D n (nhekLinChristoffel2D a₀ n fn₂ hyn₂ hpn₂ tau₂ q11₂ q12₂) μ ν y φ := by
  have hpert : ∀ {s : ℝ}, s ∈ Ioo (-1 : ℝ) 1 → ∀ (t : ℝ) (a b : Fin 4),
      nhekPert2D a₀ fn₁ hyn₁ hpn₁ tau₁ q11₁ q12₁ a b s t =
        nhekPert2D a₀ fn₂ hyn₂ hpn₂ tau₂ q11₂ q12₂ a b s t := by
    intro s hs t a b
    unfold nhekPert2D
    rw [hfn s hs t, hhyn s hs t, hhpn s hs t, htau s hs t, hq11 s hs t, hq12 s hs t]
  have hB : ∀ {s : ℝ}, s ∈ Ioo (-1 : ℝ) 1 → ∀ (t : ℝ) (σ α β : Fin 4),
      nhekLinChristoffel2D a₀ n fn₁ hyn₁ hpn₁ tau₁ q11₁ q12₁ σ α β s t =
        nhekLinChristoffel2D a₀ n fn₂ hyn₂ hpn₂ tau₂ q11₂ q12₂ σ α β s t := by
    intro s hs t σ α β
    have hpy : ∀ a b : Fin 4,
        pderivY (nhekPert2D a₀ fn₁ hyn₁ hpn₁ tau₁ q11₁ q12₁ a b) s t =
          pderivY (nhekPert2D a₀ fn₂ hyn₂ hpn₂ tau₂ q11₂ q12₂ a b) s t := by
      intro a b; unfold pderivY
      have hev : (fun r => nhekPert2D a₀ fn₁ hyn₁ hpn₁ tau₁ q11₁ q12₁ a b r t) =ᶠ[nhds s]
          (fun r => nhekPert2D a₀ fn₂ hyn₂ hpn₂ tau₂ q11₂ q12₂ a b r t) := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
        exact hpert hr t a b
      exact hev.deriv_eq
    have hpp : ∀ a b : Fin 4,
        pderivPhi (nhekPert2D a₀ fn₁ hyn₁ hpn₁ tau₁ q11₁ q12₁ a b) s t =
          pderivPhi (nhekPert2D a₀ fn₂ hyn₂ hpn₂ tau₂ q11₂ q12₂ a b) s t := by
      intro a b; unfold pderivPhi
      rw [funext fun u => hpert hs u a b]
    unfold nhekLinChristoffel2D nhekKoszulPert2D nhekDPert2D
    simp only [hpert hs t, hpy, hpp]
  have hB_py : ∀ σ α β : Fin 4,
      pderivY (nhekLinChristoffel2D a₀ n fn₁ hyn₁ hpn₁ tau₁ q11₁ q12₁ σ α β) y φ =
        pderivY (nhekLinChristoffel2D a₀ n fn₂ hyn₂ hpn₂ tau₂ q11₂ q12₂ σ α β) y φ := by
    intro σ α β; unfold pderivY
    have hev : (fun r => nhekLinChristoffel2D a₀ n fn₁ hyn₁ hpn₁ tau₁ q11₁ q12₁ σ α β r φ) =ᶠ[nhds y]
        (fun r => nhekLinChristoffel2D a₀ n fn₂ hyn₂ hpn₂ tau₂ q11₂ q12₂ σ α β r φ) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with r hr
      exact hB hr φ σ α β
    exact hev.deriv_eq
  have hB_pp : ∀ σ α β : Fin 4,
      pderivPhi (nhekLinChristoffel2D a₀ n fn₁ hyn₁ hpn₁ tau₁ q11₁ q12₁ σ α β) y φ =
        pderivPhi (nhekLinChristoffel2D a₀ n fn₂ hyn₂ hpn₂ tau₂ q11₂ q12₂ σ α β) y φ := by
    intro σ α β; unfold pderivPhi
    rw [funext fun u => hB hy u σ α β]
  unfold nhekPalatini2D
  simp only [hB hy φ, hB_py, hB_pp]

/-- Open-domain congruence of `palatiniRicci4`. -/
lemma palatiniRicci4_congr_on_open {g₀ H₁ H₂ : Sym2Field4} {Ω : Set Vec4} {x : Vec4}
    (hΩ : IsOpen Ω) (hx : x ∈ Ω) (hH : ∀ z ∈ Ω, H₁ z = H₂ z) (μ ν : Fin 4) :
    palatiniRicci4 g₀ H₁ x μ ν = palatiniRicci4 g₀ H₂ x μ ν := by
  have hlin : ∀ {z : Vec4}, z ∈ Ω → ∀ σ α β : Fin 4,
      linearizedChristoffel4 g₀ H₁ z σ α β = linearizedChristoffel4 g₀ H₂ z σ α β := by
    intro z hz σ α β
    have hp : ∀ u a b : Fin 4,
        pderiv4 u (fun w => H₁ w a b) z = pderiv4 u (fun w => H₂ w a b) z := by
      intro u a b
      refine pderiv4_eq_of_eventuallyEq ?_ u
      filter_upwards [hΩ.mem_nhds hz] with w hw
      rw [hH w hw]
    unfold linearizedChristoffel4 koszulBracket4
    simp only [hp, hH z hz]
  unfold palatiniRicci4
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hd1 : pderiv4 σ (fun z => linearizedChristoffel4 g₀ H₁ z σ ν μ) x =
      pderiv4 σ (fun z => linearizedChristoffel4 g₀ H₂ z σ ν μ) x := by
    refine pderiv4_eq_of_eventuallyEq ?_ σ
    filter_upwards [hΩ.mem_nhds hx] with z hz
    exact hlin hz σ ν μ
  have hd2 : pderiv4 ν (fun z => linearizedChristoffel4 g₀ H₁ z σ σ μ) x =
      pderiv4 ν (fun z => linearizedChristoffel4 g₀ H₂ z σ σ μ) x := by
    refine pderiv4_eq_of_eventuallyEq ?_ ν
    filter_upwards [hΩ.mem_nhds hx] with z hz
    exact hlin hz σ σ μ
  rw [hd1, hd2]
  simp only [hlin hx]

/-- Residual vanishing lemma: for any `n ≥ 1`, if a smooth 2D transverse perturbation has
`τ = q₁₁ = q₁₂ = 0` on `[-1, 1] × ℝ` and vanishing `(1, 2), (1, 3), (0, 1)` linearized Ricci
components on `(-1, 1) × ℝ`, then `fn = hyn = hpn = 0` on `[-1, 1] × ℝ`. -/
lemma nhek_residual_zero_of_q_tau_zero {a₀ : ℝ} (ha₀ : 0 < a₀) {n : ℕ} (hn : 1 ≤ n)
    {fn hyn hpn tau q11 q12 : ℝ → ℝ → ℝ}
    (hfn : IsSmooth2D fn) (hhyn : IsSmooth2D hyn) (hhpn : IsSmooth2D hpn)
    (htau0 : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ : ℝ, tau y φ = 0)
    (hq11_0 : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ : ℝ, q11 y φ = 0)
    (hq12_0 : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ : ℝ, q12 y φ = 0)
    (h12 : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
      nhekPalatini2D n (nhekLinChristoffel2D a₀ n fn hyn hpn tau q11 q12) 1 2 y φ = 0)
    (h13 : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
      nhekPalatini2D n (nhekLinChristoffel2D a₀ n fn hyn hpn tau q11 q12) 1 3 y φ = 0)
    (h01 : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
      nhekPalatini2D n (nhekLinChristoffel2D a₀ n fn hyn hpn tau q11 q12) 0 1 y φ = 0) :
    ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ : ℝ, fn y φ = 0 ∧ hyn y φ = 0 ∧ hpn y φ = 0 := by
  have ha2 : a₀ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt ha₀)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hz0 : IsSmooth2D (fun _ _ : ℝ => (0 : ℝ)) := contDiff_const
  have hhyn_Ioo : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ, hyn y φ = 0 := by
    intro y hy φ
    have h1p : y ^ 2 + 1 ≠ 0 := by positivity
    have h1y : y ^ 2 - 1 ≠ 0 := by nlinarith [hy.1, hy.2]
    have h0 := h12 y hy φ
    rw [nhekPalatini2D_congr_Ioo a₀ n (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun s hs t => htau0 s (Ioo_subset_Icc_self hs) t)
      (fun s hs t => hq11_0 s (Ioo_subset_Icc_self hs) t)
      (fun s hs t => hq12_0 s (Ioo_subset_Icc_self hs) t) hy φ 1 2,
      nhekPalatini2D_tf_12 ha₀ n hfn hhyn hhpn hz0 hz0 hy φ] at h0
    simp only [pderivY_zero, pderivPhi_zero, mul_zero, add_zero, sub_zero, zero_add] at h0
    have hnum := (div_eq_zero_iff.mp h0).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha2) h1y) h1p)
    have hmul : ((n : ℝ) * (2 * ((n : ℝ) + 1) * (y ^ 2 - 1))) * hyn y φ = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left
      (mul_ne_zero hn0 (mul_ne_zero (mul_ne_zero two_ne_zero hn1) h1y))
  have hhpn_Ioo : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ, hpn y φ = 0 := by
    intro y hy φ
    have h1p : y ^ 2 + 1 ≠ 0 := by positivity
    have h0 := h13 y hy φ
    rw [nhekPalatini2D_congr_Ioo a₀ n (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun s hs t => htau0 s (Ioo_subset_Icc_self hs) t)
      (fun s hs t => hq11_0 s (Ioo_subset_Icc_self hs) t)
      (fun s hs t => hq12_0 s (Ioo_subset_Icc_self hs) t) hy φ 1 3,
      nhekPalatini2D_tf_13 ha₀ n hfn hhyn hhpn hz0 hz0 hy φ] at h0
    simp only [pderivY_zero, pderivPhi_zero, mul_zero, sub_zero, zero_add] at h0
    have hnum := (div_eq_zero_iff.mp h0).resolve_right
      (mul_ne_zero (mul_ne_zero two_ne_zero ha2) (pow_ne_zero 2 h1p))
    have hmul : ((n : ℝ) * (((n : ℝ) + 1) * (y ^ 2 + 1))) * hpn y φ = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hn0 (mul_ne_zero hn1 h1p))
  have hfn_Ioo : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ, fn y φ = 0 := by
    intro y hy φ
    have h1p : y ^ 2 + 1 ≠ 0 := by positivity
    have h0 := h01 y hy φ
    rw [nhekPalatini2D_congr_Ioo a₀ n (fun _ _ _ => rfl) hhyn_Ioo hhpn_Ioo
      (fun s hs t => htau0 s (Ioo_subset_Icc_self hs) t)
      (fun s hs t => hq11_0 s (Ioo_subset_Icc_self hs) t)
      (fun s hs t => hq12_0 s (Ioo_subset_Icc_self hs) t) hy φ 0 1,
      nhekPalatini2D_pureFn_01 ha₀ n hfn hy φ] at h0
    have hnum := (div_eq_zero_iff.mp h0).resolve_right
      (mul_ne_zero (mul_ne_zero two_ne_zero ha2) h1p)
    have hmul : (((n : ℝ) + 1) * ((n : ℝ) + 2)) * fn y φ = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hn1 hn2)
  have hcont_1D : ∀ {g : ℝ → ℝ → ℝ}, IsSmooth2D g → ∀ φ : ℝ, Continuous (fun y => g y φ) :=
    fun hg φ => hg.continuous.comp (continuous_id.prodMk continuous_const)
  intro y hy φ
  exact ⟨eq_zero_on_Icc_of_eq_zero_on_Ioo_cont (hcont_1D hfn φ) (fun s hs => hfn_Ioo s hs φ) y hy,
         eq_zero_on_Icc_of_eq_zero_on_Ioo_cont (hcont_1D hhyn φ) (fun s hs => hhyn_Ioo s hs φ) y hy,
         eq_zero_on_Icc_of_eq_zero_on_Ioo_cont (hcont_1D hhpn φ) (fun s hs => hhpn_Ioo s hs φ) y hy⟩

/-- **Main Theorem 1(a) — Non-axisymmetric `n = 1` 4D transverse horizon rigidity (`iff`)**:
Without assuming axisymmetry (`∂_φ = 0` is derived, not assumed) or pole boundary conditions, a
smooth `2π`-periodic trace-fixed (`τ₁ = 0`) order-`1` transverse deformation satisfies all 16
components of `linearizedRicci4 (nhekMetric4 a₀) H = 0` on `nhekDomain4` if and only if all five
profile functions vanish identically on `[-1, 1] × ℝ` (resolving Li–Lucietti 2016's open
non-axisymmetric `n = 1` rigidity problem). -/
theorem nhek_transverse_n1_rigidity {a₀ : ℝ} (ha₀ : 0 < a₀)
    {fn hyn hpn q11 q12 : ℝ → ℝ → ℝ}
    (hfn : IsSmooth2D fn) (hhyn : IsSmooth2D hyn) (hhpn : IsSmooth2D hpn)
    (hq11 : IsSmooth2D q11) (hq12 : IsSmooth2D q12)
    (hper_q11 : IsPeriodic2Pi q11) (hper_q12 : IsPeriodic2Pi q12) :
    (∀ x ∈ nhekDomain4, ∀ μ ν : Fin 4,
      linearizedRicci4 (nhekMetric4 a₀)
        (nhekTransversePert4 a₀ 1 fn hyn hpn (fun _ _ => 0) q11 q12) x μ ν = 0) ↔
    (∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ : ℝ,
      fn y φ = 0 ∧ hyn y φ = 0 ∧ hpn y φ = 0 ∧ q11 y φ = 0 ∧ q12 y φ = 0) := by
  have hz0 : IsSmooth2D (fun _ _ : ℝ => (0 : ℝ)) := contDiff_const
  let H := nhekTransversePert4 a₀ 1 fn hyn hpn (fun _ _ => 0) q11 q12
  have hH_cd : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => H z a b) nhekDomain4 :=
    contDiffOn_nhekTransversePert4 a₀ 1 hfn hhyn hhpn hz0 hq11 hq12
  constructor
  · intro hlin
    have h2D : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ, ∀ μ ν : Fin 4,
        nhekPalatini2D 1 (nhekLinChristoffel2D a₀ 1 fn hyn hpn (fun _ _ => 0) q11 q12)
          μ ν y φ = 0 := by
      intro y hy φ μ ν
      let x := mkVec4 0 1 y φ
      have hx : x ∈ nhekDomain4 := by
        change |x 2| < 1; simp [x, abs_lt, hy.1, hy.2]
      have hx1 : x 1 ≠ 0 := by simp [x]
      have h0 := hlin x hx μ ν
      rw [linearizedRicci4_eq_palatiniRicci4 isOpen_nhekDomain4 hx
        (fun a b => (contDiffOn_nhekMetric4 a₀ a b).of_le (by simp))
        (fun a b => (hH_cd a b).of_le (by simp))
        (ne_of_lt (isLorentzianMetric4_nhekMetric4 ha₀ x hx).det_neg) μ ν] at h0
      dsimp only [H] at h0
      rw [palatiniRicci4_nhekTransversePert4_eq_2D ha₀ 1 hfn hhyn hhpn hz0 hq11 hq12
        hx hx1 μ ν] at h0
      have hr1 : nhekRadialPow 1 (nhekWeight μ + nhekWeight ν) (x 1) ≠ 0 :=
        nhekRadialPow_ne_zero 1 _ hx1
      simpa [x] using (mul_eq_zero.mp h0).resolve_left hr1
    have hspin := (nhekPalatini2D_tf_spin2Op_iff ha₀ (le_refl 1)
      hfn hhyn hhpn hq11 hq12
      (fun y hy φ => h2D y hy φ 1 2) (fun y hy φ => h2D y hy φ 1 3)).mp
      (fun y hy φ => ⟨h2D y hy φ 2 2, h2D y hy φ 2 3⟩)
    have hw_zero := nhekTransverseSpin2Op_n1_eq_zero
      (isSmooth2D_nhekSpin2RotW1 hq11 hq12) (isSmooth2D_nhekSpin2RotW2 hq11 hq12)
      (isPeriodic2Pi_nhekSpin2RotW1 hper_q11 hper_q12)
      (isPeriodic2Pi_nhekSpin2RotW2 hper_q11 hper_q12) hspin
    have hq11_0 : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ : ℝ, q11 y φ = 0 := by
      intro y hy φ
      rw [← (nhekSpin2Inv_rot q11 q12 y φ).1]
      unfold nhekSpin2InvQ11
      rw [(hw_zero y hy φ).1, (hw_zero y hy φ).2]; ring
    have hq12_0 : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ : ℝ, q12 y φ = 0 := by
      intro y hy φ
      rw [← (nhekSpin2Inv_rot q11 q12 y φ).2]
      unfold nhekSpin2InvQ12
      rw [(hw_zero y hy φ).1, (hw_zero y hy φ).2]; ring
    have hres := nhek_residual_zero_of_q_tau_zero ha₀ (le_refl 1) hfn hhyn hhpn
      (fun _ _ _ => rfl) hq11_0 hq12_0
      (fun y hy φ => h2D y hy φ 1 2) (fun y hy φ => h2D y hy φ 1 3)
      (fun y hy φ => h2D y hy φ 0 1)
    intro y hy φ
    exact ⟨(hres y hy φ).1, (hres y hy φ).2.1, (hres y hy φ).2.2, hq11_0 y hy φ, hq12_0 y hy φ⟩
  · intro hzero x hx μ ν
    let H0 := nhekTransversePert4 a₀ 1 (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
      (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    have hH0_eq : ∀ z : Vec4, H0 z = 0 := by
      intro z; ext a b
      revert a b
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        simp [H0, nhekTransversePert4]
    have hH_eq_0 : ∀ z ∈ nhekDomain4, H z = (fun w => H w - H w) z := by
      intro z hz
      have hy : z 2 ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self (abs_lt.mp hz)
      have hz_all := hzero (z 2) hy (z 3)
      dsimp only
      rw [sub_self, ← hH0_eq z]
      dsimp only [H, H0]
      unfold nhekTransversePert4
      dsimp only
      rw [hz_all.1, hz_all.2.1, hz_all.2.2.1, hz_all.2.2.2.1, hz_all.2.2.2.2]
    rw [linearizedRicci4_eq_palatiniRicci4 isOpen_nhekDomain4 hx
      (fun a b => (contDiffOn_nhekMetric4 a₀ a b).of_le (by simp))
      (fun a b => (hH_cd a b).of_le (by simp))
      (ne_of_lt (isLorentzianMetric4_nhekMetric4 ha₀ x hx).det_neg) μ ν,
      palatiniRicci4_congr_on_open isOpen_nhekDomain4 hx hH_eq_0 μ ν,
      palatiniRicci4_sub isOpen_nhekDomain4 hx
        (fun a b => (contDiffOn_nhekMetric4 a₀ a b).of_le (by simp))
        (fun a b => (hH_cd a b).of_le (by simp))
        (fun a b => (hH_cd a b).of_le (by simp))
        (ne_of_lt (isLorentzianMetric4_nhekMetric4 ha₀ x hx).det_neg) μ ν,
      sub_self]

/-- **Main Theorem 1(b) — All-order `n ≥ 2` non-axisymmetric 4D transverse vacuum classification
(`iff`)**: Without assuming axisymmetry (`∂_φ = 0` is derived, not assumed), trace-vanishing
(`τ_n = 0` is derived from the `(r, r)` vacuum equation), or pole boundary conditions, a smooth
`2π`-periodic order-`n` (`n ≥ 2`) transverse deformation solves all 16 components of
`linearizedRicci4 (nhekMetric4 a₀) H = 0` on `nhekDomain4` if and only if `τ_n = 0` and there exist
`(c₁, c₂) ∈ ℝ²` matching the globally pole-smooth axisymmetric 4D spin-2 eigenmode
`nhekSpin2EigenPert4 a₀ n c₁ c₂` on `[-1, 1] × ℝ`. -/
theorem nhek_transverse_higher_order_classification {a₀ : ℝ} (ha₀ : 0 < a₀)
    {n : ℕ} (hn : 2 ≤ n)
    {fn hyn hpn tau q11 q12 : ℝ → ℝ → ℝ}
    (hfn : IsSmooth2D fn) (hhyn : IsSmooth2D hyn) (hhpn : IsSmooth2D hpn)
    (htau : IsSmooth2D tau) (hq11 : IsSmooth2D q11) (hq12 : IsSmooth2D q12)
    (hper_q11 : IsPeriodic2Pi q11) (hper_q12 : IsPeriodic2Pi q12) :
    (∀ x ∈ nhekDomain4, ∀ μ ν : Fin 4,
      linearizedRicci4 (nhekMetric4 a₀)
        (nhekTransversePert4 a₀ n fn hyn hpn tau q11 q12) x μ ν = 0) ↔
    (∃ c₁ c₂ : ℝ, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ : ℝ,
      tau y φ = 0 ∧
      fn y φ = nhekEigenF a₀ n c₁ c₂ y ∧
      hyn y φ = nhekEigenHy a₀ n c₁ c₂ y ∧
      hpn y φ = nhekEigenHp a₀ n c₁ c₂ y ∧
      q11 y φ = nhekEigenQ11 n c₁ c₂ y ∧
      q12 y φ = nhekEigenQ12 n c₁ c₂ y) := by
  let H := nhekTransversePert4 a₀ n fn hyn hpn tau q11 q12
  have hH_cd : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => H z a b) nhekDomain4 :=
    contDiffOn_nhekTransversePert4 a₀ n hfn hhyn hhpn htau hq11 hq12
  constructor
  · intro hlin
    have h2D : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ, ∀ μ ν : Fin 4,
        nhekPalatini2D n (nhekLinChristoffel2D a₀ n fn hyn hpn tau q11 q12) μ ν y φ = 0 := by
      intro y hy φ μ ν
      let x := mkVec4 0 1 y φ
      have hx : x ∈ nhekDomain4 := by
        change |x 2| < 1; simp [x, abs_lt, hy.1, hy.2]
      have hx1 : x 1 ≠ 0 := by simp [x]
      have h0 := hlin x hx μ ν
      rw [linearizedRicci4_eq_palatiniRicci4 isOpen_nhekDomain4 hx
        (fun a b => (contDiffOn_nhekMetric4 a₀ a b).of_le (by simp))
        (fun a b => (hH_cd a b).of_le (by simp))
        (ne_of_lt (isLorentzianMetric4_nhekMetric4 ha₀ x hx).det_neg) μ ν] at h0
      dsimp only [H] at h0
      rw [palatiniRicci4_nhekTransversePert4_eq_2D ha₀ n hfn hhyn hhpn htau hq11 hq12
        hx hx1 μ ν] at h0
      have hr1 : nhekRadialPow n (nhekWeight μ + nhekWeight ν) (x 1) ≠ 0 :=
        nhekRadialPow_ne_zero n _ hx1
      simpa [x] using (mul_eq_zero.mp h0).resolve_left hr1
    -- Step 1: `(1, 1)` component forces `tau = 0` on `[-1, 1] × ℝ`:
    have htau_Ioo : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ, tau y φ = 0 := by
      intro y hy φ
      have h11 := h2D y hy φ 1 1
      rw [nhekPalatini2D_11 ha₀ n hhyn hhpn htau hq11 hq12 hy φ] at h11
      have hcoeff : -((n : ℝ) * ((n : ℝ) - 1) / 2) ≠ 0 := by
        have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        intro hc; nlinarith
      exact (mul_eq_zero.mp h11).resolve_left hcoeff
    have htau0 : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ : ℝ, tau y φ = 0 := fun y hy φ =>
      eq_zero_on_Icc_of_eq_zero_on_Ioo_cont
        (htau.continuous.comp (continuous_id.prodMk continuous_const))
        (fun s hs => htau_Ioo s hs φ) y hy
    have h2D_tf : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ, ∀ μ ν : Fin 4,
        nhekPalatini2D n (nhekLinChristoffel2D a₀ n fn hyn hpn (fun _ _ => 0) q11 q12)
          μ ν y φ = 0 := by
      intro y hy φ μ ν
      rw [← nhekPalatini2D_congr_Ioo a₀ n (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        htau_Ioo (fun _ _ _ => rfl) (fun _ _ _ => rfl) hy φ μ ν]
      exact h2D y hy φ μ ν
    -- Step 2: Spin-2 spectrum classifies `(q11, q12)`:
    have hspin := (nhekPalatini2D_tf_spin2Op_iff ha₀ (by omega)
      hfn hhyn hhpn hq11 hq12
      (fun y hy φ => h2D_tf y hy φ 1 2) (fun y hy φ => h2D_tf y hy φ 1 3)).mp
      (fun y hy φ => ⟨h2D_tf y hy φ 2 2, h2D_tf y hy φ 2 3⟩)
    obtain ⟨c₁, c₂, hw_mode⟩ := (nhekTransverseSpin2Op_higher_iff hn
      (isSmooth2D_nhekSpin2RotW1 hq11 hq12) (isSmooth2D_nhekSpin2RotW2 hq11 hq12)
      (isPeriodic2Pi_nhekSpin2RotW1 hper_q11 hper_q12)
      (isPeriodic2Pi_nhekSpin2RotW2 hper_q11 hper_q12)).mp hspin
    have hq11_eq : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ : ℝ, q11 y φ = nhekEigenQ11 n c₁ c₂ y := by
      intro y hy φ
      rw [← (nhekSpin2Inv_rot q11 q12 y φ).1, (nhekEigenQ_eq_nhekSpin2Inv n c₁ c₂ y φ).1]
      unfold nhekSpin2InvQ11
      rw [(hw_mode y hy φ).1, (hw_mode y hy φ).2]
    have hq12_eq : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ : ℝ, q12 y φ = nhekEigenQ12 n c₁ c₂ y := by
      intro y hy φ
      rw [← (nhekSpin2Inv_rot q11 q12 y φ).2, (nhekEigenQ_eq_nhekSpin2Inv n c₁ c₂ y φ).2]
      unfold nhekSpin2InvQ12
      rw [(hw_mode y hy φ).1, (hw_mode y hy φ).2]
    -- Step 3: Subtract `nhekSpin2EigenPert4 a₀ n c₁ c₂` and apply `nhek_residual_zero_of_q_tau_zero`:
    let dfn : ℝ → ℝ → ℝ := fun s t => fn s t - nhekEigenF a₀ n c₁ c₂ s
    let dhyn : ℝ → ℝ → ℝ := fun s t => hyn s t - nhekEigenHy a₀ n c₁ c₂ s
    let dhpn : ℝ → ℝ → ℝ := fun s t => hpn s t - nhekEigenHp a₀ n c₁ c₂ s
    let dq11 : ℝ → ℝ → ℝ := fun s t => q11 s t - nhekEigenQ11 n c₁ c₂ s
    let dq12 : ℝ → ℝ → ℝ := fun s t => q12 s t - nhekEigenQ12 n c₁ c₂ s
    have hdfn : IsSmooth2D dfn :=
      hfn.sub (isSmooth2D_lift1D (contDiff_nhekEigenF a₀ n c₁ c₂))
    have hdhyn : IsSmooth2D dhyn :=
      hhyn.sub (isSmooth2D_lift1D (contDiff_nhekEigenHy a₀ n c₁ c₂))
    have hdhpn : IsSmooth2D dhpn :=
      hhpn.sub (isSmooth2D_lift1D (contDiff_nhekEigenHp a₀ n c₁ c₂))
    have hdq11 : IsSmooth2D dq11 :=
      hq11.sub (isSmooth2D_lift1D (contDiff_nhekEigenQ11 n c₁ c₂))
    have hdq12 : IsSmooth2D dq12 :=
      hq12.sub (isSmooth2D_lift1D (contDiff_nhekEigenQ12 n c₁ c₂))
    let H_eig := nhekSpin2EigenPert4 a₀ n c₁ c₂
    let H_diff := nhekTransversePert4 a₀ n dfn dhyn dhpn tau dq11 dq12
    have hH_eig_cd : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => H_eig z a b) nhekDomain4 :=
      contDiffOn_nhekTransversePert4 a₀ n
        (isSmooth2D_lift1D (contDiff_nhekEigenF a₀ n c₁ c₂))
        (isSmooth2D_lift1D (contDiff_nhekEigenHy a₀ n c₁ c₂))
        (isSmooth2D_lift1D (contDiff_nhekEigenHp a₀ n c₁ c₂))
        contDiff_const
        (isSmooth2D_lift1D (contDiff_nhekEigenQ11 n c₁ c₂))
        (isSmooth2D_lift1D (contDiff_nhekEigenQ12 n c₁ c₂))
    have hH_sub_eq : ∀ z : Vec4, H_diff z = H z - H_eig z := by
      intro z; ext a b
      revert a b
      refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      · simp only [H_diff, H, H_eig, nhekSpin2EigenPert4, nhekTransversePert4,
          dfn, dhyn, dhpn, dq11, dq12, Matrix.sub_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
        ring
    have h2D_diff : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ, ∀ μ ν : Fin 4,
        nhekPalatini2D n (nhekLinChristoffel2D a₀ n dfn dhyn dhpn tau dq11 dq12) μ ν y φ = 0 := by
      intro y hy φ μ ν
      let x := mkVec4 0 1 y φ
      have hx : x ∈ nhekDomain4 := by
        change |x 2| < 1; simp [x, abs_lt, hy.1, hy.2]
      have hx1 : x 1 ≠ 0 := by simp [x]
      have hp_diff : palatiniRicci4 (nhekMetric4 a₀) H_diff x μ ν = 0 := by
        rw [palatiniRicci4_congr_on_open isOpen_nhekDomain4 hx
          (fun z _ => hH_sub_eq z) μ ν,
          palatiniRicci4_sub isOpen_nhekDomain4 hx
            (fun a b => (contDiffOn_nhekMetric4 a₀ a b).of_le (by simp))
            (fun a b => (hH_cd a b).of_le (by simp))
            (fun a b => (hH_eig_cd a b).of_le (by simp))
            (ne_of_lt (isLorentzianMetric4_nhekMetric4 ha₀ x hx).det_neg) μ ν,
          ← linearizedRicci4_eq_palatiniRicci4 isOpen_nhekDomain4 hx
            (fun a b => (contDiffOn_nhekMetric4 a₀ a b).of_le (by simp))
            (fun a b => (hH_cd a b).of_le (by simp))
            (ne_of_lt (isLorentzianMetric4_nhekMetric4 ha₀ x hx).det_neg) μ ν,
          ← linearizedRicci4_eq_palatiniRicci4 isOpen_nhekDomain4 hx
            (fun a b => (contDiffOn_nhekMetric4 a₀ a b).of_le (by simp))
            (fun a b => (hH_eig_cd a b).of_le (by simp))
            (ne_of_lt (isLorentzianMetric4_nhekMetric4 ha₀ x hx).det_neg) μ ν,
          hlin x hx μ ν,
          linearizedRicci4_nhekSpin2EigenPert4_eq_zero ha₀ hn c₁ c₂ x hx μ ν,
          sub_self]
      dsimp only [H_diff] at hp_diff
      rw [palatiniRicci4_nhekTransversePert4_eq_2D ha₀ n hdfn hdhyn hdhpn htau hdq11 hdq12
        hx hx1 μ ν] at hp_diff
      have hr1 : nhekRadialPow n (nhekWeight μ + nhekWeight ν) (x 1) ≠ 0 :=
        nhekRadialPow_ne_zero n _ hx1
      simpa [x] using (mul_eq_zero.mp hp_diff).resolve_left hr1
    have hres := nhek_residual_zero_of_q_tau_zero ha₀ (by omega) hdfn hdhyn hdhpn
      htau0
      (fun y hy φ => sub_eq_zero.mpr (hq11_eq y hy φ))
      (fun y hy φ => sub_eq_zero.mpr (hq12_eq y hy φ))
      (fun y hy φ => h2D_diff y hy φ 1 2)
      (fun y hy φ => h2D_diff y hy φ 1 3)
      (fun y hy φ => h2D_diff y hy φ 0 1)
    refine ⟨c₁, c₂, fun y hy φ => ⟨htau0 y hy φ, ?_, ?_, ?_, hq11_eq y hy φ, hq12_eq y hy φ⟩⟩
    · exact sub_eq_zero.mp (hres y hy φ).1
    · exact sub_eq_zero.mp (hres y hy φ).2.1
    · exact sub_eq_zero.mp (hres y hy φ).2.2
  · rintro ⟨c₁, c₂, hmatch⟩ x hx μ ν
    let H_eig := nhekSpin2EigenPert4 a₀ n c₁ c₂
    have hH_eig_cd : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => H_eig z a b) nhekDomain4 :=
      contDiffOn_nhekTransversePert4 a₀ n
        (isSmooth2D_lift1D (contDiff_nhekEigenF a₀ n c₁ c₂))
        (isSmooth2D_lift1D (contDiff_nhekEigenHy a₀ n c₁ c₂))
        (isSmooth2D_lift1D (contDiff_nhekEigenHp a₀ n c₁ c₂))
        contDiff_const
        (isSmooth2D_lift1D (contDiff_nhekEigenQ11 n c₁ c₂))
        (isSmooth2D_lift1D (contDiff_nhekEigenQ12 n c₁ c₂))
    have hH_eq : ∀ z ∈ nhekDomain4, H z = H_eig z := by
      intro z hz
      have hy : z 2 ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self (abs_lt.mp hz)
      obtain ⟨ht, hf, hhy, hhp, hq1, hq2⟩ := hmatch (z 2) hy (z 3)
      dsimp only [H, H_eig]
      unfold nhekSpin2EigenPert4 nhekTransversePert4
      dsimp only
      rw [ht, hf, hhy, hhp, hq1, hq2]
    rw [linearizedRicci4_eq_palatiniRicci4 isOpen_nhekDomain4 hx
      (fun a b => (contDiffOn_nhekMetric4 a₀ a b).of_le (by simp))
      (fun a b => (hH_cd a b).of_le (by simp))
      (ne_of_lt (isLorentzianMetric4_nhekMetric4 ha₀ x hx).det_neg) μ ν,
      palatiniRicci4_congr_on_open isOpen_nhekDomain4 hx hH_eq μ ν,
      ← linearizedRicci4_eq_palatiniRicci4 isOpen_nhekDomain4 hx
        (fun a b => (contDiffOn_nhekMetric4 a₀ a b).of_le (by simp))
        (fun a b => (hH_eig_cd a b).of_le (by simp))
        (ne_of_lt (isLorentzianMetric4_nhekMetric4 ha₀ x hx).det_neg) μ ν]
    exact linearizedRicci4_nhekSpin2EigenPert4_eq_zero ha₀ hn c₁ c₂ x hx μ ν

/-- **2D real parameter uniqueness (`dim_ℝ = 2`) of `nhekSpin2EigenPert4` on `nhekDomain4`**:
For `a₀ > 0` and `n ≥ 2`, two spin-2 eigenmodes `nhekSpin2EigenPert4 a₀ n c₁ c₂` and
`nhekSpin2EigenPert4 a₀ n c₁' c₂'` agree on `nhekDomain4` if and only if `(c₁, c₂) = (c₁', c₂')`. -/
theorem nhekSpin2EigenPert4_unique {a₀ : ℝ} (ha₀ : 0 < a₀) {n : ℕ} (hn : 2 ≤ n)
    (c₁ c₂ c₁' c₂' : ℝ) :
    (∀ x ∈ nhekDomain4,
      nhekSpin2EigenPert4 a₀ n c₁ c₂ x = nhekSpin2EigenPert4 a₀ n c₁' c₂' x) ↔
    (c₁ = c₁' ∧ c₂ = c₂') := by
  constructor
  · intro heq
    have ha2 : 2 * a₀ ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 (ne_of_gt ha₀))
    refine spin2LegendreMode_coeff_unique hn fun y hy => ?_
    let x := mkVec4 0 1 y 0
    have hx : x ∈ nhekDomain4 := by
      change |x 2| < 1; simp [x, abs_lt, hy.1, hy.2]
    have hgyy : extKerrGyy a₀ y ≠ 0 := ne_of_gt (extKerrGyy_pos ha₀ hx)
    have h22 := congr_fun (congr_fun (heq x hx) 2) 2
    have h23 := congr_fun (congr_fun (heq x hx) 2) 3
    simp only [nhekSpin2EigenPert4, nhekTransversePert4, x, mkVec4_one, mkVec4_two, one_pow,
      one_mul, zero_div, add_zero, Matrix.of_apply, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons] at h22 h23
    have hq11 : nhekEigenQ11 n c₁ c₂ y = nhekEigenQ11 n c₁' c₂' y := mul_left_cancel₀ hgyy h22
    have hq12 : nhekEigenQ12 n c₁ c₂ y = nhekEigenQ12 n c₁' c₂' y := mul_left_cancel₀ ha2 h23
    have hr1 := nhekSpin2Rot_nhekEigenQ n c₁ c₂ y 0
    have hr2 := nhekSpin2Rot_nhekEigenQ n c₁' c₂' y 0
    unfold nhekSpin2RotW1 nhekSpin2RotW2 at hr1 hr2
    dsimp only at hr1 hr2
    rw [← hr1.1, ← hr2.1, ← hr1.2, ← hr2.2, hq11, hq12]
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩ _ _; rfl

end TruthMines.BlackHoleUniqueness
