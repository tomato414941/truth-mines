module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TruthMines.Core.LinearAlgebra.Unitary
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNHaar

/-!
# `SU(N)` Center Characters, `𝔰𝔲(N)` Exponential Curves, and Fundamental Schur–Weingarten Moments

Shared representation-theoretic and Haar-moment foundations on
`SUN N := Matrix.specialUnitaryGroup (Fin N) ℂ` with normalized bi-invariant probability Haar
measure `sunHaar N`, consolidating the `𝔰𝔲(N)` exponential map from the 4D plaquette-correlation
package and generalizing the `SU(3)` center and fundamental Haar moment calculus to arbitrary `N`
(Schur 1905; Weyl, *The Classical Groups* (1939); Creutz, *J. Math. Phys.* **19** (1978),
2043–2046, Eqs. (6)–(10); Collins–Śniady, *Commun. Math. Phys.* **264** (2006), 773–795):

1. **Cyclic Center `ℤ_N ↪ SU(N)` and Character Sum Vanishing**:
   - `centerScalar N k` (`exp(2πi k / N)`), `centerScalar_zero`, `centerScalar_add`,
     `centerScalar_eq_one_iff`, `sum_centerScalar_eq_zero` (`∑ k : ZMod N, centerScalar N k = 0`
     for `N ≥ 2`), and the center subgroup embedding `centerPhase N k : SUN N` with
     `centerPhase_zero`, `centerPhase_mul`, and `centerPhase_inv`.
2. **Determinant-`1` `𝔰𝔲(N)` Exponential Curves and Adjoint Schur Annihilation**:
   - `trace_hermitianBasis`, `det_unitaryExp_eq_one_of_trace_eq_zero`, and `sunExp B hBH hBtr t`;
   - Adjoint action `sunAdjoint`, `sunAdjoint_trace`, and `integral_sunHaar_conj_entry_eq_zero`
     (`∫_{SU(N)} (g X g⁻¹)_{ab} dμ = 0` whenever `Tr(X) = 0`).
3. **Fundamental-Representation `SU(N)` Schur–Weingarten Orthogonality and Creutz Trace Identities**:
   - Matrix-coefficient orthogonality `integral_sunHaar_entry_mul_conj_eq`
     (`∫_{SU(N)} g_{ij} conj(g_{kl}) dμ = δ_{ik} δ_{jl} / N` for all `N ≥ 1`), providing the
     fundamental-representation case of Track 5 Item 1;
   - First-moment vanishing `integral_sunHaar_entry_eq_zero` and
     `integral_sunHaar_trace_mul_eq_zero` (`∫_{SU(N)} Tr(g J) dμ = 0` for `N ≥ 2`);
   - Second-moment trace pairing, sewing, and splitting identities
     `integral_sunHaar_trace_mul_conj_trace_eq`, `integral_sunHaar_trace_mul_trace_inv`,
     `integral_sunHaar_trace_conj`, `integral_sunHaar_normSq_trace_mul_eq`, `sum_normSq_sun_eq`,
     and fundamental character normalization `integral_sunHaar_normSq_trace_mul_sun_eq_one`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Set Finset Matrix
open scoped BigOperators Matrix

/-! ## Section 1: Cyclic Center `ℤ_N ↪ SU(N)` and Character Sum Vanishing -/

/-- The scalar `N`-th root of unity `ω^k = exp(2πi k / N)` for `k : ZMod N`. -/
noncomputable def centerScalar (N : ℕ) (k : ZMod N) : ℂ :=
  Complex.exp (2 * ↑Real.pi * Complex.I * (k.val : ℂ) / (N : ℂ))

theorem centerScalar_zero (N : ℕ) [NeZero N] : centerScalar N 0 = 1 := by
  simp [centerScalar]

private theorem norm_centerScalar (N : ℕ) (k : ZMod N) : ‖centerScalar N k‖ = 1 := by
  unfold centerScalar
  have hre : (2 * ↑Real.pi * Complex.I * (k.val : ℂ) / (N : ℂ)) =
      (((2 * Real.pi * (k.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hre, Complex.norm_exp_ofReal_mul_I]

private theorem centerScalar_conj_mul (N : ℕ) (k : ZMod N) :
    star (centerScalar N k) * centerScalar N k = 1 := by
  rw [TruthMines.Core.complex_star_mul_eq_norm_sq, norm_centerScalar]
  norm_num

private theorem centerScalar_pow_eq_one (N : ℕ) [NeZero N] (k : ZMod N) :
    centerScalar N k ^ N = 1 := by
  unfold centerScalar
  rw [← Complex.exp_nat_mul]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have harg : (N : ℂ) * (2 * ↑Real.pi * Complex.I * (k.val : ℂ) / (N : ℂ)) =
      (k.val : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    field_simp [hN]
  rw [harg, Complex.exp_nat_mul_two_pi_mul_I]

theorem centerScalar_add (N : ℕ) [NeZero N] (j k : ZMod N) :
    centerScalar N (j + k) = centerScalar N j * centerScalar N k := by
  unfold centerScalar
  rw [← Complex.exp_add]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hmod : ((j + k).val : ℕ) + N * ((j.val + k.val) / N) = j.val + k.val := by
    rw [ZMod.val_add]
    exact Nat.mod_add_div (j.val + k.val) N
  set q : ℕ := (j.val + k.val) / N
  have hcast : (((j + k).val : ℂ) + (N : ℂ) * (q : ℂ)) = (j.val : ℂ) + (k.val : ℂ) := by
    exact_mod_cast hmod
  have hdiff : 2 * ↑Real.pi * Complex.I * ((j.val : ℂ) + (k.val : ℂ)) / (N : ℂ) =
      2 * ↑Real.pi * Complex.I * ((j + k).val : ℂ) / (N : ℂ) +
      (q : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    rw [← hcast]
    field_simp [hN]
  have hsum : 2 * ↑Real.pi * Complex.I * (j.val : ℂ) / (N : ℂ) +
      2 * ↑Real.pi * Complex.I * (k.val : ℂ) / (N : ℂ) =
      2 * ↑Real.pi * Complex.I * ((j.val : ℂ) + (k.val : ℂ)) / (N : ℂ) := by
    ring
  rw [hsum, hdiff, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow,
    mul_one]

theorem centerScalar_eq_one_iff {N : ℕ} [NeZero N] (k : ZMod N) :
    centerScalar N k = 1 ↔ k = 0 := by
  constructor
  · intro hk
    unfold centerScalar at hk
    rw [Complex.exp_eq_one_iff] at hk
    rcases hk with ⟨m, hm⟩
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hpi_ne : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hm' : (k.val : ℂ) = (m : ℂ) * (N : ℂ) := by
      apply mul_left_cancel₀ hpi_ne
      calc
        (2 * ↑Real.pi * Complex.I : ℂ) * (k.val : ℂ) =
            (2 * ↑Real.pi * Complex.I * (k.val : ℂ) / (N : ℂ)) * (N : ℂ) := by
          field_simp [hN_ne]
        _ = ((m : ℂ) * (2 * ↑Real.pi * Complex.I)) * (N : ℂ) := by rw [hm]
        _ = (2 * ↑Real.pi * Complex.I) * ((m : ℂ) * (N : ℂ)) := by ring
    have hmz : (k.val : ℤ) = m * (N : ℤ) := by exact_mod_cast hm'
    have hk_lt : (k.val : ℤ) < (N : ℤ) := by exact_mod_cast ZMod.val_lt k
    have hk_nn : (0 : ℤ) ≤ (k.val : ℤ) := Int.natCast_nonneg k.val
    have hN_pos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast NeZero.pos N
    have hm0 : m = 0 := by nlinarith
    rw [hm0, zero_mul] at hmz
    have hval0 : k.val = 0 := by exact_mod_cast hmz
    exact (ZMod.val_eq_zero k).mp hval0
  · rintro rfl
    exact centerScalar_zero N

/-- Embedding of the cyclic center `ℤ_N` into `SU(N)` via `k ↦ ω^k I_N`. -/
noncomputable def centerPhase (N : ℕ) [NeZero N] (k : ZMod N) : SUN N :=
  ⟨centerScalar N k • (1 : Matrix (Fin N) (Fin N) ℂ), by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
    refine ⟨?_, ?_⟩
    · rw [star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        centerScalar_conj_mul, one_smul]
    · rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, centerScalar_pow_eq_one]⟩

theorem centerPhase_zero (N : ℕ) [NeZero N] : centerPhase N 0 = 1 := by
  apply Subtype.ext
  simp [centerPhase, centerScalar_zero]

theorem centerPhase_mul (N : ℕ) [NeZero N] (j k : ZMod N) :
    centerPhase N (j + k) = centerPhase N j * centerPhase N k := by
  apply Subtype.ext
  ext a b
  change (centerScalar N (j + k) • (1 : Matrix (Fin N) (Fin N) ℂ)) a b =
    ((centerScalar N j • (1 : Matrix (Fin N) (Fin N) ℂ)) *
      (centerScalar N k • (1 : Matrix (Fin N) (Fin N) ℂ))) a b
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, centerScalar_add]

theorem centerPhase_inv (N : ℕ) [NeZero N] (k : ZMod N) :
    (centerPhase N k)⁻¹ = centerPhase N (-k) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← centerPhase_mul, add_neg_cancel, centerPhase_zero]

theorem sum_centerScalar_eq_zero {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    ∑ k : ZMod N, centerScalar N k = 0 := by
  have h1_ne : centerScalar N 1 ≠ 1 := by
    rw [Ne, centerScalar_eq_one_iff]
    let _ : Fact (1 < N) := ⟨by omega⟩
    exact one_ne_zero
  have hshift : centerScalar N 1 * (∑ k : ZMod N, centerScalar N k) =
      ∑ k : ZMod N, centerScalar N k := by
    rw [Finset.mul_sum]
    simp_rw [← centerScalar_add]
    exact Fintype.sum_equiv (Equiv.addLeft (1 : ZMod N)) _ _ (fun _ => rfl)
  have hzero : (centerScalar N 1 - 1) * (∑ k : ZMod N, centerScalar N k) = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr h1_ne)

/-! ## Section 2: Determinant-`1` `𝔰𝔲(N)` Exponential Curves and Adjoint Schur Annihilation -/

/-- Trace of the orthonormal `N × N` Hermitian basis matrices `TruthMines.Core.hermitianBasis N`. -/
theorem trace_hermitianBasis (N : ℕ) (α : Fin N × Fin N) :
    (TruthMines.Core.hermitianBasis N α).trace = if α.1 = α.2 then 1 else 0 := by
  have h := TruthMines.Core.hsInner_hermitianBasis_eq N α (1 : Matrix (Fin N) (Fin N) ℂ)
  have hhs : TruthMines.Core.hsInner (TruthMines.Core.hermitianBasis N α) 1 =
      (TruthMines.Core.hermitianBasis N α).trace := by
    unfold TruthMines.Core.hsInner
    rw [(TruthMines.Core.hermitianBasis_isHermitian N α).eq, mul_one]
  rw [hhs] at h
  rcases α with ⟨i, j⟩
  dsimp only at h ⊢
  split_ifs with hdiag
  · subst hdiag
    simp [h]
  · by_cases hlt : i < j
    · have h1 : (1 : Matrix (Fin N) (Fin N) ℂ) j i = 0 :=
        Matrix.one_apply_ne (Ne.symm (ne_of_lt hlt))
      have h2 : (1 : Matrix (Fin N) (Fin N) ℂ) i j = 0 :=
        Matrix.one_apply_ne (ne_of_lt hlt)
      simp [h, hdiag, hlt, h1, h2]
    · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hdiag)
      have h1 : (1 : Matrix (Fin N) (Fin N) ℂ) j i = 0 :=
        Matrix.one_apply_ne (ne_of_lt hgt)
      have h2 : (1 : Matrix (Fin N) (Fin N) ℂ) i j = 0 :=
        Matrix.one_apply_ne (Ne.symm (ne_of_lt hgt))
      simp [h, hdiag, hlt, h1, h2]

/-- For every Hermitian matrix `B` with `Tr(B) = 0`, `exp(t i B)` has determinant `1`. -/
theorem det_unitaryExp_eq_one_of_trace_eq_zero {N : ℕ}
    {B : Matrix (Fin N) (Fin N) ℂ} (hBH : B.IsHermitian) (hBtr : B.trace = 0) (t : ℝ) :
    (TruthMines.Core.unitaryExp B t).det = 1 := by
  let U : Matrix (Fin N) (Fin N) ℂ := (hBH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin N) ℂ := hBH.eigenvectorUnitary.2
  have hUUh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU_mem
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  let lam : Fin N → ℂ := Complex.ofReal ∘ hBH.eigenvalues
  have hB_spec : B = U * Matrix.diagonal lam * Uᴴ := by
    have hs := hBH.spectral_theorem
    simpa [U, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hs
  let g : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s =>
    U * Matrix.diagonal (fun k => Complex.exp ((s : ℂ) * Complex.I * lam k)) * Uᴴ
  have hg_mul : ∀ s₁ s₂ : ℝ, g s₁ * g s₂ = g (s₁ + s₂) := by
    intro s₁ s₂
    dsimp only [g]
    calc
      (U * Matrix.diagonal (fun k => Complex.exp ((s₁ : ℂ) * Complex.I * lam k)) * Uᴴ) *
          (U * Matrix.diagonal (fun k => Complex.exp ((s₂ : ℂ) * Complex.I * lam k)) * Uᴴ)
          = U * (Matrix.diagonal (fun k => Complex.exp ((s₁ : ℂ) * Complex.I * lam k)) *
              ((Uᴴ * U) *
                Matrix.diagonal (fun k => Complex.exp ((s₂ : ℂ) * Complex.I * lam k)))) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun k =>
            Complex.exp (((s₁ + s₂ : ℝ) : ℂ) * Complex.I * lam k)) * Uᴴ := by
            rw [hUhU, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
            have hdiag : (fun i => Complex.exp ((s₁ : ℂ) * Complex.I * lam i) *
                Complex.exp ((s₂ : ℂ) * Complex.I * lam i)) =
                (fun k => Complex.exp (((s₁ + s₂ : ℝ) : ℂ) * Complex.I * lam k)) := by
              funext k
              rw [← Complex.exp_add]
              push_cast
              ring_nf
            rw [hdiag]
  have hg_zero : g 0 = 1 := by
    dsimp only [g]
    simp [hUUh]
  have hg_deriv : ∀ (s : ℝ) (i j : Fin N),
      HasDerivAt (fun r => g (-r) i j) ((-((Complex.I • B) * g (-s))) i j) s := by
    intro s i j
    have hprod : (Complex.I • B) * g (-s) =
        U * Matrix.diagonal (fun k =>
          Complex.I * lam k * Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k)) * Uᴴ := by
      dsimp only [g]
      rw [Matrix.smul_mul, hB_spec]
      calc
        Complex.I • ((U * Matrix.diagonal lam * Uᴴ) *
            (U * Matrix.diagonal (fun k =>
              Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k)) * Uᴴ))
            = Complex.I • (U * (Matrix.diagonal lam *
                ((Uᴴ * U) * Matrix.diagonal (fun k =>
                  Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k)))) * Uᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k =>
              Complex.I * lam k * Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k)) * Uᴴ := by
              rw [hUhU, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
              have hsm : Complex.I • (U * Matrix.diagonal (fun k =>
                  lam k * Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k)) * Uᴴ) =
                  U * (Complex.I • Matrix.diagonal (fun k =>
                    lam k * Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k))) * Uᴴ := by
                rw [Matrix.mul_smul, Matrix.smul_mul]
              rw [hsm]
              congr 2
              ext a b
              simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, mul_ite, mul_zero]
              split_ifs <;> ring
    have hentry : ∀ r : ℝ, g (-r) i j =
        ∑ k : Fin N, U i k * Complex.exp (((-r : ℝ) : ℂ) * Complex.I * lam k) * (Uᴴ) k j := by
      intro r
      dsimp only [g]
      simp [Matrix.mul_apply, Matrix.diagonal_apply]
    simp_rw [hentry]
    have hrhs : (-((Complex.I • B) * g (-s))) i j =
        ∑ k : Fin N, U i k *
          ((-Complex.I * lam k) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k)) *
          (Uᴴ) k j := by
      rw [Matrix.neg_apply, hprod, Matrix.mul_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [hrhs]
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hexp : HasDerivAt (fun r : ℝ => Complex.exp (((-r : ℝ) : ℂ) * Complex.I * lam k))
        ((-Complex.I * lam k) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k)) s := by
      have h1 := hasDerivAt_exp_smul_const (-Complex.I * lam k) s
      have hfn : (fun r : ℝ => NormedSpace.exp (r • (-Complex.I * lam k))) =
          fun r : ℝ => Complex.exp (((-r : ℝ) : ℂ) * Complex.I * lam k) := by
        funext r
        rw [Complex.exp_eq_exp_ℂ]
        congr 1
        simp only [Complex.real_smul]
        push_cast
        ring
      have hval : NormedSpace.exp (s • (-Complex.I * lam k)) * (-Complex.I * lam k) =
          (-Complex.I * lam k) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k) := by
        rw [Complex.exp_eq_exp_ℂ, mul_comm]
        congr 2
        simp only [Complex.real_smul]
        push_cast
        ring
      rwa [hfn, hval] at h1
    simpa [mul_assoc] using (hexp.const_mul (U i k)).mul_const ((Uᴴ) k j)
  have hf_eq_g : TruthMines.Core.unitaryExp B t = g t := by
    let H : ℝ → Matrix (Fin N) (Fin N) ℂ := fun r => TruthMines.Core.unitaryExp B r * g (-r)
    have hH_const : ∀ i j : Fin N, H t i j = H 0 i j := by
      intro i j
      have hH_deriv : ∀ s : ℝ, HasDerivAt (fun r => H r i j) 0 s := by
        intro s
        have hentry : (fun r => H r i j) =
            fun r => ∑ k : Fin N, TruthMines.Core.unitaryExp B r i k * g (-r) k j := by
          funext r
          simp [H, Matrix.mul_apply]
        rw [hentry]
        have hsum : HasDerivAt
            (fun r => ∑ k : Fin N, TruthMines.Core.unitaryExp B r i k * g (-r) k j)
            (∑ k : Fin N,
              ((TruthMines.Core.unitaryExp B s * (Complex.I • B)) i k * g (-s) k j +
                TruthMines.Core.unitaryExp B s i k * (-((Complex.I • B) * g (-s))) k j)) s := by
          refine HasDerivAt.fun_sum fun k _ => ?_
          have hd1 : HasDerivAt (fun r => TruthMines.Core.unitaryExp B r i k)
              ((TruthMines.Core.unitaryExp B s * (Complex.I • B)) i k) s := by
            have hcurve := TruthMines.Core.hasDerivAt_unitaryExpCurve_entry 1 B i k s
            simpa [TruthMines.Core.unitaryExpCurve] using hcurve
          exact hd1.mul (hg_deriv s k j)
        have hzero : (∑ k : Fin N,
              ((TruthMines.Core.unitaryExp B s * (Complex.I • B)) i k * g (-s) k j +
                TruthMines.Core.unitaryExp B s i k * (-((Complex.I • B) * g (-s))) k j)) = 0 := by
          rw [Finset.sum_add_distrib]
          have hleft : (∑ k : Fin N,
              (TruthMines.Core.unitaryExp B s * (Complex.I • B)) i k * g (-s) k j) =
              ((TruthMines.Core.unitaryExp B s * (Complex.I • B)) * g (-s)) i j := by
            simp only [Matrix.mul_apply]
          have hright : (∑ k : Fin N,
              TruthMines.Core.unitaryExp B s i k * (-((Complex.I • B) * g (-s))) k j) =
              -(TruthMines.Core.unitaryExp B s * ((Complex.I • B) * g (-s))) i j := by
            simp [Matrix.mul_apply, ← Finset.sum_neg_distrib]
          rw [hleft, hright, Matrix.mul_assoc, add_neg_cancel]
        rwa [hzero] at hsum
      exact is_const_of_deriv_eq_zero (𝕜 := ℝ) (fun s => (hH_deriv s).differentiableAt)
        (fun s => (hH_deriv s).deriv) t 0
    have hH_eq : H t = 1 := by
      ext i j
      rw [hH_const i j]
      simp [H, hg_zero, TruthMines.Core.unitaryExp_zero]
    calc
      TruthMines.Core.unitaryExp B t = TruthMines.Core.unitaryExp B t * (g (-t) * g t) := by
        rw [hg_mul, neg_add_cancel, hg_zero, Matrix.mul_one]
      _ = H t * g t := by rw [← Matrix.mul_assoc]
      _ = g t := by rw [hH_eq, Matrix.one_mul]
  rw [hf_eq_g]
  dsimp only [g]
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUUh, Matrix.det_one,
    one_mul, Matrix.det_diagonal, ← Complex.exp_sum]
  have hsum_lam : (∑ k : Fin N, lam k) = B.trace := by
    rw [hB_spec, Matrix.trace_mul_cycle, hUhU, Matrix.one_mul, Matrix.trace_diagonal]
  have hexp_sum : (∑ k : Fin N, (t : ℂ) * Complex.I * lam k) =
      (t : ℂ) * Complex.I * (∑ k : Fin N, lam k) := by
    rw [Finset.mul_sum]
  rw [hexp_sum, hsum_lam, hBtr, mul_zero, Complex.exp_zero]

/-- `exp(t i B)` as an element of `SU(N)` for traceless Hermitian `B`. -/
noncomputable def sunExp {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ)
    (hBH : B.IsHermitian) (hBtr : B.trace = 0) (t : ℝ) : SUN N :=
  ⟨TruthMines.Core.unitaryExp B t, Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨TruthMines.Core.unitaryExp_mem_unitaryGroup hBH t,
      det_unitaryExp_eq_one_of_trace_eq_zero hBH hBtr t⟩⟩

/-- Adjoint action `Ad(g)(X) = g X g⁻¹` of `g : SUN N` on `N × N` complex matrices. -/
def sunAdjoint {N : ℕ} (g : SUN N) (X : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  g.1 * X * (g⁻¹).1

private theorem continuous_sun_matrix_entry {N : ℕ} (a b : Fin N) :
    Continuous (fun g : SUN N => g.1 a b) := by
  have hm : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M a b) := by
    change Continuous (fun M : Fin N → Fin N → ℂ => M a b)
    exact (continuous_apply b).comp (continuous_apply a)
  exact hm.comp continuous_subtype_val

private theorem continuous_sunAdjoint_entry {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (a b : Fin N) :
    Continuous (fun g : SUN N => sunAdjoint g X a b) := by
  have hpt : (fun g : SUN N => sunAdjoint g X a b) =
      fun g : SUN N => ∑ l : Fin N, (∑ k : Fin N, g.1 a k * X k l) * (g⁻¹).1 l b := by
    funext g
    simp [sunAdjoint, Matrix.mul_apply]
  rw [hpt]
  refine continuous_finsetSum _ fun l _ => ?_
  have hc1 : Continuous (fun g : SUN N => ∑ k : Fin N, g.1 a k * X k l) :=
    continuous_finsetSum _ fun k _ => (continuous_sun_matrix_entry a k).mul continuous_const
  have hc2 : Continuous (fun g : SUN N => (g⁻¹).1 l b) :=
    (continuous_sun_matrix_entry l b).comp continuous_inv
  exact hc1.mul hc2

theorem sunAdjoint_trace {N : ℕ} (g : SUN N) (X : Matrix (Fin N) (Fin N) ℂ) :
    (sunAdjoint g X).trace = X.trace := by
  unfold sunAdjoint
  rw [Matrix.trace_mul_cycle]
  have hinv : (g⁻¹).1 * g.1 = (1 : Matrix (Fin N) (Fin N) ℂ) := by
    change (g⁻¹ * g).1 = 1
    rw [inv_mul_cancel]
    rfl
  rw [hinv, Matrix.one_mul]

/-- Schur's lemma on the traceless adjoint representation of `SU(N)`:
for every traceless `N × N` complex matrix `X` (`X.trace = 0`), averaging `g X g⁻¹` over
`sunHaar N` yields `0` on every matrix entry. -/
theorem integral_sunHaar_conj_entry_eq_zero {N : ℕ}
    {X : Matrix (Fin N) (Fin N) ℂ} (hXtr : X.trace = 0) (a b : Fin N) :
    ∫ g : SUN N, sunAdjoint g X a b ∂(sunHaar N) = 0 := by
  by_cases hN0 : N = 0
  · subst hN0; exact Fin.elim0 a
  let M : Matrix (Fin N) (Fin N) ℂ := fun r c =>
    ∫ g : SUN N, sunAdjoint g X r c ∂(sunHaar N)
  change M a b = 0
  have hint : ∀ r c : Fin N, Integrable (fun g : SUN N => sunAdjoint g X r c) (sunHaar N) :=
    fun r c => (continuous_sunAdjoint_entry X r c).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hconj_M : ∀ h : SUN N, h.1 * M = M * h.1 := by
    intro h
    have h1 : h.1 * M * (h⁻¹).1 = M := by
      ext r c
      have hmul : (h.1 * M * (h⁻¹).1) r c =
          ∑ k : Fin N, ∑ l : Fin N, h.1 r k * (M k l * (h⁻¹).1 l c) := by
        simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
      rw [hmul]
      have hpush : (∑ k : Fin N, ∑ l : Fin N, h.1 r k * (M k l * (h⁻¹).1 l c)) =
          ∫ g : SUN N,
            (∑ k : Fin N, ∑ l : Fin N, h.1 r k * (sunAdjoint g X k l * (h⁻¹).1 l c))
            ∂(sunHaar N) := by
        rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
          ((hint k l).mul_const _).const_mul _]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_finsetSum _ fun l _ => ((hint k l).mul_const _).const_mul _]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [integral_const_mul, integral_mul_const]
      rw [hpush]
      have hpt : (fun g : SUN N =>
          ∑ k : Fin N, ∑ l : Fin N, h.1 r k * (sunAdjoint g X k l * (h⁻¹).1 l c)) =
          fun g : SUN N => sunAdjoint (h * g) X r c := by
        funext g
        have hm : (h.1 * sunAdjoint g X * (h⁻¹).1) r c =
            ∑ k : Fin N, ∑ l : Fin N, h.1 r k * (sunAdjoint g X k l * (h⁻¹).1 l c) := by
          simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
        rw [← hm]
        unfold sunAdjoint
        have hinv_mul : ((h * g)⁻¹).1 = (g⁻¹).1 * (h⁻¹).1 := by
          rw [_root_.mul_inv_rev]; rfl
        have hmul_coe : (h * g).1 = h.1 * g.1 := rfl
        rw [hmul_coe, hinv_mul]
        simp only [Matrix.mul_assoc]
      rw [hpt, integral_mul_left_eq_self (μ := sunHaar N) (fun u => sunAdjoint u X r c) h]
    calc
      h.1 * M = (h.1 * M * (h⁻¹).1) * h.1 := by
        have hh : (h⁻¹).1 * h.1 = 1 := by
          change (h⁻¹ * h).1 = 1; rw [inv_mul_cancel]; rfl
        rw [Matrix.mul_assoc, hh, Matrix.mul_one]
      _ = M * h.1 := by rw [h1]
  have hcomm_lie : ∀ (B : Matrix (Fin N) (Fin N) ℂ),
      B.IsHermitian → B.trace = 0 → B * M = M * B := by
    intro B hBH hBtr
    ext r c
    have heq_t : ∀ t : ℝ,
        (TruthMines.Core.unitaryExp B t * M) r c = (M * TruthMines.Core.unitaryExp B t) r c :=
      fun t => congrFun (congrFun (hconj_M (sunExp B hBH hBtr t)) r) c
    have hd_lhs : HasDerivAt
        (fun t : ℝ => (TruthMines.Core.unitaryExp B t * M) r c)
        (Complex.I * (B * M) r c) 0 := by
      have hpt : (fun t : ℝ => (TruthMines.Core.unitaryExp B t * M) r c) =
          fun t : ℝ => ∑ k : Fin N, TruthMines.Core.unitaryExp B t r k * M k c := by
        funext t; simp [Matrix.mul_apply]
      rw [hpt]
      have hd := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => by
        have h1 : HasDerivAt (fun t : ℝ => TruthMines.Core.unitaryExp B t r k)
            ((TruthMines.Core.unitaryExp B 0 * (Complex.I • B)) r k) 0 := by
          simpa [TruthMines.Core.unitaryExpCurve] using
            TruthMines.Core.hasDerivAt_unitaryExpCurve_entry 1 B r k 0
        exact h1.mul_const (M k c)
      convert hd using 1
      rw [TruthMines.Core.unitaryExp_zero, Matrix.one_mul]
      simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    have hd_rhs : HasDerivAt
        (fun t : ℝ => (M * TruthMines.Core.unitaryExp B t) r c)
        (Complex.I * (M * B) r c) 0 := by
      have hpt : (fun t : ℝ => (M * TruthMines.Core.unitaryExp B t) r c) =
          fun t : ℝ => ∑ k : Fin N, M r k * TruthMines.Core.unitaryExp B t k c := by
        funext t; simp [Matrix.mul_apply]
      rw [hpt]
      have hd := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => by
        have h1 : HasDerivAt (fun t : ℝ => TruthMines.Core.unitaryExp B t k c)
            ((TruthMines.Core.unitaryExp B 0 * (Complex.I • B)) k c) 0 := by
          simpa [TruthMines.Core.unitaryExpCurve] using
            TruthMines.Core.hasDerivAt_unitaryExpCurve_entry 1 B k c 0
        exact h1.const_mul (M r k)
      convert hd using 1
      rw [TruthMines.Core.unitaryExp_zero, Matrix.one_mul]
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hd_lhs' : HasDerivAt
        (fun t : ℝ => (M * TruthMines.Core.unitaryExp B t) r c)
        (Complex.I * (B * M) r c) 0 := by
      simpa only [funext heq_t] using hd_lhs
    have hI_eq := hd_lhs'.unique hd_rhs
    exact mul_left_cancel₀ Complex.I_ne_zero hI_eq
  have hoff : ∀ i j : Fin N, i ≠ j → M i j = 0 := by
    intro i j hij
    have hji : j ≠ i := Ne.symm hij
    let B₁ : Matrix (Fin N) (Fin N) ℂ :=
      Matrix.diagonal (fun k => if k = i then 1 else if k = j then -1 else 0)
    have hB₁_H : B₁.IsHermitian := by
      ext r c
      simp only [B₁, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases hrc : r = c
      · subst hrc; split_ifs <;> simp
      · simp [hrc, Ne.symm hrc]
    have hB₁_tr : B₁.trace = 0 := by
      dsimp only [B₁]
      rw [Matrix.trace_diagonal, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hj_mem : j ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hj_mem]
      simp only [↓reduceIte, hji]
      have hrest : ∑ x ∈ (Finset.univ.erase i).erase j,
          (if x = i then (1 : ℂ) else if x = j then -1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxj : x ≠ j := (Finset.mem_erase.mp hx).1
        have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [hxi, hxj]
      rw [hrest]; ring
    have hc := congrFun (congrFun (hcomm_lie B₁ hB₁_H hB₁_tr) i) j
    simp only [B₁, Matrix.mul_diagonal, Matrix.diagonal_mul, ↓reduceIte, hji] at hc
    have h2 : (2 : ℂ) * M i j = 0 := by linear_combination hc
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hdiag_eq : ∀ i j : Fin N, M i i = M j j := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · let B₂ : Matrix (Fin N) (Fin N) ℂ := fun r c =>
        if (r = i ∧ c = j) ∨ (r = j ∧ c = i) then 1 else 0
      have hB₂_H : B₂.IsHermitian := by
        ext r c
        rw [Matrix.conjTranspose_apply]
        dsimp only [B₂]
        by_cases h : (c = i ∧ r = j) ∨ (c = j ∧ r = i)
        · have h' : (r = i ∧ c = j) ∨ (r = j ∧ c = i) := by tauto
          simp only [h, h', ↓reduceIte, star_one]
        · have h' : ¬((r = i ∧ c = j) ∨ (r = j ∧ c = i)) := by tauto
          simp only [h, h', ↓reduceIte, star_zero]
      have hB₂_tr : B₂.trace = 0 := by
        unfold Matrix.trace Matrix.diag
        refine Finset.sum_eq_zero fun k _ => ?_
        dsimp only [B₂]
        have hk : ¬((k = i ∧ k = j) ∨ (k = j ∧ k = i)) := by
          rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
          · exact hij h
          · exact hij h.symm
        simp only [hk, ↓reduceIte]
      have hc := congrFun (congrFun (hcomm_lie B₂ hB₂_H hB₂_tr) i) j
      have hlhs : (B₂ * M) i j = M j j := by
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · simp [B₂]
        · intro k _ hkj
          simp [B₂, hkj, hij]
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      have hrhs : (M * B₂) i j = M i i := by
        rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · simp [B₂]
        · intro k _ hki
          simp [B₂, hki, Ne.symm hij]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      rw [hlhs, hrhs] at hc
      exact hc.symm
  have htr_M : M.trace = 0 := by
    unfold Matrix.trace Matrix.diag
    dsimp only [M]
    rw [← integral_finsetSum _ fun k _ => hint k k]
    have hpt : (fun g : SUN N => ∑ k : Fin N, sunAdjoint g X k k) = fun _ => (0 : ℂ) := by
      funext g
      change (sunAdjoint g X).trace = 0
      rw [sunAdjoint_trace, hXtr]
    rw [hpt, integral_zero]
  by_cases hab : a = b
  · subst hab
    have hsum : M.trace = (N : ℂ) * M a a := by
      unfold Matrix.trace Matrix.diag
      have hconst : ∀ k : Fin N, M k k = M a a := fun k => hdiag_eq k a
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [htr_M] at hsum
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    exact (mul_eq_zero.mp hsum.symm).resolve_left hNc
  · exact hoff a b hab

/-! ## Section 3: Fundamental `SU(N)` Schur–Weingarten Orthogonality and Creutz Trace Identities -/

private def sunMatrixUnit {N : ℕ} (j l : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  fun r c => if r = j ∧ c = l then 1 else 0

private theorem trace_sunMatrixUnit {N : ℕ} (j l : Fin N) :
    (sunMatrixUnit j l).trace = if j = l then (1 : ℂ) else 0 := by
  change (∑ r : Fin N, if r = j ∧ r = l then (1 : ℂ) else 0) = _
  by_cases hjl : j = l
  · subst hjl; simp
  · simp only [hjl, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hnot : ¬(r = j ∧ r = l) := fun ⟨h1, h2⟩ => hjl (h1.symm.trans h2)
    simp [hnot]

private theorem sunAdjoint_sunMatrixUnit_apply {N : ℕ} (g : SUN N) (i j k l : Fin N) :
    sunAdjoint g (sunMatrixUnit j l) i k = g.1 i j * star (g.1 k l) := by
  have hinv_eq : (g⁻¹).1 = (g.1)ᴴ := by
    change (star g).1 = (g.1)ᴴ
    simp [Matrix.star_eq_conjTranspose]
  unfold sunAdjoint
  rw [hinv_eq]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sunMatrixUnit]
  have hinner : ∀ m : Fin N,
      (∑ n : Fin N, g.1 i n * (if n = j ∧ m = l then (1 : ℂ) else 0)) =
        if m = l then g.1 i j else 0 := by
    intro m
    by_cases hml : m = l
    · subst hml; simp
    · simp [hml]
  simp_rw [hinner]
  simp

/-- Exact fundamental-representation `SU(N)` Schur–Weingarten matrix-coefficient orthogonality
(Creutz, *J. Math. Phys.* **19** (1978), Eq. (6)):
for every `N ≥ 1` and `i, j, k, l : Fin N`,
`∫ g : SUN N, g.1 i j * star (g.1 k l) ∂(sunHaar N) = if i = k ∧ j = l then 1 / N else 0`. -/
theorem integral_sunHaar_entry_mul_conj_eq
    (N : ℕ) [NeZero N] (i j k l : Fin N) :
    (∫ g : SUN N, g.1 i j * star (g.1 k l) ∂(sunHaar N)) =
      if i = k ∧ j = l then (1 : ℂ) / (N : ℂ) else 0 := by
  let c : ℂ := (if j = l then (1 : ℂ) else 0) / (N : ℂ)
  let X : Matrix (Fin N) (Fin N) ℂ := sunMatrixUnit j l - c • (1 : Matrix (Fin N) (Fin N) ℂ)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hXtr : X.trace = 0 := by
    dsimp only [X, c]
    rw [Matrix.trace_sub, trace_sunMatrixUnit, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul, div_mul_cancel₀ _ hN_ne, sub_self]
  have hzero := integral_sunHaar_conj_entry_eq_zero (N := N) hXtr i k
  have hpt : ∀ g : SUN N,
      sunAdjoint g X i k =
        g.1 i j * star (g.1 k l) - (if i = k ∧ j = l then (1 : ℂ) / (N : ℂ) else 0) := by
    intro g
    have hsub : sunAdjoint g X =
        sunAdjoint g (sunMatrixUnit j l) - c • (1 : Matrix (Fin N) (Fin N) ℂ) := by
      unfold sunAdjoint
      dsimp only [X]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one]
      have hgg : g.1 * (g⁻¹).1 = 1 := by
        change (g * g⁻¹).1 = 1; rw [mul_inv_cancel]; rfl
      rw [hgg]
    have happly := congrFun (congrFun hsub i) k
    change sunAdjoint g X i k =
      sunAdjoint g (sunMatrixUnit j l) i k - c * (1 : Matrix (Fin N) (Fin N) ℂ) i k at happly
    rw [happly, sunAdjoint_sunMatrixUnit_apply]
    congr 1
    dsimp only [c]
    by_cases hik : i = k
    · subst hik
      simp only [Matrix.one_apply_eq, mul_one, true_and]
      split_ifs with hjl
      · rfl
      · simp
    · have h1 : (1 : Matrix (Fin N) (Fin N) ℂ) i k = 0 := Matrix.one_apply_ne hik
      rw [h1, mul_zero]
      simp [hik]
  have hint1 : Integrable (fun g : SUN N => g.1 i j * star (g.1 k l)) (sunHaar N) := by
    have hc := continuous_sunAdjoint_entry (sunMatrixUnit j l) i k
    simpa only [sunAdjoint_sunMatrixUnit_apply] using
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [hpt] at hzero
  rw [integral_sub hint1 (integrable_const _), integral_const] at hzero
  have huniv : (sunHaar N).real Set.univ = 1 := by simp [Measure.real, measure_univ]
  rw [huniv, one_smul] at hzero
  exact sub_eq_zero.mp hzero

/-- First-moment Haar vanishing of every matrix entry `g_{ij}` on `SU(N)` for `N ≥ 2`. -/
theorem integral_sunHaar_entry_eq_zero
    {N : ℕ} (hN : 2 ≤ N) (i j : Fin N) :
    (∫ g : SUN N, g.1 i j ∂(sunHaar N)) = 0 := by
  have : NeZero N := ⟨by omega⟩
  let I_c : ℂ := ∫ g : SUN N, g.1 i j ∂(sunHaar N)
  have hshift : ∀ k : ZMod N, centerScalar N k * I_c = I_c := by
    intro k
    have hmul_eq : ∀ g : SUN N, (centerPhase N k * g).1 i j = centerScalar N k * g.1 i j := by
      intro g
      have hcp : (centerPhase N k).1 = centerScalar N k • (1 : Matrix (Fin N) (Fin N) ℂ) := rfl
      change ((centerPhase N k).1 * g.1) i j = _
      rw [hcp, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
    calc centerScalar N k * I_c
        = ∫ g : SUN N, centerScalar N k * g.1 i j ∂(sunHaar N) := (integral_const_mul _ _).symm
      _ = ∫ g : SUN N, (centerPhase N k * g).1 i j ∂(sunHaar N) := by simp_rw [hmul_eq]
      _ = I_c := integral_mul_left_eq_self (μ := sunHaar N) (fun g : SUN N => g.1 i j)
            (centerPhase N k)
  have hsum : (∑ k : ZMod N, centerScalar N k) * I_c = (N : ℂ) * I_c := by
    rw [Finset.sum_mul]
    simp_rw [hshift]
    simp [ZMod.card N]
  rw [sum_centerScalar_eq_zero hN, zero_mul] at hsum
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (mul_eq_zero.mp hsum.symm).resolve_left hN_ne

/-- First-moment Haar vanishing of the complex linear trace `Tr(g J)` on `SU(N)` for `N ≥ 2`. -/
theorem integral_sunHaar_trace_mul_eq_zero
    {N : ℕ} (hN : 2 ≤ N) (J : Matrix (Fin N) (Fin N) ℂ) :
    (∫ g : SUN N, (g.1 * J).trace ∂(sunHaar N)) = 0 := by
  have : NeZero N := ⟨by omega⟩
  let I_c : ℂ := ∫ g : SUN N, (g.1 * J).trace ∂(sunHaar N)
  change I_c = 0
  have hshift : ∀ k : ZMod N, centerScalar N k * I_c = I_c := by
    intro k
    have hmul_eq : ∀ g : SUN N,
        (((centerPhase N k * g).1) * J).trace = centerScalar N k * (g.1 * J).trace := by
      intro g
      have hcp : (centerPhase N k).1 = centerScalar N k • (1 : Matrix (Fin N) (Fin N) ℂ) := rfl
      change ((centerPhase N k).1 * g.1 * J).trace = _
      rw [hcp, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    calc centerScalar N k * I_c
        = ∫ g : SUN N, centerScalar N k * (g.1 * J).trace ∂(sunHaar N) :=
            (integral_const_mul _ _).symm
      _ = ∫ g : SUN N, (((centerPhase N k * g).1) * J).trace ∂(sunHaar N) := by
            simp_rw [hmul_eq]
      _ = I_c :=
            integral_mul_left_eq_self (μ := sunHaar N) (fun g : SUN N => (g.1 * J).trace)
              (centerPhase N k)
  have hsum : (∑ k : ZMod N, centerScalar N k) * I_c = (N : ℂ) * I_c := by
    rw [Finset.sum_mul]
    simp_rw [hshift]
    simp [ZMod.card N]
  rw [sum_centerScalar_eq_zero hN, zero_mul] at hsum
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (mul_eq_zero.mp hsum.symm).resolve_left hN_ne

/-- Exact sesquilinear `SU(N)` Weingarten trace pairing:
`∫ g : SUN N, Tr(g A) * conj(Tr(g B)) ∂(sunHaar N) = (1 / N) * Tr(A * Bᴴ)`. -/
theorem integral_sunHaar_trace_mul_conj_trace_eq
    (N : ℕ) [NeZero N] (A B : Matrix (Fin N) (Fin N) ℂ) :
    (∫ g : SUN N, (g.1 * A).trace * star ((g.1 * B).trace) ∂(sunHaar N)) =
      ((1 : ℂ) / (N : ℂ)) * (A * Bᴴ).trace := by
  have hF_expand : ∀ g : SUN N,
      (g.1 * A).trace * star ((g.1 * B).trace) =
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          (A j i * star (B l k)) * (g.1 i j * star (g.1 k l)) := by
    intro g
    have htrA : (g.1 * A).trace = ∑ i : Fin N, ∑ j : Fin N, g.1 i j * A j i := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    have htrB : (g.1 * B).trace = ∑ k : Fin N, ∑ l : Fin N, g.1 k l * B l k := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [htrA, htrB, star_sum]
    simp_rw [star_sum, star_mul']
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have hint_term : ∀ i j k l : Fin N,
      Integrable (fun g : SUN N => (A j i * star (B l k)) * (g.1 i j * star (g.1 k l)))
        (sunHaar N) := by
    intro i j k l
    have hc : Continuous (fun g : SUN N =>
        (A j i * star (B l k)) * (g.1 i j * star (g.1 k l))) :=
      continuous_const.mul ((continuous_sun_matrix_entry i j).mul
        (continuous_star.comp (continuous_sun_matrix_entry k l)))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [hF_expand]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint_term i j k l]
  have h1 : ∀ i : Fin N,
      (∫ g : SUN N, (∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (A j i * star (B l k)) * (g.1 i j * star (g.1 k l))) ∂(sunHaar N)) =
      ∑ j : Fin N, (A j i * star (B j i)) * ((1 : ℂ) / (N : ℂ)) := by
    intro i
    rw [integral_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint_term i j k l]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint_term i j k l]
    have hk_sum : (∑ k : Fin N, ∫ g : SUN N, (∑ l : Fin N,
        (A j i * star (B l k)) * (g.1 i j * star (g.1 k l))) ∂(sunHaar N)) =
        ∑ k : Fin N, if i = k then (A j i * star (B j k)) * ((1 : ℂ) / (N : ℂ)) else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun l _ => hint_term i j k l]
      have hl_sum : (∑ l : Fin N, ∫ g : SUN N,
          (A j i * star (B l k)) * (g.1 i j * star (g.1 k l)) ∂(sunHaar N)) =
          ∑ l : Fin N, if i = k ∧ j = l then
            (A j i * star (B l k)) * ((1 : ℂ) / (N : ℂ)) else 0 := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [integral_const_mul, integral_sunHaar_entry_mul_conj_eq N i j k l]
        split_ifs <;> ring
      rw [hl_sum]
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik]
    rw [hk_sum]
    simp
  simp_rw [h1]
  have htrAB : (A * Bᴴ).trace = ∑ j : Fin N, ∑ i : Fin N, A j i * star (B j i) := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [htrAB, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Creutz single-link trace-sewing identity on `SU(N)`
(Creutz, *J. Math. Phys.* **19** (1978), Eq. (8)):
`∫ g : SUN N, Tr(A g) * Tr(g⁻¹ B) ∂(sunHaar N) = (1 / N) * Tr(A B)`. -/
theorem integral_sunHaar_trace_mul_trace_inv
    (N : ℕ) [NeZero N] (A B : Matrix (Fin N) (Fin N) ℂ) :
    (∫ g : SUN N, (A * g.1).trace * ((g⁻¹).1 * B).trace ∂(sunHaar N)) =
      ((1 : ℂ) / (N : ℂ)) * (A * B).trace := by
  have hpt : ∀ g : SUN N,
      (A * g.1).trace * ((g⁻¹).1 * B).trace =
        (g.1 * A).trace * star ((g.1 * Bᴴ).trace) := by
    intro g
    have hinv : (g⁻¹).1 = (g.1)ᴴ := by
      change (star g).1 = (g.1)ᴴ
      simp [Matrix.star_eq_conjTranspose]
    have htr2 : ((g⁻¹).1 * B).trace = star ((g.1 * Bᴴ).trace) := by
      rw [hinv, ← Matrix.trace_conjTranspose (g.1 * Bᴴ), Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      exact Matrix.trace_mul_comm ((g.1)ᴴ) B
    rw [Matrix.trace_mul_comm A g.1, htr2]
  simp_rw [hpt]
  rw [integral_sunHaar_trace_mul_conj_trace_eq N A Bᴴ, Matrix.conjTranspose_conjTranspose]

/-- Creutz single-link trace-splitting identity on `SU(N)`
(Creutz, *J. Math. Phys.* **19** (1978), Eq. (9)):
`∫ g : SUN N, Tr(A g B g⁻¹) ∂(sunHaar N) = (1 / N) * Tr(A) * Tr(B)`. -/
theorem integral_sunHaar_trace_conj
    (N : ℕ) [NeZero N] (A B : Matrix (Fin N) (Fin N) ℂ) :
    (∫ g : SUN N, (A * g.1 * B * (g⁻¹).1).trace ∂(sunHaar N)) =
      ((1 : ℂ) / (N : ℂ)) * A.trace * B.trace := by
  let c : ℂ := B.trace / (N : ℂ)
  let X : Matrix (Fin N) (Fin N) ℂ := B - c • (1 : Matrix (Fin N) (Fin N) ℂ)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hXtr : X.trace = 0 := by
    dsimp only [X, c]
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
      div_mul_cancel₀ _ hN_ne, sub_self]
  have hpt : ∀ g : SUN N,
      (A * g.1 * B * (g⁻¹).1).trace =
        (∑ i : Fin N, ∑ j : Fin N, A i j * sunAdjoint g X j i) + c * A.trace := by
    intro g
    have hB : B = X + c • (1 : Matrix (Fin N) (Fin N) ℂ) := by
      dsimp only [X]; abel
    have hmul : A * g.1 * B * (g⁻¹).1 = A * sunAdjoint g X + c • A := by
      have hassoc : A * g.1 * B * (g⁻¹).1 = A * (g.1 * B * (g⁻¹).1) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, hB, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one]
      have hgg : g.1 * (g⁻¹).1 = 1 := by
        change (g * g⁻¹).1 = 1; rw [mul_inv_cancel]; rfl
      rw [hgg, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
      rfl
    rw [hmul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    rfl
  have hint : ∀ i j : Fin N,
      Integrable (fun g : SUN N => A i j * sunAdjoint g X j i) (sunHaar N) :=
    fun i j =>
      (continuous_const.mul (continuous_sunAdjoint_entry X j i)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  simp_rw [hpt]
  rw [integral_add
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j)
      (integrable_const _),
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j,
    integral_const]
  have hsum0 : (∑ i : Fin N, ∫ g : SUN N, (∑ j : Fin N, A i j * sunAdjoint g X j i)
      ∂(sunHaar N)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint i j]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul, integral_sunHaar_conj_entry_eq_zero hXtr j i, mul_zero]
  have huniv : (sunHaar N).real Set.univ = 1 := by simp [Measure.real, measure_univ]
  rw [hsum0, zero_add, huniv, one_smul]
  dsimp only [c]
  ring

/-- Exact `SU(N)` Weingarten squared trace second-moment identity:
`∫ g : SUN N, Complex.normSq ((g.1 * J).trace) ∂(sunHaar N) = (1 / N) * ∑ a, ∑ b, Complex.normSq (J a b)`. -/
theorem integral_sunHaar_normSq_trace_mul_eq
    (N : ℕ) [NeZero N] (J : Matrix (Fin N) (Fin N) ℂ) :
    (∫ g : SUN N, Complex.normSq ((g.1 * J).trace) ∂(sunHaar N)) =
      (1 / (N : ℝ)) * ∑ a : Fin N, ∑ b : Fin N, Complex.normSq (J a b) := by
  let F : SUN N → ℂ := fun g => ((g.1 * J).trace) * star ((g.1 * J).trace)
  have hF_re : ∀ g : SUN N, (F g).re = Complex.normSq ((g.1 * J).trace) := by
    intro g
    dsimp only [F]
    rw [Complex.star_def, Complex.mul_conj]
    exact Complex.ofReal_re _
  have htr_c : Continuous (fun g : SUN N => (g.1 * J).trace) := by
    have hpt : (fun g : SUN N => (g.1 * J).trace) =
        fun g => ∑ a : Fin N, ∑ b : Fin N, g.1 a b * J b a := by
      funext g; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [hpt]
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      (continuous_sun_matrix_entry a b).mul continuous_const
  have hint_F : Integrable F (sunHaar N) :=
    (htr_c.mul (continuous_star.comp htr_c)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre_comm : (∫ g : SUN N, Complex.normSq ((g.1 * J).trace) ∂(sunHaar N)) =
      (∫ g : SUN N, F g ∂(sunHaar N)).re := by
    simp_rw [← hF_re]
    exact ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_F
  rw [hre_comm]
  dsimp only [F]
  rw [integral_sunHaar_trace_mul_conj_trace_eq N J J]
  have hsum_real : (J * Jᴴ).trace =
      (((∑ a : Fin N, ∑ b : Fin N, Complex.normSq (J a b)) : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    push_cast
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Complex.star_def, Complex.mul_conj]
  rw [hsum_real]
  have hdiv_real : ((1 : ℂ) / (N : ℂ)) = (((1 / (N : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
  rw [hdiv_real, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Frobenius / Hilbert–Schmidt norm specialization of `TruthMines.Core.hsNormSq_unitary` to `SUN N`:
`∑ a : Fin N, ∑ b : Fin N, Complex.normSq (M.1 a b) = N`. -/
theorem sum_normSq_sun_eq (N : ℕ) (M : SUN N) :
    (∑ a : Fin N, ∑ b : Fin N, Complex.normSq (M.1 a b)) = (N : ℝ) := by
  have hhs := TruthMines.Core.hsNormSq_unitary ((Matrix.mem_specialUnitaryGroup_iff.mp M.2).1)
  unfold TruthMines.Core.hsNormSq at hhs
  simp_rw [Complex.normSq_eq_norm_sq]
  simpa [Fintype.card_fin] using hhs

/-- Unit `L²(sunHaar N)` norm of the fundamental character `g ↦ Tr(g M)` for any `M : SUN N`
(`N ≥ 1`): `∫ g : SUN N, Complex.normSq ((g * M).1.trace) ∂(sunHaar N) = 1`. -/
theorem integral_sunHaar_normSq_trace_mul_sun_eq_one
    (N : ℕ) [NeZero N] (M : SUN N) :
    (∫ g : SUN N, Complex.normSq ((g * M).1.trace) ∂(sunHaar N)) = 1 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  change (∫ g : SUN N, Complex.normSq ((g.1 * M.1).trace) ∂(sunHaar N)) = 1
  rw [integral_sunHaar_normSq_trace_mul_eq N M.1, sum_normSq_sun_eq N M, one_div,
    inv_mul_cancel₀ hN_ne]

end TruthMines.Core.MeasureTheory.GaugeTheory
