module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TruthMines.Core.LinearAlgebra.Unitary
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNHaar

/-!
# `SU(N)` Center Characters, Quadratic Casimir, Schur Orthogonality, and Weingarten Haar Moments

Representation-theoretic and Haar-moment calculus on `SUN N := Matrix.specialUnitaryGroup (Fin N) ℂ`
with normalized bi-invariant probability Haar measure `sunHaar N` (Weyl 1939; Creutz, *J. Math.
Phys.* **19** (1978), 2043–2046; Collins–Śniady, *Commun. Math. Phys.* **264** (2006), 773–795):

1. **Cyclic Center `ℤ_N ↪ SU(N)` and Character Sum Vanishing**:
   - `centerScalar N k` (`exp(2πi k / N)`), `centerPhase N k : SUN N`, `centerPhase_mul`, and
     `sum_centerScalar_eq_zero` (`∑ k : ZMod N, centerScalar N k = 0` for `N ≥ 2`).
2. **`𝔰𝔲(N)` Exponential Curves, Fundamental Quadratic Casimir, and Adjoint Schur Lemma**:
   - Projected traceless Hermitian generators `suGenerator N α`, determinant-`1` curves
     `sunExp B hBH hBtr t : SUN N`, quadratic Casimir completeness
     `sum_suGenerator_sq : ∑ α, (suGenerator N α)^2 = ((N - 1 / N : ℝ) : ℂ) • 1`, and adjoint Haar
     annihilation `integral_sunHaar_conj_entry_eq_zero` for traceless matrices.
3. **Schur–Weingarten First & Second Haar Moments, `1 / N²` MGF Bound, and `SU(2)` Trace Calculus**:
   - `integral_sunHaar_entry_eq_zero` (`N ≥ 2`) and exact matrix-coefficient orthogonality
     `integral_sunHaar_entry_mul_conj_eq : ∫ g_{ij} conj(g_{kl}) dμ_Haar(g) = δ_{ik} δ_{jl} / N`;
   - Sesquilinear and squared trace moments `integral_sunHaar_trace_mul_conj_trace_eq` and
     `integral_sunHaar_normSq_trace_mul_eq`, plus the two-sided `1 / N²` Weingarten Haar MGF
     sandwich `integral_sunHaar_exp_re_trace_sum_bounds` (`N ≥ 2`);
   - `SU(2)` real-trace and quaternion centrality identities `im_trace_sun_two_eq_zero`,
     `sun_two_add_inv_eq_trace_smul_one`, and `integral_sunHaar_two_re_trace_sq_eq_one`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Set Finset Matrix
open scoped BigOperators Matrix

/-! ## Section 1: Cyclic Center `ℤ_N ↪ SU(N)` and Character Orthogonality -/

/-- The scalar `N`-th root of unity `ω^k = exp(2πi k / N)` for `k : ZMod N`. -/
noncomputable def centerScalar (N : ℕ) (k : ZMod N) : ℂ :=
  Complex.exp (2 * ↑Real.pi * Complex.I * (k.val : ℂ) / (N : ℂ))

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

/-- Embedding of the cyclic center `ℤ_N` into `SU(N)` via `k ↦ ω^k I_N`. -/
noncomputable def centerPhase (N : ℕ) [NeZero N] (k : ZMod N) : SUN N :=
  ⟨centerScalar N k • (1 : Matrix (Fin N) (Fin N) ℂ), by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
    refine ⟨?_, ?_⟩
    · rw [star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        centerScalar_conj_mul, one_smul]
    · rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, centerScalar_pow_eq_one]⟩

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

theorem centerPhase_mul (N : ℕ) [NeZero N] (j k : ZMod N) :
    centerPhase N (j + k) = centerPhase N j * centerPhase N k := by
  apply Subtype.ext
  ext a b
  change (centerScalar N (j + k) • (1 : Matrix (Fin N) (Fin N) ℂ)) a b =
    ((centerScalar N j • (1 : Matrix (Fin N) (Fin N) ℂ)) *
      (centerScalar N k • (1 : Matrix (Fin N) (Fin N) ℂ))) a b
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, centerScalar_add]

theorem sum_centerScalar_eq_zero {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    ∑ k : ZMod N, centerScalar N k = 0 := by
  have h1_ne : centerScalar N 1 ≠ 1 := by
    unfold centerScalar
    rw [Ne, Complex.exp_eq_one_iff]
    rintro ⟨m, hm⟩
    have hFact : Fact (1 < N) := ⟨by omega⟩
    have hval1 : ((1 : ZMod N).val : ℕ) = 1 := @ZMod.val_one N hFact
    rw [hval1, Nat.cast_one, mul_one] at hm
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpi_ne : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hm' : (1 : ℂ) = (m : ℂ) * (N : ℂ) := by
      apply mul_left_cancel₀ hpi_ne
      calc
        (2 * ↑Real.pi * Complex.I : ℂ) * 1 =
            (2 * ↑Real.pi * Complex.I / (N : ℂ)) * (N : ℂ) := by field_simp [hN_ne]
        _ = ((m : ℂ) * (2 * ↑Real.pi * Complex.I)) * (N : ℂ) := by rw [hm]
        _ = (2 * ↑Real.pi * Complex.I) * ((m : ℂ) * (N : ℂ)) := by ring
    have hmz : (1 : ℤ) = m * (N : ℤ) := by exact_mod_cast hm'
    have hdvd : (N : ℤ) ∣ 1 := ⟨m, by linarith⟩
    have hle : (N : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd
    omega
  have hshift : centerScalar N 1 * (∑ k : ZMod N, centerScalar N k) =
      ∑ k : ZMod N, centerScalar N k := by
    rw [Finset.mul_sum]
    simp_rw [← centerScalar_add]
    exact Fintype.sum_equiv (Equiv.addLeft (1 : ZMod N)) _ _ (fun _ => rfl)
  have hzero : (centerScalar N 1 - 1) * (∑ k : ZMod N, centerScalar N k) = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr h1_ne)

/-! ## Section 2: `𝔰𝔲(N)` Generators, Determinant-`1` Curves, Quadratic Casimir, and Adjoint Schur Lemma -/

/-- Traceless Hermitian generator `T_α = E_α - (Tr(E_α) / N) I_N` of `𝔰𝔲(N)` built from the
orthonormal `N × N` Hermitian basis `TruthMines.Core.hermitianBasis N`. -/
noncomputable def suGenerator (N : ℕ) (α : Fin N × Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  TruthMines.Core.hermitianBasis N α -
    ((TruthMines.Core.hermitianBasis N α).trace / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ)

private theorem trace_hermitianBasis (N : ℕ) (α : Fin N × Fin N) :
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

theorem suGenerator_isHermitian (N : ℕ) (α : Fin N × Fin N) :
    (suGenerator N α).IsHermitian := by
  unfold suGenerator
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub,
    (TruthMines.Core.hermitianBasis_isHermitian N α).eq,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, trace_hermitianBasis]
  split_ifs <;> simp

theorem suGenerator_trace_eq_zero {N : ℕ} (hN : 1 ≤ N) (α : Fin N × Fin N) :
    (suGenerator N α).trace = 0 := by
  unfold suGenerator
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_mul_cancel₀ _ hNc, sub_self]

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

/-- Exact `SU(N)` fundamental quadratic Casimir completeness identity:
`∑ α : Fin N × Fin N, (suGenerator N α)^2 = (N - 1/N) I_N`. -/
theorem sum_suGenerator_sq {N : ℕ} (hN : 1 ≤ N) :
    ∑ α : Fin N × Fin N, (suGenerator N α) ^ 2 =
      (((N : ℝ) - 1 / (N : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : ∀ α : Fin N × Fin N,
      (suGenerator N α) ^ 2 =
        (TruthMines.Core.hermitianBasis N α) ^ 2 -
        ((2 * (TruthMines.Core.hermitianBasis N α).trace / (N : ℂ))) •
          TruthMines.Core.hermitianBasis N α +
        (((TruthMines.Core.hermitianBasis N α).trace ^ 2 / ((N : ℂ) ^ 2))) •
          (1 : Matrix (Fin N) (Fin N) ℂ) := by
    intro α
    unfold suGenerator
    set E := TruthMines.Core.hermitianBasis N α
    set c : ℂ := E.trace / (N : ℂ)
    calc
      (E - c • (1 : Matrix (Fin N) (Fin N) ℂ)) ^ 2
          = (E - c • 1) * (E - c • 1) := sq _
      _ = E ^ 2 - (2 * c) • E + (c ^ 2) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
          simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
            Matrix.mul_one, sq, smul_smul, two_mul, add_smul]
          abel
      _ = E ^ 2 - (2 * E.trace / (N : ℂ)) • E +
            (E.trace ^ 2 / (N : ℂ) ^ 2) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
          have hc1 : 2 * c = 2 * E.trace / (N : ℂ) := by dsimp [c]; ring
          have hc2 : c ^ 2 = E.trace ^ 2 / (N : ℂ) ^ 2 := by dsimp [c]; ring
          rw [hc1, hc2]
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [TruthMines.Core.sum_hermitianBasis_sq]
  have hdiag_E : ∑ α : Fin N × Fin N,
      (2 * (TruthMines.Core.hermitianBasis N α).trace / (N : ℂ)) •
        TruthMines.Core.hermitianBasis N α =
      ((2 : ℂ) / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    have h1 := (TruthMines.Core.hermitianBasis_expand N (1 : Matrix (Fin N) (Fin N) ℂ)).symm
    have hcoeff : ∀ α : Fin N × Fin N,
        TruthMines.Core.hsInner (TruthMines.Core.hermitianBasis N α) 1 =
          (TruthMines.Core.hermitianBasis N α).trace := by
      intro α
      unfold TruthMines.Core.hsInner
      rw [(TruthMines.Core.hermitianBasis_isHermitian N α).eq, mul_one]
    simp_rw [hcoeff] at h1
    calc
      ∑ α : Fin N × Fin N,
          (2 * (TruthMines.Core.hermitianBasis N α).trace / (N : ℂ)) •
            TruthMines.Core.hermitianBasis N α
          = ((2 : ℂ) / (N : ℂ)) •
              ∑ α : Fin N × Fin N,
                (TruthMines.Core.hermitianBasis N α).trace •
                  TruthMines.Core.hermitianBasis N α := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [smul_smul]
            congr 1
            ring
      _ = ((2 : ℂ) / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) := by rw [h1]
  have hdiag_sq : ∑ α : Fin N × Fin N,
      ((TruthMines.Core.hermitianBasis N α).trace ^ 2 / (N : ℂ) ^ 2) •
        (1 : Matrix (Fin N) (Fin N) ℂ) =
      ((1 : ℂ) / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    rw [← Finset.sum_smul]
    congr 1
    simp_rw [trace_hermitianBasis]
    have hcard : (∑ α : Fin N × Fin N,
        ((if α.1 = α.2 then (1 : ℂ) else 0) ^ 2 / (N : ℂ) ^ 2)) =
        (N : ℂ) / (N : ℂ) ^ 2 := by
      rw [← Finset.sum_div]
      congr 1
      have hite : ∀ α : Fin N × Fin N,
          (if α.1 = α.2 then (1 : ℂ) else 0) ^ 2 = if α.1 = α.2 then 1 else 0 := by
        intro α
        split_ifs <;> norm_num
      simp_rw [hite, Fintype.sum_prod_type]
      simp [Fintype.card_fin]
    rw [hcard]
    field_simp [hNc]
  rw [hdiag_E, hdiag_sq]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.one_apply_eq, mul_one]
    field_simp [hNc]
    ring
  · simp [Matrix.one_apply_ne hij]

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

/-! ## Section 3: Schur–Weingarten First & Second Haar Moments and `1 / N²` Haar MGF Sandwich -/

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

/-- Exact `SU(N)` Schur–Weingarten matrix-coefficient orthogonality:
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

/-- First-moment Haar vanishing of `Re Tr(g J)` on `SU(N)` for `N ≥ 2`. -/
theorem integral_sunHaar_trace_mul_eq_zero
    {N : ℕ} (hN : 2 ≤ N) (J : Matrix (Fin N) (Fin N) ℂ) :
    (∫ g : SUN N, ((g.1 * J).trace.re) ∂(sunHaar N)) = 0 := by
  have : NeZero N := ⟨by omega⟩
  let I_c : ℂ := ∫ g : SUN N, (g.1 * J).trace ∂(sunHaar N)
  have hcont_tr : Continuous (fun g : SUN N => (g.1 * J).trace) := by
    have hpt : (fun g : SUN N => (g.1 * J).trace) =
        fun g => ∑ a : Fin N, ∑ b : Fin N, g.1 a b * J b a := by
      funext g; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [hpt]
    exact continuous_finsetSum _ fun a _ =>
      continuous_finsetSum _ fun b _ => (continuous_sun_matrix_entry a b).mul continuous_const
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
  have hIc0 : I_c = 0 := (mul_eq_zero.mp hsum.symm).resolve_left hN_ne
  have hre : (∫ g : SUN N, ((g.1 * J).trace.re) ∂(sunHaar N)) = I_c.re := by
    have hint : Integrable (fun g : SUN N => (g.1 * J).trace) (sunHaar N) :=
      hcont_tr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact ContinuousLinearMap.integral_comp_comm Complex.reCLM hint
  rw [hre, hIc0, Complex.zero_re]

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

/-- Frobenius / Hilbert–Schmidt norm identity on `SUN N`:
`∑ a : Fin N, ∑ b : Fin N, Complex.normSq (M.1 a b) = N`. -/
theorem sum_normSq_sun_eq (N : ℕ) (M : SUN N) :
    (∑ a : Fin N, ∑ b : Fin N, Complex.normSq (M.1 a b)) = (N : ℝ) := by
  have hunit : (M.1)ᴴ * M.1 = 1 := by
    have hinv : (M⁻¹).1 = (M.1)ᴴ := by
      change (star M).1 = (M.1)ᴴ; simp [Matrix.star_eq_conjTranspose]
    rw [← hinv]
    change (M⁻¹ * M).1 = 1
    rw [inv_mul_cancel]; rfl
  have hcol : ∀ b : Fin N, (∑ a : Fin N, Complex.normSq (M.1 a b)) = 1 := by
    intro b
    have hbb := congrArg Complex.re (congrFun (congrFun hunit b) b)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.one_re] at hbb
    have hre : (∑ a : Fin N, star (M.1 a b) * M.1 a b).re =
        ∑ a : Fin N, Complex.normSq (M.1 a b) := by
      have hterm : ∀ a : Fin N,
          (star (M.1 a b) * M.1 a b) = ((Complex.normSq (M.1 a b) : ℝ) : ℂ) := fun a => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj]
      simp_rw [hterm]
      rw [← Complex.ofReal_sum, Complex.ofReal_re]
    rw [← hre, hbb]
  rw [Finset.sum_comm]
  simp_rw [hcol]
  simp

private theorem abs_trace_re_sun_le {N : ℕ} (M : SUN N) :
    |M.1.trace.re| ≤ (N : ℝ) := by
  have hnorm : ‖M.1.trace‖ ≤ (N : ℝ) := by
    unfold Matrix.trace Matrix.diag
    calc
      ‖∑ i : Fin N, M.1 i i‖ ≤ ∑ i : Fin N, ‖M.1 i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
          entry_norm_bound_of_unitary ((Matrix.mem_specialUnitaryGroup_iff.mp M.2).1) i i
      _ = (N : ℝ) := by simp
  exact (Complex.abs_re_le_norm M.1.trace).trans hnorm

private theorem exp_le_one_add_add_two_exp_mul_sq {t B : ℝ} (htB : |t| ≤ B) :
    Real.exp t ≤ 1 + t + 2 * Real.exp B * t ^ 2 := by
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg t) htB
  have hexpB_ge1 : 1 ≤ Real.exp B := Real.one_le_exp hB_nn
  have ht_le_B : t ≤ B := (abs_le.mp htB).2
  by_cases ht0 : t ≤ 0
  · have h1 := Real.add_one_le_exp (-t)
    have hprod : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    have he_pos : 0 < Real.exp t := Real.exp_pos t
    have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt he_pos)
    have hquad : 1 ≤ (-t + 1) * (1 + t + t ^ 2) := by
      have hcube : 0 ≤ (-t) * t ^ 2 := mul_nonneg (by linarith) (sq_nonneg t)
      nlinarith
    have hle1 : Real.exp t ≤ 1 + t + t ^ 2 := by nlinarith
    nlinarith [sq_nonneg t]
  · have ht0' : 0 < t := lt_of_not_ge ht0; clear ht0
    by_cases ht1 : t ≤ 1
    · have h1 := Real.add_one_le_exp (-(t / 2))
      have hprod : Real.exp (-(t / 2)) * Real.exp (t / 2) = 1 := by rw [← Real.exp_add]; simp
      have he_pos : 0 < Real.exp (t / 2) := Real.exp_pos _
      have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt he_pos)
      have hquad : 1 ≤ (-(t / 2) + 1) * (1 + t / 2 + t ^ 2 / 2) := by
        have hrem : 0 ≤ (1 - t) * t ^ 2 := mul_nonneg (by linarith) (sq_nonneg t)
        nlinarith
      have hhalf : Real.exp (t / 2) ≤ 1 + t / 2 + t ^ 2 / 2 := by nlinarith
      have hsq : (Real.exp (t / 2)) ^ 2 ≤ (1 + t / 2 + t ^ 2 / 2) ^ 2 := by nlinarith
      have hexp_sq : Real.exp t = (Real.exp (t / 2)) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hpoly : (1 + t / 2 + t ^ 2 / 2) ^ 2 ≤ 1 + t + 2 * t ^ 2 := by
        have ht3 : t ^ 3 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
        have ht4 : t ^ 4 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
        nlinarith
      nlinarith [sq_nonneg t]
    · have ht1' : 1 < t := lt_of_not_ge ht1; clear ht1
      have hexp_le : Real.exp t ≤ Real.exp B := Real.exp_le_exp.mpr ht_le_B
      have ht2 : 1 ≤ t ^ 2 := by nlinarith
      nlinarith [Real.exp_pos B]

/-- Two-sided non-Abelian `SU(N)` (`N ≥ 2`) `1 / N²` Weingarten Haar exponential MGF sandwich:
for any finite family `M : I → SUN N` and real couplings `c : I → ℝ` with `∑ r, |c r| ≤ B`,
`1 ≤ ∫ g : SUN N, exp(∑ r, c r * ((g * M r).1.trace.re / N)) dμ_Haar(g) ≤ exp(2 e^B B² / N²)`. -/
theorem integral_sunHaar_exp_re_trace_sum_bounds
    {N : ℕ} (hN : 2 ≤ N) {I : Type*} [Fintype I]
    (M : I → SUN N) (c : I → ℝ) {B : ℝ} (hB : (∑ r : I, |c r|) ≤ B) :
    let t : SUN N → ℝ := fun g => ∑ r : I, c r * (((g * M r).1.trace.re) / (N : ℝ))
    1 ≤ ∫ g : SUN N, Real.exp (t g) ∂(sunHaar N) ∧
    (∫ g : SUN N, Real.exp (t g) ∂(sunHaar N)) ≤
      Real.exp (2 * Real.exp B * B ^ 2 / (N : ℝ) ^ 2) := by
  intro t
  have : NeZero N := ⟨by omega⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let X : I → SUN N → ℝ := fun r g => ((g * M r).1.trace.re) / (N : ℝ)
  have hX_cont : ∀ r : I, Continuous (X r) := by
    intro r
    dsimp only [X]
    refine Continuous.div_const ?_ _
    have hpt : (fun g : SUN N => (g * M r).1.trace.re) =
        fun g => ∑ a : Fin N, ∑ b : Fin N, (g.1 a b * (M r).1 b a).re := by
      funext g
      change Complex.reAddGroupHom (∑ a : Fin N, (g.1 * (M r).1) a a) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      change (∑ b : Fin N, g.1 a b * (M r).1 b a).re = _
      exact map_sum Complex.reAddGroupHom _ _
    rw [hpt]
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      Complex.continuous_re.comp ((continuous_sun_matrix_entry a b).mul continuous_const)
  have ht_cont : Continuous t :=
    continuous_finsetSum _ fun r _ => continuous_const.mul (hX_cont r)
  have ht_int : Integrable t (sunHaar N) :=
    ht_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hexp_int : Integrable (fun g => Real.exp (t g)) (sunHaar N) :=
    (Real.continuous_exp.comp ht_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ht_mean : (∫ g : SUN N, t g ∂(sunHaar N)) = 0 := by
    dsimp only [t]
    rw [integral_finsetSum _ fun r _ => ((hX_cont r).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [integral_const_mul]
    have hz : (∫ g : SUN N, X r g ∂(sunHaar N)) = 0 := by
      dsimp only [X]
      rw [integral_div]
      have h0 := integral_sunHaar_trace_mul_eq_zero hN (M r).1
      change (∫ g : SUN N, ((g.1 * (M r).1).trace.re) ∂(sunHaar N)) / (N : ℝ) = 0
      rw [h0, zero_div]
    rw [hz, mul_zero]
  have hlower : 1 ≤ ∫ g : SUN N, Real.exp (t g) ∂(sunHaar N) := by
    have hc1_int : Integrable (fun _ : SUN N => (1 : ℝ)) (sunHaar N) := integrable_const (1 : ℝ)
    have hle : (∫ g : SUN N, (t g + 1) ∂(sunHaar N)) ≤
        ∫ g : SUN N, Real.exp (t g) ∂(sunHaar N) :=
      integral_mono (ht_int.add hc1_int) hexp_int
        fun g => Real.add_one_le_exp (t g)
    rw [integral_add ht_int hc1_int, ht_mean, zero_add, integral_const] at hle
    have huniv : (sunHaar N).real Set.univ = 1 := by simp [Measure.real, measure_univ]
    rw [huniv, one_smul] at hle
    exact hle
  have ht_abs : ∀ g : SUN N, |t g| ≤ B := by
    intro g
    have hXr_abs : ∀ r : I, |X r g| ≤ 1 := fun r => by
      dsimp only [X]
      rw [abs_div, abs_of_pos hN_pos]
      exact (div_le_one hN_pos).mpr (abs_trace_re_sun_le (g * M r))
    calc |t g| ≤ ∑ r : I, |c r * X r g| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r : I, |c r| * |X r g| := by simp_rw [abs_mul]
      _ ≤ ∑ r : I, |c r| * 1 :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hXr_abs r) (abs_nonneg _)
      _ = ∑ r : I, |c r| := by simp
      _ ≤ B := hB
  have hX_sq : ∀ r : I, (∫ g : SUN N, (X r g) ^ 2 ∂(sunHaar N)) ≤ 1 / (N : ℝ) ^ 2 := by
    intro r
    have hpt_le : ∀ g : SUN N,
        (X r g) ^ 2 ≤ Complex.normSq ((g.1 * (M r).1).trace) / (N : ℝ) ^ 2 := by
      intro g
      dsimp only [X]
      rw [div_pow]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      have hns : Complex.normSq ((g.1 * (M r).1).trace) =
          ((g.1 * (M r).1).trace.re) ^ 2 + ((g.1 * (M r).1).trace.im) ^ 2 := by
        rw [Complex.normSq_apply]; ring
      change ((g.1 * (M r).1).trace.re) ^ 2 ≤ _
      linarith [sq_nonneg ((g.1 * (M r).1).trace.im)]
    have hcont_ns : Continuous (fun g : SUN N =>
        Complex.normSq ((g.1 * (M r).1).trace) / (N : ℝ) ^ 2) := by
      have htr_c : Continuous (fun g : SUN N => (g.1 * (M r).1).trace) := by
        have hpt : (fun g : SUN N => (g.1 * (M r).1).trace) =
            fun g => ∑ a : Fin N, ∑ b : Fin N, g.1 a b * (M r).1 b a := by
          funext g; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        rw [hpt]
        exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
          (continuous_sun_matrix_entry a b).mul continuous_const
      exact (Complex.continuous_normSq.comp htr_c).div_const _
    have hXr2_c : Continuous (fun g : SUN N => (X r g) ^ 2) := (hX_cont r).pow 2
    have hmono := integral_mono (μ := sunHaar N)
      (hXr2_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hcont_ns.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      hpt_le
    rw [integral_div, integral_sunHaar_normSq_trace_mul_eq N (M r).1,
      sum_normSq_sun_eq N (M r)] at hmono
    have hsimpl : (1 / (N : ℝ)) * (N : ℝ) / (N : ℝ) ^ 2 = 1 / (N : ℝ) ^ 2 := by
      field_simp [ne_of_gt hN_pos]
    rwa [hsimpl] at hmono
  let S_abs : ℝ := ∑ r : I, |c r|
  have hcs_pt : ∀ g : SUN N, (t g) ^ 2 ≤ S_abs * ∑ r : I, |c r| * (X r g) ^ 2 := by
    intro g
    have h1 : |t g| ≤ ∑ r : I, |c r| * |X r g| := by
      calc |t g| ≤ ∑ r : I, |c r * X r g| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ r : I, |c r| * |X r g| := by simp_rw [abs_mul]
    have hsq1 : (t g) ^ 2 ≤ (∑ r : I, |c r| * |X r g|) ^ 2 := by
      rw [← sq_abs (t g)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hdiff : 0 ≤ S_abs * (∑ r : I, |c r| * (X r g) ^ 2) -
        (∑ r : I, |c r| * |X r g|) ^ 2 := by
      have hid : 2 * (S_abs * (∑ r : I, |c r| * (X r g) ^ 2) -
          (∑ r : I, |c r| * |X r g|) ^ 2) =
          ∑ r : I, ∑ s : I, |c r| * |c s| * (|X r g| - |X s g|) ^ 2 := by
        dsimp only [S_abs]
        have hterm : ∀ r s : I,
            |c r| * |c s| * (|X r g| - |X s g|) ^ 2 =
              |c r| * (|c s| * (X s g) ^ 2) + (|c r| * (X r g) ^ 2) * |c s| -
                2 * ((|c r| * |X r g|) * (|c s| * |X s g|)) := fun r s => by
          have hr2 : |X r g| ^ 2 = (X r g) ^ 2 := sq_abs _
          have hs2 : |X s g| ^ 2 = (X s g) ^ 2 := sq_abs _
          calc |c r| * |c s| * (|X r g| - |X s g|) ^ 2
              = |c r| * |c s| * (|X r g| ^ 2 + |X s g| ^ 2 - 2 * |X r g| * |X s g|) := by ring
            _ = _ := by rw [hr2, hs2]; ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, sq]
        ring
      have hsum_nn : 0 ≤ ∑ r : I, ∑ s : I, |c r| * |c s| * (|X r g| - |X s g|) ^ 2 :=
        Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => by positivity
      linarith
    linarith
  have ht2_c : Continuous (fun g : SUN N => (t g) ^ 2) := ht_cont.pow 2
  have ht2_int : Integrable (fun g : SUN N => (t g) ^ 2) (sunHaar N) :=
    ht2_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ht_sq_le : (∫ g : SUN N, (t g) ^ 2 ∂(sunHaar N)) ≤ B ^ 2 / (N : ℝ) ^ 2 := by
    have hXr2_int : ∀ r : I, Integrable (fun g : SUN N => |c r| * (X r g) ^ 2) (sunHaar N) :=
      fun r => (continuous_const.mul ((hX_cont r).pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_rhs : Integrable (fun g : SUN N => S_abs * ∑ r : I, |c r| * (X r g) ^ 2)
        (sunHaar N) := (integrable_finsetSum _ fun r _ => hXr2_int r).const_mul S_abs
    have hm1 := integral_mono ht2_int hint_rhs hcs_pt
    rw [integral_const_mul, integral_finsetSum _ fun r _ => hXr2_int r] at hm1
    have hsum_le : (∑ r : I, ∫ g : SUN N, |c r| * (X r g) ^ 2 ∂(sunHaar N)) ≤
        S_abs * (1 / (N : ℝ) ^ 2) := by
      calc (∑ r : I, ∫ g : SUN N, |c r| * (X r g) ^ 2 ∂(sunHaar N))
          = ∑ r : I, |c r| * ∫ g : SUN N, (X r g) ^ 2 ∂(sunHaar N) :=
              Finset.sum_congr rfl fun r _ => integral_const_mul _ _
        _ ≤ ∑ r : I, |c r| * (1 / (N : ℝ) ^ 2) :=
              Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hX_sq r) (abs_nonneg _)
        _ = S_abs * (1 / (N : ℝ) ^ 2) := (Finset.sum_mul _ _ _).symm
    have hS_nn : 0 ≤ S_abs := Finset.sum_nonneg fun r _ => abs_nonneg _
    have hSB : S_abs ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hS_nn hB 2
    calc (∫ g : SUN N, (t g) ^ 2 ∂(sunHaar N))
        ≤ S_abs * (S_abs * (1 / (N : ℝ) ^ 2)) :=
            le_trans hm1 (mul_le_mul_of_nonneg_left hsum_le hS_nn)
      _ = S_abs ^ 2 / (N : ℝ) ^ 2 := by ring
      _ ≤ B ^ 2 / (N : ℝ) ^ 2 := div_le_div_of_nonneg_right hSB (sq_nonneg _)
  have hupper : (∫ g : SUN N, Real.exp (t g) ∂(sunHaar N)) ≤
      Real.exp (2 * Real.exp B * B ^ 2 / (N : ℝ) ^ 2) := by
    have h1t_int : Integrable (fun g : SUN N => (1 : ℝ) + t g) (sunHaar N) :=
      (integrable_const (1 : ℝ)).add ht_int
    have hq2_int : Integrable (fun g : SUN N => 2 * Real.exp B * (t g) ^ 2) (sunHaar N) :=
      ht2_int.const_mul (2 * Real.exp B)
    have hint_quad : Integrable (fun g : SUN N => (1 + t g) + 2 * Real.exp B * (t g) ^ 2)
        (sunHaar N) := h1t_int.add hq2_int
    have hm := integral_mono hexp_int hint_quad
      fun g => exp_le_one_add_add_two_exp_mul_sq (ht_abs g)
    rw [integral_add h1t_int hq2_int,
      integral_add (integrable_const (1 : ℝ)) ht_int,
      integral_const, ht_mean, add_zero, integral_const_mul] at hm
    have huniv : (sunHaar N).real Set.univ = 1 := by simp [Measure.real, measure_univ]
    rw [huniv, one_smul] at hm
    have h1 : 1 + 2 * Real.exp B * (∫ g : SUN N, (t g) ^ 2 ∂(sunHaar N)) ≤
        1 + 2 * Real.exp B * (B ^ 2 / (N : ℝ) ^ 2) := by
      have hexp_pos : 0 ≤ 2 * Real.exp B := by positivity
      linarith [mul_le_mul_of_nonneg_left ht_sq_le hexp_pos]
    have h2 : 1 + 2 * Real.exp B * (B ^ 2 / (N : ℝ) ^ 2) ≤
        Real.exp (2 * Real.exp B * B ^ 2 / (N : ℝ) ^ 2) := by
      have hrew : 1 + 2 * Real.exp B * (B ^ 2 / (N : ℝ) ^ 2) =
          (2 * Real.exp B * B ^ 2 / (N : ℝ) ^ 2) + 1 := by ring
      rw [hrew]
      exact Real.add_one_le_exp _
    exact le_trans hm (le_trans h1 h2)
  exact ⟨hlower, hupper⟩

/-! ## Section 4: `SU(2)` Real-Trace Character and Quaternion Centrality Identities -/

private def sunTwoAdjugate (U : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun r c =>
    if r = 0 then (if c = 0 then U.1 1 1 else -U.1 0 1)
    else (if c = 0 then -U.1 1 0 else U.1 0 0)

private theorem sun_two_adjugate_eq_inv (U : SUN 2) :
    (U⁻¹).1 = sunTwoAdjugate U := by
  have hdet : U.1 0 0 * U.1 1 1 - U.1 0 1 * U.1 1 0 = 1 := by
    have hd : U.1.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp U.2).2
    rwa [Matrix.det_fin_two] at hd
  have hmul : U.1 * sunTwoAdjugate U = 1 := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    ext i j
    fin_cases i <;> fin_cases j
    · change (U.1 * sunTwoAdjugate U) 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [sunTwoAdjugate, Matrix.of_apply, Matrix.one_apply_eq, h10, ↓reduceIte]
      linear_combination hdet
    · change (U.1 * sunTwoAdjugate U) 0 1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [sunTwoAdjugate, Matrix.of_apply, Matrix.one_apply_ne h01, h10, ↓reduceIte]
      ring
    · change (U.1 * sunTwoAdjugate U) 1 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [sunTwoAdjugate, Matrix.of_apply, Matrix.one_apply_ne h10, h10, ↓reduceIte]
      ring
    · change (U.1 * sunTwoAdjugate U) 1 1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [sunTwoAdjugate, Matrix.of_apply, Matrix.one_apply_eq, h10, ↓reduceIte]
      linear_combination hdet
  have hinvU : (U⁻¹).1 * U.1 = 1 := by
    change (U⁻¹ * U).1 = 1; rw [inv_mul_cancel]; rfl
  calc (U⁻¹).1 = (U⁻¹).1 * (U.1 * sunTwoAdjugate U) := by rw [hmul, Matrix.mul_one]
    _ = ((U⁻¹).1 * U.1) * sunTwoAdjugate U := (Matrix.mul_assoc _ _ _).symm
    _ = sunTwoAdjugate U := by rw [hinvU, Matrix.one_mul]

/-- Every `SU(2)` matrix has real trace (`Im Tr(U) = 0`). -/
theorem im_trace_sun_two_eq_zero (U : SUN 2) :
    U.1.trace.im = 0 := by
  have hinv_eq : (U⁻¹).1 = (U.1)ᴴ := by
    change (star U).1 = (U.1)ᴴ; simp [Matrix.star_eq_conjTranspose]
  have hadj := sun_two_adjugate_eq_inv U
  rw [hinv_eq] at hadj
  have h00 : star (U.1 0 0) = U.1 1 1 := by
    have h := congrFun (congrFun hadj 0) 0
    simpa [sunTwoAdjugate] using h
  have h11 : star (U.1 1 1) = U.1 0 0 := by
    have h := congrFun (congrFun hadj 1) 1
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simpa [sunTwoAdjugate, h10] using h
  have htr : U.1.trace = U.1 0 0 + U.1 1 1 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hconj : star U.1.trace = U.1.trace := by
    rw [htr, star_add, h00, h11, add_comm]
  have him := congrArg Complex.im hconj
  rw [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Quaternion / Cayley–Hamilton trace centrality on `SU(2)`:
`U + U⁻¹ = (Re Tr U) I₂` for every `U : SUN 2`. -/
theorem sun_two_add_inv_eq_trace_smul_one (U : SUN 2) :
    U.1 + (U⁻¹).1 = ((U.1.trace.re : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hadj := sun_two_adjugate_eq_inv U
  have htr_re : ((U.1.trace.re : ℂ)) = U.1 0 0 + U.1 1 1 := by
    have htr_c : U.1.trace = ((U.1.trace.re : ℂ)) := by
      apply Complex.ext
      · simp
      · simp [im_trace_sun_two_eq_zero U]
    rw [← htr_c]
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  rw [hadj, htr_re]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  ext i j
  fin_cases i <;> fin_cases j
  · simp [sunTwoAdjugate]
  · simp [sunTwoAdjugate, h01]
  · simp [sunTwoAdjugate, h10]
  · simp [sunTwoAdjugate, h10, add_comm]

/-- Exact real-trace second moment on `SU(2)`:
for every `M : SUN 2`, `∫ g : SUN 2, ((g * M).1.trace.re)^2 ∂(sunHaar 2) = 1`. -/
theorem integral_sunHaar_two_re_trace_sq_eq_one (M : SUN 2) :
    (∫ g : SUN 2, (((g * M).1.trace.re) ^ 2) ∂(sunHaar 2)) = 1 := by
  have hpt : ∀ g : SUN 2,
      (((g * M).1.trace.re) ^ 2) = Complex.normSq ((g.1 * M.1).trace) := by
    intro g
    have him : (g * M).1.trace.im = 0 := im_trace_sun_two_eq_zero (g * M)
    have hcoe : (g * M).1 = g.1 * M.1 := rfl
    rw [Complex.normSq_apply, ← hcoe, him]
    ring
  simp_rw [hpt]
  rw [integral_sunHaar_normSq_trace_mul_eq 2 M.1, sum_normSq_sun_eq 2 M]
  norm_num

end TruthMines.Core.MeasureTheory.GaugeTheory
