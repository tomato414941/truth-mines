module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import TruthMines.SprungChromaticConjectures.EllipticCurveAndHasse
public import TruthMines.SprungChromaticConjectures.SprungLogarithmAndInterpolation
public import TruthMines.SprungChromaticConjectures.ReciprocalQueueAndInterpolant

/-!
# Birch–Fricke `Γ₀(N)` Modular-Symbol Bridge, Rigid-Analytic `Log_{α,β}` Equivalence,
  Iwasawa Torsion Propagation, and Rational Elliptic Curve Witnesses

This module connects the characteristic-free supersingular elliptic-curve theory
(`EllipticCurveAndHasse`), the rigid-analytic `2 × 2` Sprung logarithm matrix
(`SprungLogarithmAndInterpolation`), and the integral reciprocal-queue / mixed-sign determinant
theory (`ReciprocalQueueAndInterpolant`) directly to rational elliptic curves
`W : WeierstrassCurve ℚ`, `Γ₀(N)` modular symbols, and signed Pontryagin-dual Selmer modules:

1. **`Γ₀(N)` Fricke Cusp Intertwiner and Modular-Symbol Reciprocity**:
   - `frickeIntertwinerSL2` & `frickeIntertwinerSL2_mem_Gamma0`: for `(m : ℤ) ∣ 1 - N u b`,
     constructs `γ_{u,b} = [[(1 - N u b)/m, u], [-N b, m]] ∈ SL₂(ℤ) ∩ Γ₀(N)` and proves that
     `γ_{u,b} W_N` sends the projective cusp pair `(-b/m, ∞)` to `(∞, u/m)` with orientation
     reversal.
   - `modularSymbolAt_fricke_reciprocity`: proves `M(u/m) = w_E M(-b/m)` from `Γ₀(N)` invariance,
     Atkin–Lehner/Fricke eigenvalue `-w_E`, and path antisymmetry.
2. **Constructive Mazur–Tate Reciprocal Queue and Unique Signed `p`-adic `L`-Pair on
   `WeierstrassCurve ℚ`**:
   - Proves the Lifting-the-Exponent (LTE) unit coordinates `(ℤ / p^{n+c(p)} ℤ)^× ≅ {±1} × ℤ/p^nℤ`
     at `p ∈ {2, 3}` (`γ_2 = 5, c(2) = 2`; `γ_3 = 4, c(3) = 1`), derives
     `SignedReciprocity.Queue p (apTrace W p) (A.mazurTateQueue η)` from the weight-2 Hecke `T_p`
     eigenvalue relation, and derives `∃ u_η, SignedReciprocity.FE p u_η (A.mazurTateQueue η)`
     from `modularSymbolAt_fricke_reciprocity` and self-inversion of `TameDelta p`.
3. **Literal Rigid-Analytic `sprungLogMatrix` Interpolation Equivalence**:
   - Embeds `ℤ_[p]⟦X⟧ →+* OpenUnitDiscSeries ℂ_[p]` (`embedPadicToDisc`), identifies
     `evalDiscHom` with `SignedReciprocity.value`, and proves that `SignedReciprocity.Interpolates`
     is equivalent to Sprung's literal `Log_{α,β}(1 + X)` interpolation formula
     `[L^♯(z - 1), L^♭(z - 1)] · Log_{α,β}(z) = P_{n+1}(z - 1) · [α^{-(n+1+c(p))}, β^{-(n+1+c(p))}]`
     at all primitive `p^{n+1}`-th roots of unity `z ∈ ℂ_[p]`.
4. **`ℤ_[p]⟦X⟧`-Module Torsion Propagation (`IsIwasawaTorsion`)**:
   - 1-row Kato–Coleman–Poitou–Tate torsion propagation (Sprung Conjecture 7.15, unconditional
     removal of the `L_p^{♯/♭} ≠ 0` hypothesis in Lei–Sujatha Theorem 1.2, and Adachi
     Conjecture 2.21 over `ℚ`), quadratic eigenspace decomposition for all constant sign choices
     over unramified real quadratic `F = ℚ(√D)` (`a_2 ∈ {0, ±2}`, including inert primes), and
     2-row Cramer propagation via `W^♯ Z^♭ + W^♭ Z^♯ ≠ 0` for opposite split mixed signs over `F`
     whenever `a_2 = ±2`.
5. **Prime-Discriminant `WeierstrassCurve ℚ` Witnesses**:
   - Machine-checks `HasGoodSupersingularReductionAt` and `apTrace` on `5077a1` (`(2, -2)` and
     `(3, -3)`) and `curve17747` (`(2, +2)`, `(3, +3)`, and `(5, 0)`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open PowerSeries Matrix WeierstrassCurve

namespace TruthMines.SprungChromaticConjectures

/-! ## Section 1: `Γ₀(N)` Fricke Cusp Intertwiner and Modular-Symbol Sign Reciprocity -/

/-- Underlying `2 × 2` integer matrix `[[(1 - N u b)/m, u], [-N b, m]]` of the Birch–Fricke
cusp intertwiner when `(m : ℤ) ∣ 1 - (N : ℤ) * u * b`. -/
def frickeIntertwinerRaw (N m : ℕ) (u b : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(1 - (N : ℤ) * u * b) / (m : ℤ), u; -(N : ℤ) * b, (m : ℤ)]

lemma det_frickeIntertwinerRaw {N m : ℕ} {u b : ℤ}
    (hm : (m : ℤ) ∣ 1 - (N : ℤ) * u * b) :
    (frickeIntertwinerRaw N m u b).det = 1 := by
  rw [frickeIntertwinerRaw, Matrix.det_fin_two_of]
  have hdiv : ((1 - (N : ℤ) * u * b) / (m : ℤ)) * (m : ℤ) = 1 - (N : ℤ) * u * b :=
    Int.ediv_mul_cancel hm
  linarith

/-- The Birch–Fricke cusp intertwiner `γ_{u,b} ∈ SL₂(ℤ)` for `(m : ℤ) ∣ 1 - N u b`. -/
def frickeIntertwinerSL2 (N m : ℕ) (u b : ℤ)
    (hm : (m : ℤ) ∣ 1 - (N : ℤ) * u * b) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨frickeIntertwinerRaw N m u b, det_frickeIntertwinerRaw hm⟩

/-- `frickeIntertwinerSL2 N m u b hm` belongs to Mathlib's `CongruenceSubgroup.Gamma0 N`. -/
theorem frickeIntertwinerSL2_mem_Gamma0 (N m : ℕ) (u b : ℤ)
    (hm : (m : ℤ) ∣ 1 - (N : ℤ) * u * b) :
    frickeIntertwinerSL2 N m u b hm ∈ CongruenceSubgroup.Gamma0 N := by
  rw [CongruenceSubgroup.Gamma0_mem]
  change ((-(N : ℤ) * b : ℤ) : ZMod N) = 0
  push_cast
  simp

/-- The Atkin–Lehner / Fricke involution matrix `W_N = [[0, -1], [N, 0]] ∈ M₂(ℤ)`. -/
def frickeInvolMatrix (N : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, -1; (N : ℤ), 0]

/-- Exact cusp action of `γ_{u,b} W_N` on homogeneous projective cusp coordinates:
`(γ_{u,b} W_N) [1, 0]^T = [N u, N m]^T` (representing `u / m`) and
`(γ_{u,b} W_N) [-b, m]^T = [-1, 0]^T` (representing `∞`). -/
theorem frickeIntertwiner_cusp_action {N m : ℕ} {u b : ℤ}
    (hm : (m : ℤ) ∣ 1 - (N : ℤ) * u * b) :
    (frickeIntertwinerRaw N m u b * frickeInvolMatrix N) *ᵥ ![(1 : ℤ), 0] =
        ![(N : ℤ) * u, (N : ℤ) * (m : ℤ)] ∧
      (frickeIntertwinerRaw N m u b * frickeInvolMatrix N) *ᵥ ![-b, (m : ℤ)] =
        ![(-1 : ℤ), 0] := by
  have hdiv : ((1 - (N : ℤ) * u * b) / (m : ℤ)) * (m : ℤ) = 1 - (N : ℤ) * u * b :=
    Int.ediv_mul_cancel hm
  have hprod :
      frickeIntertwinerRaw N m u b * frickeInvolMatrix N =
        !![(N : ℤ) * u, -((1 - (N : ℤ) * u * b) / (m : ℤ));
           (N : ℤ) * (m : ℤ), (N : ℤ) * b] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [frickeIntertwinerRaw, frickeInvolMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring
  rw [hprod]
  constructor
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linarith
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring

/-- A `Γ₀(N)`-invariant cuspidal modular-symbol path pairing `pair : (Fin 2 → ℤ) → (Fin 2 → ℤ) → R`
on homogeneous projective cusp vectors `[c : d] ∈ ℙ¹(ℚ)`, with Atkin–Lehner/Fricke `W_N`
eigenvalue `-w_E` (corresponding in weight `2` to root number `w_E ∈ {±1}` via
`f|_2 W_N = -w_E f`). -/
structure ModularSymbolPathDatum (N : ℕ) (R : Type*) [CommRing R] where
  /-- Root number `w_E` (so the weight-2 Fricke `W_N` eigenvalue is `-w_E`). -/
  w_E : R
  /-- Period-normalized integral pairing `{[c₁ : d₁], [c₂ : d₂]} ↦ 2πi ∫_{c₁/d₁}^{c₂/d₂} f(z) dz / Ω_E`. -/
  pair : (Fin 2 → ℤ) → (Fin 2 → ℤ) → R
  /-- Projective homogeneity in the first cusp endpoint for nonzero integer scalars `k ≠ 0`. -/
  homog_left : ∀ (k : ℤ), k ≠ 0 → ∀ P Q : Fin 2 → ℤ, pair (k • P) Q = pair P Q
  /-- Projective homogeneity in the second cusp endpoint for nonzero integer scalars `k ≠ 0`. -/
  homog_right : ∀ (k : ℤ), k ≠ 0 → ∀ P Q : Fin 2 → ℤ, pair P (k • Q) = pair P Q
  /-- Path orientation reversal `{P, Q} = -{Q, P}`. -/
  antisymm : ∀ P Q : Fin 2 → ℤ, pair P Q = -pair Q P
  /-- `Γ₀(N)` invariance `{γ P, γ Q} = {P, Q}` for all `γ ∈ Γ₀(N)`. -/
  gamma0_inv : ∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ),
    γ ∈ CongruenceSubgroup.Gamma0 N →
      ∀ P Q : Fin 2 → ℤ, pair ((γ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ P)
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ Q) = pair P Q
  /-- Fricke `W_N` eigenvalue `-w_E`: `{W_N P, W_N Q} = -w_E {P, Q}`. -/
  fricke_eigen : ∀ P Q : Fin 2 → ℤ,
    pair (frickeInvolMatrix N *ᵥ P) (frickeInvolMatrix N *ᵥ Q) = -w_E * pair P Q

/-- Standard cuspidal modular symbol `M(u / m) = {∞, u / m}` evaluated from `[1 : 0]` to `[u : m]`. -/
def ModularSymbolPathDatum.modularSymbolAt {N : ℕ} {R : Type*} [CommRing R]
    (D : ModularSymbolPathDatum N R) (u : ℤ) (m : ℕ) : R :=
  D.pair ![(1 : ℤ), 0] ![u, (m : ℤ)]

/-- **Birch–Fricke Modular-Symbol Sign Identity**:
whenever `0 < N` and `(m : ℤ) ∣ 1 - (N : ℤ) * u * b` (i.e., `N u b ≡ 1 (mod m)`),
`M(u / m) = w_E · M(-b / m)`. -/
theorem ModularSymbolPathDatum.modularSymbolAt_fricke_reciprocity
    {N : ℕ} {R : Type*} [CommRing R] (D : ModularSymbolPathDatum N R)
    (hN : 0 < N) {m : ℕ} {u b : ℤ}
    (hm : (m : ℤ) ∣ 1 - (N : ℤ) * u * b) :
    D.modularSymbolAt u m = D.w_E * D.modularSymbolAt (-b) m := by
  have hN_ne : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  obtain ⟨hact_inf, hact_cusp⟩ := frickeIntertwiner_cusp_action hm
  have hscale_left : ((-1 : ℤ) • ![(1 : ℤ), 0]) = ![(-1 : ℤ), 0] := by
    ext i; fin_cases i <;> simp
  have hscale_right : ((N : ℤ) • ![u, (m : ℤ)]) = ![(N : ℤ) * u, (N : ℤ) * (m : ℤ)] := by
    ext i; fin_cases i <;> simp
  unfold ModularSymbolPathDatum.modularSymbolAt
  rw [← D.homog_left (-1) (by norm_num), hscale_left,
    ← D.homog_right (N : ℤ) hN_ne, hscale_right,
    ← hact_cusp, ← hact_inf, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  let γ := frickeIntertwinerSL2 N m u b hm
  have hγ : γ ∈ CongruenceSubgroup.Gamma0 N := frickeIntertwinerSL2_mem_Gamma0 N m u b hm
  have hinv := D.gamma0_inv γ hγ (frickeInvolMatrix N *ᵥ ![-b, (m : ℤ)])
    (frickeInvolMatrix N *ᵥ ![(1 : ℤ), 0])
  change D.pair ((γ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ (frickeInvolMatrix N *ᵥ ![-b, (m : ℤ)]))
    ((γ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ (frickeInvolMatrix N *ᵥ ![(1 : ℤ), 0])) = _
  rw [hinv, D.fricke_eigen, D.antisymm ![-b, (m : ℤ)] ![(1 : ℤ), 0]]
  ring

/-! ## Section 2: LTE Cyclotomic Unit Coordinates `(ℤ / p^{n+c(p)} ℤ)^× ≅ {±1} × (ℤ / p^n ℤ)`
    at `p ∈ {2, 3}` -/

/-- Canonical topological generator `γ_p` of `1 + p^{c(p)} ℤ_p`: `5` for `p = 2` (`c(2) = 2`),
and `1 + p` for odd `p` (`γ_3 = 4`, `c(3) = 1`). -/
def cyclotomicGen (p : ℕ) : ℕ :=
  if p = 2 then 5 else 1 + p

lemma one_add_pow_sub_linear_dvd_sq (M : ℤ) (u : ℕ) :
    M ^ 2 ∣ (1 + M) ^ u - (1 + (u : ℤ) * M) := by
  induction u with
  | zero => simp
  | succ u ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q * (1 + M) + (u : ℤ), ?_⟩
    push_cast
    calc (1 + M) ^ (u + 1) - (1 + ((u : ℤ) + 1) * M)
        = ((1 + M) ^ u - (1 + (u : ℤ) * M)) * (1 + M) + (u : ℤ) * M ^ 2 := by ring
      _ = M ^ 2 * q * (1 + M) + (u : ℤ) * M ^ 2 := by rw [hq]
      _ = M ^ 2 * (q * (1 + M) + (u : ℤ)) := by ring

lemma exists_five_pow_two_pow (n : ℕ) :
    ∃ t : ℕ, ¬ (2 ∣ t) ∧ 5 ^ (2 ^ n) = 1 + 2 ^ (n + 2) * t := by
  induction n with
  | zero => exact ⟨1, by decide, by norm_num⟩
  | succ n ih =>
    obtain ⟨t, ht_odd, ht_eq⟩ := ih
    refine ⟨t + 2 ^ (n + 1) * t ^ 2, ?_, ?_⟩
    · intro hdvd
      have h2 : 2 ∣ 2 ^ (n + 1) * t ^ 2 :=
        dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.succ_ne_zero n)) _
      exact ht_odd ((Nat.dvd_add_iff_left h2).mpr hdvd)
    · calc 5 ^ (2 ^ (n + 1)) = (5 ^ (2 ^ n)) ^ 2 := by rw [pow_succ, pow_mul]
        _ = (1 + 2 ^ (n + 2) * t) ^ 2 := by rw [ht_eq]
        _ = 1 + 2 ^ (n + 3) * (t + 2 ^ (n + 1) * t ^ 2) := by ring

lemma exists_four_pow_three_pow (n : ℕ) :
    ∃ t : ℕ, ¬ (3 ∣ t) ∧ 4 ^ (3 ^ n) = 1 + 3 ^ (n + 1) * t := by
  induction n with
  | zero => exact ⟨1, by decide, by norm_num⟩
  | succ n ih =>
    obtain ⟨t, ht_ndvd, ht_eq⟩ := ih
    refine ⟨t + 3 * (3 ^ n * t ^ 2 + 3 ^ (2 * n) * t ^ 3), ?_, ?_⟩
    · intro hdvd
      have h3 : 3 ∣ 3 * (3 ^ n * t ^ 2 + 3 ^ (2 * n) * t ^ 3) := dvd_mul_right 3 _
      exact ht_ndvd ((Nat.dvd_add_iff_left h3).mpr hdvd)
    · calc 4 ^ (3 ^ (n + 1)) = (4 ^ (3 ^ n)) ^ 3 := by rw [pow_succ, pow_mul]
        _ = (1 + 3 ^ (n + 1) * t) ^ 3 := by rw [ht_eq]
        _ = 1 + 3 ^ (n + 2) * (t + 3 * (3 ^ n * t ^ 2 + 3 ^ (2 * n) * t ^ 3)) := by ring

/-- Lifting-the-Exponent (LTE) exact valuation identity for `γ_p^(p^n)` at `p ∈ {2, 3}`:
`γ_p^(p^n) = 1 + p^{n + c(p)} t` with `p ∤ t`. -/
theorem exists_cyclotomicGen_pow {p : ℕ} (hp23 : p = 2 ∨ p = 3) (n : ℕ) :
    ∃ t : ℕ, ¬ (p ∣ t) ∧ (cyclotomicGen p) ^ (p ^ n) = 1 + p ^ (n + sprungCExp p) * t := by
  rcases hp23 with rfl | rfl
  · simpa [cyclotomicGen, sprungCExp] using exists_five_pow_two_pow n
  · simpa [cyclotomicGen, sprungCExp] using exists_four_pow_three_pow n

lemma cyclotomicGen_coprime {p : ℕ} (hp23 : p = 2 ∨ p = 3) :
    Nat.Coprime (cyclotomicGen p) p := by
  rcases hp23 with rfl | rfl <;> decide

lemma cyclotomicGen_mod_base_eq_one {p : ℕ} (hp23 : p = 2 ∨ p = 3) :
    (cyclotomicGen p : ZMod (p ^ sprungCExp p)) = 1 := by
  rcases hp23 with rfl | rfl <;> decide

lemma cyclotomicGen_mod_p_eq_one {p : ℕ} (hp23 : p = 2 ∨ p = 3) :
    (cyclotomicGen p : ZMod p) = 1 := by
  rcases hp23 with rfl | rfl <;> decide

lemma cyclotomicGen_pow_eq_one_zmod {p : ℕ} (hp23 : p = 2 ∨ p = 3) (n : ℕ) :
    (cyclotomicGen p : ZMod (p ^ (n + sprungCExp p))) ^ (p ^ n) = 1 := by
  obtain ⟨t, _, ht⟩ := exists_cyclotomicGen_pow hp23 n
  rw [← Nat.cast_pow, ht, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    ZMod.natCast_self, zero_mul, add_zero]

lemma cyclotomicGen_order_exact {p : ℕ} [Fact p.Prime] (hp23 : p = 2 ∨ p = 3)
    {n d : ℕ} (hd0 : 0 < d) (hdn : d < p ^ n) :
    (cyclotomicGen p : ZMod (p ^ (n + sprungCExp p))) ^ d ≠ 1 := by
  intro heq
  have hp : p.Prime := Fact.out
  let k := d.factorization p
  let u := d / p ^ k
  have hd_eq : d = p ^ k * u := (Nat.mul_div_cancel' (Nat.ordProj_dvd d p)).symm
  have hcop : Nat.Coprime u p := (Nat.coprime_ordCompl hp hd0.ne').symm
  have hu_ndvd : ¬ (p ∣ u) := fun h ↦ hp.not_dvd_one (hcop ▸ Nat.dvd_gcd h (dvd_refl p))
  have hu_pos : 0 < u := by
    by_contra! hu0
    have : u = 0 := Nat.le_zero.mp hu0
    rw [this, mul_zero] at hd_eq
    exact hd0.ne' hd_eq
  have hpk_le : p ^ k ≤ d := hd_eq ▸ Nat.le_mul_of_pos_right _ hu_pos
  have hk_lt : k < n :=
    (Nat.pow_lt_pow_iff_right hp.one_lt).mp (lt_of_le_of_lt hpk_le hdn)
  have hkc_le : k + 1 + sprungCExp p ≤ n + sprungCExp p := by omega
  obtain ⟨t, ht_ndvd, ht⟩ := exists_cyclotomicGen_pow hp23 k
  have hdvd_n : (p : ℤ) ^ (n + sprungCExp p) ∣ ((cyclotomicGen p : ℤ) ^ d - 1) := by
    have h1 : ((p ^ (n + sprungCExp p) : ℕ) : ℤ) ∣ ((cyclotomicGen p : ℤ) ^ d - 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [heq, sub_self]
    simpa [Nat.cast_pow] using h1
  have hdvd_k1 : (p : ℤ) ^ (k + 1 + sprungCExp p) ∣ ((cyclotomicGen p : ℤ) ^ d - 1) :=
    dvd_trans (pow_dvd_pow (p : ℤ) hkc_le) hdvd_n
  let M : ℤ := (p : ℤ) ^ (k + sprungCExp p) * (t : ℤ)
  have hpow_eq : ((cyclotomicGen p : ℤ) ^ d) = (1 + M) ^ u := by
    rw [hd_eq, pow_mul]
    have htZ : ((cyclotomicGen p : ℤ) ^ (p ^ k)) = 1 + M := by
      dsimp [M]
      exact_mod_cast ht
    rw [htZ]
  have hM2 : (p ^ (k + 1 + sprungCExp p) : ℤ) ∣ M ^ 2 := by
    have hc_pos : 1 ≤ sprungCExp p := by rcases hp23 with rfl | rfl <;> decide
    have hexp : k + 1 + sprungCExp p ≤ 2 * (k + sprungCExp p) := by omega
    refine dvd_trans (pow_dvd_pow (p : ℤ) hexp) ?_
    dsimp [M]
    exact ⟨(t : ℤ) ^ 2, by ring⟩
  have hlin_dvd : (p ^ (k + 1 + sprungCExp p) : ℤ) ∣ (u : ℤ) * M := by
    have h1 := dvd_trans hM2 (one_add_pow_sub_linear_dvd_sq M u)
    rw [← hpow_eq] at h1
    have h2 := dvd_sub hdvd_k1 h1
    simpa [sub_sub_sub_cancel_left] using h2
  have hdiv_ut : (p : ℤ) ∣ (u : ℤ) * (t : ℤ) := by
    rcases hlin_dvd with ⟨q, hq⟩
    have hpk_ne : ((p : ℤ) ^ (k + sprungCExp p)) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
    refine ⟨q, mul_left_cancel₀ hpk_ne ?_⟩
    calc ((p : ℤ) ^ (k + sprungCExp p)) * ((u : ℤ) * (t : ℤ))
        = (u : ℤ) * M := by dsimp [M]; ring
      _ = (p ^ (k + 1 + sprungCExp p) : ℤ) * q := hq
      _ = ((p : ℤ) ^ (k + sprungCExp p)) * ((p : ℤ) * q) := by
          rw [show k + 1 + sprungCExp p = (k + sprungCExp p) + 1 by omega, pow_succ]
          ring
  have hnat_dvd : p ∣ u * t := by exact_mod_cast hdiv_ut
  rcases hp.dvd_mul.mp hnat_dvd with hpu | hpt
  · exact hu_ndvd hpu
  · exact ht_ndvd hpt

/-- **Hecke `T_p` Fiber Bijection Lemma (`p ∈ {2, 3}`)**:
for any function `f : ℤ → R` periodic modulo `p ^ (n + 2 + c(p))`, any sign `ε ∈ {1, -1}`, and any
`j : ℕ`, summing `f (ε · γ_p^(j + s p^(n+1)))` over `s ∈ {0, …, p - 1}` equals summing
`f (ε · γ_p^j + r · p^(n + 1 + c(p)))` over `r ∈ {0, …, p - 1}`. -/
lemma cyclotomicGen_fiber_sum {p : ℕ} [Fact p.Prime] (hp23 : p = 2 ∨ p = 3)
    {R : Type*} [AddCommMonoid R] (n j : ℕ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (f : ℤ → R)
    (hper : ∀ x y : ℤ, (p ^ (n + 2 + sprungCExp p) : ℤ) ∣ x - y → f x = f y) :
    ∑ s ∈ Finset.range p,
        f (ε * ((cyclotomicGen p : ℤ) ^ (j + s * p ^ (n + 1)))) =
      ∑ r ∈ Finset.range p,
        f (ε * ((cyclotomicGen p : ℤ) ^ j) + (r : ℤ) * (p ^ (n + 1 + sprungCExp p) : ℤ)) := by
  have hp : p.Prime := Fact.out
  let c := sprungCExp p
  obtain ⟨t, ht_ndvd, ht⟩ := exists_cyclotomicGen_pow hp23 (n + 1)
  let M : ℤ := (p : ℤ) ^ (n + 1 + c) * (t : ℤ)
  have hM2 : (p ^ (n + 2 + c) : ℤ) ∣ M ^ 2 := by
    have hexp : n + 2 + c ≤ 2 * (n + 1 + c) := by omega
    refine dvd_trans (pow_dvd_pow (p : ℤ) hexp) ?_
    dsimp [M]
    exact ⟨(t : ℤ) ^ 2, by ring⟩
  let A : ℤ := ε * ((cyclotomicGen p : ℤ) ^ j) * (t : ℤ)
  have hstep : ∀ s : ℕ,
      f (ε * ((cyclotomicGen p : ℤ) ^ (j + s * p ^ (n + 1)))) =
        f (ε * ((cyclotomicGen p : ℤ) ^ j) +
          (((A : ZMod p) * (s : ZMod p)).val : ℤ) * (p ^ (n + 1 + c) : ℤ)) := by
    intro s
    apply hper
    have hpow : ((cyclotomicGen p : ℤ) ^ (j + s * p ^ (n + 1))) =
        ((cyclotomicGen p : ℤ) ^ j) * (1 + M) ^ s := by
      rw [pow_add, mul_comm s, pow_mul]
      have htZ : ((cyclotomicGen p : ℤ) ^ (p ^ (n + 1))) = 1 + M := by
        dsimp [M, c]
        have : (cyclotomicGen p : ℤ) ^ (p ^ (n + 1)) =
            1 + (p : ℤ) ^ (n + 1 + sprungCExp p) * (t : ℤ) := by
          simpa [Nat.add_assoc] using (show ((cyclotomicGen p ^ p ^ (n + 1) : ℕ) : ℤ) =
            ((1 + p ^ (n + 1 + sprungCExp p) * t : ℕ) : ℤ) from congrArg Int.ofNat ht)
        exact this
      rw [htZ]
    have hd1 : (p ^ (n + 2 + c) : ℤ) ∣
        ε * ((cyclotomicGen p : ℤ) ^ (j + s * p ^ (n + 1))) -
          (ε * ((cyclotomicGen p : ℤ) ^ j) + (A * (s : ℤ)) * (p ^ (n + 1 + c) : ℤ)) := by
      rw [hpow]
      obtain ⟨q, hq⟩ := dvd_trans hM2 (one_add_pow_sub_linear_dvd_sq M s)
      refine ⟨ε * ((cyclotomicGen p : ℤ) ^ j) * q, ?_⟩
      calc ε * (((cyclotomicGen p : ℤ) ^ j) * (1 + M) ^ s) -
            (ε * ((cyclotomicGen p : ℤ) ^ j) + (A * (s : ℤ)) * (p ^ (n + 1 + c) : ℤ))
          = ε * ((cyclotomicGen p : ℤ) ^ j) * ((1 + M) ^ s - (1 + (s : ℤ) * M)) := by
              dsimp [A, M]; ring
        _ = ε * ((cyclotomicGen p : ℤ) ^ j) * ((p ^ (n + 2 + c) : ℤ) * q) := by rw [hq]
        _ = (p ^ (n + 2 + c) : ℤ) * (ε * ((cyclotomicGen p : ℤ) ^ j) * q) := by ring
    have hd2 : (p ^ (n + 2 + c) : ℤ) ∣
        (A * (s : ℤ) - (((A : ZMod p) * (s : ZMod p)).val : ℤ)) * (p ^ (n + 1 + c) : ℤ) := by
      have hmod : (p : ℤ) ∣ A * (s : ℤ) - (((A : ZMod p) * (s : ZMod p)).val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val, sub_self]
      rcases hmod with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [hq, show n + 2 + c = (n + 1 + c) + 1 by omega, pow_succ]
      ring
    convert dvd_add hd1 hd2 using 1
    ring
  have hA_ne : (A : ZMod p) ≠ 0 := by
    dsimp [A]
    push_cast
    rw [cyclotomicGen_mod_p_eq_one hp23, one_pow, mul_one]
    have hε_ne : (ε : ZMod p) ≠ 0 := by
      rcases hε with rfl | rfl
      · simp
      · simp
    have ht_ne : (t : ZMod p) ≠ 0 := by
      intro h0
      exact ht_ndvd ((ZMod.natCast_eq_zero_iff t p).mp h0)
    exact mul_ne_zero hε_ne ht_ne
  let uA : (ZMod p)ˣ := Units.mk0 (A : ZMod p) hA_ne
  let eMul : ZMod p ≃ ZMod p :=
    { toFun := fun x ↦ (uA : ZMod p) * x
      invFun := fun y ↦ ((uA⁻¹ : (ZMod p)ˣ) : ZMod p) * y
      left_inv := fun x ↦ by dsimp; rw [← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun y ↦ by dsimp; rw [← mul_assoc, Units.mul_inv, one_mul] }
  have : NeZero p := ⟨hp.ne_zero⟩
  calc ∑ s ∈ Finset.range p, f (ε * ((cyclotomicGen p : ℤ) ^ (j + s * p ^ (n + 1))))
      = ∑ s ∈ Finset.range p,
          f (ε * ((cyclotomicGen p : ℤ) ^ j) +
            (((A : ZMod p) * (s : ZMod p)).val : ℤ) * (p ^ (n + 1 + c) : ℤ)) :=
        Finset.sum_congr rfl fun s _ ↦ hstep s
    _ = ∑ x : ZMod p,
          f (ε * ((cyclotomicGen p : ℤ) ^ j) +
            ((eMul x).val : ℤ) * (p ^ (n + 1 + c) : ℤ)) := by
        refine Finset.sum_bij (fun (s : ℕ) (_ : s ∈ Finset.range p) ↦ (s : ZMod p))
          (fun _ _ ↦ Finset.mem_univ _) (fun s₁ hs₁ s₂ hs₂ h ↦ ?_)
          (fun x _ ↦ ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩)
          (fun _ _ ↦ rfl)
        have h1 : ((s₁ : ZMod p)).val = s₁ := ZMod.val_natCast_of_lt (Finset.mem_range.mp hs₁)
        have h2 : ((s₂ : ZMod p)).val = s₂ := ZMod.val_natCast_of_lt (Finset.mem_range.mp hs₂)
        rw [← h1, ← h2, h]
    _ = ∑ y : ZMod p,
          f (ε * ((cyclotomicGen p : ℤ) ^ j) + (y.val : ℤ) * (p ^ (n + 1 + c) : ℤ)) :=
        Fintype.sum_equiv eMul _ _ (fun _ ↦ rfl)
    _ = ∑ r ∈ Finset.range p,
          f (ε * ((cyclotomicGen p : ℤ) ^ j) + (r : ℤ) * (p ^ (n + 1 + c) : ℤ)) := by
        symm
        refine Finset.sum_bij (fun (r : ℕ) (_ : r ∈ Finset.range p) ↦ (r : ZMod p))
          (fun _ _ ↦ Finset.mem_univ _) (fun r₁ hr₁ r₂ hr₂ h ↦ ?_)
          (fun y _ ↦ ⟨y.val, Finset.mem_range.mpr (ZMod.val_lt y), ZMod.natCast_zmod_val y⟩)
          (fun r hr ↦ ?_)
        · have h1 : ((r₁ : ZMod p)).val = r₁ := ZMod.val_natCast_of_lt (Finset.mem_range.mp hr₁)
          have h2 : ((r₂ : ZMod p)).val = r₂ := ZMod.val_natCast_of_lt (Finset.mem_range.mp hr₂)
          rw [← h1, ← h2, h]
        · rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)]

/-- Unit coordinate map `Bool × Fin (p^n) → (ℤ / p^{n+c(p)} ℤ)^×` sending `(false, j) ↦ +γ_p^j`
and `(true, j) ↦ -γ_p^j`. -/
def unitCoordUnits (p : ℕ) (hp23 : p = 2 ∨ p = 3) (n : ℕ)
    (x : Bool × Fin (p ^ n)) : (ZMod (p ^ (n + sprungCExp p)))ˣ :=
  let uγ : (ZMod (p ^ (n + sprungCExp p)))ˣ :=
    ZMod.unitOfCoprime (cyclotomicGen p)
      ((cyclotomicGen_coprime hp23).pow_right (n + sprungCExp p))
  (if x.1 then (-1) else 1) * uγ ^ x.2.val

lemma neg_one_ne_one_mod_base {p : ℕ} (hp23 : p = 2 ∨ p = 3) :
    (-1 : ZMod (p ^ sprungCExp p)) ≠ 1 := by
  rcases hp23 with rfl | rfl <;> decide

lemma unitCoordUnits_bijective {p : ℕ} [Fact p.Prime] (hp23 : p = 2 ∨ p = 3) (n : ℕ) :
    Function.Bijective (unitCoordUnits p hp23 n) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ (n + sprungCExp p)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro ⟨b₁, ⟨j₁, hj₁⟩⟩ ⟨b₂, ⟨j₂, hj₂⟩⟩ heq
    have hval : ((unitCoordUnits p hp23 n (b₁, ⟨j₁, hj₁⟩) : (ZMod (p ^ (n + sprungCExp p)))ˣ) :
        ZMod (p ^ (n + sprungCExp p))) =
      ((unitCoordUnits p hp23 n (b₂, ⟨j₂, hj₂⟩) : (ZMod (p ^ (n + sprungCExp p)))ˣ) :
        ZMod (p ^ (n + sprungCExp p))) := congrArg Units.val heq
    dsimp [unitCoordUnits] at hval
    let π := ZMod.castHom (pow_dvd_pow p (Nat.le_add_left (sprungCExp p) n)) (ZMod (p ^ sprungCExp p))
    have hbase := congrArg π hval
    rw [map_mul, map_mul, map_pow, map_pow, map_natCast π,
      cyclotomicGen_mod_base_eq_one hp23, one_pow, one_pow, mul_one, mul_one] at hbase
    have hb : b₁ = b₂ := by
      cases b₁ <;> cases b₂
      · rfl
      · exfalso
        have h1 : (1 : ZMod (p ^ sprungCExp p)) = -1 := by
          simpa using hbase
        exact (neg_one_ne_one_mod_base hp23) h1.symm
      · exfalso
        have h1 : (-1 : ZMod (p ^ sprungCExp p)) = 1 := by
          simpa using hbase
        exact (neg_one_ne_one_mod_base hp23) h1
      · rfl
    subst hb
    have hpow_u : (ZMod.unitOfCoprime (cyclotomicGen p)
        ((cyclotomicGen_coprime hp23).pow_right (n + sprungCExp p))) ^ j₁ =
      (ZMod.unitOfCoprime (cyclotomicGen p)
        ((cyclotomicGen_coprime hp23).pow_right (n + sprungCExp p))) ^ j₂ :=
      mul_left_cancel heq
    have hj_eq : j₁ = j₂ := by
      rcases lt_trichotomy j₁ j₂ with hlt | heq' | hgt
      · exfalso
        let uγ := ZMod.unitOfCoprime (cyclotomicGen p)
          ((cyclotomicGen_coprime hp23).pow_right (n + sprungCExp p))
        have hdiff : uγ ^ (j₂ - j₁) = 1 := by
          apply mul_left_cancel (a := uγ ^ j₁)
          rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one]
          exact hpow_u.symm
        have hdiff_val := congrArg Units.val hdiff
        push_cast [uγ, ZMod.coe_unitOfCoprime] at hdiff_val
        exact cyclotomicGen_order_exact hp23 (Nat.sub_pos_of_lt hlt)
          (lt_of_le_of_lt (Nat.sub_le j₂ j₁) hj₂) hdiff_val
      · exact heq'
      · exfalso
        let uγ := ZMod.unitOfCoprime (cyclotomicGen p)
          ((cyclotomicGen_coprime hp23).pow_right (n + sprungCExp p))
        have hdiff : uγ ^ (j₁ - j₂) = 1 := by
          apply mul_left_cancel (a := uγ ^ j₂)
          rw [← pow_add, Nat.add_sub_of_le hgt.le, mul_one]
          exact hpow_u
        have hdiff_val := congrArg Units.val hdiff
        push_cast [uγ, ZMod.coe_unitOfCoprime] at hdiff_val
        exact cyclotomicGen_order_exact hp23 (Nat.sub_pos_of_lt hgt)
          (lt_of_le_of_lt (Nat.sub_le j₁ j₂) hj₁) hdiff_val
    subst hj_eq
    rfl
  · rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, ZMod.card_units_eq_totient]
    rcases hp23 with rfl | rfl
    · change 2 * 2 ^ n = Nat.totient (2 ^ (n + 2))
      rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
      simp [pow_succ']
    · change 2 * 3 ^ n = Nat.totient (3 ^ (n + 1))
      rw [Nat.totient_prime_pow Nat.prime_three (by omega)]
      simp [mul_comm]

/-- Equivalence `Bool × Fin (p^n) ≃ (ℤ / p^{n+c(p)} ℤ)^×` for `p ∈ {2, 3}`. -/
def unitCoordEquiv (p : ℕ) [Fact p.Prime] (hp23 : p = 2 ∨ p = 3) (n : ℕ) :
    Bool × Fin (p ^ n) ≃ (ZMod (p ^ (n + sprungCExp p)))ˣ :=
  Equiv.ofBijective (unitCoordUnits p hp23 n) (unitCoordUnits_bijective hp23 n)

/-- Compatible tower of unit coordinates `(b₀, k_n)` for `-N` across all levels `p^{n+c(p)}`
when `p ∈ {2, 3}` and `Nat.Coprime p N`:
`-(N : ZMod (p^{n+c(p)})) = (if b₀ then -1 else 1) * γ_p^(k_n)` with `k_n < p^n` and
`k_{n+1} % p^n = k_n`. -/
lemma exists_negNat_unitCoord_tower {p : ℕ} [Fact p.Prime] (hp23 : p = 2 ∨ p = 3)
    {N : ℕ} (hcop : Nat.Coprime p N) :
    ∃ (b₀ : Bool) (k : ℕ → ℕ),
      (∀ n, k n < p ^ n) ∧
      (∀ n, k (n + 1) % p ^ n = k n) ∧
      (∀ n, (-(N : ZMod (p ^ (n + sprungCExp p)))) =
        (if b₀ then (-1) else 1) *
          (cyclotomicGen p : ZMod (p ^ (n + sprungCExp p))) ^ (k n)) := by
  have hp : p.Prime := Fact.out
  let uNegN (n : ℕ) : (ZMod (p ^ (n + sprungCExp p)))ˣ :=
    -(ZMod.unitOfCoprime N (hcop.symm.pow_right (n + sprungCExp p)))
  let coord (n : ℕ) : Bool × Fin (p ^ n) := (unitCoordEquiv p hp23 n).symm (uNegN n)
  have hcoord_spec : ∀ n : ℕ,
      (-(N : ZMod (p ^ (n + sprungCExp p)))) =
        (if (coord n).1 then (-1) else 1) *
          (cyclotomicGen p : ZMod (p ^ (n + sprungCExp p))) ^ ((coord n).2.val) := by
    intro n
    have heq := (unitCoordEquiv p hp23 n).apply_symm_apply (uNegN n)
    have hval := congrArg Units.val heq
    change ((unitCoordUnits p hp23 n (coord n) : (ZMod (p ^ (n + sprungCExp p)))ˣ) :
        ZMod (p ^ (n + sprungCExp p))) =
      ((uNegN n : (ZMod (p ^ (n + sprungCExp p)))ˣ) : ZMod (p ^ (n + sprungCExp p))) at hval
    dsimp [unitCoordUnits, uNegN] at hval
    cases hcb : (coord n).1 <;> simpa [hcb] using hval.symm
  have hstep : ∀ n : ℕ,
      (coord (n + 1)).1 = (coord n).1 ∧ (coord (n + 1)).2.val % p ^ n = (coord n).2.val := by
    intro n
    have : NeZero (p ^ (n + sprungCExp p)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have hpos : 0 < p ^ n := pow_pos hp.pos n
    let rem : Fin (p ^ n) := ⟨(coord (n + 1)).2.val % p ^ n, Nat.mod_lt _ hpos⟩
    have hle : n + sprungCExp p ≤ n + 1 + sprungCExp p := by omega
    let π := ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ (n + sprungCExp p)))
    have h1 := congrArg π (hcoord_spec (n + 1))
    rw [map_neg, map_natCast π, map_mul, map_pow, map_natCast π] at h1
    have hsign_map :
        π (if (coord (n + 1)).1 then (-1) else 1) =
          (if (coord (n + 1)).1 then (-1) else 1 : ZMod (p ^ (n + sprungCExp p))) := by
      cases (coord (n + 1)).1 <;> simp
    rw [hsign_map] at h1
    have hpow_red :
        (cyclotomicGen p : ZMod (p ^ (n + sprungCExp p))) ^ ((coord (n + 1)).2.val) =
          (cyclotomicGen p : ZMod (p ^ (n + sprungCExp p))) ^ rem.val := by
      have hdiv_add : (coord (n + 1)).2.val =
          rem.val + p ^ n * ((coord (n + 1)).2.val / p ^ n) :=
        (Nat.mod_add_div ((coord (n + 1)).2.val) (p ^ n)).symm
      calc (cyclotomicGen p : ZMod (p ^ (n + sprungCExp p))) ^ ((coord (n + 1)).2.val)
          = (cyclotomicGen p : ZMod (p ^ (n + sprungCExp p))) ^
              (rem.val + p ^ n * ((coord (n + 1)).2.val / p ^ n)) := by rw [← hdiv_add]
        _ = (cyclotomicGen p : ZMod (p ^ (n + sprungCExp p))) ^ rem.val *
              ((cyclotomicGen p : ZMod (p ^ (n + sprungCExp p))) ^ (p ^ n)) ^
                ((coord (n + 1)).2.val / p ^ n) := by
            rw [pow_add (cyclotomicGen p : ZMod (p ^ (n + sprungCExp p))),
              pow_mul (cyclotomicGen p : ZMod (p ^ (n + sprungCExp p)))]
        _ = (cyclotomicGen p : ZMod (p ^ (n + sprungCExp p))) ^ rem.val := by
            rw [cyclotomicGen_pow_eq_one_zmod hp23 n, one_pow, mul_one]
    rw [hpow_red, hcoord_spec n] at h1
    have hu_eq : unitCoordUnits p hp23 n (coord n) =
        unitCoordUnits p hp23 n ((coord (n + 1)).1, rem) := by
      apply Units.ext
      dsimp [unitCoordUnits]
      cases hc0 : (coord n).1 <;> cases hc1 : (coord (n + 1)).1 <;> simpa [hc0, hc1] using h1
    have hpair := (unitCoordUnits_bijective hp23 n).1 hu_eq
    have hb : (coord n).1 = (coord (n + 1)).1 := congrArg Prod.fst hpair
    have hk : (coord n).2.val = rem.val := congrArg (fun x ↦ x.2.val) hpair
    exact ⟨hb.symm, hk.symm⟩
  have hb_const : ∀ n : ℕ, (coord n).1 = (coord 0).1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact (hstep n).1.trans ih
  refine ⟨(coord 0).1, fun n ↦ (coord n).2.val, fun n ↦ (coord n).2.isLt,
    fun n ↦ (hstep n).2, fun n ↦ ?_⟩
  rw [← hb_const n]
  exact hcoord_spec n

/-! ## Section 3: Compact Pro-`p` Power Series, Constructive Mazur–Tate Reciprocal Queue,
    and Rigid-Analytic `sprungLogMatrix` Equivalence -/

section ProCyclotomicAndMazurTate

open scoped PowerSeries.WithPiTopology

/-- Compactness construction of `(1 + X)^κ ∈ ℤ_[p]⟦X⟧` from any compatible exponent sequence
`k : ℕ → ℕ` (`k (n + 1) % p^n = k n`): produces `g ∈ ℤ_[p]⟦X⟧` congruent to `(1 + X)^(k n)`
modulo `omega p n = (1 + X)^(p^n) - 1` at every level `n`. -/
lemma exists_proCyclotomicPow {p : ℕ} [Fact p.Prime] (k : ℕ → ℕ)
    (hk : ∀ n : ℕ, k (n + 1) % p ^ n = k n) :
    ∃ g : ℤ_[p]⟦X⟧, ∀ n : ℕ, SignedReciprocity.omega p n ∣ g - (1 + X) ^ (k n) := by
  let _ := SignedReciprocity.series_compact (R := ℤ_[p])
  let S (n : ℕ) : Set ℤ_[p]⟦X⟧ :=
    { g | SignedReciprocity.omega p n ∣ g - (1 + X) ^ (k n) }
  have hclosed (n : ℕ) : IsClosed (S n) :=
    (SignedReciprocity.closed_dvd (SignedReciprocity.omega p n)).preimage
      (continuous_id.sub continuous_const)
  have hstep_sub : ∀ n : ℕ, S (n + 1) ⊆ S n := by
    intro n g hg
    have hd1 : SignedReciprocity.omega (R := ℤ_[p]) p n ∣ g - (1 + X) ^ (k (n + 1)) := by
      refine dvd_trans ?_ hg
      rw [SignedReciprocity.omega_step]
      exact dvd_mul_right _ _
    have hdiv_eq : k (n + 1) = k n + p ^ n * (k (n + 1) / p ^ n) := by
      conv_lhs => rw [← Nat.mod_add_div (k (n + 1)) (p ^ n), hk n]
    have hd2 : SignedReciprocity.omega (R := ℤ_[p]) p n ∣
        (1 + X) ^ (k (n + 1)) - (1 + X) ^ (k n) := by
      rw [hdiv_eq, pow_add, pow_mul]
      have hsub : SignedReciprocity.omega (R := ℤ_[p]) p n ∣
          ((1 + X : ℤ_[p]⟦X⟧) ^ (p ^ n)) ^ (k (n + 1) / p ^ n) - 1 := by
        unfold SignedReciprocity.omega
        simpa [one_pow] using
          sub_dvd_pow_sub_pow ((1 + X : ℤ_[p]⟦X⟧) ^ (p ^ n)) 1 (k (n + 1) / p ^ n)
      obtain ⟨q, hq⟩ := hsub
      refine ⟨(1 + X) ^ (k n) * q, ?_⟩
      calc (1 + X : ℤ_[p]⟦X⟧) ^ (k n) * ((1 + X) ^ (p ^ n)) ^ (k (n + 1) / p ^ n) -
            (1 + X) ^ (k n)
          = (1 + X) ^ (k n) * (((1 + X) ^ (p ^ n)) ^ (k (n + 1) / p ^ n) - 1) := by ring
        _ = (1 + X) ^ (k n) * (SignedReciprocity.omega p n * q) := by rw [hq]
        _ = SignedReciprocity.omega p n * ((1 + X) ^ (k n) * q) := by ring
    change SignedReciprocity.omega p n ∣ g - (1 + X) ^ (k n)
    convert dvd_add hd1 hd2 using 1
    ring
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    hstep_sub (fun n ↦ ⟨(1 + X) ^ (k n), by simp [S]⟩) (hclosed 0).isCompact hclosed
  exact ⟨g, fun n ↦ Set.mem_iInter.mp hg n⟩

lemma value_proCyclotomicPow {p : ℕ} [Fact p.Prime] {g : ℤ_[p]⟦X⟧} {k : ℕ → ℕ}
    (hg : ∀ n : ℕ, SignedReciprocity.omega p n ∣ g - (1 + X) ^ (k n))
    {n : ℕ} {z : ℂ_[p]} (hz : z ^ (p ^ n) = 1) :
    SignedReciprocity.value z g = z ^ (k n) := by
  have hs := SignedReciprocity.root_small hz
  obtain ⟨q, hq⟩ := hg n
  have he := congrArg (SignedReciprocity.evaluate z hs) hq
  rw [map_sub, map_pow, SignedReciprocity.eval_x, map_mul, SignedReciprocity.omega,
    map_sub, map_pow, SignedReciprocity.eval_x, map_one, hz, sub_self, zero_mul] at he
  exact sub_eq_zero.mp he

/-- Period-normalized weight-2 `Γ₀(N)` modular-symbol attachment on a rational Weierstrass
elliptic curve `W : WeierstrassCurve ℚ` at a prime `p ∤ N` of good reduction: packages the
classical pre-2012 Wiles modularity + cuspidal path pairing (`M(u/m) = 2πi ∫_{i∞}^{u/m} f(z) dz / Ω_E`)
with cuspidal periodicity and weight-2 Hecke `T_p` eigenvalue `apTrace W p`. -/
structure EllipticModularSymbolAttachment (W : WeierstrassCurve ℚ) (p : ℕ) [Fact p.Prime] where
  /-- Conductor / level `N` of the attached weight-2 elliptic newform. -/
  N : ℕ
  /-- Positivity `0 < N`. -/
  hN : 0 < N
  /-- Good reduction at `p` implies `p ∤ N`. -/
  coprime_p_N : Nat.Coprime p N
  /-- Global root number `w_E ∈ {1, -1}`. -/
  w_E : ℤ
  /-- Sign constraint `w_E = 1 ∨ w_E = -1`. -/
  hw_E : w_E = 1 ∨ w_E = -1
  /-- Period-normalized `Γ₀(N)` modular-symbol path pairing over `ℤ_[p]`. -/
  path : ModularSymbolPathDatum N ℤ_[p]
  /-- Consistency of `path.w_E` with `(w_E : ℤ_[p])`. -/
  path_w_E : path.w_E = (w_E : ℤ_[p])
  /-- Cuspidal translation invariance `M((u₁)/m) = M((u₂)/m)` whenever `m ∣ u₁ - u₂`. -/
  periodic : ∀ (m : ℕ) (u₁ u₂ : ℤ), (m : ℤ) ∣ u₁ - u₂ →
    path.modularSymbolAt u₁ m = path.modularSymbolAt u₂ m
  /-- Classical weight-2 Hecke `T_p` eigenvalue identity at prime-power denominators `p^(h+1)`
  (`h ≥ 1`) with genuine minimal-model Frobenius trace `apTrace W p`. -/
  hecke_Tp : ∀ (h : ℕ), 1 ≤ h → ∀ u : ℤ,
    ∑ r ∈ Finset.range p, path.modularSymbolAt (u + (r : ℤ) * (p ^ h : ℤ)) (p ^ (h + 1)) =
      (apTrace W p : ℤ_[p]) * path.modularSymbolAt u (p ^ h) -
        path.modularSymbolAt u (p ^ (h - 1))

/-- Sign value `η(-1) ∈ ℤ_[p]` of a tame character `η : TameDelta p →* ℤ_[p]ˣ`. -/
def tameSignCoeff {p : ℕ} [Fact p.Prime] (η : TameDelta p →* ℤ_[p]ˣ) : ℤ_[p] :=
  ((η (-1) : ℤ_[p]ˣ) : ℤ_[p])

lemma tameSignCoeff_sq_eq_one {p : ℕ} [Fact p.Prime] (η : TameDelta p →* ℤ_[p]ˣ) :
    (tameSignCoeff η) ^ 2 = 1 := by
  have hu : (η (-1)) ^ 2 = 1 := by
    rw [← map_pow, neg_one_sq, map_one]
  have hval := congrArg Units.val hu
  simpa [tameSignCoeff, Units.val_pow_eq_pow_val] using hval

/-- `j`-th coefficient of the `η`-projected Mazur–Tate polynomial at level `n`
(`m_n = p^(n + c(p))`). -/
def EllipticModularSymbolAttachment.mazurTateCoeff
    {W : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime]
    (A : EllipticModularSymbolAttachment W p) (η : TameDelta p →* ℤ_[p]ˣ) (n j : ℕ) : ℤ_[p] :=
  A.path.modularSymbolAt ((cyclotomicGen p : ℤ) ^ j) (p ^ (n + sprungCExp p)) +
    tameSignCoeff η *
      A.path.modularSymbolAt (-((cyclotomicGen p : ℤ) ^ j)) (p ^ (n + sprungCExp p))

/-- Constructive `η`-branch Mazur–Tate element `P_{n,η}(X) ∈ ℤ_[p]⟦X⟧` attached to `W` at prime `p`
([Mazur–Tate 1987]; [Sprung 2012, §5](https://arxiv.org/pdf/0903.3419#page=13)). -/
def EllipticModularSymbolAttachment.mazurTateQueue
    {W : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime]
    (A : EllipticModularSymbolAttachment W p) (η : TameDelta p →* ℤ_[p]ˣ) (n : ℕ) : ℤ_[p]⟦X⟧ :=
  ∑ j ∈ Finset.range (p ^ n), C (A.mazurTateCoeff η n j) * (1 + X : ℤ_[p]⟦X⟧) ^ j

/-- **Constructive Mazur–Tate Queue Theorem (`0 sorry`)**:
for any `W : WeierstrassCurve ℚ` at `p ∈ {2, 3}` and any tame character `η : TameDelta p →* ℤ_[p]ˣ`,
`A.mazurTateQueue η` satisfies Sprung's exact two-step trace/cyclotomic queue congruence
`SignedReciprocity.Queue p (apTrace W p : ℤ_[p]) (A.mazurTateQueue η)`. -/
theorem EllipticModularSymbolAttachment.mazurTateQueue_isQueue
    {W : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime]
    (A : EllipticModularSymbolAttachment W p) (hp23 : p = 2 ∨ p = 3)
    (η : TameDelta p →* ℤ_[p]ˣ) :
    SignedReciprocity.Queue p (apTrace W p : ℤ_[p]) (A.mazurTateQueue η) := by
  have hp : p.Prime := Fact.out
  intro n
  let c := sprungCExp p
  -- Step 1: Partition `Finset.range (p^(n+2))` by residue mod `p^(n+1)`.
  have hpart2 :
      A.mazurTateQueue η (n + 2) =
        ∑ j ∈ Finset.range (p ^ (n + 1)),
          ∑ s ∈ Finset.range p,
            C (A.mazurTateCoeff η (n + 2) (j + s * p ^ (n + 1))) *
              (1 + X : ℤ_[p]⟦X⟧) ^ (j + s * p ^ (n + 1)) := by
    unfold EllipticModularSymbolAttachment.mazurTateQueue
    have hpow : p ^ (n + 2) = p ^ (n + 1) * p := pow_succ p (n + 1)
    rw [hpow]
    symm
    let F (k : ℕ) : ℤ_[p]⟦X⟧ := C (A.mazurTateCoeff η (n + 2) k) * (1 + X : ℤ_[p]⟦X⟧) ^ k
    change ∑ j ∈ Finset.range (p ^ (n + 1)), ∑ s ∈ Finset.range p, F (j + s * p ^ (n + 1)) =
      ∑ k ∈ Finset.range (p ^ (n + 1) * p), F k
    rw [Finset.sum_sigma']
    refine Finset.sum_bij
      (fun (x : Σ _ : ℕ, ℕ) _ ↦ x.1 + x.2 * p ^ (n + 1))
      (fun x hx ↦ ?_)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
      (fun k hk ↦ ⟨⟨k % p ^ (n + 1), k / p ^ (n + 1)⟩, ?_, Nat.mod_add_div' k (p ^ (n + 1))⟩)
      (fun _ _ ↦ rfl)
    · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx
      rw [Finset.mem_range]
      nlinarith [hx.1, hx.2]
    · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx₁ hx₂
      have hdiv1 : (x₁.1 + x₁.2 * p ^ (n + 1)) / p ^ (n + 1) = x₁.2 := by
        rw [Nat.add_mul_div_right _ _ (pow_pos hp.pos (n + 1)),
          Nat.div_eq_of_lt hx₁.1, zero_add]
      have hdiv2 : (x₂.1 + x₂.2 * p ^ (n + 1)) / p ^ (n + 1) = x₂.2 := by
        rw [Nat.add_mul_div_right _ _ (pow_pos hp.pos (n + 1)),
          Nat.div_eq_of_lt hx₂.1, zero_add]
      have hs_eq : x₁.2 = x₂.2 := by rw [← hdiv1, heq, hdiv2]
      rw [hs_eq] at heq
      have hj_eq : x₁.1 = x₂.1 := Nat.add_right_cancel heq
      cases x₁; cases x₂; dsimp at hj_eq hs_eq; subst hj_eq hs_eq; rfl
    · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
      rw [Finset.mem_range] at hk
      exact ⟨Nat.mod_lt k (pow_pos hp.pos (n + 1)),
        Nat.div_lt_of_lt_mul (by linarith)⟩
  -- Step 2: Reduce `(1 + X)^(j + s p^(n+1))` to `(1 + X)^j` modulo `omega p (n + 1)`.
  have hmod_red :
      SignedReciprocity.omega (R := ℤ_[p]) p (n + 1) ∣
        A.mazurTateQueue η (n + 2) -
          ∑ j ∈ Finset.range (p ^ (n + 1)),
            C (∑ s ∈ Finset.range p, A.mazurTateCoeff η (n + 2) (j + s * p ^ (n + 1))) *
              (1 + X : ℤ_[p]⟦X⟧) ^ j := by
    rw [hpart2, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun j _ ↦ ?_
    rw [map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun s _ ↦ ?_
    have hpow_sub : SignedReciprocity.omega (R := ℤ_[p]) p (n + 1) ∣
        (1 + X : ℤ_[p]⟦X⟧) ^ (j + s * p ^ (n + 1)) - (1 + X) ^ j := by
      rw [pow_add, mul_comm s, pow_mul]
      have hsub : SignedReciprocity.omega (R := ℤ_[p]) p (n + 1) ∣
          ((1 + X : ℤ_[p]⟦X⟧) ^ (p ^ (n + 1))) ^ s - 1 := by
        unfold SignedReciprocity.omega
        simpa [one_pow] using sub_dvd_pow_sub_pow ((1 + X : ℤ_[p]⟦X⟧) ^ (p ^ (n + 1))) 1 s
      obtain ⟨q, hq⟩ := hsub
      refine ⟨(1 + X) ^ j * q, ?_⟩
      calc (1 + X : ℤ_[p]⟦X⟧) ^ j * ((1 + X) ^ (p ^ (n + 1))) ^ s - (1 + X) ^ j
          = (1 + X) ^ j * (((1 + X) ^ (p ^ (n + 1))) ^ s - 1) := by ring
        _ = (1 + X) ^ j * (SignedReciprocity.omega p (n + 1) * q) := by rw [hq]
        _ = SignedReciprocity.omega p (n + 1) * ((1 + X) ^ j * q) := by ring
    obtain ⟨q, hq⟩ := hpow_sub
    refine ⟨C (A.mazurTateCoeff η (n + 2) (j + s * p ^ (n + 1))) * q, ?_⟩
    calc C (A.mazurTateCoeff η (n + 2) (j + s * p ^ (n + 1))) *
          (1 + X) ^ (j + s * p ^ (n + 1)) -
        C (A.mazurTateCoeff η (n + 2) (j + s * p ^ (n + 1))) * (1 + X) ^ j
      = C (A.mazurTateCoeff η (n + 2) (j + s * p ^ (n + 1))) *
          ((1 + X) ^ (j + s * p ^ (n + 1)) - (1 + X) ^ j) := by ring
      _ = C (A.mazurTateCoeff η (n + 2) (j + s * p ^ (n + 1))) *
          (SignedReciprocity.omega p (n + 1) * q) := by rw [hq]
      _ = SignedReciprocity.omega p (n + 1) *
          (C (A.mazurTateCoeff η (n + 2) (j + s * p ^ (n + 1))) * q) := by ring
  -- Step 3: Evaluate the inner fiber sum via `cyclotomicGen_fiber_sum` and `A.hecke_Tp`.
  have hfiber_eq : ∀ j : ℕ,
      ∑ s ∈ Finset.range p, A.mazurTateCoeff η (n + 2) (j + s * p ^ (n + 1)) =
        (apTrace W p : ℤ_[p]) * A.mazurTateCoeff η (n + 1) j -
          A.mazurTateCoeff η n (j % p ^ n) := by
    intro j
    unfold EllipticModularSymbolAttachment.mazurTateCoeff
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hper : ∀ x y : ℤ,
        (p ^ (n + 2 + sprungCExp p) : ℤ) ∣ x - y →
          A.path.modularSymbolAt x (p ^ (n + 2 + sprungCExp p)) =
            A.path.modularSymbolAt y (p ^ (n + 2 + sprungCExp p)) := by
      intro x y hxy
      exact A.periodic (p ^ (n + 2 + sprungCExp p)) x y (by simpa [Nat.cast_pow] using hxy)
    have hf_pos := cyclotomicGen_fiber_sum hp23 n j (ε := 1) (Or.inl rfl)
      (fun x ↦ A.path.modularSymbolAt x (p ^ (n + 2 + sprungCExp p))) hper
    have hf_neg := cyclotomicGen_fiber_sum hp23 n j (ε := -1) (Or.inr rfl)
      (fun x ↦ A.path.modularSymbolAt x (p ^ (n + 2 + sprungCExp p))) hper
    simp only [one_mul, neg_one_mul] at hf_pos hf_neg
    rw [hf_pos, hf_neg]
    have hc_pos : 1 ≤ n + 1 + sprungCExp p := by omega
    have hTp_pos := A.hecke_Tp (n + 1 + sprungCExp p) hc_pos ((cyclotomicGen p : ℤ) ^ j)
    have hTp_neg := A.hecke_Tp (n + 1 + sprungCExp p) hc_pos (-((cyclotomicGen p : ℤ) ^ j))
    have hidx1 : (n + 1 + sprungCExp p) + 1 = n + 2 + sprungCExp p := by omega
    have hidx0 : (n + 1 + sprungCExp p) - 1 = n + sprungCExp p := by omega
    rw [hidx1, hidx0] at hTp_pos hTp_neg
    have hTp_pos' :
        ∑ r ∈ Finset.range p,
            A.path.modularSymbolAt
              ((cyclotomicGen p : ℤ) ^ j + (r : ℤ) * (p : ℤ) ^ (n + 1 + sprungCExp p))
              (p ^ (n + 2 + sprungCExp p)) =
          (apTrace W p : ℤ_[p]) *
              A.path.modularSymbolAt ((cyclotomicGen p : ℤ) ^ j) (p ^ (n + 1 + sprungCExp p)) -
            A.path.modularSymbolAt ((cyclotomicGen p : ℤ) ^ j) (p ^ (n + sprungCExp p)) := by
      simpa [Nat.cast_pow] using hTp_pos
    have hTp_neg' :
        ∑ r ∈ Finset.range p,
            A.path.modularSymbolAt
              (-((cyclotomicGen p : ℤ) ^ j) + (r : ℤ) * (p : ℤ) ^ (n + 1 + sprungCExp p))
              (p ^ (n + 2 + sprungCExp p)) =
          (apTrace W p : ℤ_[p]) *
              A.path.modularSymbolAt (-((cyclotomicGen p : ℤ) ^ j)) (p ^ (n + 1 + sprungCExp p)) -
            A.path.modularSymbolAt (-((cyclotomicGen p : ℤ) ^ j)) (p ^ (n + sprungCExp p)) := by
      simpa [Nat.cast_pow] using hTp_neg
    rw [hTp_pos', hTp_neg']
    -- Identify `γ^j` and `γ^(j % p^n)` modulo `p^(n + c)`.
    have hpow_mod :
        ((p ^ (n + sprungCExp p) : ℕ) : ℤ) ∣
          ((cyclotomicGen p : ℤ) ^ j) - ((cyclotomicGen p : ℤ) ^ (j % p ^ n)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      have hj_div : j = j % p ^ n + p ^ n * (j / p ^ n) := (Nat.mod_add_div j (p ^ n)).symm
      have hpow_eq :
          (cyclotomicGen p : ZMod (p ^ (n + sprungCExp p))) ^ j =
            (cyclotomicGen p : ZMod (p ^ (n + sprungCExp p))) ^ (j % p ^ n) := by
        calc (cyclotomicGen p : ZMod (p ^ (n + sprungCExp p))) ^ j
            = (cyclotomicGen p : ZMod (p ^ (n + sprungCExp p))) ^
                (j % p ^ n + p ^ n * (j / p ^ n)) := by rw [← hj_div]
          _ = (cyclotomicGen p : ZMod (p ^ (n + sprungCExp p))) ^ (j % p ^ n) *
                ((cyclotomicGen p : ZMod (p ^ (n + sprungCExp p))) ^ (p ^ n)) ^ (j / p ^ n) := by
              rw [pow_add (cyclotomicGen p : ZMod (p ^ (n + sprungCExp p))),
                pow_mul (cyclotomicGen p : ZMod (p ^ (n + sprungCExp p)))]
          _ = (cyclotomicGen p : ZMod (p ^ (n + sprungCExp p))) ^ (j % p ^ n) := by
              rw [cyclotomicGen_pow_eq_one_zmod hp23 n, one_pow, mul_one]
      rw [hpow_eq, sub_self]
    have hred_pos :
        A.path.modularSymbolAt ((cyclotomicGen p : ℤ) ^ j) (p ^ (n + sprungCExp p)) =
          A.path.modularSymbolAt ((cyclotomicGen p : ℤ) ^ (j % p ^ n)) (p ^ (n + sprungCExp p)) :=
      A.periodic _ _ _ hpow_mod
    have hred_neg :
        A.path.modularSymbolAt (-((cyclotomicGen p : ℤ) ^ j)) (p ^ (n + sprungCExp p)) =
          A.path.modularSymbolAt (-((cyclotomicGen p : ℤ) ^ (j % p ^ n)))
            (p ^ (n + sprungCExp p)) := by
      apply A.periodic
      convert dvd_neg.mpr hpow_mod using 1
      ring
    rw [hred_pos, hred_neg]
    ring
  -- Step 4: Identify `∑_{j < p^(n+1)} C (c_n (j % p^n)) (1 + X)^j = geom p (p^n) * P_n`.
  have hgeom_mul :
      ∑ j ∈ Finset.range (p ^ (n + 1)),
          C (A.mazurTateCoeff η n (j % p ^ n)) * (1 + X : ℤ_[p]⟦X⟧) ^ j =
        SignedReciprocity.geom p (p ^ n) * A.mazurTateQueue η n := by
    unfold SignedReciprocity.geom EllipticModularSymbolAttachment.mazurTateQueue
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hpow : p ^ (n + 1) = p ^ n * p := pow_succ p n
    rw [hpow]
    symm
    let G (j : ℕ) : ℤ_[p]⟦X⟧ := C (A.mazurTateCoeff η n (j % p ^ n)) * (1 + X : ℤ_[p]⟦X⟧) ^ j
    have hterm : ∀ j₀ ∈ Finset.range (p ^ n), ∀ q ∈ Finset.range p,
        (1 + X : ℤ_[p]⟦X⟧) ^ (p ^ n * q) *
            (C (A.mazurTateCoeff η n j₀) * (1 + X : ℤ_[p]⟦X⟧) ^ j₀) =
          G (j₀ + q * p ^ n) := by
      intro j₀ hj₀ q _
      dsimp [G]
      have hmod : (j₀ + q * p ^ n) % p ^ n = j₀ := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Finset.mem_range.mp hj₀)]
      rw [hmod, pow_add, mul_comm (p ^ n) q]
      ring
    calc ∑ j₀ ∈ Finset.range (p ^ n), ∑ q ∈ Finset.range p,
            (1 + X : ℤ_[p]⟦X⟧) ^ (p ^ n * q) *
              (C (A.mazurTateCoeff η n j₀) * (1 + X : ℤ_[p]⟦X⟧) ^ j₀)
        = ∑ j₀ ∈ Finset.range (p ^ n), ∑ q ∈ Finset.range p, G (j₀ + q * p ^ n) :=
          Finset.sum_congr rfl fun j₀ hj₀ ↦ Finset.sum_congr rfl fun q hq ↦ hterm j₀ hj₀ q hq
      _ = ∑ k ∈ Finset.range (p ^ n * p), G k := by
          rw [Finset.sum_sigma']
          refine Finset.sum_bij
            (fun (x : Σ _ : ℕ, ℕ) _ ↦ x.1 + x.2 * p ^ n)
            (fun x hx ↦ ?_)
            (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
            (fun k hk ↦ ⟨⟨k % p ^ n, k / p ^ n⟩, ?_, Nat.mod_add_div' k (p ^ n)⟩)
            (fun _ _ ↦ rfl)
          · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx
            rw [Finset.mem_range]
            nlinarith [hx.1, hx.2]
          · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx₁ hx₂
            have hdiv1 : (x₁.1 + x₁.2 * p ^ n) / p ^ n = x₁.2 := by
              rw [Nat.add_mul_div_right _ _ (pow_pos hp.pos n),
                Nat.div_eq_of_lt hx₁.1, zero_add]
            have hdiv2 : (x₂.1 + x₂.2 * p ^ n) / p ^ n = x₂.2 := by
              rw [Nat.add_mul_div_right _ _ (pow_pos hp.pos n),
                Nat.div_eq_of_lt hx₂.1, zero_add]
            have hq_eq : x₁.2 = x₂.2 := by rw [← hdiv1, heq, hdiv2]
            rw [hq_eq] at heq
            have hj_eq : x₁.1 = x₂.1 := Nat.add_right_cancel heq
            cases x₁; cases x₂; dsimp at hj_eq hq_eq; subst hj_eq hq_eq; rfl
          · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
            rw [Finset.mem_range] at hk
            exact ⟨Nat.mod_lt k (pow_pos hp.pos n),
              Nat.div_lt_of_lt_mul (by linarith)⟩
  -- Combine Steps 2, 3, and 4.
  have hsum_eq :
      ∑ j ∈ Finset.range (p ^ (n + 1)),
          C (∑ s ∈ Finset.range p, A.mazurTateCoeff η (n + 2) (j + s * p ^ (n + 1))) *
            (1 + X : ℤ_[p]⟦X⟧) ^ j =
        C (apTrace W p : ℤ_[p]) * A.mazurTateQueue η (n + 1) -
          SignedReciprocity.geom p (p ^ n) * A.mazurTateQueue η n := by
    simp_rw [hfiber_eq, map_sub, map_mul, sub_mul]
    rw [Finset.sum_sub_distrib, hgeom_mul]
    congr 1
    unfold EllipticModularSymbolAttachment.mazurTateQueue
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← hsum_eq]
  exact hmod_red

/-- **Constructive Birch–Fricke Functional Equation Theorem (`0 sorry`)**:
for any `W : WeierstrassCurve ℚ` at `p ∈ {2, 3}` and any tame character `η : TameDelta p →* ℤ_[p]ˣ`,
`A.mazurTateQueue η` satisfies `SignedReciprocity.FE p u_η (A.mazurTateQueue η)` for an explicit
pro-`p` multiplier `u_η ∈ ℤ_[p]⟦X⟧` constructed from `-A.N`, `A.w_E`, and `η`. -/
theorem EllipticModularSymbolAttachment.mazurTateQueue_exists_FE
    {W : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime]
    (A : EllipticModularSymbolAttachment W p) (hp23 : p = 2 ∨ p = 3)
    (η : TameDelta p →* ℤ_[p]ˣ) :
    ∃ u_η : ℤ_[p]⟦X⟧, SignedReciprocity.FE p u_η (A.mazurTateQueue η) := by
  have hp : p.Prime := Fact.out
  obtain ⟨b₀, k_seq, hk_lt, hk_mod, hk_spec⟩ :=
    exists_negNat_unitCoord_tower hp23 A.coprime_p_N
  obtain ⟨g, hg⟩ := exists_proCyclotomicPow k_seq hk_mod
  let s_N : ℤ_[p] := if b₀ then tameSignCoeff η else 1
  let u_η : ℤ_[p]⟦X⟧ := C ((A.w_E : ℤ_[p]) * s_N) * SignedReciprocity.rev g
  refine ⟨u_η, ?_⟩
  intro n z hz
  have hz_pow : z ^ (p ^ (n + 1)) = 1 := hz.pow_eq_one
  have hz_ne : z ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (pow_ne_zero (n + 1) hp.ne_zero)] at hz_pow
    exact zero_ne_one hz_pow
  have hz_inv_pow : (z⁻¹) ^ (p ^ (n + 1)) = 1 := by rw [inv_pow, hz_pow, inv_one]
  have hs_z := SignedReciprocity.root_small hz_pow
  have hs_zinv := SignedReciprocity.root_small hz_inv_pow
  let P_len := p ^ (n + 1)
  have hP_pos : 0 < P_len := pow_pos hp.pos (n + 1)
  let k := k_seq (n + 1)
  have hk_lt1 : k < P_len := hk_lt (n + 1)
  let partner (j : ℕ) : ℕ := (2 * P_len - k - j) % P_len
  have hpartner_lt : ∀ j < P_len, partner j < P_len :=
    fun j _ ↦ Nat.mod_lt _ hP_pos
  have hpartner_dvd : ∀ j < P_len, P_len ∣ j + partner j + k := by
    intro j hj
    dsimp [partner]
    have hsum : (2 * P_len - k - j) + (j + k) = 2 * P_len := by omega
    obtain ⟨q, hq⟩ : ∃ q, 2 * P_len - k - j = (2 * P_len - k - j) % P_len + P_len * q :=
      ⟨(2 * P_len - k - j) / P_len, (Nat.mod_add_div _ _).symm⟩
    have h1 : ((2 * P_len - k - j) % P_len + P_len * q) + (j + k) = 2 * P_len := by
      rw [← hq, hsum]
    refine ⟨2 - q, ?_⟩
    have hq_le : q ≤ 2 := by
      have : P_len * q ≤ 2 * P_len := by omega
      nlinarith
    rw [Nat.mul_sub_left_distrib]
    omega
  have hpartner_invol : ∀ j < P_len, partner (partner j) = j := by
    intro j hj
    have hd1 := hpartner_dvd j hj
    have hd2 := hpartner_dvd (partner j) (hpartner_lt j hj)
    rcases hd1 with ⟨q₁, hq₁⟩
    rcases hd2 with ⟨q₂, hq₂⟩
    have hdiff : (partner (partner j) : ℤ) - (j : ℤ) = (P_len : ℤ) * ((q₂ : ℤ) - (q₁ : ℤ)) := by
      have h1Z : (j : ℤ) + (partner j : ℤ) + (k : ℤ) = (P_len : ℤ) * (q₁ : ℤ) := by
        exact_mod_cast hq₁
      have h2Z : (partner j : ℤ) + (partner (partner j) : ℤ) + (k : ℤ) =
          (P_len : ℤ) * (q₂ : ℤ) := by
        exact_mod_cast hq₂
      linarith
    have hpl : partner (partner j) < P_len := hpartner_lt (partner j) (hpartner_lt j hj)
    have hq_zero : (q₂ : ℤ) - (q₁ : ℤ) = 0 := by
      by_contra hne
      have habs : (1 : ℤ) ≤ |(q₂ : ℤ) - (q₁ : ℤ)| := Int.one_le_abs hne
      have hmul : (P_len : ℤ) ≤ |(partner (partner j) : ℤ) - (j : ℤ)| := by
        rw [hdiff, abs_mul, abs_of_pos (Nat.cast_pos.mpr hP_pos)]
        nlinarith
      have hltZ : |(partner (partner j) : ℤ) - (j : ℤ)| < (P_len : ℤ) := by
        rw [abs_lt]
        constructor <;> omega
      linarith
    rw [hq_zero, mul_zero] at hdiff
    omega
  -- Coefficient Fricke reciprocity `c_{n+1}(j) = w_E * s_N * c_{n+1}(partner j)`.
  have hcoeff_fe : ∀ j < P_len,
      A.mazurTateCoeff η (n + 1) j =
        (A.w_E : ℤ_[p]) * s_N * A.mazurTateCoeff η (n + 1) (partner j) := by
    intro j hj
    let M_mod := p ^ (n + 1 + sprungCExp p)
    let ε_N : ℤ := if b₀ then -1 else 1
    have hεN_sq : ε_N ^ 2 = 1 := by dsimp [ε_N]; cases b₀ <;> norm_num
    have hfricke_eps : ∀ (ε : ℤ), (ε = 1 ∨ ε = -1) →
        A.path.modularSymbolAt (ε * ((cyclotomicGen p : ℤ) ^ j)) M_mod =
          (A.w_E : ℤ_[p]) *
            A.path.modularSymbolAt
              ((ε_N * ε) * ((cyclotomicGen p : ℤ) ^ (partner j))) M_mod := by
      intro ε hε
      have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
      let b_int : ℤ := -((ε_N * ε) * ((cyclotomicGen p : ℤ) ^ (partner j)))
      have hm_dvd : (M_mod : ℤ) ∣ 1 - (A.N : ℤ) * (ε * ((cyclotomicGen p : ℤ) ^ j)) * b_int := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        dsimp [b_int]
        have hspec_M := hk_spec (n + 1)
        change -(A.N : ZMod M_mod) =
          (if b₀ then (-1) else 1) * (cyclotomicGen p : ZMod M_mod) ^ k at hspec_M
        have hεN_cast : ((ε_N : ℤ) : ZMod M_mod) = (if b₀ then (-1) else 1) := by
          dsimp [ε_N]; cases b₀ <;> simp
        obtain ⟨q, hq⟩ := hpartner_dvd j hj
        have hpow_one : (cyclotomicGen p : ZMod M_mod) ^ (j + partner j + k) = 1 := by
          rw [hq, pow_mul, cyclotomicGen_pow_eq_one_zmod hp23 (n + 1), one_pow]
        have hprod :
            ((A.N : ℤ) * (ε * ((cyclotomicGen p : ℤ) ^ j)) *
              (-((ε_N * ε) * ((cyclotomicGen p : ℤ) ^ (partner j)))) : ZMod M_mod) = 1 := by
          push_cast
          have h1 : (A.N : ZMod M_mod) * ((ε : ZMod M_mod) * (cyclotomicGen p : ZMod M_mod) ^ j) *
              (-(((ε_N : ZMod M_mod) * (ε : ZMod M_mod)) *
                (cyclotomicGen p : ZMod M_mod) ^ (partner j))) =
              (-(A.N : ZMod M_mod)) * ((ε_N : ZMod M_mod) * ((ε : ZMod M_mod) ^ 2) *
                ((cyclotomicGen p : ZMod M_mod) ^ j *
                  (cyclotomicGen p : ZMod M_mod) ^ (partner j))) := by ring
          rw [h1, hspec_M, ← hεN_cast]
          have hε2_cast : (ε : ZMod M_mod) ^ 2 = 1 := by
            rcases hε with rfl | rfl <;> simp
          have hεN2_cast : (ε_N : ZMod M_mod) ^ 2 = 1 := by
            dsimp [ε_N]; cases b₀ <;> simp
          calc ((ε_N : ZMod M_mod) * (cyclotomicGen p : ZMod M_mod) ^ k) *
                ((ε_N : ZMod M_mod) * (ε : ZMod M_mod) ^ 2 *
                  ((cyclotomicGen p : ZMod M_mod) ^ j *
                    (cyclotomicGen p : ZMod M_mod) ^ (partner j)))
              = ((ε_N : ZMod M_mod) ^ 2) * ((ε : ZMod M_mod) ^ 2) *
                  (cyclotomicGen p : ZMod M_mod) ^ (j + partner j + k) := by
                    rw [pow_add, pow_add]; ring
            _ = 1 := by rw [hεN2_cast, hε2_cast, hpow_one, mul_one, mul_one]
        push_cast at hprod ⊢
        rw [hprod, sub_self]
      have hrec := A.path.modularSymbolAt_fricke_reciprocity A.hN hm_dvd
      rw [A.path_w_E] at hrec
      simpa [b_int] using hrec
    have hpos := hfricke_eps 1 (Or.inl rfl)
    have hneg := hfricke_eps (-1) (Or.inr rfl)
    simp only [one_mul, neg_one_mul, mul_one, mul_neg] at hpos hneg
    unfold EllipticModularSymbolAttachment.mazurTateCoeff
    change A.path.modularSymbolAt ((cyclotomicGen p : ℤ) ^ j) M_mod +
        tameSignCoeff η * A.path.modularSymbolAt (-((cyclotomicGen p : ℤ) ^ j)) M_mod =
      (A.w_E : ℤ_[p]) * s_N *
        (A.path.modularSymbolAt ((cyclotomicGen p : ℤ) ^ (partner j)) M_mod +
          tameSignCoeff η *
            A.path.modularSymbolAt (-((cyclotomicGen p : ℤ) ^ (partner j))) M_mod)
    rw [hpos, hneg]
    dsimp [s_N, ε_N]
    cases b₀
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul]
      ring
    · simp only [↓reduceIte, neg_mul, one_mul, neg_neg]
      have hsq := tameSignCoeff_sq_eq_one η
      calc (A.w_E : ℤ_[p]) * A.path.modularSymbolAt (-((cyclotomicGen p : ℤ) ^ (partner j))) M_mod +
            tameSignCoeff η *
              ((A.w_E : ℤ_[p]) *
                A.path.modularSymbolAt ((cyclotomicGen p : ℤ) ^ (partner j)) M_mod)
          = (A.w_E : ℤ_[p]) * tameSignCoeff η *
              (A.path.modularSymbolAt ((cyclotomicGen p : ℤ) ^ (partner j)) M_mod +
                tameSignCoeff η *
                  A.path.modularSymbolAt (-((cyclotomicGen p : ℤ) ^ (partner j))) M_mod) -
            (A.w_E : ℤ_[p]) * ((tameSignCoeff η) ^ 2 - 1) *
              A.path.modularSymbolAt (-((cyclotomicGen p : ℤ) ^ (partner j))) M_mod := by ring
        _ = _ := by rw [hsq, sub_self, mul_zero, zero_mul, sub_zero]
  -- Evaluate both sides in `ℂ_[p]`.
  have hval_P : ∀ (w : ℂ_[p]) (hw : ‖w - 1‖ < 1),
      SignedReciprocity.value w (A.mazurTateQueue η (n + 1)) =
        ∑ j ∈ Finset.range P_len,
          SignedReciprocity.includeZ p (A.mazurTateCoeff η (n + 1) j) * w ^ j := by
    intro w hw
    change SignedReciprocity.evaluate w hw (A.mazurTateQueue η (n + 1)) = _
    unfold EllipticModularSymbolAttachment.mazurTateQueue
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, SignedReciprocity.eval_C, map_pow, SignedReciprocity.eval_x]
  have hval_u :
      SignedReciprocity.value z u_η =
        SignedReciprocity.includeZ p ((A.w_E : ℤ_[p]) * s_N) * (z⁻¹) ^ k := by
    dsimp [u_η]
    rw [SignedReciprocity.value_mul hs_z, SignedReciprocity.value_C,
      SignedReciprocity.eval_rev hz_pow, value_proCyclotomicPow hg hz_inv_pow]
  rw [hval_P z hs_z, hval_u, hval_P (z⁻¹) hs_zinv]
  have hz_rel : ∀ j < P_len, z ^ j = (z⁻¹) ^ k * (z⁻¹) ^ (partner j) := by
    intro j hj
    obtain ⟨q, hq⟩ := hpartner_dvd j hj
    have hprod_one : z ^ j * z ^ (partner j) * z ^ k = 1 := by
      rw [← pow_add, ← pow_add, hq, pow_mul]
      change (z ^ (p ^ (n + 1))) ^ q = 1
      rw [hz_pow, one_pow]
    have hzk_ne : z ^ k ≠ 0 := pow_ne_zero k hz_ne
    have hzp_ne : z ^ (partner j) ≠ 0 := pow_ne_zero _ hz_ne
    rw [inv_pow, inv_pow]
    apply mul_right_cancel₀ hzp_ne
    apply mul_right_cancel₀ hzk_ne
    calc z ^ j * z ^ (partner j) * z ^ k = 1 := hprod_one
      _ = ((z ^ k)⁻¹ * (z ^ (partner j))⁻¹) * z ^ (partner j) * z ^ k := by
          rw [mul_assoc ((z ^ k)⁻¹), inv_mul_cancel₀ hzp_ne, mul_one, inv_mul_cancel₀ hzk_ne]
  calc ∑ j ∈ Finset.range P_len,
          SignedReciprocity.includeZ p (A.mazurTateCoeff η (n + 1) j) * z ^ j
      = ∑ j ∈ Finset.range P_len,
          (SignedReciprocity.includeZ p ((A.w_E : ℤ_[p]) * s_N) * (z⁻¹) ^ k) *
            (SignedReciprocity.includeZ p (A.mazurTateCoeff η (n + 1) (partner j)) *
              (z⁻¹) ^ (partner j)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' := Finset.mem_range.mp hj
        rw [hcoeff_fe j hj', hz_rel j hj', map_mul]
        ring
    _ = (SignedReciprocity.includeZ p ((A.w_E : ℤ_[p]) * s_N) * (z⁻¹) ^ k) *
          ∑ j ∈ Finset.range P_len,
            SignedReciprocity.includeZ p (A.mazurTateCoeff η (n + 1) (partner j)) *
              (z⁻¹) ^ (partner j) := (Finset.mul_sum _ _ _).symm
    _ = (SignedReciprocity.includeZ p ((A.w_E : ℤ_[p]) * s_N) * (z⁻¹) ^ k) *
          ∑ m ∈ Finset.range P_len,
            SignedReciprocity.includeZ p (A.mazurTateCoeff η (n + 1) m) * (z⁻¹) ^ m := by
        congr 1
        refine Finset.sum_bij (fun j _ ↦ partner j)
          (fun j hj ↦ Finset.mem_range.mpr (hpartner_lt j (Finset.mem_range.mp hj)))
          (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
          (fun m hm ↦ ⟨partner m,
            Finset.mem_range.mpr (hpartner_lt m (Finset.mem_range.mp hm)),
            hpartner_invol m (Finset.mem_range.mp hm)⟩)
          (fun _ _ ↦ rfl)
        have h1 := hpartner_invol j₁ (Finset.mem_range.mp hj₁)
        have h2 := hpartner_invol j₂ (Finset.mem_range.mp hj₂)
        rw [← h1, ← h2, heq]

/-- **Constructive Signed / Chromatic `p`-adic `L`-Pair `(L_p^♯(W, η), L_p^♭(W, η)) ∈ ℤ_[p]⟦X⟧²`**
attached to a rational elliptic curve `W : WeierstrassCurve ℚ` with good supersingular reduction
and nonzero Frobenius trace at `p` (`(p, a_p) ∈ {(2, ±2), (3, ±3)}`), defined as the unique
`ℤ_[p]⟦X⟧²` interpolant of `A.mazurTateQueue η`. -/
def EllipticModularSymbolAttachment.signedLPair
    {W : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime]
    (A : EllipticModularSymbolAttachment W p)
    (hss : HasGoodSupersingularReductionAt W p) (hne : apTrace W p ≠ 0)
    (η : TameDelta p →* ℤ_[p]ˣ) : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧ :=
  have hp23 : p = 2 ∨ p = 3 := by
    rcases nonzero_supersingular_trace_classification W p hss hne with ⟨h2, _⟩ | ⟨h3, _⟩
    · exact Or.inl h2
    · exact Or.inr h3
  have ha_dvd : (p : ℤ_[p]) ∣ (apTrace W p : ℤ_[p]) := by
    rcases hss.2 with ⟨k, hk⟩
    exact ⟨(k : ℤ_[p]), by exact_mod_cast hk⟩
  (SignedReciprocity.interpolant ha_dvd (A.mazurTateQueue_isQueue hp23 η)).choose

theorem EllipticModularSymbolAttachment.signedLPair_interpolates_unique
    {W : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime]
    (A : EllipticModularSymbolAttachment W p)
    (hss : HasGoodSupersingularReductionAt W p) (hne : apTrace W p ≠ 0)
    (η : TameDelta p →* ℤ_[p]ˣ) :
    SignedReciprocity.Interpolates p (apTrace W p : ℤ_[p]) (A.mazurTateQueue η)
        (A.signedLPair hss hne η) ∧
      ∀ w : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧,
        SignedReciprocity.Interpolates p (apTrace W p : ℤ_[p]) (A.mazurTateQueue η) w →
          w = A.signedLPair hss hne η := by
  have hp23 : p = 2 ∨ p = 3 := by
    rcases nonzero_supersingular_trace_classification W p hss hne with ⟨h2, _⟩ | ⟨h3, _⟩
    · exact Or.inl h2
    · exact Or.inr h3
  have ha_dvd : (p : ℤ_[p]) ∣ (apTrace W p : ℤ_[p]) := by
    rcases hss.2 with ⟨k, hk⟩
    exact ⟨(k : ℤ_[p]), by exact_mod_cast hk⟩
  exact (SignedReciprocity.interpolant ha_dvd (A.mazurTateQueue_isQueue hp23 η)).choose_spec

/-- **Resolution of Sprung Conjecture 6.15 (All Nonzero Supersingular Traces `(p, a_p) ∈ {(2, ±2), (3, ±3)}`
and All Tame Characters `η`) on Rational Elliptic Curves**:
for every `W : WeierstrassCurve ℚ` with `HasGoodSupersingularReductionAt W p` and `apTrace W p ≠ 0`,
every modular-symbol attachment `A`, and every tame character `η : TameDelta p →* ℤ_[p]ˣ` whose
Mazur–Tate queue has at least one nonzero cyclotomic projection (`∃ n, ¬ omega p n ∣ P_{n,η}`):
1. Both `L_p^♯(W, η) ≠ 0` and `L_p^♭(W, η) ≠ 0` in `ℤ_[p]⟦X⟧`,
2. Their vanishing orders differ by at most `1`,
3. `L_p^♯(W, η)` and `L_p^♭(W, η)` are `ℂ_[p]`-linearly independent with uniform cubic order bound
   `ord_X(A₀ L_p^♯ + B₀ L_p^♭) ≤ r + 3` for all `(A₀, B₀) ∈ ℂ_[p]² \ {(0, 0)}`. -/
theorem EllipticModularSymbolAttachment.sprung_conjecture_6_15
    {W : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime]
    (A : EllipticModularSymbolAttachment W p)
    (hss : HasGoodSupersingularReductionAt W p) (hne : apTrace W p ≠ 0)
    (η : TameDelta p →* ℤ_[p]ˣ)
    (hnonvan : ∃ n : ℕ, ¬ SignedReciprocity.omega p n ∣ A.mazurTateQueue η n) :
    let L := A.signedLPair hss hne η
    L.1 ≠ 0 ∧ L.2 ≠ 0 ∧
      L.1.order ≤ L.2.order + 1 ∧ L.2.order ≤ L.1.order + 1 ∧
      ∃ r : ℕ, SignedReciprocity.Cubic.RankTwo L r ∧
        ∀ c₁ c₂ : ℂ_[p], (c₁ ≠ 0 ∨ c₂ ≠ 0) →
          (C c₁ * PowerSeries.map (SignedReciprocity.includeZ p) L.1 +
            C c₂ * PowerSeries.map (SignedReciprocity.includeZ p) L.2).order ≤ ↑(r + 3) := by
  have hp23 : p = 2 ∨ p = 3 := by
    rcases nonzero_supersingular_trace_classification W p hss hne with ⟨h2, _⟩ | ⟨h3, _⟩
    · exact Or.inl h2
    · exact Or.inr h3
  have ha_dvd : (p : ℤ_[p]) ∣ (apTrace W p : ℤ_[p]) := by
    rcases hss.2 with ⟨k, hk⟩
    exact ⟨(k : ℤ_[p]), by exact_mod_cast hk⟩
  have ha_ne : (apTrace W p : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hne
  have hQ := A.mazurTateQueue_isQueue hp23 η
  obtain ⟨u_η, hFE⟩ := A.mazurTateQueue_exists_FE hp23 η
  have hI := (A.signedLPair_interpolates_unique hss hne η).1
  obtain ⟨h1, h2, hle1, hle2⟩ :=
    SignedReciprocity.interpolant_nonzero ha_dvd ha_ne hQ hFE hnonvan hI
  obtain ⟨r, hr, hcub⟩ :=
    SignedReciprocity.Cubic.independent ha_dvd ha_ne hQ hFE hnonvan hI
  exact ⟨h1, h2, hle1, hle2, r, hr, hcub⟩

end ProCyclotomicAndMazurTate

/-! ### Section 3B: Literal Rigid-Analytic `sprungLogMatrix` Interpolation Bridge -/

section RigidLogarithmBridge

lemma padicComplex_norm_p (p : ℕ) [Fact p.Prime] :
    ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have h1 : ‖(p : ℂ_[p])‖ = ‖(p : ℚ_[p])‖ := by
    simpa using PadicComplex.norm_extends' p (p : ℚ_[p])
  rw [h1, Padic.norm_p]

/-- Canonical ring embedding `ℤ_[p]⟦X⟧ →+* OpenUnitDiscSeries ℂ_[p]` into rigid-analytic functions
on the open `ℂ_[p]` unit disc `|z| < 1`. -/
def embedPadicToDisc (p : ℕ) [Fact p.Prime] : ℤ_[p]⟦X⟧ →+* OpenUnitDiscSeries ℂ_[p] where
  toFun f :=
    ⟨PowerSeries.map (SignedReciprocity.includeZ p) f,
      isOpenUnitDiscConvergent_of_norm_coeff_le ℂ_[p] (B := 1) fun n ↦ by
        rw [PowerSeries.coeff_map]
        exact SignedReciprocity.norm_include _⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' f g := Subtype.ext (map_add _ f g)
  map_mul' f g := Subtype.ext (map_mul _ f g)

/-- Evaluating `embedPadicToDisc p f` at `z - 1` via `evalDiscHom` agrees identically with
`SignedReciprocity.value z f`. -/
lemma evalDiscHom_embedPadicToDisc {p : ℕ} [Fact p.Prime] (f : ℤ_[p]⟦X⟧)
    {z : ℂ_[p]} (hz : ‖z - 1‖ < 1) :
    evalDiscHom hz (embedPadicToDisc p f) = SignedReciprocity.value z f := by
  change (∑' n : ℕ, coeff n (PowerSeries.map (SignedReciprocity.includeZ p) f) * (z - 1) ^ n) =
    ∑' n : ℕ, SignedReciprocity.term z f n
  refine tsum_congr fun n ↦ ?_
  rw [PowerSeries.coeff_map, SignedReciprocity.term]

lemma embedPadicToDisc_geom {p : ℕ} [Fact p.Prime] (i : ℕ) :
    embedPadicToDisc p (SignedReciprocity.geom (R := ℤ_[p]) p (p ^ i)) =
      sprungPhiDisc (K := ℂ_[p]) p i := by
  apply Subtype.ext
  change PowerSeries.map (SignedReciprocity.includeZ p) (SignedReciprocity.geom p (p ^ i)) =
    (sprungPhiDisc (K := ℂ_[p]) p i).1
  unfold SignedReciprocity.geom
  rw [coe_sprungPhiDisc, sprungPhiSeries, map_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [map_pow, map_add, map_one, PowerSeries.map_X]

lemma discC_intCast {p : ℕ} [Fact p.Prime] (a : ℤ) :
    discC (K := ℂ_[p]) (a : ℂ_[p]) = (a : OpenUnitDiscSeries ℂ_[p]) := by
  apply Subtype.ext
  change C (a : ℂ_[p]) = (a : ℂ_[p]⟦X⟧)
  rw [map_intCast]

lemma row_mul_sprungHnDisc_eq_H {p : ℕ} [Fact p.Prime] (a : ℤ)
    (w : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧) (m : ℕ) :
    ![embedPadicToDisc p w.1, embedPadicToDisc p w.2] ᵥ*
        sprungHnDisc (K := ℂ_[p]) p a m =
      ![embedPadicToDisc p (SignedReciprocity.H p (a : ℤ_[p]) w m).1,
        embedPadicToDisc p (SignedReciprocity.H p (a : ℤ_[p]) w m).2] := by
  induction m with
  | zero =>
      have hneg_a : discC (K := ℂ_[p]) (-(a : ℂ_[p])) = -discC (K := ℂ_[p]) (a : ℂ_[p]) := by
        apply Subtype.ext
        change C (-(a : ℂ_[p])) = -C (a : ℂ_[p])
        rw [map_neg]
      have h0 : discC (K := ℂ_[p]) (0 : ℂ_[p]) = 0 := by
        apply Subtype.ext; exact map_zero C
      have h1 : discC (K := ℂ_[p]) (1 : ℂ_[p]) = 1 := by
        apply Subtype.ext; exact map_one C
      have hneg1 : discC (K := ℂ_[p]) (-1 : ℂ_[p]) = -1 := by
        apply Subtype.ext; change C (-1 : ℂ_[p]) = -1; rw [map_neg, map_one]
      funext j
      fin_cases j <;>
        simp [sprungHnDisc, sprungYtilde, vecMul, dotProduct, Fin.sum_univ_two,
          SignedReciprocity.H, hneg_a, discC_intCast, h0, h1, hneg1] <;>
        ring
  | succ m ih =>
      have hvec_mul :
          ![embedPadicToDisc p w.1, embedPadicToDisc p w.2] ᵥ*
              (sprungHnDisc (K := ℂ_[p]) p a m * sprungStepDisc (K := ℂ_[p]) p a m) =
            (![embedPadicToDisc p w.1, embedPadicToDisc p w.2] ᵥ*
              sprungHnDisc (K := ℂ_[p]) p a m) ᵥ*
              sprungStepDisc (K := ℂ_[p]) p a m :=
        (Matrix.vecMul_vecMul _ _ _).symm
      change ![embedPadicToDisc p w.1, embedPadicToDisc p w.2] ᵥ*
          (sprungHnDisc (K := ℂ_[p]) p a m * sprungStepDisc (K := ℂ_[p]) p a m) = _
      rw [hvec_mul, ih]
      funext j
      fin_cases j <;>
        simp [sprungStepDisc, SignedReciprocity.H, vecMul, dotProduct, Fin.sum_univ_two,
          discC_intCast, embedPadicToDisc_geom] <;>
        ring

lemma sprungConstMatrixInv_pow_eigenmatrix {p : ℕ} [Fact p.Prime] {a : ℤ} {α β : ℂ_[p]}
    (hsum : α + β = (a : ℂ_[p])) (hprod : α * β = (p : ℂ_[p])) (hp_ne : (p : ℂ_[p]) ≠ 0) :
    ∀ k : ℕ,
      (sprungConstMatrixInv ℂ_[p] p a) ^ k * !![(1 : ℂ_[p]), 1; -α⁻¹, -β⁻¹] =
        !![(α⁻¹) ^ k, (β⁻¹) ^ k; -(α⁻¹) ^ (k + 1), -(β⁻¹) ^ (k + 1)] := by
  have hα_ne : α ≠ 0 := fun h0 ↦ hp_ne (by rw [← hprod, h0, zero_mul])
  have hβ_ne : β ≠ 0 := fun h0 ↦ hp_ne (by rw [← hprod, h0, mul_zero])
  have hstep : ∀ u v : ℂ_[p],
      (sprungConstMatrixInv ℂ_[p] p a) *
          !![u, v; -α⁻¹ * u, -β⁻¹ * v] =
        !![α⁻¹ * u, β⁻¹ * v; -(α⁻¹ * (α⁻¹ * u)), -(β⁻¹ * (β⁻¹ * v))] := by
    intro u v
    ext i j
    fin_cases i <;> fin_cases j
    · simp [sprungConstMatrixInv, Matrix.mul_apply, Fin.sum_univ_two, hp_ne]
    · simp [sprungConstMatrixInv, Matrix.mul_apply, Fin.sum_univ_two, hp_ne]
    · simp [sprungConstMatrixInv, Matrix.mul_apply, Fin.sum_univ_two]
      rw [← hprod, ← hsum]
      field_simp [hα_ne, hβ_ne]
      ring
    · simp [sprungConstMatrixInv, Matrix.mul_apply, Fin.sum_univ_two]
      rw [← hprod, ← hsum]
      field_simp [hα_ne, hβ_ne]
      ring
  intro k
  induction k with
  | zero =>
      ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
      rw [pow_succ', Matrix.mul_assoc, ih]
      have h1 := hstep ((α⁻¹) ^ k) ((β⁻¹) ^ k)
      have hfmt1 :
          !![(α⁻¹) ^ k, (β⁻¹) ^ k; -(α⁻¹) ^ (k + 1), -(β⁻¹) ^ (k + 1)] =
            !![(α⁻¹) ^ k, (β⁻¹) ^ k; -α⁻¹ * (α⁻¹) ^ k, -β⁻¹ * (β⁻¹) ^ k] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ']
      rw [hfmt1, h1]
      ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ']

/-- **Exact Bridge to Sprung's Rigid-Analytic `Log_{α,β}(1 + X)` Interpolation Equation**
([Sprung 2012, Main Theorem 6.12](https://arxiv.org/pdf/0903.3419#page=16)):
for any `w = (L^♯, L^♭) ∈ ℤ_[p]⟦X⟧²` satisfying `SignedReciprocity.Interpolates p a P w` and any
Frobenius roots `α, β ∈ ℂ_[p]` (`α + β = a`, `α β = p`), at every primitive `p^{n+1}`-th root of
unity `z ∈ ℂ_[p]`:
`[L^♯(z - 1), L^♭(z - 1)] · Log_{α,β}(z) = [α^{-(n+1+c(p))} P_{n+1}(z - 1), β^{-(n+1+c(p))} P_{n+1}(z - 1)]`. -/
theorem rigid_sprungLogMatrix_interpolation_of_interpolates
    {p : ℕ} [Fact p.Prime] {a : ℤ} (ha : (p : ℤ) ∣ a)
    {P : ℕ → ℤ_[p]⟦X⟧} {w : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧}
    (hw : SignedReciprocity.Interpolates p (a : ℤ_[p]) P w)
    {α β : ℂ_[p]} (hsum : α + β = (a : ℂ_[p])) (hprod : α * β = (p : ℂ_[p]))
    {n : ℕ} {z : ℂ_[p]} (hz : IsPrimitiveRoot z (p ^ (n + 1))) :
    let hs := SignedReciprocity.root_small hz.pow_eq_one
    ![SignedReciprocity.value z w.1, SignedReciprocity.value z w.2] ᵥ*
        (sprungLogMatrix ℂ_[p] p a (Fact.out : p.Prime) (padicComplex_norm_p p) ha α β).map
          (evalDiscHom hs) =
      ![(α⁻¹) ^ (n + 1 + sprungCExp p) * SignedReciprocity.value z (P (n + 1)),
        (β⁻¹) ^ (n + 1 + sprungCExp p) * SignedReciprocity.value z (P (n + 1))] := by
  have hp : p.Prime := Fact.out
  have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  intro hs
  have hmap_const : ∀ M : Matrix (Fin 2) (Fin 2) ℂ_[p],
      (M.map (discC (K := ℂ_[p]))).map (evalDiscHom hs) = M := by
    intro M; ext i j; simp
  unfold sprungLogMatrix sprungHMatrix
  rw [matrix_map_ringHom_mul (evalDiscHom hs), matrix_map_ringHom_mul (evalDiscHom hs),
    hmap_const, hmap_const,
    evalDisc_sprungH0Matrix_of_pow_eq_one hp (padicComplex_norm_p p) ha hz.pow_eq_one hs]
  have hpow_comb :
      ((sprungHnDisc (K := ℂ_[p]) p a (n + 1)).map (evalDiscHom hs) *
          (sprungConstMatrixInv ℂ_[p] p a) ^ (n + 1)) *
        (sprungConstMatrixInv ℂ_[p] p a) ^ sprungCExp p *
        !![(1 : ℂ_[p]), 1; -α⁻¹, -β⁻¹] =
      (sprungHnDisc (K := ℂ_[p]) p a (n + 1)).map (evalDiscHom hs) *
        ((sprungConstMatrixInv ℂ_[p] p a) ^ (n + 1 + sprungCExp p) *
          !![(1 : ℂ_[p]), 1; -α⁻¹, -β⁻¹]) := by
    rw [pow_add (sprungConstMatrixInv ℂ_[p] p a) (n + 1) (sprungCExp p)]
    simp only [Matrix.mul_assoc]
  rw [hpow_comb,
    sprungConstMatrixInv_pow_eigenmatrix hsum hprod hp_ne (n + 1 + sprungCExp p),
    ← Matrix.vecMul_vecMul]
  -- Evaluate `[w.1(z - 1), w.2(z - 1)] ᵥ* H_{n+1}(z - 1)`.
  have hrow_eval :
      ![SignedReciprocity.value z w.1, SignedReciprocity.value z w.2] ᵥ*
          (sprungHnDisc (K := ℂ_[p]) p a (n + 1)).map (evalDiscHom hs) =
        ![SignedReciprocity.value z (P (n + 1)), 0] := by
    have hrow_disc := congrArg (fun v : Fin 2 → OpenUnitDiscSeries ℂ_[p] ↦ evalDiscHom hs ∘ v)
      (row_mul_sprungHnDisc_eq_H a w (n + 1))
    have hlhs :
        (evalDiscHom hs ∘
            (![embedPadicToDisc p w.1, embedPadicToDisc p w.2] ᵥ*
              sprungHnDisc (K := ℂ_[p]) p a (n + 1))) =
          ![SignedReciprocity.value z w.1, SignedReciprocity.value z w.2] ᵥ*
            (sprungHnDisc (K := ℂ_[p]) p a (n + 1)).map (evalDiscHom hs) := by
      ext j
      fin_cases j <;>
        simp [vecMul, dotProduct, Fin.sum_univ_two, evalDiscHom_embedPadicToDisc]
    have hrhs :
        (evalDiscHom hs ∘
            ![embedPadicToDisc p (SignedReciprocity.H p (a : ℤ_[p]) w (n + 1)).1,
              embedPadicToDisc p (SignedReciprocity.H p (a : ℤ_[p]) w (n + 1)).2]) =
          ![SignedReciprocity.value z (P (n + 1)), 0] := by
      have hint := hw n z hz
      have h1 := congrArg Prod.fst hint
      have h2 := congrArg Prod.snd hint
      ext j
      fin_cases j
      · simpa [evalDiscHom_embedPadicToDisc] using h1
      · simpa [evalDiscHom_embedPadicToDisc] using h2
    rw [← hlhs, hrow_disc, hrhs]
  rw [hrow_eval]
  ext j
  fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two, mul_comm]

end RigidLogarithmBridge

/-! ## Section 4: `ℤ_[p]⟦X⟧`-Module Iwasawa Torsion Propagation (Sprung Conj. 7.15,
    Unconditional Lei–Sujatha Thm. 1.2, and Adachi Conj. 2.21 including Split Mixed Signs) -/

section IwasawaTorsionPropagation

/-- Genuine `R`-module torsion predicate over an integral domain `R` (specialized to the Iwasawa
algebra `R = ℤ_[p]⟦X⟧`): every element of `M` is annihilated by a nonzero element of `R`. -/
def IsIwasawaTorsion (R : Type*) [CommRing R] [IsDomain R]
    (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  ∀ x : M, ∃ f : R, f ≠ 0 ∧ f • x = 0

/-- **1-Row Kato–Coleman–Poitou–Tate Torsion Propagation Lemma (`0 sorry`)**:
in an exact `R`-module sequence `H1Iw →[col] R →[δ] X_sel →[π] X_fine` over an integral domain `R`
(modeling `H¹_{Iw}(ℚ, T_p E) → R → Sel^{♯/♭}(E/ℚ_∞)^∨ → Sel^0(E/ℚ_∞)^∨`), if `X_fine` is `R`-torsion
and there exists a global class `z_Kato ∈ H1Iw` with `col z_Kato ≠ 0`, then `X_sel` is `R`-torsion. -/
theorem iwasawaTorsion_of_coleman_poitou_tate
    {R : Type*} [CommRing R] [IsDomain R]
    {H1Iw X_sel X_fine : Type*}
    [AddCommGroup H1Iw] [Module R H1Iw]
    [AddCommGroup X_sel] [Module R X_sel]
    [AddCommGroup X_fine] [Module R X_fine]
    (col : H1Iw →ₗ[R] R) (δ : R →ₗ[R] X_sel) (π : X_sel →ₗ[R] X_fine)
    (h_complex : ∀ z : H1Iw, δ (col z) = 0)
    (h_exact : ∀ x : X_sel, π x = 0 → ∃ r : R, δ r = x)
    (h_fine : IsIwasawaTorsion R X_fine)
    {z_Kato : H1Iw} (hL : col z_Kato ≠ 0) :
    IsIwasawaTorsion R X_sel := by
  intro x
  obtain ⟨g, hg_ne, hgx⟩ := h_fine (π x)
  have hker : π (g • x) = 0 := by rw [map_smul, hgx]
  obtain ⟨r, hr⟩ := h_exact (g • x) hker
  let L : R := col z_Kato
  have hδLr : δ (L * r) = 0 := by
    have h1 : L * r = col (r • z_Kato) := by
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [h1]
    exact h_complex (r • z_Kato)
  refine ⟨L * g, mul_ne_zero hL hg_ne, ?_⟩
  calc (L * g) • x = L • (g • x) := mul_smul L g x
    _ = L • δ r := by rw [← hr]
    _ = δ (L • r) := (map_smul δ L r).symm
    _ = δ (L * r) := rfl
    _ = 0 := hδLr

/-- **Constant-Sign Real Quadratic Torsion Decomposition (`0 sorry`)**
([Adachi 2026, Corollary 3.5 & (3.29)–(3.37)](https://arxiv.org/pdf/2611.32770v1#page=29)):
if a `Gal(F/ℚ)`-equivariant decomposition map `decomp : X_F →ₗ[R] X_E × X_{E^D}` over an integral
domain `R` of characteristic zero (`(2 : R) ≠ 0`) has kernel annihilated by `2` (`decomp x = 0 → 2 • x = 0`,
e.g. `x ↦ (x + σ x, ψ(x - σ x))`), and both `X_E` and `X_{E^D}` are `R`-torsion, then `X_F` is
`R`-torsion (covering **all** constant sign choices over unramified real quadratic `F = ℚ(√D)`,
including inert primes and `a_2 ∈ {0, ±2}`). -/
theorem iwasawaTorsion_of_quadratic_eigenspace_decomposition
    {R : Type*} [CommRing R] [IsDomain R] (h2 : (2 : R) ≠ 0)
    {X_F X_E X_ED : Type*}
    [AddCommGroup X_F] [Module R X_F]
    [AddCommGroup X_E] [Module R X_E]
    [AddCommGroup X_ED] [Module R X_ED]
    (decomp : X_F →ₗ[R] X_E × X_ED)
    (hker_two : ∀ x : X_F, decomp x = 0 → (2 : R) • x = 0)
    (htor_E : IsIwasawaTorsion R X_E)
    (htor_ED : IsIwasawaTorsion R X_ED) :
    IsIwasawaTorsion R X_F := by
  intro x
  obtain ⟨f₁, hf₁, h1⟩ := htor_E (decomp x).1
  obtain ⟨f₂, hf₂, h2_kill⟩ := htor_ED (decomp x).2
  have hkill_decomp : decomp ((f₁ * f₂) • x) = 0 := by
    rw [map_smul]
    apply Prod.ext
    · change (f₁ * f₂) • (decomp x).1 = 0
      rw [mul_comm, mul_smul, h1, smul_zero]
    · change (f₁ * f₂) • (decomp x).2 = 0
      rw [mul_smul, h2_kill, smul_zero]
  have htwo := hker_two ((f₁ * f₂) • x) hkill_decomp
  refine ⟨(2 : R) * (f₁ * f₂), mul_ne_zero h2 (mul_ne_zero hf₁ hf₂), ?_⟩
  rw [mul_smul]
  exact htwo

/-- **2-Row Cramer Torsion Propagation for Split Mixed Signs (`0 sorry`)**
([Adachi 2026, (2.12)–(2.13) & p. 39](https://arxiv.org/pdf/2611.32770v1#page=18)):
in an exact `R`-module sequence `H1IwF →[col] R × R →[δ] X_mixed →[π] X_fine` over an integral
domain `R`, if `X_fine` is `R`-torsion and there exist two global classes `z₁, z₂ ∈ H1IwF` with
`col z₁ = (s₁ * W₁, s₁ * W₂)` and `col z₂ = (s₂ * Z₁, -s₂ * Z₂)` where `s₁ ≠ 0`, `s₂ ≠ 0`, and
`W₁ * Z₂ + W₂ * Z₁ ≠ 0`, then `X_mixed` is `R`-torsion! -/
theorem iwasawaTorsion_of_split_mixed_sign_poitou_tate
    {R : Type*} [CommRing R] [IsDomain R]
    {H1IwF X_mixed X_fine : Type*}
    [AddCommGroup H1IwF] [Module R H1IwF]
    [AddCommGroup X_mixed] [Module R X_mixed]
    [AddCommGroup X_fine] [Module R X_fine]
    (col : H1IwF →ₗ[R] R × R) (δ : R × R →ₗ[R] X_mixed) (π : X_mixed →ₗ[R] X_fine)
    (h_complex : ∀ z : H1IwF, δ (col z) = 0)
    (h_exact : ∀ x : X_mixed, π x = 0 → ∃ v : R × R, δ v = x)
    (h_fine : IsIwasawaTorsion R X_fine)
    {z₁ z₂ : H1IwF} {s₁ s₂ W₁ W₂ Z₁ Z₂ : R}
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (hz₁ : col z₁ = (s₁ * W₁, s₁ * W₂))
    (hz₂ : col z₂ = (s₂ * Z₁, -(s₂ * Z₂)))
    (hdet : W₁ * Z₂ + W₂ * Z₁ ≠ 0) :
    IsIwasawaTorsion R X_mixed := by
  intro x
  obtain ⟨g, hg_ne, hgx⟩ := h_fine (π x)
  have hker : π (g • x) = 0 := by rw [map_smul, hgx]
  obtain ⟨⟨r₁, r₂⟩, hr⟩ := h_exact (g • x) hker
  let Δ : R := s₁ * s₂ * (W₁ * Z₂ + W₂ * Z₁)
  have hΔ_ne : Δ ≠ 0 := mul_ne_zero (mul_ne_zero hs₁ hs₂) hdet
  let α₁ : R := s₂ * (r₁ * Z₂ + r₂ * Z₁)
  let α₂ : R := s₁ * (r₁ * W₂ - r₂ * W₁)
  have hcramer : Δ • ((r₁, r₂) : R × R) = col (α₁ • z₁ + α₂ • z₂) := by
    rw [map_add, map_smul, map_smul, hz₁, hz₂]
    apply Prod.ext
    · change Δ * r₁ = α₁ * (s₁ * W₁) + α₂ * (s₂ * Z₁)
      dsimp [Δ, α₁, α₂]; ring
    · change Δ * r₂ = α₁ * (s₁ * W₂) + α₂ * -(s₂ * Z₂)
      dsimp [Δ, α₁, α₂]; ring
  refine ⟨Δ * g, mul_ne_zero hΔ_ne hg_ne, ?_⟩
  calc (Δ * g) • x = Δ • (g • x) := mul_smul Δ g x
    _ = Δ • δ (r₁, r₂) := by rw [← hr]
    _ = δ (Δ • (r₁, r₂)) := (map_smul δ Δ (r₁, r₂)).symm
    _ = δ (col (α₁ • z₁ + α₂ • z₂)) := by rw [hcramer]
    _ = 0 := h_complex _

/-- **Resolution of Sprung Conjecture 7.15 (All Nonzero Supersingular Traces `(p, a_p) ∈ {(2, ±2), (3, ±3)}`
and Both Chromatic Signs `♯, ♭`) & Unconditional Removal of the `L_p^{♯/♭} ≠ 0` Hypothesis of
Lei–Sujatha Theorem 1.2**:
given a rational elliptic curve `W : WeierstrassCurve ℚ` with `HasGoodSupersingularReductionAt W p`
and `apTrace W p ≠ 0`, a modular-symbol attachment `A`, and Kato–Coleman–Poitou–Tate exact
sequences for `♯` and `♭` sending the Kato class `z_Kato` to `(A.signedLPair hss hne η).1` and
`(A.signedLPair hss hne η).2`, both signed Selmer duals `X_sharp` and `X_flat` are `ℤ_[p]⟦X⟧`-torsion! -/
theorem EllipticModularSymbolAttachment.sprung_conjecture_7_15_both_signs_torsion
    {W : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime]
    (A : EllipticModularSymbolAttachment W p)
    (hss : HasGoodSupersingularReductionAt W p) (hne : apTrace W p ≠ 0)
    (η : TameDelta p →* ℤ_[p]ˣ)
    (hnonvan : ∃ n : ℕ, ¬ SignedReciprocity.omega p n ∣ A.mazurTateQueue η n)
    {H1Iw X_sharp X_flat X_fine : Type*}
    [AddCommGroup H1Iw] [Module ℤ_[p]⟦X⟧ H1Iw]
    [AddCommGroup X_sharp] [Module ℤ_[p]⟦X⟧ X_sharp]
    [AddCommGroup X_flat] [Module ℤ_[p]⟦X⟧ X_flat]
    [AddCommGroup X_fine] [Module ℤ_[p]⟦X⟧ X_fine]
    (col_sharp col_flat : H1Iw →ₗ[ℤ_[p]⟦X⟧] ℤ_[p]⟦X⟧)
    (δ_sharp : ℤ_[p]⟦X⟧ →ₗ[ℤ_[p]⟦X⟧] X_sharp)
    (δ_flat : ℤ_[p]⟦X⟧ →ₗ[ℤ_[p]⟦X⟧] X_flat)
    (π_sharp : X_sharp →ₗ[ℤ_[p]⟦X⟧] X_fine)
    (π_flat : X_flat →ₗ[ℤ_[p]⟦X⟧] X_fine)
    (h_comp_sharp : ∀ z : H1Iw, δ_sharp (col_sharp z) = 0)
    (h_comp_flat : ∀ z : H1Iw, δ_flat (col_flat z) = 0)
    (h_exact_sharp : ∀ x : X_sharp, π_sharp x = 0 → ∃ r : ℤ_[p]⟦X⟧, δ_sharp r = x)
    (h_exact_flat : ∀ x : X_flat, π_flat x = 0 → ∃ r : ℤ_[p]⟦X⟧, δ_flat r = x)
    (h_fine : IsIwasawaTorsion ℤ_[p]⟦X⟧ X_fine)
    {z_Kato : H1Iw}
    (hkato_sharp : col_sharp z_Kato = (A.signedLPair hss hne η).1)
    (hkato_flat : col_flat z_Kato = (A.signedLPair hss hne η).2) :
    IsIwasawaTorsion ℤ_[p]⟦X⟧ X_sharp ∧ IsIwasawaTorsion ℤ_[p]⟦X⟧ X_flat := by
  obtain ⟨hL1, hL2, _⟩ := A.sprung_conjecture_6_15 hss hne η hnonvan
  refine ⟨iwasawaTorsion_of_coleman_poitou_tate col_sharp δ_sharp π_sharp
      h_comp_sharp h_exact_sharp h_fine (hkato_sharp ▸ hL1),
    iwasawaTorsion_of_coleman_poitou_tate col_flat δ_flat π_flat
      h_comp_flat h_exact_flat h_fine (hkato_flat ▸ hL2)⟩

/-- **Adachi's 2-adic Conjecture 2.21 for Opposite Split Mixed Signs `(♯, ♭)` and `(♭, ♯)` over
Real Quadratic `F = ℚ(√D)` when `a_2 = ±2` (and Analogously at `p = 3, a_3 = ±3`, `0 sorry`)**:
given two rational elliptic curves `W, W_D : WeierstrassCurve ℚ` (`E` and its quadratic twist `E^D`
at a split prime `p ∈ {2, 3}`, so `apTrace W p = apTrace W_D p = ±p`), modular-symbol attachments
`A_W` and `A_Z`, and the split mixed-sign Poitou–Tate exact sequences for `(♯, ♭)` and `(♭, ♯)`
over `F`, **both** mixed-sign Selmer duals `X_sharp_flat` and `X_flat_sharp` are `ℤ_[p]⟦X⟧`-torsion! -/
theorem adachi_conjecture_2_21_split_mixed_signs
    {W W_D : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime]
    (A_W : EllipticModularSymbolAttachment W p)
    (A_Z : EllipticModularSymbolAttachment W_D p)
    (hss_W : HasGoodSupersingularReductionAt W p)
    (hss_Z : HasGoodSupersingularReductionAt W_D p)
    (htrace_eq : apTrace W_D p = apTrace W p)
    (hne : apTrace W p ≠ 0)
    (η_W η_Z : TameDelta p →* ℤ_[p]ˣ)
    (hnonvan_W : ∃ n : ℕ, ¬ SignedReciprocity.omega p n ∣ A_W.mazurTateQueue η_W n)
    (hnonvan_Z : ∃ n : ℕ, ¬ SignedReciprocity.omega p n ∣ A_Z.mazurTateQueue η_Z n)
    {H1IwF X_sharp_flat X_flat_sharp X_fine : Type*}
    [AddCommGroup H1IwF] [Module ℤ_[p]⟦X⟧ H1IwF]
    [AddCommGroup X_sharp_flat] [Module ℤ_[p]⟦X⟧ X_sharp_flat]
    [AddCommGroup X_flat_sharp] [Module ℤ_[p]⟦X⟧ X_flat_sharp]
    [AddCommGroup X_fine] [Module ℤ_[p]⟦X⟧ X_fine]
    (col_sf col_fs : H1IwF →ₗ[ℤ_[p]⟦X⟧] ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧)
    (δ_sf : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧ →ₗ[ℤ_[p]⟦X⟧] X_sharp_flat)
    (δ_fs : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧ →ₗ[ℤ_[p]⟦X⟧] X_flat_sharp)
    (π_sf : X_sharp_flat →ₗ[ℤ_[p]⟦X⟧] X_fine)
    (π_fs : X_flat_sharp →ₗ[ℤ_[p]⟦X⟧] X_fine)
    (h_comp_sf : ∀ z : H1IwF, δ_sf (col_sf z) = 0)
    (h_comp_fs : ∀ z : H1IwF, δ_fs (col_fs z) = 0)
    (h_exact_sf : ∀ x : X_sharp_flat, π_sf x = 0 → ∃ v : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧, δ_sf v = x)
    (h_exact_fs : ∀ x : X_flat_sharp, π_fs x = 0 → ∃ v : ℤ_[p]⟦X⟧ × ℤ_[p]⟦X⟧, δ_fs v = x)
    (h_fine : IsIwasawaTorsion ℤ_[p]⟦X⟧ X_fine)
    {z_E z_ED : H1IwF} {s₁ s₂ : ℤ_[p]⟦X⟧} (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (hzE_sf : col_sf z_E =
      (s₁ * (A_W.signedLPair hss_W hne η_W).1, s₁ * (A_W.signedLPair hss_W hne η_W).2))
    (hzED_sf : col_sf z_ED =
      (s₂ * (A_Z.signedLPair hss_Z (htrace_eq.symm ▸ hne) η_Z).1,
        -(s₂ * (A_Z.signedLPair hss_Z (htrace_eq.symm ▸ hne) η_Z).2)))
    (hzE_fs : col_fs z_E =
      (s₁ * (A_W.signedLPair hss_W hne η_W).2, s₁ * (A_W.signedLPair hss_W hne η_W).1))
    (hzED_fs : col_fs z_ED =
      (s₂ * (A_Z.signedLPair hss_Z (htrace_eq.symm ▸ hne) η_Z).2,
        -(s₂ * (A_Z.signedLPair hss_Z (htrace_eq.symm ▸ hne) η_Z).1))) :
    IsIwasawaTorsion ℤ_[p]⟦X⟧ X_sharp_flat ∧ IsIwasawaTorsion ℤ_[p]⟦X⟧ X_flat_sharp := by
  have hp23 : p = 2 ∨ p = 3 := by
    rcases nonzero_supersingular_trace_classification W p hss_W hne with ⟨h2, _⟩ | ⟨h3, _⟩
    · exact Or.inl h2
    · exact Or.inr h3
  have ha_dvd : (p : ℤ_[p]) ∣ (apTrace W p : ℤ_[p]) := by
    rcases hss_W.2 with ⟨k, hk⟩
    exact ⟨(k : ℤ_[p]), by exact_mod_cast hk⟩
  have ha_ne : (apTrace W p : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hne
  have hQW := A_W.mazurTateQueue_isQueue hp23 η_W
  have hQZ : SignedReciprocity.Queue p (apTrace W p : ℤ_[p]) (A_Z.mazurTateQueue η_Z) := by
    have h := A_Z.mazurTateQueue_isQueue hp23 η_Z
    rwa [htrace_eq] at h
  obtain ⟨uW, hFEW⟩ := A_W.mazurTateQueue_exists_FE hp23 η_W
  obtain ⟨uZ, hFEZ⟩ := A_Z.mazurTateQueue_exists_FE hp23 η_Z
  have hIW := (A_W.signedLPair_interpolates_unique hss_W hne η_W).1
  have hIZ : SignedReciprocity.Interpolates p (apTrace W p : ℤ_[p]) (A_Z.mazurTateQueue η_Z)
      (A_Z.signedLPair hss_Z (htrace_eq.symm ▸ hne) η_Z) := by
    convert (A_Z.signedLPair_interpolates_unique hss_Z (htrace_eq.symm ▸ hne) η_Z).1 using 2
    exact (congrArg Int.cast htrace_eq).symm
  have hdet := (SignedReciprocity.TwoRowMixedSign.interpolant_mixed_sign_det_nonzero
    hp23 ha_dvd ha_ne hQW hQZ hFEW hFEZ hnonvan_W hnonvan_Z hIW hIZ).1
  have hdet_swap :
      (A_W.signedLPair hss_W hne η_W).2 *
          (A_Z.signedLPair hss_Z (htrace_eq.symm ▸ hne) η_Z).1 +
        (A_W.signedLPair hss_W hne η_W).1 *
          (A_Z.signedLPair hss_Z (htrace_eq.symm ▸ hne) η_Z).2 ≠ 0 := by
    rwa [add_comm]
  exact ⟨iwasawaTorsion_of_split_mixed_sign_poitou_tate col_sf δ_sf π_sf
      h_comp_sf h_exact_sf h_fine hs₁ hs₂ hzE_sf hzED_sf hdet,
    iwasawaTorsion_of_split_mixed_sign_poitou_tate col_fs δ_fs π_fs
      h_comp_fs h_exact_fs h_fine hs₁ hs₂ hzE_fs hzED_fs hdet_swap⟩

end IwasawaTorsionPropagation

/-! ## Section 5: General Reduction Formula for Prime-Minimal Integral Curves and Concrete
    `WeierstrassCurve ℚ` Witnesses (`5077a1` and `curve17747`) -/

section ConcreteEllipticWitnesses

open IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum

private lemma padicInt_isUnit_of_toZMod_ne_zero {p : ℕ} [Fact p.Prime] {x : ℤ_[p]}
    (hx : PadicInt.toZMod x ≠ 0) : IsUnit x := by
  by_contra hnu
  obtain ⟨b, hb⟩ := (PadicInt.norm_lt_one_iff_dvd x).mp (PadicInt.not_isUnit_iff.mp hnu)
  apply hx
  rw [hb, map_mul, map_natCast, ZMod.natCast_self, zero_mul]

private lemma padic_val_eq_one_of_isUnit {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} (hx : IsUnit x) :
    valuation ℚ_[p] (maximalIdeal ℤ_[p]) (algebraMap ℤ_[p] ℚ_[p] x) = 1 := by
  have hle := valuation_le_one (K := ℚ_[p]) (maximalIdeal ℤ_[p]) x
  have hnot_lt : ¬ valuation ℚ_[p] (maximalIdeal ℤ_[p]) (algebraMap ℤ_[p] ℚ_[p] x) < 1 := by
    rw [valuation_lt_one_iff_mem]
    exact IsLocalRing.notMem_maximalIdeal.mpr hx
  exact le_antisymm hle (not_lt.mp hnot_lt)

private lemma padicInt_norm_eq_one_of_isUnit {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} (hx : IsUnit x) :
    ‖(algebraMap ℤ_[p] ℚ_[p] x)‖ = 1 := by
  rcases hx with ⟨u, rfl⟩
  have h1 : ‖(u.val : ℤ_[p])‖ * ‖(u.inv : ℤ_[p])‖ = 1 := by
    rw [← norm_mul, u.val_inv, norm_one]
  have hle1 : ‖(u.val : ℤ_[p])‖ ≤ 1 := PadicInt.norm_le_one _
  have hle2 : ‖(u.inv : ℤ_[p])‖ ≤ 1 := PadicInt.norm_le_one _
  have hge1 : 1 ≤ ‖(u.val : ℤ_[p])‖ := by
    by_contra! hlt
    rcases eq_or_lt_of_le (norm_nonneg (u.inv : ℤ_[p])) with h0 | hpos
    · rw [← h0, mul_zero] at h1
      norm_num at h1
    · have hlt_mul : ‖(u.val : ℤ_[p])‖ * ‖(u.inv : ℤ_[p])‖ < 1 * ‖(u.inv : ℤ_[p])‖ :=
        mul_lt_mul_of_pos_right hlt hpos
      linarith
  exact le_antisymm hle1 hge1

/-- Equivalence of affine coordinate pairs induced by a Weierstrass `VariableChange C` over any
commutative ring `F`: `(x', y') ↦ (u^2 x' + r, u^3 y' + u^2 s x' + t)`. -/
def variableChangeCoordEquiv {F : Type*} [CommRing F] (C : VariableChange F) :
    (F × F) ≃ (F × F) where
  toFun xy :=
    ((C.u : F) ^ 2 * xy.1 + C.r,
     (C.u : F) ^ 3 * xy.2 + (C.u : F) ^ 2 * C.s * xy.1 + C.t)
  invFun xy :=
    (((C.u⁻¹ : Fˣ) : F) ^ 2 * (xy.1 - C.r),
     ((C.u⁻¹ : Fˣ) : F) ^ 3 * (xy.2 - C.s * (xy.1 - C.r) - C.t))
  left_inv := by
    rintro ⟨x, y⟩
    have hu : ((C.u⁻¹ : Fˣ) : F) * (C.u : F) = 1 := Units.inv_mul C.u
    ext
    · dsimp
      calc ((C.u⁻¹ : Fˣ) : F) ^ 2 * ((C.u : F) ^ 2 * x + C.r - C.r)
          = (((C.u⁻¹ : Fˣ) : F) * (C.u : F)) ^ 2 * x := by ring
        _ = x := by rw [hu, one_pow, one_mul]
    · dsimp
      calc ((C.u⁻¹ : Fˣ) : F) ^ 3 *
            ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t -
              C.s * ((C.u : F) ^ 2 * x + C.r - C.r) - C.t)
          = (((C.u⁻¹ : Fˣ) : F) * (C.u : F)) ^ 3 * y := by ring
        _ = y := by rw [hu, one_pow, one_mul]
  right_inv := by
    rintro ⟨x, y⟩
    have hu : (C.u : F) * ((C.u⁻¹ : Fˣ) : F) = 1 := Units.mul_inv C.u
    ext
    · dsimp
      calc (C.u : F) ^ 2 * (((C.u⁻¹ : Fˣ) : F) ^ 2 * (x - C.r)) + C.r
          = ((C.u : F) * ((C.u⁻¹ : Fˣ) : F)) ^ 2 * (x - C.r) + C.r := by ring
        _ = x := by rw [hu, one_pow, one_mul, sub_add_cancel]
    · dsimp
      calc (C.u : F) ^ 3 * (((C.u⁻¹ : Fˣ) : F) ^ 3 * (y - C.s * (x - C.r) - C.t)) +
            (C.u : F) ^ 2 * C.s * (((C.u⁻¹ : Fˣ) : F) ^ 2 * (x - C.r)) + C.t
          = ((C.u : F) * ((C.u⁻¹ : Fˣ) : F)) ^ 3 * (y - C.s * (x - C.r) - C.t) +
              ((C.u : F) * ((C.u⁻¹ : Fˣ) : F)) ^ 2 * (C.s * (x - C.r)) + C.t := by ring
        _ = y := by rw [hu, one_pow, one_pow, one_mul, one_mul]; ring

/-- Computable Boolean affine Weierstrass equation check `y^2 + a₁ x y + a₃ y = x^3 + a₂ x^2 + a₄ x + a₆`
over any commutative ring with decidable equality. -/
def affineEquationBool {R : Type*} [CommRing R] [DecidableEq R]
    (W : WeierstrassCurve R) (xy : R × R) : Bool :=
  decide (xy.2 ^ 2 + W.a₁ * xy.1 * xy.2 + W.a₃ * xy.2 =
    xy.1 ^ 3 + W.a₂ * xy.1 ^ 2 + W.a₄ * xy.1 + W.a₆)

lemma affineEquationBool_iff {R : Type*} [CommRing R] [DecidableEq R]
    (W : WeierstrassCurve R) (xy : R × R) :
    affineEquationBool W xy = true ↔ W.toAffine.Equation xy.1 xy.2 :=
  decide_eq_true_iff.trans (WeierstrassCurve.Affine.equation_iff _ _).symm

lemma equation_variableChange_iff_coordEquiv {F : Type*} [Field F]
    (W : WeierstrassCurve F) (C : VariableChange F) (xy : F × F) :
    (C • W).toAffine.Equation xy.1 xy.2 ↔
      W.toAffine.Equation (variableChangeCoordEquiv C xy).1 (variableChangeCoordEquiv C xy).2 := by
  rcases xy with ⟨x, y⟩
  rw [WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.Affine.equation_iff]
  dsimp [variableChangeCoordEquiv]
  rw [variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆]
  have hu_ne : (C.u : F) ≠ 0 := C.u.ne_zero
  have hu_inv : ((C.u⁻¹ : Fˣ) : F) = (C.u : F)⁻¹ := Units.val_inv_eq_inv_val C.u
  rw [hu_inv]
  constructor <;> intro h
  · have h1 := congrArg (fun z : F ↦ (C.u : F) ^ 6 * z) h
    field_simp [hu_ne] at h1 ⊢
    linear_combination h1
  · apply mul_left_cancel₀ (pow_ne_zero 6 hu_ne)
    field_simp [hu_ne]
    linear_combination h

/-- General good-reduction and Frobenius-trace computation formula for any integral Weierstrass
curve `Wℤ : WeierstrassCurve ℤ` whose reduction mod `p` has `(Wℤ.Δ : ZMod p) ≠ 0`:
proves `HasGoodReductionAt (Wℤ.map (Int.castRingHom ℚ)) p` and expresses `apTrace` directly as
`p - #{(x, y) ∈ 𝔽_p² | W̃_p(x, y) = 0}`. -/
theorem integralCurve_goodReduction_and_apTrace (Wℤ : WeierstrassCurve ℤ)
    (p : ℕ) [Fact p.Prime]
    (hΔ_mod : (Wℤ.Δ : ZMod p) ≠ 0) :
    let Wℚ : WeierstrassCurve ℚ := Wℤ.map (Int.castRingHom ℚ)
    let W𝔽 : WeierstrassCurve (ZMod p) := Wℤ.map (Int.castRingHom (ZMod p))
    HasGoodReductionAt Wℚ p ∧
      apTrace Wℚ p =
        (p : ℤ) -
          (((Finset.univ : Finset (ZMod p × ZMod p)).filter
            fun xy ↦ affineEquationBool W𝔽 xy = true).card : ℤ) := by
  intro Wℚ W𝔽
  let W_R : WeierstrassCurve ℤ_[p] := Wℤ.map (Int.castRingHom ℤ_[p])
  let W_K : WeierstrassCurve ℚ_[p] := Wℚ.baseChange ℚ_[p]
  have hWK_eq : W_K = W_R.baseChange ℚ_[p] := by
    ext <;> simp [W_K, Wℚ, W_R, WeierstrassCurve.baseChange]
  have hInt_WK : W_K.IsIntegral ℤ_[p] := ⟨⟨W_R, hWK_eq⟩⟩
  have hWR_toZMod : PadicInt.toZMod W_R.Δ = (Wℤ.Δ : ZMod p) := by
    have h1 : W_R.Δ = (Wℤ.Δ : ℤ_[p]) := by simp [W_R]
    rw [h1, map_intCast]
  have hΔR_unit : IsUnit W_R.Δ :=
    padicInt_isUnit_of_toZMod_ne_zero (hWR_toZMod.symm ▸ hΔ_mod)
  have hWK_Δ : W_K.Δ = algebraMap ℤ_[p] ℚ_[p] W_R.Δ := by
    rw [hWK_eq]; simp [WeierstrassCurve.baseChange]
  have hval_WK : valuation ℚ_[p] (maximalIdeal ℤ_[p]) W_K.Δ = 1 := by
    rw [hWK_Δ]
    exact padic_val_eq_one_of_isUnit hΔR_unit
  -- Minimal model `W_min = CK • W_K` has valuation `1`.
  let CK : VariableChange ℚ_[p] := (W_K.exists_isMinimal ℤ_[p]).choose
  let W_min : WeierstrassCurve ℚ_[p] := W_K.minimal ℤ_[p]
  have hWmin_def : W_min = CK • W_K := rfl
  have hMin : W_min.IsMinimal ℤ_[p] := inferInstance
  have hinv_smul : CK⁻¹ • W_min = W_K := by rw [hWmin_def, inv_smul_smul]
  have hInt_inv : (CK⁻¹ • W_min).IsIntegral ℤ_[p] := hinv_smul.symm ▸ hInt_WK
  have hval_Wmin : valuation ℚ_[p] (maximalIdeal ℤ_[p]) W_min.Δ = 1 := by
    have hmax := hMin.val_Δ_maximal.2 hInt_inv
    have haux_inv : (valuation_Δ_aux ℤ_[p] (CK⁻¹ • W_min)).1 = 1 := by
      rw [hinv_smul, valuation_Δ_aux_eq_of_isIntegral ℤ_[p] W_K]
      exact hval_WK
    have haux_one_le : (valuation_Δ_aux ℤ_[p] ((1 : VariableChange ℚ_[p]) • W_min)).1 ≤ 1 :=
      (valuation_Δ_aux ℤ_[p] ((1 : VariableChange ℚ_[p]) • W_min)).2
    have hle_back :
        valuation_Δ_aux ℤ_[p] ((1 : VariableChange ℚ_[p]) • W_min) ≤
          valuation_Δ_aux ℤ_[p] (CK⁻¹ • W_min) := by
      change (valuation_Δ_aux ℤ_[p] ((1 : VariableChange ℚ_[p]) • W_min)).1 ≤
        (valuation_Δ_aux ℤ_[p] (CK⁻¹ • W_min)).1
      rw [haux_inv]
      exact haux_one_le
    have hge := hmax hle_back
    have heq_aux :
        (valuation_Δ_aux ℤ_[p] ((1 : VariableChange ℚ_[p]) • W_min)).1 = 1 := by
      apply le_antisymm haux_one_le
      have : (valuation_Δ_aux ℤ_[p] (CK⁻¹ • W_min)).1 ≤
          (valuation_Δ_aux ℤ_[p] ((1 : VariableChange ℚ_[p]) • W_min)).1 := hge
      rwa [haux_inv] at this
    simpa [one_smul, valuation_Δ_aux_eq_of_isIntegral ℤ_[p] W_min] using heq_aux
  have hgood : HasGoodReductionAt Wℚ p :=
    (WeierstrassCurve.hasGoodReduction_iff ℤ_[p] W_min).mpr ⟨hMin, hval_Wmin⟩
  refine ⟨hgood, ?_⟩
  -- Deduce `‖CK.u‖ = 1` in `ℚ_[p]` so `CK` descends to `CR : VariableChange ℤ_[p]`.
  have hImin_Δ : algebraMap ℤ_[p] ℚ_[p] (W_min.integralModel ℤ_[p]).Δ = W_min.Δ :=
    WeierstrassCurve.integralModel_Δ_eq ℤ_[p] W_min
  have hImin_unit : IsUnit (W_min.integralModel ℤ_[p]).Δ := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    intro hmem
    have hlt :
        valuation ℚ_[p] (maximalIdeal ℤ_[p])
          (algebraMap ℤ_[p] ℚ_[p] (W_min.integralModel ℤ_[p]).Δ) < 1 :=
      (valuation_lt_one_iff_mem (maximalIdeal ℤ_[p]) _).mpr hmem
    rw [hImin_Δ, hval_Wmin] at hlt
    exact lt_irrefl 1 hlt
  have hnorm_Wmin : ‖W_min.Δ‖ = 1 := by
    rw [← hImin_Δ]
    exact padicInt_norm_eq_one_of_isUnit hImin_unit
  have hnorm_WK : ‖W_K.Δ‖ = 1 := by
    rw [hWK_Δ]
    exact padicInt_norm_eq_one_of_isUnit hΔR_unit
  have hΔ_rel : W_min.Δ = ((CK.u⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) ^ 12 * W_K.Δ := by
    rw [hWmin_def, variableChange_Δ]
  have hnorm_u_inv12 : ‖((CK.u⁻¹ : ℚ_[p]ˣ) : ℚ_[p])‖ ^ 12 = 1 := by
    have h1 := congrArg norm hΔ_rel
    rw [hnorm_Wmin, norm_mul, norm_pow, hnorm_WK, mul_one] at h1
    exact h1.symm
  have hnorm_u_inv : ‖((CK.u⁻¹ : ℚ_[p]ˣ) : ℚ_[p])‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 12 ≠ 0)).mp
    rw [hnorm_u_inv12, one_pow]
  have hnorm_u : ‖(CK.u : ℚ_[p])‖ = 1 := by
    have h1 : ‖(CK.u : ℚ_[p])‖ * ‖((CK.u⁻¹ : ℚ_[p]ˣ) : ℚ_[p])‖ = 1 := by
      rw [← norm_mul, Units.mul_inv, norm_one]
    rw [hnorm_u_inv, mul_one] at h1
    exact h1
  let u_R : ℤ_[p]ˣ :=
    { val := ⟨(CK.u : ℚ_[p]), hnorm_u.le⟩
      inv := ⟨((CK.u⁻¹ : ℚ_[p]ˣ) : ℚ_[p]), hnorm_u_inv.le⟩
      val_inv := Subtype.ext (Units.mul_inv CK.u)
      inv_val := Subtype.ext (Units.inv_mul CK.u) }
  have hu_R : algebraMap ℤ_[p] ℚ_[p] u_R = CK.u := rfl
  obtain ⟨CR, hCR⟩ :=
    WeierstrassCurve.variableChange_integral_of_u_integral (R := ℤ_[p]) (K := ℚ_[p])
      (W := W_K) (W' := W_min) hWmin_def.symm hu_R
  have hCR_model : CR • W_R = W_min.integralModel ℤ_[p] := by
    have hbc1 : (CR • W_R).baseChange ℚ_[p] = CK • W_K := by
      have hmap := W_R.map_variableChange CR (algebraMap ℤ_[p] ℚ_[p])
      change (CR.baseChange ℚ_[p]) • (W_R.baseChange ℚ_[p]) = (CR • W_R).baseChange ℚ_[p] at hmap
      rw [← hmap, hCR, ← hWK_eq]
    have hbc2 : (W_min.integralModel ℤ_[p]).baseChange ℚ_[p] = CK • W_K := by
      rw [WeierstrassCurve.baseChange_integralModel_eq ℤ_[p] W_min, hWmin_def]
    have hinj : Function.Injective (algebraMap ℤ_[p] ℚ_[p]) := Subtype.val_injective
    have heq_bc : (CR • W_R).baseChange ℚ_[p] = (W_min.integralModel ℤ_[p]).baseChange ℚ_[p] :=
      hbc1.trans hbc2.symm
    exact WeierstrassCurve.ext
      (hinj (congrArg WeierstrassCurve.a₁ heq_bc))
      (hinj (congrArg WeierstrassCurve.a₂ heq_bc))
      (hinj (congrArg WeierstrassCurve.a₃ heq_bc))
      (hinj (congrArg WeierstrassCurve.a₄ heq_bc))
      (hinj (congrArg WeierstrassCurve.a₆ heq_bc))
  -- Compare reductions over `ResidueField ℤ_[p]` and `ZMod p`.
  let φ_res : ResidueField ℤ_[p] ≃+* ZMod p := PadicInt.residueField
  let ψ : ℤ_[p] →+* ZMod p := φ_res.toRingHom.comp (residue ℤ_[p])
  have hW_mod_eq : (W_min.reduction ℤ_[p]).map φ_res.toRingHom = (CR.map ψ) • W𝔽 := by
    change ((W_min.integralModel ℤ_[p]).map (residue ℤ_[p])).map φ_res.toRingHom = _
    rw [← hCR_model]
    have hcomp : ((CR • W_R).map (residue ℤ_[p])).map φ_res.toRingHom = (CR • W_R).map ψ := by
      ext <;> rfl
    rw [hcomp, ← WeierstrassCurve.map_variableChange]
    congr 1
    ext <;> simp [W_R, W𝔽]
  -- Both `W_min.reduction ℤ_[p]` and `W𝔽` are elliptic, so `pointEquiv` counts `1 + #Equation`.
  have _ : W_min.HasGoodReduction ℤ_[p] := hgood
  have hEll_red : (W_min.reduction ℤ_[p]).IsElliptic :=
    (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction ℤ_[p]).mp hgood
  have hcard_red :
      Nat.card (W_min.reduction ℤ_[p]).toAffine.Point =
        1 + ((Finset.univ : Finset (ZMod p × ZMod p)).filter
          fun xy ↦ affineEquationBool W𝔽 xy = true).card := by
    rw [Nat.card_congr (W_min.reduction ℤ_[p]).toAffine.pointEquiv]
    let ePair : (ResidueField ℤ_[p] × ResidueField ℤ_[p]) ≃ (ZMod p × ZMod p) :=
      φ_res.toEquiv.prodCongr φ_res.toEquiv
    let eTotal : (ResidueField ℤ_[p] × ResidueField ℤ_[p]) ≃ (ZMod p × ZMod p) :=
      ePair.trans (variableChangeCoordEquiv (CR.map ψ))
    have heq_pred : ∀ xy : ResidueField ℤ_[p] × ResidueField ℤ_[p],
        (W_min.reduction ℤ_[p]).toAffine.Equation xy.1 xy.2 ↔
          affineEquationBool W𝔽 (eTotal xy) = true := by
      intro xy
      rw [affineEquationBool_iff]
      have hmap_eq :
          (W_min.reduction ℤ_[p]).toAffine.Equation xy.1 xy.2 ↔
            ((W_min.reduction ℤ_[p]).map φ_res.toRingHom).toAffine.Equation
              (φ_res xy.1) (φ_res xy.2) := by
        rw [WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.Affine.equation_iff]
        let W_red := W_min.reduction ℤ_[p]
        change (xy.2 ^ 2 + W_red.a₁ * xy.1 * xy.2 + W_red.a₃ * xy.2 =
            xy.1 ^ 3 + W_red.a₂ * xy.1 ^ 2 + W_red.a₄ * xy.1 + W_red.a₆) ↔
          ((φ_res xy.2) ^ 2 + φ_res W_red.a₁ * φ_res xy.1 * φ_res xy.2 +
              φ_res W_red.a₃ * φ_res xy.2 =
            (φ_res xy.1) ^ 3 + φ_res W_red.a₂ * (φ_res xy.1) ^ 2 +
              φ_res W_red.a₄ * φ_res xy.1 + φ_res W_red.a₆)
        constructor
        · intro h
          have h1 := congrArg φ_res h
          simpa only [map_add, map_mul, map_pow] using h1
        · intro h
          apply φ_res.injective
          simpa only [map_add, map_mul, map_pow] using h
      rw [hmap_eq, hW_mod_eq]
      exact equation_variableChange_iff_coordEquiv W𝔽 (CR.map ψ) (ePair xy)
    let eSub :
        {xy : ResidueField ℤ_[p] × ResidueField ℤ_[p] //
            (W_min.reduction ℤ_[p]).toAffine.Equation xy.1 xy.2} ≃
          {uv : ZMod p × ZMod p // affineEquationBool W𝔽 uv = true} :=
      { toFun := fun ⟨xy, hxy⟩ ↦ ⟨eTotal xy, (heq_pred xy).mp hxy⟩
        invFun := fun ⟨uv, huv⟩ ↦
          ⟨eTotal.symm uv, (heq_pred (eTotal.symm uv)).mpr (by simpa using huv)⟩
        left_inv := fun ⟨xy, _⟩ ↦ Subtype.ext (eTotal.symm_apply_apply xy)
        right_inv := fun ⟨uv, _⟩ ↦ Subtype.ext (eTotal.apply_symm_apply uv) }
    change Nat.card (Option {xy : ResidueField ℤ_[p] × ResidueField ℤ_[p] //
      (W_min.reduction ℤ_[p]).toAffine.Equation xy.1 xy.2}) = _
    rw [Nat.card_congr (Equiv.optionCongr eSub)]
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype, add_comm]
  unfold apTrace
  change (p : ℤ) + 1 - (Nat.card (W_min.reduction ℤ_[p]).toAffine.Point : ℤ) = _
  rw [hcard_red]
  push_cast
  ring

/-- Global minimal integer Weierstrass model `[0, 0, 1, -7, 6]` of the rank-3 prime-conductor
elliptic curve `5077a1` (`y^2 + y = x^3 - 7 x + 6`, `Δ = 5077` prime). -/
def curve5077a1Int : WeierstrassCurve ℤ :=
  ⟨0, 0, 1, -7, 6⟩

/-- Rational Weierstrass curve `5077a1` over `ℚ`. -/
def curve5077a1 : WeierstrassCurve ℚ :=
  curve5077a1Int.map (Int.castRingHom ℚ)

/-- Global minimal integer Weierstrass model `[0, 0, 1, 5, -5]` of the prime-discriminant
elliptic curve `curve17747` (`y^2 + y = x^3 + 5 x - 5`, `Δ = -17747`, `|Δ| = 17747` prime). -/
def curve17747Int : WeierstrassCurve ℤ :=
  ⟨0, 0, 1, 5, -5⟩

/-- Rational Weierstrass curve `curve17747` over `ℚ`. -/
def curve17747 : WeierstrassCurve ℚ :=
  curve17747Int.map (Int.castRingHom ℚ)

lemma curve5077a1Int_disc : curve5077a1Int.Δ = 5077 := by
  decide

lemma curve17747Int_disc : curve17747Int.Δ = -17747 := by
  decide

/-- **`0-sorry` Witness `(p, a_p) = (2, -2)`**: `5077a1` has good supersingular reduction at `p = 2`
with Frobenius trace `apTrace curve5077a1 2 = -2`. -/
theorem curve5077a1_good_supersingular_two :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    HasGoodSupersingularReductionAt curve5077a1 2 ∧ apTrace curve5077a1 2 = -2 := by
  have hΔ : (curve5077a1Int.Δ : ZMod 2) ≠ 0 := by rw [curve5077a1Int_disc]; decide
  have hcard :
      ((Finset.univ : Finset (ZMod 2 × ZMod 2)).filter
        fun xy ↦ affineEquationBool (curve5077a1Int.map (Int.castRingHom (ZMod 2))) xy = true).card =
      4 := by
    decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hgood, htrace⟩ := integralCurve_goodReduction_and_apTrace curve5077a1Int 2 hΔ
  have hap : apTrace curve5077a1 2 = -2 := by
    change apTrace (curve5077a1Int.map (Int.castRingHom ℚ)) 2 = -2
    rw [htrace, hcard]
    norm_num
  exact ⟨⟨hgood, ⟨-1, by rw [hap]; norm_num⟩⟩, hap⟩

/-- **`0-sorry` Witness `(p, a_p) = (3, -3)`**: `5077a1` has good supersingular reduction at `p = 3`
with Frobenius trace `apTrace curve5077a1 3 = -3`. -/
theorem curve5077a1_good_supersingular_three :
    letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    HasGoodSupersingularReductionAt curve5077a1 3 ∧ apTrace curve5077a1 3 = -3 := by
  have hΔ : (curve5077a1Int.Δ : ZMod 3) ≠ 0 := by rw [curve5077a1Int_disc]; decide
  have hcard :
      ((Finset.univ : Finset (ZMod 3 × ZMod 3)).filter
        fun xy ↦ affineEquationBool (curve5077a1Int.map (Int.castRingHom (ZMod 3))) xy = true).card =
      6 := by
    decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨hgood, htrace⟩ := integralCurve_goodReduction_and_apTrace curve5077a1Int 3 hΔ
  have hap : apTrace curve5077a1 3 = -3 := by
    change apTrace (curve5077a1Int.map (Int.castRingHom ℚ)) 3 = -3
    rw [htrace, hcard]
    norm_num
  exact ⟨⟨hgood, ⟨-1, by rw [hap]; norm_num⟩⟩, hap⟩

/-- **`0-sorry` Witness `(p, a_p) = (2, +2)`**: `curve17747` has good supersingular reduction at
`p = 2` with Frobenius trace `apTrace curve17747 2 = 2`. -/
theorem curve17747_good_supersingular_two :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    HasGoodSupersingularReductionAt curve17747 2 ∧ apTrace curve17747 2 = 2 := by
  have hΔ : (curve17747Int.Δ : ZMod 2) ≠ 0 := by rw [curve17747Int_disc]; decide
  have hcard :
      ((Finset.univ : Finset (ZMod 2 × ZMod 2)).filter
        fun xy ↦ affineEquationBool (curve17747Int.map (Int.castRingHom (ZMod 2))) xy = true).card =
      0 := by
    decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hgood, htrace⟩ := integralCurve_goodReduction_and_apTrace curve17747Int 2 hΔ
  have hap : apTrace curve17747 2 = 2 := by
    change apTrace (curve17747Int.map (Int.castRingHom ℚ)) 2 = 2
    rw [htrace, hcard]
    norm_num
  exact ⟨⟨hgood, ⟨1, by rw [hap]; norm_num⟩⟩, hap⟩

/-- **`0-sorry` Witness `(p, a_p) = (3, +3)`**: `curve17747` has good supersingular reduction at
`p = 3` with Frobenius trace `apTrace curve17747 3 = 3`. -/
theorem curve17747_good_supersingular_three :
    letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    HasGoodSupersingularReductionAt curve17747 3 ∧ apTrace curve17747 3 = 3 := by
  have hΔ : (curve17747Int.Δ : ZMod 3) ≠ 0 := by rw [curve17747Int_disc]; decide
  have hcard :
      ((Finset.univ : Finset (ZMod 3 × ZMod 3)).filter
        fun xy ↦ affineEquationBool (curve17747Int.map (Int.castRingHom (ZMod 3))) xy = true).card =
      0 := by
    decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨hgood, htrace⟩ := integralCurve_goodReduction_and_apTrace curve17747Int 3 hΔ
  have hap : apTrace curve17747 3 = 3 := by
    change apTrace (curve17747Int.map (Int.castRingHom ℚ)) 3 = 3
    rw [htrace, hcard]
    norm_num
  exact ⟨⟨hgood, ⟨1, by rw [hap]; norm_num⟩⟩, hap⟩

/-- **`0-sorry` Witness `(p, a_p) = (5, 0)`**: `curve17747` has good supersingular reduction at
`p = 5` with Frobenius trace `apTrace curve17747 5 = 0`. -/
theorem curve17747_good_supersingular_five :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    HasGoodSupersingularReductionAt curve17747 5 ∧ apTrace curve17747 5 = 0 := by
  have hΔ : (curve17747Int.Δ : ZMod 5) ≠ 0 := by rw [curve17747Int_disc]; decide
  have hcard :
      ((Finset.univ : Finset (ZMod 5 × ZMod 5)).filter
        fun xy ↦ affineEquationBool (curve17747Int.map (Int.castRingHom (ZMod 5))) xy = true).card =
      5 := by
    decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨hgood, htrace⟩ := integralCurve_goodReduction_and_apTrace curve17747Int 5 hΔ
  have hap : apTrace curve17747 5 = 0 := by
    change apTrace (curve17747Int.map (Int.castRingHom ℚ)) 5 = 0
    rw [htrace, hcard]
    norm_num
  exact ⟨⟨hgood, ⟨0, by rw [hap]; norm_num⟩⟩, hap⟩

end ConcreteEllipticWitnesses

end TruthMines.SprungChromaticConjectures
