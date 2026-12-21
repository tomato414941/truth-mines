module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TruthMines.RMQuarticDivisibility.LocalDivisibility

/-!
# Resolution of Saller Conjecture 6.10 and Unconditional Twisted-Secant Bounds Across All Lattices

K. Saller (*The semiregularity step in Markman's approach to Weil classes for quartic CM fields*,
`DOI: 10.5281/zenodo.23682740`, October 2026, Section 6) introduced the quartic invariant
`Π(c) = (ϖ² / 4) det ε(c)` on the `9`-dimensional Hermitian space `R` of classes
`c = ∑_{0 ≤ i, j ≤ 2} x_{ij} Θ₁^i Θ₂^j` (`x_{ji} = x̄_{ij}`) on an abelian fourfold `X` with real
multiplication by a real quadratic field `F` of discriminant `d_F`, proved `Π(L_R(Λ)) ⊂ 4 d_F ℤ`
when `Λ = H₁(X, ℤ)` is locally split (`Theorem 6.5`), showed the existence of full lattices `Λ`
that fail local splitting (`Lemma 6.9`, `Λ = (ℤ + f 𝓞_F)⁴` for `f > 1`), and formulated:

> **Conjecture 6.10 (`p. 35`).** *`Π(L_R(Λ)) ⊂ 4 d_F ℤ` for every lattice `Λ`; hence Theorem 6.7
> holds on every abelian fourfold with real multiplication.*

This module establishes the value-ideal identity across **all** full `ℤ`-lattices `Λ ⊂ F⁴`
(without assuming `𝓞_F`-stability, order-stability, or local splitting — contrast also
Bhattacharjee–Bhattacharya, `DOI: 10.20944/preprints202611.0672.v1`, Lemma 30, which treats only
`𝓞_{F₀}`-stable locally free lattices), deduces **Conjecture 6.10** and the unconditional
all-lattices upgrades of **Theorems 6.7 and 6.13**, and proves both exact value-ideal sharpness
`4 d_F f² ℤ` and formal local non-splitting (`f > 1`) / local splitting (`f = 1`) on Saller's
family `R_f⁴ = (ℤ + f 𝓞_F)⁴` (**Lemma 6.9**):

1. `quarticRealValueSubgroup_eq_four_smul_deg4RealValueSubgroup` and
   `quarticValueSubgroup_eq_four_smul_deg4ValueSubgroup` (from `ExteriorBridge`): unrestricted
   (`AddSubgroup ℝ`) and integer (`AddSubgroup ℤ`) value-subgroup equalities
   `⟨Π(L_R(Λ))⟩_ℤ = 4 ⟨D(L_R⁴(Λ))⟩_ℤ`.
2. `saller_conjecture_6_10`: Unconditional resolution of Saller's Conjecture 6.10 (`4 d_F ∣ Π(c)`
   for every `c ∈ L_R(Λ)` on every full `ℤ`-lattice `Λ ⊂ F⁴`).
3. `scaleThetaMatrix`, `isTwistedCMSecantClass_iff_untwisted_mul_sq`,
   `saller_theorem_6_7_all_lattices`, and `saller_theorem_6_13_all_lattices`: Forward rescaling
   `B(Θ_f, q) = B(Θ, q f²)` (`Lemma 6.2(e)`) and removal of the `locally split` hypothesis in
   Saller's Theorems 6.7 and 6.13 across all full lattices `Λ ⊂ F⁴`.
4. `IsLocallySplitAtPrime`, `IsLocallySplitLattice`, `saller_lemma_6_9_locally_split_at_one`,
   `saller_lemma_6_9_not_locally_split`, and `saller_lemma_6_9_nonsplit_value_ideal_sharp`:
   Exact sharpness `⟨Π(L_R(R_f⁴))⟩_ℤ = 4 d_F f² ℤ` for all `f ≥ 1` (proving `4 d_F ℤ` sharpness
   of Conjecture 6.10 on a locally split lattice at `f = 1`), together with formal local
   non-splitting at every prime `ℓ ∣ f` for `f ≥ 2`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.RMQuarticDivisibility

open scoped BigOperators Matrix

/-! ### Part 1: Unconditional Resolution of Saller Conjecture 6.10 -/

/-- **Unconditional resolution of Saller Conjecture 6.10** (`DOI: 10.5281/zenodo.23682740, p. 35`):
for every real quadratic field `F`, every nondegenerate `F`-bilinear alternating form `E` on `F⁴`,
every full `ℤ`-lattice `Λ ⊂ F⁴`, and every exterior-integral class `c ∈ L_R(Λ)`,
`Π(c) ∈ 4 d_F ℤ`. -/
theorem saller_conjecture_6_10
    {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) (c : HermitianModelClass F)
    (hint : c.IsIntegralOn L) :
    ∃ k : ℤ, c.quarticInvariant L = (4 * NumberField.discr F * k : ℝ) := by
  obtain ⟨hmem, heq⟩ := quarticValueSubgroup_eq_four_smul_deg4ValueSubgroup L
  obtain ⟨n, hn_eq, hn_mem⟩ := hmem c hint
  obtain ⟨m, hm_mem, rfl⟩ := (heq n).mp hn_mem
  have hdvd : NumberField.discr F ∣ m := by
    refine AddSubgroup.closure_induction
      (p := fun x _ => NumberField.discr F ∣ x)
      (fun x hx => ?_) (dvd_zero _) (fun _ _ _ _ hx hy => dvd_add hx hy)
      (fun _ _ hx => hx.neg_right) hm_mem
    rcases hx with ⟨C, hpure, hCint, hCeq⟩
    obtain ⟨k, hk⟩ := saller_theorem_5_6_deg4_divisibility L C hpure hCint
    have hcast : (x : ℝ) = ((NumberField.discr F * k : ℤ) : ℝ) := by
      simpa using hCeq.symm.trans hk
    exact ⟨k, Int.cast_injective hcast⟩
  rcases hdvd with ⟨k, rfl⟩
  refine ⟨k, ?_⟩
  rw [hn_eq]
  push_cast
  ring

/-! ### Part 2: Forward `Θ_f` Rescaling, Twist Invariance, and Unconditional Theorems 6.7 & 6.13 -/

/-- Twisting matrix `E_h` of `exp(-L_h)` in Saller's Hermitian model (`Lemma 6.2(b), p. 32`). -/
def twistMatrix {F : Type*} [Field F] (h : F) : Matrix (Fin 3) (Fin 3) F :=
  !![1, 0, 0;
     -h, 1, 0;
     h ^ 2 / 2, -h, 1]

/-- Forward rescaling `x_{i,j} ↦ f^i (qConj f)^j x_{i,j}` on `R` expressing a class in
`Θ_f = (σ₁(f) Θ₁, σ₂(f) Θ₂)` in terms of the fixed basis `(Θ₁, Θ₂)` (`Saller Lemma 6.2(e), p. 32`,
realizing `B(Θ_f, q) = B(Θ, q f²)`). -/
def scaleThetaMatrix {F : Type*} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    (f : F) (X : Matrix (Fin 3) (Fin 3) F) : Matrix (Fin 3) (Fin 3) F :=
  Matrix.of fun i j => f ^ i.val * qConj f ^ j.val * X i j

/-- Untwisted secant matrix of `c₀ ∈ B(Θ, q)` for `q ∈ F` (`Saller §6, p. 36`, reducing to
`Lemma 6.2(c), p. 32` when `q ∈ ℚ`): parameterized by `r = c₀₀ ∈ ℚ`, `c₁₁ ∈ ℚ`, and `c₀₁ ∈ F`. -/
def untwistedCMSecantMatrix {F : Type*} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    (q : F) (c₀₀ c₁₁ : ℚ) (c₀₁ : F) : Matrix (Fin 3) (Fin 3) F :=
  let r := algebraMap ℚ F c₀₀
  let m := algebraMap ℚ F c₁₁
  !![r,               c₀₁,                  -(r * qConj q) / 2;
     qConj c₀₁,       m,                    -(qConj (c₀₁ * q)) / 2;
     -(r * q) / 2,    -(c₀₁ * q) / 2,       r * (q * qConj q) / 4]

/-- Sanity check for forward `Θ_f` rescaling at `f = 2, r = 1`: the `(2, 0)` coefficient of
`scaleThetaMatrix 2 (untwistedCMSecantMatrix q 1 c₁₁ c₀₁)` equals `-2 q` (`= -(1 · (4 q)) / 2`). -/
lemma scaleThetaMatrix_two_sanity {F : Type*} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    (q : F) (c₁₁ : ℚ) (c₀₁ : F) :
    scaleThetaMatrix (2 : F) (untwistedCMSecantMatrix q 1 c₁₁ c₀₁) 2 0 = -2 * q := by
  have h2_ne : (2 : F) ≠ 0 := by
    have hq2 : (algebraMap ℚ F 2) ≠ 0 := (map_ne_zero (algebraMap ℚ F)).mpr (by norm_num)
    simpa using hq2
  change (2 : F) ^ 2 * qConj (2 : F) ^ 0 * (-(algebraMap ℚ F 1 * q) / 2) = -2 * q
  rw [pow_zero, mul_one, map_one, one_mul]
  field_simp [h2_ne]

/-- Inverse compatibility `f ↔ f⁻¹` of `scaleThetaMatrix`: scaling by `f⁻¹` undoes scaling by `f`. -/
lemma scaleThetaMatrix_inv_cancel {F : Type*} [Field F] [NumberField F]
    (σ₁ σ₂ : F →+* ℝ) (hconj : ∀ x : F, σ₂ x = σ₁ (qConj x))
    {f : F} (hf : f ≠ 0) (X : Matrix (Fin 3) (Fin 3) F) :
    scaleThetaMatrix f⁻¹ (scaleThetaMatrix f X) = X := by
  have hcf_ne : qConj f ≠ 0 := by
    intro h0
    have h2 : σ₂ f = 0 := by rw [hconj, h0, map_zero]
    exact hf ((map_eq_zero σ₂).mp h2)
  have hcf_inv : qConj f⁻¹ = (qConj f)⁻¹ := by
    apply σ₁.injective
    rw [← hconj, map_inv₀, map_inv₀, hconj]
  ext i j
  dsimp [scaleThetaMatrix]
  rw [hcf_inv, inv_pow, inv_pow]
  field_simp [pow_ne_zero i.val hf, pow_ne_zero j.val hcf_ne]

/-- Identity scaling `scaleThetaMatrix 1 X = X`. -/
lemma scaleThetaMatrix_one {F : Type*} [Field F] [NumberField F]
    (hdeg : Module.finrank ℚ F = 2) (X : Matrix (Fin 3) (Fin 3) F) :
    scaleThetaMatrix (1 : F) X = X := by
  have hc1 : qConj (1 : F) = 1 := by
    simpa using qConj_ratCast hdeg 1
  ext i j
  dsimp [scaleThetaMatrix]
  rw [hc1, one_pow, one_pow, one_mul, one_mul]

/-- Exact Saller `Lemma 6.2(e)` identity: forward `Θ_f` rescaling maps `untwistedCMSecantMatrix q`
onto `untwistedCMSecantMatrix (q * f ^ 2)`. -/
lemma scaleThetaMatrix_untwistedCMSecantMatrix {F : Type*} [Field F] [NumberField F]
    (hdeg : Module.finrank ℚ F = 2)
    (σ₁ σ₂ : F →+* ℝ) (hconj : ∀ x : F, σ₂ x = σ₁ (qConj x))
    (f q : F) (c₀₀ c₁₁ : ℚ) (c₀₁ : F) :
    scaleThetaMatrix f (untwistedCMSecantMatrix q c₀₀ c₁₁ c₀₁) =
      untwistedCMSecantMatrix (q * f ^ 2) c₀₀ (qNorm f * c₁₁) (c₀₁ * qConj f) := by
  have hmul : ∀ a b : F, qConj (a * b) = qConj a * qConj b :=
    qConj_mul_of_embeddings σ₁ σ₂ hconj
  have hpow2 : ∀ a : F, qConj (a ^ 2) = qConj a ^ 2 := by
    intro a; rw [sq, sq, hmul]
  have hcc : qConj (qConj f) = f := qConj_qConj hdeg f
  have hnorm : (qNorm f : F) = f * qConj f := by
    simpa using algebraMap_qNorm hdeg σ₁ σ₂ hconj f
  ext i j
  fin_cases i <;> fin_cases j <;>
    { simp [scaleThetaMatrix, untwistedCMSecantMatrix, hmul, hpow2, hcc]
      try rw [← hnorm]
      try simp
      try ring }

/-- Membership `c ∈ e^{-L_h} B(Θ_f, q)` for `q, h, f ∈ F` (`Saller §6, pp. 32, 36`). -/
def IsTwistedCMSecantClass {F : Type*} [Field F] [NumberField F]
    (f h q : F) (c : HermitianModelClass F) : Prop :=
  ∃ (c₀₀ c₁₁ : ℚ) (c₀₁ : F),
    let Eh := twistMatrix h
    let EhConjT := Matrix.transpose (Eh.map qConj)
    c.mat = Eh * scaleThetaMatrix f (untwistedCMSecantMatrix q c₀₀ c₁₁ c₀₁) * EhConjT

/-- Saller's secant-space rescaling equivalence `e^{-L_h} B(Θ_f, q) = e^{-L_h} B(Θ, q f²)` for all
`f ≠ 0` (`Saller Lemma 6.2(e) & p. 36`). -/
theorem isTwistedCMSecantClass_iff_untwisted_mul_sq
    {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) {f : F} (hf : f ≠ 0) (h q : F) (c : HermitianModelClass F) :
    IsTwistedCMSecantClass f h q c ↔ IsTwistedCMSecantClass 1 h (q * f ^ 2) c := by
  have hcf_ne : qConj f ≠ 0 := by
    intro h0
    have h2 : L.σ₂ f = 0 := by rw [L.σ₂_eq_conj, h0, map_zero]
    exact hf ((map_eq_zero L.σ₂).mp h2)
  have hnf_ne : qNorm f ≠ 0 := by
    intro h0
    have hprod := algebraMap_qNorm L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj f
    rw [h0, map_zero] at hprod
    exact (mul_eq_zero.mp hprod.symm).elim hf hcf_ne
  constructor
  · rintro ⟨c₀₀, c₁₁, c₀₁, hmat⟩
    refine ⟨c₀₀, qNorm f * c₁₁, c₀₁ * qConj f, ?_⟩
    rw [scaleThetaMatrix_one L.finrank_eq_two,
      ← scaleThetaMatrix_untwistedCMSecantMatrix L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj]
    exact hmat
  · rintro ⟨c₀₀, c₁₁', c₀₁', hmat⟩
    refine ⟨c₀₀, (qNorm f)⁻¹ * c₁₁', c₀₁' * (qConj f)⁻¹, ?_⟩
    rw [scaleThetaMatrix_untwistedCMSecantMatrix L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj,
      ← mul_assoc (qNorm f), mul_inv_cancel₀ hnf_ne, one_mul,
      mul_assoc c₀₁', inv_mul_cancel₀ hcf_ne, mul_one]
    rw [scaleThetaMatrix_one L.finrank_eq_two] at hmat
    exact hmat

/-- Inverse-parameter form `f ↔ f⁻¹` of `isTwistedCMSecantClass_iff_untwisted_mul_sq`, proved via
`scaleThetaMatrix_inv_cancel`: `e^{-L_h} B(Θ_{f⁻¹}, q f²) = e^{-L_h} B(Θ, q)` for all `f ≠ 0`. -/
theorem isTwistedCMSecantClass_inv_iff
    {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) {f : F} (hf : f ≠ 0) (h q : F) (c : HermitianModelClass F) :
    IsTwistedCMSecantClass f⁻¹ h (q * f ^ 2) c ↔ IsTwistedCMSecantClass 1 h q c := by
  have hcf_ne : qConj f ≠ 0 := by
    intro h0
    have h2 : L.σ₂ f = 0 := by rw [L.σ₂_eq_conj, h0, map_zero]
    exact hf ((map_eq_zero L.σ₂).mp h2)
  have hnf_ne : qNorm f ≠ 0 := by
    intro h0
    have hprod := algebraMap_qNorm L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj f
    rw [h0, map_zero] at hprod
    exact (mul_eq_zero.mp hprod.symm).elim hf hcf_ne
  constructor
  · rintro ⟨c₀₀, c₁₁', c₀₁', hmat⟩
    refine ⟨c₀₀, (qNorm f)⁻¹ * c₁₁', c₀₁' * (qConj f)⁻¹, ?_⟩
    have hscale :
        scaleThetaMatrix f
            (untwistedCMSecantMatrix q c₀₀ ((qNorm f)⁻¹ * c₁₁') (c₀₁' * (qConj f)⁻¹)) =
          untwistedCMSecantMatrix (q * f ^ 2) c₀₀ c₁₁' c₀₁' := by
      rw [scaleThetaMatrix_untwistedCMSecantMatrix L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj,
        ← mul_assoc (qNorm f), mul_inv_cancel₀ hnf_ne, one_mul,
        mul_assoc c₀₁', inv_mul_cancel₀ hcf_ne, mul_one]
    rw [scaleThetaMatrix_one L.finrank_eq_two]
    rw [← hscale, scaleThetaMatrix_inv_cancel L.σ₁ L.σ₂ L.σ₂_eq_conj hf] at hmat
    exact hmat
  · rintro ⟨c₀₀, c₁₁, c₀₁, hmat⟩
    refine ⟨c₀₀, qNorm f * c₁₁, c₀₁ * qConj f, ?_⟩
    rw [← scaleThetaMatrix_untwistedCMSecantMatrix L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj,
      scaleThetaMatrix_inv_cancel L.σ₁ L.σ₂ L.σ₂_eq_conj hf]
    rw [scaleThetaMatrix_one L.finrank_eq_two] at hmat
    exact hmat

/-- Membership `c ∈ e^{-L_h} B(Θ_f, q)` off the two twisted rational secant planes
`e^{-L_h} (P ∪ P̃)` for `q ∈ ℚ_{>0}` (`Saller Theorem 6.7, p. 34`). -/
def IsTwistedRationalSecantOffPlanes {F : Type*} [Field F] [NumberField F]
    (f h : F) (q : ℚ) (c : HermitianModelClass F) : Prop :=
  ∃ (x z : ℚ) (g : F),
    let r : ℚ := x + z
    let c₁₁ : ℚ := q * (z - x)
    let Eh := twistMatrix h
    let EhConjT := Matrix.transpose (Eh.map qConj)
    c.mat =
      Eh * scaleThetaMatrix f (untwistedCMSecantMatrix (algebraMap ℚ F q) r c₁₁ (qConj g)) * EhConjT ∧
    ¬ (x = 0 ∧ g + qConj g = 0) ∧
    ¬ (z = 0 ∧ g - qConj g = 0)

/-- `4 × 4` surface-model twist matrix `T(h₁, h₂)` on `(1, a₁, a₂, a₁ a₂)` corresponding to `E_h`. -/
private def surfaceTwistMat (h₁ h₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,       0,   0,   0;
     -h₁,     1,   0,   0;
     -h₂,     0,   1,   0;
     h₁ * h₂, -h₂, -h₁, 1]

private lemma surfaceTwistMat_mul_neg (h₁ h₂ : ℝ) :
    surfaceTwistMat h₁ h₂ * surfaceTwistMat (-h₁) (-h₂) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    { dsimp [surfaceTwistMat]
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      simp
      try ring }

private lemma surfaceTwistMat_neg_mul (h₁ h₂ : ℝ) :
    surfaceTwistMat (-h₁) (-h₂) * surfaceTwistMat h₁ h₂ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    { dsimp [surfaceTwistMat]
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      simp
      try ring }

private lemma surfaceTwistMat_transpose_mul_pairing (h₁ h₂ : ℝ) :
    (surfaceTwistMat h₁ h₂)ᵀ * HermitianModelClass.surfacePairingMatrix =
      HermitianModelClass.surfacePairingMatrix * surfaceTwistMat (-h₁) (-h₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    { dsimp [surfaceTwistMat, HermitianModelClass.surfacePairingMatrix]
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]
      simp }

private lemma det_fin4_field {K : Type*} [CommRing K] (M : Matrix (Fin 4) (Fin 4) K) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  have h00 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have h01 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have h02 : (0 : Fin 4).succAbove 2 = 3 := rfl
  have h10 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have h11 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have h12 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have h20 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have h21 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h22 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have h30 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have h31 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have h32 : (3 : Fin 4).succAbove 2 = 2 := rfl
  have hs0 : (0 : Fin 3).succ = 1 := rfl
  have hs1 : (1 : Fin 3).succ = 2 := rfl
  have hs2 : (2 : Fin 3).succ = 3 := rfl
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32, hs0, hs1, hs2]
  change (-1 : K) ^ (0 : ℕ) * M 0 0 * _ + (-1 : K) ^ (1 : ℕ) * M 0 1 * _ +
    (-1 : K) ^ (2 : ℕ) * M 0 2 * _ + (-1 : K) ^ (3 : ℕ) * M 0 3 * _ = _
  ring

private lemma surfaceSymmetricMatrix_twist {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) (h : F) (c c₀ : HermitianModelClass F)
    (hmat : c.mat = twistMatrix h * c₀.mat * (Matrix.map (twistMatrix h) qConj)ᵀ) :
    c.surfaceSymmetricMatrix L =
      surfaceTwistMat (L.σ₁ h) (L.σ₂ h) *
        c₀.surfaceSymmetricMatrix L *
        (surfaceTwistMat (L.σ₁ h) (L.σ₂ h))ᵀ := by
  have hEntry : ∀ a b : Fin 3,
      L.σ₁ (c.mat a b) =
        ∑ l : Fin 3, ∑ k : Fin 3,
          L.σ₁ (twistMatrix h a k) * L.σ₁ (c₀.mat k l) * L.σ₂ (twistMatrix h b l) := by
    intro a b
    rw [hmat, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp [L.σ₂_eq_conj, mul_assoc]
  have hs1_2 : L.σ₁ 2 = 2 := map_ofNat L.σ₁ 2
  have hs2_2 : L.σ₂ 2 = 2 := map_ofNat L.σ₂ 2
  have hc00 : L.σ₁ (c.mat 0 0) = L.σ₁ (c₀.mat 0 0) := by
    rw [hEntry]; simp [Fin.sum_univ_three, twistMatrix]
  have hc10 : L.σ₁ (c.mat 1 0) = -L.σ₁ h * L.σ₁ (c₀.mat 0 0) + L.σ₁ (c₀.mat 1 0) := by
    rw [hEntry]; simp [Fin.sum_univ_three, twistMatrix]
  have hc01 : L.σ₁ (c.mat 0 1) = -L.σ₂ h * L.σ₁ (c₀.mat 0 0) + L.σ₁ (c₀.mat 0 1) := by
    rw [hEntry]; simp [Fin.sum_univ_three, twistMatrix]; ring
  have hc20 : L.σ₁ (c.mat 2 0) =
      (L.σ₁ h) ^ 2 / 2 * L.σ₁ (c₀.mat 0 0) - L.σ₁ h * L.σ₁ (c₀.mat 1 0) + L.σ₁ (c₀.mat 2 0) := by
    rw [hEntry]; simp [Fin.sum_univ_three, twistMatrix, hs1_2]; ring
  have hc02 : L.σ₁ (c.mat 0 2) =
      (L.σ₂ h) ^ 2 / 2 * L.σ₁ (c₀.mat 0 0) - L.σ₂ h * L.σ₁ (c₀.mat 0 1) + L.σ₁ (c₀.mat 0 2) := by
    rw [hEntry]; simp [Fin.sum_univ_three, twistMatrix, hs2_2]; ring
  have hc11 : L.σ₁ (c.mat 1 1) =
      L.σ₁ h * L.σ₂ h * L.σ₁ (c₀.mat 0 0) - L.σ₂ h * L.σ₁ (c₀.mat 1 0) -
        L.σ₁ h * L.σ₁ (c₀.mat 0 1) + L.σ₁ (c₀.mat 1 1) := by
    rw [hEntry]; simp [Fin.sum_univ_three, twistMatrix]; try ring
  have hc21 : L.σ₁ (c.mat 2 1) =
      -(L.σ₁ h) ^ 2 * L.σ₂ h / 2 * L.σ₁ (c₀.mat 0 0) +
        L.σ₁ h * L.σ₂ h * L.σ₁ (c₀.mat 1 0) - L.σ₂ h * L.σ₁ (c₀.mat 2 0) +
        (L.σ₁ h) ^ 2 / 2 * L.σ₁ (c₀.mat 0 1) - L.σ₁ h * L.σ₁ (c₀.mat 1 1) + L.σ₁ (c₀.mat 2 1) := by
    rw [hEntry]; simp [Fin.sum_univ_three, twistMatrix, hs1_2]; ring
  have hc12 : L.σ₁ (c.mat 1 2) =
      -L.σ₁ h * (L.σ₂ h) ^ 2 / 2 * L.σ₁ (c₀.mat 0 0) +
        L.σ₁ h * L.σ₂ h * L.σ₁ (c₀.mat 0 1) - L.σ₁ h * L.σ₁ (c₀.mat 0 2) +
        (L.σ₂ h) ^ 2 / 2 * L.σ₁ (c₀.mat 1 0) - L.σ₂ h * L.σ₁ (c₀.mat 1 1) + L.σ₁ (c₀.mat 1 2) := by
    rw [hEntry]; simp [Fin.sum_univ_three, twistMatrix, hs2_2]; ring
  have hc22 : L.σ₁ (c.mat 2 2) =
      (L.σ₁ h) ^ 2 * (L.σ₂ h) ^ 2 / 4 * L.σ₁ (c₀.mat 0 0) -
        (L.σ₁ h) ^ 2 * L.σ₂ h / 2 * L.σ₁ (c₀.mat 0 1) +
        (L.σ₁ h) ^ 2 / 2 * L.σ₁ (c₀.mat 0 2) -
        L.σ₁ h * (L.σ₂ h) ^ 2 / 2 * L.σ₁ (c₀.mat 1 0) +
        L.σ₁ h * L.σ₂ h * L.σ₁ (c₀.mat 1 1) -
        L.σ₁ h * L.σ₁ (c₀.mat 1 2) +
        (L.σ₂ h) ^ 2 / 2 * L.σ₁ (c₀.mat 2 0) -
        L.σ₂ h * L.σ₁ (c₀.mat 2 1) + L.σ₁ (c₀.mat 2 2) := by
    rw [hEntry]; simp [Fin.sum_univ_three, twistMatrix, hs1_2, hs2_2]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    { dsimp [HermitianModelClass.surfaceSymmetricMatrix, surfaceTwistMat]
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      simp [Matrix.mul_apply, Fin.sum_univ_four,
        hc00, hc10, hc01, hc20, hc02, hc11, hc21, hc12, hc22]
      try ring }

private lemma surfaceEndomorphism_twist {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) (h : F) (c c₀ : HermitianModelClass F)
    (hmat : c.mat = twistMatrix h * c₀.mat * (Matrix.map (twistMatrix h) qConj)ᵀ) :
    c.surfaceEndomorphism L =
      surfaceTwistMat (L.σ₁ h) (L.σ₂ h) *
        c₀.surfaceEndomorphism L *
        surfaceTwistMat (-L.σ₁ h) (-L.σ₂ h) := by
  dsimp [HermitianModelClass.surfaceEndomorphism]
  rw [surfaceSymmetricMatrix_twist L h c c₀ hmat, Matrix.mul_assoc,
    surfaceTwistMat_transpose_mul_pairing, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

/-- `χ(c)` and `Π(c)` are invariant under twisting `c = E_h c₀ E_h^*` (`Saller Lemma 6.2(b)`). -/
lemma mukai_and_quartic_twist_invariant {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) (h : F) (c c₀ : HermitianModelClass F)
    (hmat : c.mat = twistMatrix h * c₀.mat * (Matrix.map (twistMatrix h) qConj)ᵀ) :
    c.mukaiSelfPairing L = c₀.mukaiSelfPairing L ∧
    c.quarticInvariant L = c₀.quarticInvariant L := by
  let T := surfaceTwistMat (L.σ₁ h) (L.σ₂ h)
  let Tinv := surfaceTwistMat (-L.σ₁ h) (-L.σ₂ h)
  let E₀ := c₀.surfaceEndomorphism L
  have hE : c.surfaceEndomorphism L = T * E₀ * Tinv :=
    surfaceEndomorphism_twist L h c c₀ hmat
  have hTinvT : Tinv * T = 1 := surfaceTwistMat_neg_mul (L.σ₁ h) (L.σ₂ h)
  have hTTinv : T * Tinv = 1 := surfaceTwistMat_mul_neg (L.σ₁ h) (L.σ₂ h)
  constructor
  · dsimp [HermitianModelClass.mukaiSelfPairing]
    congr 1
    have hsq : (T * E₀ * Tinv) * (T * E₀ * Tinv) = (T * (E₀ * E₀)) * Tinv := by
      calc (T * E₀ * Tinv) * (T * E₀ * Tinv)
          = T * E₀ * (Tinv * T) * E₀ * Tinv := by simp only [Matrix.mul_assoc]
        _ = (T * (E₀ * E₀)) * Tinv := by rw [hTinvT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hE, hsq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hTinvT, Matrix.one_mul]
  · dsimp [HermitianModelClass.quarticInvariant]
    congr 1
    rw [hE, Matrix.det_mul, Matrix.det_mul]
    have hdet1 : T.det * Tinv.det = 1 := by
      rw [← Matrix.det_mul, hTTinv, Matrix.det_one]
    linear_combination E₀.det * hdet1

/-- `HermitianModelClass F` packaged from `untwistedCMSecantMatrix q' c₀₀ c₁₁ c₀₁`. -/
def mkUntwistedCMSecantClass {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) (q' : F) (c₀₀ c₁₁ : ℚ) (c₀₁ : F) : HermitianModelClass F where
  mat := untwistedCMSecantMatrix q' c₀₀ c₁₁ c₀₁
  isHerm i j := by
    have hmul : ∀ a b : F, qConj (a * b) = qConj a * qConj b :=
      qConj_mul_of_embeddings L.σ₁ L.σ₂ L.σ₂_eq_conj
    have hneg : ∀ a : F, qConj (-a) = -qConj a := by
      intro a; apply L.σ₁.injective; rw [← L.σ₂_eq_conj, map_neg, map_neg, L.σ₂_eq_conj]
    have hdiv : ∀ a : F, ∀ n : ℚ, qConj (a / algebraMap ℚ F n) = qConj a / algebraMap ℚ F n := by
      intro a n
      rw [div_eq_mul_inv, hmul]
      have hinv : qConj (algebraMap ℚ F n)⁻¹ = (algebraMap ℚ F n)⁻¹ := by
        by_cases hn : n = 0
        · subst hn; simp [qConj_zero]
        · apply L.σ₁.injective
          rw [← L.σ₂_eq_conj, map_inv₀, map_inv₀, map_algebraMap_rat, map_algebraMap_rat]
      rw [hinv, ← div_eq_mul_inv]
    have hr : qConj (algebraMap ℚ F c₀₀) = algebraMap ℚ F c₀₀ :=
      qConj_ratCast L.finrank_eq_two c₀₀
    have hm : qConj (algebraMap ℚ F c₁₁) = algebraMap ℚ F c₁₁ :=
      qConj_ratCast L.finrank_eq_two c₁₁
    have hcc : ∀ a : F, qConj (qConj a) = a := qConj_qConj L.finrank_eq_two
    have h2 : (2 : F) = algebraMap ℚ F 2 := by simp
    have h4 : (4 : F) = algebraMap ℚ F 4 := by simp
    have hv0 : ∀ (a b c : F), ![a, b, c] 0 = a := fun _ _ _ => rfl
    have hv1 : ∀ (a b c : F), ![a, b, c] 1 = b := fun _ _ _ => rfl
    have hv2 : ∀ (a b c : F), ![a, b, c] 2 = c := fun _ _ _ => rfl
    fin_cases i <;> fin_cases j <;>
      { dsimp [untwistedCMSecantMatrix]
        repeat (first | rw [hv0] | rw [hv1] | rw [hv2])
        try rw [h2]
        try rw [h4]
        repeat rw [hdiv]
        repeat rw [hneg]
        repeat rw [hmul]
        try rw [hr]
        try rw [hm]
        repeat rw [hcc]
        first | done | ring }

private lemma untwisted_mukai_and_quartic_formulas {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) (q' : F) (c₀₀ c₁₁ : ℚ) (c₀₁ : F) :
    let c₀ := mkUntwistedCMSecantClass L q' c₀₀ c₁₁ c₀₁
    let W := L.varpi / 4
    let q₁ := L.σ₁ q'
    let q₂ := L.σ₂ q'
    let r := (c₀₀ : ℝ)
    let m := (c₁₁ : ℝ)
    let c₁ := L.σ₁ c₀₁
    let c₂ := L.σ₂ c₀₁
    c₀.mukaiSelfPairing L =
      4 * W * (q₁ * c₁ ^ 2 + q₂ * c₂ ^ 2 + m ^ 2 + q₁ * q₂ * r ^ 2) ∧
    c₀.quarticInvariant L =
      4 * W ^ 2 *
        ((q₁ * c₁ ^ 2 + q₂ * c₂ ^ 2 + m ^ 2 + q₁ * q₂ * r ^ 2) ^ 2 -
          4 * q₁ * q₂ * (m * r - c₁ * c₂) ^ 2) := by
  intro c₀ W q₁ q₂ r m c₁ c₂
  have hs2 : L.σ₁ 2 = 2 := map_ofNat L.σ₁ 2
  have hs4 : L.σ₁ 4 = 4 := map_ofNat L.σ₁ 4
  have hc_conj : L.σ₁ (qConj c₀₁) = L.σ₂ c₀₁ := (L.σ₂_eq_conj c₀₁).symm
  have hq_conj : L.σ₁ (qConj q') = L.σ₂ q' := (L.σ₂_eq_conj q').symm
  have hcq_conj : L.σ₁ (qConj (c₀₁ * q')) = L.σ₂ c₀₁ * L.σ₂ q' := by
    rw [← L.σ₂_eq_conj, map_mul]
  constructor
  · dsimp [HermitianModelClass.mukaiSelfPairing, HermitianModelClass.surfaceEndomorphism,
      HermitianModelClass.surfaceSymmetricMatrix, HermitianModelClass.surfacePairingMatrix,
      mkUntwistedCMSecantClass, untwistedCMSecantMatrix, c₀, W, q₁, q₂, r, m, c₁, c₂]
    rw [Matrix.trace, Fin.sum_univ_four]
    simp [hs2, hs4, hc_conj, hq_conj, hcq_conj]
    ring
  · dsimp [HermitianModelClass.quarticInvariant, W]
    rw [det_fin4_field (c₀.surfaceEndomorphism L)]
    dsimp [HermitianModelClass.surfaceEndomorphism, HermitianModelClass.surfaceSymmetricMatrix,
      HermitianModelClass.surfacePairingMatrix, mkUntwistedCMSecantClass,
      untwistedCMSecantMatrix, c₀, q₁, q₂, r, m, c₁, c₂]
    simp [hs2, hs4, hc_conj, hq_conj, hcq_conj]
    ring

/-- Any rational root of a monic quadratic `X² - S X + P = 0` with `S, P ∈ ℤ` is an integer. -/
private lemma int_of_rat_monic_quad {a : ℚ} (S P : ℤ)
    (h : a ^ 2 - (S : ℚ) * a + (P : ℚ) = 0) :
    ∃ z : ℤ, a = (z : ℚ) := by
  have hden_ne : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.pos.ne'
  have hnum_div : (a.num : ℚ) / (a.den : ℚ) = a := a.num_div_den
  have hmul : ((a.num ^ 2 : ℤ) : ℚ) =
      (((a.den : ℤ) * (S * a.num - P * (a.den : ℤ)) : ℤ) : ℚ) := by
    rw [← hnum_div] at h
    push_cast
    field_simp [hden_ne] at h
    linarith
  have hZ : a.num ^ 2 = (a.den : ℤ) * (S * a.num - P * (a.den : ℤ)) :=
    Int.cast_injective hmul
  have hdvd_nat : a.den ∣ a.num.natAbs ^ 2 := by
    rw [← Int.natAbs_pow]
    exact Int.natCast_dvd.mp ⟨S * a.num - P * (a.den : ℤ), hZ⟩
  have hcop : Nat.Coprime a.den (a.num.natAbs ^ 2) := a.reduced.symm.pow_right 2
  have hden1 : a.den = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvd_nat))
  refine ⟨a.num, hnum_div.symm.trans ?_⟩
  rw [hden1, Nat.cast_one, div_one]

/-- **Unconditional All-Lattices Saller Theorem 6.7** (`DOI: 10.5281/zenodo.23682740, pp. 34–35`,
removing the `Λ is locally split` hypothesis via `saller_conjecture_6_10`): on every full
`ℤ`-lattice `Λ ⊂ F⁴` with positively oriented `ϖ > 0`, every integral class `c` of
`e^{-L_h} B(Θ_f, q)` (`q ∈ ℚ_{>0}`, `f ≠ 0`) outside `e^{-L_h} (P ∪ P̃)` decomposes as
`χ(c) = 2 (a' + b') ≥ 12` for positive integers `a', b' ≥ 1` with `d_F ∣ a' b'`. -/
theorem saller_theorem_6_7_all_lattices
    {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) (hpos : 0 < L.varpi)
    (f h : F) (hf : f ≠ 0) (q : ℚ) (hq : 0 < q)
    (c : HermitianModelClass F)
    (hsec : IsTwistedRationalSecantOffPlanes f h q c)
    (hint : c.IsIntegralOn L) :
    ∃ a' b' : ℕ,
      1 ≤ a' ∧ 1 ≤ b' ∧
      (NumberField.discr F).natAbs ∣ a' * b' ∧
      c.mukaiSelfPairing L = (2 * (a' + b') : ℝ) ∧
      (12 : ℝ) ≤ c.mukaiSelfPairing L := by
  rcases hsec with ⟨x, z, g, hc_mat, hoffP, hoffPt⟩
  rw [scaleThetaMatrix_untwistedCMSecantMatrix L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj] at hc_mat
  let c₀ := mkUntwistedCMSecantClass L (algebraMap ℚ F q * f ^ 2)
    (x + z) (qNorm f * (q * (z - x))) (qConj g * qConj f)
  obtain ⟨hchi_tw, hpi_tw⟩ := mukai_and_quartic_twist_invariant L h c c₀ hc_mat
  obtain ⟨hchi₀, hpi₀⟩ := untwisted_mukai_and_quartic_formulas L
    (algebraMap ℚ F q * f ^ 2) (x + z) (qNorm f * (q * (z - x))) (qConj g * qConj f)
  dsimp only [c₀] at hchi_tw hpi_tw hchi₀ hpi₀
  obtain ⟨W_q, _, hvp⟩ := exists_rat_varpi_quarter L
  have hWq_pos : 0 < W_q := by
    have hR : (0 : ℝ) < (W_q : ℝ) := by linarith
    exact_mod_cast hR
  have hW_eq : L.varpi / 4 = (W_q : ℝ) := by linarith
  have hnf_ne : qNorm f ≠ 0 := by
    intro h0
    have hprod := algebraMap_qNorm L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj f
    rw [h0, map_zero] at hprod
    rcases mul_eq_zero.mp hprod.symm with h1 | h2
    · exact hf h1
    · apply hf
      rw [← qConj_qConj L.finrank_eq_two f, h2, qConj_zero]
  have hnf_sq_pos : 0 < (qNorm f) ^ 2 := sq_pos_of_ne_zero hnf_ne
  let tr_g : ℚ := Algebra.trace ℚ F g
  let diff_sq_g : ℚ := tr_g ^ 2 - 4 * qNorm g
  let a_q : ℚ := W_q * q * (qNorm f) ^ 2 * (4 * q * x ^ 2 + tr_g ^ 2)
  let b_q : ℚ := W_q * q * (qNorm f) ^ 2 * (4 * q * z ^ 2 + diff_sq_g)
  have htr_R : (tr_g : ℝ) = L.σ₁ g + L.σ₂ g :=
    trace_cast_real L.σ₁ L.σ₂ L.σ₂_eq_conj g
  have hnorm_g_R : (qNorm g : ℝ) = L.σ₁ g * L.σ₂ g :=
    qNorm_cast_real L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj g
  have hnorm_f_R : (qNorm f : ℝ) = L.σ₁ f * L.σ₂ f :=
    qNorm_cast_real L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj f
  have hdiff_R : (diff_sq_g : ℝ) = (L.σ₁ g - L.σ₂ g) ^ 2 := by
    dsimp [diff_sq_g]; push_cast; rw [htr_R, hnorm_g_R]; ring
  have ha_pos : 0 < a_q := by
    have h1 : 0 < 4 * q * x ^ 2 + tr_g ^ 2 := by
      by_cases hx0 : x = 0
      · have htr_ne : tr_g ≠ 0 := by
          intro h0
          apply hoffP
          refine ⟨hx0, ?_⟩
          dsimp [tr_g] at h0
          rw [add_qConj g, h0, map_zero]
        have : 0 < tr_g ^ 2 := sq_pos_of_ne_zero htr_ne
        rw [hx0]; linarith
      · have hx2 : 0 < 4 * q * x ^ 2 := mul_pos (mul_pos (by norm_num) hq) (sq_pos_of_ne_zero hx0)
        have htr2 : 0 ≤ tr_g ^ 2 := sq_nonneg tr_g
        linarith
    exact mul_pos (mul_pos (mul_pos hWq_pos hq) hnf_sq_pos) h1
  have hb_pos : 0 < b_q := by
    have h1_R : (0 : ℝ) < ((4 * q * z ^ 2 + diff_sq_g : ℚ) : ℝ) := by
      push_cast
      rw [hdiff_R]
      by_cases hz0 : z = 0
      · have hsub_ne : L.σ₁ g - L.σ₂ g ≠ 0 := by
          intro h0
          apply hoffPt
          refine ⟨hz0, ?_⟩
          have heq1 : L.σ₁ g = L.σ₁ (qConj g) := by
            rw [← L.σ₂_eq_conj]; linarith
          exact sub_eq_zero.mpr (L.σ₁.injective heq1)
        have : 0 < (L.σ₁ g - L.σ₂ g) ^ 2 := sq_pos_of_ne_zero hsub_ne
        rw [hz0]; norm_num; linarith
      · have hzR : (z : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hz0
        have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
        have hz2 : (0 : ℝ) < 4 * (q : ℝ) * (z : ℝ) ^ 2 :=
          mul_pos (mul_pos (by norm_num) hqR) (sq_pos_of_ne_zero hzR)
        have hsq0 : 0 ≤ (L.σ₁ g - L.σ₂ g) ^ 2 := sq_nonneg _
        linarith
    have h1 : 0 < 4 * q * z ^ 2 + diff_sq_g := by exact_mod_cast h1_R
    exact mul_pos (mul_pos (mul_pos hWq_pos hq) hnf_sq_pos) h1
  have hcc_g : qConj (qConj g) = g := qConj_qConj L.finrank_eq_two g
  have hcc_f : qConj (qConj f) = f := qConj_qConj L.finrank_eq_two f
  have hs1g : L.σ₁ (qConj g) = L.σ₂ g := (L.σ₂_eq_conj g).symm
  have hs1f : L.σ₁ (qConj f) = L.σ₂ f := (L.σ₂_eq_conj f).symm
  have hs2g : L.σ₂ (qConj g) = L.σ₁ g := by rw [L.σ₂_eq_conj, hcc_g]
  have hs2f : L.σ₂ (qConj f) = L.σ₁ f := by rw [L.σ₂_eq_conj, hcc_f]
  have hchi_ab : c.mukaiSelfPairing L = 2 * ((a_q : ℝ) + (b_q : ℝ)) := by
    rw [hchi_tw, hchi₀, hW_eq]
    dsimp [a_q, b_q]
    push_cast
    rw [htr_R, hdiff_R, hnorm_f_R]
    simp only [map_mul, map_pow, map_algebraMap_rat, hs1g, hs1f, hs2g, hs2f]
    ring
  have hpi_ab : c.quarticInvariant L = 4 * ((a_q : ℝ) * (b_q : ℝ)) := by
    rw [hpi_tw, hpi₀, hW_eq]
    dsimp [a_q, b_q]
    push_cast
    rw [htr_R, hdiff_R, hnorm_f_R]
    simp only [map_mul, map_pow, map_algebraMap_rat, hs1g, hs1f, hs2g, hs2f]
    ring
  obtain ⟨m_chi, hm_chi⟩ := mukaiSelfPairing_even_int_of_isIntegralOn L c hint
  obtain ⟨k_pi, hk_pi⟩ := saller_conjecture_6_10 L c hint
  have hsum_Q : a_q + b_q = (m_chi : ℚ) := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    linarith [hchi_ab, hm_chi]
  have hprod_Q : a_q * b_q = ((NumberField.discr F * k_pi : ℤ) : ℚ) := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    linarith [hpi_ab, hk_pi]
  have hquad : a_q ^ 2 - (m_chi : ℚ) * a_q + ((NumberField.discr F * k_pi : ℤ) : ℚ) = 0 := by
    rw [← hsum_Q, ← hprod_Q]; ring
  obtain ⟨a_z, ha_z⟩ := int_of_rat_monic_quad m_chi (NumberField.discr F * k_pi) hquad
  let b_z : ℤ := m_chi - a_z
  have hb_z : b_q = (b_z : ℚ) := by
    dsimp [b_z]; push_cast; linarith [hsum_Q, ha_z]
  have haz_pos : 1 ≤ a_z := by
    have : (0 : ℚ) < (a_z : ℚ) := ha_z ▸ ha_pos
    have : (0 : ℤ) < a_z := by exact_mod_cast this
    omega
  have hbz_pos : 1 ≤ b_z := by
    have : (0 : ℚ) < (b_z : ℚ) := hb_z ▸ hb_pos
    have : (0 : ℤ) < b_z := by exact_mod_cast this
    omega
  let a' : ℕ := a_z.toNat
  let b' : ℕ := b_z.toNat
  have ha'_eq : (a' : ℤ) = a_z := Int.toNat_of_nonneg (by omega)
  have hb'_eq : (b' : ℤ) = b_z := Int.toNat_of_nonneg (by omega)
  have ha'_ge1 : 1 ≤ a' := by omega
  have hb'_ge1 : 1 ≤ b' := by omega
  have hprod_Z : (a' * b' : ℤ) = NumberField.discr F * k_pi := by
    have h1 : ((a_z * b_z : ℤ) : ℚ) = ((NumberField.discr F * k_pi : ℤ) : ℚ) := by
      rw [Int.cast_mul, ← ha_z, ← hb_z]; exact hprod_Q
    have h2 := Int.cast_injective h1
    simpa [ha'_eq, hb'_eq] using h2
  obtain ⟨hd_ge5, hd_mod4⟩ := five_le_discr_and_mod_four L.finrank_eq_two L.σ₁ L.σ₂
    L.embeddings_ne L.σ₂_eq_conj
  let d_nat : ℕ := (NumberField.discr F).natAbs
  have hd_nat_eq : (d_nat : ℤ) = NumberField.discr F :=
    Int.natAbs_of_nonneg (by omega)
  have hd_dvd : d_nat ∣ a' * b' := by
    have hdvdZ : (d_nat : ℤ) ∣ ((a' * b' : ℕ) : ℤ) := by
      rw [hd_nat_eq]
      exact ⟨k_pi, by simpa using hprod_Z⟩
    exact Int.natCast_dvd_natCast.mp hdvdZ
  have hchi_eq : c.mukaiSelfPairing L = (2 * (a' + b') : ℝ) := by
    rw [hchi_ab, ha_z, hb_z, ← ha'_eq, ← hb'_eq]
    push_cast
    ring
  have hab_ge6 : 6 ≤ a' + b' := by
    by_contra hlt
    have hd_ge5_nat : 5 ≤ d_nat := by omega
    have hprod_pos : 0 < a' * b' := Nat.mul_pos (by omega) (by omega)
    have hd_le_prod : d_nat ≤ a' * b' := Nat.le_of_dvd hprod_pos hd_dvd
    have hab_cases : (a' = 2 ∧ b' = 3) ∨ (a' = 3 ∧ b' = 2) := by
      have ha_le : a' ≤ 4 := by omega
      have hb_le : b' ≤ 4 := by omega
      interval_cases a' <;> interval_cases b' <;> omega
    have hprod6 : a' * b' = 6 := by
      rcases hab_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    rw [hprod6] at hd_le_prod hd_dvd
    have hd6 : d_nat = 6 := by
      interval_cases d_nat
      · exfalso; norm_num at hd_dvd
      · rfl
    have hdiscr6 : NumberField.discr F = 6 := by omega
    rw [hdiscr6] at hd_mod4
    omega
  refine ⟨a', b', ha'_ge1, hb'_ge1, hd_dvd, hchi_eq, ?_⟩
  rw [hchi_eq]
  have : (6 : ℝ) ≤ (a' + b' : ℝ) := by exact_mod_cast hab_ge6
  linarith

/-- **Unconditional All-Lattices Saller Theorem 6.13** (`DOI: 10.5281/zenodo.23682740, p. 37`,
removing the `Λ is locally split` hypothesis via `saller_conjecture_6_10`): on every full
`ℤ`-lattice `Λ ⊂ F⁴` with positively oriented `ϖ > 0`, when `q ∈ F` is totally positive and `N(q)`
is not a rational square (`K = F(√(-q))` non-biquadratic), every nonzero integral class `c` of
`e^{-L_h} B(Θ_f, q)` (`f ≠ 0`) has `χ(c)` an even positive integer, `Π(c) ∈ 4 d_F ℤ_{>0}`, and
`χ(c) ≥ 4 √d_F` (hence `χ(c) ≥ 10`). -/
theorem saller_theorem_6_13_all_lattices
    {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) (hpos : 0 < L.varpi)
    (f h q : F) (hf : f ≠ 0)
    (hq₁ : 0 < L.σ₁ q) (hq₂ : 0 < L.σ₂ q)
    (hnonbiq : ∀ r : ℚ, L.σ₁ (q * qConj q) ≠ (r : ℝ) ^ 2)
    (c : HermitianModelClass F) (hc : c.mat ≠ 0)
    (hsec : IsTwistedCMSecantClass f h q c)
    (hint : c.IsIntegralOn L) :
    (∃ m : ℤ, c.mukaiSelfPairing L = (2 * m : ℝ)) ∧
    (∃ k : ℤ, 1 ≤ k ∧ c.quarticInvariant L = (4 * NumberField.discr F * k : ℝ)) ∧
    4 * Real.sqrt (NumberField.discr F : ℝ) ≤ c.mukaiSelfPairing L ∧
    (10 : ℝ) ≤ c.mukaiSelfPairing L := by
  have hsec1 := (isTwistedCMSecantClass_iff_untwisted_mul_sq L hf h q c).mp hsec
  rcases hsec1 with ⟨c₀₀, c₁₁, c₀₁, hc_mat⟩
  rw [scaleThetaMatrix_one L.finrank_eq_two] at hc_mat
  let q' : F := q * f ^ 2
  let c₀ := mkUntwistedCMSecantClass L q' c₀₀ c₁₁ c₀₁
  obtain ⟨hchi_tw, hpi_tw⟩ := mukai_and_quartic_twist_invariant L h c c₀ hc_mat
  obtain ⟨hchi₀, hpi₀⟩ := untwisted_mukai_and_quartic_formulas L q' c₀₀ c₁₁ c₀₁
  dsimp only [c₀] at hchi_tw hpi_tw hchi₀ hpi₀
  have hf₁_ne : L.σ₁ f ≠ 0 := (map_ne_zero L.σ₁).mpr hf
  have hf₂_ne : L.σ₂ f ≠ 0 := (map_ne_zero L.σ₂).mpr hf
  have hnf_ne : qNorm f ≠ 0 := by
    intro h0
    have hR := qNorm_cast_real L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj f
    rw [h0, Rat.cast_zero] at hR
    exact mul_ne_zero hf₁_ne hf₂_ne hR.symm
  have hq'₁ : 0 < L.σ₁ q' := by
    dsimp [q']; rw [map_mul, map_pow]
    exact mul_pos hq₁ (sq_pos_of_ne_zero hf₁_ne)
  have hq'₂ : 0 < L.σ₂ q' := by
    dsimp [q']; rw [map_mul, map_pow]
    exact mul_pos hq₂ (sq_pos_of_ne_zero hf₂_ne)
  have hnonbiq' : ∀ r : ℚ, L.σ₁ q' * L.σ₂ q' ≠ (r : ℝ) ^ 2 := by
    intro r hr
    apply hnonbiq (r / qNorm f)
    rw [map_mul, ← L.σ₂_eq_conj q]
    have hnf_R : (qNorm f : ℝ) = L.σ₁ f * L.σ₂ f :=
      qNorm_cast_real L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj f
    have hnfR_ne : (qNorm f : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hnf_ne
    have hq'_prod : L.σ₁ q' * L.σ₂ q' = L.σ₁ q * L.σ₂ q * (qNorm f : ℝ) ^ 2 := by
      dsimp [q']; rw [map_mul, map_mul, map_pow, map_pow, hnf_R]; ring
    rw [hq'_prod] at hr
    push_cast
    field_simp [hnfR_ne]
    linarith
  let W := L.varpi / 4
  have hW_pos : 0 < W := by dsimp [W]; linarith
  let sq₁ := Real.sqrt (L.σ₁ q')
  let sq₂ := Real.sqrt (L.σ₂ q')
  have hsq₁ : sq₁ ^ 2 = L.σ₁ q' := Real.sq_sqrt (le_of_lt hq'₁)
  have hsq₂ : sq₂ ^ 2 = L.σ₂ q' := Real.sq_sqrt (le_of_lt hq'₂)
  have hsq₁_pos : 0 < sq₁ := Real.sqrt_pos.mpr hq'₁
  have hsq₂_pos : 0 < sq₂ := Real.sqrt_pos.mpr hq'₂
  let rR := (c₀₀ : ℝ)
  let mR := (c₁₁ : ℝ)
  let c₁ := L.σ₁ c₀₁
  let c₂ := L.σ₂ c₀₁
  let A_plus : ℝ := (sq₁ * c₁ - sq₂ * c₂) ^ 2 + (mR + sq₁ * sq₂ * rR) ^ 2
  let A_minus : ℝ := (sq₁ * c₁ + sq₂ * c₂) ^ 2 + (mR - sq₁ * sq₂ * rR) ^ 2
  have hpi_fac : c.quarticInvariant L = 4 * W ^ 2 * (A_plus * A_minus) := by
    rw [hpi_tw, hpi₀]
    dsimp [W, A_plus, A_minus, rR, mR, c₁, c₂]
    have h1 : L.σ₁ q' = sq₁ ^ 2 := hsq₁.symm
    have h2 : L.σ₂ q' = sq₂ ^ 2 := hsq₂.symm
    rw [h1, h2]
    ring
  have hparams_nonzero : ¬ (c₀₀ = 0 ∧ c₁₁ = 0 ∧ c₀₁ = 0) := by
    rintro ⟨hr0, hm0, hc01⟩
    apply hc
    rw [hc_mat]
    have hzero_mat : untwistedCMSecantMatrix q' 0 0 0 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [untwistedCMSecantMatrix, qConj_zero]
    rw [hr0, hm0, hc01, hzero_mat, Matrix.mul_zero, Matrix.zero_mul]
  clear hc_mat c₀
  have hsq_zero_pair : ∀ {u v : ℝ}, u ^ 2 + v ^ 2 = 0 → u = 0 ∧ v = 0 := by
    intro u v huv
    have hu0 : u ^ 2 ≤ 0 := by linarith [sq_nonneg v]
    have hv0 : v ^ 2 ≤ 0 := by linarith [sq_nonneg u]
    exact ⟨sq_eq_zero_iff.mp (le_antisymm hu0 (sq_nonneg u)),
      sq_eq_zero_iff.mp (le_antisymm hv0 (sq_nonneg v))⟩
  have hA_plus_pos : 0 < A_plus := by
    by_contra hle
    push Not at hle
    have hsum0 : (sq₁ * c₁ - sq₂ * c₂) ^ 2 + (mR + sq₁ * sq₂ * rR) ^ 2 = 0 :=
      le_antisymm hle (add_nonneg (sq_nonneg _) (sq_nonneg _))
    obtain ⟨h1, h2⟩ := hsq_zero_pair hsum0
    have hr0 : c₀₀ = 0 := by
      by_contra hr_ne
      have hrR_ne : rR ≠ 0 := Rat.cast_ne_zero.mpr hr_ne
      have hprod_eq : sq₁ * sq₂ = -(mR / rR) := by
        field_simp [hrR_ne]; linarith
      have hsq_eq : L.σ₁ q' * L.σ₂ q' = ((-c₁₁ / c₀₀ : ℚ) : ℝ) ^ 2 := by
        rw [← hsq₁, ← hsq₂]
        calc sq₁ ^ 2 * sq₂ ^ 2 = (sq₁ * sq₂) ^ 2 := by ring
          _ = (-(mR / rR)) ^ 2 := by rw [hprod_eq]
          _ = ((-c₁₁ / c₀₀ : ℚ) : ℝ) ^ 2 := by dsimp [mR, rR]; push_cast; ring
      exact hnonbiq' (-c₁₁ / c₀₀) hsq_eq
    have hm0 : c₁₁ = 0 := by
      have hmR0 : mR = 0 := by
        have : rR = 0 := by dsimp [rR]; rw [hr0]; simp
        rw [this, mul_zero, add_zero] at h2
        exact h2
      exact Rat.cast_injective (α := ℝ) (by simpa [mR] using hmR0)
    have hc01_0 : c₀₁ = 0 := by
      by_contra hc_ne
      have hc2_ne : c₂ ≠ 0 := (map_ne_zero L.σ₂).mpr hc_ne
      have hqc_eq : L.σ₁ (q' * c₀₁ ^ 2) = L.σ₂ (q' * c₀₁ ^ 2) := by
        simp only [map_mul, map_pow]
        have : sq₁ * c₁ = sq₂ * c₂ := by linarith
        calc L.σ₁ q' * c₁ ^ 2 = (sq₁ * c₁) ^ 2 := by rw [← hsq₁]; ring
          _ = (sq₂ * c₂) ^ 2 := by rw [this]
          _ = L.σ₂ q' * c₂ ^ 2 := by rw [← hsq₂]; ring
      have hqc_conj : qConj (q' * c₀₁ ^ 2) = q' * c₀₁ ^ 2 := by
        apply L.σ₁.injective
        rw [← L.σ₂_eq_conj, hqc_eq]
      let t_rat : ℚ := Algebra.trace ℚ F (q' * c₀₁ ^ 2) / 2
      have hqc_rat : q' * c₀₁ ^ 2 = algebraMap ℚ F t_rat := by
        have hadd := add_qConj (q' * c₀₁ ^ 2)
        rw [hqc_conj] at hadd
        dsimp [t_rat]
        apply L.σ₁.injective
        have h1 := congrArg L.σ₁ hadd
        simp only [map_add, map_div₀, map_algebraMap_rat, map_ofNat] at h1 ⊢
        linarith
      have hnc_ne : qNorm c₀₁ ≠ 0 := by
        intro h0
        have hR := qNorm_cast_real L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj c₀₁
        rw [h0, Rat.cast_zero] at hR
        exact mul_ne_zero ((map_ne_zero L.σ₁).mpr hc_ne) hc2_ne hR.symm
      have hsq_eq : L.σ₁ q' * L.σ₂ q' = ((t_rat / qNorm c₀₁ : ℚ) : ℝ) ^ 2 := by
        have hs1 := congrArg L.σ₁ hqc_rat
        have hs2 := congrArg L.σ₂ hqc_rat
        simp only [map_mul, map_pow, map_algebraMap_rat] at hs1 hs2
        have hnc_R := qNorm_cast_real L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj c₀₁
        have hncR_ne : (qNorm c₀₁ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hnc_ne
        have hprod_t : L.σ₁ q' * L.σ₂ q' * (qNorm c₀₁ : ℝ) ^ 2 = (t_rat : ℝ) ^ 2 := by
          rw [hnc_R]
          calc L.σ₁ q' * L.σ₂ q' * (c₁ * c₂) ^ 2
              = (L.σ₁ q' * c₁ ^ 2) * (L.σ₂ q' * c₂ ^ 2) := by ring
            _ = (t_rat : ℝ) ^ 2 := by dsimp [c₁, c₂]; rw [hs1, hs2]; ring
        push_cast
        field_simp [hncR_ne]
        linarith
      exact hnonbiq' (t_rat / qNorm c₀₁) hsq_eq
    exact hparams_nonzero ⟨hr0, hm0, hc01_0⟩
  have hA_minus_pos : 0 < A_minus := by
    by_contra hle
    push Not at hle
    have hsum0 : (sq₁ * c₁ + sq₂ * c₂) ^ 2 + (mR - sq₁ * sq₂ * rR) ^ 2 = 0 :=
      le_antisymm hle (add_nonneg (sq_nonneg _) (sq_nonneg _))
    obtain ⟨h1, h2⟩ := hsq_zero_pair hsum0
    have hr0 : c₀₀ = 0 := by
      by_contra hr_ne
      have hrR_ne : rR ≠ 0 := Rat.cast_ne_zero.mpr hr_ne
      have hprod_eq : sq₁ * sq₂ = mR / rR := by
        field_simp [hrR_ne]; linarith
      have hsq_eq : L.σ₁ q' * L.σ₂ q' = ((c₁₁ / c₀₀ : ℚ) : ℝ) ^ 2 := by
        rw [← hsq₁, ← hsq₂]
        calc sq₁ ^ 2 * sq₂ ^ 2 = (sq₁ * sq₂) ^ 2 := by ring
          _ = (mR / rR) ^ 2 := by rw [hprod_eq]
          _ = ((c₁₁ / c₀₀ : ℚ) : ℝ) ^ 2 := by dsimp [mR, rR]; push_cast; ring
      exact hnonbiq' (c₁₁ / c₀₀) hsq_eq
    have hm0 : c₁₁ = 0 := by
      have hmR0 : mR = 0 := by
        have : rR = 0 := by dsimp [rR]; rw [hr0]; simp
        rw [this, mul_zero, sub_zero] at h2
        exact h2
      exact Rat.cast_injective (α := ℝ) (by simpa [mR] using hmR0)
    have hc01_0 : c₀₁ = 0 := by
      by_contra hc_ne
      have hc2_ne : c₂ ≠ 0 := (map_ne_zero L.σ₂).mpr hc_ne
      have hqc_eq : L.σ₁ (q' * c₀₁ ^ 2) = L.σ₂ (q' * c₀₁ ^ 2) := by
        simp only [map_mul, map_pow]
        have : sq₁ * c₁ = -(sq₂ * c₂) := by linarith
        calc L.σ₁ q' * c₁ ^ 2 = (sq₁ * c₁) ^ 2 := by rw [← hsq₁]; ring
          _ = (-(sq₂ * c₂)) ^ 2 := by rw [this]
          _ = L.σ₂ q' * c₂ ^ 2 := by rw [← hsq₂]; ring
      have hqc_conj : qConj (q' * c₀₁ ^ 2) = q' * c₀₁ ^ 2 := by
        apply L.σ₁.injective
        rw [← L.σ₂_eq_conj, hqc_eq]
      let t_rat : ℚ := Algebra.trace ℚ F (q' * c₀₁ ^ 2) / 2
      have hqc_rat : q' * c₀₁ ^ 2 = algebraMap ℚ F t_rat := by
        have hadd := add_qConj (q' * c₀₁ ^ 2)
        rw [hqc_conj] at hadd
        dsimp [t_rat]
        apply L.σ₁.injective
        have h1 := congrArg L.σ₁ hadd
        simp only [map_add, map_div₀, map_algebraMap_rat, map_ofNat] at h1 ⊢
        linarith
      have hnc_ne : qNorm c₀₁ ≠ 0 := by
        intro h0
        have hR := qNorm_cast_real L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj c₀₁
        rw [h0, Rat.cast_zero] at hR
        exact mul_ne_zero ((map_ne_zero L.σ₁).mpr hc_ne) hc2_ne hR.symm
      have hsq_eq : L.σ₁ q' * L.σ₂ q' = ((t_rat / qNorm c₀₁ : ℚ) : ℝ) ^ 2 := by
        have hs1 := congrArg L.σ₁ hqc_rat
        have hs2 := congrArg L.σ₂ hqc_rat
        simp only [map_mul, map_pow, map_algebraMap_rat] at hs1 hs2
        have hnc_R := qNorm_cast_real L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj c₀₁
        have hncR_ne : (qNorm c₀₁ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hnc_ne
        have hprod_t : L.σ₁ q' * L.σ₂ q' * (qNorm c₀₁ : ℝ) ^ 2 = (t_rat : ℝ) ^ 2 := by
          rw [hnc_R]
          calc L.σ₁ q' * L.σ₂ q' * (c₁ * c₂) ^ 2
              = (L.σ₁ q' * c₁ ^ 2) * (L.σ₂ q' * c₂ ^ 2) := by ring
            _ = (t_rat : ℝ) ^ 2 := by dsimp [c₁, c₂]; rw [hs1, hs2]; ring
        push_cast
        field_simp [hncR_ne]
        linarith
      exact hnonbiq' (t_rat / qNorm c₀₁) hsq_eq
    exact hparams_nonzero ⟨hr0, hm0, hc01_0⟩
  have hpi_pos : 0 < c.quarticInvariant L := by
    rw [hpi_fac]
    exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hW_pos)) (mul_pos hA_plus_pos hA_minus_pos)
  obtain ⟨m_chi, hm_chi⟩ := mukaiSelfPairing_even_int_of_isIntegralOn L c hint
  obtain ⟨k_pi, hk_pi⟩ := saller_conjecture_6_10 L c hint
  have hd_ge5 := (five_le_discr_and_mod_four L.finrank_eq_two L.σ₁ L.σ₂
    L.embeddings_ne L.σ₂_eq_conj).1
  have hk_ge1 : 1 ≤ k_pi := by
    have hpos_R : (0 : ℝ) < (4 * NumberField.discr F * k_pi : ℝ) := hk_pi ▸ hpi_pos
    have hd_pos_R : (0 : ℝ) < (4 * NumberField.discr F : ℝ) := by
      have : (5 : ℝ) ≤ (NumberField.discr F : ℝ) := by exact_mod_cast hd_ge5
      linarith
    have hk_pos_R : (0 : ℝ) < (k_pi : ℝ) := by nlinarith
    have hk_pos : (0 : ℤ) < k_pi := by exact_mod_cast hk_pos_R
    omega
  have hchi_nonneg : 0 ≤ c.mukaiSelfPairing L := by
    rw [hchi_tw, hchi₀]
    have h1 : 0 ≤ L.σ₁ q' * c₁ ^ 2 + L.σ₂ q' * c₂ ^ 2 + mR ^ 2 + L.σ₁ q' * L.σ₂ q' * rR ^ 2 := by
      positivity
    exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hW_pos)) h1
  have hchi_sq_ge : 4 * c.quarticInvariant L ≤ (c.mukaiSelfPairing L) ^ 2 := by
    have hdiff_nonneg :
        0 ≤ 64 * W ^ 2 * (L.σ₁ q' * L.σ₂ q') * (mR * rR - c₁ * c₂) ^ 2 := by
      positivity
    have hident : (c.mukaiSelfPairing L) ^ 2 - 4 * c.quarticInvariant L =
        64 * W ^ 2 * (L.σ₁ q' * L.σ₂ q') * (mR * rR - c₁ * c₂) ^ 2 := by
      rw [hchi_tw, hchi₀, hpi_tw, hpi₀]
      dsimp [W, rR, mR, c₁, c₂]
      ring
    exact sub_nonneg.mp (hident ▸ hdiff_nonneg)
  clear hchi_tw hpi_tw hchi₀ hpi₀ hpi_fac
  have hpi_ge_4d : 4 * (NumberField.discr F : ℝ) ≤ c.quarticInvariant L := by
    rw [hk_pi]
    have hkR : (1 : ℝ) ≤ (k_pi : ℝ) := by exact_mod_cast hk_ge1
    have hdR : (0 : ℝ) ≤ (NumberField.discr F : ℝ) := by
      have : (5 : ℝ) ≤ (NumberField.discr F : ℝ) := by exact_mod_cast hd_ge5
      linarith
    nlinarith
  have hchi_sq_16d : (4 * Real.sqrt (NumberField.discr F : ℝ)) ^ 2 ≤ (c.mukaiSelfPairing L) ^ 2 := by
    have hdR_nonneg : (0 : ℝ) ≤ (NumberField.discr F : ℝ) := by
      have : (5 : ℝ) ≤ (NumberField.discr F : ℝ) := by exact_mod_cast hd_ge5
      linarith
    calc (4 * Real.sqrt (NumberField.discr F : ℝ)) ^ 2
        = 16 * (Real.sqrt (NumberField.discr F : ℝ)) ^ 2 := by ring
      _ = 16 * (NumberField.discr F : ℝ) := by rw [Real.sq_sqrt hdR_nonneg]
      _ ≤ 4 * c.quarticInvariant L := by linarith
      _ ≤ (c.mukaiSelfPairing L) ^ 2 := hchi_sq_ge
  have hchi_ge_sqrt : 4 * Real.sqrt (NumberField.discr F : ℝ) ≤ c.mukaiSelfPairing L := by
    have hlhs_nonneg : 0 ≤ 4 * Real.sqrt (NumberField.discr F : ℝ) := by positivity
    nlinarith [sq_nonneg (c.mukaiSelfPairing L - 4 * Real.sqrt (NumberField.discr F : ℝ))]
  have hchi_ge_10 : (10 : ℝ) ≤ c.mukaiSelfPairing L := by
    have hdR5 : (5 : ℝ) ≤ (NumberField.discr F : ℝ) := by exact_mod_cast hd_ge5
    have hsq80 : (80 : ℝ) ≤ (2 * (m_chi : ℝ)) ^ 2 := by
      rw [← hm_chi]
      have h16d : (80 : ℝ) ≤ 16 * (NumberField.discr F : ℝ) := by linarith
      have hdR_nonneg : (0 : ℝ) ≤ (NumberField.discr F : ℝ) := by linarith
      have hlhs_eq : (4 * Real.sqrt (NumberField.discr F : ℝ)) ^ 2 =
          16 * (NumberField.discr F : ℝ) := by
        calc (4 * Real.sqrt (NumberField.discr F : ℝ)) ^ 2
            = 16 * (Real.sqrt (NumberField.discr F : ℝ)) ^ 2 := by ring
          _ = 16 * (NumberField.discr F : ℝ) := by rw [Real.sq_sqrt hdR_nonneg]
      linarith
    have hm_nonneg : (0 : ℝ) ≤ (m_chi : ℝ) := by linarith [hchi_nonneg, hm_chi]
    have hm_gt4 : (4 : ℝ) < (m_chi : ℝ) := by nlinarith
    have hm_z_gt4 : (4 : ℤ) < m_chi := by exact_mod_cast hm_gt4
    have hm_z_ge5 : (5 : ℤ) ≤ m_chi := by omega
    have hm_R_ge5 : (5 : ℝ) ≤ (m_chi : ℝ) := by exact_mod_cast hm_z_ge5
    rw [hm_chi]
    linarith
  exact ⟨⟨m_chi, hm_chi⟩, ⟨k_pi, hk_ge1, hk_pi⟩, hchi_ge_sqrt, hchi_ge_10⟩

/-! ### Part 3: Local Splitting Predicate and Saller's Lemma 6.9 Family `R_f⁴ = (ℤ + f 𝓞_F)⁴` -/

/-- Formalization of Saller's local splitting at a rational prime `ℓ` (`Definition 5.1, p. 26` and
`Lemma 6.9, p. 35`): `(F⁴, E)` decomposes as an `L.E`-orthogonal direct sum `A ⊕ B` of two
`2`-dimensional `F`-planes (`IsCompl A B`, `finrank_F A = finrank_F B = 2`) such that the
localization `Λ_(ℓ) = ℤ_(ℓ) · Λ` splits as `(Λ_(ℓ) ∩ A) ⊕ (Λ_(ℓ) ∩ B)` — i.e. every `v ∈ Λ`
decomposes as `v = a + b` (`a ∈ A`, `b ∈ B`) where clearing denominators prime to `ℓ` lands in `Λ`. -/
def IsLocallySplitAtPrime {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) (ℓ : ℕ) : Prop :=
  ∃ A B : Submodule F (Fin 4 → F),
    IsCompl A B ∧
    Module.finrank F A = 2 ∧
    Module.finrank F B = 2 ∧
    (∀ a ∈ A, ∀ b ∈ B, L.E a b = 0) ∧
    ∀ v ∈ L.lattice, ∃ a ∈ A, ∃ b ∈ B,
      v = a + b ∧
      (∃ d₁ : ℤ, ¬ ((ℓ : ℤ) ∣ d₁) ∧ d₁ • a ∈ L.lattice) ∧
      (∃ d₂ : ℤ, ¬ ((ℓ : ℤ) ∣ d₂) ∧ d₂ • b ∈ L.lattice)

/-- Saller's locally split lattice predicate across all rational primes `ℓ` (`Definition 5.1`). -/
def IsLocallySplitLattice {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) : Prop :=
  ∀ ℓ : ℕ, Nat.Prime ℓ → IsLocallySplitAtPrime L ℓ

/-- Construct `Module.Basis (Fin 2) ℤ (𝓞_F)` from `![1, ω]` when `1` and `ω` span `𝓞_F` over `ℤ`. -/
private def intBasisOfOneOmega {F : Type*} [Field F] [NumberField F]
    (hdeg : Module.finrank ℚ F = 2)
    (ω : NumberField.RingOfIntegers F)
    (hbasis : ∀ z : NumberField.RingOfIntegers F,
      ∃ m n : ℤ, z = (m : NumberField.RingOfIntegers F) + n * ω) :
    Module.Basis (Fin 2) ℤ (NumberField.RingOfIntegers F) :=
  Module.Basis.mk (v := ![(1 : NumberField.RingOfIntegers F), ω])
    (by
      obtain ⟨b₁, hb₁0⟩ := exists_one_omega_basis (F := F) hdeg
      let m₀ : ℤ := b₁.repr ω 0
      let n₀ : ℤ := b₁.repr ω 1
      have hω_eq : ω = m₀ • b₁ 0 + n₀ • b₁ 1 := by
        have hs := (b₁.sum_repr ω).symm
        rwa [Fin.sum_univ_two] at hs
      obtain ⟨m₁, n₁, hω₁⟩ := hbasis (b₁ 1)
      have hn₀_ne : n₀ ≠ 0 := by
        intro h0
        have hω_0 : ω = m₀ • b₁ 0 := by rw [hω_eq, h0, zero_smul, add_zero]
        have hb₁1_eq : b₁ 1 = (m₁ + n₁ * m₀) • b₁ 0 := by
          calc b₁ 1 = (m₁ : NumberField.RingOfIntegers F) + n₁ * ω := hω₁
            _ = m₁ • (1 : NumberField.RingOfIntegers F) + n₁ • ω := by simp [zsmul_eq_mul]
            _ = m₁ • b₁ 0 + n₁ • (m₀ • b₁ 0) := by rw [← hb₁0, hω_0]
            _ = (m₁ + n₁ * m₀) • b₁ 0 := by rw [add_smul, mul_smul]
        have hdiff : (-(m₁ + n₁ * m₀)) • b₁ 0 + (1 : ℤ) • b₁ 1 = 0 := by
          rw [neg_smul, one_smul, hb₁1_eq, neg_add_cancel]
        have hl := Fintype.linearIndependent_iff.mp b₁.linearIndependent
          ![-(m₁ + n₁ * m₀), 1] (by simpa [Fin.sum_univ_two] using hdiff)
        exact (one_ne_zero : (1 : ℤ) ≠ 0) (by simpa using hl 1)
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_two] at hc
      change c 0 • (1 : NumberField.RingOfIntegers F) + c 1 • ω = 0 at hc
      rw [← hb₁0, hω_eq] at hc
      have hcomb : (c 0 + c 1 * m₀) • b₁ 0 + (c 1 * n₀) • b₁ 1 = 0 := by
        have h1 : c 0 • b₁ 0 + c 1 • (m₀ • b₁ 0 + n₀ • b₁ 1) =
            (c 0 + c 1 * m₀) • b₁ 0 + (c 1 * n₀) • b₁ 1 := by
          rw [smul_add, ← mul_smul, ← mul_smul, add_smul, add_assoc]
        rwa [← h1]
      have hl := Fintype.linearIndependent_iff.mp b₁.linearIndependent
        ![c 0 + c 1 * m₀, c 1 * n₀] (by simpa [Fin.sum_univ_two] using hcomb)
      have hc1 : c 1 = 0 := (mul_eq_zero.mp (by simpa using hl 1)).resolve_right hn₀_ne
      have hc0 : c 0 = 0 := by
        have h0 : c 0 + c 1 * m₀ = 0 := by simpa using hl 0
        rw [hc1, zero_mul, add_zero] at h0
        exact h0
      intro i; fin_cases i <;> assumption)
    (by
      intro z _
      obtain ⟨m, n, hmn⟩ := hbasis z
      rw [hmn]
      have heq : (m : NumberField.RingOfIntegers F) + n * ω =
          m • (![1, ω] 0) + n • (![1, ω] 1) := by
        simp [zsmul_eq_mul]
      rw [heq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))

/-- Saller's `Lemma 6.9` `F`-bilinear alternating form `E = e₀₁ + e₂₃ + ω e₀₂` on `F⁴`. -/
def lemma69AltForm {F : Type*} [Field F] (ω_F : F) :
    (Fin 4 → F) →ₗ[F] (Fin 4 → F) →ₗ[F] F where
  toFun u :=
    { toFun := fun v =>
        (u 0 * v 1 - u 1 * v 0) + (u 2 * v 3 - u 3 * v 2) + ω_F * (u 0 * v 2 - u 2 * v 0)
      map_add' := fun v w => by simp; ring
      map_smul' := fun c v => by simp; ring }
  map_add' u₁ u₂ := by ext v; simp; ring
  map_smul' c u := by ext v; simp; ring

/-- Saller's `Lemma 6.9` lattice `R_f⁴ = (ℤ + f 𝓞_F)⁴ ⊂ F⁴` equipped with `E = e₀₁ + e₂₃ + ω e₀₂`. -/
def lemma69Lattice {F : Type*} [Field F] [NumberField F]
    (hdeg : Module.finrank ℚ F = 2)
    (σ₁ σ₂ : F →+* ℝ) (hne : σ₁ ≠ σ₂) (hconj : ∀ x : F, σ₂ x = σ₁ (qConj x))
    (ω : NumberField.RingOfIntegers F)
    (hbasis : ∀ z : NumberField.RingOfIntegers F,
      ∃ m n : ℤ, z = (m : NumberField.RingOfIntegers F) + n * ω)
    (f : ℕ) (hf : 1 ≤ f) : RMFourfoldLattice F where
  finrank_eq_two := hdeg
  σ₁ := σ₁
  σ₂ := σ₂
  embeddings_ne := hne
  σ₂_eq_conj := hconj
  E := lemma69AltForm (ω : F)
  E_alt v := by dsimp [lemma69AltForm]; ring
  E_nondeg u hu := by
    have h0 : u 0 = 0 := by
      have := hu (Pi.single 1 1)
      simpa [lemma69AltForm] using this
    have h2 : u 2 = 0 := by
      have := hu (Pi.single 3 1)
      simpa [lemma69AltForm] using this
    have h1 : u 1 = 0 := by
      have := hu (Pi.single 0 1)
      simp [lemma69AltForm, h0, h2] at this
      exact this
    have h3 : u 3 = 0 := by
      have := hu (Pi.single 2 1)
      simp [lemma69AltForm, h0, h2] at this
      exact this
    ext r; fin_cases r <;> assumption
  basisVec k :=
    Pi.single ⟨k.val / 2, by omega⟩ (if k.val % 2 = 0 then 1 else (f : F) * (ω : F))
  basis_linIndep := by
    let b_int := intBasisOfOneOmega hdeg ω hbasis
    let bQ := ratBasisOfIntBasis hdeg b_int
    have hbQ0 : bQ 0 = 1 := by simp [bQ, ratBasisOfIntBasis, b_int, intBasisOfOneOmega]
    have hbQ1 : bQ 1 = (ω : F) := by simp [bQ, ratBasisOfIntBasis, b_int, intBasisOfOneOmega]
    have hfQ_ne : (f : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcoord : ∀ r : Fin 4,
        c ⟨2 * r.val, by omega⟩ • bQ 0 + (c ⟨2 * r.val + 1, by omega⟩ * (f : ℚ)) • bQ 1 = 0 := by
      intro r
      have hr := congrFun hc r
      rw [Fin.sum_univ_eight] at hr
      rw [hbQ0, hbQ1]
      fin_cases r <;>
        { simp [Algebra.smul_def] at hr ⊢
          linear_combination hr }
    have hpair : ∀ r : Fin 4,
        c ⟨2 * r.val, by omega⟩ = 0 ∧ c ⟨2 * r.val + 1, by omega⟩ = 0 := by
      intro r
      have hl := Fintype.linearIndependent_iff.mp bQ.linearIndependent
        ![c ⟨2 * r.val, by omega⟩, c ⟨2 * r.val + 1, by omega⟩ * (f : ℚ)]
        (by simpa [Fin.sum_univ_two] using hcoord r)
      have h0 : c ⟨2 * r.val, by omega⟩ = 0 := by simpa using hl 0
      have h1f : c ⟨2 * r.val + 1, by omega⟩ * (f : ℚ) = 0 := by simpa using hl 1
      exact ⟨h0, (mul_eq_zero.mp h1f).resolve_right hfQ_ne⟩
    intro k
    fin_cases k
    · exact (hpair 0).1
    · exact (hpair 0).2
    · exact (hpair 1).1
    · exact (hpair 1).2
    · exact (hpair 2).1
    · exact (hpair 2).2
    · exact (hpair 3).1
    · exact (hpair 3).2

private lemma lemma69AltForm_pfaffian {F : Type*} [Field F] (ω_F : F)
    (v : Fin 4 → (Fin 4 → F)) :
    let E := lemma69AltForm ω_F
    E (v 0) (v 1) * E (v 2) (v 3) -
      E (v 0) (v 2) * E (v 1) (v 3) +
      E (v 0) (v 3) * E (v 1) (v 2) =
      (Matrix.of v).det := by
  intro E
  rw [det_fin4_field]
  dsimp [E, lemma69AltForm, Matrix.of_apply]
  ring

private lemma lemma69Lattice_varpi {F : Type*} [Field F] [NumberField F]
    (hdeg : Module.finrank ℚ F = 2)
    (σ₁ σ₂ : F →+* ℝ) (hne : σ₁ ≠ σ₂) (hconj : ∀ x : F, σ₂ x = σ₁ (qConj x))
    (ω : NumberField.RingOfIntegers F)
    (hbasis : ∀ z : NumberField.RingOfIntegers F,
      ∃ m n : ℤ, z = (m : NumberField.RingOfIntegers F) + n * ω)
    (f : ℕ) (hf : 1 ≤ f) :
    (lemma69Lattice hdeg σ₁ σ₂ hne hconj ω hbasis f hf).varpi =
      4 * (NumberField.discr F : ℝ) ^ 2 * (f : ℝ) ^ 4 := by
  let L := lemma69Lattice hdeg σ₁ σ₂ hne hconj ω hbasis f hf
  let b_int := intBasisOfOneOmega hdeg ω hbasis
  have hb0 : b_int 0 = 1 := by simp [b_int, intBasisOfOneOmega]
  let bQ := ratBasisOfIntBasis L.finrank_eq_two b_int
  have hbQ0 : bQ 0 = 1 := by simp [bQ, ratBasisOfIntBasis, hb0]
  have hbQ1 : bQ 1 = (ω : F) := by simp [bQ, ratBasisOfIntBasis, b_int, intBasisOfOneOmega]
  let Q : OrthogSympQuadruple L.E :=
    { e₁ := Pi.single 0 1
      f₁ := Pi.single 1 1
      e₂ := Pi.single 2 1 - (ω : F) • Pi.single 1 1
      f₂ := Pi.single 3 1
      s_ne := by change lemma69AltForm (ω : F) _ _ ≠ 0; simp [lemma69AltForm]
      t_ne := by change lemma69AltForm (ω : F) _ _ ≠ 0; simp [lemma69AltForm]
      e₁_e₂ := by change lemma69AltForm (ω : F) _ _ = 0; simp [lemma69AltForm, Algebra.smul_def]
      e₁_f₂ := by change lemma69AltForm (ω : F) _ _ = 0; simp [lemma69AltForm]
      f₁_e₂ := by change lemma69AltForm (ω : F) _ _ = 0; simp [lemma69AltForm]
      f₁_f₂ := by change lemma69AltForm (ω : F) _ _ = 0; simp [lemma69AltForm] }
  have hs1 : L.E Q.e₁ Q.f₁ = 1 := by
    change lemma69AltForm (ω : F) _ _ = 1; simp [Q, lemma69AltForm]
  have ht1 : L.E Q.e₂ Q.f₂ = 1 := by
    change lemma69AltForm (ω : F) _ _ = 1; simp [Q, lemma69AltForm]
  have hvp := varpi_eq_four_mul_orthogSymp_det L b_int hb0 Q
  let b8 := Q.ratBasis L.E_alt bQ
  let M_Q : Matrix (Fin 8) (Fin 8) ℚ := Matrix.of fun i k => b8.repr (L.basisVec i) k
  dsimp only [bQ, b8, M_Q] at hvp
  have hqn1 : qNorm (1 : F) = 1 := by
    simpa using qNorm_ratCast L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj 1
  rw [hs1, ht1, hqn1] at hvp
  have hf_repr : ∀ u : Fin 4 → F,
      (Q.fBasis L.E_alt).repr u 0 = u 0 ∧
      (Q.fBasis L.E_alt).repr u 1 = u 1 + (ω : F) * u 2 ∧
      (Q.fBasis L.E_alt).repr u 2 = u 2 ∧
      (Q.fBasis L.E_alt).repr u 3 = u 3 := by
    intro u
    obtain ⟨hf0, hf1, hf2, hf3⟩ := Q.fBasis_repr L.E_alt u
    rw [hs1, inv_one, one_mul] at hf0
    rw [hs1, inv_one, neg_one_mul] at hf1
    rw [ht1, inv_one, one_mul] at hf2
    rw [ht1, inv_one, neg_one_mul] at hf3
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hf0]; change lemma69AltForm (ω : F) u _ = _; simp [Q, lemma69AltForm]
    · rw [hf1]; change -lemma69AltForm (ω : F) u _ = _; simp [Q, lemma69AltForm]; ring
    · rw [hf2]; change lemma69AltForm (ω : F) u _ = _; simp [Q, lemma69AltForm]
    · rw [hf3]; change -lemma69AltForm (ω : F) u _ = _
      simp [Q, lemma69AltForm, Algebra.smul_def]; ring
  have hbv_eval : ∀ (m : Fin 8) (r : Fin 4),
      L.basisVec m r =
        if m.val / 2 = r.val then (if m.val % 2 = 0 then 1 else (f : F) * (ω : F)) else 0 := by
    intro m r
    dsimp [L, lemma69Lattice]
    by_cases h : (⟨m.val / 2, by omega⟩ : Fin 4) = r
    · have hv : m.val / 2 = r.val := congrArg Fin.val h
      rw [h, Pi.single_eq_same]; simp only [hv, ↓reduceIte]
    · have hv : m.val / 2 ≠ r.val := fun he => h (Fin.ext he)
      rw [Pi.single_eq_of_ne' h]; simp only [hv, ↓reduceIte]
  have hf_bv : ∀ (m : Fin 8) (r : Fin 4),
      r.val ≥ m.val / 2 →
      (Q.fBasis L.E_alt).repr (L.basisVec m) r = L.basisVec m r := by
    intro m r hge
    obtain ⟨hr0, hr1, hr2, hr3⟩ := hf_repr (L.basisVec m)
    match r with
    | ⟨0, _⟩ => exact hr0
    | ⟨1, _⟩ =>
      refine hr1.trans ?_
      have hne2 : m.val / 2 ≠ 2 := by change 1 ≥ m.val / 2 at hge; omega
      have hz2 : L.basisVec m 2 = 0 := by
        rw [hbv_eval m 2]; simp only [show (2 : Fin 4).val = 2 from rfl, hne2, ↓reduceIte]
      rw [hz2, mul_zero, add_zero]; rfl
    | ⟨2, _⟩ => exact hr2
    | ⟨3, _⟩ => exact hr3
  have hbQ_one_1 : bQ.repr 1 1 = 0 := by rw [← hbQ0]; simp
  have hM_upper_T : ∀ i j : Fin 8, j < i → (M_Qᵀ) i j = 0 := by
    intro i j hji
    change b8.repr (L.basisVec j) i = 0
    dsimp [b8]
    rw [Q.ratBasis_repr L.E_alt bQ (L.basisVec j) i]
    have hlt_val : j.val < i.val := hji
    have hge : (⟨i.val / 2, by omega⟩ : Fin 4).val ≥ j.val / 2 := by dsimp; omega
    rw [hf_bv j ⟨i.val / 2, by omega⟩ hge, hbv_eval j ⟨i.val / 2, by omega⟩]
    dsimp only
    by_cases hdiv : j.val / 2 = i.val / 2
    · have hj_even : j.val % 2 = 0 := by omega
      have hi_odd : i.val % 2 = 1 := by omega
      simp only [hdiv, hj_even, ↓reduceIte]
      have hi1 : (⟨i.val % 2, by omega⟩ : Fin 2) = 1 := Fin.ext hi_odd
      rw [hi1, hbQ_one_1]
    · simp only [hdiv, ↓reduceIte, map_zero]; rfl
  have hMQ_det : M_Q.det = (f : ℚ) ^ 4 := by
    rw [← Matrix.det_transpose M_Q, det_of_upper_tri (M_Qᵀ) hM_upper_T, Fin.prod_univ_eight]
    have hbQ_one_0 : bQ.repr 1 0 = 1 := by rw [← hbQ0]; simp
    have hbQ_fw_1 : bQ.repr ((f : F) * (ω : F)) 1 = (f : ℚ) := by
      have hfw : (f : F) * (ω : F) = (f : ℚ) • bQ 1 := by
        rw [hbQ1]; simp [Algebra.smul_def]
      rw [hfw, map_smul]; simp
    have hd : ∀ m : Fin 8,
        (M_Qᵀ) m m = (if m.val % 2 = 0 then (1 : ℚ) else (f : ℚ)) := by
      intro m
      change b8.repr (L.basisVec m) m = _
      dsimp [b8]
      rw [Q.ratBasis_repr L.E_alt bQ (L.basisVec m) m,
        hf_bv m ⟨m.val / 2, by omega⟩ (le_refl _),
        hbv_eval m ⟨m.val / 2, by omega⟩]
      simp only [↓reduceIte]
      by_cases hm : m.val % 2 = 0
      · have hm0 : (⟨m.val % 2, by omega⟩ : Fin 2) = 0 := Fin.ext hm
        rw [hm0]; simp only [hm, ↓reduceIte, hbQ_one_0]
      · have hm1 : (⟨m.val % 2, by omega⟩ : Fin 2) = 1 := Fin.ext (Nat.mod_two_ne_zero.mp hm)
        rw [hm1]; simp only [hm, ↓reduceIte, hbQ_fw_1]
    simp only [hd]
    dsimp
    ring
  rw [hvp, hMQ_det]
  push_cast
  ring

private lemma lemma69Lattice_quarticValueSubgroup_iff {F : Type*} [Field F] [NumberField F]
    (hdeg : Module.finrank ℚ F = 2)
    (σ₁ σ₂ : F →+* ℝ) (hne : σ₁ ≠ σ₂) (hconj : ∀ x : F, σ₂ x = σ₁ (qConj x))
    (ω : NumberField.RingOfIntegers F)
    (hbasis : ∀ z : NumberField.RingOfIntegers F,
      ∃ m n : ℤ, z = (m : NumberField.RingOfIntegers F) + n * ω)
    (f : ℕ) (hf : 1 ≤ f) :
    let L := lemma69Lattice hdeg σ₁ σ₂ hne hconj ω hbasis f hf
    ∀ n : ℤ, n ∈ quarticValueSubgroup L ↔
      (4 * NumberField.discr F * (f : ℤ) ^ 2) ∣ n := by
  intro L
  let b_int := intBasisOfOneOmega hdeg ω hbasis
  have hb0 : b_int 0 = 1 := by simp [b_int, intBasisOfOneOmega]
  have hb1 : (b_int 1 : F) = (ω : F) := by simp [b_int, intBasisOfOneOmega]
  have hvp : L.varpi = 4 * (NumberField.discr F : ℝ) ^ 2 * (f : ℝ) ^ 4 :=
    lemma69Lattice_varpi hdeg σ₁ σ₂ hne hconj ω hbasis f hf
  have hdiscr_sub : (NumberField.discr F : ℝ) = (L.σ₁ (ω : F) - L.σ₂ (ω : F)) ^ 2 := by
    have hd := discr_cast_real_eq_sub_sq L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj b_int hb0
    rwa [hb1] at hd
  -- Step 1: Every `m ∈ deg4ValueSubgroup L` is divisible by `d_F * f²`.
  have hdeg4_dvd : ∀ m ∈ deg4ValueSubgroup L, (NumberField.discr F * (f : ℤ) ^ 2) ∣ m := by
    intro m hm
    refine AddSubgroup.closure_induction
      (p := fun x _ => (NumberField.discr F * (f : ℤ) ^ 2) ∣ x)
      (fun x hx => ?_) (dvd_zero _) (fun _ _ _ _ h1 h2 => dvd_add h1 h2)
      (fun _ _ h1 => h1.neg_right) hm
    rcases hx with ⟨C, _hpure, hCint, hCx⟩
    let uVec : Fin 2 → (Fin 4 → F) := fun i =>
      if i = 0 then L.basisVec 0 else L.basisVec 1
    let wVec : Fin 2 → (Fin 4 → F) := fun j =>
      if j = 0 then L.basisVec 4 else L.basisVec 5
    have hP_int : ∀ i j : Fin 2, ∃ z : ℤ,
        C.degreeForm L 2 ![uVec i, L.basisVec 2, wVec j, L.basisVec 6] = (z : ℝ) := by
      intro i j
      refine hCint 2 (by decide) ![uVec i, L.basisVec 2, wVec j, L.basisVec 6] (fun k => ?_)
      fin_cases k
      · fin_cases i <;> exact Submodule.subset_span ⟨_, rfl⟩
      · exact Submodule.subset_span ⟨2, rfl⟩
      · fin_cases j <;> exact Submodule.subset_span ⟨_, rfl⟩
      · exact Submodule.subset_span ⟨6, rfl⟩
    choose P_fn hP_fn using hP_int
    let P_Z : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of P_fn
    let a₁ := 2 * L.σ₁ (C.mat 2 0)
    let a₂ := 2 * L.σ₁ (C.mat 0 2)
    let b := L.σ₁ (C.mat 1 1)
    have hP_entry : ∀ i j : Fin 2,
        (P_Z i j : ℝ) =
          let ξ := L.E (uVec i) (L.basisVec 2)
          let η := L.E (wVec j) (L.basisVec 6)
          a₁ * L.σ₁ ξ * L.σ₁ η +
          b * (L.σ₁ ξ * L.σ₂ η + L.σ₂ ξ * L.σ₁ η) +
          a₂ * L.σ₂ ξ * L.σ₂ η := by
      intro i j
      dsimp [P_Z]
      rw [← hP_fn i j]
      have horth1 : L.E (L.basisVec 2) (wVec j) = 0 := by
        fin_cases j <;>
          { change lemma69AltForm (ω : F) _ _ = 0
            simp [L, lemma69Lattice, wVec, lemma69AltForm] }
      have horth2 : L.E (L.basisVec 2) (L.basisVec 6) = 0 := by
        change lemma69AltForm (ω : F) _ _ = 0
        simp [L, lemma69Lattice, lemma69AltForm]
      have hth1_alt : IsAltForm L.theta₁ := isAltForm_theta₁ L
      have hth2_alt : IsAltForm L.theta₂ := isAltForm_theta₂ L
      let v := ![uVec i, L.basisVec 2, wVec j, L.basisVec 6]
      have hdeg2 : C.degreeForm L 2 v =
          (a₁ / 2) * L.thetaMonomial 2 0 v +
          b * L.thetaMonomial 1 1 v +
          (a₂ / 2) * L.thetaMonomial 0 2 v := by
        unfold HermitianModelClass.degreeForm
        rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceEqDiff,
          ↓reduceDIte]
        have hc02 : castForm rfl (L.thetaMonomial 0 2) v = L.thetaMonomial 0 2 v := rfl
        have hc11 : castForm rfl (L.thetaMonomial 1 1) v = L.thetaMonomial 1 1 v := rfl
        have hc20 : castForm rfl (L.thetaMonomial 2 0) v = L.thetaMonomial 2 0 v := rfl
        rw [hc02, hc11, hc20]
        dsimp [a₁, a₂, b]; ring
      have hm20 : L.thetaMonomial 2 0 v = extPow2 L.theta₁ 2 v := by
        obtain ⟨Q₀, hs1, ht1⟩ := exists_unit_symp_quadruple L.E L.E_alt L.E_nondeg
        rw [thetaMonomial_eq_std L Q₀ hs1 ht1 2 0 v]
        change extWedge (extPow2 stdTh1R 2) (extPow2 stdTh2R 0) (stdEmbed L Q₀ ∘ v) = _
        have hz0 : ∀ u, extPow2 stdTh2R 0 u = 1 := fun _ => rfl
        dsimp only [extWedge]; simp only [hz0]
        have hterm : ∀ π : Equiv.Perm (Fin (4 + 0)),
            ((Equiv.Perm.sign π : ℤ) : ℝ) *
              extPow2 stdTh1R 2 (fun k : Fin 4 => (stdEmbed L Q₀ ∘ v) (π (Fin.castAdd 0 k))) * 1 =
            extPow2 stdTh1R 2 (stdEmbed L Q₀ ∘ v) := by
          intro π
          have hc : (fun k : Fin 4 => (stdEmbed L Q₀ ∘ v) (π (Fin.castAdd 0 k))) =
              (stdEmbed L Q₀ ∘ v) ∘ π := by funext k; rfl
          rw [hc, isAltForm_extPow2 stdTh1R 2 _ π]
          have hsq : ((Equiv.Perm.sign π : ℤ) : ℝ) * ((Equiv.Perm.sign π : ℤ) : ℝ) = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> { rw [h]; norm_num }
          linear_combination extPow2 stdTh1R 2 (stdEmbed L Q₀ ∘ v) * hsq
        rw [Finset.sum_congr rfl (fun π _ => hterm π), Finset.sum_const, Finset.card_univ]
        have hcard : Fintype.card (Equiv.Perm (Fin (4 + 0))) = 24 := by decide
        have hf4 : Nat.factorial 4 = 24 := by decide
        have hf0 : Nat.factorial 0 = 1 := by decide
        rw [hcard, nsmul_eq_mul, hf4, hf0]
        have hpull : extPow2 L.theta₁ 2 v = extPow2 stdTh1R 2 (stdEmbed L Q₀ ∘ v) := by
          rw [extPow2_two_alt hth1_alt, extPow2_two_alt isAltForm_stdTh1R]
          simp only [theta₁_eq_stdTh1R L Q₀ hs1 ht1]; rfl
        rw [← hpull]; norm_num; ring
      have hm02 : L.thetaMonomial 0 2 v = extPow2 L.theta₂ 2 v := by
        obtain ⟨Q₀, hs1, ht1⟩ := exists_unit_symp_quadruple L.E L.E_alt L.E_nondeg
        rw [thetaMonomial_eq_std L Q₀ hs1 ht1 0 2 v]
        change extWedge (extPow2 stdTh1R 0) (extPow2 stdTh2R 2) (stdEmbed L Q₀ ∘ v) = _
        have hz0 : ∀ u, extPow2 stdTh1R 0 u = 1 := fun _ => rfl
        dsimp only [extWedge]; simp only [hz0]
        have hterm : ∀ π : Equiv.Perm (Fin (0 + 4)),
            ((Equiv.Perm.sign π : ℤ) : ℝ) * 1 *
              extPow2 stdTh2R 2 (fun k : Fin 4 => (stdEmbed L Q₀ ∘ v) (π (Fin.natAdd 0 k))) =
            extPow2 stdTh2R 2 (stdEmbed L Q₀ ∘ v) := by
          intro π
          have hc : (fun k : Fin 4 => (stdEmbed L Q₀ ∘ v) (π (Fin.natAdd 0 k))) =
              (stdEmbed L Q₀ ∘ v) ∘ π := by funext k; fin_cases k <;> rfl
          rw [hc, isAltForm_extPow2 stdTh2R 2 _ π]
          have hsq : ((Equiv.Perm.sign π : ℤ) : ℝ) * ((Equiv.Perm.sign π : ℤ) : ℝ) = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> { rw [h]; norm_num }
          linear_combination extPow2 stdTh2R 2 (stdEmbed L Q₀ ∘ v) * hsq
        rw [Finset.sum_congr rfl (fun π _ => hterm π), Finset.sum_const, Finset.card_univ]
        have hcard : Fintype.card (Equiv.Perm (Fin (0 + 4))) = 24 := by decide
        have hf4 : Nat.factorial 4 = 24 := by decide
        have hf0 : Nat.factorial 0 = 1 := by decide
        rw [hcard, nsmul_eq_mul, hf4, hf0]
        have hpull : extPow2 L.theta₂ 2 v = extPow2 stdTh2R 2 (stdEmbed L Q₀ ∘ v) := by
          rw [extPow2_two_alt hth2_alt, extPow2_two_alt isAltForm_stdTh2R]
          simp only [theta₂_eq_stdTh2R L Q₀ hs1 ht1]; rfl
        rw [← hpull]; norm_num; ring
      have hm11 : L.thetaMonomial 1 1 v = extWedge L.theta₁ L.theta₂ v := by
        change extWedge (extPow2 L.theta₁ 1) (extPow2 L.theta₂ 1) v = _
        rw [extPow2_one_alt hth1_alt, extPow2_one_alt hth2_alt]
      change C.degreeForm L 2 v = _
      rw [hdeg2, hm20, hm02, hm11, extPow2_two_alt hth1_alt, extPow2_two_alt hth2_alt,
        extWedge_two_two_alt hth1_alt hth2_alt]
      dsimp [v, RMFourfoldLattice.theta₁, RMFourfoldLattice.theta₂]
      simp only [horth1, horth2, map_zero]
      ring
    have hξ0 : L.E (uVec 0) (L.basisVec 2) = 1 := by
      change lemma69AltForm (ω : F) _ _ = 1; simp [L, lemma69Lattice, uVec, lemma69AltForm]
    have hξ1 : L.E (uVec 1) (L.basisVec 2) = (f : F) * (ω : F) := by
      change lemma69AltForm (ω : F) _ _ = _; simp [L, lemma69Lattice, uVec, lemma69AltForm]
    have hη0 : L.E (wVec 0) (L.basisVec 6) = 1 := by
      change lemma69AltForm (ω : F) _ _ = 1; simp [L, lemma69Lattice, wVec, lemma69AltForm]
    have hη1 : L.E (wVec 1) (L.basisVec 6) = (f : F) * (ω : F) := by
      change lemma69AltForm (ω : F) _ _ = _; simp [L, lemma69Lattice, wVec, lemma69AltForm]
    have hP_det : (P_Z.det : ℝ) =
        (NumberField.discr F : ℝ) * (f : ℝ) ^ 2 * (a₁ * a₂ - b ^ 2) := by
      rw [Matrix.det_fin_two]
      simp only [Int.cast_sub, Int.cast_mul]
      rw [hP_entry 0 0, hP_entry 1 1, hP_entry 0 1, hP_entry 1 0]
      dsimp only
      rw [hξ0, hξ1, hη0, hη1, hdiscr_sub]
      simp only [map_one, map_mul, map_natCast]
      ring
    have hx_R : (x : ℝ) = ((NumberField.discr F * (f : ℤ) ^ 2 * P_Z.det : ℤ) : ℝ) := by
      rw [← hCx]
      dsimp only [HermitianModelClass.deg4Invariant]
      change (L.varpi / 4) * (a₁ * a₂ - b ^ 2) = _
      rw [hvp]
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      rw [hP_det]
      ring
    exact ⟨P_Z.det, Int.cast_injective hx_R⟩
  -- Step 2: Witness pure degree-`4` integral class achieving `D(C_wit) = -d_F * f²`.
  have hdeg4_mem : (NumberField.discr F * (f : ℤ) ^ 2) ∈ deg4ValueSubgroup L := by
    have hd_ge5 := (five_le_discr_and_mod_four L.finrank_eq_two L.σ₁ L.σ₂
      L.embeddings_ne L.σ₂_eq_conj).1
    have hfR_ne : (f : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdR_ne : (NumberField.discr F : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    let x_wit : F :=
      ((f : F) * (NumberField.discr F : F))⁻¹ * ((ω : F) - qConj (ω : F))
    let C_wit : HermitianModelClass F := mkPureDeg4 L x_wit 0
    obtain ⟨m₂, n₂, hω_sq_int⟩ := hbasis (ω ^ 2)
    have hω_sq : (ω : F) ^ 2 = (m₂ : F) + (n₂ : F) * (ω : F) := by
      simpa using congrArg (algebraMap (NumberField.RingOfIntegers F) F) hω_sq_int
    let InRf : F → Prop := fun z =>
      ∃ a b : ℤ, z = (a : F) + (f : F) * (b : F) * (ω : F)
    have hRf_0 : InRf 0 := ⟨0, 0, by simp⟩
    have hRf_1 : InRf 1 := ⟨1, 0, by simp⟩
    have hRf_fw : InRf ((f : F) * (ω : F)) := ⟨0, 1, by simp⟩
    have hRf_add : ∀ {u v}, InRf u → InRf v → InRf (u + v) := by
      rintro u v ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
      exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
    have hRf_sub : ∀ {u v}, InRf u → InRf v → InRf (u - v) := by
      rintro u v ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
      exact ⟨a₁ - a₂, b₁ - b₂, by push_cast; ring⟩
    have hRf_mul : ∀ {u v}, InRf u → InRf v → InRf (u * v) := by
      rintro u v ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
      refine ⟨a₁ * a₂ + (f : ℤ) ^ 2 * b₁ * b₂ * m₂,
        a₁ * b₂ + b₁ * a₂ + (f : ℤ) * b₁ * b₂ * n₂, ?_⟩
      push_cast
      linear_combination ((f : F) ^ 2 * (b₁ : F) * (b₂ : F)) * hω_sq
    have hC_int : C_wit.IsIntegralOn L := by
      refine isIntegralOn_mkPureDeg4_of_deg2 L x_wit 0 (fun g => ?_)
      let v := L.basisVec ∘ g
      have hth1_alt : IsAltForm L.theta₁ := isAltForm_theta₁ L
      have hth2_alt : IsAltForm L.theta₂ := isAltForm_theta₂ L
      have hm20 : L.thetaMonomial 2 0 v = extPow2 L.theta₁ 2 v := by
        obtain ⟨Q₀, hs1, ht1⟩ := exists_unit_symp_quadruple L.E L.E_alt L.E_nondeg
        rw [thetaMonomial_eq_std L Q₀ hs1 ht1 2 0 v]
        change extWedge (extPow2 stdTh1R 2) (extPow2 stdTh2R 0) (stdEmbed L Q₀ ∘ v) = _
        have hz0 : ∀ u, extPow2 stdTh2R 0 u = 1 := fun _ => rfl
        dsimp only [extWedge]; simp only [hz0]
        have hterm : ∀ π : Equiv.Perm (Fin (4 + 0)),
            ((Equiv.Perm.sign π : ℤ) : ℝ) *
              extPow2 stdTh1R 2 (fun k : Fin 4 => (stdEmbed L Q₀ ∘ v) (π (Fin.castAdd 0 k))) * 1 =
            extPow2 stdTh1R 2 (stdEmbed L Q₀ ∘ v) := by
          intro π
          have hc : (fun k : Fin 4 => (stdEmbed L Q₀ ∘ v) (π (Fin.castAdd 0 k))) =
              (stdEmbed L Q₀ ∘ v) ∘ π := by funext k; rfl
          rw [hc, isAltForm_extPow2 stdTh1R 2 _ π]
          have hsq : ((Equiv.Perm.sign π : ℤ) : ℝ) * ((Equiv.Perm.sign π : ℤ) : ℝ) = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> { rw [h]; norm_num }
          linear_combination extPow2 stdTh1R 2 (stdEmbed L Q₀ ∘ v) * hsq
        rw [Finset.sum_congr rfl (fun π _ => hterm π), Finset.sum_const, Finset.card_univ]
        have hcard : Fintype.card (Equiv.Perm (Fin (4 + 0))) = 24 := by decide
        have hf4 : Nat.factorial 4 = 24 := by decide
        have hf0 : Nat.factorial 0 = 1 := by decide
        rw [hcard, nsmul_eq_mul, hf4, hf0]
        have hpull : extPow2 L.theta₁ 2 v = extPow2 stdTh1R 2 (stdEmbed L Q₀ ∘ v) := by
          rw [extPow2_two_alt hth1_alt, extPow2_two_alt isAltForm_stdTh1R]
          simp only [theta₁_eq_stdTh1R L Q₀ hs1 ht1]; rfl
        rw [← hpull]; norm_num; ring
      have hm02 : L.thetaMonomial 0 2 v = extPow2 L.theta₂ 2 v := by
        obtain ⟨Q₀, hs1, ht1⟩ := exists_unit_symp_quadruple L.E L.E_alt L.E_nondeg
        rw [thetaMonomial_eq_std L Q₀ hs1 ht1 0 2 v]
        change extWedge (extPow2 stdTh1R 0) (extPow2 stdTh2R 2) (stdEmbed L Q₀ ∘ v) = _
        have hz0 : ∀ u, extPow2 stdTh1R 0 u = 1 := fun _ => rfl
        dsimp only [extWedge]; simp only [hz0]
        have hterm : ∀ π : Equiv.Perm (Fin (0 + 4)),
            ((Equiv.Perm.sign π : ℤ) : ℝ) * 1 *
              extPow2 stdTh2R 2 (fun k : Fin 4 => (stdEmbed L Q₀ ∘ v) (π (Fin.natAdd 0 k))) =
            extPow2 stdTh2R 2 (stdEmbed L Q₀ ∘ v) := by
          intro π
          have hc : (fun k : Fin 4 => (stdEmbed L Q₀ ∘ v) (π (Fin.natAdd 0 k))) =
              (stdEmbed L Q₀ ∘ v) ∘ π := by funext k; fin_cases k <;> rfl
          rw [hc, isAltForm_extPow2 stdTh2R 2 _ π]
          have hsq : ((Equiv.Perm.sign π : ℤ) : ℝ) * ((Equiv.Perm.sign π : ℤ) : ℝ) = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> { rw [h]; norm_num }
          linear_combination extPow2 stdTh2R 2 (stdEmbed L Q₀ ∘ v) * hsq
        rw [Finset.sum_congr rfl (fun π _ => hterm π), Finset.sum_const, Finset.card_univ]
        have hcard : Fintype.card (Equiv.Perm (Fin (0 + 4))) = 24 := by decide
        have hf4 : Nat.factorial 4 = 24 := by decide
        have hf0 : Nat.factorial 0 = 1 := by decide
        rw [hcard, nsmul_eq_mul, hf4, hf0]
        have hpull : extPow2 L.theta₂ 2 v = extPow2 stdTh2R 2 (stdEmbed L Q₀ ∘ v) := by
          rw [extPow2_two_alt hth2_alt, extPow2_two_alt isAltForm_stdTh2R]
          simp only [theta₂_eq_stdTh2R L Q₀ hs1 ht1]; rfl
        rw [← hpull]; norm_num; ring
      have hpf1 : extPow2 L.theta₁ 2 v = 2 * L.σ₁ ((Matrix.of v).det) := by
        rw [extPow2_two_alt hth1_alt, ← lemma69AltForm_pfaffian (ω : F) v]
        dsimp [RMFourfoldLattice.theta₁, L, lemma69Lattice]
        simp only [map_sub, map_add, map_mul]
      have hpf2 : extPow2 L.theta₂ 2 v = 2 * L.σ₂ ((Matrix.of v).det) := by
        rw [extPow2_two_alt hth2_alt, ← lemma69AltForm_pfaffian (ω : F) v]
        dsimp [RMFourfoldLattice.theta₂, L, lemma69Lattice]
        simp only [map_sub, map_add, map_mul]
      have hentry_Rf : ∀ a b : Fin 4, InRf (Matrix.of v a b) := by
        intro a b
        change InRf (L.basisVec (g a) b)
        have hk := g a
        dsimp [L, lemma69Lattice]
        by_cases h1 : (⟨(g a).val / 2, by omega⟩ : Fin 4) = b
        · rw [h1, Pi.single_eq_same]
          by_cases h2 : (g a).val % 2 = 0
          · simp only [h2, ↓reduceIte]; exact hRf_1
          · simp only [h2, ↓reduceIte]; exact hRf_fw
        · rw [Pi.single_eq_of_ne' h1]; exact hRf_0
      have hdet_Rf : InRf ((Matrix.of v).det) := by
        rw [det_fin4_field]
        exact hRf_sub
          (hRf_add
            (hRf_sub
              (hRf_mul (hentry_Rf 0 0)
                (hRf_add
                  (hRf_sub
                    (hRf_mul (hentry_Rf 1 1) (hRf_sub (hRf_mul (hentry_Rf 2 2) (hentry_Rf 3 3)) (hRf_mul (hentry_Rf 2 3) (hentry_Rf 3 2))))
                    (hRf_mul (hentry_Rf 1 2) (hRf_sub (hRf_mul (hentry_Rf 2 1) (hentry_Rf 3 3)) (hRf_mul (hentry_Rf 2 3) (hentry_Rf 3 1)))))
                  (hRf_mul (hentry_Rf 1 3) (hRf_sub (hRf_mul (hentry_Rf 2 1) (hentry_Rf 3 2)) (hRf_mul (hentry_Rf 2 2) (hentry_Rf 3 1))))))
              (hRf_mul (hentry_Rf 0 1)
                (hRf_add
                  (hRf_sub
                    (hRf_mul (hentry_Rf 1 0) (hRf_sub (hRf_mul (hentry_Rf 2 2) (hentry_Rf 3 3)) (hRf_mul (hentry_Rf 2 3) (hentry_Rf 3 2))))
                    (hRf_mul (hentry_Rf 1 2) (hRf_sub (hRf_mul (hentry_Rf 2 0) (hentry_Rf 3 3)) (hRf_mul (hentry_Rf 2 3) (hentry_Rf 3 0)))))
                  (hRf_mul (hentry_Rf 1 3) (hRf_sub (hRf_mul (hentry_Rf 2 0) (hentry_Rf 3 2)) (hRf_mul (hentry_Rf 2 2) (hentry_Rf 3 0)))))))
            (hRf_mul (hentry_Rf 0 2)
              (hRf_add
                (hRf_sub
                  (hRf_mul (hentry_Rf 1 0) (hRf_sub (hRf_mul (hentry_Rf 2 1) (hentry_Rf 3 3)) (hRf_mul (hentry_Rf 2 3) (hentry_Rf 3 1))))
                  (hRf_mul (hentry_Rf 1 1) (hRf_sub (hRf_mul (hentry_Rf 2 0) (hentry_Rf 3 3)) (hRf_mul (hentry_Rf 2 3) (hentry_Rf 3 0)))))
                (hRf_mul (hentry_Rf 1 3) (hRf_sub (hRf_mul (hentry_Rf 2 0) (hentry_Rf 3 1)) (hRf_mul (hentry_Rf 2 1) (hentry_Rf 3 0)))))))
          (hRf_mul (hentry_Rf 0 3)
            (hRf_add
              (hRf_sub
                (hRf_mul (hentry_Rf 1 0) (hRf_sub (hRf_mul (hentry_Rf 2 1) (hentry_Rf 3 2)) (hRf_mul (hentry_Rf 2 2) (hentry_Rf 3 1))))
                (hRf_mul (hentry_Rf 1 1) (hRf_sub (hRf_mul (hentry_Rf 2 0) (hentry_Rf 3 2)) (hRf_mul (hentry_Rf 2 2) (hentry_Rf 3 0)))))
              (hRf_mul (hentry_Rf 1 2) (hRf_sub (hRf_mul (hentry_Rf 2 0) (hentry_Rf 3 1)) (hRf_mul (hentry_Rf 2 1) (hentry_Rf 3 0))))))
      rcases hdet_Rf with ⟨M_z, N_z, hdet_eq⟩
      refine ⟨N_z, ?_⟩
      change (mkPureDeg4 L x_wit 0).degreeForm L 2 v = (N_z : ℝ)
      rw [mkPureDeg4_degreeForm_two L x_wit 0 v, hm20, hm02, hpf1, hpf2, hdet_eq]
      dsimp [x_wit]
      have hσ1_cw : L.σ₁ (qConj (ω : F)) = L.σ₂ (ω : F) := (L.σ₂_eq_conj (ω : F)).symm
      have hσ2_cw : L.σ₂ (qConj (ω : F)) = L.σ₁ (ω : F) := by
        rw [L.σ₂_eq_conj, qConj_qConj L.finrank_eq_two]
      have hsub_ne : L.σ₁ (ω : F) - L.σ₂ (ω : F) ≠ 0 := by
        intro h0; apply hdR_ne; rw [hdiscr_sub, h0, zero_pow (by norm_num)]
      simp only [map_mul, map_inv₀, map_sub, map_add, map_intCast, map_natCast, hσ1_cw, hσ2_cw]
      simp only [inv_eq_one_div]
      rw [hdiscr_sub]
      field_simp [hfR_ne, hsub_ne]
      ring
    have hC_val : C_wit.deg4Invariant L = ((-(NumberField.discr F * (f : ℤ) ^ 2) : ℤ) : ℝ) := by
      dsimp [C_wit]
      rw [mkPureDeg4_deg4Invariant L x_wit 0]
      dsimp [quadD, x_wit]
      have hσ1_cw : L.σ₁ (qConj (ω : F)) = L.σ₂ (ω : F) := (L.σ₂_eq_conj (ω : F)).symm
      have hσ2_cw : L.σ₂ (qConj (ω : F)) = L.σ₁ (ω : F) := by
        rw [L.σ₂_eq_conj, qConj_qConj L.finrank_eq_two]
      have hsub_ne : L.σ₁ (ω : F) - L.σ₂ (ω : F) ≠ 0 := by
        intro h0; apply hdR_ne; rw [hdiscr_sub, h0, zero_pow (by norm_num)]
      simp only [map_mul, map_inv₀, map_sub, map_intCast, map_natCast, hσ1_cw, hσ2_cw]
      simp only [inv_eq_one_div]
      rw [hvp]
      push_cast
      rw [hdiscr_sub]
      field_simp [hfR_ne, hsub_ne]
      ring
    have hneg_mem : (-(NumberField.discr F * (f : ℤ) ^ 2)) ∈ deg4ValueSubgroup L :=
      AddSubgroup.subset_closure ⟨C_wit, isPureDegreeFour_mkPureDeg4 L x_wit 0, hC_int, hC_val⟩
    simpa using AddSubgroup.neg_mem _ hneg_mem
  -- Step 3: Conclude via `quarticValueSubgroup_eq_four_smul_deg4ValueSubgroup L`.
  obtain ⟨_, hq_iff⟩ := quarticValueSubgroup_eq_four_smul_deg4ValueSubgroup L
  intro n
  rw [hq_iff n]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rcases hdeg4_dvd m hm with ⟨k, rfl⟩
    exact ⟨k, by ring⟩
  · rintro ⟨k, rfl⟩
    refine ⟨(NumberField.discr F * (f : ℤ) ^ 2) * k, ?_, by ring⟩
    simpa [mul_comm, zsmul_eq_mul] using AddSubgroup.zsmul_mem _ hdeg4_mem k

/-- **Exact value-ideal sharpness `⟨Π(L_R(R_f⁴))⟩_ℤ = 4 d_F f² ℤ`** on Saller's family
`Λ = (ℤ + f 𝓞_F)⁴ ⊂ F⁴` (`Lemma 6.9, p. 35`) equipped with `E = e₁₂ + e₃₄ + ω e₁₃`, across
**all** real quadratic fields `F` (with `ℤ`-basis `1, ω` of `𝓞_F`) and **all** conductors `f ≥ 1`
(at `f = 1`, certifying `4 d_F ℤ` sharpness of `saller_conjecture_6_10`). -/
theorem saller_lemma_6_9_nonsplit_value_ideal_sharp
    {F : Type*} [Field F] [NumberField F]
    (hdeg : Module.finrank ℚ F = 2)
    (σ₁ σ₂ : F →+* ℝ) (hne : σ₁ ≠ σ₂) (hconj : ∀ x : F, σ₂ x = σ₁ (qConj x))
    (ω : NumberField.RingOfIntegers F)
    (hbasis : ∀ z : NumberField.RingOfIntegers F,
      ∃ m n : ℤ, z = (m : NumberField.RingOfIntegers F) + n * ω)
    (f : ℕ) (hf : 1 ≤ f) :
    ∃ L : RMFourfoldLattice F,
      L.σ₁ = σ₁ ∧ L.σ₂ = σ₂ ∧
      (∀ r : Fin 4,
        L.basisVec ⟨2 * r.val, by omega⟩ = Pi.single r 1 ∧
        L.basisVec ⟨2 * r.val + 1, by omega⟩ = Pi.single r ((f : F) * (ω : F))) ∧
      L.E (Pi.single 0 1) (Pi.single 1 1) = 1 ∧
      L.E (Pi.single 2 1) (Pi.single 3 1) = 1 ∧
      L.E (Pi.single 0 1) (Pi.single 2 1) = (ω : F) ∧
      L.E (Pi.single 0 1) (Pi.single 3 1) = 0 ∧
      L.E (Pi.single 1 1) (Pi.single 2 1) = 0 ∧
      L.E (Pi.single 1 1) (Pi.single 3 1) = 0 ∧
      (∀ n : ℤ, n ∈ quarticValueSubgroup L ↔
        (4 * NumberField.discr F * (f : ℤ) ^ 2) ∣ n) := by
  let L := lemma69Lattice hdeg σ₁ σ₂ hne hconj ω hbasis f hf
  refine ⟨L, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    lemma69Lattice_quarticValueSubgroup_iff hdeg σ₁ σ₂ hne hconj ω hbasis f hf⟩
  · intro r
    constructor <;> (fin_cases r <;> ext s <;> fin_cases s <;> simp [L, lemma69Lattice])
  · change lemma69AltForm (ω : F) _ _ = 1; simp [lemma69AltForm]
  · change lemma69AltForm (ω : F) _ _ = 1; simp [lemma69AltForm]
  · change lemma69AltForm (ω : F) _ _ = (ω : F); simp [lemma69AltForm]
  · change lemma69AltForm (ω : F) _ _ = 0; simp [lemma69AltForm]
  · change lemma69AltForm (ω : F) _ _ = 0; simp [lemma69AltForm]
  · change lemma69AltForm (ω : F) _ _ = 0; simp [lemma69AltForm]

/-- **Local splitting and `4 d_F ℤ` sharpness at `f = 1`**: for `f = 1`, Saller's `Lemma 6.9`
lattice `R_1⁴ = 𝓞_F⁴` with `E = e₁₂ + e₃₄ + ω e₁₃` is locally split at every prime `ℓ`
(`IsLocallySplitLattice L`, proving non-vacuity of the predicate) and achieves exact value
subgroup `4 d_F ℤ` (proving sharpness of `saller_conjecture_6_10` on locally split lattices). -/
theorem saller_lemma_6_9_locally_split_at_one
    {F : Type*} [Field F] [NumberField F]
    (hdeg : Module.finrank ℚ F = 2)
    (σ₁ σ₂ : F →+* ℝ) (hne : σ₁ ≠ σ₂) (hconj : ∀ x : F, σ₂ x = σ₁ (qConj x))
    (ω : NumberField.RingOfIntegers F)
    (hbasis : ∀ z : NumberField.RingOfIntegers F,
      ∃ m n : ℤ, z = (m : NumberField.RingOfIntegers F) + n * ω) :
    let L := lemma69Lattice hdeg σ₁ σ₂ hne hconj ω hbasis 1 (le_refl 1)
    IsLocallySplitLattice L ∧
    (∀ n : ℤ, n ∈ quarticValueSubgroup L ↔ (4 * NumberField.discr F) ∣ n) := by
  intro L
  refine ⟨?_, ?_⟩
  · intro ℓ hℓ
    let Q : OrthogSympQuadruple L.E :=
      { e₁ := Pi.single 0 1
        f₁ := Pi.single 1 1
        e₂ := Pi.single 2 1 - (ω : F) • Pi.single 1 1
        f₂ := Pi.single 3 1
        s_ne := by change lemma69AltForm (ω : F) _ _ ≠ 0; simp [lemma69AltForm]
        t_ne := by change lemma69AltForm (ω : F) _ _ ≠ 0; simp [lemma69AltForm]
        e₁_e₂ := by change lemma69AltForm (ω : F) _ _ = 0; simp [lemma69AltForm, Algebra.smul_def]
        e₁_f₂ := by change lemma69AltForm (ω : F) _ _ = 0; simp [lemma69AltForm]
        f₁_e₂ := by change lemma69AltForm (ω : F) _ _ = 0; simp [lemma69AltForm]
        f₁_f₂ := by change lemma69AltForm (ω : F) _ _ = 0; simp [lemma69AltForm] }
    have hs1 : L.E Q.e₁ Q.f₁ = 1 := by
      change lemma69AltForm (ω : F) _ _ = 1; simp [Q, lemma69AltForm]
    let bF := Q.fBasis L.E_alt
    have hbF0 : bF 0 = Q.e₁ := by simp [bF, OrthogSympQuadruple.fBasis]
    have hbF1 : bF 1 = Q.f₁ := by simp [bF, OrthogSympQuadruple.fBasis]
    have hbF2 : bF 2 = Q.e₂ := by simp [bF, OrthogSympQuadruple.fBasis]
    have hbF3 : bF 3 = Q.f₂ := by simp [bF, OrthogSympQuadruple.fBasis]
    let P_A : (Fin 4 → F) →ₗ[F] (Fin 4 → F) :=
      { toFun := fun u => bF.repr u 0 • bF 0 + bF.repr u 1 • bF 1
        map_add' := fun u v => by simp [add_smul]; abel
        map_smul' := fun c u => by simp [smul_add, mul_smul] }
    have hPA_apply : ∀ u : Fin 4 → F, P_A u = bF.repr u 0 • bF 0 + bF.repr u 1 • bF 1 :=
      fun _ => rfl
    have hPA_b0 : P_A (bF 0) = bF 0 := by simp [hPA_apply]
    have hPA_b1 : P_A (bF 1) = bF 1 := by simp [hPA_apply]
    have hPA_b2 : P_A (bF 2) = 0 := by simp [hPA_apply]
    have hPA_b3 : P_A (bF 3) = 0 := by simp [hPA_apply]
    have hPA_idem : ∀ u : Fin 4 → F, P_A (P_A u) = P_A u := by
      intro u
      rw [hPA_apply u, map_add, map_smul, map_smul, hPA_b0, hPA_b1]
    let A : Submodule F (Fin 4 → F) := LinearMap.range P_A
    let B : Submodule F (Fin 4 → F) := LinearMap.ker P_A
    have hcompl : IsCompl A B := by
      refine IsCompl.of_eq ?_ ?_
      · rw [Submodule.eq_bot_iff]
        rintro u ⟨⟨x, rfl⟩, huB⟩
        have h0 : P_A (P_A x) = 0 := huB
        rwa [hPA_idem] at h0
      · rw [Submodule.eq_top_iff']
        intro u
        have hdecomp : u = P_A u + (u - P_A u) := by abel
        rw [hdecomp]
        exact Submodule.add_mem_sup ⟨u, rfl⟩ (by
          change P_A (u - P_A u) = 0
          rw [map_sub, hPA_idem, sub_self])
    have hrankA : Module.finrank F A = 2 := by
      let vA : Fin 2 → A := ![⟨bF 0, ⟨bF 0, hPA_b0⟩⟩, ⟨bF 1, ⟨bF 1, hPA_b1⟩⟩]
      have hliA : LinearIndependent F vA := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hcF : (c 0 • bF 0 + c 1 • bF 1 + (0 : F) • bF 2 + (0 : F) • bF 3) = 0 := by
          have := congrArg Subtype.val hc
          rw [Fin.sum_univ_two] at this
          simpa [vA] using this
        have hl := Fintype.linearIndependent_iff.mp bF.linearIndependent
          ![c 0, c 1, 0, 0] (by simpa [Fin.sum_univ_four, add_assoc] using hcF)
        intro i; fin_cases i
        · exact hl 0
        · exact hl 1
      have hspanA : ⊤ ≤ Submodule.span F (Set.range vA) := by
        rintro ⟨u, ⟨x, rfl⟩⟩ _
        have heq : (⟨P_A x, ⟨x, rfl⟩⟩ : A) = bF.repr x 0 • vA 0 + bF.repr x 1 • vA 1 := by
          ext r; simp [hPA_apply, vA]
        rw [heq]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      rw [Module.finrank_eq_card_basis (Module.Basis.mk hliA hspanA), Fintype.card_fin]
    have hrankB : Module.finrank F B = 2 := by
      let vB : Fin 2 → B := ![⟨bF 2, hPA_b2⟩, ⟨bF 3, hPA_b3⟩]
      have hliB : LinearIndependent F vB := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hcF : ((0 : F) • bF 0 + (0 : F) • bF 1 + c 0 • bF 2 + c 1 • bF 3) = 0 := by
          have := congrArg Subtype.val hc
          rw [Fin.sum_univ_two] at this
          simpa [vB] using this
        have hl := Fintype.linearIndependent_iff.mp bF.linearIndependent
          ![0, 0, c 0, c 1] (by simpa [Fin.sum_univ_four, add_assoc] using hcF)
        intro i; fin_cases i
        · exact hl 2
        · exact hl 3
      have hspanB : ⊤ ≤ Submodule.span F (Set.range vB) := by
        rintro ⟨u, huB⟩ _
        have h0 : P_A u = 0 := huB
        rw [hPA_apply] at h0
        have h0F : bF.repr u 0 • bF 0 + bF.repr u 1 • bF 1 + (0 : F) • bF 2 + (0 : F) • bF 3 = 0 := by
          simpa using h0
        have hl := Fintype.linearIndependent_iff.mp bF.linearIndependent
          ![bF.repr u 0, bF.repr u 1, 0, 0] (by simpa [Fin.sum_univ_four, add_assoc] using h0F)
        have hr0 : bF.repr u 0 = 0 := hl 0
        have hr1 : bF.repr u 1 = 0 := hl 1
        have hu_sum : u = bF.repr u 2 • bF 2 + bF.repr u 3 • bF 3 := by
          have hs := (bF.sum_repr u).symm
          rw [Fin.sum_univ_four, hr0, hr1, zero_smul, zero_smul, zero_add, zero_add] at hs
          exact hs
        have heq : (⟨u, huB⟩ : B) = bF.repr u 2 • vB 0 + bF.repr u 3 • vB 1 := by
          ext r; change u r = _; conv_lhs => rw [hu_sum]
          simp [vB]
        rw [heq]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      rw [Module.finrank_eq_card_basis (Module.Basis.mk hliB hspanB), Fintype.card_fin]
    have horth : ∀ a ∈ A, ∀ b ∈ B, L.E a b = 0 := by
      rintro a ⟨x, rfl⟩ b hbB
      have h0 : P_A b = 0 := hbB
      rw [hPA_apply] at h0
      have h0F : bF.repr b 0 • bF 0 + bF.repr b 1 • bF 1 + (0 : F) • bF 2 + (0 : F) • bF 3 = 0 := by
        simpa using h0
      have hl := Fintype.linearIndependent_iff.mp bF.linearIndependent
        ![bF.repr b 0, bF.repr b 1, 0, 0] (by simpa [Fin.sum_univ_four, add_assoc] using h0F)
      have hb_sum : b = bF.repr b 2 • bF 2 + bF.repr b 3 • bF 3 := by
        have hs := (bF.sum_repr b).symm
        rw [Fin.sum_univ_four, show bF.repr b 0 = 0 from hl 0, show bF.repr b 1 = 0 from hl 1,
          zero_smul, zero_smul, zero_add, zero_add] at hs
        exact hs
      rw [hPA_apply x, hb_sum, hbF0, hbF1, hbF2, hbF3]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        Q.e₁_e₂, Q.e₁_f₂, Q.f₁_e₂, Q.f₁_f₂, mul_zero, add_zero]
    -- Show `P_A` maps `L.lattice` into `L.lattice` when `f = 1`.
    obtain ⟨m₂, n₂, hω_sq_int⟩ := hbasis (ω ^ 2)
    have hω_sq : (ω : F) ^ 2 = (m₂ : F) + (n₂ : F) * (ω : F) := by
      simpa using congrArg (algebraMap (NumberField.RingOfIntegers F) F) hω_sq_int
    have hmem_of_coords : ∀ w : Fin 4 → F,
        (∀ r : Fin 4, ∃ m n : ℤ, w r = (m : F) + (n : F) * (ω : F)) →
        w ∈ L.lattice := by
      intro w hw
      choose m_fn n_fn hmn using hw
      have hw_eq : w = ∑ r : Fin 4,
          (m_fn r • L.basisVec ⟨2 * r.val, by omega⟩ +
           n_fn r • L.basisVec ⟨2 * r.val + 1, by omega⟩) := by
        ext s
        rw [Fin.sum_univ_four]
        fin_cases s <;>
          { dsimp [L, lemma69Lattice]
            simp [zsmul_eq_mul, ← hmn] }
      rw [hw_eq]
      exact Submodule.sum_mem _ (fun r _ =>
        Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)))
    have hcoords_of_mem : ∀ v ∈ L.lattice,
        ∀ r : Fin 4, ∃ m n : ℤ, v r = (m : F) + (n : F) * (ω : F) := by
      intro v hv
      refine Submodule.span_induction
        (p := fun v _ => ∀ r : Fin 4, ∃ m n : ℤ, v r = (m : F) + (n : F) * (ω : F))
        (fun x hx r => ?_)
        (fun r => ⟨0, 0, by simp⟩)
        (fun x y _ _ hx hy r => by
          obtain ⟨m₁, n₁, h₁⟩ := hx r
          obtain ⟨m₂', n₂', h₂⟩ := hy r
          exact ⟨m₁ + m₂', n₁ + n₂', by rw [Pi.add_apply, h₁, h₂]; push_cast; ring⟩)
        (fun z x _ hx r => by
          obtain ⟨m₁, n₁, h₁⟩ := hx r
          exact ⟨z * m₁, z * n₁, by
            change (z • x) r = _
            simp [zsmul_eq_mul, h₁]; ring⟩)
        hv
      rcases hx with ⟨k, rfl⟩
      by_cases hk : (⟨k.val / 2, by omega⟩ : Fin 4) = r
      · by_cases hev : k.val % 2 = 0
        · refine ⟨1, 0, ?_⟩
          dsimp [L, lemma69Lattice]; rw [hk, Pi.single_eq_same]; simp [hev]
        · refine ⟨0, 1, ?_⟩
          dsimp [L, lemma69Lattice]; rw [hk, Pi.single_eq_same]; simp [hev]
      · refine ⟨0, 0, ?_⟩
        dsimp [L, lemma69Lattice]; rw [Pi.single_eq_of_ne' hk]; simp
    have hnot_dvd1 : ¬ ((ℓ : ℤ) ∣ (1 : ℤ)) := by
      intro hd
      have hle : (ℓ : ℤ) ≤ 1 := Int.le_of_dvd one_pos hd
      have h2 : 2 ≤ ℓ := hℓ.two_le
      omega
    refine ⟨A, B, hcompl, hrankA, hrankB, horth, fun v hv => ?_⟩
    have hPA_mem : P_A v ∈ L.lattice := by
      apply hmem_of_coords
      obtain ⟨hf0, hf1, _, _⟩ := Q.fBasis_repr L.E_alt v
      rw [hs1, inv_one, one_mul] at hf0
      rw [hs1, inv_one, neg_one_mul] at hf1
      have hPA_eq : P_A v = (L.E v Q.f₁) • Q.e₁ + (-L.E v Q.e₁) • Q.f₁ := by
        rw [hPA_apply, hbF0, hbF1]; rw [hf0, hf1]
      obtain ⟨m₀, n₀, hv0⟩ := hcoords_of_mem v hv 0
      obtain ⟨m₁, n₁, hv1⟩ := hcoords_of_mem v hv 1
      obtain ⟨m₂', n₂', hv2⟩ := hcoords_of_mem v hv 2
      intro r
      rw [hPA_eq]
      fin_cases r
      · refine ⟨m₀, n₀, ?_⟩
        change (L.E v Q.f₁ • Q.e₁ + (-L.E v Q.e₁) • Q.f₁) 0 = _
        dsimp [L, lemma69Lattice, Q, lemma69AltForm]
        simp [hv0]
      · refine ⟨m₁ + n₂' * m₂, n₁ + m₂' + n₂' * n₂, ?_⟩
        change (L.E v Q.f₁ • Q.e₁ + (-L.E v Q.e₁) • Q.f₁) 1 = _
        dsimp [L, lemma69Lattice, Q, lemma69AltForm]
        simp [hv1, hv2]
        linear_combination (n₂' : F) * hω_sq
      · exact ⟨0, 0, by simp [Q]⟩
      · exact ⟨0, 0, by simp [Q]⟩
    refine ⟨P_A v, ⟨v, rfl⟩, v - P_A v, ?_, by abel,
      ⟨1, hnot_dvd1, by simpa using hPA_mem⟩,
      ⟨1, hnot_dvd1, by simpa using Submodule.sub_mem _ hv hPA_mem⟩⟩
    change P_A (v - P_A v) = 0
    rw [map_sub, hPA_idem, sub_self]
  · intro n
    simpa using lemma69Lattice_quarticValueSubgroup_iff hdeg σ₁ σ₂ hne hconj ω hbasis 1 (le_refl 1) n

/-! #### Non-Local-Splitting at Every Prime `ℓ ∣ f` (`f ≥ 2`) -/

private def IsPMult (ℓ : ℕ) (q : ℚ) : Prop :=
  IsPIntegral ℓ (q / (ℓ : ℚ))

private lemma isPMult_zero {ℓ : ℕ} (hℓ : Nat.Prime ℓ) : IsPMult ℓ 0 := by
  dsimp [IsPMult]; rw [zero_div]; exact isPIntegral_zero hℓ

private lemma IsPMult.add {ℓ : ℕ} (hℓ : Nat.Prime ℓ) {x y : ℚ}
    (hx : IsPMult ℓ x) (hy : IsPMult ℓ y) : IsPMult ℓ (x + y) := by
  dsimp [IsPMult] at hx hy ⊢
  rw [add_div]
  exact hx.add hℓ hy

private lemma IsPMult.neg {ℓ : ℕ} {x : ℚ} (hx : IsPMult ℓ x) : IsPMult ℓ (-x) := by
  dsimp [IsPMult] at hx ⊢
  rw [neg_div]
  exact hx.neg

private lemma IsPMult.sub {ℓ : ℕ} (hℓ : Nat.Prime ℓ) {x y : ℚ}
    (hx : IsPMult ℓ x) (hy : IsPMult ℓ y) : IsPMult ℓ (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hℓ hy.neg

private lemma IsPMult.mul_left {ℓ : ℕ} (hℓ : Nat.Prime ℓ) {r q : ℚ}
    (hr : IsPIntegral ℓ r) (hq : IsPMult ℓ q) : IsPMult ℓ (r * q) := by
  dsimp [IsPMult] at hq ⊢
  rw [mul_div_assoc]
  exact hr.mul hℓ hq

private lemma IsPMult.mul_right {ℓ : ℕ} (hℓ : Nat.Prime ℓ) {q r : ℚ}
    (hq : IsPMult ℓ q) (hr : IsPIntegral ℓ r) : IsPMult ℓ (q * r) := by
  rw [mul_comm]
  exact hq.mul_left hℓ hr

private lemma IsPMult.isPIntegral {ℓ : ℕ} (hℓ : Nat.Prime ℓ) {q : ℚ}
    (hq : IsPMult ℓ q) : IsPIntegral ℓ q := by
  have hℓ_ne : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have heq : q = ((ℓ : ℤ) : ℚ) * (q / (ℓ : ℚ)) := by
    push_cast; rw [mul_div_cancel₀ _ hℓ_ne]
  rw [heq]
  exact (isPIntegral_intCast hℓ (ℓ : ℤ)).mul hℓ hq

private lemma isPIntegral_int_div_int {ℓ : ℕ} (hℓ : Nat.Prime ℓ) {a b : ℤ}
    (hb : ¬ ((ℓ : ℤ) ∣ b)) : IsPIntegral ℓ ((a : ℚ) / (b : ℚ)) := by
  have hb_ne : b ≠ 0 := fun h0 => hb (h0 ▸ dvd_zero _)
  have hbQ_ne : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb_ne
  exact isPIntegral_of_int_mul_eq_int hℓ b a hb (mul_div_cancel₀ _ hbQ_ne)

private lemma not_isPMult_one {ℓ : ℕ} (hℓ : Nat.Prime ℓ) : ¬ IsPMult ℓ 1 := by
  intro h1
  dsimp [IsPMult, IsPIntegral] at h1
  apply h1
  let r : ℚ := (1 : ℚ) / (ℓ : ℚ)
  change ℓ ∣ r.den
  have hℓQ_ne : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hdenQ_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
  have hEqQ : ((r.num * (ℓ : ℤ) : ℤ) : ℚ) = ((r.den : ℤ) : ℚ) := by
    have hnd : (r.num : ℚ) / (r.den : ℚ) = (1 : ℚ) / (ℓ : ℚ) := r.num_div_den
    push_cast
    field_simp [hdenQ_ne, hℓQ_ne] at hnd
    linarith
  have hEqZ : r.num * (ℓ : ℤ) = (r.den : ℤ) := Int.cast_injective hEqQ
  exact Int.natCast_dvd_natCast.mp ⟨r.num, by linarith⟩

private lemma IsPMult.or_of_mul {ℓ : ℕ} (hℓ : Nat.Prime ℓ) {x y : ℚ}
    (hx : IsPIntegral ℓ x) (hy : IsPIntegral ℓ y) (hxy : IsPMult ℓ (x * y)) :
    IsPMult ℓ x ∨ IsPMult ℓ y := by
  let w : ℚ := (x * y) / (ℓ : ℚ)
  have hw : ¬ ℓ ∣ w.den := hxy
  have hwZ : ¬ ((ℓ : ℤ) ∣ (w.den : ℤ)) := fun hd => hw (Int.natCast_dvd_natCast.mp hd)
  have hxZ : ¬ ((ℓ : ℤ) ∣ (x.den : ℤ)) := fun hd => hx (Int.natCast_dvd_natCast.mp hd)
  have hyZ : ¬ ((ℓ : ℤ) ∣ (y.den : ℤ)) := fun hd => hy (Int.natCast_dvd_natCast.mp hd)
  have hℓQ_ne : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hxden : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
  have hyden : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.pos.ne'
  have hwden : (w.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr w.pos.ne'
  have hEqQ : ((x.num * y.num * (w.den : ℤ) : ℤ) : ℚ) =
      (((ℓ : ℤ) * w.num * ((x.den : ℤ) * (y.den : ℤ)) : ℤ) : ℚ) := by
    have hw_eq : (x.num : ℚ) / (x.den : ℚ) * ((y.num : ℚ) / (y.den : ℚ)) =
        (ℓ : ℚ) * ((w.num : ℚ) / (w.den : ℚ)) := by
      rw [x.num_div_den, y.num_div_den, w.num_div_den]
      dsimp [w]; rw [mul_div_cancel₀ _ hℓQ_ne]
    push_cast
    field_simp [hxden, hyden, hwden] at hw_eq
    linarith
  have hEqZ : (x.num * y.num) * (w.den : ℤ) =
      (ℓ : ℤ) * (w.num * ((x.den : ℤ) * (y.den : ℤ))) := by
    have := Int.cast_injective hEqQ
    linarith
  have hprimeZ : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  have hdvd_prod : (ℓ : ℤ) ∣ (x.num * y.num) * (w.den : ℤ) := ⟨_, hEqZ⟩
  have hdvd_xy : (ℓ : ℤ) ∣ x.num * y.num :=
    (hprimeZ.dvd_or_dvd hdvd_prod).resolve_right hwZ
  rcases hprimeZ.dvd_or_dvd hdvd_xy with ⟨k, hk⟩ | ⟨k, hk⟩
  · left
    dsimp [IsPMult]
    have hx_div : x / (ℓ : ℚ) = (k : ℚ) / ((x.den : ℤ) : ℚ) := by
      conv_lhs => rw [← x.num_div_den]
      rw [hk]; push_cast; field_simp [hxden, hℓQ_ne]
    rw [hx_div]
    exact isPIntegral_int_div_int hℓ hxZ
  · right
    dsimp [IsPMult]
    have hy_div : y / (ℓ : ℚ) = (k : ℚ) / ((y.den : ℤ) : ℚ) := by
      conv_lhs => rw [← y.num_div_den]
      rw [hk]; push_cast; field_simp [hyden, hℓQ_ne]
    rw [hy_div]
    exact isPIntegral_int_div_int hℓ hyZ

private lemma det_eq_zero_of_mulVec_eq_zero {K : Type*} [Field K]
    (N : Matrix (Fin 4) (Fin 4) K) {v : Fin 4 → K} (hv : v ≠ 0) (hmv : N.mulVec v = 0) :
    N.det = 0 := by
  by_contra hne
  have hu : IsUnit N.det := Ne.isUnit hne
  have hv0 : v = 0 := by
    calc v = (1 : Matrix (Fin 4) (Fin 4) K).mulVec v := (Matrix.one_mulVec v).symm
      _ = (N⁻¹ * N).mulVec v := by rw [Matrix.nonsing_inv_mul N hu]
      _ = N⁻¹.mulVec (N.mulVec v) := (Matrix.mulVec_mulVec v N⁻¹ N).symm
      _ = 0 := by rw [hmv, Matrix.mulVec_zero]
  exact hv hv0

private lemma det_one_add_mem_ideal {K : Type*} [CommRing K]
    (InR InM : K → Prop)
    (hMR : ∀ {x}, InM x → InR x)
    (hR1 : InR 1)
    (hM_add : ∀ {x y}, InM x → InM y → InM (x + y))
    (hM_neg : ∀ {x}, InM x → InM (-x))
    (hM_sub : ∀ {x y}, InM x → InM y → InM (x - y))
    (hR_add : ∀ {x y}, InR x → InR y → InR (x + y))
    (hR_sub : ∀ {x y}, InR x → InR y → InR (x - y))
    (hR_mul : ∀ {x y}, InR x → InR y → InR (x * y))
    (hM_mul_l : ∀ {r x}, InR r → InM x → InM (r * x))
    (hM_mul_r : ∀ {x r}, InM x → InR r → InM (x * r))
    (N : Matrix (Fin 4) (Fin 4) K)
    (hN : ∀ i j, InM (N i j)) :
    InM ((1 + N).det - 1) := by
  have h1N_Rl : ∀ i j, InR ((1 + N) i j) := by
    intro i j
    rw [Matrix.add_apply]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq]
      exact hR_add hR1 (hMR (hN i i))
    · rw [Matrix.one_apply_ne hij, zero_add]
      exact hMR (hN i j)
  have hoff : ∀ {i j}, i ≠ j → InM ((1 + N) i j) := by
    intro i j hij
    rw [Matrix.add_apply, Matrix.one_apply_ne hij, zero_add]
    exact hN i j
  have hdiag_prod : InM ((1 + N 0 0) * (1 + N 1 1) * (1 + N 2 2) * (1 + N 3 3) - 1) := by
    have h2 : ∀ {u v : K}, InM u → InM v → InM ((1 + u) * (1 + v) - 1) := by
      intro u v hu hv
      have heq : (1 + u) * (1 + v) - 1 = u + v + u * v := by ring
      rw [heq]
      exact hM_add (hM_add hu hv) (hM_mul_l (hMR hu) hv)
    have h01 := h2 (hN 0 0) (hN 1 1)
    have h23 := h2 (hN 2 2) (hN 3 3)
    have heq4 : (1 + N 0 0) * (1 + N 1 1) * (1 + N 2 2) * (1 + N 3 3) - 1 =
        (1 + ((1 + N 0 0) * (1 + N 1 1) - 1)) *
        (1 + ((1 + N 2 2) * (1 + N 3 3) - 1)) - 1 := by ring
    rw [heq4]
    exact h2 h01 h23
  rw [det_fin4_field (1 + N)]
  let P := 1 + N
  have hPii : ∀ i : Fin 4, P i i = 1 + N i i := fun i => by simp [P]
  have hrest : InM
      (P 0 0 * (-(P 1 1 * (P 2 3 * P 3 2)) -
                 P 1 2 * (P 2 1 * P 3 3 - P 2 3 * P 3 1) +
                 P 1 3 * (P 2 1 * P 3 2 - P 2 2 * P 3 1)) -
       P 0 1 * (P 1 0 * (P 2 2 * P 3 3 - P 2 3 * P 3 2) -
                P 1 2 * (P 2 0 * P 3 3 - P 2 3 * P 3 0) +
                P 1 3 * (P 2 0 * P 3 2 - P 2 2 * P 3 0)) +
       P 0 2 * (P 1 0 * (P 2 1 * P 3 3 - P 2 3 * P 3 1) -
                P 1 1 * (P 2 0 * P 3 3 - P 2 3 * P 3 0) +
                P 1 3 * (P 2 0 * P 3 1 - P 2 1 * P 3 0)) -
       P 0 3 * (P 1 0 * (P 2 1 * P 3 2 - P 2 2 * P 3 1) -
                P 1 1 * (P 2 0 * P 3 2 - P 2 2 * P 3 0) +
                P 1 2 * (P 2 0 * P 3 1 - P 2 1 * P 3 0))) := by
    have hR := h1N_Rl
    have hm23 : InM (P 2 3) := hoff (by decide)
    have hm12 : InM (P 1 2) := hoff (by decide)
    have hm13 : InM (P 1 3) := hoff (by decide)
    have hm01 : InM (P 0 1) := hoff (by decide)
    have hm02 : InM (P 0 2) := hoff (by decide)
    have hm03 : InM (P 0 3) := hoff (by decide)
    have ht0 : InM (P 0 0 * (-(P 1 1 * (P 2 3 * P 3 2)) -
        P 1 2 * (P 2 1 * P 3 3 - P 2 3 * P 3 1) +
        P 1 3 * (P 2 1 * P 3 2 - P 2 2 * P 3 1))) :=
      hM_mul_l (hR 0 0)
        (hM_add
          (hM_sub
            (hM_neg (hM_mul_l (hR 1 1) (hM_mul_r hm23 (hR 3 2))))
            (hM_mul_r hm12 (hR_sub (hR_mul (hR 2 1) (hR 3 3)) (hR_mul (hR 2 3) (hR 3 1)))))
          (hM_mul_r hm13 (hR_sub (hR_mul (hR 2 1) (hR 3 2)) (hR_mul (hR 2 2) (hR 3 1)))))
    have hminor3 : ∀ a b c : Fin 4,
        InR (P 1 a * (P 2 b * P 3 c - P 2 c * P 3 b) -
              P 1 b * (P 2 a * P 3 c - P 2 c * P 3 a) +
              P 1 c * (P 2 a * P 3 b - P 2 b * P 3 a)) := fun a b c =>
      hR_add
        (hR_sub
          (hR_mul (hR 1 a) (hR_sub (hR_mul (hR 2 b) (hR 3 c)) (hR_mul (hR 2 c) (hR 3 b))))
          (hR_mul (hR 1 b) (hR_sub (hR_mul (hR 2 a) (hR 3 c)) (hR_mul (hR 2 c) (hR 3 a)))))
        (hR_mul (hR 1 c) (hR_sub (hR_mul (hR 2 a) (hR 3 b)) (hR_mul (hR 2 b) (hR 3 a))))
    exact hM_sub
      (hM_add
        (hM_sub ht0 (hM_mul_r hm01 (hminor3 0 2 3)))
        (hM_mul_r hm02 (hminor3 0 1 3)))
      (hM_mul_r hm03 (hminor3 0 1 2))
  have hsplit_det :
      (P 0 0 * (P 1 1 * (P 2 2 * P 3 3 - P 2 3 * P 3 2) -
                P 1 2 * (P 2 1 * P 3 3 - P 2 3 * P 3 1) +
                P 1 3 * (P 2 1 * P 3 2 - P 2 2 * P 3 1)) -
       P 0 1 * (P 1 0 * (P 2 2 * P 3 3 - P 2 3 * P 3 2) -
                P 1 2 * (P 2 0 * P 3 3 - P 2 3 * P 3 0) +
                P 1 3 * (P 2 0 * P 3 2 - P 2 2 * P 3 0)) +
       P 0 2 * (P 1 0 * (P 2 1 * P 3 3 - P 2 3 * P 3 1) -
                P 1 1 * (P 2 0 * P 3 3 - P 2 3 * P 3 0) +
                P 1 3 * (P 2 0 * P 3 1 - P 2 1 * P 3 0)) -
       P 0 3 * (P 1 0 * (P 2 1 * P 3 2 - P 2 2 * P 3 1) -
                P 1 1 * (P 2 0 * P 3 2 - P 2 2 * P 3 0) +
                P 1 2 * (P 2 0 * P 3 1 - P 2 1 * P 3 0))) - 1 =
      ((1 + N 0 0) * (1 + N 1 1) * (1 + N 2 2) * (1 + N 3 3) - 1) +
      (P 0 0 * (-(P 1 1 * (P 2 3 * P 3 2)) -
                 P 1 2 * (P 2 1 * P 3 3 - P 2 3 * P 3 1) +
                 P 1 3 * (P 2 1 * P 3 2 - P 2 2 * P 3 1)) -
       P 0 1 * (P 1 0 * (P 2 2 * P 3 3 - P 2 3 * P 3 2) -
                P 1 2 * (P 2 0 * P 3 3 - P 2 3 * P 3 0) +
                P 1 3 * (P 2 0 * P 3 2 - P 2 2 * P 3 0)) +
       P 0 2 * (P 1 0 * (P 2 1 * P 3 3 - P 2 3 * P 3 1) -
                P 1 1 * (P 2 0 * P 3 3 - P 2 3 * P 3 0) +
                P 1 3 * (P 2 0 * P 3 1 - P 2 1 * P 3 0)) -
       P 0 3 * (P 1 0 * (P 2 1 * P 3 2 - P 2 2 * P 3 1) -
                P 1 1 * (P 2 0 * P 3 2 - P 2 2 * P 3 0) +
                P 1 2 * (P 2 0 * P 3 1 - P 2 1 * P 3 0))) := by
    have h00 := hPii 0; have h11 := hPii 1; have h22 := hPii 2; have h33 := hPii 3
    rw [h00, h11, h22, h33]
    ring
  change InM ((P 0 0 * _ - P 0 1 * _ + P 0 2 * _ - P 0 3 * _) - 1)
  rw [hsplit_det]
  exact hM_add hdiag_prod hrest

/-- **Formalized Saller Lemma 6.9 (`DOI: 10.5281/zenodo.23682740, p. 35`)**: at every rational
prime `ℓ` dividing the conductor `f`, the lattice `R_f⁴ = (ℤ + f 𝓞_F)⁴` equipped with
`E = e₁₂ + e₃₄ + ω e₁₃` fails local splitting at `ℓ` (`¬ IsLocallySplitAtPrime L ℓ`). -/
theorem saller_lemma_6_9_not_locally_split
    {F : Type*} [Field F] [NumberField F]
    (hdeg : Module.finrank ℚ F = 2)
    (σ₁ σ₂ : F →+* ℝ) (hne : σ₁ ≠ σ₂) (hconj : ∀ x : F, σ₂ x = σ₁ (qConj x))
    (ω : NumberField.RingOfIntegers F)
    (hbasis : ∀ z : NumberField.RingOfIntegers F,
      ∃ m n : ℤ, z = (m : NumberField.RingOfIntegers F) + n * ω)
    (f : ℕ) (hf : 1 ≤ f) {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hdvd_f : ℓ ∣ f) :
    ¬ IsLocallySplitAtPrime (lemma69Lattice hdeg σ₁ σ₂ hne hconj ω hbasis f hf) ℓ := by
  let L := lemma69Lattice hdeg σ₁ σ₂ hne hconj ω hbasis f hf
  let b_int := intBasisOfOneOmega hdeg ω hbasis
  let bQ := ratBasisOfIntBasis hdeg b_int
  have hbQ0 : bQ 0 = 1 := by simp [bQ, ratBasisOfIntBasis, b_int, intBasisOfOneOmega]
  have hbQ1 : bQ 1 = (ω : F) := by simp [bQ, ratBasisOfIntBasis, b_int, intBasisOfOneOmega]
  obtain ⟨m₂, n₂, hω_sq_int⟩ := hbasis (ω ^ 2)
  have hω_sq : (ω : F) ^ 2 = (m₂ : F) + (n₂ : F) * (ω : F) := by
    simpa using congrArg (algebraMap (NumberField.RingOfIntegers F) F) hω_sq_int
  rintro ⟨A, B, hcompl, hrankA, hrankB, horth, hsplit⟩
  -- Uniqueness & `F`-linear projection `pA` onto `A` along `B`.
  have hex_decomp : ∀ u : Fin 4 → F, ∃ a ∈ A, ∃ b ∈ B, u = a + b := by
    intro u
    have htop : u ∈ A ⊔ B := by rw [hcompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp htop with ⟨a, ha, b, hb, hab⟩
    exact ⟨a, ha, b, hb, hab.symm⟩
  choose pA_fn hpA_mem pB_fn hpB_mem hpAB_eq using hex_decomp
  have huniq : ∀ {u a₁ b₁ a₂ b₂},
      a₁ ∈ A → b₁ ∈ B → a₂ ∈ A → b₂ ∈ B → a₁ + b₁ = u → a₂ + b₂ = u → a₁ = a₂ := by
    intro u a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ h1 h2
    have heq_ab : a₁ - a₂ = b₂ - b₁ := by
      have : a₁ + b₁ = a₂ + b₂ := h1.trans h2.symm
      ext r
      have hr := congrFun this r
      dsimp at hr ⊢
      linear_combination hr
    have hmem_inf : a₁ - a₂ ∈ A ⊓ B :=
      ⟨Submodule.sub_mem _ ha₁ ha₂, heq_ab ▸ Submodule.sub_mem _ hb₂ hb₁⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem_inf
    exact sub_eq_zero.mp hmem_inf
  have hpA_add : ∀ u v, pA_fn (u + v) = pA_fn u + pA_fn v := by
    intro u v
    exact huniq (hpA_mem (u + v)) (hpB_mem (u + v))
      (Submodule.add_mem _ (hpA_mem u) (hpA_mem v))
      (Submodule.add_mem _ (hpB_mem u) (hpB_mem v))
      (hpAB_eq (u + v)).symm
      (by calc (pA_fn u + pA_fn v) + (pB_fn u + pB_fn v)
            = (pA_fn u + pB_fn u) + (pA_fn v + pB_fn v) := by abel
          _ = u + v := by rw [← hpAB_eq u, ← hpAB_eq v])
  have hpA_smul : ∀ (c : F) u, pA_fn (c • u) = c • pA_fn u := by
    intro c u
    exact huniq (hpA_mem (c • u)) (hpB_mem (c • u))
      (Submodule.smul_mem _ c (hpA_mem u))
      (Submodule.smul_mem _ c (hpB_mem u))
      (hpAB_eq (c • u)).symm
      (by rw [← smul_add, ← hpAB_eq u])
  have hpA_of_A : ∀ {a}, a ∈ A → pA_fn a = a := by
    intro a ha
    exact huniq (hpA_mem a) (hpB_mem a) ha (Submodule.zero_mem B)
      (hpAB_eq a).symm (add_zero a)
  have hpA_of_B : ∀ {b}, b ∈ B → pA_fn b = 0 := by
    intro b hb
    exact huniq (hpA_mem b) (hpB_mem b) (Submodule.zero_mem A) hb
      (hpAB_eq b).symm (zero_add b)
  have hpA_idem : ∀ u, pA_fn (pA_fn u) = pA_fn u := fun u => hpA_of_A (hpA_mem u)
  have hpA_Esym : ∀ u v, L.E (pA_fn u) v = L.E u (pA_fn v) := by
    intro u v
    conv_lhs => rw [hpAB_eq v]
    conv_rhs => rw [hpAB_eq u]
    have h1 : L.E (pA_fn u) (pB_fn v) = 0 := horth _ (hpA_mem u) _ (hpB_mem v)
    have h2 : L.E (pB_fn u) (pA_fn v) = 0 := by
      rw [altForm_skew L.E L.E_alt, horth _ (hpA_mem v) _ (hpB_mem u), neg_zero]
    simp only [map_add, LinearMap.add_apply, h1, h2, add_zero]
  have hpA_Eself : ∀ u, L.E u (pA_fn u) = 0 := by
    intro u
    conv_lhs => arg 1; rw [hpAB_eq u]
    have h2 : L.E (pB_fn u) (pA_fn u) = 0 := by
      rw [altForm_skew L.E L.E_alt, horth _ (hpA_mem u) _ (hpB_mem u), neg_zero]
    simp only [map_add, LinearMap.add_apply, L.E_alt, h2, add_zero]
  -- `4 × 4` matrix `M` of `pA_fn` in the standard `F`-basis `e_0, e_1, e_2, e_3`.
  let M : Matrix (Fin 4) (Fin 4) F := Matrix.of fun i j => pA_fn (Pi.single j 1) i
  have hM_mulVec : ∀ u : Fin 4 → F, M.mulVec u = pA_fn u := by
    intro u
    have hu_sum : u = ∑ j : Fin 4, u j • Pi.single j (1 : F) := by
      ext i; rw [Fin.sum_univ_four]; fin_cases i <;> simp
    have hlin : pA_fn (∑ j : Fin 4, u j • Pi.single j (1 : F)) =
        ∑ j : Fin 4, u j • pA_fn (Pi.single j (1 : F)) := by
      rw [Fin.sum_univ_four, Fin.sum_univ_four,
        hpA_add, hpA_add, hpA_add, hpA_smul, hpA_smul, hpA_smul, hpA_smul]
    conv_rhs => rw [hu_sum, hlin]
    ext i
    dsimp [Matrix.mulVec, dotProduct, M]
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    simp [mul_comm]
  have hM_idem : M * M = M := by
    ext i j
    have h1 := congrFun (hM_mulVec (pA_fn (Pi.single j 1))) i
    rw [hpA_idem] at h1
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, M] using h1
  -- Both `M.det = 0` (`B ≠ ⊥`) and `(1 - M).det = 0` (`A ≠ ⊥`).
  have hex_A_nz : ∃ a₀ ∈ A, a₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hbot : A = ⊥ := (Submodule.eq_bot_iff A).mpr hall
    rw [hbot, finrank_bot] at hrankA
    omega
  have hex_B_nz : ∃ b₀ ∈ B, b₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hbot : B = ⊥ := (Submodule.eq_bot_iff B).mpr hall
    rw [hbot, finrank_bot] at hrankB
    omega
  rcases hex_A_nz with ⟨a₀, ha₀_mem, ha₀_ne⟩
  rcases hex_B_nz with ⟨b₀, hb₀_mem, hb₀_ne⟩
  have hM_det0 : M.det = 0 := by
    refine det_eq_zero_of_mulVec_eq_zero M hb₀_ne ?_
    rw [hM_mulVec, hpA_of_B hb₀_mem]
  have h1M_det0 : (1 - M).det = 0 := by
    refine det_eq_zero_of_mulVec_eq_zero (1 - M) ha₀_ne ?_
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hM_mulVec, hpA_of_A ha₀_mem, sub_self]
  -- Extract `(1, ω)`-coordinates `M i j = α i j + β i j * ω` with `IsPIntegral ℓ (α i j)` and `IsPMult ℓ (β i j)`.
  have hcoords_lat : ∀ v ∈ L.lattice, ∀ i : Fin 4,
      ∃ m n : ℤ, v i = (m : F) + ((f : ℤ) * n : F) * (ω : F) := by
    intro v hv
    refine Submodule.span_induction
      (p := fun v _ => ∀ i : Fin 4, ∃ m n : ℤ, v i = (m : F) + ((f : ℤ) * n : F) * (ω : F))
      (fun x hx i => ?_)
      (fun i => ⟨0, 0, by simp⟩)
      (fun x y _ _ hx hy i => by
        obtain ⟨m₁, n₁, h₁⟩ := hx i
        obtain ⟨m₂', n₂', h₂⟩ := hy i
        exact ⟨m₁ + m₂', n₁ + n₂', by rw [Pi.add_apply, h₁, h₂]; push_cast; ring⟩)
      (fun z x _ hx i => by
        obtain ⟨m₁, n₁, h₁⟩ := hx i
        exact ⟨z * m₁, z * n₁, by
          change (z • x) i = _; simp [zsmul_eq_mul, h₁]; ring⟩)
      hv
    rcases hx with ⟨k, rfl⟩
    by_cases hk : (⟨k.val / 2, by omega⟩ : Fin 4) = i
    · by_cases hev : k.val % 2 = 0
      · refine ⟨1, 0, ?_⟩
        dsimp [L, lemma69Lattice]; rw [hk, Pi.single_eq_same]; simp [hev]
      · refine ⟨0, 1, ?_⟩
        dsimp [L, lemma69Lattice]; rw [hk, Pi.single_eq_same]; simp [hev]
    · refine ⟨0, 0, ?_⟩
      dsimp [L, lemma69Lattice]; rw [Pi.single_eq_of_ne' hk]; simp
  let α : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of fun i j => bQ.repr (M i j) 0
  let β : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of fun i j => bQ.repr (M i j) 1
  have hM_decomp : ∀ x : F,
      x = algebraMap ℚ F (bQ.repr x 0) + algebraMap ℚ F (bQ.repr x 1) * (ω : F) := by
    intro x
    have hs := (bQ.sum_repr x).symm
    rw [Fin.sum_univ_two, hbQ0, hbQ1] at hs
    simpa [Algebra.smul_def] using hs
  have hbQ_coords : ∀ (q₀ q₁ : ℚ),
      bQ.repr (algebraMap ℚ F q₀ + algebraMap ℚ F q₁ * (ω : F)) 0 = q₀ ∧
      bQ.repr (algebraMap ℚ F q₀ + algebraMap ℚ F q₁ * (ω : F)) 1 = q₁ := by
    intro q₀ q₁
    have hcomb : algebraMap ℚ F q₀ + algebraMap ℚ F q₁ * (ω : F) = q₀ • bQ 0 + q₁ • bQ 1 := by
      rw [hbQ0, hbQ1]; simp [Algebra.smul_def]
    rw [hcomb]
    simp
  have hM_αβ : ∀ i j : Fin 4,
      IsPIntegral ℓ (α i j) ∧ IsPMult ℓ (β i j) := by
    intro i j
    have hej_mem : Pi.single j (1 : F) ∈ L.lattice := by
      have heq : Pi.single j (1 : F) = L.basisVec ⟨2 * j.val, by omega⟩ := by
        fin_cases j <;> (ext r; fin_cases r <;> simp [L, lemma69Lattice])
      rw [heq]; exact Submodule.subset_span ⟨_, rfl⟩
    obtain ⟨a, haA, b, hbB, hab_eq, ⟨d₁, hd₁_ndvd, hd₁_mem⟩, _⟩ := hsplit _ hej_mem
    have ha_eq : a = pA_fn (Pi.single j 1) :=
      huniq haA hbB (hpA_mem _) (hpB_mem _) hab_eq.symm (hpAB_eq _).symm
    rw [ha_eq] at hd₁_mem
    obtain ⟨m_z, n_z, hcoord⟩ := hcoords_lat _ hd₁_mem i
    have hd₁_ne : d₁ ≠ 0 := fun h0 => hd₁_ndvd (h0 ▸ dvd_zero _)
    have hd₁F_ne : (d₁ : F) ≠ 0 := Int.cast_ne_zero.mpr hd₁_ne
    have hMij_eq : M i j =
        algebraMap ℚ F ((m_z : ℚ) / (d₁ : ℚ)) +
        algebraMap ℚ F ((((f : ℤ) * n_z : ℤ) : ℚ) / (d₁ : ℚ)) * (ω : F) := by
      have h1 : (d₁ : F) * M i j = (m_z : F) + (f : F) * (n_z : F) * (ω : F) := by
        simpa [M, zsmul_eq_mul] using hcoord
      simp only [map_div₀, map_intCast]
      push_cast
      field_simp [hd₁F_ne]
      linear_combination h1
    have hα_eq : α i j = (m_z : ℚ) / (d₁ : ℚ) := by
      dsimp [α]; rw [hMij_eq]; exact (hbQ_coords _ _).1
    have hβ_eq : β i j = (((f : ℤ) * n_z : ℤ) : ℚ) / (d₁ : ℚ) := by
      dsimp [β]; rw [hMij_eq]; exact (hbQ_coords _ _).2
    refine ⟨?_, ?_⟩
    · rw [hα_eq]; exact isPIntegral_int_div_int hℓ hd₁_ndvd
    · rcases hdvd_f with ⟨k_f, hkf⟩
      dsimp [IsPMult]
      have hℓQ_ne : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
      have hdiv : β i j / (ℓ : ℚ) = (((k_f : ℤ) * n_z : ℤ) : ℚ) / (d₁ : ℚ) := by
        rw [hβ_eq, hkf]; push_cast
        have hd₁Q_ne : (d₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd₁_ne
        field_simp [hd₁Q_ne, hℓQ_ne]
      rw [hdiv]
      exact isPIntegral_int_div_int hℓ hd₁_ndvd
  have hα_int : ∀ i j, IsPIntegral ℓ (α i j) := fun i j => (hM_αβ i j).1
  have hβ_mult : ∀ i j, IsPMult ℓ (β i j) := fun i j => (hM_αβ i j).2
  -- Extract exact `E`-orthogonality equations `(G * M)_{r, s}` in `F`:
  let gm : Fin 4 → Fin 4 → F := fun r s => L.E (Pi.single r 1) (pA_fn (Pi.single s 1))
  have hgm_diag : ∀ r : Fin 4, gm r r = 0 := fun r => hpA_Eself (Pi.single r 1)
  have hgm_skew : ∀ r s : Fin 4, gm r s + gm s r = 0 := by
    intro r s
    dsimp [gm]
    rw [← hpA_Esym (Pi.single s 1) (Pi.single r 1),
      altForm_skew L.E L.E_alt (pA_fn (Pi.single s 1)) (Pi.single r 1), add_neg_cancel]
  have hgm0 : ∀ s : Fin 4, gm 0 s = M 1 s + (ω : F) * M 2 s := by
    intro s; change lemma69AltForm (ω : F) _ _ = _; simp [lemma69AltForm, M]
  have hgm1 : ∀ s : Fin 4, gm 1 s = -M 0 s := by
    intro s; change lemma69AltForm (ω : F) _ _ = _; simp [lemma69AltForm, M]
  have hgm2 : ∀ s : Fin 4, gm 2 s = -(ω : F) * M 0 s + M 3 s := by
    intro s; change lemma69AltForm (ω : F) _ _ = _; simp [lemma69AltForm, M]; ring
  have hgm3 : ∀ s : Fin 4, gm 3 s = -M 2 s := by
    intro s; change lemma69AltForm (ω : F) _ _ = _; simp [lemma69AltForm, M]
  -- Helper: `(ω : F) * M i j` has `(1, ω)`-coordinates `(m₂ * β i j, α i j + n₂ * β i j)`.
  have hωM_coords : ∀ i j : Fin 4,
      bQ.repr ((ω : F) * M i j) 0 = (m₂ : ℚ) * β i j ∧
      bQ.repr ((ω : F) * M i j) 1 = α i j + (n₂ : ℚ) * β i j := by
    intro i j
    have heq : (ω : F) * M i j =
        algebraMap ℚ F ((m₂ : ℚ) * β i j) +
        algebraMap ℚ F (α i j + (n₂ : ℚ) * β i j) * (ω : F) := by
      conv_lhs => rw [hM_decomp (M i j)]
      change (ω : F) * (algebraMap ℚ F (α i j) + algebraMap ℚ F (β i j) * (ω : F)) = _
      simp only [map_add, map_mul, map_intCast]
      linear_combination (algebraMap ℚ F (β i j)) * hω_sq
    rw [heq]; exact hbQ_coords _ _
  have hm₂_int : IsPIntegral ℓ (m₂ : ℚ) := isPIntegral_intCast hℓ m₂
  have hn₂_int : IsPIntegral ℓ (n₂ : ℚ) := isPIntegral_intCast hℓ n₂
  -- Deduce mod-`ℓ` structure of `α`:
  have hα20 : IsPMult ℓ (α 2 0) := by
    have h0 := congrArg (fun z => bQ.repr z 1) (hgm_diag 0)
    rw [hgm0 0] at h0
    simp only [map_add, map_zero, Finsupp.coe_add, Finsupp.coe_zero, Pi.add_apply, Pi.zero_apply, (hωM_coords 2 0).2] at h0
    change β 1 0 + (α 2 0 + (n₂ : ℚ) * β 2 0) = 0 at h0
    have heq : α 2 0 = -(β 1 0 + (n₂ : ℚ) * β 2 0) := by linarith
    rw [heq]
    exact ((hβ_mult 1 0).add hℓ ((hβ_mult 2 0).mul_left hℓ hn₂_int)).neg
  have hα10 : IsPMult ℓ (α 1 0) := by
    have h0 := congrArg (fun z => bQ.repr z 0) (hgm_diag 0)
    rw [hgm0 0] at h0
    simp only [map_add, map_zero, Finsupp.coe_add, Finsupp.coe_zero, Pi.add_apply, Pi.zero_apply, (hωM_coords 2 0).1] at h0
    change α 1 0 + (m₂ : ℚ) * β 2 0 = 0 at h0
    have heq : α 1 0 = -((m₂ : ℚ) * β 2 0) := by linarith
    rw [heq]; exact ((hβ_mult 2 0).mul_left hℓ hm₂_int).neg
  have hα01 : IsPMult ℓ (α 0 1) := by
    have h0 := hgm_diag 1; rw [hgm1 1, neg_eq_zero] at h0
    have : α 0 1 = 0 := by dsimp [α]; rw [h0]; simp
    rw [this]; exact isPMult_zero hℓ
  have hα02 : IsPMult ℓ (α 0 2) := by
    have h0 := congrArg (fun z => bQ.repr z 1) (hgm_diag 2)
    rw [hgm2 2, neg_mul] at h0
    simp only [map_add, map_neg, map_zero, Finsupp.coe_add, Finsupp.coe_neg, Finsupp.coe_zero, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, (hωM_coords 0 2).2] at h0
    change -(α 0 2 + (n₂ : ℚ) * β 0 2) + β 3 2 = 0 at h0
    have heq : α 0 2 = β 3 2 - (n₂ : ℚ) * β 0 2 := by linarith
    rw [heq]; exact (hβ_mult 3 2).sub hℓ ((hβ_mult 0 2).mul_left hℓ hn₂_int)
  have hα32 : IsPMult ℓ (α 3 2) := by
    have h0 := congrArg (fun z => bQ.repr z 0) (hgm_diag 2)
    rw [hgm2 2, neg_mul] at h0
    simp only [map_add, map_neg, map_zero, Finsupp.coe_add, Finsupp.coe_neg, Finsupp.coe_zero, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, (hωM_coords 0 2).1] at h0
    change -((m₂ : ℚ) * β 0 2) + α 3 2 = 0 at h0
    have heq : α 3 2 = (m₂ : ℚ) * β 0 2 := by linarith
    rw [heq]; exact (hβ_mult 0 2).mul_left hℓ hm₂_int
  have hα23 : IsPMult ℓ (α 2 3) := by
    have h0 := hgm_diag 3; rw [hgm3 3, neg_eq_zero] at h0
    have : α 2 3 = 0 := by dsimp [α]; rw [h0]; simp
    rw [this]; exact isPMult_zero hℓ
  have hα21 : IsPMult ℓ (α 2 1) := by
    have h0 := congrArg (fun z => bQ.repr z 1) (hgm_skew 0 1)
    rw [hgm0 1, hgm1 0] at h0
    simp only [map_add, map_neg, map_zero, Finsupp.coe_add, Finsupp.coe_neg, Finsupp.coe_zero, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, (hωM_coords 2 1).2] at h0
    change (β 1 1 + (α 2 1 + (n₂ : ℚ) * β 2 1)) + (-β 0 0) = 0 at h0
    have heq : α 2 1 = β 0 0 - β 1 1 - (n₂ : ℚ) * β 2 1 := by linarith
    rw [heq]
    exact ((hβ_mult 0 0).sub hℓ (hβ_mult 1 1)).sub hℓ ((hβ_mult 2 1).mul_left hℓ hn₂_int)
  have hα11_sub : IsPMult ℓ (α 1 1 - α 0 0) := by
    have h0 := congrArg (fun z => bQ.repr z 0) (hgm_skew 0 1)
    rw [hgm0 1, hgm1 0] at h0
    simp only [map_add, map_neg, map_zero, Finsupp.coe_add, Finsupp.coe_neg, Finsupp.coe_zero, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, (hωM_coords 2 1).1] at h0
    change (α 1 1 + (m₂ : ℚ) * β 2 1) + (-α 0 0) = 0 at h0
    have heq : α 1 1 - α 0 0 = -((m₂ : ℚ) * β 2 1) := by linarith
    rw [heq]; exact ((hβ_mult 2 1).mul_left hℓ hm₂_int).neg
  have hα22_sub : IsPMult ℓ (α 2 2 - α 0 0) := by
    have h0 := congrArg (fun z => bQ.repr z 1) (hgm_skew 0 2)
    rw [hgm0 2, hgm2 0, neg_mul] at h0
    simp only [map_add, map_neg, map_zero, Finsupp.coe_add, Finsupp.coe_neg, Finsupp.coe_zero, Pi.add_apply, Pi.neg_apply, Pi.zero_apply,
      (hωM_coords 2 2).2, (hωM_coords 0 0).2] at h0
    change (β 1 2 + (α 2 2 + (n₂ : ℚ) * β 2 2)) + (-(α 0 0 + (n₂ : ℚ) * β 0 0) + β 3 0) = 0 at h0
    have heq : α 2 2 - α 0 0 =
        (n₂ : ℚ) * β 0 0 - β 1 2 - (n₂ : ℚ) * β 2 2 - β 3 0 := by linarith
    rw [heq]
    exact ((((hβ_mult 0 0).mul_left hℓ hn₂_int).sub hℓ (hβ_mult 1 2)).sub hℓ
      ((hβ_mult 2 2).mul_left hℓ hn₂_int)).sub hℓ (hβ_mult 3 0)
  have hα12_add : IsPMult ℓ (α 1 2 + α 3 0) := by
    have h0 := congrArg (fun z => bQ.repr z 0) (hgm_skew 0 2)
    rw [hgm0 2, hgm2 0, neg_mul] at h0
    simp only [map_add, map_neg, map_zero, Finsupp.coe_add, Finsupp.coe_neg, Finsupp.coe_zero, Pi.add_apply, Pi.neg_apply, Pi.zero_apply,
      (hωM_coords 2 2).1, (hωM_coords 0 0).1] at h0
    change (α 1 2 + (m₂ : ℚ) * β 2 2) + (-((m₂ : ℚ) * β 0 0) + α 3 0) = 0 at h0
    have heq : α 1 2 + α 3 0 = (m₂ : ℚ) * β 0 0 - (m₂ : ℚ) * β 2 2 := by linarith
    rw [heq]
    exact ((hβ_mult 0 0).mul_left hℓ hm₂_int).sub hℓ ((hβ_mult 2 2).mul_left hℓ hm₂_int)
  have hα13 : IsPMult ℓ (α 1 3) := by
    have h0 := congrArg (fun z => bQ.repr z 0) (hgm_skew 0 3)
    rw [hgm0 3, hgm3 0] at h0
    simp only [map_add, map_neg, map_zero, Finsupp.coe_add, Finsupp.coe_neg, Finsupp.coe_zero, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, (hωM_coords 2 3).1] at h0
    change (α 1 3 + (m₂ : ℚ) * β 2 3) + (-α 2 0) = 0 at h0
    have heq : α 1 3 = α 2 0 - (m₂ : ℚ) * β 2 3 := by linarith
    rw [heq]; exact hα20.sub hℓ ((hβ_mult 2 3).mul_left hℓ hm₂_int)
  have hα31 : IsPMult ℓ (α 3 1) := by
    have h0 := congrArg (fun z => bQ.repr z 0) (hgm_skew 1 2)
    rw [hgm1 2, hgm2 1, neg_mul] at h0
    simp only [map_add, map_neg, map_zero, Finsupp.coe_add, Finsupp.coe_neg, Finsupp.coe_zero, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, (hωM_coords 0 1).1] at h0
    change (-α 0 2) + (-((m₂ : ℚ) * β 0 1) + α 3 1) = 0 at h0
    have heq : α 3 1 = α 0 2 + (m₂ : ℚ) * β 0 1 := by linarith
    rw [heq]; exact hα02.add hℓ ((hβ_mult 0 1).mul_left hℓ hm₂_int)
  have hα03 : IsPMult ℓ (α 0 3) := by
    have h0 := congrArg (fun z => bQ.repr z 0) (hgm_skew 1 3)
    rw [hgm1 3, hgm3 1] at h0
    simp only [map_add, map_neg, map_zero, Finsupp.coe_add, Finsupp.coe_neg, Finsupp.coe_zero, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at h0
    change (-α 0 3) + (-α 2 1) = 0 at h0
    have heq : α 0 3 = -α 2 1 := by linarith
    rw [heq]; exact hα21.neg
  have hα33_sub : IsPMult ℓ (α 3 3 - α 0 0) := by
    have h0 := congrArg (fun z => bQ.repr z 0) (hgm_skew 2 3)
    rw [hgm2 3, hgm3 2, neg_mul] at h0
    simp only [map_add, map_neg, map_zero, Finsupp.coe_add, Finsupp.coe_neg, Finsupp.coe_zero, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, (hωM_coords 0 3).1] at h0
    change (-((m₂ : ℚ) * β 0 3) + α 3 3) + (-α 2 2) = 0 at h0
    have heq : α 3 3 - α 0 0 = (α 2 2 - α 0 0) + (m₂ : ℚ) * β 0 3 := by linarith
    rw [heq]; exact hα22_sub.add hℓ ((hβ_mult 0 3).mul_left hℓ hm₂_int)
  -- Local ring `R_ℓ` and maximal ideal `𝔪_ℓ` inside `F` via `bQ.repr`:
  let InRl : F → Prop := fun x => IsPIntegral ℓ (bQ.repr x 0) ∧ IsPIntegral ℓ (bQ.repr x 1)
  let InMl : F → Prop := fun x => IsPMult ℓ (bQ.repr x 0) ∧ IsPMult ℓ (bQ.repr x 1)
  have hMl_to_Rl : ∀ {x}, InMl x → InRl x := fun hx => ⟨hx.1.isPIntegral hℓ, hx.2.isPIntegral hℓ⟩
  have hRl_1 : InRl 1 := by
    rw [← hbQ0]
    refine ⟨?_, ?_⟩
    · simpa using isPIntegral_intCast hℓ 1
    · simpa using isPIntegral_zero hℓ
  have hMl_0 : InMl 0 := by simp [InMl, isPMult_zero hℓ]
  have hMl_add : ∀ {x y}, InMl x → InMl y → InMl (x + y) := fun hx hy => by
    simp only [InMl, map_add, Finsupp.coe_add, Pi.add_apply]
    exact ⟨hx.1.add hℓ hy.1, hx.2.add hℓ hy.2⟩
  have hMl_neg : ∀ {x}, InMl x → InMl (-x) := fun hx => by
    simp only [InMl, map_neg, Finsupp.coe_neg, Pi.neg_apply]
    exact ⟨hx.1.neg, hx.2.neg⟩
  have hMl_sub : ∀ {x y}, InMl x → InMl y → InMl (x - y) := fun hx hy => by
    rw [sub_eq_add_neg]; exact hMl_add hx (hMl_neg hy)
  have hRl_add : ∀ {x y}, InRl x → InRl y → InRl (x + y) := fun hx hy => by
    simp only [InRl, map_add, Finsupp.coe_add, Pi.add_apply]
    exact ⟨hx.1.add hℓ hy.1, hx.2.add hℓ hy.2⟩
  have hRl_sub : ∀ {x y}, InRl x → InRl y → InRl (x - y) := fun hx hy => by
    simp only [InRl, map_sub, Finsupp.coe_sub, Pi.sub_apply]
    exact ⟨hx.1.sub hℓ hy.1, hx.2.sub hℓ hy.2⟩
  have hmul_coords : ∀ x y : F,
      bQ.repr (x * y) 0 = bQ.repr x 0 * bQ.repr y 0 + (m₂ : ℚ) * (bQ.repr x 1 * bQ.repr y 1) ∧
      bQ.repr (x * y) 1 =
        bQ.repr x 0 * bQ.repr y 1 + bQ.repr x 1 * bQ.repr y 0 +
          (n₂ : ℚ) * (bQ.repr x 1 * bQ.repr y 1) := by
    intro x y
    have heq : x * y =
        algebraMap ℚ F (bQ.repr x 0 * bQ.repr y 0 + (m₂ : ℚ) * (bQ.repr x 1 * bQ.repr y 1)) +
        algebraMap ℚ F
          (bQ.repr x 0 * bQ.repr y 1 + bQ.repr x 1 * bQ.repr y 0 +
            (n₂ : ℚ) * (bQ.repr x 1 * bQ.repr y 1)) * (ω : F) := by
      conv_lhs => rw [hM_decomp x, hM_decomp y]
      simp only [map_add, map_mul, map_intCast]
      linear_combination (algebraMap ℚ F (bQ.repr x 1) * algebraMap ℚ F (bQ.repr y 1)) * hω_sq
    rw [heq]; exact hbQ_coords _ _
  have hRl_mul : ∀ {x y}, InRl x → InRl y → InRl (x * y) := by
    intro x y hx hy
    obtain ⟨h0, h1⟩ := hmul_coords x y
    refine ⟨?_, ?_⟩
    · rw [h0]; exact (hx.1.mul hℓ hy.1).add hℓ (hm₂_int.mul hℓ (hx.2.mul hℓ hy.2))
    · rw [h1]
      exact ((hx.1.mul hℓ hy.2).add hℓ (hx.2.mul hℓ hy.1)).add hℓ
        (hn₂_int.mul hℓ (hx.2.mul hℓ hy.2))
  have hMl_mul_left : ∀ {r x}, InRl r → InMl x → InMl (r * x) := by
    intro r x hr hx
    obtain ⟨h0, h1⟩ := hmul_coords r x
    refine ⟨?_, ?_⟩
    · rw [h0]
      exact (hx.1.mul_left hℓ hr.1).add hℓ
        ((hx.2.mul_left hℓ hr.2).mul_left hℓ hm₂_int)
    · rw [h1]
      exact ((hx.2.mul_left hℓ hr.1).add hℓ (hx.1.mul_left hℓ hr.2)).add hℓ
        ((hx.2.mul_left hℓ hr.2).mul_left hℓ hn₂_int)
  have hMl_mul_right : ∀ {x r}, InMl x → InRl r → InMl (x * r) := by
    intro x r hx hr; rw [mul_comm]; exact hMl_mul_left hr hx
  have hnot_Ml_1 : ¬ InMl 1 := by
    intro h1
    have hc0 : bQ.repr 1 0 = 1 := by rw [← hbQ0]; simp
    exact not_isPMult_one hℓ (hc0 ▸ h1.1)
  -- Compare `(M * M) i j = M i j` on `1`-coordinates (`(α * α - α) i j ∈ I_ℓ`):
  have hM_Rl : ∀ i j, InRl (M i j) := fun i j => ⟨hα_int i j, (hβ_mult i j).isPIntegral hℓ⟩
  have hα_sq_mod : ∀ i j : Fin 4, IsPMult ℓ ((α * α) i j - α i j) := by
    intro i j
    have hMM_ij : ∑ k : Fin 4, M i k * M k j = M i j := by
      simpa [Matrix.mul_apply] using congrFun (congrFun hM_idem i) j
    have hcoord0 : bQ.repr (∑ k : Fin 4, M i k * M k j) 0 = α i j :=
      congrArg (fun z => bQ.repr z 0) hMM_ij
    rw [Fin.sum_univ_four] at hcoord0
    have hk0 : ∀ k : Fin 4, bQ.repr (M i k * M k j) 0 =
        α i k * α k j + (m₂ : ℚ) * (β i k * β k j) := fun k => (hmul_coords (M i k) (M k j)).1
    simp only [map_add, Finsupp.coe_add, Pi.add_apply, hk0] at hcoord0
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    have heq : (α i 0 * α 0 j + α i 1 * α 1 j + α i 2 * α 2 j + α i 3 * α 3 j) - α i j =
        -((m₂ : ℚ) * (β i 0 * β 0 j) + (m₂ : ℚ) * (β i 1 * β 1 j) +
          (m₂ : ℚ) * (β i 2 * β 2 j) + (m₂ : ℚ) * (β i 3 * β 3 j)) := by linarith
    rw [heq]
    have hterm : ∀ k : Fin 4, IsPMult ℓ ((m₂ : ℚ) * (β i k * β k j)) := fun k =>
      ((hβ_mult i k).mul_right hℓ ((hβ_mult k j).isPIntegral hℓ)).mul_left hℓ hm₂_int
    exact ((((hterm 0).add hℓ (hterm 1)).add hℓ (hterm 2)).add hℓ (hterm 3)).neg
  -- Extract `λ * (λ - 1) ∈ I_ℓ` from `(0, 0)` and `2 * λ * μ - μ ∈ I_ℓ` from `(1, 2)`:
  let lam : ℚ := α 0 0
  let mu : ℚ := α 1 2
  have hlam_idem : IsPMult ℓ (lam * (lam - 1)) := by
    have h00 := hα_sq_mod 0 0
    rw [Matrix.mul_apply, Fin.sum_univ_four] at h00
    have heq : lam * (lam - 1) =
        (α 0 0 * α 0 0 + α 0 1 * α 1 0 + α 0 2 * α 2 0 + α 0 3 * α 3 0 - α 0 0) -
        (α 0 1 * α 1 0 + α 0 2 * α 2 0 + α 0 3 * α 3 0) := by dsimp [lam]; ring
    rw [heq]
    exact h00.sub hℓ
      (((hα01.mul_right hℓ (hα_int 1 0)).add hℓ (hα02.mul_right hℓ (hα_int 2 0))).add hℓ
        (hα03.mul_right hℓ (hα_int 3 0)))
  have hmu_eq : IsPMult ℓ (2 * lam * mu - mu) := by
    have h12 := hα_sq_mod 1 2
    rw [Matrix.mul_apply, Fin.sum_univ_four] at h12
    have heq : 2 * lam * mu - mu =
        (α 1 0 * α 0 2 + α 1 1 * α 1 2 + α 1 2 * α 2 2 + α 1 3 * α 3 2 - α 1 2) -
        (α 1 0 * α 0 2 + (α 1 1 - α 0 0) * α 1 2 + α 1 2 * (α 2 2 - α 0 0) + α 1 3 * α 3 2) := by
      dsimp [lam, mu]; ring
    rw [heq]
    exact h12.sub hℓ
      ((((hα10.mul_right hℓ (hα_int 0 2)).add hℓ
          (hα11_sub.mul_right hℓ (hα_int 1 2))).add hℓ
        (hα22_sub.mul_left hℓ (hα_int 1 2))).add hℓ
        (hα13.mul_right hℓ (hα_int 3 2)))
  have hdet_one_add : ∀ N : Matrix (Fin 4) (Fin 4) F,
      (∀ i j, InMl (N i j)) → InMl ((1 + N).det - 1) :=
    det_one_add_mem_ideal InRl InMl hMl_to_Rl hRl_1 hMl_add hMl_neg hMl_sub
      hRl_add hRl_sub hRl_mul hMl_mul_left hMl_mul_right
  clear hgm0 hgm1 hgm2 hgm3 hgm_diag hgm_skew hωM_coords hcoords_lat hM_αβ hα_sq_mod
  -- Split on `lam ∈ I_ℓ ∨ (lam - 1) ∈ I_ℓ`:
  have hlam_cases : IsPMult ℓ lam ∨ IsPMult ℓ (lam - 1) :=
    hlam_idem.or_of_mul hℓ (hα_int 0 0) ((hα_int 0 0).sub hℓ (isPIntegral_intCast hℓ 1))
  rcases hlam_cases with hlam0 | hlam1
  · -- Case 1: `lam ∈ I_ℓ`, so `mu ∈ I_ℓ` and every entry of `-M` lies in `𝔪_ℓ`, contradicting `(1 - M).det = 0`.
    have hmu0 : IsPMult ℓ mu := by
      have h2lm : IsPMult ℓ (2 * lam * mu) :=
        (hlam0.mul_left hℓ (isPIntegral_intCast hℓ 2)).mul_right hℓ (hα_int 1 2)
      have heq : mu = 2 * lam * mu - (2 * lam * mu - mu) := by ring
      rw [heq]; exact h2lm.sub hℓ hmu_eq
    have hα30 : IsPMult ℓ (α 3 0) := by
      have heq : α 3 0 = (α 1 2 + α 3 0) - mu := by dsimp [mu]; ring
      rw [heq]; exact hα12_add.sub hℓ hmu0
    have hα11 : IsPMult ℓ (α 1 1) := by
      have heq : α 1 1 = (α 1 1 - α 0 0) + lam := by dsimp [lam]; ring
      rw [heq]; exact hα11_sub.add hℓ hlam0
    have hα22 : IsPMult ℓ (α 2 2) := by
      have heq : α 2 2 = (α 2 2 - α 0 0) + lam := by dsimp [lam]; ring
      rw [heq]; exact hα22_sub.add hℓ hlam0
    have hα33 : IsPMult ℓ (α 3 3) := by
      have heq : α 3 3 = (α 3 3 - α 0 0) + lam := by dsimp [lam]; ring
      rw [heq]; exact hα33_sub.add hℓ hlam0
    have hM_Ml : ∀ i j, InMl (-M i j) := by
      intro i j
      apply hMl_neg
      refine ⟨?_, hβ_mult i j⟩
      change IsPMult ℓ (α i j)
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact hlam0
      | ⟨0, _⟩, ⟨1, _⟩ => exact hα01
      | ⟨0, _⟩, ⟨2, _⟩ => exact hα02
      | ⟨0, _⟩, ⟨3, _⟩ => exact hα03
      | ⟨1, _⟩, ⟨0, _⟩ => exact hα10
      | ⟨1, _⟩, ⟨1, _⟩ => exact hα11
      | ⟨1, _⟩, ⟨2, _⟩ => exact hmu0
      | ⟨1, _⟩, ⟨3, _⟩ => exact hα13
      | ⟨2, _⟩, ⟨0, _⟩ => exact hα20
      | ⟨2, _⟩, ⟨1, _⟩ => exact hα21
      | ⟨2, _⟩, ⟨2, _⟩ => exact hα22
      | ⟨2, _⟩, ⟨3, _⟩ => exact hα23
      | ⟨3, _⟩, ⟨0, _⟩ => exact hα30
      | ⟨3, _⟩, ⟨1, _⟩ => exact hα31
      | ⟨3, _⟩, ⟨2, _⟩ => exact hα32
      | ⟨3, _⟩, ⟨3, _⟩ => exact hα33
    have hdet_Ml := hdet_one_add (-M) hM_Ml
    have h1_sub : 1 + (-M) = 1 - M := (sub_eq_add_neg 1 M).symm
    rw [h1_sub, h1M_det0, zero_sub] at hdet_Ml
    exact hnot_Ml_1 (by simpa using hMl_neg hdet_Ml)
  · -- Case 2: `lam - 1 ∈ I_ℓ`, so `mu ∈ I_ℓ` and every entry of `M - 1` lies in `𝔪_ℓ`, contradicting `M.det = 0`.
    have hmu0 : IsPMult ℓ mu := by
      have h2l1m : IsPMult ℓ (2 * (lam - 1) * mu) :=
        (hlam1.mul_left hℓ (isPIntegral_intCast hℓ 2)).mul_right hℓ (hα_int 1 2)
      have heq : mu = (2 * lam * mu - mu) - 2 * (lam - 1) * mu := by ring
      rw [heq]; exact hmu_eq.sub hℓ h2l1m
    have hα30 : IsPMult ℓ (α 3 0) := by
      have heq : α 3 0 = (α 1 2 + α 3 0) - mu := by dsimp [mu]; ring
      rw [heq]; exact hα12_add.sub hℓ hmu0
    have hα11_1 : IsPMult ℓ (α 1 1 - 1) := by
      have heq : α 1 1 - 1 = (α 1 1 - α 0 0) + (lam - 1) := by dsimp [lam]; ring
      rw [heq]; exact hα11_sub.add hℓ hlam1
    have hα22_1 : IsPMult ℓ (α 2 2 - 1) := by
      have heq : α 2 2 - 1 = (α 2 2 - α 0 0) + (lam - 1) := by dsimp [lam]; ring
      rw [heq]; exact hα22_sub.add hℓ hlam1
    have hα33_1 : IsPMult ℓ (α 3 3 - 1) := by
      have heq : α 3 3 - 1 = (α 3 3 - α 0 0) + (lam - 1) := by dsimp [lam]; ring
      rw [heq]; exact hα33_sub.add hℓ hlam1
    have hM1_Ml : ∀ i j, InMl ((M - 1) i j) := by
      intro i j
      by_cases hij : i = j
      · subst hij
        rw [Matrix.sub_apply, Matrix.one_apply_eq]
        have hc0 : bQ.repr (M i i - 1) 0 = α i i - 1 := by
          rw [map_sub, Finsupp.coe_sub, Pi.sub_apply, ← hbQ0]; simp [α]
        have hc1 : bQ.repr (M i i - 1) 1 = β i i := by
          rw [map_sub, Finsupp.coe_sub, Pi.sub_apply, ← hbQ0]; simp [β]
        refine ⟨?_, hc1 ▸ hβ_mult i i⟩
        rw [hc0]
        match i with
        | ⟨0, _⟩ => exact hlam1
        | ⟨1, _⟩ => exact hα11_1
        | ⟨2, _⟩ => exact hα22_1
        | ⟨3, _⟩ => exact hα33_1
      · rw [Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero]
        refine ⟨?_, hβ_mult i j⟩
        change IsPMult ℓ (α i j)
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hij
        | ⟨0, _⟩, ⟨1, _⟩ => exact hα01
        | ⟨0, _⟩, ⟨2, _⟩ => exact hα02
        | ⟨0, _⟩, ⟨3, _⟩ => exact hα03
        | ⟨1, _⟩, ⟨0, _⟩ => exact hα10
        | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hij
        | ⟨1, _⟩, ⟨2, _⟩ => exact hmu0
        | ⟨1, _⟩, ⟨3, _⟩ => exact hα13
        | ⟨2, _⟩, ⟨0, _⟩ => exact hα20
        | ⟨2, _⟩, ⟨1, _⟩ => exact hα21
        | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl hij
        | ⟨2, _⟩, ⟨3, _⟩ => exact hα23
        | ⟨3, _⟩, ⟨0, _⟩ => exact hα30
        | ⟨3, _⟩, ⟨1, _⟩ => exact hα31
        | ⟨3, _⟩, ⟨2, _⟩ => exact hα32
        | ⟨3, _⟩, ⟨3, _⟩ => exact absurd rfl hij
    have hdet_Ml := hdet_one_add (M - 1) hM1_Ml
    have h1_add : 1 + (M - 1) = M := by ext i j; simp
    rw [h1_add, hM_det0, zero_sub] at hdet_Ml
    exact hnot_Ml_1 (by simpa using hMl_neg hdet_Ml)

/-- Corollary of `saller_lemma_6_9_not_locally_split`: for every conductor `f ≥ 2`, Saller's
lattice `R_f⁴ = (ℤ + f 𝓞_F)⁴` with `E = e₁₂ + e₃₄ + ω e₁₃` is **not** locally split
(`¬ IsLocallySplitLattice L`). -/
theorem saller_lemma_6_9_not_locally_split_of_two_le
    {F : Type*} [Field F] [NumberField F]
    (hdeg : Module.finrank ℚ F = 2)
    (σ₁ σ₂ : F →+* ℝ) (hne : σ₁ ≠ σ₂) (hconj : ∀ x : F, σ₂ x = σ₁ (qConj x))
    (ω : NumberField.RingOfIntegers F)
    (hbasis : ∀ z : NumberField.RingOfIntegers F,
      ∃ m n : ℤ, z = (m : NumberField.RingOfIntegers F) + n * ω)
    (f : ℕ) (hf2 : 2 ≤ f) :
    ¬ IsLocallySplitLattice
        (lemma69Lattice hdeg σ₁ σ₂ hne hconj ω hbasis f (by omega)) := by
  obtain ⟨ℓ, hℓ, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : f ≠ 1)
  intro hall
  exact saller_lemma_6_9_not_locally_split hdeg σ₁ σ₂ hne hconj ω hbasis f (by omega) hℓ hdvd
    (hall ℓ hℓ)

/-- Every quadratic number field `F` admits an integral generator `ω ∈ 𝓞_F` such that `{1, ω}`
spans `𝓞_F` over `ℤ`, certifying that the `(1, ω)` hypothesis of `lemma69Lattice` holds
unconditionally for every real quadratic field `F`. -/
theorem exists_integral_generator_of_finrank_two
    {F : Type*} [Field F] [NumberField F] (hdeg : Module.finrank ℚ F = 2) :
    ∃ ω : NumberField.RingOfIntegers F,
      ∀ z : NumberField.RingOfIntegers F,
        ∃ m n : ℤ, z = (m : NumberField.RingOfIntegers F) + n * ω := by
  obtain ⟨b, hb0⟩ := exists_one_omega_basis hdeg
  refine ⟨b 1, fun z => ⟨b.repr z 0, b.repr z 1, ?_⟩⟩
  conv_lhs => rw [← b.sum_repr z]
  simp [Fin.sum_univ_two, hb0, zsmul_eq_mul]

end TruthMines.RMQuarticDivisibility
