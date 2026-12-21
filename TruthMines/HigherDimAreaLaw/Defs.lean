-- SPDX-License-Identifier: MIT
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Higher-Dimensional Gapped Local Lattice Systems and Ground-State Entanglement Entropy

Foundational definitions for finite-volume local spin Hamiltonians on boxes `Λ ⊂ ℤ^d`,
uniformly gapped unique ground states, reduced density matrices, and von Neumann entanglement
entropy:

- `Site d := Fin d → ℤ`, sup-distance `distInf`, graph distance `distL1`, subset diameter
  `setDiam`, nonempty rectangular lattice boxes `IsGridBox Λ`, and crossing nearest-neighbor
  boundary `edgeBoundary Λ A`.
- Finite spin configuration spaces `Config Λ q := Λ → Fin q`, `l2NormSq`, `innerProduct`,
  operator-norm bound `IsOpNormBounded M J`, cylindrical local operator lift `liftLocal`,
  `totalHamiltonian Λ h`, and `IsGappedLocalSystem r₀ J Δ Λ h Ω E₀`.
- Partial-trace reduced density matrix `reducedDensity hA Ω`, reshape factorization
  `reducedDensity_eq_mul_conjTranspose`, Hermiticity `reducedDensity_isHermitian`, and von Neumann
  entanglement entropy `groundEntanglementEntropy hA Ω`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.HigherDimAreaLaw

/-- A lattice site in `ℤ^d`. -/
abbrev Site (d : ℕ) : Type := Fin d → ℤ

/-- `ℓ_∞` distance between two sites in `ℤ^d`. -/
def distInf {d : ℕ} (x y : Site d) : ℕ :=
  Finset.univ.sup fun a : Fin d => (x a - y a).natAbs

/-- `ℓ_1` (nearest-neighbor graph) distance between two sites in `ℤ^d`. -/
def distL1 {d : ℕ} (x y : Site d) : ℕ :=
  ∑ a : Fin d, (x a - y a).natAbs

/-- `ℓ_∞` diameter of a finite subset `S ⊆ ℤ^d` (`0` when `S` has at most one element). -/
def setDiam {d : ℕ} (S : Finset (Site d)) : ℕ :=
  (S ×ˢ S).sup fun p => distInf p.1 p.2

/-- A finite subset `Λ ⊆ ℤ^d` is a nonempty rectangular grid box `∏_{a=1}^d [lo_a, hi_a] ∩ ℤ^d`. -/
def IsGridBox {d : ℕ} (Λ : Finset (Site d)) : Prop :=
  ∃ lo hi : Fin d → ℤ, (∀ a : Fin d, lo a ≤ hi a) ∧
    ∀ x : Site d, x ∈ Λ ↔ ∀ a : Fin d, lo a ≤ x a ∧ x a ≤ hi a

/-- Nearest-neighbor lattice edges of `Λ` crossing from `A` to `Λ \ A`. When `A ⊆ Λ`, each
undirected crossing lattice bond `{x, y} ⊆ Λ` (`‖x - y‖₁ = 1`) appears as a unique ordered pair
`(x, y) ∈ A × (Λ \ A)`. -/
def edgeBoundary {d : ℕ} (Λ A : Finset (Site d)) : Finset (Site d × Site d) :=
  (A ×ˢ (Λ \ A)).filter fun p => distL1 p.1 p.2 = 1

/-- Computational basis configurations on a finite region `S ⊆ ℤ^d` with site dimension `q`. -/
abbrev Config {d : ℕ} (S : Finset (Site d)) (q : ℕ) : Type :=
  S → Fin q

/-- Restrict a configuration on `Λ` to a subregion `S ⊆ Λ`. -/
def restrictConfig {d q : ℕ} {Λ S : Finset (Site d)} (hS : S ⊆ Λ)
    (c : Config Λ q) : Config S q :=
  fun x => c ⟨x.1, hS x.2⟩

/-- Merge configurations on `A` and `Λ \ A` into a configuration on `Λ`. -/
def mergeConfig {d q : ℕ} {Λ A : Finset (Site d)}
    (a : Config A q) (b : Config (Λ \ A) q) : Config Λ q :=
  fun x =>
    if hx : x.1 ∈ A then
      a ⟨x.1, hx⟩
    else
      b ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩

/-- Canonical equivalence `(Config A q × Config (Λ \ A) q) ≃ Config Λ q` for `A ⊆ Λ`. -/
def splitConfigEquiv {d q : ℕ} {Λ A : Finset (Site d)} (hA : A ⊆ Λ) :
    (Config A q × Config (Λ \ A) q) ≃ Config Λ q where
  toFun p := mergeConfig p.1 p.2
  invFun c := (restrictConfig hA c, restrictConfig Finset.sdiff_subset c)
  left_inv p := by
    rcases p with ⟨a, b⟩
    ext x
    · simp [restrictConfig, mergeConfig, x.2]
    · have hxnot : x.1 ∉ A := (Finset.mem_sdiff.mp x.2).2
      simp [restrictConfig, mergeConfig, hxnot]
  right_inv c := by
    ext x
    by_cases hx : x.1 ∈ A
    · simp [mergeConfig, restrictConfig, hx]
    · simp [mergeConfig, restrictConfig, hx]

/-- Squared `ℓ_2` norm `∑ c, |v c|²` of a state vector on `ι`. -/
def l2NormSq {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ :=
  ∑ c : ι, Complex.normSq (v c)

/-- Standard complex inner product `⟨u, v⟩ = ∑ c, conj(u c) * v c` (linear in the second slot). -/
def innerProduct {ι : Type*} [Fintype ι] (u v : ι → ℂ) : ℂ :=
  ∑ c : ι, star (u c) * v c

/-- Operator-norm bound `‖M‖_{2 → 2} ≤ J` expressed cleanly without square roots via
`0 ≤ J ∧ ∀ v, ‖M v‖₂² ≤ J² ‖v‖₂²`. -/
def IsOpNormBounded {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (J : ℝ) : Prop :=
  0 ≤ J ∧ ∀ v : ι → ℂ, l2NormSq (M.mulVec v) ≤ J ^ 2 * l2NormSq v

/-- Cylindrical lift `m_S ⊗ I_{Λ \ S}` of a local operator `m` on `S ⊆ Λ` to the full lattice `Λ`. -/
def liftLocal {d q : ℕ} {Λ S : Finset (Site d)} (hS : S ⊆ Λ)
    (m : Matrix (Config S q) (Config S q) ℂ) : Matrix (Config Λ q) (Config Λ q) ℂ :=
  Matrix.of fun c₁ c₂ =>
    if restrictConfig (Finset.sdiff_subset : Λ \ S ⊆ Λ) c₁ =
        restrictConfig (Finset.sdiff_subset : Λ \ S ⊆ Λ) c₂ then
      m (restrictConfig hS c₁) (restrictConfig hS c₂)
    else
      0

/-- Total finite-volume Hamiltonian `H_Λ = ∑_{S ⊆ Λ} (h_S ⊗ I_{Λ \ S})` on `Λ`. -/
def totalHamiltonian {d q : ℕ} (Λ : Finset (Site d))
    (h : (S : Finset (Site d)) → Matrix (Config S q) (Config S q) ℂ) :
    Matrix (Config Λ q) (Config Λ q) ℂ :=
  ∑ S ∈ Λ.powerset.attach, liftLocal (Finset.mem_powerset.mp S.2) (h S.1)

/-- `IsGappedLocalSystem r₀ J Δ Λ h Ω E₀` states that:
1. For every `S ⊆ Λ`, `h S` is Hermitian, vanishes whenever `setDiam S > r₀`, and has operator
   norm at most `J`.
2. `Ω` is a normalized eigenstate (`‖Ω‖₂² = 1`) of `H = totalHamiltonian Λ h` with eigenvalue `E₀`.
3. Every vector `ψ` orthogonal to `Ω` (`⟨Ω, ψ⟩ = 0`) satisfies `Re ⟨ψ, H ψ⟩ ≥ (E₀ + Δ) ‖ψ‖₂²`.
   When `Δ > 0`, this implies simultaneously that `E₀` is the minimum eigenvalue of `H`, its
   ground-state space is one-dimensional (spanned by `Ω`), and the spectral gap above `E₀` is at
   least `Δ`. -/
structure IsGappedLocalSystem {d q : ℕ} (r₀ : ℕ) (J Δ : ℝ)
    (Λ : Finset (Site d))
    (h : (S : Finset (Site d)) → Matrix (Config S q) (Config S q) ℂ)
    (Ω : Config Λ q → ℂ) (E₀ : ℝ) : Prop where
  local_hermitian : ∀ S : Finset (Site d), S ⊆ Λ → (h S).IsHermitian
  local_range : ∀ S : Finset (Site d), S ⊆ Λ → r₀ < setDiam S → h S = 0
  local_norm : ∀ S : Finset (Site d), S ⊆ Λ → IsOpNormBounded (h S) J
  ground_norm : l2NormSq Ω = 1
  ground_eigen : (totalHamiltonian Λ h).mulVec Ω = (E₀ : ℂ) • Ω
  spectral_gap : ∀ ψ : Config Λ q → ℂ,
    innerProduct Ω ψ = 0 →
      (E₀ + Δ) * l2NormSq ψ ≤ (innerProduct ψ ((totalHamiltonian Λ h).mulVec ψ)).re

/-- Reshape a state vector `Ω` on `Λ` across the bipartition `(A, Λ \ A)` into a
`Config A q × Config (Λ \ A) q` matrix `M_{a, b} = Ω(mergeConfig a b)`. -/
def reshapeState {d q : ℕ} {Λ A : Finset (Site d)} (_hA : A ⊆ Λ)
    (Ω : Config Λ q → ℂ) : Matrix (Config A q) (Config (Λ \ A) q) ℂ :=
  Matrix.of fun a b => Ω (mergeConfig a b)

/-- Reduced density matrix `ρ_A = Tr_{Λ \ A}(|Ω⟩⟨Ω|)` on subregion `A ⊆ Λ`:
`(ρ_A)_{a₁, a₂} = ∑_{b : Config (Λ \ A) q} Ω(mergeConfig a₁ b) · conj(Ω(mergeConfig a₂ b))`. -/
def reducedDensity {d q : ℕ} {Λ A : Finset (Site d)} (_hA : A ⊆ Λ)
    (Ω : Config Λ q → ℂ) : Matrix (Config A q) (Config A q) ℂ :=
  Matrix.of fun a₁ a₂ =>
    ∑ b : Config (Λ \ A) q, Ω (mergeConfig a₁ b) * star (Ω (mergeConfig a₂ b))

theorem reducedDensity_eq_mul_conjTranspose {d q : ℕ} {Λ A : Finset (Site d)}
    (hA : A ⊆ Λ) (Ω : Config Λ q → ℂ) :
    reducedDensity hA Ω = reshapeState hA Ω * (reshapeState hA Ω)ᴴ := by
  ext a₁ a₂
  simp [reducedDensity, reshapeState, Matrix.mul_apply, Matrix.conjTranspose_apply]

theorem reducedDensity_isHermitian {d q : ℕ} {Λ A : Finset (Site d)}
    (hA : A ⊆ Λ) (Ω : Config Λ q → ℂ) :
    (reducedDensity hA Ω).IsHermitian := by
  rw [reducedDensity_eq_mul_conjTranspose]
  exact Matrix.isHermitian_mul_conjTranspose_self (reshapeState hA Ω)

/-- Von Neumann entanglement entropy `S(ρ_A) = - ∑_i λ_i(ρ_A) log λ_i(ρ_A)` (in nats, with
`0 log 0 = 0` via `Real.negMulLog`) of a state `Ω` on `A ⊆ Λ`. -/
noncomputable def groundEntanglementEntropy {d q : ℕ} {Λ A : Finset (Site d)}
    (hA : A ⊆ Λ) (Ω : Config Λ q → ℂ) : ℝ :=
  ∑ i : Config A q, Real.negMulLog ((reducedDensity_isHermitian hA Ω).eigenvalues i)

/-- Every eigenvalue of a Hermitian matrix of the form `P = M * Mᴴ` is nonnegative. -/
theorem eigenvalues_nonneg_of_eq_mul_conjTranspose {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] {P : Matrix α α ℂ} (hH : P.IsHermitian)
    (M : Matrix α β ℂ) (hP : P = M * Mᴴ) (i : α) :
    0 ≤ hH.eigenvalues i := by
  let lam : α → ℝ := hH.eigenvalues
  let U : Matrix α α ℂ := (hH.eigenvectorUnitary : Matrix α α ℂ)
  have hU_mem : U ∈ Matrix.unitaryGroup α ℂ := hH.eigenvectorUnitary.2
  have hU_inv : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU_mem)
  have hspec : P = U * Matrix.diagonal (fun k => (lam k : ℂ)) * Uᴴ := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [U, lam, Matrix.star_eq_conjTranspose, Function.comp_def] using hs
  have hdiag : (Uᴴ * M) * (Uᴴ * M)ᴴ = Matrix.diagonal (fun k => (lam k : ℂ)) := by
    calc (Uᴴ * M) * (Uᴴ * M)ᴴ
        = Uᴴ * (M * Mᴴ) * U := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Uᴴ * P * U := by rw [← hP]
      _ = Uᴴ * (U * Matrix.diagonal (fun k => (lam k : ℂ)) * Uᴴ) * U := by rw [hspec]
      _ = (Uᴴ * U) * Matrix.diagonal (fun k => (lam k : ℂ)) * (Uᴴ * U) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun k => (lam k : ℂ)) := by rw [hU_inv, Matrix.one_mul, Matrix.mul_one]
  have hii : Complex.re (((Uᴴ * M) * (Uᴴ * M)ᴴ) i i) = lam i := by
    rw [hdiag, Matrix.diagonal_apply_eq, Complex.ofReal_re]
  have hsos : Complex.re (((Uᴴ * M) * (Uᴴ * M)ᴴ) i i) =
      ∑ b : β, Complex.normSq ((Uᴴ * M) i b) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    set z : ℂ := ∑ j : α, (Uᴴ) i j * M j b
    change (z * star z).re = Complex.normSq z
    simp [Complex.mul_re, Complex.normSq_apply]
  change 0 ≤ lam i
  rw [← hii, hsos]
  exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem reducedDensity_eigenvalues_nonneg {d q : ℕ} {Λ A : Finset (Site d)}
    (hA : A ⊆ Λ) (Ω : Config Λ q → ℂ) (i : Config A q) :
    0 ≤ (reducedDensity_isHermitian hA Ω).eigenvalues i :=
  eigenvalues_nonneg_of_eq_mul_conjTranspose (reducedDensity_isHermitian hA Ω)
    (reshapeState hA Ω) (reducedDensity_eq_mul_conjTranspose hA Ω) i

theorem reducedDensity_eigenvalues_sum {d q : ℕ} {Λ A : Finset (Site d)}
    (hA : A ⊆ Λ) (Ω : Config Λ q → ℂ) :
    ∑ i : Config A q, (reducedDensity_isHermitian hA Ω).eigenvalues i = l2NormSq Ω := by
  let hH := reducedDensity_isHermitian hA Ω
  let lam : Config A q → ℝ := hH.eigenvalues
  let U : Matrix (Config A q) (Config A q) ℂ :=
    (hH.eigenvectorUnitary : Matrix (Config A q) (Config A q) ℂ)
  have hU_mem : U ∈ Matrix.unitaryGroup (Config A q) ℂ := hH.eigenvectorUnitary.2
  have hU_inv : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU_mem)
  have hspec : reducedDensity hA Ω = U * Matrix.diagonal (fun k => (lam k : ℂ)) * Uᴴ := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [U, lam, Matrix.star_eq_conjTranspose, Function.comp_def] using hs
  have htr_spec : (reducedDensity hA Ω).trace.re = ∑ i : Config A q, lam i := by
    have htr : (reducedDensity hA Ω).trace = (Matrix.diagonal (fun k => (lam k : ℂ))).trace := by
      rw [hspec, Matrix.trace_mul_comm (U * Matrix.diagonal (fun k => (lam k : ℂ))) Uᴴ,
        ← Matrix.mul_assoc, hU_inv, Matrix.one_mul]
    rw [htr, Matrix.trace_diagonal, Complex.re_sum]
    simp
  have htr_norm : (reducedDensity hA Ω).trace.re = l2NormSq Ω := by
    simp only [Matrix.trace, Matrix.diag, reducedDensity, Matrix.of_apply, Complex.re_sum]
    have hinner : ∀ a : Config A q,
        (∑ b : Config (Λ \ A) q,
          (Ω (mergeConfig a b) * star (Ω (mergeConfig a b))).re) =
        ∑ b : Config (Λ \ A) q, Complex.normSq (Ω (mergeConfig a b)) := by
      intro a
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [Complex.mul_re, Complex.normSq_apply]
    simp_rw [hinner]
    rw [← Fintype.sum_prod_type (fun p : Config A q × Config (Λ \ A) q =>
      Complex.normSq (Ω (mergeConfig p.1 p.2)))]
    exact Fintype.sum_equiv (splitConfigEquiv hA)
      (fun p => Complex.normSq (Ω (mergeConfig p.1 p.2)))
      (fun c => Complex.normSq (Ω c)) (fun _ => rfl)
  change ∑ i : Config A q, lam i = l2NormSq Ω
  rw [← htr_spec, htr_norm]

theorem groundEntanglementEntropy_nonneg {d q : ℕ} {Λ A : Finset (Site d)}
    (hA : A ⊆ Λ) {Ω : Config Λ q → ℂ} (hΩ : l2NormSq Ω = 1) :
    0 ≤ groundEntanglementEntropy hA Ω := by
  refine Finset.sum_nonneg fun i _ => ?_
  have hnn := reducedDensity_eigenvalues_nonneg hA Ω i
  have hsum := reducedDensity_eigenvalues_sum hA Ω
  have hle1 : (reducedDensity_isHermitian hA Ω).eigenvalues i ≤ 1 := by
    rw [← hΩ, ← hsum]
    exact Finset.single_le_sum (fun j _ => reducedDensity_eigenvalues_nonneg hA Ω j)
      (Finset.mem_univ i)
  exact Real.negMulLog_nonneg hnn hle1

theorem groundEntanglementEntropy_empty {d q : ℕ} {Λ : Finset (Site d)}
    {Ω : Config Λ q → ℂ} (hΩ : l2NormSq Ω = 1) :
    groundEntanglementEntropy (Finset.empty_subset Λ) Ω = 0 := by
  have hsum := reducedDensity_eigenvalues_sum (Finset.empty_subset Λ) Ω
  rw [Fintype.sum_unique, hΩ] at hsum
  unfold groundEntanglementEntropy
  rw [Fintype.sum_unique, hsum, Real.negMulLog_one]

/-- Schmidt spectrum entropy invariance: for any rectangular complex matrix `M : Matrix α β ℂ`,
`P = M * Mᴴ` and `Q = Mᵀ * (Mᵀ)ᴴ` have identical `Real.negMulLog` eigenvalue sums. -/
theorem negMulLog_eigenvalues_sum_eq_of_mul_conjTranspose
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {P : Matrix α α ℂ} {Q : Matrix β β ℂ}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (M : Matrix α β ℂ) (hPM : P = M * Mᴴ) (hQM : Q = Mᵀ * (Mᵀ)ᴴ) :
    (∑ i : α, Real.negMulLog (hP.eigenvalues i)) =
      ∑ j : β, Real.negMulLog (hQ.eigenvalues j) := by
  let μ : α → ℝ := hP.eigenvalues
  let ν : β → ℝ := hQ.eigenvalues
  let U : Matrix α α ℂ := (hP.eigenvectorUnitary : Matrix α α ℂ)
  let V : Matrix β β ℂ := (hQ.eigenvectorUnitary : Matrix β β ℂ)
  have hU_left : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hP.eigenvectorUnitary.2)
  have hU_right : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hP.eigenvectorUnitary.2)
  have hV_left : Vᴴ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hQ.eigenvectorUnitary.2)
  have hV_right : V * Vᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hQ.eigenvectorUnitary.2)
  have hP_spec : Uᴴ * P * U = Matrix.diagonal (fun i => (μ i : ℂ)) := by
    have hs := hP.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    have hs' : P = U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ := by
      simpa [U, μ, Matrix.star_eq_conjTranspose, Function.comp_def] using hs
    calc Uᴴ * P * U
        = (Uᴴ * U) * Matrix.diagonal (fun i => (μ i : ℂ)) * (Uᴴ * U) := by
          rw [hs']; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (μ i : ℂ)) := by rw [hU_left, Matrix.one_mul, Matrix.mul_one]
  have hQ_spec : Vᴴ * Q * V = Matrix.diagonal (fun j => (ν j : ℂ)) := by
    have hs := hQ.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    have hs' : Q = V * Matrix.diagonal (fun j => (ν j : ℂ)) * Vᴴ := by
      simpa [V, ν, Matrix.star_eq_conjTranspose, Function.comp_def] using hs
    calc Vᴴ * Q * V
        = (Vᴴ * V) * Matrix.diagonal (fun j => (ν j : ℂ)) * (Vᴴ * V) := by
          rw [hs']; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j => (ν j : ℂ)) := by rw [hV_left, Matrix.one_mul, Matrix.mul_one]
  let Vc : Matrix β β ℂ := V.map star
  have hVc_conj : Vcᴴ = Vᵀ := by
    ext j₁ j₂; simp [Vc, Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have hVc_right : Vc * Vcᴴ = 1 := by
    rw [hVc_conj]
    ext b₁ b₂
    have h1 := congrArg star (congrFun (congrFun hV_right b₁) b₂)
    simpa [Vc, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      Matrix.one_apply] using h1
  have hVc_left : Vcᴴ * Vc = 1 := by
    rw [hVc_conj]
    ext b₁ b₂
    have h1 := congrArg star (congrFun (congrFun hV_left b₁) b₂)
    simpa [Vc, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      Matrix.one_apply] using h1
  have hQT : Qᵀ = Mᴴ * M := by
    rw [hQM]
    ext b₁ b₂
    simp [Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
  have hQ_specT : Vcᴴ * (Mᴴ * M) * Vc = Matrix.diagonal (fun j => (ν j : ℂ)) := by
    have hT := congrArg Matrix.transpose hQ_spec
    have hlhs : (Vᴴ * Q * V)ᵀ = Vcᴴ * (Mᴴ * M) * Vc := by
      have hVhT : (Vᴴ)ᵀ = Vc := by
        ext j₁ j₂; simp [Vc, Matrix.transpose_apply, Matrix.conjTranspose_apply]
      calc (Vᴴ * Q * V)ᵀ
          = Vᵀ * (Qᵀ * (Vᴴ)ᵀ) := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Vcᴴ * (Mᴴ * M) * Vc := by
          rw [← hVc_conj, hQT, hVhT]
          simp only [Matrix.mul_assoc]
    rw [hlhs, Matrix.diagonal_transpose] at hT
    exact hT
  let W : Matrix α β ℂ := Uᴴ * M * Vc
  have hWW_left : W * Wᴴ = Matrix.diagonal (fun i => (μ i : ℂ)) := by
    calc W * Wᴴ
        = Uᴴ * M * (Vc * Vcᴴ) * Mᴴ * U := by
          simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = Uᴴ * P * U := by rw [hVc_right, Matrix.mul_one, hPM]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (μ i : ℂ)) := hP_spec
  have hWW_right : Wᴴ * W = Matrix.diagonal (fun j => (ν j : ℂ)) := by
    calc Wᴴ * W
        = Vcᴴ * Mᴴ * (U * Uᴴ) * M * Vc := by
          simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = Vcᴴ * (Mᴴ * M) * Vc := by rw [hU_right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j => (ν j : ℂ)) := hQ_specT
  have hintertwine : Matrix.diagonal (fun i => (μ i : ℂ)) * W =
      W * Matrix.diagonal (fun j => (ν j : ℂ)) := by
    calc Matrix.diagonal (fun i => (μ i : ℂ)) * W
        = (Uᴴ * P * U) * (Uᴴ * M * Vc) := by rw [← hP_spec]
      _ = Uᴴ * (M * Mᴴ) * (U * Uᴴ) * M * Vc := by rw [hPM]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * M * (Vc * Vcᴴ) * (Mᴴ * M) * Vc := by
          rw [hU_right, hVc_right]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = W * (Vcᴴ * (Mᴴ * M) * Vc) := by simp only [W, Matrix.mul_assoc]
      _ = W * Matrix.diagonal (fun j => (ν j : ℂ)) := by rw [hQ_specT]
  have hrow : ∀ i : α, ∑ j : β, Complex.normSq (W i j) = μ i := by
    intro i
    have hii := congrArg Complex.re (congrFun (congrFun hWW_left i) i)
    rw [Matrix.diagonal_apply_eq, Complex.ofReal_re] at hii
    rw [← hii]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Complex.mul_re, Complex.normSq_apply]
  have hcol : ∀ j : β, ∑ i : α, Complex.normSq (W i j) = ν j := by
    intro j
    have hjj := congrArg Complex.re (congrFun (congrFun hWW_right j) j)
    rw [Matrix.diagonal_apply_eq, Complex.ofReal_re] at hjj
    rw [← hjj]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.mul_re, Complex.normSq_apply]
  have hcell : ∀ (i : α) (j : β),
      Complex.normSq (W i j) * (-Real.log (μ i)) =
        Complex.normSq (W i j) * (-Real.log (ν j)) := by
    intro i j
    by_cases hWij : W i j = 0
    · simp [hWij]
    · have hij := congrFun (congrFun hintertwine i) j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
      have hsub : ((μ i : ℂ) - (ν j : ℂ)) * W i j = 0 := by
        linear_combination hij
      rcases mul_eq_zero.mp hsub with hμν | h0
      · have hre : μ i = ν j := by
          have := congrArg Complex.re hμν
          simpa using eq_of_sub_eq_zero this
        rw [hre]
      · exact absurd h0 hWij
  have hL : (∑ i : α, Real.negMulLog (μ i)) =
      ∑ i : α, ∑ j : β, Complex.normSq (W i j) * (-Real.log (μ i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, hrow i, Real.negMulLog]
    ring
  have hR : (∑ j : β, Real.negMulLog (ν j)) =
      ∑ j : β, ∑ i : α, Complex.normSq (W i j) * (-Real.log (ν j)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hcol j, Real.negMulLog]
    ring
  change (∑ i : α, Real.negMulLog (μ i)) = ∑ j : β, Real.negMulLog (ν j)
  rw [hL, hR, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hcell i j

/-- Pure-state Schmidt complementation: `S(ρ_{Λ \ A}) = S(ρ_A)` for every state vector `Ω` on `Λ`
and every subregion `A ⊆ Λ`. -/
theorem groundEntanglementEntropy_sdiff {d q : ℕ} {Λ A : Finset (Site d)}
    (hA : A ⊆ Λ) (Ω : Config Λ q → ℂ) :
    groundEntanglementEntropy (Finset.sdiff_subset : Λ \ A ⊆ Λ) Ω =
      groundEntanglementEntropy hA Ω := by
  let M := reshapeState hA Ω
  have hQ_eq : reducedDensity (Finset.sdiff_subset : Λ \ A ⊆ Λ) Ω = Mᵀ * (Mᵀ)ᴴ := by
    let e : Config (Λ \ (Λ \ A)) q ≃ Config A q :=
      { toFun := fun a x => a ⟨x.1, by simp [x.2, hA x.2]⟩
        invFun := fun a x => a ⟨x.1, by
          have hx := Finset.mem_sdiff.mp x.2
          by_contra hnot
          exact hx.2 (Finset.mem_sdiff.mpr ⟨hx.1, hnot⟩)⟩
        left_inv := fun a => by ext x; rfl
        right_inv := fun a => by ext x; rfl }
    ext b₁ b₂
    simp only [reducedDensity, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.conjTranspose_apply, M, reshapeState]
    refine Fintype.sum_equiv e _ _ fun a' => ?_
    have hm1 : mergeConfig b₁ a' = mergeConfig (e a') b₁ := by
      ext x
      by_cases hx : x.1 ∈ A
      · have hnot : x.1 ∉ Λ \ A := fun h => (Finset.mem_sdiff.mp h).2 hx
        simp [mergeConfig, hx, hnot, e]
      · have hmem : x.1 ∈ Λ \ A := Finset.mem_sdiff.mpr ⟨x.2, hx⟩
        simp [mergeConfig, hx, hmem]
    have hm2 : mergeConfig b₂ a' = mergeConfig (e a') b₂ := by
      ext x
      by_cases hx : x.1 ∈ A
      · have hnot : x.1 ∉ Λ \ A := fun h => (Finset.mem_sdiff.mp h).2 hx
        simp [mergeConfig, hx, hnot, e]
      · have hmem : x.1 ∈ Λ \ A := Finset.mem_sdiff.mpr ⟨x.2, hx⟩
        simp [mergeConfig, hx, hmem]
    rw [hm1, hm2]
  exact (negMulLog_eigenvalues_sum_eq_of_mul_conjTranspose
    (reducedDensity_isHermitian hA Ω)
    (reducedDensity_isHermitian (Finset.sdiff_subset : Λ \ A ⊆ Λ) Ω)
    M (reducedDensity_eq_mul_conjTranspose hA Ω) hQ_eq).symm

/-- The von Neumann entropy of the full normalized pure state `Ω` on `Λ` vanishes (`S(ρ_Λ) = 0`). -/
theorem groundEntanglementEntropy_self {d q : ℕ} {Λ : Finset (Site d)}
    {Ω : Config Λ q → ℂ} (hΩ : l2NormSq Ω = 1) :
    groundEntanglementEntropy (Finset.Subset.refl Λ) Ω = 0 := by
  rw [← groundEntanglementEntropy_sdiff (Finset.Subset.refl Λ) Ω]
  have h0 := groundEntanglementEntropy_empty (Λ := Λ) hΩ
  convert h0 using 2
  exact Finset.sdiff_self Λ

private theorem gridBox_path_crosses_boundary {d : ℕ} {Λ A : Finset (Site d)}
    (hΛ : IsGridBox Λ) (hA : A ⊆ Λ) {y : Site d} (hy : y ∈ Λ \ A) :
    ∀ (n : ℕ) (x : Site d), distL1 x y = n → x ∈ A → (edgeBoundary Λ A).Nonempty
  | 0, x, hn, hx => by
      have hxy : x = y := by
        funext a
        have hsum : ∑ b : Fin d, (x b - y b).natAbs = 0 := hn
        have ha : (x a - y a).natAbs = 0 :=
          Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ a)).trans hsum.le)
        omega
      subst hxy
      exact absurd hx (Finset.mem_sdiff.mp hy).2
  | n + 1, x, hn, hx => by
      rcases hΛ with ⟨lo, hi, hlo, hmem⟩
      have hne : ∃ a₀ : Fin d, x a₀ ≠ y a₀ := by
        by_contra hall
        have h0 : distL1 x y = 0 := by
          unfold distL1
          refine Finset.sum_eq_zero fun a _ => ?_
          have : x a = y a := by by_contra h; exact hall ⟨a, h⟩
          omega
        omega
      rcases hne with ⟨a₀, ha₀⟩
      let step : ℤ := if x a₀ < y a₀ then x a₀ + 1 else x a₀ - 1
      let x' : Site d := Function.update x a₀ step
      have hxΛ := (hmem x).mp (hA hx)
      have hyΛ := (hmem y).mp (Finset.mem_sdiff.mp hy).1
      have hx'Λ : x' ∈ Λ := by
        rw [hmem]
        intro a
        by_cases ha : a = a₀
        · subst ha
          simp only [x', step, Function.update_self]
          have := hxΛ a; have := hyΛ a
          split_ifs <;> omega
        · simp only [x', Function.update_of_ne ha]
          exact hxΛ a
      have hdist_xx' : distL1 x x' = 1 := by
        unfold distL1
        rw [Finset.sum_eq_single a₀]
        · simp only [x', step, Function.update_self]
          split_ifs <;> omega
        · intro a _ ha
          simp [x', Function.update_of_ne ha]
        · intro h; exact absurd (Finset.mem_univ a₀) h
      have hdist_x'y : distL1 x' y = n := by
        have h1 : distL1 x' y + 1 = distL1 x y := by
          unfold distL1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀),
            ← Finset.add_sum_erase _ (fun a => (x a - y a).natAbs) (Finset.mem_univ a₀)]
          have htail : ∑ a ∈ Finset.univ.erase a₀, (x' a - y a).natAbs =
              ∑ a ∈ Finset.univ.erase a₀, (x a - y a).natAbs := by
            refine Finset.sum_congr rfl fun a ha => ?_
            have hne_a : a ≠ a₀ := (Finset.mem_erase.mp ha).1
            simp [x', Function.update_of_ne hne_a]
          have hhead : (x' a₀ - y a₀).natAbs + 1 = (x a₀ - y a₀).natAbs := by
            simp only [x', step, Function.update_self]
            split_ifs <;> omega
          omega
        omega
      by_cases hx'A : x' ∈ A
      · exact gridBox_path_crosses_boundary ⟨lo, hi, hlo, hmem⟩ hA hy n x' hdist_x'y hx'A
      · refine ⟨(x, x'), ?_⟩
        simp only [edgeBoundary, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff]
        exact ⟨⟨hx, hx'Λ, hx'A⟩, hdist_xx'⟩

/-- A rectangular grid box `Λ` is connected in the nearest-neighbor lattice graph: for `A ⊆ Λ`,
`edgeBoundary Λ A = ∅` if and only if `A = ∅` or `A = Λ`. -/
theorem isGridBox_edgeBoundary_eq_empty_iff {d : ℕ} {Λ A : Finset (Site d)}
    (hΛ : IsGridBox Λ) (hA : A ⊆ Λ) :
    edgeBoundary Λ A = ∅ ↔ A = ∅ ∨ A = Λ := by
  constructor
  · intro hemp
    by_cases hA0 : A = ∅
    · exact Or.inl hA0
    · right
      by_contra hne
      have hsdiff : (Λ \ A).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hsub
        exact hne (Finset.Subset.antisymm hA hsub)
      rcases Finset.nonempty_iff_ne_empty.mpr hA0 with ⟨x, hx⟩
      rcases hsdiff with ⟨y, hy⟩
      have hne_bdy := gridBox_path_crosses_boundary hΛ hA hy (distL1 x y) x rfl hx
      rw [hemp] at hne_bdy
      exact Finset.not_nonempty_empty hne_bdy
  · rintro (rfl | rfl)
    · simp [edgeBoundary]
    · simp [edgeBoundary]

theorem groundEntanglementEntropy_le_card_mul_log {d q : ℕ} (hq : 1 ≤ q)
    {Λ A : Finset (Site d)} (hA : A ⊆ Λ) {Ω : Config Λ q → ℂ} (hΩ : l2NormSq Ω = 1) :
    groundEntanglementEntropy hA Ω ≤ (A.card : ℝ) * Real.log (q : ℝ) := by
  let N : ℕ := Fintype.card (Config A q)
  have hN_eq : N = q ^ A.card := by simp [N]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    rw [hN_eq]
    exact_mod_cast Nat.pow_pos (by omega : 0 < q)
  let lam := (reducedDensity_isHermitian hA Ω).eigenvalues
  have hw0 : ∀ _i ∈ (Finset.univ : Finset (Config A q)), (0 : ℝ) ≤ (N : ℝ)⁻¹ :=
    fun _ _ => inv_nonneg.mpr hN_pos.le
  have hw1 : ∑ _i ∈ (Finset.univ : Finset (Config A q)), (N : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hN_pos.ne'
  have hp : ∀ i ∈ (Finset.univ : Finset (Config A q)), lam i ∈ Set.Ici (0 : ℝ) :=
    fun i _ => reducedDensity_eigenvalues_nonneg hA Ω i
  have hj := Real.concaveOn_negMulLog.le_map_sum hw0 hw1 hp
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  have hsum : ∑ i ∈ (Finset.univ : Finset (Config A q)), lam i = 1 := by
    simpa [lam, hΩ] using reducedDensity_eigenvalues_sum hA Ω
  rw [hsum, mul_one] at hj
  have hrhs : Real.negMulLog ((N : ℝ)⁻¹) = (N : ℝ)⁻¹ * ((A.card : ℝ) * Real.log (q : ℝ)) := by
    rw [Real.negMulLog, Real.log_inv, hN_eq]
    push_cast
    rw [Real.log_pow]
    ring
  rw [hrhs] at hj
  exact le_of_mul_le_mul_left hj (inv_pos.mpr hN_pos)

/-- Single-site origin box `{0} ⊂ ℤ^d`. -/
def singleSiteBox (d : ℕ) : Finset (Site d) := {fun _ => 0}

theorem singleSiteBox_isGridBox (d : ℕ) : IsGridBox (singleSiteBox d) := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => le_refl 0, fun x => ?_⟩
  simp only [singleSiteBox, Finset.mem_singleton]
  constructor
  · rintro rfl _
    exact ⟨le_refl 0, le_refl 0⟩
  · intro hx
    funext a
    have := hx a
    omega

/-- Non-vacuity witness Hamiltonian on `{0} ⊂ ℤ^d` with gap `Δ` above ground energy `0`. -/
def singleSiteWitnessHam {d q : ℕ} (hq : 1 ≤ q) (Δ : ℝ)
    (S : Finset (Site d)) : Matrix (Config S q) (Config S q) ℂ :=
  Matrix.diagonal fun c =>
    if S = singleSiteBox d then
      if c = (fun _ => ⟨0, by omega⟩) then 0 else (Δ : ℂ)
    else
      0

/-- Ground state `|0⟩` on `singleSiteBox d`. -/
def singleSiteWitnessGround {d q : ℕ} (hq : 1 ≤ q) :
    Config (singleSiteBox d) q → ℂ :=
  fun c => if c = (fun _ => ⟨0, by omega⟩) then 1 else 0

/-- Satisfiability witness certifying that `IsGappedLocalSystem r₀ J Δ Λ h Ω E₀` is non-vacuous
across all dimensions `d`, spin dimensions `q ≥ 1`, ranges `r₀`, and `0 ≤ Δ ≤ J`. -/
theorem singleSite_isGappedLocalSystem (d : ℕ) {q : ℕ} (hq : 1 ≤ q) (r₀ : ℕ)
    {J Δ : ℝ} (hΔ : 0 ≤ Δ) (hΔJ : Δ ≤ J) :
    IsGappedLocalSystem r₀ J Δ (singleSiteBox d)
      (singleSiteWitnessHam hq Δ) (singleSiteWitnessGround hq) 0 := by
  let c₀ : Config (singleSiteBox d) q := fun _ => ⟨0, by omega⟩
  have hJ : 0 ≤ J := le_trans hΔ hΔJ
  have hH_eq : totalHamiltonian (singleSiteBox d) (singleSiteWitnessHam hq Δ) =
      Matrix.diagonal (fun c : Config (singleSiteBox d) q =>
        if c = c₀ then (0 : ℂ) else (Δ : ℂ)) := by
    ext c₁ c₂
    unfold totalHamiltonian
    have hpow : (singleSiteBox d).powerset = {∅, singleSiteBox d} := by
      ext S
      simp only [singleSiteBox, Finset.mem_powerset, Finset.subset_singleton_iff,
        Finset.mem_insert, Finset.mem_singleton]
    have hne : (∅ : Finset (Site d)) ≠ singleSiteBox d := by
      simp [singleSiteBox]
    have hlift0 : liftLocal (Finset.empty_subset (singleSiteBox d))
        (singleSiteWitnessHam hq Δ ∅) c₁ c₂ = 0 := by
      simp [liftLocal, singleSiteWitnessHam, hne, Matrix.diagonal]
    have hlift1 : liftLocal (Finset.Subset.refl (singleSiteBox d))
        (singleSiteWitnessHam hq Δ (singleSiteBox d)) c₁ c₂ =
        Matrix.diagonal (fun c : Config (singleSiteBox d) q =>
          if c = c₀ then (0 : ℂ) else (Δ : ℂ)) c₁ c₂ := by
      have hsdiff : restrictConfig (Finset.sdiff_subset :
          singleSiteBox d \ singleSiteBox d ⊆ singleSiteBox d) c₁ =
        restrictConfig (Finset.sdiff_subset :
          singleSiteBox d \ singleSiteBox d ⊆ singleSiteBox d) c₂ := by
        ext x
        exfalso
        exact (Finset.mem_sdiff.mp x.2).2 (Finset.mem_sdiff.mp x.2).1
      have hrest : ∀ c : Config (singleSiteBox d) q,
          restrictConfig (Finset.Subset.refl (singleSiteBox d)) c = c := fun _ => rfl
      simp [liftLocal, hsdiff, hrest, singleSiteWitnessHam, c₀]
    rw [Matrix.sum_apply]
    have hsum : (∑ x ∈ (singleSiteBox d).powerset.attach,
        liftLocal (Finset.mem_powerset.mp x.2) (singleSiteWitnessHam hq Δ x.1) c₁ c₂) =
      ∑ S ∈ (singleSiteBox d).powerset,
        (if hS : S ⊆ singleSiteBox d then
          liftLocal hS (singleSiteWitnessHam hq Δ S) c₁ c₂ else 0) := by
      rw [← Finset.sum_attach (singleSiteBox d).powerset]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hxS : x.1 ⊆ singleSiteBox d := Finset.mem_powerset.mp x.2
      simp [hxS]
    rw [hsum, hpow, Finset.sum_pair hne]
    simp [hlift0, hlift1]
  refine
    { local_hermitian := ?_
      local_range := ?_
      local_norm := ?_
      ground_norm := ?_
      ground_eigen := ?_
      spectral_gap := ?_ }
  · intro S _hS
    ext c₁ c₂
    by_cases hc : c₁ = c₂
    · subst hc
      simp only [Matrix.conjTranspose_apply, singleSiteWitnessHam, Matrix.diagonal_apply_eq]
      split_ifs <;> simp
    · simp [singleSiteWitnessHam, Matrix.diagonal, hc, Ne.symm hc]
  · intro S _hS hdiam
    by_cases hS0 : S = singleSiteBox d
    · subst hS0
      have hd0 : setDiam (singleSiteBox d) = 0 := by
        simp [setDiam, singleSiteBox, distInf]
      omega
    · ext c₁ c₂
      by_cases hc : c₁ = c₂ <;> simp [singleSiteWitnessHam, hS0, Matrix.diagonal, hc]
  · intro S _hS
    refine ⟨hJ, fun v => ?_⟩
    rw [l2NormSq, l2NormSq, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    simp only [singleSiteWitnessHam, Matrix.mulVec_diagonal]
    by_cases hS0 : S = singleSiteBox d
    · by_cases hc0 : c = (fun _ => ⟨0, by omega⟩)
      · simp [hS0, hc0]
        exact mul_nonneg (sq_nonneg J) (Complex.normSq_nonneg _)
      · simp only [hS0, hc0, ↓reduceIte, Complex.normSq_mul, Complex.normSq_ofReal]
        refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
        nlinarith
    · simp [hS0]
      exact mul_nonneg (sq_nonneg J) (Complex.normSq_nonneg _)
  · unfold l2NormSq singleSiteWitnessGround
    change ∑ c : Config (singleSiteBox d) q,
      Complex.normSq (if c = c₀ then (1 : ℂ) else 0) = 1
    simp [apply_ite Complex.normSq]
  · rw [hH_eq]
    ext c
    simp only [Matrix.mulVec_diagonal, singleSiteWitnessGround, Pi.smul_apply, Complex.ofReal_zero,
      zero_smul]
    change (if c = c₀ then (0 : ℂ) else (Δ : ℂ)) * (if c = c₀ then 1 else 0) = 0
    by_cases hc : c = c₀ <;> simp [hc]
  · intro ψ horth
    rw [hH_eq]
    have hψ0 : ψ c₀ = 0 := by
      unfold innerProduct singleSiteWitnessGround at horth
      change (∑ c : Config (singleSiteBox d) q,
        star (if c = c₀ then (1 : ℂ) else 0) * ψ c) = 0 at horth
      simpa [apply_ite star] using horth
    have hrhs : (innerProduct ψ ((Matrix.diagonal fun c =>
        if c = c₀ then (0 : ℂ) else (Δ : ℂ)).mulVec ψ)).re = Δ * l2NormSq ψ := by
      unfold innerProduct l2NormSq
      rw [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [Matrix.mulVec_diagonal]
      by_cases hc : c = c₀
      · subst hc; simp [hψ0]
      · simp only [hc, ↓reduceIte, Complex.mul_re, Complex.mul_im, Complex.star_def,
          Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.normSq_apply]
        ring
    rw [zero_add, hrhs]

end TruthMines.HigherDimAreaLaw
