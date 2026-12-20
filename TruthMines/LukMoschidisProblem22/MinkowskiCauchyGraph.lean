module

public import TruthMines.LukMoschidisProblem22.DiracCoercivityExistence
public import TruthMines.LukMoschidisProblem22.MinkowskiNonTrapping
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Global Minkowski isometric embedding and spacelike Cauchy graph from parallel spinors

Pure Lean 4 (`0 sorry`, `0 native_decide`) geometric reconstruction of a global spacelike Cauchy
graph `Σ_f = {(f(y), y) : y ∈ ℝ³}` in flat 4D Minkowski spacetime `(ℝ^{1+3}, m)` from the
borderline-`L²` parallel Sen–Witten spinor basis `exists_parallel_senWitten_spinor_basis_L2`:

1. **Dirac inner-product invariance and orthochronous Lorentz frame `Λ : ℝ³ → O⁺(1, 3)`**:
   the `8 × 8` parallel spinor matrix `Ψ_mat(x)` preserves `cliffE0`
   (`Ψ_mat(x)ᵀ e₀ Ψ_mat(x) = e₀`), has explicit inverse `Ψ_inv(x) = e₀ Ψ_mat(x)ᵀ e₀`, conjugates
   the 4 Dirac vector matrices `{e₀, e₁, e₂, e₃}` into themselves (`Ψ_inv(x) Γ_ν Ψ_mat(x) =
   ∑_μ Λ^μ_ν(x) Γ_μ`), and induces a `C³` orthochronous Lorentz frame `Λ(x) ∈ O⁺(1, 3)`
   (`Λ(x)ᵀ m Λ(x) = m`, `Λ⁰_0(x) = (1/8) ‖Ψ_mat(x)‖²_F ≥ 1`).
2. **Closed spacetime coframe `V^μ_j(x)` and Poincaré radial line integral `X : ℝ³ → ℝ^{1+3}`**:
   `V^μ_j = ∑_b F_{jb} Λ^μ_{b+1}` satisfies `∂_i V^μ_j = ∂_j V^μ_i`, so its radial integral `X(x)`
   is `C³`, satisfies `∂_j X^μ = V^μ_j`, and isometrically induces `(g₀, k₀)` in `(ℝ^{1+3}, m)`
   (`InducesCauchyData4`).
3. **Hadamard global `C³` spatial diffeomorphism `Φ : ℝ³ ≃ ℝ³` and spacelike graph `f : ℝ³ → ℝ`**:
   uniform metric coercivity `‖dΦ_x(v)‖² = (dX⁰_x(v))² + vᵀ g₀(x) v ≥ c₀² ‖v‖²` makes
   `Φ(x) = spatialPart4(X(x))` a global `C³` diffeomorphism `ℝ³ ≃ ℝ³` via path-lifting and segment
   homotopy monodromy, yielding `f = X⁰ ∘ Φ⁻¹ ∈ C³(ℝ³)` with `|∇f(y)|_e < 1` everywhere.
4. **Uniform spacelike Cauchy-graph bound `sup_{ℝ³} |∇f|_e ≤ θ < 1` in `B^{3/2}_{2,1} × B^{1/2}_{2,1}`**:
   combining `riesz_potential_bound_of_memBesovB21_3_s12` with spherical-shell ray Grönwall bounds
   `‖Ψ_mat‖_{L^∞(ℝ³)} < ∞`, giving uniform spacelikeness `|∇f(y)|_e ≤ θ < 1` and global Cauchy
   hypersurface / globally hyperbolic development structure in `(ℝ^{1+3}, m)`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Matrix Set
open scoped ContDiff ENNReal Real Topology

namespace TruthMines.LukMoschidisProblem22

open TruthMines.VacuumTrappedSurfaces

/-! ### 1. Dirac 4-vector subspace, `e₀`-orthogonality of `Ψ_mat`, and Lorentz frame `Λ ∈ O⁺(1, 3)` -/

/-- Integer `8 × 8` spacetime Dirac vector matrices `(Γ₀, Γ₁, Γ₂, Γ₃) = (e₀, e₁, e₂, e₃)`. -/
def cliffVec4Z (μ : Fin 4) : Matrix (Fin 8) (Fin 8) ℤ :=
  if h : μ = 0 then cliffE0Z else cliffEaZ ⟨μ.val - 1, by omega⟩

/-- Real `8 × 8` spacetime Dirac vector matrices `(Γ₀, Γ₁, Γ₂, Γ₃) = (e₀, e₁, e₂, e₃)`. -/
def cliffVec4 (μ : Fin 4) : Matrix (Fin 8) (Fin 8) ℝ :=
  (Int.castRingHom ℝ).mapMatrix (cliffVec4Z μ)

/-- Real `8 × 8` Lorentz Lie-algebra basis matrices lifted from `lorentzGenZ`. -/
def lorentzGen (k : Fin 6) : Matrix (Fin 8) (Fin 8) ℝ :=
  (Int.castRingHom ℝ).mapMatrix (lorentzGenZ k)

lemma cliffVec4_zero : cliffVec4 0 = cliffE0 := rfl

lemma cliffVec4_succ (a : Fin 3) : cliffVec4 a.succ = cliffEa a := by
  unfold cliffVec4 cliffVec4Z cliffEa
  have hne : a.succ ≠ 0 := Fin.succ_ne_zero a
  simp [hne]

lemma cliffVec4Z_trace_ortho :
    ∀ μ ν : Fin 4,
      Matrix.trace ((cliffVec4Z μ)ᵀ * cliffVec4Z ν) = if μ = ν then (8 : ℤ) else 0 := by
  decide

lemma cliffVec4Z_transpose :
    ∀ μ : Fin 4,
      (cliffVec4Z μ)ᵀ = (if μ = 0 then (1 : ℤ) else -1) • cliffVec4Z μ := by
  decide

lemma cliffVec4Z_anticomm :
    ∀ α β : Fin 4,
      cliffVec4Z α * cliffVec4Z β + cliffVec4Z β * cliffVec4Z α =
        (if α = β then (if α = 0 then (2 : ℤ) else -2) else 0) •
          (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  decide

lemma cliffVec4_trace_ortho (μ ν : Fin 4) :
    Matrix.trace ((cliffVec4 μ)ᵀ * cliffVec4 ν) = if μ = ν then (8 : ℝ) else 0 := by
  have h := congrArg (Int.cast (R := ℝ)) (cliffVec4Z_trace_ortho μ ν)
  have hmap :
      ((cliffVec4 μ)ᵀ * cliffVec4 ν) =
        (Int.castRingHom ℝ).mapMatrix ((cliffVec4Z μ)ᵀ * cliffVec4Z ν) := by
    unfold cliffVec4
    ext r s
    simp [Matrix.mul_apply, Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [hmap]
  have htr :
      Matrix.trace ((Int.castRingHom ℝ).mapMatrix ((cliffVec4Z μ)ᵀ * cliffVec4Z ν)) =
        ((Matrix.trace ((cliffVec4Z μ)ᵀ * cliffVec4Z ν) : ℤ) : ℝ) := by
    simp [Matrix.trace, Matrix.diag, RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [htr, h]
  split_ifs <;> norm_num

lemma cliffVec4_transpose (μ : Fin 4) :
    (cliffVec4 μ)ᵀ = (if μ = 0 then (1 : ℝ) else -1) • cliffVec4 μ := by
  have h := congrArg ((Int.castRingHom ℝ).mapMatrix) (cliffVec4Z_transpose μ)
  ext r s
  have hrs := congrFun (congrFun h r) s
  unfold cliffVec4
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul, map_mul, eq_intCast] at hrs ⊢
  rw [hrs]
  split_ifs <;> norm_num

lemma cliffVec4_anticomm (α β : Fin 4) :
    cliffVec4 α * cliffVec4 β + cliffVec4 β * cliffVec4 α =
      (-2 * minkowskiMetric4 0 α β) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
  have h := congrArg ((Int.castRingHom ℝ).mapMatrix) (cliffVec4Z_anticomm α β)
  ext r s
  have hrs := congrFun (congrFun h r) s
  unfold cliffVec4 minkowskiMetric4
  simp only [map_add, map_mul, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, map_mul, eq_intCast, Matrix.diagonal_apply] at hrs ⊢
  rw [hrs]
  by_cases hαβ : α = β
  · subst hαβ
    by_cases hα0 : α = 0 <;> by_cases hrs_eq : r = s <;>
      simp [hα0, hrs_eq, Matrix.one_apply]
  · simp [hαβ]

/-- Frobenius orthogonal availability check of the 6 lifted Lorentz generators `lorentzGen` and
unit-norm `±1` boost eigenvectors in `ℝ⁸` (lifting `lorentzGenZ_trace_ortho` and
`boostEigVecZ_check`). -/
lemma lorentzGen_trace_ortho_and_boost_eig :
    (∀ k l : Fin 6,
      Matrix.trace ((lorentzGen k)ᵀ * lorentzGen l) = if k = l then (8 : ℝ) else 0) ∧
    (∀ a : Fin 3,
      ∃ vPos vNeg : Spinor8,
        dotProduct vPos vPos = 2 ∧
        dotProduct vNeg vNeg = 2 ∧
        (cliffBoost a).mulVec vPos = vPos ∧
        (cliffBoost a).mulVec vNeg = -vNeg) := by
  refine ⟨fun k l => ?_, fun a => ?_⟩
  · have h := congrArg (Int.cast (R := ℝ)) (lorentzGenZ_trace_ortho k l)
    have htr :
        Matrix.trace ((lorentzGen k)ᵀ * lorentzGen l) =
          ((Matrix.trace ((lorentzGenZ k)ᵀ * lorentzGenZ l) : ℤ) : ℝ) := by
      unfold lorentzGen
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [htr, h]
    split_ifs <;> norm_num
  · have hc := boostEigVecZ_check a
    let vP : Spinor8 := fun r => (boostEigVecPosZ a r : ℝ)
    let vN : Spinor8 := fun r => (boostEigVecNegZ a r : ℝ)
    refine ⟨vP, vN, ?_, ?_, ?_, ?_⟩
    · have h1 := congrArg (Int.cast (R := ℝ)) hc.1
      simpa [vP, dotProduct] using h1
    · have h2 := congrArg (Int.cast (R := ℝ)) hc.2.1
      simpa [vN, dotProduct] using h2
    · ext r
      have h3 := congrArg (Int.cast (R := ℝ)) (congrFun hc.2.2.1 r)
      simpa [vP, cliffBoost, cliffEa, cliffE0, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        RingHom.mapMatrix_apply, Matrix.map_apply] using h3
    · ext r
      have h4 := congrArg (Int.cast (R := ℝ)) (congrFun hc.2.2.2 r)
      simpa [vN, cliffBoost, cliffEa, cliffE0, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        RingHom.mapMatrix_apply, Matrix.map_apply] using h4

/-- Frobenius-orthogonal projection of `Mat_{8×8}(ℝ)` onto `𝒱 = span{e₀, e₁, e₂, e₃}`. -/
def projCliff4 (X : Matrix (Fin 8) (Fin 8) ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  (1 / 8 : ℝ) • ∑ μ : Fin 4, Matrix.trace ((cliffVec4 μ)ᵀ * X) • cliffVec4 μ

lemma projCliff4_cliffVec4 (ν : Fin 4) :
    projCliff4 (cliffVec4 ν) = cliffVec4 ν := by
  unfold projCliff4
  simp_rw [cliffVec4_trace_ortho]
  ext r s
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ν]
  · simp
  · intro μ _ hμν; simp [hμν]
  · intro h; exact absurd (Finset.mem_univ ν) h

lemma projCliff4_idem (X : Matrix (Fin 8) (Fin 8) ℝ) :
    projCliff4 (projCliff4 X) = projCliff4 X := by
  unfold projCliff4
  ext r s
  have hlin : ∀ μ : Fin 4,
      Matrix.trace ((cliffVec4 μ)ᵀ *
        ((1 / 8 : ℝ) • ∑ ν : Fin 4, Matrix.trace ((cliffVec4 ν)ᵀ * X) • cliffVec4 ν)) =
      Matrix.trace ((cliffVec4 μ)ᵀ * X) := by
    intro μ
    rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum]
    have hsum :
        (∑ ν : Fin 4,
          Matrix.trace ((cliffVec4 μ)ᵀ * (Matrix.trace ((cliffVec4 ν)ᵀ * X) • cliffVec4 ν))) =
        8 * Matrix.trace ((cliffVec4 μ)ᵀ * X) := by
      rw [Finset.sum_eq_single μ]
      · rw [Matrix.mul_smul, Matrix.trace_smul, cliffVec4_trace_ortho]
        simp; ring
      · intro ν _ hνμ
        rw [Matrix.mul_smul, Matrix.trace_smul, cliffVec4_trace_ortho]
        simp [Ne.symm hνμ]
      · intro h; exact absurd (Finset.mem_univ μ) h
    rw [hsum, smul_eq_mul]
    ring
  simp_rw [hlin]

lemma trace_cliffVec4_mul_projCliff4 (μ : Fin 4) (X : Matrix (Fin 8) (Fin 8) ℝ) :
    Matrix.trace ((cliffVec4 μ)ᵀ * projCliff4 X) = Matrix.trace ((cliffVec4 μ)ᵀ * X) := by
  unfold projCliff4
  rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum]
  rw [Finset.sum_eq_single μ]
  · rw [Matrix.mul_smul, Matrix.trace_smul, cliffVec4_trace_ortho]
    simp; ring
  · intro ν _ hνμ
    rw [Matrix.mul_smul, Matrix.trace_smul, cliffVec4_trace_ortho]
    simp [Ne.symm hνμ]
  · intro h; exact absurd (Finset.mem_univ μ) h

lemma projCliff4_add (X Y : Matrix (Fin 8) (Fin 8) ℝ) :
    projCliff4 (X + Y) = projCliff4 X + projCliff4 Y := by
  unfold projCliff4
  ext r s
  simp only [Matrix.mul_add, Matrix.trace_add, add_smul, Finset.sum_add_distrib,
    smul_add, Matrix.add_apply]

lemma projCliff4_sub (X Y : Matrix (Fin 8) (Fin 8) ℝ) :
    projCliff4 (X - Y) = projCliff4 X - projCliff4 Y := by
  unfold projCliff4
  ext r s
  simp only [Matrix.mul_sub, Matrix.trace_sub, sub_smul, Finset.sum_sub_distrib,
    smul_sub, Matrix.sub_apply]

lemma projCliff4_smul (c : ℝ) (X : Matrix (Fin 8) (Fin 8) ℝ) :
    projCliff4 (c • X) = c • projCliff4 X := by
  unfold projCliff4
  ext r s
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.smul_apply,
    Matrix.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => by ring

lemma projCliff4_finsetSum {ι : Type*} (s : Finset ι) (F : ι → Matrix (Fin 8) (Fin 8) ℝ) :
    projCliff4 (∑ i ∈ s, F i) = ∑ i ∈ s, projCliff4 (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      unfold projCliff4
      ext r c
      simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, projCliff4_add, ih, Finset.sum_insert ha]

lemma senWittenConnMat3_comm_projCliff4
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hpos : IsRiemannianMetric3 g0 Set.univ)
    (x : Vec3) (j : Fin 3) (X : Matrix (Fin 8) (Fin 8) ℝ) :
    senWittenConnMat3 g0 k0 x j * projCliff4 X -
      projCliff4 X * senWittenConnMat3 g0 k0 x j =
    projCliff4 (senWittenConnMat3 g0 k0 x j * X - X * senWittenConnMat3 g0 k0 x j) := by
  let M : Matrix (Fin 8) (Fin 8) ℝ := senWittenConnMat3 g0 k0 x j
  have hcomm := senWittenConnMat3_comm_cliffE0_and_cliffEa (k0 := k0) hg_smooth hpos x j
  have hM_vec : ∀ μ : Fin 4,
      ∃ c : Fin 4 → ℝ, M * cliffVec4 μ - cliffVec4 μ * M = ∑ ν : Fin 4, c ν • cliffVec4 ν := by
    intro μ
    by_cases hμ0 : μ = 0
    · subst hμ0
      refine ⟨fun ν => if h : ν = 0 then 0
        else ∑ l : Fin 3, k0 x j l * choleskyE g0 x ⟨ν.val - 1, by omega⟩ l, ?_⟩
      rw [cliffVec4_zero, hcomm.1]
      conv_rhs => rw [Fin.sum_univ_succ]
      simp only [↓reduceDIte, Fin.succ_ne_zero, zero_smul, zero_add, cliffVec4_succ,
        Fin.val_succ, Nat.add_sub_cancel, Fin.eta]
    · let b : Fin 3 := ⟨μ.val - 1, by omega⟩
      have hμb : μ = b.succ := by
        ext; dsimp [b]; omega
      rw [hμb]
      refine ⟨fun ν => if h : ν = 0 then ∑ l : Fin 3, k0 x j l * choleskyE g0 x b l
        else spinConn3 g0 x j ⟨ν.val - 1, by omega⟩ b, ?_⟩
      rw [cliffVec4_succ, hcomm.2 b]
      conv_rhs => rw [Fin.sum_univ_succ]
      simp only [↓reduceDIte, Fin.succ_ne_zero, cliffVec4_zero, cliffVec4_succ,
        Fin.val_succ, Nat.add_sub_cancel, Fin.eta]
      exact add_comm _ _
  have hproj_comm_basis : ∀ μ : Fin 4,
      projCliff4 (M * cliffVec4 μ - cliffVec4 μ * M) = M * cliffVec4 μ - cliffVec4 μ * M := by
    intro μ
    obtain ⟨c, hc⟩ := hM_vec μ
    rw [hc, projCliff4_finsetSum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [projCliff4_smul, projCliff4_cliffVec4]
  have hLHS_in_V :
      projCliff4 (M * projCliff4 X - projCliff4 X * M) =
        M * projCliff4 X - projCliff4 X * M := by
    have hexpand :
        M * projCliff4 X - projCliff4 X * M =
          (1 / 8 : ℝ) • ∑ μ : Fin 4,
            Matrix.trace ((cliffVec4 μ)ᵀ * X) • (M * cliffVec4 μ - cliffVec4 μ * M) := by
      unfold projCliff4
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.mul_sum, Matrix.sum_mul,
        ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
    rw [hexpand, projCliff4_smul, projCliff4_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [projCliff4_smul, hproj_comm_basis μ]
  have htrace_eq : ∀ μ : Fin 4,
      Matrix.trace ((cliffVec4 μ)ᵀ * (M * projCliff4 X - projCliff4 X * M)) =
        Matrix.trace ((cliffVec4 μ)ᵀ * (M * X - X * M)) := by
    intro μ
    have hcyc : ∀ Y : Matrix (Fin 8) (Fin 8) ℝ,
        Matrix.trace ((cliffVec4 μ)ᵀ * (M * Y - Y * M)) =
          Matrix.trace (((cliffVec4 μ)ᵀ * M - M * (cliffVec4 μ)ᵀ) * Y) := by
      intro Y
      rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.sub_mul, Matrix.trace_sub]
      congr 1
      · rw [Matrix.mul_assoc]
      · rw [← Matrix.mul_assoc, Matrix.trace_mul_comm ((cliffVec4 μ)ᵀ * Y) M, Matrix.mul_assoc]
    rw [hcyc (projCliff4 X), hcyc X]
    obtain ⟨c, hc⟩ := hM_vec μ
    let sμ : ℝ := if μ = 0 then (1 : ℝ) else -1
    have htr_comm :
        (cliffVec4 μ)ᵀ * M - M * (cliffVec4 μ)ᵀ =
          ∑ ν : Fin 4, (-sμ * (if ν = 0 then (1 : ℝ) else -1) * c ν) • (cliffVec4 ν)ᵀ := by
      have h1 : (cliffVec4 μ)ᵀ * M - M * (cliffVec4 μ)ᵀ =
          (-sμ) • (M * cliffVec4 μ - cliffVec4 μ * M) := by
        rw [cliffVec4_transpose μ]
        dsimp only [sμ]
        ext r s
        simp only [Matrix.sub_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply,
          smul_eq_mul]
        ring
      rw [h1, hc, Finset.smul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [cliffVec4_transpose ν, smul_smul, smul_smul]
      congr 1
      split_ifs <;> ring
    rw [htr_comm, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
      trace_cliffVec4_mul_projCliff4 ν X]
  rw [← hLHS_in_V]
  exact congrArg ((1 / 8 : ℝ) • ·)
    (Finset.sum_congr rfl fun μ _ => by rw [htrace_eq μ])

/-- `8 × 8` spinor basis matrix `Ψ_mat(x)` with columns `ψ^{(A)}(x)` (`Ψ_mat x r A = ψ A x r`). -/
def spinorBasisMat (ψ : Fin 8 → SpinorField3) (x : Vec3) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun r A : Fin 8 => ψ A x r

/-- Explicit `e₀`-adjoint inverse candidate `Ψ_inv(x) = e₀ Ψ_mat(x)ᵀ e₀`. -/
def spinorBasisInv (ψ : Fin 8 → SpinorField3) (x : Vec3) : Matrix (Fin 8) (Fin 8) ℝ :=
  cliffE0 * (spinorBasisMat ψ x)ᵀ * cliffE0

private lemma unitBall_volume_pos_and_ball_scale :
    0 < (volume (Metric.ball (0 : Vec3) 1)).toReal ∧
    ∀ {R : ℝ}, 0 < R →
      (volume (Metric.ball (0 : Vec3) R)).toReal =
        R ^ 3 * (volume (Metric.ball (0 : Vec3) 1)).toReal := by
  have hpos : 0 < (volume (Metric.ball (0 : Vec3) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Vec3) zero_lt_one).ne'
      measure_ball_lt_top.ne
  refine ⟨hpos, fun {R} hR => ?_⟩
  have h1 := setIntegral_unitBall_smul_eq (F := fun _ : Vec3 => (1 : ℝ)) (0 : Vec3) hR
  simp only [setIntegral_const, Measure.real, smul_eq_mul, mul_one] at h1
  have hR3_ne : R ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt hR)
  calc (volume (Metric.ball (0 : Vec3) R)).toReal
      = R ^ 3 * ((R ^ 3)⁻¹ * (volume (Metric.ball (0 : Vec3) R)).toReal) := by
        field_simp [hR3_ne]
    _ = R ^ 3 * (volume (Metric.ball (0 : Vec3) 1)).toReal := by
        rw [← h1]

private lemma eq_zero_of_const_le_memLp_six_poly {ι : Type*} [Fintype ι]
    {c : ℝ} {φ : ι → Vec3 → ℝ}
    (hφ : ∀ i : ι, MemLp (φ i) 6 (volume : Measure Vec3))
    {C1 C2 : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hbd : ∀ x : Vec3, |c| ≤ C1 * (∑ i : ι, |φ i x|) + C2 * (∑ i : ι, (φ i x) ^ 2)) :
    c = 0 := by
  by_contra hc_ne
  have hc_pos : 0 < |c| := abs_pos.mpr hc_ne
  obtain ⟨hV1_pos, hvol_scale⟩ := unitBall_volume_pos_and_ball_scale
  let N_card : ℝ := (Fintype.card ι : ℝ) + 1
  have hN_pos : 0 < N_card := by dsimp [N_card]; positivity
  let m1 : ℝ := (4 * (C1 + 1) * N_card) / |c|
  have hm1_pos : 0 < m1 := div_pos (by positivity) hc_pos
  let η2 : ℝ := |c| / (4 * (C2 + 1) * N_card)
  have hη2_pos : 0 < η2 := div_pos hc_pos (by positivity)
  let K_coeff : ℝ := C1 * m1 ^ 5 + C2 / η2 ^ 2
  have hK_nn : 0 ≤ K_coeff := by dsimp [K_coeff]; positivity
  have hφ6_int : ∀ i : ι, Integrable (fun x : Vec3 => (φ i x) ^ 6) volume := by
    intro i
    have hnorm := (hφ i).integrable_norm_rpow (by norm_num : (6 : ℝ≥0∞) ≠ 0) (by norm_num)
    refine hnorm.congr (Eventually.of_forall fun x => ?_)
    dsimp only
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat]
    have h2 : |φ i x| ^ 2 = (φ i x) ^ 2 := sq_abs _
    calc |φ i x| ^ 6 = (|φ i x| ^ 2) ^ 3 := by ring
      _ = (φ i x) ^ 6 := by rw [h2]; ring
  let I6_tot : ℝ := ∑ i : ι, ∫ x : Vec3, (φ i x) ^ 6
  have hpw : ∀ x : Vec3,
      |c| ≤ |c| / 2 + K_coeff * ∑ i : ι, (φ i x) ^ 6 := by
    intro x
    have h1 : ∑ i : ι, |φ i x| ≤
        (Fintype.card ι : ℝ) * (1 / m1) + m1 ^ 5 * ∑ i : ι, (φ i x) ^ 6 := by
      calc ∑ i : ι, |φ i x|
          ≤ ∑ i : ι, (1 / m1 + m1 ^ 5 * (φ i x) ^ 6) :=
            Finset.sum_le_sum fun i _ => abs_le_inv_add_pow5_mul_pow6 (φ i x) hm1_pos
        _ = (Fintype.card ι : ℝ) * (1 / m1) + m1 ^ 5 * ∑ i : ι, (φ i x) ^ 6 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← Finset.mul_sum]
    have h2 : ∑ i : ι, (φ i x) ^ 2 ≤
        (Fintype.card ι : ℝ) * η2 + (1 / η2 ^ 2) * ∑ i : ι, (φ i x) ^ 6 := by
      calc ∑ i : ι, (φ i x) ^ 2
          ≤ ∑ i : ι, (η2 + (φ i x) ^ 6 / η2 ^ 2) :=
            Finset.sum_le_sum fun i _ => sq_le_eta_add_pow6_div_sq (φ i x) hη2_pos
        _ = (Fintype.card ι : ℝ) * η2 + (1 / η2 ^ 2) * ∑ i : ι, (φ i x) ^ 6 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            congr 1
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
    have hc1_quarter : C1 * ((Fintype.card ι : ℝ) * (1 / m1)) ≤ |c| / 4 := by
      dsimp [m1]
      have hcard_le : (Fintype.card ι : ℝ) ≤ N_card := by dsimp [N_card]; linarith
      have hC1_le : C1 ≤ C1 + 1 := by linarith
      have hd1 : 4 * (C1 + 1) * N_card ≠ 0 := ne_of_gt (by positivity)
      have hc0_ne : |c| ≠ 0 := ne_of_gt hc_pos
      calc C1 * ((Fintype.card ι : ℝ) * (1 / ((4 * (C1 + 1) * N_card) / |c|)))
          = (C1 * (Fintype.card ι : ℝ)) * (|c| / (4 * (C1 + 1) * N_card)) := by
            field_simp [hd1, hc0_ne]
        _ ≤ ((C1 + 1) * N_card) * (|c| / (4 * (C1 + 1) * N_card)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hC1_le hcard_le (Nat.cast_nonneg _) (by positivity))
              (by positivity)
        _ = |c| / 4 := by
            field_simp [hd1]
    have hc2_quarter : C2 * ((Fintype.card ι : ℝ) * η2) ≤ |c| / 4 := by
      dsimp [η2]
      have hcard_le : (Fintype.card ι : ℝ) ≤ N_card := by dsimp [N_card]; linarith
      have hC2_le : C2 ≤ C2 + 1 := by linarith
      calc C2 * ((Fintype.card ι : ℝ) * (|c| / (4 * (C2 + 1) * N_card)))
          = (C2 * (Fintype.card ι : ℝ)) * (|c| / (4 * (C2 + 1) * N_card)) := by ring
        _ ≤ ((C2 + 1) * N_card) * (|c| / (4 * (C2 + 1) * N_card)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hC2_le hcard_le (Nat.cast_nonneg _) (by positivity))
              (by positivity)
        _ = |c| / 4 := by
            have hd2 : 4 * (C2 + 1) * N_card ≠ 0 := ne_of_gt (by positivity)
            field_simp [hd2]
    have hmul1 := mul_le_mul_of_nonneg_left h1 hC1
    have hmul2 := mul_le_mul_of_nonneg_left h2 hC2
    have htot := hbd x
    have hrew : C1 * ((Fintype.card ι : ℝ) * (1 / m1) + m1 ^ 5 * ∑ i : ι, (φ i x) ^ 6) +
        C2 * ((Fintype.card ι : ℝ) * η2 + (1 / η2 ^ 2) * ∑ i : ι, (φ i x) ^ 6) =
        C1 * ((Fintype.card ι : ℝ) * (1 / m1)) + C2 * ((Fintype.card ι : ℝ) * η2) +
        K_coeff * ∑ i : ι, (φ i x) ^ 6 := by
      dsimp [K_coeff]; ring
    linarith
  -- Integrate over `Metric.ball 0 R` for large `R > 0`
  -- Integrate over `Metric.ball 0 R` for large `R > 0`
  obtain ⟨R, hR_ge1, hR_gt⟩ :
      ∃ R : ℝ, 1 ≤ R ∧
        (4 * (K_coeff + 1) * (|I6_tot| + 1)) /
          (|c| * (volume (Metric.ball (0 : Vec3) 1)).toReal) < R :=
    ⟨(4 * (K_coeff + 1) * (|I6_tot| + 1)) /
        (|c| * (volume (Metric.ball (0 : Vec3) 1)).toReal) + 1,
      by
        have hnn : 0 ≤ (4 * (K_coeff + 1) * (|I6_tot| + 1)) /
            (|c| * (volume (Metric.ball (0 : Vec3) 1)).toReal) := by positivity
        linarith,
      by linarith⟩
  let V1 : ℝ := (volume (Metric.ball (0 : Vec3) 1)).toReal
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  let BR : Set Vec3 := Metric.ball (0 : Vec3) R
  have hi_sum6 : IntegrableOn (fun x : Vec3 => ∑ i : ι, (φ i x) ^ 6) BR volume :=
    (integrable_finsetSum Finset.univ fun i _ => hφ6_int i).integrableOn
  have hi_rhs : IntegrableOn
      (fun x : Vec3 => |c| / 2 + K_coeff * ∑ i : ι, (φ i x) ^ 6) BR volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).add (hi_sum6.const_mul K_coeff)
  have hint_le :
      (∫ _x in BR, |c|) ≤
        ∫ x in BR, (|c| / 2 + K_coeff * ∑ i : ι, (φ i x) ^ 6) :=
    setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne)) hi_rhs
      measurableSet_ball fun x _ => hpw x
  rw [setIntegral_const, Measure.real, smul_eq_mul,
    integral_add (integrableOn_const (hs := measure_ball_lt_top.ne)) (hi_sum6.const_mul K_coeff),
    setIntegral_const, Measure.real, smul_eq_mul, integral_const_mul] at hint_le
  have hBR_le_all :
      (∫ x in BR, ∑ i : ι, (φ i x) ^ 6) ≤ I6_tot := by
    rw [integral_finsetSum Finset.univ fun i _ => (hφ6_int i).integrableOn]
    refine Finset.sum_le_sum fun i _ => ?_
    exact setIntegral_le_integral (hφ6_int i) (Eventually.of_forall fun _ => by positivity)
  have hvol_BR : (volume (Metric.ball (0 : Vec3) R)).toReal = R ^ 3 * V1 :=
    hvol_scale hR_pos
  have hR_le_R3 : R ≤ R ^ 3 := le_self_pow₀ hR_ge1 (by decide : 3 ≠ 0)
  have hstep1 : (|c| / 2) * (R ^ 3 * V1) ≤ K_coeff * I6_tot := by
    have hK_mono : K_coeff * (∫ x in BR, ∑ i : ι, (φ i x) ^ 6) ≤ K_coeff * I6_tot :=
      mul_le_mul_of_nonneg_left hBR_le_all hK_nn
    change (volume (Metric.ball (0 : Vec3) R)).toReal * |c| ≤
      (volume (Metric.ball (0 : Vec3) R)).toReal * (|c| / 2) +
      K_coeff * ∫ x in BR, ∑ i : ι, (φ i x) ^ 6 at hint_le
    rw [hvol_BR] at hint_le
    have hsub : (R ^ 3 * V1) * |c| - (R ^ 3 * V1) * (|c| / 2) = (|c| / 2) * (R ^ 3 * V1) := by
      ring
    calc (|c| / 2) * (R ^ 3 * V1)
        = (R ^ 3 * V1) * |c| - (R ^ 3 * V1) * (|c| / 2) := hsub.symm
      _ ≤ K_coeff * ∫ x in BR, ∑ i : ι, (φ i x) ^ 6 := sub_le_iff_le_add'.mpr hint_le
      _ ≤ K_coeff * I6_tot := hK_mono
  have hstep2 : K_coeff * I6_tot < (|c| / 2) * (R * V1) := by
    have hI_le : I6_tot ≤ |I6_tot| + 1 := le_trans (le_abs_self I6_tot) (by linarith)
    have hKI : K_coeff * I6_tot ≤ (K_coeff + 1) * (|I6_tot| + 1) :=
      le_trans (mul_le_mul_of_nonneg_left hI_le hK_nn)
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have hmul_R : 4 * (K_coeff + 1) * (|I6_tot| + 1) < R * (|c| * V1) :=
      (div_lt_iff₀ (mul_pos hc_pos hV1_pos)).mp hR_gt
    have hpos_prod : 0 < (K_coeff + 1) * (|I6_tot| + 1) :=
      mul_pos (by positivity) (by positivity)
    calc K_coeff * I6_tot
        ≤ (K_coeff + 1) * (|I6_tot| + 1) := hKI
      _ < 2 * ((K_coeff + 1) * (|I6_tot| + 1)) := by linarith
      _ = (1 / 2 : ℝ) * (4 * (K_coeff + 1) * (|I6_tot| + 1)) := by ring
      _ < (1 / 2 : ℝ) * (R * (|c| * V1)) :=
          mul_lt_mul_of_pos_left hmul_R (by norm_num)
      _ = (|c| / 2) * (R * V1) := by ring
  have hstep3 : (|c| / 2) * (R * V1) ≤ (|c| / 2) * (R ^ 3 * V1) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hR_le_R3 (le_of_lt hV1_pos))
      (by positivity)
  exact lt_irrefl _ (lt_of_le_of_lt hstep1 (lt_of_lt_of_le hstep2 hstep3))

private lemma eq_const_of_pderiv3_zero {f : Vec3 → ℝ}
    (hf : ContDiff ℝ 1 f) (hd : ∀ (j : Fin 3) (x : Vec3), pderiv3 j f x = 0) (x : Vec3) :
    f x = f 0 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => f (s • x)) 0 t := by
    intro t _
    have hray : HasDerivAt (fun s : ℝ => s • x) x t := by
      simpa using (hasDerivAt_id t).smul_const x
    have hcomp := ((hf.differentiable one_ne_zero (t • x)).hasFDerivAt).comp_hasDerivAt t hray
    have h0 : fderiv ℝ f (t • x) x = 0 := by
      rw [fderiv_apply_eq_sum_pderiv3 x]
      simp [hd]
    rwa [h0] at hcomp
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (intervalIntegrable_const)
  simp only [intervalIntegral.integral_zero, one_smul, zero_smul] at h
  linarith

theorem spinorBasisMat_cliffE0_ortho
    {g0 k0 : Sym2Field3} {ψ : Fin 8 → SpinorField3}
    (hψ_cd : ∀ A r : Fin 8, ContDiff ℝ 3 (fun x : Vec3 => ψ A x r))
    (hψ_L6 : ∀ A r : Fin 8,
      MemLp (fun x : Vec3 => ψ A x r - (Pi.single A (1 : ℝ) : Spinor8) r) 6
        (volume : Measure Vec3))
    (hψ_cov : ∀ (A : Fin 8) (x : Vec3) (j : Fin 3), senWittenCov3 g0 k0 (ψ A) x j = 0) :
    (∀ (j : Fin 3) (x : Vec3) (r A : Fin 8),
      pderiv3 j (fun y => spinorBasisMat ψ y r A) x =
        -(senWittenConnMat3 g0 k0 x j * spinorBasisMat ψ x) r A) ∧
    (∀ x : Vec3, (spinorBasisMat ψ x)ᵀ * cliffE0 * spinorBasisMat ψ x = cliffE0) ∧
    (∀ x : Vec3, spinorBasisInv ψ x * spinorBasisMat ψ x = 1) ∧
    (∀ x : Vec3, spinorBasisMat ψ x * spinorBasisInv ψ x = 1) ∧
    (∀ (j : Fin 3) (x : Vec3) (A r : Fin 8),
      pderiv3 j (fun y => spinorBasisInv ψ y A r) x =
        (spinorBasisInv ψ x * senWittenConnMat3 g0 k0 x j) A r) := by
  have hdΨ : ∀ (j : Fin 3) (x : Vec3) (r A : Fin 8),
      pderiv3 j (fun y => spinorBasisMat ψ y r A) x =
        -(senWittenConnMat3 g0 k0 x j * spinorBasisMat ψ x) r A := by
    intro j x r A
    have h0 := congrFun (hψ_cov A x j) r
    unfold senWittenCov3 pderivSpinor3 at h0
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct] at h0
    unfold spinorBasisMat
    simp only [Matrix.of_apply, Matrix.mul_apply]
    linarith
  have hQ_eq : ∀ x : Vec3, (spinorBasisMat ψ x)ᵀ * cliffE0 * spinorBasisMat ψ x = cliffE0 := by
    let Q : Vec3 → Matrix (Fin 8) (Fin 8) ℝ :=
      fun x => (spinorBasisMat ψ x)ᵀ * cliffE0 * spinorBasisMat ψ x
    have hQ_cd1 : ∀ A B : Fin 8, ContDiff ℝ 1 (fun y => Q y A B) := by
      intro A B
      have hexp : (fun y => Q y A B) = fun y =>
          ∑ r : Fin 8, ∑ s : Fin 8, ψ A y r * cliffE0 r s * ψ B y s := by
        ext y
        simp [Q, spinorBasisMat, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, mul_assoc]
      rw [hexp]
      exact ContDiff.sum fun r _ => ContDiff.sum fun s _ =>
        (((hψ_cd A r).of_le (by norm_num)).mul contDiff_const).mul
          ((hψ_cd B s).of_le (by norm_num))
    have hdQ_zero : ∀ (A B : Fin 8) (j : Fin 3) (x : Vec3),
        pderiv3 j (fun y => Q y A B) x = 0 := by
      intro A B j x
      let cE0 : Fin 8 → Fin 8 → ℝ := fun r s => cliffE0 r s
      have hexp : (fun y => Q y A B) = fun y =>
          ∑ r : Fin 8, ∑ s : Fin 8, (ψ A y r * cE0 r s) * ψ B y s := by
        ext y
        simp [Q, cE0, spinorBasisMat, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, mul_assoc]
      rw [hexp]
      have hdiff_ψ : ∀ C q : Fin 8, DifferentiableAt ℝ (fun y => ψ C y q) x :=
        fun C q => ((hψ_cd C q).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiable
          one_ne_zero x
      have hsum_outer := pderiv3_sum j (x := x) Finset.univ
        (f := fun r y => ∑ s : Fin 8, (ψ A y r * cE0 r s) * ψ B y s)
        (fun r _ => DifferentiableAt.fun_sum fun s _ => ((hdiff_ψ A r).mul_const _).fun_mul (hdiff_ψ B s))
      rw [hsum_outer]
      have hinner : ∀ r : Fin 8,
          pderiv3 j (fun y => ∑ s : Fin 8, (ψ A y r * cE0 r s) * ψ B y s) x =
            ∑ s : Fin 8,
              (pderiv3 j (fun y => spinorBasisMat ψ y r A) x * cliffE0 r s *
                spinorBasisMat ψ x s B +
               spinorBasisMat ψ x r A * cliffE0 r s *
                pderiv3 j (fun y => spinorBasisMat ψ y s B) x) := by
        intro r
        have hs1 := pderiv3_sum j (x := x) Finset.univ
          (f := fun s y => (ψ A y r * cE0 r s) * ψ B y s)
          (fun s _ => ((hdiff_ψ A r).mul_const _).fun_mul (hdiff_ψ B s))
        rw [hs1]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [pderiv3_mul j ((hdiff_ψ A r).mul_const _) (hdiff_ψ B s)]
        have hconst_r : pderiv3 j (fun y => ψ A y r * cE0 r s) x =
            pderiv3 j (fun y => ψ A y r) x * cliffE0 r s := by
          have h := pderiv3_const_mul j (cE0 r s) (hdiff_ψ A r)
          have hcomm : (fun y => cE0 r s * ψ A y r) = (fun y => ψ A y r * cE0 r s) := by
            ext y; ring
          rw [hcomm] at h
          rw [h]; dsimp [cE0]; ring
        rw [hconst_r]
        simp [spinorBasisMat, cE0]
      have hstep_in : (∑ r : Fin 8, pderiv3 j (fun y => ∑ s : Fin 8, (ψ A y r * cE0 r s) * ψ B y s) x) =
          ∑ r : Fin 8, ∑ s : Fin 8,
            (-(senWittenConnMat3 g0 k0 x j * spinorBasisMat ψ x) r A * cliffE0 r s *
              spinorBasisMat ψ x s B +
             spinorBasisMat ψ x r A * cliffE0 r s *
              -(senWittenConnMat3 g0 k0 x j * spinorBasisMat ψ x) s B) :=
        Finset.sum_congr rfl fun r _ => (hinner r).trans (Finset.sum_congr rfl fun s _ => by rw [hdΨ j x r A, hdΨ j x s B])
      rw [hstep_in]
      have hmat :
          (∑ r : Fin 8, ∑ s : Fin 8,
            (-(senWittenConnMat3 g0 k0 x j * spinorBasisMat ψ x) r A * cliffE0 r s *
              spinorBasisMat ψ x s B +
             spinorBasisMat ψ x r A * cliffE0 r s *
              -(senWittenConnMat3 g0 k0 x j * spinorBasisMat ψ x) s B)) =
          -(((spinorBasisMat ψ x)ᵀ *
              ((senWittenConnMat3 g0 k0 x j)ᵀ * cliffE0 +
                cliffE0 * senWittenConnMat3 g0 k0 x j) *
              spinorBasisMat ψ x) A B) := by
        simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [← Finset.sum_neg_distrib]
        -- Reassociate triple sums via commutativity of finite sums
        calc ∑ r : Fin 8, ∑ s : Fin 8,
              (-(∑ k : Fin 8, senWittenConnMat3 g0 k0 x j r k * spinorBasisMat ψ x k A) *
                  cliffE0 r s * spinorBasisMat ψ x s B +
                spinorBasisMat ψ x r A * cliffE0 r s *
                  -(∑ k : Fin 8, senWittenConnMat3 g0 k0 x j s k * spinorBasisMat ψ x k B))
            = (∑ r : Fin 8, ∑ s : Fin 8, ∑ k : Fin 8,
                -(spinorBasisMat ψ x k A * senWittenConnMat3 g0 k0 x j r k *
                  cliffE0 r s * spinorBasisMat ψ x s B)) +
              (∑ r : Fin 8, ∑ s : Fin 8, ∑ k : Fin 8,
                -(spinorBasisMat ψ x r A * cliffE0 r s *
                  senWittenConnMat3 g0 k0 x j s k * spinorBasisMat ψ x k B)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun s _ => ?_
              simp only [neg_mul, mul_neg, Finset.sum_mul, Finset.mul_sum,
                ← Finset.sum_neg_distrib]
              congr 1
              · refine Finset.sum_congr rfl fun k _ => by ring
              · refine Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ s : Fin 8, -(∑ k : Fin 8,
                spinorBasisMat ψ x k A *
                  ((∑ r : Fin 8, senWittenConnMat3 g0 k0 x j r k * cliffE0 r s) +
                   (∑ r : Fin 8, cliffE0 k r * senWittenConnMat3 g0 k0 x j r s)) *
                spinorBasisMat ψ x s B) := by
              -- Rename dummy indices `(r, s, k)` to `(r, s, k)` in term 1 and `(k, r, s)` in term 2
              have ht1 :
                  (∑ r : Fin 8, ∑ s : Fin 8, ∑ k : Fin 8,
                    -(spinorBasisMat ψ x k A * senWittenConnMat3 g0 k0 x j r k *
                      cliffE0 r s * spinorBasisMat ψ x s B)) =
                  ∑ s : Fin 8, ∑ k : Fin 8, ∑ r : Fin 8,
                    -(spinorBasisMat ψ x k A * senWittenConnMat3 g0 k0 x j r k *
                      cliffE0 r s * spinorBasisMat ψ x s B) := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
              have ht2 :
                  (∑ r : Fin 8, ∑ s : Fin 8, ∑ k : Fin 8,
                    -(spinorBasisMat ψ x r A * cliffE0 r s *
                      senWittenConnMat3 g0 k0 x j s k * spinorBasisMat ψ x k B)) =
                  ∑ s : Fin 8, ∑ k : Fin 8, ∑ r : Fin 8,
                    -(spinorBasisMat ψ x k A * cliffE0 k r *
                      senWittenConnMat3 g0 k0 x j r s * spinorBasisMat ψ x s B) :=
                (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
              rw [ht1, ht2, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [spinorBasisMat, Matrix.of_apply, add_mul, mul_add, Finset.mul_sum,
                Finset.sum_mul, neg_add, ← Finset.sum_neg_distrib]
              congr 1
              · exact Finset.sum_congr rfl fun r _ => by ring
              · exact Finset.sum_congr rfl fun r _ => by ring
      rw [hmat, senWittenConnMat3_cliffE0_skew g0 k0 x j]
      simp
    have hQ_const : ∀ (A B : Fin 8) (x : Vec3), Q x A B = Q 0 A B :=
      fun A B x => eq_const_of_pderiv3_zero (hQ_cd1 A B) (hdQ_zero A B) x
    have hQ0 : ∀ A B : Fin 8, Q 0 A B = cliffE0 A B := by
      intro A B
      let Δ : Fin 8 × Fin 8 → Vec3 → ℝ :=
        fun p x => ψ p.2 x p.1 - (Pi.single p.2 (1 : ℝ) : Spinor8) p.1
      have hΔ_L6 : ∀ p : Fin 8 × Fin 8, MemLp (Δ p) 6 volume :=
        fun p => hψ_L6 p.2 p.1
      have hdiff_zero : Q 0 A B - cliffE0 A B = 0 := by
        refine eq_zero_of_const_le_memLp_six_poly hΔ_L6 (C1 := 2) (C2 := 32)
          (by norm_num) (by norm_num) fun x => ?_
        rw [← hQ_const A B x]
        have hψ_split : ∀ (C r : Fin 8),
            spinorBasisMat ψ x r C = (if r = C then 1 else 0) + Δ (r, C) x := by
          intro C r
          dsimp only [spinorBasisMat, Matrix.of_apply, Δ]
          by_cases hrC : r = C <;> simp [hrC]
        have hE0_diag : ∀ r s : Fin 8,
            cliffE0 r s = if r = s then cliffE0 r r else 0 := by
          intro r s
          unfold cliffE0 cliffE0Z
          by_cases hrs : r = s <;> simp [hrs, RingHom.mapMatrix_apply, Matrix.map_apply]
        have hE0_abs : ∀ r : Fin 8, |cliffE0 r r| ≤ 1 := by
          intro r
          fin_cases r <;>
            simp [cliffE0, cliffE0Z, RingHom.mapMatrix_apply, Matrix.map_apply]
        have hexp :
            Q x A B - cliffE0 A B =
              cliffE0 B B * Δ (B, A) x +
              cliffE0 A A * Δ (A, B) x +
              ∑ r : Fin 8, cliffE0 r r * Δ (r, A) x * Δ (r, B) x := by
          have hQ_sum :
              Q x A B = ∑ r : Fin 8, cliffE0 r r *
                spinorBasisMat ψ x r A * spinorBasisMat ψ x r B := by
            dsimp only [Q]
            simp only [Matrix.mul_apply, Matrix.transpose_apply]
            refine Finset.sum_congr rfl fun s _ => ?_
            have hs : (∑ r : Fin 8, spinorBasisMat ψ x r A * cliffE0 r s) =
                spinorBasisMat ψ x s A * cliffE0 s s := by
              rw [Finset.sum_eq_single s]
              · intro r _ hrs; simp [hE0_diag r s, hrs]
              · intro h; exact absurd (Finset.mem_univ s) h
            rw [hs]; ring
          rw [hQ_sum, hE0_diag A B]
          simp_rw [hψ_split]
          have hlin_sum :
              (∑ r : Fin 8,
                cliffE0 r r * ((if r = A then 1 else 0) + Δ (r, A) x) *
                  ((if r = B then 1 else 0) + Δ (r, B) x)) =
              (if A = B then cliffE0 A A else 0) +
                cliffE0 B B * Δ (B, A) x +
                cliffE0 A A * Δ (A, B) x +
                ∑ r : Fin 8, cliffE0 r r * Δ (r, A) x * Δ (r, B) x := by
            calc ∑ r : Fin 8,
                  cliffE0 r r * ((if r = A then 1 else 0) + Δ (r, A) x) *
                    ((if r = B then 1 else 0) + Δ (r, B) x)
                = (∑ r : Fin 8, cliffE0 r r * (if r = A then 1 else 0) *
                    (if r = B then 1 else 0)) +
                  (∑ r : Fin 8, cliffE0 r r * Δ (r, A) x * (if r = B then 1 else 0)) +
                  (∑ r : Fin 8, cliffE0 r r * (if r = A then 1 else 0) * Δ (r, B) x) +
                  (∑ r : Fin 8, cliffE0 r r * Δ (r, A) x * Δ (r, B) x) := by
                  simp only [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun r _ => by ring
              _ = (if A = B then cliffE0 A A else 0) +
                    cliffE0 B B * Δ (B, A) x +
                    cliffE0 A A * Δ (A, B) x +
                    ∑ r : Fin 8, cliffE0 r r * Δ (r, A) x * Δ (r, B) x := by
                  congr 3
                  · rw [Finset.sum_eq_single A]
                    · by_cases hAB : A = B <;> simp [hAB]
                    · intro r _ hrA; simp [hrA]
                    · intro h; exact absurd (Finset.mem_univ A) h
                  · rw [Finset.sum_eq_single B]
                    · simp
                    · intro r _ hrB; simp [hrB]
                    · intro h; exact absurd (Finset.mem_univ B) h
                  · rw [Finset.sum_eq_single A]
                    · simp
                    · intro r _ hrA; simp [hrA]
                    · intro h; exact absurd (Finset.mem_univ A) h
          rw [hlin_sum]; ring
        rw [hexp]
        have habs_tri :
            |cliffE0 B B * Δ (B, A) x + cliffE0 A A * Δ (A, B) x +
              ∑ r : Fin 8, cliffE0 r r * Δ (r, A) x * Δ (r, B) x| ≤
            |Δ (B, A) x| + |Δ (A, B) x| +
              ∑ r : Fin 8, ((Δ (r, A) x) ^ 2 + (Δ (r, B) x) ^ 2) := by
          refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
          · refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
            · rw [abs_mul]; exact le_trans (mul_le_mul_of_nonneg_right (hE0_abs B) (abs_nonneg _))
                (by linarith)
            · rw [abs_mul]; exact le_trans (mul_le_mul_of_nonneg_right (hE0_abs A) (abs_nonneg _))
                (by linarith)
          · refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun r _ => ?_)
            rw [abs_mul, abs_mul]
            have h1 : |cliffE0 r r| * |Δ (r, A) x| * |Δ (r, B) x| ≤
                1 * |Δ (r, A) x| * |Δ (r, B) x| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hE0_abs r) (abs_nonneg _)) (abs_nonneg _)
            nlinarith [sq_nonneg (|Δ (r, A) x| - |Δ (r, B) x|),
              sq_abs (Δ (r, A) x), sq_abs (Δ (r, B) x)]
        have hBA_le : |Δ (B, A) x| ≤ ∑ p : Fin 8 × Fin 8, |Δ p x| :=
          Finset.single_le_sum (f := fun p : Fin 8 × Fin 8 => |Δ p x|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ (B, A))
        have hAB_le : |Δ (A, B) x| ≤ ∑ p : Fin 8 × Fin 8, |Δ p x| :=
          Finset.single_le_sum (f := fun p : Fin 8 × Fin 8 => |Δ p x|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ (A, B))
        have hquad_le :
            (∑ r : Fin 8, ((Δ (r, A) x) ^ 2 + (Δ (r, B) x) ^ 2)) ≤
              16 * ∑ p : Fin 8 × Fin 8, (Δ p x) ^ 2 := by
          have hr_le : ∀ r : Fin 8,
              (Δ (r, A) x) ^ 2 + (Δ (r, B) x) ^ 2 ≤
                2 * ∑ p : Fin 8 × Fin 8, (Δ p x) ^ 2 := fun r => by
            have h1 := Finset.single_le_sum (f := fun p : Fin 8 × Fin 8 => (Δ p x) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ (r, A))
            have h2 := Finset.single_le_sum (f := fun p : Fin 8 × Fin 8 => (Δ p x) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ (r, B))
            linarith
          calc ∑ r : Fin 8, ((Δ (r, A) x) ^ 2 + (Δ (r, B) x) ^ 2)
              ≤ ∑ _r : Fin 8, (2 * ∑ p : Fin 8 × Fin 8, (Δ p x) ^ 2) :=
                Finset.sum_le_sum fun r _ => hr_le r
            _ = 16 * ∑ p : Fin 8 × Fin 8, (Δ p x) ^ 2 := by simp; ring
        have hsq_nn : 0 ≤ ∑ p : Fin 8 × Fin 8, (Δ p x) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith
      linarith
    intro x
    ext A B
    rw [← hQ0 A B]
    exact hQ_const A B x
  have hE0_sq : cliffE0 * cliffE0 = 1 := by
    have h := congrArg ((Int.castRingHom ℝ).mapMatrix) cliffE0Z_sq
    simpa [cliffE0, map_mul, map_one] using h
  have hinv_left : ∀ x : Vec3, spinorBasisInv ψ x * spinorBasisMat ψ x = 1 := by
    intro x
    unfold spinorBasisInv
    calc cliffE0 * (spinorBasisMat ψ x)ᵀ * cliffE0 * spinorBasisMat ψ x
        = cliffE0 * ((spinorBasisMat ψ x)ᵀ * cliffE0 * spinorBasisMat ψ x) := by
          simp only [Matrix.mul_assoc]
      _ = cliffE0 * cliffE0 := by rw [hQ_eq x]
      _ = 1 := hE0_sq
  have hinv_right : ∀ x : Vec3, spinorBasisMat ψ x * spinorBasisInv ψ x = 1 :=
    fun x => mul_eq_one_comm.mp (hinv_left x)
  have hdΨ_inv : ∀ (j : Fin 3) (x : Vec3) (A r : Fin 8),
      pderiv3 j (fun y => spinorBasisInv ψ y A r) x =
        (spinorBasisInv ψ x * senWittenConnMat3 g0 k0 x j) A r := by
    intro j x A r
    let cE0 : Fin 8 → Fin 8 → ℝ := fun p q => cliffE0 p q
    have hexp : (fun y => spinorBasisInv ψ y A r) = fun y =>
        ∑ p : Fin 8, ∑ q : Fin 8, (cE0 A p * cE0 q r) * spinorBasisMat ψ y q p := by
      ext y
      simp only [spinorBasisInv, cE0, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [hexp]
    have hdiff_Ψ : ∀ q p : Fin 8, DifferentiableAt ℝ (fun y => spinorBasisMat ψ y q p) x :=
      fun q p => ((hψ_cd p q).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiable
        one_ne_zero x
    have hsum1 := pderiv3_sum j (x := x) Finset.univ
      (f := fun p y => ∑ q : Fin 8, (cE0 A p * cE0 q r) * spinorBasisMat ψ y q p)
      (fun p _ => DifferentiableAt.fun_sum fun q _ => (hdiff_Ψ q p).const_mul _)
    rw [hsum1]
    have hp : ∀ p : Fin 8,
        pderiv3 j (fun y => ∑ q : Fin 8, (cE0 A p * cE0 q r) * spinorBasisMat ψ y q p) x =
          ∑ q : Fin 8,
            cliffE0 A p * (-(senWittenConnMat3 g0 k0 x j * spinorBasisMat ψ x) q p) *
              cliffE0 q r := by
      intro p
      have hsum2 := pderiv3_sum j (x := x) Finset.univ
        (f := fun q y => (cE0 A p * cE0 q r) * spinorBasisMat ψ y q p)
        (fun q _ => (hdiff_Ψ q p).const_mul _)
      rw [hsum2]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [pderiv3_const_mul j _ (hdiff_Ψ q p), hdΨ j x q p]
      dsimp [cE0]; ring
    have hstep_p : (∑ p : Fin 8, pderiv3 j (fun y => ∑ q : Fin 8, (cE0 A p * cE0 q r) * spinorBasisMat ψ y q p) x) =
        ∑ p : Fin 8, ∑ q : Fin 8,
          cliffE0 A p * (-(senWittenConnMat3 g0 k0 x j * spinorBasisMat ψ x) q p) * cliffE0 q r :=
      Finset.sum_congr rfl fun p _ => hp p
    rw [hstep_p]
    -- Recognize `(cliffE0 * (M_j * Ψ_mat)ᵀ * cliffE0)`? Wait: `-cliffE0 * Ψ_matᵀ * M_jᵀ * cliffE0`!
    -- Wait: let's check `M_jᵀ * cliffE0 = -cliffE0 * M_j` from `senWittenConnMat3_cliffE0_skew`!
    have hskew : (senWittenConnMat3 g0 k0 x j)ᵀ * cliffE0 =
        -cliffE0 * senWittenConnMat3 g0 k0 x j := by
      have h := senWittenConnMat3_cliffE0_skew g0 k0 x j
      calc (senWittenConnMat3 g0 k0 x j)ᵀ * cliffE0
          = ((senWittenConnMat3 g0 k0 x j)ᵀ * cliffE0 +
              cliffE0 * senWittenConnMat3 g0 k0 x j) -
            cliffE0 * senWittenConnMat3 g0 k0 x j := by abel
        _ = -cliffE0 * senWittenConnMat3 g0 k0 x j := by rw [h, zero_sub, Matrix.neg_mul]
    have hmat_eq :
        cliffE0 * (-(senWittenConnMat3 g0 k0 x j * spinorBasisMat ψ x))ᵀ * cliffE0 =
          spinorBasisInv ψ x * senWittenConnMat3 g0 k0 x j := by
      rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.mul_neg, Matrix.neg_mul]
      calc -(cliffE0 * ((spinorBasisMat ψ x)ᵀ * (senWittenConnMat3 g0 k0 x j)ᵀ) * cliffE0)
          = -(cliffE0 * (spinorBasisMat ψ x)ᵀ * ((senWittenConnMat3 g0 k0 x j)ᵀ * cliffE0)) := by
            simp only [Matrix.mul_assoc]
        _ = -(cliffE0 * (spinorBasisMat ψ x)ᵀ * (-cliffE0 * senWittenConnMat3 g0 k0 x j)) := by
            rw [hskew]
        _ = spinorBasisInv ψ x * senWittenConnMat3 g0 k0 x j := by
            unfold spinorBasisInv
            simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rw [← hmat_eq]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  exact ⟨hdΨ, hQ_eq, hinv_left, hinv_right, hdΨ_inv⟩

private lemma cliffVec4Z_entry_abs_le_one :
    ∀ (μ : Fin 4) (r s : Fin 8), |cliffVec4Z μ r s| ≤ 1 := by
  decide

private lemma cliffVec4_entry_abs_le_one (μ : Fin 4) (r s : Fin 8) :
    |cliffVec4 μ r s| ≤ 1 := by
  have h := cliffVec4Z_entry_abs_le_one μ r s
  have hcast : ((|cliffVec4Z μ r s| : ℤ) : ℝ) ≤ (1 : ℝ) := by exact_mod_cast h
  simpa [cliffVec4, RingHom.mapMatrix_apply, Matrix.map_apply, Int.cast_abs] using hcast

private lemma projCliff4_entry_abs_le (X : Matrix (Fin 8) (Fin 8) ℝ) (r s : Fin 8) :
    |projCliff4 X r s| ≤ (1 / 2 : ℝ) * ∑ p : Fin 8, ∑ q : Fin 8, |X p q| := by
  unfold projCliff4
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
  have hsum :
      |∑ μ : Fin 4, Matrix.trace ((cliffVec4 μ)ᵀ * X) * cliffVec4 μ r s| ≤
        4 * ∑ p : Fin 8, ∑ q : Fin 8, |X p q| := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hμ_le : ∀ μ : Fin 4,
        |Matrix.trace ((cliffVec4 μ)ᵀ * X) * cliffVec4 μ r s| ≤
          ∑ p : Fin 8, ∑ q : Fin 8, |X p q| := by
      intro μ
      rw [abs_mul]
      have h1 : |Matrix.trace ((cliffVec4 μ)ᵀ * X)| ≤
          ∑ p : Fin 8, ∑ q : Fin 8, |X p q| := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun p q : Fin 8 => |X p q|)]
        refine Finset.sum_le_sum fun q _ => ?_
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
        rw [abs_mul]
        exact le_trans (mul_le_mul_of_nonneg_right (cliffVec4_entry_abs_le_one μ p q)
          (abs_nonneg _)) (by linarith)
      calc |Matrix.trace ((cliffVec4 μ)ᵀ * X)| * |cliffVec4 μ r s|
          ≤ |Matrix.trace ((cliffVec4 μ)ᵀ * X)| * 1 :=
            mul_le_mul_of_nonneg_left (cliffVec4_entry_abs_le_one μ r s) (abs_nonneg _)
        _ = |Matrix.trace ((cliffVec4 μ)ᵀ * X)| := mul_one _
        _ ≤ ∑ p : Fin 8, ∑ q : Fin 8, |X p q| := h1
    calc ∑ μ : Fin 4, |Matrix.trace ((cliffVec4 μ)ᵀ * X) * cliffVec4 μ r s|
        ≤ ∑ _μ : Fin 4, (∑ p : Fin 8, ∑ q : Fin 8, |X p q|) :=
          Finset.sum_le_sum fun μ _ => hμ_le μ
      _ = 4 * ∑ p : Fin 8, ∑ q : Fin 8, |X p q| := by simp
  linarith

private lemma gronwall_comm_matrix8_ray
    {g0 k0 : Sym2Field3}
    (hM_cont : ∀ (j : Fin 3) (r s : Fin 8), Continuous (fun y => senWittenConnMat3 g0 k0 y j r s))
    {R : Vec3 → Matrix (Fin 8) (Fin 8) ℝ}
    (hR_cd1 : ∀ r c : Fin 8, ContDiff ℝ 1 (fun y => R y r c))
    (hR_pde : ∀ (j : Fin 3) (y : Vec3) (r c : Fin 8),
      pderiv3 j (fun w => R w r c) y =
        -(senWittenConnMat3 g0 k0 y j * R y - R y * senWittenConnMat3 g0 k0 y j) r c)
    (x z : Vec3) (hz : ‖z‖ ≤ 1) {T : ℝ} (hT : 0 ≤ T) (r0 c0 : Fin 8) :
    |R x r0 c0| ≤
      Real.exp (16 * ∫ s in (0 : ℝ)..T, connNorm3 g0 k0 (x + s • z)) *
        (∑ p : Fin 8 × Fin 8, |R (x + T • z) p.1 p.2|) := by
  have hz_coord : ∀ j : Fin 3, |z j| ≤ 1 := fun j =>
    le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z j) hz
  obtain ⟨cfn, hcfn⟩ : ∃ cfn : Vec3 → ℝ, cfn = connNorm3 g0 k0 := ⟨_, rfl⟩
  have hfM_cont : Continuous cfn := by
    rw [hcfn]
    exact continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun r _ =>
      continuous_finsetSum _ fun s _ => (hM_cont j r s).abs
  rw [← hcfn]
  let γ : ℝ → Vec3 := fun τ => x + (T - τ) • z
  have hγ_deriv : ∀ τ : ℝ, HasDerivAt γ (-z) τ := fun τ => by
    have h1 : HasDerivAt (fun t : ℝ => T - t) (-1 : ℝ) τ := by
      convert (hasDerivAt_const τ T).sub (hasDerivAt_id' τ) using 1
      norm_num
    have h2 : HasDerivAt (fun t : ℝ => (T - t) • z) (-z) τ := by
      convert h1.smul_const z using 1
      simp
    exact h2.const_add x
  have hγ_cont : Continuous γ :=
    continuous_const.add ((continuous_const.sub continuous_id).smul continuous_const)
  let u : Fin 8 × Fin 8 → ℝ → ℝ := fun p τ => R (γ τ) p.1 p.2
  let u' : Fin 8 × Fin 8 → ℝ → ℝ := fun p τ =>
    -∑ j : Fin 3, z j * pderiv3 j (fun y => R y p.1 p.2) (γ τ)
  have hu_deriv : ∀ (p : Fin 8 × Fin 8) (τ : ℝ), HasDerivAt (u p) (u' p τ) τ := fun p τ => by
    have hdiff : DifferentiableAt ℝ (fun y => R y p.1 p.2) (γ τ) :=
      (hR_cd1 p.1 p.2).differentiable one_ne_zero (γ τ)
    have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt τ (hγ_deriv τ)
    have heq : fderiv ℝ (fun y => R y p.1 p.2) (γ τ) (-z) = u' p τ := by
      rw [map_neg, fderiv_apply_eq_sum_pderiv3 z]
    rwa [heq] at hcomp
  let kfn : ℝ → ℝ := fun τ => 16 * cfn (γ τ)
  have hk_cont : Continuous kfn := continuous_const.mul (hfM_cont.comp hγ_cont)
  let A : ℝ → ℝ := fun τ => ∫ s in (0 : ℝ)..τ, kfn s
  have hA_deriv : ∀ τ : ℝ, HasDerivAt A (kfn τ) τ := fun τ =>
    intervalIntegral.integral_hasDerivAt_right
      (hk_cont.intervalIntegrable 0 τ)
      (hk_cont.stronglyMeasurableAtFilter volume (nhds τ))
      hk_cont.continuousAt
  obtain ⟨S0, hS0_eq⟩ : ∃ S0 : ℝ, S0 = ∑ p : Fin 8 × Fin 8, |R (x + T • z) p.1 p.2| :=
    ⟨_, rfl⟩
  have hS0_nn : 0 ≤ S0 := by
    rw [hS0_eq]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [← hS0_eq]
  have h_delta : ∀ {δ : ℝ}, 0 < δ →
      |R x r0 c0| ≤ Real.exp (A T) * (δ + S0) := by
    intro δ hδ
    obtain ⟨Su, hSu⟩ :
        ∃ Su : ℝ → ℝ, Su = fun t => ∑ p : Fin 8 × Fin 8, (u p t) ^ 2 := ⟨_, rfl⟩
    obtain ⟨Su', hSu'⟩ :
        ∃ Su' : ℝ → ℝ, Su' = fun t => ∑ p : Fin 8 × Fin 8, u p t * u' p t := ⟨_, rfl⟩
    have hSu_nn : ∀ τ : ℝ, 0 ≤ Su τ := fun τ => by
      rw [congrFun hSu τ]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hSu_deriv : ∀ τ : ℝ, HasDerivAt Su (2 * Su' τ) τ := fun τ => by
      have hup2 : ∀ p : Fin 8 × Fin 8,
          HasDerivAt (fun t : ℝ => (u p t) ^ 2) (2 * (u p τ * u' p τ)) τ := by
        intro p
        have hd : HasDerivAt (fun t : ℝ => (u p t) ^ 2)
            ((2 : ℕ) * u p τ ^ (2 - 1) * u' p τ) τ := (hu_deriv p τ).pow 2
        have heq : (2 : ℕ) * u p τ ^ (2 - 1) * u' p τ = 2 * (u p τ * u' p τ) := by
          push_cast; ring
        rwa [heq] at hd
      have hsum := HasDerivAt.fun_sum fun p (_ : p ∈ (Finset.univ : Finset (Fin 8 × Fin 8))) =>
        hup2 p
      rw [← hSu, ← Finset.mul_sum, ← congrFun hSu' τ] at hsum
      exact hsum
    let Ssq : ℝ → ℝ := fun τ => δ ^ 2 + Su τ
    have hSsq_pos : ∀ τ : ℝ, 0 < Ssq τ := fun τ =>
      add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (hSu_nn τ)
    let E : ℝ → ℝ := fun τ => Real.sqrt (Ssq τ)
    have hE_pos : ∀ τ : ℝ, 0 < E τ := fun τ => Real.sqrt_pos.mpr (hSsq_pos τ)
    have hu_le_E : ∀ (p : Fin 8 × Fin 8) (τ : ℝ), |u p τ| ≤ E τ := fun p τ => by
      rw [← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      have h1 : (u p τ) ^ 2 ≤ Su τ := by
        rw [congrFun hSu τ]
        exact Finset.single_le_sum (f := fun q : Fin 8 × Fin 8 => (u q τ) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ p)
      dsimp only [Ssq]; linarith [sq_pos_of_pos hδ]
    let E' : ℝ → ℝ := fun τ => Su' τ / E τ
    have hE_deriv : ∀ τ : ℝ, HasDerivAt E (E' τ) τ := fun τ => by
      have hS_d : HasDerivAt Ssq (2 * Su' τ) τ := by
        have hd := (hasDerivAt_const τ (δ ^ 2)).fun_add (hSu_deriv τ)
        rwa [zero_add] at hd
      have hsq := hS_d.sqrt (ne_of_gt (hSsq_pos τ))
      have heq : (2 * Su' τ) / (2 * Real.sqrt (Ssq τ)) = E' τ :=
        mul_div_mul_left _ _ two_ne_zero
      rwa [heq] at hsq
    have hE'_bd : ∀ τ : ℝ, E' τ - kfn τ * E τ ≤ 0 := by
      intro τ
      have hnum : Su' τ ≤ E τ * ∑ p : Fin 8 × Fin 8, |u' p τ| := by
        rw [congrFun hSu' τ, Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ => ?_
        calc u p τ * u' p τ ≤ |u p τ * u' p τ| := le_abs_self _
          _ = |u p τ| * |u' p τ| := abs_mul _ _
          _ ≤ E τ * |u' p τ| := mul_le_mul_of_nonneg_right (hu_le_E p τ) (abs_nonneg _)
      have hdiv : E' τ ≤ ∑ p : Fin 8 × Fin 8, |u' p τ| := by
        dsimp only [E']
        rw [div_le_iff₀ (hE_pos τ), mul_comm]
        exact hnum
      have hsum_u' : (∑ p : Fin 8 × Fin 8, |u' p τ|) ≤ kfn τ * E τ := by
        have hp_bd : ∀ r c : Fin 8,
            |u' (r, c) τ| ≤
              E τ * ∑ j : Fin 3,
                ((∑ k : Fin 8, |senWittenConnMat3 g0 k0 (γ τ) j r k|) +
                 (∑ k : Fin 8, |senWittenConnMat3 g0 k0 (γ τ) j k c|)) := by
          intro r c
          dsimp only [u']
          rw [abs_neg]
          have h1 : |∑ j : Fin 3, z j * pderiv3 j (fun y => R y r c) (γ τ)| ≤
              ∑ j : Fin 3, |pderiv3 j (fun y => R y r c) (γ τ)| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
            rw [abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg _) (hz_coord j)
          rw [Finset.mul_sum]
          refine le_trans h1 (Finset.sum_le_sum fun j _ => ?_)
          rw [hR_pde j (γ τ) r c, abs_neg]
          simp only [Matrix.sub_apply, Matrix.mul_apply]
          refine le_trans (abs_sub _ _) ?_
          rw [mul_add, Finset.mul_sum, Finset.mul_sum]
          refine add_le_add ?_ ?_
          · refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
            rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hu_le_E (k, c) τ) (abs_nonneg _)
          · refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hu_le_E (r, k) τ) (abs_nonneg _)
        rw [Fintype.sum_prod_type]
        calc ∑ r : Fin 8, ∑ c : Fin 8, |u' (r, c) τ|
            ≤ ∑ r : Fin 8, ∑ c : Fin 8,
                (E τ * ∑ j : Fin 3,
                  ((∑ k : Fin 8, |senWittenConnMat3 g0 k0 (γ τ) j r k|) +
                   (∑ k : Fin 8, |senWittenConnMat3 g0 k0 (γ τ) j k c|))) :=
              Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun c _ => hp_bd r c
          _ = kfn τ * E τ := by
              obtain ⟨M_abs, hM_abs⟩ :
                  ∃ M_abs : Fin 3 → Fin 8 → Fin 8 → ℝ,
                    M_abs = fun j r k => |senWittenConnMat3 g0 k0 (γ τ) j r k| := ⟨_, rfl⟩
              have hconn_eq : cfn (γ τ) =
                  ∑ j : Fin 3, ∑ r : Fin 8, ∑ k : Fin 8, M_abs j r k := by
                rw [hcfn, hM_abs]; rfl
              dsimp only [kfn]
              rw [hconn_eq]
              simp_rw [← congrFun (congrFun (congrFun hM_abs _) _) _]
              simp only [← Finset.mul_sum, Finset.sum_add_distrib]
              have hs1 :
                  (∑ r : Fin 8, ∑ _c : Fin 8, ∑ j : Fin 3, ∑ k : Fin 8, M_abs j r k) =
                  8 * ∑ j : Fin 3, ∑ r : Fin 8, ∑ k : Fin 8, M_abs j r k := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul, Nat.cast_ofNat]
                rw [← Finset.mul_sum]
                congr 1
                rw [Finset.sum_comm]
              have hs2 :
                  (∑ _r : Fin 8, ∑ c : Fin 8, ∑ j : Fin 3, ∑ k : Fin 8, M_abs j k c) =
                  8 * ∑ j : Fin 3, ∑ r : Fin 8, ∑ k : Fin 8, M_abs j r k := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul, Nat.cast_ofNat]
                congr 1
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_comm]
              rw [hs1, hs2]
              ring
      exact sub_nonpos.mpr (le_trans hdiv hsum_u')
    let F_damp : ℝ → ℝ := fun τ => Real.exp (-A τ) * E τ
    have hF_deriv : ∀ τ : ℝ,
        HasDerivAt F_damp (Real.exp (-A τ) * (E' τ - kfn τ * E τ)) τ := by
      intro τ
      have hexp_d : HasDerivAt (fun t : ℝ => Real.exp (-A t))
          (Real.exp (-A τ) * (-kfn τ)) τ := ((hA_deriv τ).neg).exp
      have hprod := hexp_d.mul (hE_deriv τ)
      have hprod_eq :
          Real.exp (-A τ) * (-kfn τ) * E τ + Real.exp (-A τ) * E' τ =
            Real.exp (-A τ) * (E' τ - kfn τ * E τ) := by ring
      rwa [hprod_eq] at hprod
    have hanti : AntitoneOn F_damp (Icc (0 : ℝ) T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) ?_ ?_ ?_
      · exact (continuous_iff_continuousAt.mpr fun τ => (hF_deriv τ).continuousAt).continuousOn
      · intro τ hτ; exact (hF_deriv τ).differentiableAt.differentiableWithinAt
      · intro τ hτ
        rw [interior_Icc] at hτ
        rw [(hF_deriv τ).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (hE'_bd τ)
    have hFT_le_F0 : F_damp T ≤ F_damp 0 :=
      hanti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
    have hA0 : A 0 = 0 := by simp [A]
    have hF0_eq : F_damp 0 = E 0 := by simp [F_damp, hA0]
    have hET_le : E T ≤ Real.exp (A T) * E 0 := by
      have hmul := mul_le_mul_of_nonneg_left hFT_le_F0 (le_of_lt (Real.exp_pos (A T)))
      rw [hF0_eq] at hmul
      have hcancel : Real.exp (A T) * (Real.exp (-A T) * E T) = E T := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      dsimp only [F_damp] at hmul
      rwa [hcancel] at hmul
    have hE0_le : E 0 ≤ δ + S0 := by
      have hRHS_nn : 0 ≤ δ + S0 := add_nonneg (le_of_lt hδ) hS0_nn
      rw [← Real.sqrt_sq hRHS_nn]
      refine Real.sqrt_le_sqrt ?_
      dsimp only [Ssq]
      rw [congrFun hSu 0]
      dsimp only [u, γ]
      simp only [sub_zero]
      have hsum_sq_le :
          (∑ p : Fin 8 × Fin 8, (R (x + T • z) p.1 p.2) ^ 2) ≤ S0 ^ 2 := by
        rw [hS0_eq]
        have h1 : (∑ p : Fin 8 × Fin 8, (R (x + T • z) p.1 p.2) ^ 2) =
            ∑ p : Fin 8 × Fin 8, |R (x + T • z) p.1 p.2| ^ 2 :=
          Finset.sum_congr rfl fun _ _ => (sq_abs _).symm
        rw [h1]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
      have hcross : 0 ≤ 2 * δ * S0 := mul_nonneg (by positivity) hS0_nn
      linarith [show (δ + S0) ^ 2 = δ ^ 2 + S0 ^ 2 + 2 * δ * S0 by ring]
    have hRx_le_ET : |R x r0 c0| ≤ E T := by
      have h := hu_le_E (r0, c0) T
      simpa [u, γ] using h
    exact le_trans hRx_le_ET (le_trans hET_le
      (mul_le_mul_of_nonneg_left hE0_le (le_of_lt (Real.exp_pos _))))
  have hAT_eq : A T = 16 * ∫ s in (0 : ℝ)..T, cfn (x + s • z) := by
    dsimp only [A, kfn, γ]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun s : ℝ => cfn (x + s • z)) T (a := (0 : ℝ)) (b := T)
    rw [sub_self, sub_zero] at hsub
    exact hsub
  rw [hAT_eq] at h_delta
  obtain ⟨EA, hEA_eq⟩ :
      ∃ EA : ℝ, EA = Real.exp (16 * ∫ s in (0 : ℝ)..T, cfn (x + s • z)) := ⟨_, rfl⟩
  have hEA_pos : 0 < EA := by rw [hEA_eq]; exact Real.exp_pos _
  rw [← hEA_eq] at h_delta ⊢
  by_contra hlt
  rw [not_le] at hlt
  have hdiff_pos : 0 < |R x r0 c0| - EA * S0 := sub_pos.mpr hlt
  let δ : ℝ := (|R x r0 c0| - EA * S0) / (2 * EA)
  have hδ_pos : 0 < δ := div_pos hdiff_pos (mul_pos zero_lt_two hEA_pos)
  have hbd := h_delta hδ_pos
  have hmul_δ : EA * δ = (|R x r0 c0| - EA * S0) / 2 := by
    dsimp only [δ]
    field_simp [ne_of_gt hEA_pos]
  rw [mul_add, hmul_δ] at hbd
  have hlt2 : (|R x r0 c0| - EA * S0) / 2 + EA * S0 < |R x r0 c0| := by linarith
  exact lt_irrefl _ (lt_of_le_of_lt hbd hlt2)

private lemma projCliff4_pderiv3 (j : Fin 3) {F : Vec3 → Matrix (Fin 8) (Fin 8) ℝ} {x : Vec3}
    (hF : ∀ p q : Fin 8, DifferentiableAt ℝ (fun y => F y p q) x) (r c : Fin 8) :
    pderiv3 j (fun y => projCliff4 (F y) r c) x =
      projCliff4 (Matrix.of fun p q => pderiv3 j (fun y => F y p q) x) r c := by
  let cV : Fin 4 → Fin 8 → Fin 8 → ℝ := fun μ p q => cliffVec4 μ p q
  have hexp : (fun y => projCliff4 (F y) r c) = fun y =>
      ∑ μ : Fin 4, ∑ q : Fin 8, ∑ p : Fin 8,
        ((1 / 8 : ℝ) * cV μ p q * cV μ r c) * F y p q := by
    ext y
    unfold projCliff4
    simp only [cV, Matrix.smul_apply, Matrix.sum_apply, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun μ _ =>
      Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
  rw [hexp]
  have hs1 := pderiv3_sum j (x := x) Finset.univ
    (f := fun μ y => ∑ q : Fin 8, ∑ p : Fin 8,
      ((1 / 8 : ℝ) * cV μ p q * cV μ r c) * F y p q)
    (fun μ _ => DifferentiableAt.fun_sum fun q _ =>
      DifferentiableAt.fun_sum fun p _ => (hF p q).const_mul _)
  rw [hs1]
  have hμ : ∀ μ : Fin 4,
      pderiv3 j (fun y => ∑ q : Fin 8, ∑ p : Fin 8,
        ((1 / 8 : ℝ) * cV μ p q * cV μ r c) * F y p q) x =
      ∑ q : Fin 8, ∑ p : Fin 8,
        ((1 / 8 : ℝ) * cV μ p q * cV μ r c) * pderiv3 j (fun y => F y p q) x := by
    intro μ
    have hs2 := pderiv3_sum j (x := x) Finset.univ
      (f := fun q y => ∑ p : Fin 8, ((1 / 8 : ℝ) * cV μ p q * cV μ r c) * F y p q)
      (fun q _ => DifferentiableAt.fun_sum fun p _ => (hF p q).const_mul _)
    rw [hs2]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hs3 := pderiv3_sum j (x := x) Finset.univ
      (f := fun p y => ((1 / 8 : ℝ) * cV μ p q * cV μ r c) * F y p q)
      (fun p _ => (hF p q).const_mul _)
    rw [hs3]
    refine Finset.sum_congr rfl fun p _ => pderiv3_const_mul j _ (hF p q)
  have hstep :
      (∑ μ : Fin 4, pderiv3 j (fun y => ∑ q : Fin 8, ∑ p : Fin 8,
        ((1 / 8 : ℝ) * cV μ p q * cV μ r c) * F y p q) x) =
      ∑ μ : Fin 4, ∑ q : Fin 8, ∑ p : Fin 8,
        ((1 / 8 : ℝ) * cV μ p q * cV μ r c) * pderiv3 j (fun y => F y p q) x :=
    Finset.sum_congr rfl fun μ _ => hμ μ
  rw [hstep]
  unfold projCliff4
  simp only [cV, Matrix.smul_apply, Matrix.sum_apply, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun μ _ =>
    Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring

theorem spinorBasisMat_conj_eq_projCliff4
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => k0 x i j))
    (hpos : IsRiemannianMetric3 g0 Set.univ)
    (hh_c0 : ∀ i j : Fin 3,
      Tendsto (fun x : Vec3 => g0 x i j - euclidMetric3 x i j) (cocompact Vec3) (nhds 0))
    (hdh_L2 : ∀ a i j : Fin 3,
      MemLp (pderiv3 a (fun x => g0 x i j)) 2 (volume : Measure Vec3))
    (hdh_L3 : ∀ a i j : Fin 3,
      MemLp (pderiv3 a (fun x => g0 x i j)) 3 (volume : Measure Vec3))
    (hk_L2 : ∀ i j : Fin 3, MemLp (fun x : Vec3 => k0 x i j) 2 (volume : Measure Vec3))
    (hk_L3 : ∀ i j : Fin 3, MemLp (fun x : Vec3 => k0 x i j) 3 (volume : Measure Vec3))
    {ψ : Fin 8 → SpinorField3}
    (hψ_cd : ∀ A r : Fin 8, ContDiff ℝ 3 (fun x : Vec3 => ψ A x r))
    (hψ_L6 : ∀ A r : Fin 8,
      MemLp (fun x : Vec3 => ψ A x r - (Pi.single A (1 : ℝ) : Spinor8) r) 6
        (volume : Measure Vec3))
    (hψ_cov : ∀ (A : Fin 8) (x : Vec3) (j : Fin 3), senWittenCov3 g0 k0 (ψ A) x j = 0)
    (μ : Fin 4) (x : Vec3) :
    projCliff4 (spinorBasisMat ψ x * cliffVec4 μ * spinorBasisInv ψ x) =
      spinorBasisMat ψ x * cliffVec4 μ * spinorBasisInv ψ x := by
  obtain ⟨hcd_M, hLp_M⟩ :=
    senWittenConnMat3_smooth_and_Lp hg_smooth hk_smooth hpos hh_c0 hdh_L2 hdh_L3 hk_L2 hk_L3
  obtain ⟨hdΨ, _, _, _, hdΨ_inv⟩ := spinorBasisMat_cliffE0_ortho hψ_cd hψ_L6 hψ_cov
  let U : Vec3 → Matrix (Fin 8) (Fin 8) ℝ :=
    fun y => spinorBasisMat ψ y * cliffVec4 μ * spinorBasisInv ψ y
  let R : Vec3 → Matrix (Fin 8) (Fin 8) ℝ :=
    fun y => U y - projCliff4 (U y)
  have hΨ_cd1 : ∀ r A : Fin 8, ContDiff ℝ 1 (fun y => spinorBasisMat ψ y r A) :=
    fun r A => (hψ_cd A r).of_le (by norm_num)
  have hΨinv_cd1 : ∀ A r : Fin 8, ContDiff ℝ 1 (fun y => spinorBasisInv ψ y A r) := by
    intro A r
    let cE0 : Fin 8 → Fin 8 → ℝ := fun p q => cliffE0 p q
    have hexp : (fun y => spinorBasisInv ψ y A r) = fun y =>
        ∑ p : Fin 8, ∑ q : Fin 8, (cE0 A p * cE0 q r) * ψ p y q := by
      ext y
      simp only [spinorBasisInv, spinorBasisMat, cE0, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [hexp]
    exact ContDiff.sum fun p _ => ContDiff.sum fun q _ =>
      contDiff_const.mul ((hψ_cd p q).of_le (by norm_num))
  have hU_cd1 : ∀ r c : Fin 8, ContDiff ℝ 1 (fun y => U y r c) := by
    intro r c
    let cV : Fin 8 → Fin 8 → ℝ := fun p q => cliffVec4 μ p q
    have hexp : (fun y => U y r c) = fun y =>
        ∑ p : Fin 8, ∑ q : Fin 8,
          (spinorBasisMat ψ y r p * cV p q) * spinorBasisInv ψ y q c := by
      ext y
      simp only [U, cV, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hexp]
    exact ContDiff.sum fun p _ => ContDiff.sum fun q _ =>
      ((hΨ_cd1 r p).mul contDiff_const).mul (hΨinv_cd1 q c)
  have hR_cd1 : ∀ r c : Fin 8, ContDiff ℝ 1 (fun y => R y r c) := by
    intro r c
    let cV : Fin 4 → Fin 8 → Fin 8 → ℝ := fun ν p q => cliffVec4 ν p q
    have hproj_cd1 : ContDiff ℝ 1 (fun y => projCliff4 (U y) r c) := by
      have hexp : (fun y => projCliff4 (U y) r c) = fun y =>
          ∑ ν : Fin 4, ∑ q : Fin 8, ∑ p : Fin 8,
            ((1 / 8 : ℝ) * cV ν p q * cV ν r c) * U y p q := by
        ext y
        unfold projCliff4
        simp only [cV, Matrix.smul_apply, Matrix.sum_apply, Matrix.trace, Matrix.diag,
          Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun ν _ =>
          Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
      rw [hexp]
      exact ContDiff.sum fun ν _ => ContDiff.sum fun q _ => ContDiff.sum fun p _ =>
        contDiff_const.mul (hU_cd1 p q)
    exact (hU_cd1 r c).sub hproj_cd1
  have hdU : ∀ (j : Fin 3) (y : Vec3) (r c : Fin 8),
      pderiv3 j (fun w => U w r c) y =
        -(senWittenConnMat3 g0 k0 y j * U y - U y * senWittenConnMat3 g0 k0 y j) r c := by
    intro j y r c
    let cV : Fin 8 → Fin 8 → ℝ := fun p q => cliffVec4 μ p q
    have hexp : (fun w => U w r c) = fun w =>
        ∑ p : Fin 8, ∑ q : Fin 8,
          (cV p q * spinorBasisMat ψ w r p) * spinorBasisInv ψ w q c := by
      ext w
      simp only [U, cV, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [hexp]
    have hd_Ψ : ∀ a b : Fin 8, DifferentiableAt ℝ (fun w => spinorBasisMat ψ w a b) y :=
      fun a b => (hΨ_cd1 a b).differentiable one_ne_zero y
    have hd_Ψi : ∀ a b : Fin 8, DifferentiableAt ℝ (fun w => spinorBasisInv ψ w a b) y :=
      fun a b => (hΨinv_cd1 a b).differentiable one_ne_zero y
    have hs1 := pderiv3_sum j (x := y) Finset.univ
      (f := fun p w => ∑ q : Fin 8, (cV p q * spinorBasisMat ψ w r p) * spinorBasisInv ψ w q c)
      (fun p _ => DifferentiableAt.fun_sum fun q _ =>
        ((hd_Ψ r p).const_mul _).fun_mul (hd_Ψi q c))
    rw [hs1]
    have hp : ∀ p : Fin 8,
        pderiv3 j (fun w => ∑ q : Fin 8,
          (cV p q * spinorBasisMat ψ w r p) * spinorBasisInv ψ w q c) y =
        ∑ q : Fin 8,
          (-(senWittenConnMat3 g0 k0 y j * spinorBasisMat ψ y) r p * cliffVec4 μ p q *
              spinorBasisInv ψ y q c +
           spinorBasisMat ψ y r p * cliffVec4 μ p q *
              (spinorBasisInv ψ y * senWittenConnMat3 g0 k0 y j) q c) := by
      intro p
      have hs2 := pderiv3_sum j (x := y) Finset.univ
        (f := fun q w => (cV p q * spinorBasisMat ψ w r p) * spinorBasisInv ψ w q c)
        (fun q _ => ((hd_Ψ r p).const_mul _).fun_mul (hd_Ψi q c))
      rw [hs2]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [pderiv3_mul j ((hd_Ψ r p).const_mul _) (hd_Ψi q c),
        pderiv3_const_mul j _ (hd_Ψ r p), hdΨ j y r p, hdΨ_inv j y q c]
      dsimp [cV]; ring
    have hstep :
        (∑ p : Fin 8, pderiv3 j (fun w => ∑ q : Fin 8,
          (cV p q * spinorBasisMat ψ w r p) * spinorBasisInv ψ w q c) y) =
        ∑ p : Fin 8, ∑ q : Fin 8,
          (-(senWittenConnMat3 g0 k0 y j * spinorBasisMat ψ y) r p * cliffVec4 μ p q *
              spinorBasisInv ψ y q c +
           spinorBasisMat ψ y r p * cliffVec4 μ p q *
              (spinorBasisInv ψ y * senWittenConnMat3 g0 k0 y j) q c) :=
      Finset.sum_congr rfl fun p _ => hp p
    rw [hstep]
    have hmat_assoc :
        -(senWittenConnMat3 g0 k0 y j * U y - U y * senWittenConnMat3 g0 k0 y j) =
          (-(senWittenConnMat3 g0 k0 y j * spinorBasisMat ψ y)) * cliffVec4 μ *
              spinorBasisInv ψ y +
            spinorBasisMat ψ y * cliffVec4 μ *
              (spinorBasisInv ψ y * senWittenConnMat3 g0 k0 y j) := by
      dsimp only [U]
      simp only [Matrix.neg_mul, Matrix.mul_assoc]
      abel
    have hrc := congrFun (congrFun hmat_assoc r) c
    refine Eq.trans ?_ hrc.symm
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.neg_apply, Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_add_distrib]
  have hR_pde : ∀ (j : Fin 3) (y : Vec3) (r c : Fin 8),
      pderiv3 j (fun w => R w r c) y =
        -(senWittenConnMat3 g0 k0 y j * R y - R y * senWittenConnMat3 g0 k0 y j) r c := by
    intro j y r c
    have hd_U_at : ∀ a b : Fin 8, DifferentiableAt ℝ (fun w => U w a b) y :=
      fun a b => (hU_cd1 a b).differentiable one_ne_zero y
    have hd_proj_at : DifferentiableAt ℝ (fun w => projCliff4 (U w) r c) y := by
      have hsub := ((hd_U_at r c).sub ((hR_cd1 r c).differentiable one_ne_zero y))
      refine hsub.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      dsimp only [R]; simp
    have hR_sub_fn : (fun w => R w r c) = fun w => U w r c - projCliff4 (U w) r c := rfl
    rw [hR_sub_fn, pderiv3_sub j (hd_U_at r c) hd_proj_at, projCliff4_pderiv3 j hd_U_at r c]
    have hmat_dU :
        (Matrix.of fun p q => pderiv3 j (fun w => U w p q) y) =
          -(senWittenConnMat3 g0 k0 y j * U y - U y * senWittenConnMat3 g0 k0 y j) := by
      ext p q; exact hdU j y p q
    rw [hmat_dU, hdU j y r c]
    have hneg_proj :
        projCliff4 (-(senWittenConnMat3 g0 k0 y j * U y - U y * senWittenConnMat3 g0 k0 y j)) =
          -projCliff4 (senWittenConnMat3 g0 k0 y j * U y - U y * senWittenConnMat3 g0 k0 y j) := by
      have h1 := projCliff4_smul (-1 : ℝ)
        (senWittenConnMat3 g0 k0 y j * U y - U y * senWittenConnMat3 g0 k0 y j)
      simpa using h1
    rw [hneg_proj, ← senWittenConnMat3_comm_projCliff4 hg_smooth hpos y j (U y)]
    dsimp only [R]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, Matrix.neg_apply]
    ring
  -- Show `R x r0 c0 = 0` for every `(r0, c0)` via `gronwall_comm_matrix8_ray` + `ray_conn_integral_bound`
  have hR_zero : ∀ r0 c0 : Fin 8, R x r0 c0 = 0 := by
    intro r0 c0
    by_contra hne
    have hpos_val : 0 < |R x r0 c0| := abs_pos.mpr hne
    let R0 : ℝ := ‖x‖ + 1
    have hR0_pos : 0 < R0 := by dsimp [R0]; positivity
    have hx_mem : x ∈ Metric.ball (0 : Vec3) R0 := by
      simp only [Metric.mem_ball, dist_zero_right, R0]; linarith
    have hconn_cont : Continuous (connNorm3 g0 k0) :=
      continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun r _ =>
        continuous_finsetSum _ fun s _ => (hcd_M j r s).continuous.abs
    have hconn_nn : ∀ y : Vec3, 0 ≤ connNorm3 g0 k0 y := fun y =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hconn_L2 : Integrable (fun y : Vec3 => (connNorm3 g0 k0 y) ^ 2) volume := by
      have hsum_Lp : MemLp (connNorm3 g0 k0) 2 volume := by
        refine memLp_of_continuous_abs_le_sum hconn_cont (C := 1)
          (Finset.univ : Finset (Fin 3 × Fin 8 × Fin 8))
          (g := fun t y => senWittenConnMat3 g0 k0 y t.1 t.2.1 t.2.2)
          (fun t _ => (hLp_M t.1 t.2.1 t.2.2).1) fun y => ?_
        rw [abs_of_nonneg (hconn_nn y), one_mul]
        dsimp only [connNorm3]
        rw [Fintype.sum_prod_type]
        refine le_of_eq ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_prod_type]
      exact hsum_Lp.integrable_sq
    obtain ⟨K0, hK0_pos, hray_bd⟩ :=
      ray_conn_integral_bound hconn_cont hconn_nn hconn_L2 hR0_pos
    obtain ⟨hV1_pos, hvol_scale⟩ := unitBall_volume_pos_and_ball_scale
    let V1 : ℝ := (volume (Metric.ball (0 : Vec3) 1)).toReal
    let B1 : Set Vec3 := Metric.ball (0 : Vec3) 1
    let B_cut : ℝ := 2 * K0 / V1
    let C_exp : ℝ := Real.exp (16 * B_cut)
    have hC_exp_pos : 0 < C_exp := Real.exp_pos _
    -- Pointwise `L⁶` polynomial bound on `∑ p, |R w p.1 p.2|`
    let Δ : Fin 8 × Fin 8 → Vec3 → ℝ :=
      fun p w => ψ p.2 w p.1 - (Pi.single p.2 (1 : ℝ) : Spinor8) p.1
    have hΔ6_int : ∀ p : Fin 8 × Fin 8, Integrable (fun w : Vec3 => (Δ p w) ^ 6) volume := by
      intro p
      have hnorm := (hψ_L6 p.2 p.1).integrable_norm_rpow
        (by norm_num : (6 : ℝ≥0∞) ≠ 0) (by norm_num)
      refine hnorm.congr (Eventually.of_forall fun w => ?_)
      dsimp only
      simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat]
      have h2 : |Δ p w| ^ 2 = (Δ p w) ^ 2 := sq_abs _
      calc |Δ p w| ^ 6 = (|Δ p w| ^ 2) ^ 3 := by ring
        _ = (Δ p w) ^ 6 := by rw [h2]; ring
    have hR_sum_pw : ∀ w : Vec3,
        (∑ p : Fin 8 × Fin 8, |R w p.1 p.2|) ≤
          33 * (16 * ∑ p : Fin 8 × Fin 8, |Δ p w| +
                2560 * ∑ p : Fin 8 × Fin 8, (Δ p w) ^ 2) := by
      intro w
      have h1 : (∑ p : Fin 8 × Fin 8, |R w p.1 p.2|) ≤
          33 * ∑ p : Fin 8 × Fin 8, |(U w - cliffVec4 μ) p.1 p.2| := by
        have hR_eq : R w = (U w - cliffVec4 μ) - projCliff4 (U w - cliffVec4 μ) := by
          dsimp only [R]
          rw [projCliff4_sub, projCliff4_cliffVec4]
          abel
        let dU : Fin 8 → Fin 8 → ℝ := fun a b => |(U w - cliffVec4 μ) a b|
        have hdU_prod : (∑ p : Fin 8 × Fin 8, dU p.1 p.2) = ∑ r : Fin 8, ∑ s : Fin 8, dU r s :=
          Fintype.sum_prod_type _
        rw [hR_eq]
        calc ∑ p : Fin 8 × Fin 8, |((U w - cliffVec4 μ) - projCliff4 (U w - cliffVec4 μ)) p.1 p.2|
            ≤ ∑ p : Fin 8 × Fin 8,
                (dU p.1 p.2 + (1 / 2 : ℝ) * ∑ r : Fin 8, ∑ s : Fin 8, dU r s) := by
              refine Finset.sum_le_sum fun p _ => ?_
              rw [Matrix.sub_apply]
              exact le_trans (abs_sub _ _)
                (add_le_add le_rfl (projCliff4_entry_abs_le (U w - cliffVec4 μ) p.1 p.2))
          _ = 33 * ∑ p : Fin 8 × Fin 8, dU p.1 p.2 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
                Fintype.card_fin, nsmul_eq_mul, ← hdU_prod]
              norm_num; ring
      refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      -- Bound `|(U w - cliffVec4 μ) r c|` using `spinorBasisMat = 1 + Δ_mat` and `spinorBasisInv = 1 + e₀ Δ_matᵀ e₀`
      let ΔM : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of fun q A => Δ (q, A) w
      let ΔI : Matrix (Fin 8) (Fin 8) ℝ := cliffE0 * ΔMᵀ * cliffE0
      have hΨ_split : spinorBasisMat ψ w = 1 + ΔM := by
        ext q A
        dsimp only [spinorBasisMat, ΔM, Δ, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply]
        by_cases hqA : q = A <;> simp [hqA]
      have hE0_sq : cliffE0 * cliffE0 = 1 := by
        have h := congrArg ((Int.castRingHom ℝ).mapMatrix) cliffE0Z_sq
        simpa [cliffE0, map_mul, map_one] using h
      have hΨi_split : spinorBasisInv ψ w = 1 + ΔI := by
        unfold spinorBasisInv
        rw [hΨ_split, Matrix.transpose_add, Matrix.transpose_one,
          Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hE0_sq]
      have hU_diff : U w - cliffVec4 μ =
          ΔM * cliffVec4 μ + cliffVec4 μ * ΔI + ΔM * cliffVec4 μ * ΔI := by
        dsimp only [U]
        rw [hΨ_split, hΨi_split]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
        abel
      have hΔI_abs : ∀ q c : Fin 8, |ΔI q c| ≤ |Δ (c, q) w| := by
        intro q c
        have hE0_diag : ∀ a b : Fin 8, cliffE0 a b = if a = b then cliffE0 a a else 0 := by
          intro a b
          unfold cliffE0 cliffE0Z
          by_cases hab : a = b <;> simp [hab, RingHom.mapMatrix_apply, Matrix.map_apply]
        have hE0_abs : ∀ a : Fin 8, |cliffE0 a a| ≤ 1 := by
          intro a; fin_cases a <;>
            simp [cliffE0, cliffE0Z, RingHom.mapMatrix_apply, Matrix.map_apply]
        have hqc : ΔI q c = cliffE0 q q * Δ (c, q) w * cliffE0 c c := by
          dsimp only [ΔI, ΔM]
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
          rw [Finset.sum_eq_single c]
          · rw [Finset.sum_eq_single q]
            · intro a _ haq; simp [hE0_diag q a, Ne.symm haq]
            · intro h; exact absurd (Finset.mem_univ q) h
          · intro b _ hbc; simp [hE0_diag b c, hbc]
          · intro h; exact absurd (Finset.mem_univ c) h
        rw [hqc, abs_mul, abs_mul]
        calc |cliffE0 q q| * |Δ (c, q) w| * |cliffE0 c c|
            ≤ 1 * |Δ (c, q) w| * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hE0_abs q) (abs_nonneg _))
                (hE0_abs c) (abs_nonneg _) (by positivity)
          _ = |Δ (c, q) w| := by ring
      have hentry_bd : ∀ p : Fin 8 × Fin 8,
          |(U w - cliffVec4 μ) p.1 p.2| ≤
            (∑ a : Fin 8, |Δ (p.1, a) w|) + (∑ b : Fin 8, |Δ (p.2, b) w|) +
            40 * ∑ q : Fin 8 × Fin 8, (Δ q w) ^ 2 := by
        intro ⟨r, c⟩
        rw [hU_diff]
        simp only [Matrix.add_apply]
        refine le_trans (abs_add_le _ _) (add_le_add (le_trans (abs_add_le _ _) (add_le_add ?_ ?_)) ?_)
        · simp only [Matrix.mul_apply, ΔM, Matrix.of_apply]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
          rw [abs_mul]
          calc |Δ (r, a) w| * |cliffVec4 μ a c|
              ≤ |Δ (r, a) w| * 1 :=
                mul_le_mul_of_nonneg_left (cliffVec4_entry_abs_le_one μ a c) (abs_nonneg _)
            _ = |Δ (r, a) w| := mul_one _
        · simp only [Matrix.mul_apply]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun b _ => ?_)
          rw [abs_mul]
          calc |cliffVec4 μ r b| * |ΔI b c|
              ≤ 1 * |Δ (c, b) w| :=
                mul_le_mul (cliffVec4_entry_abs_le_one μ r b) (hΔI_abs b c)
                  (abs_nonneg _) zero_le_one
            _ = |Δ (c, b) w| := one_mul _
        · simp only [Matrix.mul_apply, ΔM, Matrix.of_apply, Finset.sum_mul]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          have hb_le : ∀ b : Fin 8,
              |∑ a : Fin 8, Δ (r, a) w * cliffVec4 μ a b * ΔI b c| ≤
                5 * ∑ q : Fin 8 × Fin 8, (Δ q w) ^ 2 := by
            intro b
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
            have ha_le : ∀ a : Fin 8,
                |Δ (r, a) w * cliffVec4 μ a b * ΔI b c| ≤
                  (1 / 2 : ℝ) * ((Δ (r, a) w) ^ 2 + (Δ (c, b) w) ^ 2) := by
              intro a
              rw [abs_mul, abs_mul]
              have hm1 : |Δ (r, a) w| * |cliffVec4 μ a b| * |ΔI b c| ≤
                  |Δ (r, a) w| * 1 * |Δ (c, b) w| :=
                mul_le_mul
                  (mul_le_mul_of_nonneg_left (cliffVec4_entry_abs_le_one μ a b) (abs_nonneg _))
                  (hΔI_abs b c) (abs_nonneg _) (by positivity)
              nlinarith [sq_nonneg (|Δ (r, a) w| - |Δ (c, b) w|),
                sq_abs (Δ (r, a) w), sq_abs (Δ (c, b) w)]
            calc ∑ a : Fin 8, |Δ (r, a) w * cliffVec4 μ a b * ΔI b c|
                ≤ ∑ a : Fin 8, (1 / 2 : ℝ) * ((Δ (r, a) w) ^ 2 + (Δ (c, b) w) ^ 2) :=
                  Finset.sum_le_sum fun a _ => ha_le a
              _ ≤ (1 / 2 : ℝ) * ((∑ q : Fin 8 × Fin 8, (Δ q w) ^ 2) +
                    8 * (Δ (c, b) w) ^ 2) := by
                  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
                    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by norm_num)
                  rw [Fintype.sum_prod_type]
                  exact Finset.single_le_sum
                    (f := fun r' : Fin 8 => ∑ a : Fin 8, (Δ (r', a) w) ^ 2)
                    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ r)
              _ ≤ 5 * ∑ q : Fin 8 × Fin 8, (Δ q w) ^ 2 := by
                  have hcb : (Δ (c, b) w) ^ 2 ≤ ∑ q : Fin 8 × Fin 8, (Δ q w) ^ 2 :=
                    Finset.single_le_sum (f := fun q : Fin 8 × Fin 8 => (Δ q w) ^ 2)
                      (fun _ _ => sq_nonneg _) (Finset.mem_univ (c, b))
                  have hnn : 0 ≤ ∑ q : Fin 8 × Fin 8, (Δ q w) ^ 2 :=
                    Finset.sum_nonneg fun _ _ => sq_nonneg _
                  linarith
          calc ∑ b : Fin 8, |∑ a : Fin 8, Δ (r, a) w * cliffVec4 μ a b * ΔI b c|
              ≤ ∑ _b : Fin 8, (5 * ∑ q : Fin 8 × Fin 8, (Δ q w) ^ 2) :=
                Finset.sum_le_sum fun b _ => hb_le b
            _ = 40 * ∑ q : Fin 8 × Fin 8, (Δ q w) ^ 2 := by simp; ring
      calc ∑ p : Fin 8 × Fin 8, |(U w - cliffVec4 μ) p.1 p.2|
          ≤ ∑ p : Fin 8 × Fin 8,
              ((∑ a : Fin 8, |Δ (p.1, a) w|) + (∑ b : Fin 8, |Δ (p.2, b) w|) +
                40 * ∑ q : Fin 8 × Fin 8, (Δ q w) ^ 2) :=
            Finset.sum_le_sum fun p _ => hentry_bd p
        _ = 16 * ∑ p : Fin 8 × Fin 8, |Δ p w| +
              2560 * ∑ p : Fin 8 × Fin 8, (Δ p w) ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
            have hs1 : (∑ p : Fin 8 × Fin 8, ∑ a : Fin 8, |Δ (p.1, a) w|) =
                8 * ∑ p : Fin 8 × Fin 8, |Δ p w| := by
              rw [Fintype.sum_prod_type]
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              rw [← Finset.mul_sum, Fintype.sum_prod_type]
              norm_num
            have hs2 : (∑ p : Fin 8 × Fin 8, ∑ b : Fin 8, |Δ (p.2, b) w|) =
                8 * ∑ p : Fin 8 × Fin 8, |Δ p w| := by
              rw [Fintype.sum_prod_type]
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              rw [Fintype.sum_prod_type]
              norm_num
            rw [hs1, hs2]
            norm_num; ring
    -- Choose Young thresholds so the constant part is `< |R x r0 c0| / (4 * C_exp)`
    let ε_target : ℝ := |R x r0 c0| / (4 * C_exp)
    have hε_t_pos : 0 < ε_target := div_pos hpos_val (by positivity)
    let C1 : ℝ := 33 * 16
    let C2 : ℝ := 33 * 2560
    let m1 : ℝ := (2 * C1 * 64) / ε_target
    have hm1_pos : 0 < m1 := div_pos (by dsimp [C1]; positivity) hε_t_pos
    let η2 : ℝ := ε_target / (2 * C2 * 64)
    have hη2_pos : 0 < η2 := div_pos hε_t_pos (by dsimp [C2]; positivity)
    obtain ⟨K_ε, hK_ε_pos, hR_young⟩ :
        ∃ K_ε : ℝ, 0 < K_ε ∧
          ∀ w : Vec3, (∑ p : Fin 8 × Fin 8, |R w p.1 p.2|) ≤
            ε_target + K_ε * ∑ p : Fin 8 × Fin 8, (Δ p w) ^ 6 := by
      refine ⟨C1 * m1 ^ 5 + C2 / η2 ^ 2 + 1, by dsimp [C1, C2]; positivity, fun w => ?_⟩
      have h1 : ∑ p : Fin 8 × Fin 8, |Δ p w| ≤
          64 * (1 / m1) + m1 ^ 5 * ∑ p : Fin 8 × Fin 8, (Δ p w) ^ 6 := by
        calc ∑ p : Fin 8 × Fin 8, |Δ p w|
            ≤ ∑ p : Fin 8 × Fin 8, (1 / m1 + m1 ^ 5 * (Δ p w) ^ 6) :=
              Finset.sum_le_sum fun p _ => abs_le_inv_add_pow5_mul_pow6 (Δ p w) hm1_pos
          _ = 64 * (1 / m1) + m1 ^ 5 * ∑ p : Fin 8 × Fin 8, (Δ p w) ^ 6 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
              norm_num
      have h2 : ∑ p : Fin 8 × Fin 8, (Δ p w) ^ 2 ≤
          64 * η2 + (1 / η2 ^ 2) * ∑ p : Fin 8 × Fin 8, (Δ p w) ^ 6 := by
        calc ∑ p : Fin 8 × Fin 8, (Δ p w) ^ 2
            ≤ ∑ p : Fin 8 × Fin 8, (η2 + (Δ p w) ^ 6 / η2 ^ 2) :=
              Finset.sum_le_sum fun p _ => sq_le_eta_add_pow6_div_sq (Δ p w) hη2_pos
          _ = 64 * η2 + (1 / η2 ^ 2) * ∑ p : Fin 8 × Fin 8, (Δ p w) ^ 6 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
              norm_num
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun p _ => by ring
      have hc1_half : C1 * (64 * (1 / m1)) = ε_target / 2 := by
        dsimp [m1, C1]
        field_simp [ne_of_gt hε_t_pos]
      have hc2_half : C2 * (64 * η2) = ε_target / 2 := by
        dsimp [η2, C2]
        ring
      have hpw := hR_sum_pw w
      have hC1_nn : 0 ≤ C1 := by dsimp [C1]; norm_num
      have hC2_nn : 0 ≤ C2 := by dsimp [C2]; norm_num
      have hm_1 := mul_le_mul_of_nonneg_left h1 hC1_nn
      have hm_2 := mul_le_mul_of_nonneg_left h2 hC2_nn
      have hsum6_nn : 0 ≤ ∑ p : Fin 8 × Fin 8, (Δ p w) ^ 6 :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hcomb :
          C1 * (64 * (1 / m1) + m1 ^ 5 * ∑ p : Fin 8 × Fin 8, (Δ p w) ^ 6) +
            C2 * (64 * η2 + (1 / η2 ^ 2) * ∑ p : Fin 8 × Fin 8, (Δ p w) ^ 6) =
          C1 * (64 * (1 / m1)) + C2 * (64 * η2) +
            (C1 * m1 ^ 5 + C2 / η2 ^ 2) * ∑ p : Fin 8 × Fin 8, (Δ p w) ^ 6 := by
        ring
      have htot_eq :
          33 * (16 * ∑ p : Fin 8 × Fin 8, |Δ p w| + 2560 * ∑ p : Fin 8 × Fin 8, (Δ p w) ^ 2) =
            C1 * ∑ p : Fin 8 × Fin 8, |Δ p w| + C2 * ∑ p : Fin 8 × Fin 8, (Δ p w) ^ 2 := by
        dsimp [C1, C2]; ring
      linarith
    obtain ⟨I6_tot, hI6_eq⟩ :
        ∃ I6_tot : ℝ, I6_tot = ∑ p : Fin 8 × Fin 8, ∫ w : Vec3, (Δ p w) ^ 6 := ⟨_, rfl⟩
    have hI6_nn : 0 ≤ I6_tot := by
      rw [hI6_eq]; exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
    obtain ⟨T, hT_ge1, hT_gt⟩ :
        ∃ T : ℝ, 1 ≤ T ∧ (4 * C_exp * K_ε * (I6_tot + 1)) / (V1 * |R x r0 c0|) < T :=
      ⟨(4 * C_exp * K_ε * (I6_tot + 1)) / (V1 * |R x r0 c0|) + 1,
        by
          have hnn : 0 ≤ (4 * C_exp * K_ε * (I6_tot + 1)) / (V1 * |R x r0 c0|) := by positivity
          linarith,
        by linarith⟩
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_ge1
    let rayInt : Vec3 → ℝ := fun z => ∫ s in (0 : ℝ)..T, connNorm3 g0 k0 (x + s • z)
    have hray_cont : Continuous rayInt := by
      have hcont2 : Continuous (Function.uncurry fun (z : Vec3) (s : ℝ) =>
          connNorm3 g0 k0 (x + s • z)) :=
        hconn_cont.comp (continuous_const.add (continuous_snd.smul continuous_fst))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont2 0 T
    have hray_nn : ∀ z : Vec3, 0 ≤ rayInt z := fun z =>
      intervalIntegral.integral_nonneg (le_of_lt hT_pos) fun s _ => hconn_nn _
    have hray_B1_int : IntegrableOn rayInt B1 volume := by
      have : IsFiniteMeasure (volume.restrict B1) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      exact (memLp_two_ball_of_continuous hray_cont).integrable one_le_two
    have hray_B1_le : (∫ z in B1, rayInt z) ≤ K0 := hray_bd x hx_mem hT_ge1
    let G_T : Set Vec3 := {z ∈ B1 | rayInt z ≤ B_cut}
    have hGT_meas : MeasurableSet G_T :=
      measurableSet_ball.inter (measurableSet_le hray_cont.measurable measurable_const)
    have hGT_sub : G_T ⊆ B1 := fun _ hz => hz.1
    have hGT_vol : V1 / 2 ≤ (volume G_T).toReal := by
      let Bad : Set Vec3 := B1 \ G_T
      have hBad_meas : MeasurableSet Bad := measurableSet_ball.diff hGT_meas
      have hBad_sub : Bad ⊆ B1 := Set.sdiff_subset
      have hBcut_pos : 0 < B_cut := by dsimp [B_cut]; positivity
      have hBad_int_le :
          B_cut * (volume Bad).toReal ≤ ∫ z in B1, rayInt z := by
        calc B_cut * (volume Bad).toReal
            = ∫ _z in Bad, B_cut := by
              rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
          _ ≤ ∫ z in Bad, rayInt z := by
              refine setIntegral_mono_on
                (integrableOn_const (hs := (lt_of_le_of_lt (measure_mono hBad_sub)
                  measure_ball_lt_top).ne))
                (hray_B1_int.mono_set hBad_sub) hBad_meas fun z hz => ?_
              have hnot : ¬rayInt z ≤ B_cut := fun hle => hz.2 ⟨hz.1, hle⟩
              linarith
          _ ≤ ∫ z in B1, rayInt z :=
              setIntegral_mono_set hray_B1_int (Eventually.of_forall hray_nn)
                hBad_sub.eventuallyLE
      have hBad_le_K0 : B_cut * (volume Bad).toReal ≤ K0 := le_trans hBad_int_le hray_B1_le
      have hK0_eq : K0 = B_cut * (V1 / 2) := by
        have hV1_ne : V1 ≠ 0 := ne_of_gt hV1_pos
        dsimp [B_cut]; field_simp [hV1_ne]
      have hBad_vol_le : (volume Bad).toReal ≤ V1 / 2 := by
        rw [hK0_eq] at hBad_le_K0
        exact le_of_mul_le_mul_left hBad_le_K0 hBcut_pos
      have hunion : G_T ∪ Bad = B1 := Set.union_sdiff_cancel hGT_sub
      have hdisj : Disjoint G_T Bad := disjoint_sdiff_self_right
      have hvol_add : (volume B1).toReal = (volume G_T).toReal + (volume Bad).toReal := by
        rw [← hunion, measure_union hdisj hBad_meas,
          ENNReal.toReal_add
            (lt_of_le_of_lt (measure_mono hGT_sub) measure_ball_lt_top).ne
            (lt_of_le_of_lt (measure_mono hBad_sub) measure_ball_lt_top).ne]
      dsimp only [V1, B1] at hvol_add ⊢
      linarith
    -- Integrate `gronwall_comm_matrix8_ray` over `z ∈ G_T`
    obtain ⟨F_R, hFR_eq⟩ :
        ∃ F_R : Vec3 → ℝ, F_R = fun w => ∑ p : Fin 8 × Fin 8, |R w p.1 p.2| := ⟨_, rfl⟩
    have hFR_nn : ∀ w : Vec3, 0 ≤ F_R w := fun w => by
      rw [hFR_eq]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hFR_cont : Continuous F_R := by
      rw [hFR_eq]; exact continuous_finsetSum _ fun p _ => (hR_cd1 p.1 p.2).continuous.abs
    have hFR_T_B1_int : IntegrableOn (fun z : Vec3 => F_R (x + T • z)) B1 volume := by
      have : IsFiniteMeasure (volume.restrict B1) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      exact (memLp_two_ball_of_continuous
        (hFR_cont.comp (continuous_const.add ((continuous_const : Continuous fun _ : Vec3 => T).smul continuous_id)))).integrable
        one_le_two
    have hGT_gron :
        (V1 / 2) * |R x r0 c0| ≤ C_exp * ∫ z in B1, F_R (x + T • z) := by
      calc (V1 / 2) * |R x r0 c0|
          ≤ (volume G_T).toReal * |R x r0 c0| :=
            mul_le_mul_of_nonneg_right hGT_vol (abs_nonneg _)
        _ = ∫ _z in G_T, |R x r0 c0| := by
            rw [setIntegral_const, Measure.real, smul_eq_mul]
        _ ≤ ∫ z in G_T, C_exp * F_R (x + T • z) := by
            refine setIntegral_mono_on
              (integrableOn_const (hs := (lt_of_le_of_lt (measure_mono hGT_sub)
                measure_ball_lt_top).ne))
              ((hFR_T_B1_int.mono_set hGT_sub).const_mul C_exp) hGT_meas fun z hz => ?_
            have hz_norm : ‖z‖ ≤ 1 :=
              le_of_lt (by simpa [B1, Metric.mem_ball, dist_zero_right] using hz.1)
            have hgr := gronwall_comm_matrix8_ray
              (fun j r s => (hcd_M j r s).continuous) hR_cd1 hR_pde x z hz_norm
              (le_of_lt hT_pos) r0 c0
            have hexp_le : Real.exp (16 * rayInt z) ≤ C_exp :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz.2 (by norm_num))
            have hFR_z : (∑ p : Fin 8 × Fin 8, |R (x + T • z) p.1 p.2|) = F_R (x + T • z) := by
              rw [hFR_eq]
            rw [hFR_z] at hgr
            exact le_trans hgr (mul_le_mul_of_nonneg_right hexp_le (hFR_nn _))
        _ = C_exp * ∫ z in G_T, F_R (x + T • z) := integral_const_mul _ _
        _ ≤ C_exp * ∫ z in B1, F_R (x + T • z) :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_set hFR_T_B1_int
                (Eventually.of_forall fun z => hFR_nn (x + T • z))
                hGT_sub.eventuallyLE)
              (le_of_lt hC_exp_pos)
    have hscale_B1 : (∫ z in B1, F_R (x + T • z)) =
        (T ^ 3)⁻¹ * ∫ y in Metric.ball (0 : Vec3) T, F_R (x + y) :=
      setIntegral_unitBall_smul_eq (F := F_R) x hT_pos
    have hBT_le :
        (∫ y in Metric.ball (0 : Vec3) T, F_R (x + y)) ≤
          ε_target * (T ^ 3 * V1) + K_ε * I6_tot := by
      have hi_FR_BT : IntegrableOn (fun y : Vec3 => F_R (x + y))
          (Metric.ball (0 : Vec3) T) volume := by
        have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Vec3) T)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
        exact (memLp_two_ball_of_continuous
          (hFR_cont.comp (continuous_const.add continuous_id))).integrable one_le_two
      have hi_Δ6_shift : ∀ p : Fin 8 × Fin 8,
          Integrable (fun y : Vec3 => (Δ p (x + y)) ^ 6) volume ∧
          (∫ y : Vec3, (Δ p (x + y)) ^ 6) = ∫ w : Vec3, (Δ p w) ^ 6 := by
        intro p
        have hmp : MeasurePreserving (fun y : Vec3 => x + y) volume volume :=
          measurePreserving_add_left volume x
        have hemb : MeasurableEmbedding (fun y : Vec3 => x + y) :=
          (Homeomorph.addLeft x).measurableEmbedding
        exact ⟨(hmp.integrable_comp_emb hemb).mpr (hΔ6_int p),
          hmp.integral_comp hemb (fun w => (Δ p w) ^ 6)⟩
      have hi_sum6_BT : IntegrableOn
          (fun y : Vec3 => ∑ p : Fin 8 × Fin 8, (Δ p (x + y)) ^ 6)
          (Metric.ball (0 : Vec3) T) volume :=
        (integrable_finsetSum Finset.univ fun p _ => (hi_Δ6_shift p).1).integrableOn
      have hdom_BT : IntegrableOn
          (fun y : Vec3 => ε_target + K_ε * ∑ p : Fin 8 × Fin 8, (Δ p (x + y)) ^ 6)
          (Metric.ball (0 : Vec3) T) volume :=
        (integrableOn_const (hs := measure_ball_lt_top.ne)).add (hi_sum6_BT.const_mul K_ε)
      have hmono := setIntegral_mono_on hi_FR_BT hdom_BT
        measurableSet_ball fun y _ => by
          have hfy : F_R (x + y) = ∑ p : Fin 8 × Fin 8, |R (x + y) p.1 p.2| :=
            congrFun hFR_eq (x + y)
          exact hfy ▸ hR_young (x + y)
      rw [integral_add (integrableOn_const (hs := measure_ball_lt_top.ne))
          (hi_sum6_BT.const_mul K_ε),
        setIntegral_const, Measure.real, smul_eq_mul, hvol_scale hT_pos,
        integral_const_mul] at hmono
      have hsum_le_I6 :
          (∫ y in Metric.ball (0 : Vec3) T, ∑ p : Fin 8 × Fin 8, (Δ p (x + y)) ^ 6) ≤ I6_tot := by
        rw [hI6_eq, integral_finsetSum Finset.univ fun p _ => (hi_Δ6_shift p).1.integrableOn]
        refine Finset.sum_le_sum fun p _ => ?_
        rw [← (hi_Δ6_shift p).2]
        exact setIntegral_le_integral (hi_Δ6_shift p).1 (Eventually.of_forall fun _ => by positivity)
      have hK_le : K_ε * (∫ y in Metric.ball (0 : Vec3) T,
          ∑ p : Fin 8 × Fin 8, (Δ p (x + y)) ^ 6) ≤ K_ε * I6_tot :=
        mul_le_mul_of_nonneg_left hsum_le_I6 (le_of_lt hK_ε_pos)
      calc (∫ y in Metric.ball (0 : Vec3) T, F_R (x + y))
          ≤ T ^ 3 * V1 * ε_target + K_ε * I6_tot :=
            le_trans hmono (add_le_add le_rfl hK_le)
        _ = ε_target * (T ^ 3 * V1) + K_ε * I6_tot := by ring
    have hT3_pos : 0 < T ^ 3 := pow_pos hT_pos 3
    have hT_le_T3 : T ≤ T ^ 3 := le_self_pow₀ hT_ge1 (by decide : 3 ≠ 0)
    have hcomb1 :
        (V1 / 2) * |R x r0 c0| ≤
          (V1 / 4) * |R x r0 c0| + C_exp * K_ε * I6_tot / T ^ 3 := by
      rw [hscale_B1, ← mul_assoc] at hGT_gron
      have hmul := mul_le_mul_of_nonneg_left hBT_le
        (mul_nonneg (le_of_lt hC_exp_pos) (inv_nonneg.mpr (le_of_lt hT3_pos)))
      have halg :
          C_exp * (T ^ 3)⁻¹ * (ε_target * (T ^ 3 * V1) + K_ε * I6_tot) =
            (V1 / 4) * |R x r0 c0| + C_exp * K_ε * I6_tot / T ^ 3 := by
        dsimp only [ε_target]
        field_simp [ne_of_gt hT3_pos, ne_of_gt hC_exp_pos]
      rw [halg] at hmul
      exact le_trans hGT_gron hmul
    have hcomb2 : C_exp * K_ε * I6_tot / T ^ 3 < (V1 / 4) * |R x r0 c0| := by
      have h1 : C_exp * K_ε * I6_tot < C_exp * K_ε * (I6_tot + 1) :=
        mul_lt_mul_of_pos_left (by linarith) (mul_pos hC_exp_pos hK_ε_pos)
      have h2 : 4 * (C_exp * K_ε * (I6_tot + 1)) < T * (V1 * |R x r0 c0|) := by
        have hm := (div_lt_iff₀ (mul_pos hV1_pos hpos_val)).mp hT_gt
        linarith
      have h3 : T * (V1 * |R x r0 c0|) ≤ T ^ 3 * (V1 * |R x r0 c0|) :=
        mul_le_mul_of_nonneg_right hT_le_T3 (by positivity)
      rw [div_lt_iff₀ hT3_pos]
      calc C_exp * K_ε * I6_tot
          < C_exp * K_ε * (I6_tot + 1) := h1
        _ < (1 / 4 : ℝ) * (T * (V1 * |R x r0 c0|)) := by linarith
        _ ≤ (1 / 4 : ℝ) * (T ^ 3 * (V1 * |R x r0 c0|)) :=
            mul_le_mul_of_nonneg_left h3 (by norm_num)
        _ = V1 / 4 * |R x r0 c0| * T ^ 3 := by ring
    have hlt_half :
        (V1 / 4) * |R x r0 c0| + C_exp * K_ε * I6_tot / T ^ 3 <
          (V1 / 2) * |R x r0 c0| := by
      have hhalf : (V1 / 4) * |R x r0 c0| + (V1 / 4) * |R x r0 c0| =
          (V1 / 2) * |R x r0 c0| := by ring
      rw [← hhalf]
      exact add_lt_add_of_le_of_lt le_rfl hcomb2
    exact lt_irrefl _ (lt_of_le_of_lt hcomb1 hlt_half)
  ext r0 c0
  have h0 := hR_zero r0 c0
  dsimp only [R, U] at h0
  simp only [Matrix.sub_apply] at h0
  linarith

/-- Inverse Lorentz frame `A(x)^ν_μ = (1/8) tr(Γ_νᵀ Ψ_mat(x) Γ_μ Ψ_inv(x))`. -/
def lorentzFrameInv (ψ : Fin 8 → SpinorField3) (x : Vec3) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun ν μ : Fin 4 =>
    (1 / 8 : ℝ) * Matrix.trace
      ((cliffVec4 ν)ᵀ * (spinorBasisMat ψ x * cliffVec4 μ * spinorBasisInv ψ x))

/-- Orthochronous spacetime Lorentz frame `Λ(x) = m A(x)ᵀ m ∈ O⁺(1, 3)` associated to the parallel
spinor basis `ψ`. -/
def lorentzFrame (ψ : Fin 8 → SpinorField3) (x : Vec3) : Matrix (Fin 4) (Fin 4) ℝ :=
  minkowskiMetric4 0 * (lorentzFrameInv ψ x)ᵀ * minkowskiMetric4 0

private lemma minkowskiMetric4_sq_and_symm :
    minkowskiMetric4 0 * minkowskiMetric4 0 = 1 ∧
    (minkowskiMetric4 0)ᵀ = minkowskiMetric4 0 := by
  constructor
  · ext μ ν
    simp only [minkowskiMetric4, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply]
    by_cases hμν : μ = ν
    · subst hμν; by_cases h0 : μ = 0 <;> simp [h0]
    · simp [hμν]
  · simp only [minkowskiMetric4, Matrix.diagonal_transpose]

theorem lorentzFrame_ortho_and_transport
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => k0 x i j))
    (hpos : IsRiemannianMetric3 g0 Set.univ)
    (hh_c0 : ∀ i j : Fin 3,
      Tendsto (fun x : Vec3 => g0 x i j - euclidMetric3 x i j) (cocompact Vec3) (nhds 0))
    (hdh_L2 : ∀ a i j : Fin 3,
      MemLp (pderiv3 a (fun x => g0 x i j)) 2 (volume : Measure Vec3))
    (hdh_L3 : ∀ a i j : Fin 3,
      MemLp (pderiv3 a (fun x => g0 x i j)) 3 (volume : Measure Vec3))
    (hk_L2 : ∀ i j : Fin 3, MemLp (fun x : Vec3 => k0 x i j) 2 (volume : Measure Vec3))
    (hk_L3 : ∀ i j : Fin 3, MemLp (fun x : Vec3 => k0 x i j) 3 (volume : Measure Vec3))
    {ψ : Fin 8 → SpinorField3}
    (hψ_cd : ∀ A r : Fin 8, ContDiff ℝ 3 (fun x : Vec3 => ψ A x r))
    (hψ_L6 : ∀ A r : Fin 8,
      MemLp (fun x : Vec3 => ψ A x r - (Pi.single A (1 : ℝ) : Spinor8) r) 6
        (volume : Measure Vec3))
    (hψ_cov : ∀ (A : Fin 8) (x : Vec3) (j : Fin 3), senWittenCov3 g0 k0 (ψ A) x j = 0) :
    (∀ μ ν : Fin 4, ContDiff ℝ 3 (fun x : Vec3 => lorentzFrame ψ x μ ν)) ∧
    (∀ x : Vec3,
      (lorentzFrame ψ x)ᵀ * minkowskiMetric4 0 * lorentzFrame ψ x = minkowskiMetric4 0) ∧
    (∀ x : Vec3,
      lorentzFrame ψ x * minkowskiMetric4 0 * (lorentzFrame ψ x)ᵀ = minkowskiMetric4 0) ∧
    (∀ (x : Vec3) (ν : Fin 4),
      spinorBasisInv ψ x * cliffVec4 ν * spinorBasisMat ψ x =
        ∑ μ : Fin 4, lorentzFrame ψ x μ ν • cliffVec4 μ) ∧
    (∀ x : Vec3,
      lorentzFrame ψ x 0 0 = (1 / 8 : ℝ) * ∑ A : Fin 8, ∑ r : Fin 8, (ψ A x r) ^ 2 ∧
      1 ≤ lorentzFrame ψ x 0 0) ∧
    (∀ (j : Fin 3) (x : Vec3) (μ : Fin 4),
      pderiv3 j (fun y => lorentzFrame ψ y μ 0) x =
        ∑ c : Fin 3,
          (∑ l : Fin 3, k0 x j l * choleskyE g0 x c l) * lorentzFrame ψ x μ c.succ) ∧
    (∀ (j : Fin 3) (x : Vec3) (μ : Fin 4) (b : Fin 3),
      pderiv3 j (fun y => lorentzFrame ψ y μ b.succ) x =
        (∑ a : Fin 3, spinConn3 g0 x j a b * lorentzFrame ψ x μ a.succ) +
        (∑ l : Fin 3, k0 x j l * choleskyE g0 x b l) * lorentzFrame ψ x μ 0) := by
  obtain ⟨hdΨ, _, hinv_left, hinv_right, hdΨ_inv⟩ :=
    spinorBasisMat_cliffE0_ortho hψ_cd hψ_L6 hψ_cov
  obtain ⟨hm_sq, hm_tr⟩ := minkowskiMetric4_sq_and_symm
  have hU_expand : ∀ (x : Vec3) (μ : Fin 4),
      spinorBasisMat ψ x * cliffVec4 μ * spinorBasisInv ψ x =
        ∑ ν : Fin 4, lorentzFrameInv ψ x ν μ • cliffVec4 ν := by
    intro x μ
    rw [← spinorBasisMat_conj_eq_projCliff4 hg_smooth hk_smooth hpos hh_c0
      hdh_L2 hdh_L3 hk_L2 hk_L3 hψ_cd hψ_L6 hψ_cov μ x]
    unfold projCliff4 lorentzFrameInv
    ext r c
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun ν _ => by ring
  have hA_ortho : ∀ x : Vec3,
      (lorentzFrameInv ψ x)ᵀ * minkowskiMetric4 0 * lorentzFrameInv ψ x =
        minkowskiMetric4 0 := by
    intro x
    ext α β
    have hanti_conj :
        (spinorBasisMat ψ x * cliffVec4 α * spinorBasisInv ψ x) *
          (spinorBasisMat ψ x * cliffVec4 β * spinorBasisInv ψ x) +
        (spinorBasisMat ψ x * cliffVec4 β * spinorBasisInv ψ x) *
          (spinorBasisMat ψ x * cliffVec4 α * spinorBasisInv ψ x) =
        (-2 * minkowskiMetric4 0 α β) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
      have hmul : ∀ μ ν : Fin 4,
          (spinorBasisMat ψ x * cliffVec4 μ * spinorBasisInv ψ x) *
            (spinorBasisMat ψ x * cliffVec4 ν * spinorBasisInv ψ x) =
          spinorBasisMat ψ x * (cliffVec4 μ * cliffVec4 ν) * spinorBasisInv ψ x := by
        intro μ ν
        calc (spinorBasisMat ψ x * cliffVec4 μ * spinorBasisInv ψ x) *
                (spinorBasisMat ψ x * cliffVec4 ν * spinorBasisInv ψ x)
            = spinorBasisMat ψ x * cliffVec4 μ *
                (spinorBasisInv ψ x * spinorBasisMat ψ x) * cliffVec4 ν *
                spinorBasisInv ψ x := by
              simp only [Matrix.mul_assoc]
          _ = spinorBasisMat ψ x * (cliffVec4 μ * cliffVec4 ν) * spinorBasisInv ψ x := by
              rw [hinv_left x, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
      rw [hmul α β, hmul β α]
      calc spinorBasisMat ψ x * (cliffVec4 α * cliffVec4 β) * spinorBasisInv ψ x +
              spinorBasisMat ψ x * (cliffVec4 β * cliffVec4 α) * spinorBasisInv ψ x
          = spinorBasisMat ψ x *
              (cliffVec4 α * cliffVec4 β + cliffVec4 β * cliffVec4 α) *
              spinorBasisInv ψ x := by
            rw [Matrix.mul_add, Matrix.add_mul]
        _ = (-2 * minkowskiMetric4 0 α β) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
            rw [cliffVec4_anticomm α β, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one, hinv_right x]
    have hanti_sum :
        (spinorBasisMat ψ x * cliffVec4 α * spinorBasisInv ψ x) *
          (spinorBasisMat ψ x * cliffVec4 β * spinorBasisInv ψ x) +
        (spinorBasisMat ψ x * cliffVec4 β * spinorBasisInv ψ x) *
          (spinorBasisMat ψ x * cliffVec4 α * spinorBasisInv ψ x) =
        (-2 * ((lorentzFrameInv ψ x)ᵀ * minkowskiMetric4 0 * lorentzFrameInv ψ x) α β) •
          (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
      let aInv : Fin 4 → Fin 4 → ℝ := fun ν μ => lorentzFrameInv ψ x ν μ
      let rhsVal : ℝ := ((lorentzFrameInv ψ x)ᵀ * minkowskiMetric4 0 * lorentzFrameInv ψ x) α β
      change (spinorBasisMat ψ x * cliffVec4 α * spinorBasisInv ψ x) *
          (spinorBasisMat ψ x * cliffVec4 β * spinorBasisInv ψ x) +
        (spinorBasisMat ψ x * cliffVec4 β * spinorBasisInv ψ x) *
          (spinorBasisMat ψ x * cliffVec4 α * spinorBasisInv ψ x) =
        (-2 * rhsVal) • (1 : Matrix (Fin 8) (Fin 8) ℝ)
      have hU' : ∀ γ : Fin 4,
          spinorBasisMat ψ x * cliffVec4 γ * spinorBasisInv ψ x =
            ∑ ν : Fin 4, aInv ν γ • cliffVec4 ν := hU_expand x
      rw [hU' α, hU' β]
      simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
        Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun ν μ : Fin 4 => (aInv ν α * aInv μ β) • (cliffVec4 μ * cliffVec4 ν))]
      rw [← Finset.sum_add_distrib]
      have hpair :
          (∑ μ : Fin 4,
            ((∑ ν : Fin 4, (aInv μ β * aInv ν α) • (cliffVec4 ν * cliffVec4 μ)) +
             (∑ ν : Fin 4, (aInv ν α * aInv μ β) • (cliffVec4 μ * cliffVec4 ν)))) =
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            (aInv ν α * aInv μ β) • (cliffVec4 μ * cliffVec4 ν + cliffVec4 ν * cliffVec4 μ) := by
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [mul_comm (aInv μ β) (aInv ν α), add_comm, ← smul_add]
      rw [hpair]
      simp_rw [cliffVec4_anticomm, smul_smul]
      ext r c
      simp only [aInv, rhsVal, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.transpose_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      have hsym := congrFun (congrFun hm_tr ν) μ
      simp only [Matrix.transpose_apply] at hsym
      rw [hsym]; ring
    have h00 := congrFun (congrFun (hanti_sum.symm.trans hanti_conj) 0) 0
    simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at h00
    linarith
  have hΛ_mul_A : ∀ x : Vec3, lorentzFrame ψ x * lorentzFrameInv ψ x = 1 := by
    intro x
    unfold lorentzFrame
    calc minkowskiMetric4 0 * (lorentzFrameInv ψ x)ᵀ * minkowskiMetric4 0 * lorentzFrameInv ψ x
        = minkowskiMetric4 0 *
            ((lorentzFrameInv ψ x)ᵀ * minkowskiMetric4 0 * lorentzFrameInv ψ x) := by
          simp only [Matrix.mul_assoc]
      _ = minkowskiMetric4 0 * minkowskiMetric4 0 := by rw [hA_ortho x]
      _ = 1 := hm_sq
  have hA_mul_Λ : ∀ x : Vec3, lorentzFrameInv ψ x * lorentzFrame ψ x = 1 :=
    fun x => mul_eq_one_comm.mp (hΛ_mul_A x)
  have hΛ_ortho1 : ∀ x : Vec3,
      (lorentzFrame ψ x)ᵀ * minkowskiMetric4 0 * lorentzFrame ψ x = minkowskiMetric4 0 := by
    intro x
    have h1 := congrArg (minkowskiMetric4 0 * ·) (hA_mul_Λ x)
    have htr : (lorentzFrame ψ x)ᵀ * minkowskiMetric4 0 =
        minkowskiMetric4 0 * lorentzFrameInv ψ x := by
      unfold lorentzFrame
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hm_tr]
      simp only [Matrix.mul_assoc, hm_sq, Matrix.mul_one]
    rw [Matrix.mul_one] at h1
    calc (lorentzFrame ψ x)ᵀ * minkowskiMetric4 0 * lorentzFrame ψ x
        = minkowskiMetric4 0 * lorentzFrameInv ψ x * lorentzFrame ψ x := by rw [htr]
      _ = minkowskiMetric4 0 := by rwa [Matrix.mul_assoc]
  have hΛ_ortho2 : ∀ x : Vec3,
      lorentzFrame ψ x * minkowskiMetric4 0 * (lorentzFrame ψ x)ᵀ = minkowskiMetric4 0 := by
    intro x
    have h1 := congrArg (· * minkowskiMetric4 0) (hΛ_mul_A x)
    have htr : minkowskiMetric4 0 * (lorentzFrame ψ x)ᵀ =
        lorentzFrameInv ψ x * minkowskiMetric4 0 := by
      unfold lorentzFrame
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hm_tr]
      calc minkowskiMetric4 0 * (minkowskiMetric4 0 * (lorentzFrameInv ψ x * minkowskiMetric4 0))
          = (minkowskiMetric4 0 * minkowskiMetric4 0) * lorentzFrameInv ψ x * minkowskiMetric4 0 := by
            simp only [Matrix.mul_assoc]
        _ = lorentzFrameInv ψ x * minkowskiMetric4 0 := by rw [hm_sq, Matrix.one_mul]
    rw [Matrix.one_mul] at h1
    calc lorentzFrame ψ x * minkowskiMetric4 0 * (lorentzFrame ψ x)ᵀ
        = lorentzFrame ψ x * (minkowskiMetric4 0 * (lorentzFrame ψ x)ᵀ) := by rw [Matrix.mul_assoc]
      _ = lorentzFrame ψ x * lorentzFrameInv ψ x * minkowskiMetric4 0 := by
          rw [htr, ← Matrix.mul_assoc]
      _ = minkowskiMetric4 0 := h1
  have hT_expand : ∀ (x : Vec3) (ν : Fin 4),
      spinorBasisInv ψ x * cliffVec4 ν * spinorBasisMat ψ x =
        ∑ μ : Fin 4, lorentzFrame ψ x μ ν • cliffVec4 μ := by
    intro x ν
    have hconj :
        spinorBasisMat ψ x * (∑ μ : Fin 4, lorentzFrame ψ x μ ν • cliffVec4 μ) *
          spinorBasisInv ψ x = cliffVec4 ν := by
      calc spinorBasisMat ψ x * (∑ μ : Fin 4, lorentzFrame ψ x μ ν • cliffVec4 μ) *
              spinorBasisInv ψ x
          = ∑ μ : Fin 4, lorentzFrame ψ x μ ν •
              (spinorBasisMat ψ x * cliffVec4 μ * spinorBasisInv ψ x) := by
            rw [Matrix.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [Matrix.mul_smul, Matrix.smul_mul]
        _ = ∑ α : Fin 4, (lorentzFrameInv ψ x * lorentzFrame ψ x) α ν • cliffVec4 α := by
            simp_rw [hU_expand x, Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [← Finset.sum_smul]
            congr 1
            simp only [Matrix.mul_apply]
            exact Finset.sum_congr rfl fun μ _ => mul_comm _ _
        _ = cliffVec4 ν := by
            simp_rw [hA_mul_Λ x, Matrix.one_apply]
            rw [Finset.sum_eq_single ν]
            · simp
            · intro α _ hαν; simp [hαν]
            · intro h; exact absurd (Finset.mem_univ ν) h
    calc spinorBasisInv ψ x * cliffVec4 ν * spinorBasisMat ψ x
        = spinorBasisInv ψ x *
            (spinorBasisMat ψ x * (∑ μ : Fin 4, lorentzFrame ψ x μ ν • cliffVec4 μ) *
              spinorBasisInv ψ x) *
            spinorBasisMat ψ x := by rw [hconj]
      _ = (spinorBasisInv ψ x * spinorBasisMat ψ x) *
            (∑ μ : Fin 4, lorentzFrame ψ x μ ν • cliffVec4 μ) *
            (spinorBasisInv ψ x * spinorBasisMat ψ x) := by
            simp only [Matrix.mul_assoc]
      _ = ∑ μ : Fin 4, lorentzFrame ψ x μ ν • cliffVec4 μ := by
            rw [hinv_left x, Matrix.one_mul, Matrix.mul_one]
  have hΛ_trace : ∀ (x : Vec3) (μ ν : Fin 4),
      lorentzFrame ψ x μ ν =
        (1 / 8 : ℝ) * Matrix.trace
          ((cliffVec4 μ)ᵀ * (spinorBasisInv ψ x * cliffVec4 ν * spinorBasisMat ψ x)) := by
    intro x μ ν
    rw [hT_expand x ν, Matrix.mul_sum, Matrix.trace_sum]
    rw [Finset.sum_eq_single μ]
    · rw [Matrix.mul_smul, Matrix.trace_smul, cliffVec4_trace_ortho, smul_eq_mul]
      simp; ring
    · intro α _ hαμ
      rw [Matrix.mul_smul, Matrix.trace_smul, cliffVec4_trace_ortho]
      simp [Ne.symm hαμ]
    · intro h; exact absurd (Finset.mem_univ μ) h
  have hΨ_cd3 : ∀ r A : Fin 8, ContDiff ℝ 3 (fun y => spinorBasisMat ψ y r A) :=
    fun r A => hψ_cd A r
  have hΨinv_cd3 : ∀ A r : Fin 8, ContDiff ℝ 3 (fun y => spinorBasisInv ψ y A r) := by
    intro A r
    let cE0 : Fin 8 → Fin 8 → ℝ := fun p q => cliffE0 p q
    have hexp : (fun y => spinorBasisInv ψ y A r) = fun y =>
        ∑ p : Fin 8, ∑ q : Fin 8, (cE0 A p * cE0 q r) * ψ p y q := by
      ext y
      simp only [spinorBasisInv, spinorBasisMat, cE0, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [hexp]
    exact ContDiff.sum fun p _ => ContDiff.sum fun q _ => contDiff_const.mul (hψ_cd p q)
  have hΛ_cd3 : ∀ μ ν : Fin 4, ContDiff ℝ 3 (fun x : Vec3 => lorentzFrame ψ x μ ν) := by
    intro μ ν
    let cV : Fin 4 → Fin 8 → Fin 8 → ℝ := fun α p q => cliffVec4 α p q
    have hexp : (fun x : Vec3 => lorentzFrame ψ x μ ν) = fun x =>
        ∑ q : Fin 8, ∑ p : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8,
          ((1 / 8 : ℝ) * cV μ p q * cV ν a b) *
            spinorBasisInv ψ x p a * spinorBasisMat ψ x b q := by
      ext x
      rw [hΛ_trace x μ ν]
      simp only [cV, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hexp]
    exact ContDiff.sum fun q _ => ContDiff.sum fun p _ =>
      ContDiff.sum fun a _ => ContDiff.sum fun b _ =>
        (contDiff_const.mul (hΨinv_cd3 p a)).mul (hΨ_cd3 b q)
  have hΛ00 : ∀ x : Vec3,
      lorentzFrame ψ x 0 0 = (1 / 8 : ℝ) * ∑ A : Fin 8, ∑ r : Fin 8, (ψ A x r) ^ 2 ∧
      1 ≤ lorentzFrame ψ x 0 0 := by
    intro x
    have hE0_sq : cliffE0 * cliffE0 = 1 := by
      have h := cliffVec4_anticomm 0 0
      rw [cliffVec4_zero] at h
      ext p q
      have hpq := congrFun (congrFun h p) q
      simp only [minkowskiMetric4, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
        ↓reduceIte, smul_eq_mul] at hpq
      linarith
    have hE0_tr : cliffE0ᵀ = cliffE0 := by
      have h := cliffVec4_transpose 0
      simpa [cliffVec4_zero] using h
    have hfrob : lorentzFrame ψ x 0 0 =
        (1 / 8 : ℝ) * ∑ A : Fin 8, ∑ r : Fin 8, (ψ A x r) ^ 2 := by
      rw [hΛ_trace x 0 0, cliffVec4_zero, hE0_tr]
      have hmat :
          cliffE0 * (spinorBasisInv ψ x * cliffE0 * spinorBasisMat ψ x) =
            (spinorBasisMat ψ x)ᵀ * spinorBasisMat ψ x := by
        unfold spinorBasisInv
        calc cliffE0 * (cliffE0 * (spinorBasisMat ψ x)ᵀ * cliffE0 * cliffE0 * spinorBasisMat ψ x)
            = (cliffE0 * cliffE0) * (spinorBasisMat ψ x)ᵀ *
                (cliffE0 * cliffE0) * spinorBasisMat ψ x := by
              simp only [Matrix.mul_assoc]
          _ = (spinorBasisMat ψ x)ᵀ * spinorBasisMat ψ x := by
              rw [hE0_sq, Matrix.one_mul, Matrix.mul_one]
      rw [hmat]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        spinorBasisMat, Matrix.of_apply]
      congr 1
      refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun r _ => by ring
    refine ⟨hfrob, ?_⟩
    have h00_nn : 0 ≤ lorentzFrame ψ x 0 0 := by
      rw [hfrob]
      exact mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hcol0 := congrFun (congrFun (hΛ_ortho1 x) 0) 0
    simp only [minkowskiMetric4, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_neg, mul_one, mul_zero, add_zero, zero_add] at hcol0
    nlinarith [sq_nonneg (lorentzFrame ψ x 1 0),
      sq_nonneg (lorentzFrame ψ x 2 0), sq_nonneg (lorentzFrame ψ x 3 0)]
  -- Derivative of `T_mat ν x := spinorBasisInv ψ x * cliffVec4 ν * spinorBasisMat ψ x`
  have hd_T_trace : ∀ (j : Fin 3) (x : Vec3) (μ ν : Fin 4),
      pderiv3 j (fun y => lorentzFrame ψ y μ ν) x =
        (1 / 8 : ℝ) * Matrix.trace
          ((cliffVec4 μ)ᵀ *
            (spinorBasisInv ψ x *
              (senWittenConnMat3 g0 k0 x j * cliffVec4 ν -
                cliffVec4 ν * senWittenConnMat3 g0 k0 x j) *
              spinorBasisMat ψ x)) := by
    intro j x μ ν
    let cV : Fin 4 → Fin 8 → Fin 8 → ℝ := fun α p q => cliffVec4 α p q
    have hexp : (fun y : Vec3 => lorentzFrame ψ y μ ν) = fun y =>
        ∑ q : Fin 8, ∑ p : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8,
          (((1 / 8 : ℝ) * cV μ p q * cV ν a b) * spinorBasisInv ψ y p a) *
            spinorBasisMat ψ y b q := by
      ext y
      rw [hΛ_trace y μ ν]
      simp only [cV, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hexp]
    have hd_Ψ : ∀ a b : Fin 8, DifferentiableAt ℝ (fun y => spinorBasisMat ψ y a b) x :=
      fun a b => ((hΨ_cd3 a b).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiable
        one_ne_zero x
    have hd_Ψi : ∀ a b : Fin 8, DifferentiableAt ℝ (fun y => spinorBasisInv ψ y a b) x :=
      fun a b => ((hΨinv_cd3 a b).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiable
        one_ne_zero x
    have hs1 := pderiv3_sum j (x := x) Finset.univ
      (f := fun q y => ∑ p : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8,
        (((1 / 8 : ℝ) * cV μ p q * cV ν a b) * spinorBasisInv ψ y p a) *
          spinorBasisMat ψ y b q)
      (fun q _ => DifferentiableAt.fun_sum fun p _ =>
        DifferentiableAt.fun_sum fun a _ =>
          DifferentiableAt.fun_sum fun b _ =>
            ((hd_Ψi p a).const_mul _).fun_mul (hd_Ψ b q))
    rw [hs1]
    have hq_step : ∀ q : Fin 8,
        pderiv3 j (fun y => ∑ p : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8,
          (((1 / 8 : ℝ) * cV μ p q * cV ν a b) * spinorBasisInv ψ y p a) *
            spinorBasisMat ψ y b q) x =
        ∑ p : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8,
          ((1 / 8 : ℝ) * cliffVec4 μ p q * cliffVec4 ν a b) *
            ((spinorBasisInv ψ x * senWittenConnMat3 g0 k0 x j) p a *
                spinorBasisMat ψ x b q +
             spinorBasisInv ψ x p a *
                (-(senWittenConnMat3 g0 k0 x j * spinorBasisMat ψ x) b q)) := by
      intro q
      have hs2 := pderiv3_sum j (x := x) Finset.univ
        (f := fun p y => ∑ a : Fin 8, ∑ b : Fin 8,
          (((1 / 8 : ℝ) * cV μ p q * cV ν a b) * spinorBasisInv ψ y p a) *
            spinorBasisMat ψ y b q)
        (fun p _ => DifferentiableAt.fun_sum fun a _ =>
          DifferentiableAt.fun_sum fun b _ =>
            ((hd_Ψi p a).const_mul _).fun_mul (hd_Ψ b q))
      rw [hs2]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hs3 := pderiv3_sum j (x := x) Finset.univ
        (f := fun a y => ∑ b : Fin 8,
          (((1 / 8 : ℝ) * cV μ p q * cV ν a b) * spinorBasisInv ψ y p a) *
            spinorBasisMat ψ y b q)
        (fun a _ => DifferentiableAt.fun_sum fun b _ =>
          ((hd_Ψi p a).const_mul _).fun_mul (hd_Ψ b q))
      rw [hs3]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hs4 := pderiv3_sum j (x := x) Finset.univ
        (f := fun b y =>
          (((1 / 8 : ℝ) * cV μ p q * cV ν a b) * spinorBasisInv ψ y p a) *
            spinorBasisMat ψ y b q)
        (fun b _ => ((hd_Ψi p a).const_mul _).fun_mul (hd_Ψ b q))
      rw [hs4]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [pderiv3_mul j ((hd_Ψi p a).const_mul _) (hd_Ψ b q),
        pderiv3_const_mul j _ (hd_Ψi p a), hdΨ_inv j x p a, hdΨ j x b q]
      dsimp only [cV]; ring
    have hall :
        (∑ q : Fin 8, pderiv3 j (fun y => ∑ p : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8,
          (((1 / 8 : ℝ) * cV μ p q * cV ν a b) * spinorBasisInv ψ y p a) *
            spinorBasisMat ψ y b q) x) =
        ∑ q : Fin 8, ∑ p : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8,
          ((1 / 8 : ℝ) * cliffVec4 μ p q * cliffVec4 ν a b) *
            ((spinorBasisInv ψ x * senWittenConnMat3 g0 k0 x j) p a *
                spinorBasisMat ψ x b q +
             spinorBasisInv ψ x p a *
                (-(senWittenConnMat3 g0 k0 x j * spinorBasisMat ψ x) b q)) :=
      Finset.sum_congr rfl fun q _ => hq_step q
    rw [hall]
    have hmat_id :
        spinorBasisInv ψ x *
            (senWittenConnMat3 g0 k0 x j * cliffVec4 ν -
              cliffVec4 ν * senWittenConnMat3 g0 k0 x j) *
            spinorBasisMat ψ x =
          (spinorBasisInv ψ x * senWittenConnMat3 g0 k0 x j) * cliffVec4 ν *
              spinorBasisMat ψ x +
            spinorBasisInv ψ x * cliffVec4 ν *
              (-(senWittenConnMat3 g0 k0 x j * spinorBasisMat ψ x)) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_assoc]
      abel
    rw [hmat_id]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.add_apply, Matrix.neg_apply]
    let Ψi : Fin 8 → Fin 8 → ℝ := fun r s => spinorBasisInv ψ x r s
    let Ψm : Fin 8 → Fin 8 → ℝ := fun r s => spinorBasisMat ψ x r s
    let Ω : Fin 8 → Fin 8 → ℝ := fun r s => senWittenConnMat3 g0 k0 x j r s
    change (∑ q : Fin 8, ∑ p : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8,
        ((1 / 8 : ℝ) * cV μ p q * cV ν a b) *
          ((∑ i : Fin 8, Ψi p i * Ω i a) * Ψm b q +
            Ψi p a * (-(∑ i : Fin 8, Ω b i * Ψm i q)))) =
      (1 / 8 : ℝ) * ∑ q : Fin 8, ∑ p : Fin 8,
        cV μ p q *
          ((∑ b : Fin 8, (∑ a : Fin 8, (∑ i : Fin 8, Ψi p i * Ω i a) * cV ν a b) * Ψm b q) +
           (∑ b : Fin 8, (∑ a : Fin 8, Ψi p a * cV ν a b) * (-(∑ i : Fin 8, Ω b i * Ψm i q))))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [mul_add, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun a _ => by ring
  have hdΛ0 : ∀ (j : Fin 3) (x : Vec3) (μ : Fin 4),
      pderiv3 j (fun y => lorentzFrame ψ y μ 0) x =
        ∑ c : Fin 3,
          (∑ l : Fin 3, k0 x j l * choleskyE g0 x c l) * lorentzFrame ψ x μ c.succ := by
    intro j x μ
    rw [hd_T_trace j x μ 0, cliffVec4_zero,
      (senWittenConnMat3_comm_cliffE0_and_cliffEa (k0 := k0) hg_smooth hpos x j).1]
    simp_rw [← cliffVec4_succ]
    rw [Matrix.mul_sum, Finset.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      ← mul_assoc, mul_comm (1 / 8 : ℝ), mul_assoc, ← hΛ_trace x μ c.succ]
  have hdΛb : ∀ (j : Fin 3) (x : Vec3) (μ : Fin 4) (b : Fin 3),
      pderiv3 j (fun y => lorentzFrame ψ y μ b.succ) x =
        (∑ a : Fin 3, spinConn3 g0 x j a b * lorentzFrame ψ x μ a.succ) +
        (∑ l : Fin 3, k0 x j l * choleskyE g0 x b l) * lorentzFrame ψ x μ 0 := by
    intro j x μ b
    rw [hd_T_trace j x μ b.succ, cliffVec4_succ,
      (senWittenConnMat3_comm_cliffE0_and_cliffEa (k0 := k0) hg_smooth hpos x j).2 b]
    simp_rw [← cliffVec4_succ, ← cliffVec4_zero]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, mul_add]
    congr 1
    · rw [Matrix.mul_sum, Finset.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        ← mul_assoc, mul_comm (1 / 8 : ℝ), mul_assoc, ← hΛ_trace x μ a.succ]
    · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        ← mul_assoc, mul_comm (1 / 8 : ℝ), mul_assoc, ← hΛ_trace x μ 0]
  exact ⟨hΛ_cd3, hΛ_ortho1, hΛ_ortho2, hT_expand, hΛ00, hdΛ0, hdΛb⟩

/-! ### 2. Closed spacetime coframe `V^μ_j` and Poincaré radial line integral `X : ℝ³ → ℝ^{1+3}` -/

/-- Spacetime coframe `V^μ_j(x) = ∑_{b=1}^3 F_{jb}(x) Λ^μ_{b+1}(x)` along `ℝ³`. -/
def coframeV (g0 : Sym2Field3) (ψ : Fin 8 → SpinorField3) (x : Vec3) (μ : Fin 4) (j : Fin 3) :
    ℝ :=
  ∑ b : Fin 3, choleskyF g0 x j b * lorentzFrame ψ x μ b.succ

/-- Radial Poincaré potential `X^μ(x) = ∫_0^1 ∑_{j=1}^3 x^j V^μ_j(t x) dt`. -/
def poincareCoord4 (g0 : Sym2Field3) (ψ : Fin 8 → SpinorField3) (μ : Fin 4) (x : Vec3) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∑ j : Fin 3, x j * coframeV g0 ψ (t • x) μ j

/-- Isometric spacetime immersion `X : ℝ³ → ℝ^{1+3}` reconstructed from the parallel spinor basis
`ψ`. -/
def poincareEmbed4 (g0 : Sym2Field3) (ψ : Fin 8 → SpinorField3) (x : Vec3) : SpacetimePt4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => poincareCoord4 g0 ψ μ x

/-- Poincaré lemma on `ℝ³` for any `C³` closed `1`-form `W : ℝ³ → Fin 3 → ℝ`
(`∂_i W_j = ∂_j W_i`): the radial integral `F(x) = ∫_0^1 ∑_j x^j W_j(t x) dt` is `C³` smooth and
satisfies `HasFDerivAt F (∑_i W_i(x) dx^i) x` and `∂_i F(x) = W_i(x)` everywhere on `ℝ³`. -/
private lemma poincare_radial_closed_oneForm_C3
    {W : Vec3 → Fin 3 → ℝ}
    (hW_cd : ∀ j : Fin 3, ContDiff ℝ 3 (fun x => W x j))
    (hW_closed : ∀ (x : Vec3) (i j : Fin 3),
      pderiv3 i (fun y => W y j) x = pderiv3 j (fun y => W y i) x) :
    let F : Vec3 → ℝ := fun x => ∫ t in (0 : ℝ)..1, ∑ j : Fin 3, x j * W (t • x) j
    ContDiff ℝ 3 F ∧
    (∀ x : Vec3,
      HasFDerivAt F
        (∑ i : Fin 3, W x i • (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ)) x) ∧
    (∀ (i : Fin 3) (x : Vec3), pderiv3 i F x = W x i) := by
  intro F
  have hW_cd1 : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => W x j) := fun j =>
    (hW_cd j).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hW_diff : ∀ (j : Fin 3) (z : Vec3), DifferentiableAt ℝ (fun x => W x j) z := fun j z =>
    (hW_cd1 j).differentiable one_ne_zero z
  have hW_cont : ∀ j : Fin 3, Continuous (fun x => W x j) := fun j => (hW_cd j).continuous
  have hfderiv_cont : ∀ j : Fin 3, Continuous (fderiv ℝ (fun x => W x j)) := fun j =>
    (hW_cd1 j).continuous_fderiv one_ne_zero
  have hfderiv_expand : ∀ (j : Fin 3) (z v : Vec3),
      fderiv ℝ (fun x => W x j) z v = ∑ i : Fin 3, v i * pderiv3 i (fun y => W y j) z := by
    intro j z v
    have hv : v = ∑ i : Fin 3, v i • basisVec3 i := by
      ext k
      fin_cases k <;> simp [basisVec3, Fin.sum_univ_three, EuclideanSpace.single]
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    rfl
  have hF_fderiv : ∀ x₀ : Vec3,
      HasFDerivAt F
        (∑ i : Fin 3, W x₀ i • (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ)) x₀ := by
    intro x₀
    let L₀ : Vec3 →L[ℝ] ℝ := ∑ i : Fin 3, W x₀ i • (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ)
    -- Step 1: 1D FTC identity `L₀ h = ∫_0^1 (∑_j h_j W_j(t x₀) + t ∑_{i,j} h_i x₀_j ∂_i W_j(t x₀))`
    have hftc : ∀ h : Vec3,
        L₀ h = ∫ t in (0 : ℝ)..1,
          ((∑ j : Fin 3, h j * W (t • x₀) j) +
           ∑ j : Fin 3, x₀ j * fderiv ℝ (fun y => W y j) (t • x₀) (t • h)) := by
      intro h
      let γ : ℝ → ℝ := fun t => t * ∑ i : Fin 3, h i * W (t • x₀) i
      let γ' : ℝ → ℝ := fun t =>
        (∑ i : Fin 3, h i * W (t • x₀) i) +
        t * ∑ i : Fin 3, h i * (∑ j : Fin 3, x₀ j * pderiv3 j (fun y => W y i) (t • x₀))
      have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (γ' t) t := by
        intro t
        have h_smul : HasDerivAt (fun s : ℝ => s • x₀) x₀ t := by
          simpa [one_smul] using (hasDerivAt_id t).smul_const x₀
        have h_sum : HasDerivAt (fun s : ℝ => ∑ i : Fin 3, h i * W (s • x₀) i)
            (∑ i : Fin 3, h i * (∑ j : Fin 3, x₀ j * pderiv3 j (fun y => W y i) (t • x₀))) t := by
          refine HasDerivAt.fun_sum fun i _ => ?_
          have hcomp : HasDerivAt ((fun y => W y i) ∘ fun s : ℝ => s • x₀)
              (fderiv ℝ (fun y => W y i) (t • x₀) x₀) t :=
            (hW_diff i (t • x₀)).hasFDerivAt.comp_hasDerivAt t h_smul
          rw [hfderiv_expand i (t • x₀) x₀] at hcomp
          exact (show HasDerivAt (fun s : ℝ => W (s • x₀) i) _ t from hcomp).const_mul (h i)
        have hprod := (hasDerivAt_id t).fun_mul h_sum
        simpa [γ, γ', one_mul] using hprod
      have hγ'_cont : Continuous γ' := by
        refine (continuous_finsetSum _ fun i _ =>
          continuous_const.mul ((hW_cont i).comp (continuous_id.smul continuous_const))).add ?_
        refine continuous_id.mul (continuous_finsetSum _ fun i _ =>
          continuous_const.mul (continuous_finsetSum _ fun j _ => continuous_const.mul ?_))
        have hp_cont : Continuous (pderiv3 j (fun y => W y i)) := by
          have heq : pderiv3 j (fun y => W y i) =
              fun z => fderiv ℝ (fun y => W y i) z (basisVec3 j) := rfl
          rw [heq]
          exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec3 j)).continuous.comp (hfderiv_cont i))
        exact hp_cont.comp (continuous_id.smul continuous_const)
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hγ_deriv t) (hγ'_cont.intervalIntegrable 0 1)
      have hγ1 : γ 1 = L₀ h := by
        simp only [γ, L₀, one_mul, one_smul, _root_.sum_apply, _root_.smul_apply,
          EuclideanSpace.coe_proj, smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have hγ0 : γ 0 = 0 := by simp [γ]
      rw [hγ1, hγ0, sub_zero] at hint
      rw [← hint]
      refine intervalIntegral.integral_congr fun t _ => ?_
      dsimp only [γ']
      congr 1
      simp_rw [hfderiv_expand _ (t • x₀) (t • h)]
      simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [hW_closed (t • x₀) j i]
      ring
    -- Step 2: `isLittleO` bound via uniform continuity + boundedness of `fderiv (W · j)` on `B`
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc_pos
    let R : ℝ := ‖x₀‖ + 1
    let B : Set Vec3 := Metric.closedBall (0 : Vec3) R
    have hB_cpt : IsCompact B := isCompact_closedBall (0 : Vec3) R
    have hB_conv : Convex ℝ B := convex_closedBall (0 : Vec3) R
    have hB_ne : B.Nonempty := ⟨0, Metric.mem_closedBall_self (by dsimp [R]; positivity)⟩
    -- Uniform bound `M ≥ 1` on `∑_j ‖fderiv (W · j) z‖` for `z ∈ B`
    let gNorm : Vec3 → ℝ := fun z => 1 + ∑ j : Fin 3, ‖fderiv ℝ (fun y => W y j) z‖
    have hgNorm_cont : Continuous gNorm :=
      continuous_const.add (continuous_finsetSum _ fun j _ => (hfderiv_cont j).norm)
    obtain ⟨z_max, hz_max_mem, hz_max⟩ := hB_cpt.exists_isMaxOn hB_ne hgNorm_cont.continuousOn
    let M : ℝ := gNorm z_max
    have hM_pos : 0 < M := by
      have : 1 ≤ gNorm z_max := by
        dsimp [gNorm]
        linarith [Finset.sum_nonneg fun (j : Fin 3) (_ : j ∈ Finset.univ) =>
          norm_nonneg (fderiv ℝ (fun y => W y j) z_max)]
      linarith
    have hdf_le_M : ∀ (j : Fin 3) {z : Vec3}, z ∈ B → ‖fderiv ℝ (fun y => W y j) z‖ ≤ M := by
      intro j z hz
      have h1 : ‖fderiv ℝ (fun y => W y j) z‖ ≤ ∑ k : Fin 3, ‖fderiv ℝ (fun y => W y k) z‖ :=
        Finset.single_le_sum (f := fun k : Fin 3 => ‖fderiv ℝ (fun y => W y k) z‖)
          (fun k _ => norm_nonneg _) (Finset.mem_univ j)
      have h2 : gNorm z ≤ M := hz_max hz
      dsimp [gNorm] at h2
      linarith
    -- Uniform continuity of `fderiv (W · j)` on `B`
    let η : ℝ := c / (2 * (3 * ‖x₀‖ + 1))
    have hη_pos : 0 < η := div_pos hc_pos (by positivity)
    have huc_all : ∀ j : Fin 3,
        ∃ δj : ℝ, 0 < δj ∧ ∀ z₁ ∈ B, ∀ z₂ ∈ B, ‖z₁ - z₂‖ < δj →
          ‖fderiv ℝ (fun y => W y j) z₁ - fderiv ℝ (fun y => W y j) z₂‖ ≤ η := by
      intro j
      have huc := Metric.uniformContinuousOn_iff.mp
        (hB_cpt.uniformContinuousOn_of_continuous (hfderiv_cont j).continuousOn) η hη_pos
      rcases huc with ⟨δj, hδj_pos, hδj⟩
      exact ⟨δj, hδj_pos, fun z₁ hz₁ z₂ hz₂ hlt =>
        le_of_lt (by simpa [dist_eq_norm] using hδj z₁ hz₁ z₂ hz₂ (by simpa [dist_eq_norm] using hlt))⟩
    choose δf hδf_pos hδf_bound using huc_all
    let δ : ℝ := min (min 1 (c / (6 * M))) (min (δf 0) (min (δf 1) (δf 2)))
    have hδ_pos : 0 < δ := by
      refine lt_min (lt_min zero_lt_one (div_pos hc_pos (by positivity)))
        (lt_min (hδf_pos 0) (lt_min (hδf_pos 1) (hδf_pos 2)))
    have hδ_le_one : δ ≤ 1 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hδ_le_cM : δ ≤ c / (6 * M) := le_trans (min_le_left _ _) (min_le_right _ _)
    have hδ_le_f : ∀ j : Fin 3, δ ≤ δf j := by
      intro j
      fin_cases j
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    filter_upwards [Metric.ball_mem_nhds x₀ hδ_pos] with x hx_ball
    let h : Vec3 := x - x₀
    have hx_eq : x = x₀ + h := (add_sub_cancel x₀ x).symm
    have hh_lt_δ : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm, h] using hx_ball
    have hh_le_one : ‖h‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hh_lt_δ hδ_le_one)
    have h_coord_le : ∀ (v : Vec3) (j : Fin 3), |v j| ≤ ‖v‖ := fun v j => by
      rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      have hs := Finset.single_le_sum (f := fun k : Fin 3 => ‖v k‖ ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ j)
      simpa [Real.norm_eq_abs, sq_abs] using hs
    -- Combine the three integrals `F x - F x₀ - L₀ h` into a single integral on `[0, 1]`
    have hint_fx : IntervalIntegrable (fun t : ℝ => ∑ j : Fin 3, x j * W (t • x) j)
        volume 0 1 :=
      (continuous_finsetSum _ fun j _ =>
        continuous_const.mul ((hW_cont j).comp (continuous_id.smul continuous_const))).intervalIntegrable 0 1
    have hint_fx0 : IntervalIntegrable (fun t : ℝ => ∑ j : Fin 3, x₀ j * W (t • x₀) j)
        volume 0 1 :=
      (continuous_finsetSum _ fun j _ =>
        continuous_const.mul ((hW_cont j).comp (continuous_id.smul continuous_const))).intervalIntegrable 0 1
    have hint_L0 : IntervalIntegrable
        (fun t : ℝ =>
          (∑ j : Fin 3, h j * W (t • x₀) j) +
          ∑ j : Fin 3, x₀ j * fderiv ℝ (fun y => W y j) (t • x₀) (t • h)) volume 0 1 := by
      refine ((continuous_finsetSum _ fun j _ =>
        continuous_const.mul ((hW_cont j).comp (continuous_id.smul continuous_const))).add
        (continuous_finsetSum _ fun j _ => continuous_const.mul ?_)).intervalIntegrable 0 1
      have h1 : Continuous (fun t : ℝ =>
          (fderiv ℝ (fun y => W y j) (t • x₀), t • h)) :=
        ((hfderiv_cont j).comp (continuous_id.smul continuous_const)).prodMk
          (continuous_id.smul continuous_const)
      exact isBoundedBilinearMap_apply.continuous.comp h1
    have hdiff_int :
        F x - F x₀ - L₀ h =
          ∫ t in (0 : ℝ)..1,
            ((∑ j : Fin 3, h j * (W (t • x) j - W (t • x₀) j)) +
             ∑ j : Fin 3, x₀ j *
               (W (t • x) j - W (t • x₀) j -
                 fderiv ℝ (fun y => W y j) (t • x₀) (t • h))) := by
      dsimp only [F]
      rw [hftc h, ← intervalIntegral.integral_sub hint_fx hint_fx0,
        ← intervalIntegral.integral_sub (hint_fx.sub hint_fx0) hint_L0]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [hx_eq, PiLp.add_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hdiff_int]
    -- Pointwise bound on `[0, 1]`
    have hpt_bound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        ‖(∑ j : Fin 3, h j * (W (t • x) j - W (t • x₀) j)) +
          ∑ j : Fin 3, x₀ j *
            (W (t • x) j - W (t • x₀) j -
              fderiv ℝ (fun y => W y j) (t • x₀) (t • h))‖ ≤ c * ‖h‖ := by
      intro t ht
      have ht0 : 0 ≤ t := le_of_lt ht.1
      have ht1 : t ≤ 1 := ht.2
      have htx_mem : t • x ∈ B := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0,
          hx_eq]
        calc t * ‖x₀ + h‖ ≤ 1 * (‖x₀‖ + ‖h‖) :=
              mul_le_mul ht1 (norm_add_le x₀ h) (norm_nonneg _) zero_le_one
          _ ≤ ‖x₀‖ + 1 := by linarith
      have htx0_mem : t • x₀ ∈ B := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
        calc t * ‖x₀‖ ≤ 1 * ‖x₀‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg x₀)
          _ ≤ ‖x₀‖ + 1 := by linarith
      have hdiff_tx : t • x - t • x₀ = t • h := by rw [← smul_sub]
      have hnorm_th_le : ‖t • h‖ ≤ ‖h‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
        exact mul_le_of_le_one_left (norm_nonneg h) ht1
      -- First sum bound: `≤ (c / 2) * ‖h‖`
      have hsum1 :
          ‖∑ j : Fin 3, h j * (W (t • x) j - W (t • x₀) j)‖ ≤ (c / 2) * ‖h‖ := by
        have hj1 : ∀ j : Fin 3,
            ‖W (t • x) j - W (t • x₀) j‖ ≤ M * ‖h‖ := by
          intro j
          have hmvt := hB_conv.norm_image_sub_le_of_norm_fderiv_le
            (f := fun y => W y j) (fun z _ => hW_diff j z)
            (fun z hz => hdf_le_M j hz) htx0_mem htx_mem
          rw [hdiff_tx] at hmvt
          exact le_trans hmvt (mul_le_mul_of_nonneg_left hnorm_th_le (le_of_lt hM_pos))
        calc ‖∑ j : Fin 3, h j * (W (t • x) j - W (t • x₀) j)‖
            ≤ ∑ j : Fin 3, ‖h j * (W (t • x) j - W (t • x₀) j)‖ := norm_sum_le _ _
          _ ≤ ∑ _j : Fin 3, ‖h‖ * (M * ‖h‖) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [norm_mul, Real.norm_eq_abs]
              exact mul_le_mul (h_coord_le h j) (hj1 j) (norm_nonneg _) (norm_nonneg h)
          _ = (3 * M * ‖h‖) * ‖h‖ := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
          _ ≤ (c / 2) * ‖h‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
              have h1 : 3 * M * ‖h‖ ≤ 3 * M * (c / (6 * M)) :=
                mul_le_mul_of_nonneg_left
                  (le_trans (le_of_lt hh_lt_δ) hδ_le_cM) (by positivity)
              have h2 : 3 * M * (c / (6 * M)) = c / 2 := by
                field_simp [ne_of_gt hM_pos]; ring
              linarith
      -- Second sum bound: `≤ (c / 2) * ‖h‖`
      have hsum2 :
          ‖∑ j : Fin 3, x₀ j *
            (W (t • x) j - W (t • x₀) j -
              fderiv ℝ (fun y => W y j) (t • x₀) (t • h))‖ ≤ (c / 2) * ‖h‖ := by
        have hj2 : ∀ j : Fin 3,
            ‖W (t • x) j - W (t • x₀) j -
              fderiv ℝ (fun y => W y j) (t • x₀) (t • h)‖ ≤ η * ‖h‖ := by
          intro j
          let L_j : Vec3 →L[ℝ] ℝ := fderiv ℝ (fun y => W y j) (t • x₀)
          let g_j : Vec3 → ℝ := fun z => W z j - L_j z
          let S_seg : Set Vec3 := segment ℝ (t • x₀) (t • x)
          have hS_conv : Convex ℝ S_seg := convex_segment (t • x₀) (t • x)
          have hS_sub_B : S_seg ⊆ B := hB_conv.segment_subset htx0_mem htx_mem
          have hg_diff : ∀ z ∈ S_seg, DifferentiableAt ℝ g_j z := fun z _ =>
            (hW_diff j z).sub L_j.differentiableAt
          have hg_fderiv_le : ∀ z ∈ S_seg, ‖fderiv ℝ g_j z‖ ≤ η := by
            intro z hz
            have hdf_eq : fderiv ℝ g_j z = fderiv ℝ (fun y => W y j) z - L_j :=
              ((hW_diff j z).hasFDerivAt.sub L_j.hasFDerivAt).fderiv
            rw [hdf_eq]
            have hz_dist : ‖z - t • x₀‖ < δf j := by
              dsimp only [S_seg] at hz
              rw [segment_eq_image] at hz
              rcases hz with ⟨s, hs, rfl⟩
              have hsub : ((1 - s) • (t • x₀) + s • (t • x)) - t • x₀ = (s * t) • h := by
                ext k
                simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                  hx_eq]
                ring
              rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs.1 ht0)]
              have hst_le : s * t ≤ 1 := by nlinarith [hs.1, hs.2, ht0, ht1]
              calc (s * t) * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right hst_le (norm_nonneg h)
                _ = ‖h‖ := one_mul _
                _ < δ := hh_lt_δ
                _ ≤ δf j := hδ_le_f j
            exact hδf_bound j z (hS_sub_B hz) (t • x₀) htx0_mem hz_dist
          have hmvt := hS_conv.norm_image_sub_le_of_norm_fderiv_le hg_diff hg_fderiv_le
            (left_mem_segment ℝ (t • x₀) (t • x)) (right_mem_segment ℝ (t • x₀) (t • x))
          have hval : g_j (t • x) - g_j (t • x₀) =
              W (t • x) j - W (t • x₀) j - L_j (t • h) := by
            dsimp [g_j]
            have hlin : L_j (t • x) - L_j (t • x₀) = L_j (t • h) := by
              rw [← map_sub, hdiff_tx]
            linarith
          rw [hval, hdiff_tx] at hmvt
          exact le_trans hmvt (mul_le_mul_of_nonneg_left hnorm_th_le (le_of_lt hη_pos))
        calc ‖∑ j : Fin 3, x₀ j *
                (W (t • x) j - W (t • x₀) j -
                  fderiv ℝ (fun y => W y j) (t • x₀) (t • h))‖
            ≤ ∑ j : Fin 3, ‖x₀ j *
                (W (t • x) j - W (t • x₀) j -
                  fderiv ℝ (fun y => W y j) (t • x₀) (t • h))‖ := norm_sum_le _ _
          _ ≤ ∑ _j : Fin 3, ‖x₀‖ * (η * ‖h‖) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [norm_mul, Real.norm_eq_abs]
              exact mul_le_mul (h_coord_le x₀ j) (hj2 j) (norm_nonneg _) (norm_nonneg x₀)
          _ = (3 * ‖x₀‖ * η) * ‖h‖ := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
          _ ≤ (c / 2) * ‖h‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
              have hden : 0 < 3 * ‖x₀‖ + 1 := by positivity
              have h1 : 3 * ‖x₀‖ * η ≤ (3 * ‖x₀‖ + 1) * η :=
                mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hη_pos)
              have h2 : (3 * ‖x₀‖ + 1) * η = c / 2 := by
                dsimp [η]; field_simp [ne_of_gt hden]
              linarith
      calc ‖(∑ j : Fin 3, h j * (W (t • x) j - W (t • x₀) j)) +
            ∑ j : Fin 3, x₀ j *
              (W (t • x) j - W (t • x₀) j -
                fderiv ℝ (fun y => W y j) (t • x₀) (t • h))‖
          ≤ ‖∑ j : Fin 3, h j * (W (t • x) j - W (t • x₀) j)‖ +
            ‖∑ j : Fin 3, x₀ j *
              (W (t • x) j - W (t • x₀) j -
                fderiv ℝ (fun y => W y j) (t • x₀) (t • h))‖ := norm_add_le _ _
        _ ≤ (c / 2) * ‖h‖ + (c / 2) * ‖h‖ := add_le_add hsum1 hsum2
        _ = c * ‖h‖ := by ring
    have hpt_uIoc : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖(∑ j : Fin 3, h j * (W (t • x) j - W (t • x₀) j)) +
          ∑ j : Fin 3, x₀ j *
            (W (t • x) j - W (t • x₀) j -
              fderiv ℝ (fun y => W y j) (t • x₀) (t • h))‖ ≤ c * ‖h‖ := by
      rwa [Set.uIoc_of_le zero_le_one]
    have hint_bound := intervalIntegral.norm_integral_le_of_norm_le_const hpt_uIoc
    have h1 : |1 - (0 : ℝ)| = 1 := by norm_num
    rw [h1, mul_one] at hint_bound
    exact hint_bound
  have hpderiv : ∀ (i : Fin 3) (x : Vec3), pderiv3 i F x = W x i := by
    intro i x
    unfold pderiv3
    rw [(hF_fderiv x).fderiv]
    fin_cases i <;>
      simp [_root_.smul_apply, basisVec3, Fin.sum_univ_three, EuclideanSpace.single]
  have hF_diff : Differentiable ℝ F := fun x => (hF_fderiv x).differentiableAt
  have hfderiv_eq : fderiv ℝ F =
      fun x => ∑ i : Fin 3, W x i • (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) := by
    ext x v
    rw [(hF_fderiv x).fderiv]
  have hfderiv_cd3 : ContDiff ℝ 3 (fderiv ℝ F) := by
    rw [hfderiv_eq]
    refine ContDiff.sum fun i _ => ?_
    let smulProj : ℝ →L[ℝ] (Vec3 →L[ℝ] ℝ) :=
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ)
    have hcomp : (fun x : Vec3 => W x i • (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ)) =
        fun x => smulProj (W x i) := by
      ext x v; simp [smulProj]
    rw [hcomp]
    exact smulProj.contDiff.comp (hW_cd i)
  have hF_cd3 : ContDiff ℝ 3 F := by
    have hsucc : ((2 : WithTop ℕ∞) + 1) = 3 := by norm_num
    rw [← hsucc, contDiff_succ_iff_fderiv]
    exact ⟨hF_diff, fun h => by simp at h,
      hfderiv_cd3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)⟩
  exact ⟨hF_cd3, hF_fderiv, hpderiv⟩

/-- Closedness of `coframeV` (`∂_i V^μ_j = ∂_j V^μ_i`), `C³` smoothness of `poincareEmbed4`, and
exact isometric Cauchy initial-data induction (`InducesCauchyData4`) into flat 4D Minkowski
spacetime `(ℝ^{1+3}, m)`. -/
theorem poincareEmbed4_inducesCauchyData4
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => k0 x i j))
    (hvac : SatisfiesVacuumConstraints3 g0 k0 Set.univ)
    (hh_c0 : ∀ i j : Fin 3,
      Tendsto (fun x : Vec3 => g0 x i j - euclidMetric3 x i j) (cocompact Vec3) (nhds 0))
    (hdh_L2 : ∀ a i j : Fin 3,
      MemLp (pderiv3 a (fun x => g0 x i j)) 2 (volume : Measure Vec3))
    (hdh_L3 : ∀ a i j : Fin 3,
      MemLp (pderiv3 a (fun x => g0 x i j)) 3 (volume : Measure Vec3))
    (hk_L2 : ∀ i j : Fin 3, MemLp (fun x : Vec3 => k0 x i j) 2 (volume : Measure Vec3))
    (hk_L3 : ∀ i j : Fin 3, MemLp (fun x : Vec3 => k0 x i j) 3 (volume : Measure Vec3))
    {ψ : Fin 8 → SpinorField3}
    (hψ_cd : ∀ A r : Fin 8, ContDiff ℝ 3 (fun x : Vec3 => ψ A x r))
    (hψ_L6 : ∀ A r : Fin 8,
      MemLp (fun x : Vec3 => ψ A x r - (Pi.single A (1 : ℝ) : Spinor8) r) 6
        (volume : Measure Vec3))
    (hψ_cov : ∀ (A : Fin 8) (x : Vec3) (j : Fin 3), senWittenCov3 g0 k0 (ψ A) x j = 0) :
    (∀ (x : Vec3) (μ : Fin 4) (i j : Fin 3),
      pderiv3 i (fun y => coframeV g0 ψ y μ j) x =
        (∑ m : Fin 3, christoffel3 g0 x m i j * coframeV g0 ψ x μ m) +
        k0 x i j * lorentzFrame ψ x μ 0) ∧
    (∀ (μ : Fin 4), ContDiff ℝ 3 (poincareCoord4 g0 ψ μ)) ∧
    (∀ (μ : Fin 4) (j : Fin 3) (x : Vec3),
      pderiv3 j (poincareCoord4 g0 ψ μ) x = coframeV g0 ψ x μ j) ∧
    InducesCauchyData4 minkowskiMetric4 Set.univ
      (fun _ => ![1, 0, 0, 0])
      (poincareEmbed4 g0 ψ)
      (fun x μ => lorentzFrame ψ x μ 0)
      g0 k0 := by
  have hpos : IsRiemannianMetric3 g0 Set.univ := hvac.riemannian
  obtain ⟨hΛ_cd3, hΛ_ortho1, _, _, hΛ00, hdΛ0, hdΛb⟩ :=
    lorentzFrame_ortho_and_transport hg_smooth hk_smooth hpos hh_c0
      hdh_L2 hdh_L3 hk_L2 hk_L3 hψ_cd hψ_L6 hψ_cov
  obtain ⟨hF_cd3, _, _, _, _⟩ := contDiff_cholesky_all hg_smooth hpos
  have hdF_id := (spinConn3_and_curv3_identities hg_smooth hpos).2.2.2.1
  have hFE : ∀ x : Vec3, choleskyF g0 x * choleskyE g0 x = 1 := fun x =>
    (cholesky_algebraic_identities (hpos x (Set.mem_univ x))).2.2.2.2.2.2.1
  have hFFt : ∀ x : Vec3, choleskyF g0 x * (choleskyF g0 x)ᵀ = g0 x := fun x =>
    (cholesky_algebraic_identities (hpos x (Set.mem_univ x))).2.2.2.2.1
  have hV_cd3 : ∀ (μ : Fin 4) (j : Fin 3), ContDiff ℝ 3 (fun x => coframeV g0 ψ x μ j) :=
    fun μ j => ContDiff.sum fun b _ => (hF_cd3 j b).mul (hΛ_cd3 μ b.succ)
  -- Covariant derivative / Gauss-Weingarten formula for `∂_i V^μ_j`
  have hdV : ∀ (x : Vec3) (μ : Fin 4) (i j : Fin 3),
      pderiv3 i (fun y => coframeV g0 ψ y μ j) x =
        (∑ m : Fin 3, christoffel3 g0 x m i j * coframeV g0 ψ x μ m) +
        k0 x i j * lorentzFrame ψ x μ 0 := by
    intro x μ i j
    unfold coframeV
    have hdF_x : ∀ b : Fin 3, DifferentiableAt ℝ (fun y => choleskyF g0 y j b) x := fun b =>
      ((hF_cd3 j b).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiable one_ne_zero x
    have hdΛ_x : ∀ b : Fin 3, DifferentiableAt ℝ (fun y => lorentzFrame ψ y μ b.succ) x :=
      fun b =>
        ((hΛ_cd3 μ b.succ).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiable
          one_ne_zero x
    rw [pderiv3_sum i (x := x) Finset.univ
      (f := fun b y => choleskyF g0 y j b * lorentzFrame ψ y μ b.succ)
      (fun b _ => (hdF_x b).fun_mul (hdΛ_x b))]
    have hterm : ∀ b : Fin 3,
        pderiv3 i (fun y => choleskyF g0 y j b * lorentzFrame ψ y μ b.succ) x =
          ((∑ m : Fin 3, christoffel3 g0 x m i j * choleskyF g0 x m b) -
            ∑ a : Fin 3, choleskyF g0 x j a * spinConn3 g0 x i b a) *
            lorentzFrame ψ x μ b.succ +
          choleskyF g0 x j b *
            ((∑ a : Fin 3, spinConn3 g0 x i a b * lorentzFrame ψ x μ a.succ) +
             (∑ l : Fin 3, k0 x i l * choleskyE g0 x b l) * lorentzFrame ψ x μ 0) := by
      intro b
      rw [pderiv3_mul i (hdF_x b) (hdΛ_x b), hdΛb i x μ b]
      have h1 := hdF_id x i j b
      have h2 : pderiv3 i (fun y => choleskyF g0 y j b) x =
          (∑ m : Fin 3, christoffel3 g0 x m i j * choleskyF g0 x m b) -
            ∑ a : Fin 3, choleskyF g0 x j a * spinConn3 g0 x i b a := by
        linarith
      rw [h2]
    simp_rw [hterm]
    have hspin_cancel :
        (∑ b : Fin 3, (∑ a : Fin 3, choleskyF g0 x j a * spinConn3 g0 x i b a) *
            lorentzFrame ψ x μ b.succ) =
        ∑ b : Fin 3, choleskyF g0 x j b *
            (∑ a : Fin 3, spinConn3 g0 x i a b * lorentzFrame ψ x μ a.succ) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    have hchris_swap :
        (∑ b : Fin 3, (∑ m : Fin 3, christoffel3 g0 x m i j * choleskyF g0 x m b) *
            lorentzFrame ψ x μ b.succ) =
        ∑ m : Fin 3, christoffel3 g0 x m i j *
            (∑ b : Fin 3, choleskyF g0 x m b * lorentzFrame ψ x μ b.succ) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun b _ => by ring
    have hk_collapse :
        (∑ b : Fin 3, choleskyF g0 x j b *
            ((∑ l : Fin 3, k0 x i l * choleskyE g0 x b l) * lorentzFrame ψ x μ 0)) =
        k0 x i j * lorentzFrame ψ x μ 0 := by
      have h1 :
          (∑ b : Fin 3, choleskyF g0 x j b *
              ((∑ l : Fin 3, k0 x i l * choleskyE g0 x b l) * lorentzFrame ψ x μ 0)) =
          (∑ l : Fin 3, k0 x i l * (choleskyF g0 x * choleskyE g0 x) j l) *
            lorentzFrame ψ x μ 0 := by
        simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ => by ring
      rw [h1, hFE x]
      simp only [Matrix.one_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [Ne.symm hlj]
      · intro h; exact absurd (Finset.mem_univ j) h
    simp only [sub_mul, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hspin_cancel, hchris_swap, hk_collapse]
    ring
  have hV_closed : ∀ (μ : Fin 4) (x : Vec3) (i j : Fin 3),
      pderiv3 i (fun y => coframeV g0 ψ y μ j) x =
        pderiv3 j (fun y => coframeV g0 ψ y μ i) x := by
    intro μ x i j
    rw [hdV x μ i j, hdV x μ j i]
    have hksym : k0 x i j = k0 x j i := by
      have h := hvac.symExtrinsic x (Set.mem_univ x)
      simpa [Matrix.transpose_apply] using congrFun (congrFun h j) i
    rw [hksym]
    have hg_sym : ∀ y : Vec3, (g0 y).IsSymm := fun y =>
      Matrix.isHermitian_iff_isSymm.mp (hpos y (Set.mem_univ y)).isHermitian
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [christoffel3_symm hg_sym x m i j]
  have hpoinc : ∀ μ : Fin 4,
      ContDiff ℝ 3 (poincareCoord4 g0 ψ μ) ∧
      (∀ (j : Fin 3) (x : Vec3), pderiv3 j (poincareCoord4 g0 ψ μ) x = coframeV g0 ψ x μ j) := by
    intro μ
    have h := poincare_radial_closed_oneForm_C3
      (W := fun x j => coframeV g0 ψ x μ j) (fun j => hV_cd3 μ j) (hV_closed μ)
    exact ⟨h.1, h.2.2⟩
  have hX_cd3 : ContDiff ℝ 3 (poincareEmbed4 g0 ψ) := by
    have hexp : poincareEmbed4 g0 ψ =
        fun x : Vec3 => ∑ μ : Fin 4, poincareCoord4 g0 ψ μ x • basisE4 μ := by
      ext x α
      fin_cases α <;>
        simp [poincareEmbed4, basisE4, Fin.sum_univ_four, EuclideanSpace.single]
    rw [hexp]
    exact ContDiff.sum fun μ _ => (hpoinc μ).1.smul contDiff_const
  have hpderiv_X : ∀ (j : Fin 3) (x : Vec3) (μ : Fin 4),
      pderiv3 j (fun y => poincareEmbed4 g0 ψ y μ) x = coframeV g0 ψ x μ j :=
    fun j x μ => (hpoinc μ).2 j x
  -- Verify all 8 fields of `InducesCauchyData4`
  refine ⟨hdV, fun μ => (hpoinc μ).1, fun μ j x => (hpoinc μ).2 j x, ?_⟩
  refine
    { mapsTo := fun _ => Set.mem_univ _
      contDiff_ι := hX_cd3
      contDiff_n := fun α => (hΛ_cd3 α 0).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
      unit_timelike_n := ?_
      future_directed_n := ?_
      normal_to_slice := ?_
      induced_metric := ?_
      second_fundamental := ?_ }
  · intro x
    have h00 := congrFun (congrFun (hΛ_ortho1 x) 0) 0
    simp only [minkowskiMetric4, dotProduct, Matrix.mulVec, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_four, Fin.isValue,
      Fin.reduceEq, ↓reduceIte] at h00 ⊢
    linarith
  · intro x
    have h1 := (hΛ00 x).2
    simp only [minkowskiMetric4, dotProduct, Matrix.mulVec, Matrix.diagonal_apply,
      Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
    linarith
  · intro x i
    simp_rw [hpderiv_X i x, coframeV]
    have hcol : ∀ b : Fin 3,
        (∑ α : Fin 4, ∑ β : Fin 4,
          minkowskiMetric4 (poincareEmbed4 g0 ψ x) α β *
            lorentzFrame ψ x α 0 * lorentzFrame ψ x β b.succ) = 0 := by
      intro b
      have h0b := congrFun (congrFun (hΛ_ortho1 x) 0) b.succ
      have hne : (0 : Fin 4) ≠ b.succ := (Fin.succ_ne_zero b).symm
      have hrhs : minkowskiMetric4 0 0 b.succ = 0 := by
        simp [minkowskiMetric4, hne]
      rw [hrhs] at h0b
      refine Eq.trans ?_ h0b
      simp only [minkowskiMetric4, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun α _ => by ring
    have hexpand :
        (∑ α : Fin 4, ∑ β : Fin 4,
          minkowskiMetric4 (poincareEmbed4 g0 ψ x) α β * lorentzFrame ψ x α 0 *
            ∑ b : Fin 3, choleskyF g0 x i b * lorentzFrame ψ x β b.succ) =
        ∑ b : Fin 3, choleskyF g0 x i b *
          (∑ α : Fin 4, ∑ β : Fin 4,
            minkowskiMetric4 (poincareEmbed4 g0 ψ x) α β *
              lorentzFrame ψ x α 0 * lorentzFrame ψ x β b.succ) := by
      simp only [Fin.sum_univ_four, Fin.sum_univ_three]
      ring
    rw [hexpand]
    simp [hcol]
  · intro x i j
    simp_rw [hpderiv_X i x, hpderiv_X j x, coframeV]
    have hab : ∀ a b : Fin 3,
        (∑ α : Fin 4, ∑ β : Fin 4,
          minkowskiMetric4 (poincareEmbed4 g0 ψ x) α β *
            lorentzFrame ψ x α a.succ * lorentzFrame ψ x β b.succ) =
        if a = b then (1 : ℝ) else 0 := by
      intro a b
      have h := congrFun (congrFun (hΛ_ortho1 x) a.succ) b.succ
      have hne_a : a.succ ≠ 0 := Fin.succ_ne_zero a
      have hrhs : minkowskiMetric4 0 a.succ b.succ = if a = b then (1 : ℝ) else 0 := by
        simp [minkowskiMetric4, Matrix.diagonal_apply, Fin.succ_inj, hne_a]
      rw [hrhs] at h
      refine Eq.trans ?_ h
      simp only [minkowskiMetric4, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun α _ => by ring
    have hexpand :
        (∑ α : Fin 4, ∑ β : Fin 4,
          minkowskiMetric4 (poincareEmbed4 g0 ψ x) α β *
            (∑ a : Fin 3, choleskyF g0 x i a * lorentzFrame ψ x α a.succ) *
            (∑ b : Fin 3, choleskyF g0 x j b * lorentzFrame ψ x β b.succ)) =
        ∑ a : Fin 3, ∑ b : Fin 3,
          choleskyF g0 x i a * choleskyF g0 x j b *
            (∑ α : Fin 4, ∑ β : Fin 4,
              minkowskiMetric4 (poincareEmbed4 g0 ψ x) α β *
                lorentzFrame ψ x α a.succ * lorentzFrame ψ x β b.succ) := by
      simp only [Fin.sum_univ_four, Fin.sum_univ_three]
      ring
    rw [hexpand]
    simp_rw [hab]
    have hdiag :
        (∑ a : Fin 3, ∑ b : Fin 3,
          choleskyF g0 x i a * choleskyF g0 x j b * (if a = b then (1 : ℝ) else 0)) =
        (choleskyF g0 x * (choleskyF g0 x)ᵀ) i j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [Ne.symm hba]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hdiag, hFFt x]
  · intro x i j
    simp_rw [christoffel4_minkowskiMetric4, zero_mul, Finset.sum_const_zero, add_zero,
      hdΛ0 i x, hpderiv_X j x, coframeV]
    have hab : ∀ c b : Fin 3,
        (∑ α : Fin 4, ∑ β : Fin 4,
          minkowskiMetric4 (poincareEmbed4 g0 ψ x) α β *
            lorentzFrame ψ x α c.succ * lorentzFrame ψ x β b.succ) =
        if c = b then (1 : ℝ) else 0 := by
      intro c b
      have h := congrFun (congrFun (hΛ_ortho1 x) c.succ) b.succ
      have hne_c : c.succ ≠ 0 := Fin.succ_ne_zero c
      have hrhs : minkowskiMetric4 0 c.succ b.succ = if c = b then (1 : ℝ) else 0 := by
        simp [minkowskiMetric4, Matrix.diagonal_apply, Fin.succ_inj, hne_c]
      rw [hrhs] at h
      refine Eq.trans ?_ h
      simp only [minkowskiMetric4, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun α _ => by ring
    let K_mat : Fin 3 → ℝ := fun c => ∑ l : Fin 3, k0 x i l * choleskyE g0 x c l
    change (∑ α : Fin 4, ∑ β : Fin 4,
        minkowskiMetric4 (poincareEmbed4 g0 ψ x) α β *
          (∑ c : Fin 3, K_mat c * lorentzFrame ψ x α c.succ) *
          (∑ b : Fin 3, choleskyF g0 x j b * lorentzFrame ψ x β b.succ)) = k0 x i j
    have hexpand :
        (∑ α : Fin 4, ∑ β : Fin 4,
          minkowskiMetric4 (poincareEmbed4 g0 ψ x) α β *
            (∑ c : Fin 3, K_mat c * lorentzFrame ψ x α c.succ) *
            (∑ b : Fin 3, choleskyF g0 x j b * lorentzFrame ψ x β b.succ)) =
        ∑ c : Fin 3, ∑ b : Fin 3,
          K_mat c * choleskyF g0 x j b *
            (∑ α : Fin 4, ∑ β : Fin 4,
              minkowskiMetric4 (poincareEmbed4 g0 ψ x) α β *
                lorentzFrame ψ x α c.succ * lorentzFrame ψ x β b.succ) := by
      simp only [Fin.sum_univ_four, Fin.sum_univ_three]
      ring
    rw [hexpand]
    simp_rw [hab]
    have hdiag :
        (∑ c : Fin 3, ∑ b : Fin 3,
          K_mat c * choleskyF g0 x j b * (if c = b then (1 : ℝ) else 0)) =
        ∑ l : Fin 3, k0 x i l * (choleskyF g0 x * choleskyE g0 x) j l := by
      have h1 :
          (∑ c : Fin 3, ∑ b : Fin 3,
            K_mat c * choleskyF g0 x j b * (if c = b then (1 : ℝ) else 0)) =
          ∑ c : Fin 3, K_mat c * choleskyF g0 x j c := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single c]
        · simp
        · intro b _ hbc; simp [Ne.symm hbc]
        · intro h; exact absurd (Finset.mem_univ c) h
      rw [h1]
      dsimp only [K_mat]
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun c _ => by ring
    rw [hdiag, hFE x]
    simp only [Matrix.one_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj; simp [Ne.symm hlj]
    · intro h; exact absurd (Finset.mem_univ j) h

/-! ### 3. Hadamard global `C³` spatial diffeomorphism `Φ : ℝ³ ≃ ℝ³` and spacelike graph `f` -/

/-- **Hadamard's Global `C³` Diffeomorphism Theorem on `ℝ³`**:
Every `C³` map `Φ_map : ℝ³ → ℝ³` whose Fréchet derivative is uniformly coercive
(`c₀ ‖v‖ ≤ ‖dΦ_x(v)‖` for all `x, v ∈ ℝ³` with `c₀ > 0`) is bijective and defines a global `C³`
diffeomorphism `Φ : ℝ³ ≃ ℝ³` (`ContDiff ℝ 3 Φ` and `ContDiff ℝ 3 Φ.symm`) whose inverse has
pointwise Fréchet derivative `(dΦ_x)⁻¹`. -/
theorem hadamard_global_diffeo3
    {Φ_map : Vec3 → Vec3} {c0 : ℝ}
    (hc0_pos : 0 < c0)
    (hΦ_cd : ContDiff ℝ 3 Φ_map)
    (hcoerc : ∀ x v : Vec3, c0 * ‖v‖ ≤ ‖fderiv ℝ Φ_map x v‖) :
    ∃ Φ : Vec3 ≃ Vec3,
      (⇑Φ = Φ_map) ∧
      ContDiff ℝ 3 Φ ∧
      ContDiff ℝ 3 Φ.symm ∧
      ∀ y w : Vec3,
        fderiv ℝ Φ (Φ.symm y) (fderiv ℝ Φ.symm y w) = w ∧
        ‖fderiv ℝ Φ.symm y w‖ ≤ c0⁻¹ * ‖w‖ := by
  have hc0_ne : c0 ≠ 0 := ne_of_gt hc0_pos
  have hΦ_cd1 : ContDiff ℝ 1 Φ_map := hΦ_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hΦ_diff : Differentiable ℝ Φ_map := hΦ_cd1.differentiable one_ne_zero
  have hΦ_cont : Continuous Φ_map := hΦ_cd.continuous
  -- Pointwise continuous linear equivalence `e x : Vec3 ≃L[ℝ] Vec3` representing `fderiv ℝ Φ_map x`
  have hinj_L : ∀ x : Vec3, Function.Injective (fderiv ℝ Φ_map x) := by
    intro x u v huv
    have h0 : fderiv ℝ Φ_map x (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hle := hcoerc x (u - v)
    rw [h0, norm_zero] at hle
    have hnorm0 : ‖u - v‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle hc0_pos) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hsurj_L : ∀ x : Vec3, Function.Surjective (fderiv ℝ Φ_map x) := fun x =>
    LinearMap.injective_iff_surjective.mp (hinj_L x)
  let e : ∀ x : Vec3, Vec3 ≃L[ℝ] Vec3 := fun x =>
    (LinearEquiv.ofBijective (fderiv ℝ Φ_map x : Vec3 →ₗ[ℝ] Vec3)
      ⟨hinj_L x, hsurj_L x⟩).toContinuousLinearEquiv
  have he_coe : ∀ x : Vec3, (e x : Vec3 →L[ℝ] Vec3) = fderiv ℝ Φ_map x := by
    intro x; ext v; rfl
  have he_symm_norm : ∀ (x w : Vec3), ‖(e x).symm w‖ ≤ c0⁻¹ * ‖w‖ := by
    intro x w
    have h1 : c0 * ‖(e x).symm w‖ ≤ ‖fderiv ℝ Φ_map x ((e x).symm w)‖ := hcoerc x ((e x).symm w)
    have h2 : fderiv ℝ Φ_map x ((e x).symm w) = w := by
      rw [← he_coe x]; exact (e x).apply_symm_apply w
    rw [h2] at h1
    exact (le_inv_mul_iff₀ hc0_pos).mpr h1
  have hf' : ∀ x : Vec3, HasFDerivAt Φ_map (e x : Vec3 →L[ℝ] Vec3) x := fun x => by
    rw [he_coe x]; exact (hΦ_diff x).hasFDerivAt
  have hstrict : ∀ x : Vec3, HasStrictFDerivAt Φ_map (e x : Vec3 →L[ℝ] Vec3) x := fun x =>
    hΦ_cd.contDiffAt.hasStrictFDerivAt' (hf' x) (by norm_num)
  let O : ∀ x : Vec3, OpenPartialHomeomorph Vec3 Vec3 := fun x =>
    (hstrict x).toOpenPartialHomeomorph Φ_map
  have hO_coe : ∀ x z : Vec3, O x z = Φ_map z := fun x z =>
    congrFun ((hstrict x).toOpenPartialHomeomorph_coe) z
  have hO_src : ∀ x : Vec3, x ∈ (O x).source := fun x =>
    (hstrict x).mem_toOpenPartialHomeomorph_source
  have hO_tgt : ∀ x : Vec3, Φ_map x ∈ (O x).target := fun x =>
    (hstrict x).image_mem_toOpenPartialHomeomorph_target
  -- Step 1: Forward local uniqueness of lifts on `[t₀, b]`
  have hlift_unique_fwd : ∀ {t₀ b : ℝ} (htb : t₀ ≤ b) {α₁ α₂ : ℝ → Vec3},
      ContinuousOn α₁ (Icc t₀ b) →
      ContinuousOn α₂ (Icc t₀ b) →
      α₁ t₀ = α₂ t₀ →
      (∀ t ∈ Icc t₀ b, Φ_map (α₁ t) = Φ_map (α₂ t)) →
      ∀ t ∈ Icc t₀ b, α₁ t = α₂ t := by
    intro t₀ b htb α₁ α₂ hα₁ hα₂ h0 hΦeq t ht
    by_contra hne_t
    let Bad : Set ℝ := {s ∈ Icc t₀ b | α₁ s ≠ α₂ s}
    have hBad_ne : Bad.Nonempty := ⟨t, ht, hne_t⟩
    have hBad_bdd : BddBelow Bad := ⟨t₀, fun s hs => hs.1.1⟩
    let τ : ℝ := sInf Bad
    have hτ_ge : t₀ ≤ τ := le_csInf hBad_ne fun s hs => hs.1.1
    have hτ_le : τ ≤ b := le_trans (csInf_le hBad_bdd ⟨ht, hne_t⟩) ht.2
    have hτ_mem : τ ∈ Icc t₀ b := ⟨hτ_ge, hτ_le⟩
    have hα_eq_lt : ∀ s ∈ Icc t₀ b, s < τ → α₁ s = α₂ s := by
      intro s hs hlt
      by_contra hne_s
      exact not_lt_of_ge (csInf_le hBad_bdd ⟨hs, hne_s⟩) hlt
    have hα_eq_τ : α₁ τ = α₂ τ := by
      rcases eq_or_lt_of_le hτ_ge with hτ_eq | hgt
      · rw [← hτ_eq]; exact h0
      · have hne_bot : (nhdsWithin τ (Ico t₀ τ)).NeBot := by
          rw [Filter.neBot_iff]
          intro hbot
          have hmem : (∅ : Set ℝ) ∈ nhdsWithin τ (Ico t₀ τ) := by
            rw [hbot]; exact Filter.mem_bot
          obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hmem
          let s_wit : ℝ := max t₀ (τ - ε / 2)
          have hs_lt : s_wit < τ := max_lt hgt (by linarith)
          have hs_ge : τ - ε / 2 ≤ s_wit := le_max_right _ _
          have hs_ball : s_wit ∈ Metric.ball τ ε := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
            linarith
          exact hsub ⟨hs_ball, ⟨le_max_left _ _, hs_lt⟩⟩
        have hsub : Ico t₀ τ ⊆ Icc t₀ b := fun s hs => ⟨hs.1, le_trans (le_of_lt hs.2) hτ_le⟩
        have ht1 : Tendsto α₁ (nhdsWithin τ (Ico t₀ τ)) (nhds (α₁ τ)) :=
          (hα₁ τ hτ_mem).mono hsub
        have ht2 : Tendsto α₂ (nhdsWithin τ (Ico t₀ τ)) (nhds (α₂ τ)) :=
          (hα₂ τ hτ_mem).mono hsub
        have hev : α₁ =ᶠ[nhdsWithin τ (Ico t₀ τ)] α₂ := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          exact hα_eq_lt s (hsub hs) hs.2
        exact tendsto_nhds_unique' hne_bot (ht1.congr' hev) ht2
    let z : Vec3 := α₁ τ
    have hz1 : α₁ τ ∈ (O z).source := hO_src z
    have hz2 : α₂ τ ∈ (O z).source := by rw [← hα_eq_τ]; exact hz1
    have hmem1 : (O z).source ∈ nhds (α₁ τ) := (O z).open_source.mem_nhds hz1
    have hmem2 : (O z).source ∈ nhds (α₂ τ) := (O z).open_source.mem_nhds hz2
    have hev1 : ∀ᶠ s in nhdsWithin τ (Icc t₀ b), α₁ s ∈ (O z).source :=
      (hα₁ τ hτ_mem).eventually hmem1
    have hev2 : ∀ᶠ s in nhdsWithin τ (Icc t₀ b), α₂ s ∈ (O z).source :=
      (hα₂ τ hτ_mem).eventually hmem2
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp (hev1.and hev2)
    have hτ_not_bad : τ ∉ Bad := fun hbad => hbad.2 hα_eq_τ
    obtain ⟨s_bad, hs_bad_mem, hs_bad_lt⟩ :=
      (csInf_lt_iff hBad_bdd hBad_ne).mp (lt_add_of_pos_right τ ( half_pos hδ_pos ))
    have hs_ge_τ : τ ≤ s_bad := csInf_le hBad_bdd hs_bad_mem
    have hs_in_ball : s_bad ∈ Metric.ball τ δ ∩ Icc t₀ b := by
      refine ⟨?_, hs_bad_mem.1⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    obtain ⟨hs1_src, hs2_src⟩ := hδ_sub hs_in_ball
    have hOz_eq : O z (α₁ s_bad) = O z (α₂ s_bad) := by
      rw [hO_coe z (α₁ s_bad), hO_coe z (α₂ s_bad), hΦeq s_bad hs_bad_mem.1]
    exact hs_bad_mem.2 ((O z).injOn hs1_src hs2_src hOz_eq)
  -- Two-sided uniqueness of lifts on `[a, b]` starting from any `t_base ∈ [a, b]`
  have hlift_unique : ∀ {a b t_base : ℝ} (ht : t_base ∈ Icc a b) {α₁ α₂ : ℝ → Vec3},
      ContinuousOn α₁ (Icc a b) →
      ContinuousOn α₂ (Icc a b) →
      α₁ t_base = α₂ t_base →
      (∀ t ∈ Icc a b, Φ_map (α₁ t) = Φ_map (α₂ t)) →
      ∀ t ∈ Icc a b, α₁ t = α₂ t := by
    intro a b t_base ht α₁ α₂ hα₁ hα₂ hbase hΦeq t ht_mem
    rcases le_total t_base t with hfwd | hbwd
    · exact hlift_unique_fwd ht.2
        (hα₁.mono (Icc_subset_Icc_left ht.1))
        (hα₂.mono (Icc_subset_Icc_left ht.1))
        hbase (fun s hs => hΦeq s ⟨le_trans ht.1 hs.1, hs.2⟩) t ⟨hfwd, ht_mem.2⟩
    · let β₁ : ℝ → Vec3 := fun u => α₁ (-u)
      let β₂ : ℝ → Vec3 := fun u => α₂ (-u)
      have hsub_neg : MapsTo Neg.neg (Icc (-t_base) (-a)) (Icc a b) := fun u hu =>
        ⟨by linarith [hu.2], by linarith [hu.1, ht.2]⟩
      have heq_neg := hlift_unique_fwd (neg_le_neg ht.1)
        (hα₁.comp continuousOn_neg hsub_neg)
        (hα₂.comp continuousOn_neg hsub_neg)
        (by dsimp [β₁, β₂]; rw [neg_neg]; exact hbase)
        (fun u hu => hΦeq (-u) (hsub_neg hu))
        (-t) ⟨neg_le_neg hbwd, neg_le_neg ht_mem.1⟩
      simpa [β₁, β₂] using heq_neg
  -- Step 2: Uniform `c0⁻¹ ‖y₁ - y₀‖`-Lipschitz bound for any lift of a straight segment
  have hlift_lip : ∀ {T : ℝ} (_hT : 0 ≤ T) {y₀ y₁ : Vec3} {α : ℝ → Vec3},
      ContinuousOn α (Icc 0 T) →
      (∀ t ∈ Icc 0 T, Φ_map (α t) = (1 - t) • y₀ + t • y₁) →
      ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
        ‖α t₂ - α t₁‖ ≤ (c0⁻¹ * ‖y₁ - y₀‖) * ‖t₂ - t₁‖ := by
    intro T _hT y₀ y₁ α hα_cont hα_eq t₁ ht₁ t₂ ht₂
    let γ : ℝ → Vec3 := fun s => (1 - s) • y₀ + s • y₁
    have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (y₁ - y₀) s := by
      intro s
      have h1 : HasDerivAt (fun r : ℝ => (1 - r) • y₀) (-y₀) s := by
        simpa using ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).smul_const y₀
      have h2 : HasDerivAt (fun r : ℝ => r • y₁) y₁ s := by
        simpa using (hasDerivAt_id s).smul_const y₁
      have h3 := h1.add h2
      have hvec : -y₀ + y₁ = y₁ - y₀ := by abel
      rwa [hvec] at h3
    have hα_deriv : ∀ t ∈ Icc 0 T,
        HasDerivWithinAt α ((e (α t)).symm (y₁ - y₀)) (Icc 0 T) t := by
      intro t ht
      let z : Vec3 := α t
      let locI : Vec3 → Vec3 := (hstrict z).localInverse Φ_map (e z) z
      have hloc_fderiv : HasFDerivAt locI ((e z).symm : Vec3 →L[ℝ] Vec3) (γ t) := by
        have h := ((hstrict z).to_localInverse).hasFDerivAt
        rwa [hα_eq t ht] at h
      have hcomp : HasDerivWithinAt (fun s => locI (γ s))
          ((e z).symm (y₁ - y₀)) (Icc 0 T) t :=
        (hloc_fderiv.comp_hasDerivAt t (hγ_deriv t)).hasDerivWithinAt
      have hev_left : ∀ᶠ w in nhds z, locI (Φ_map w) = w :=
        (hstrict z).eventually_left_inverse
      have hev_eq : α =ᶠ[nhdsWithin t (Icc 0 T)] fun s => locI (γ s) := by
        filter_upwards [(hα_cont t ht).eventually hev_left, self_mem_nhdsWithin] with s hs1 hs2
        dsimp only [γ]
        rw [← hα_eq s hs2]
        exact hs1.symm
      exact hcomp.congr_of_eventuallyEq hev_eq (by
        dsimp only [γ, locI, z]
        rw [← hα_eq t ht, (hstrict (α t)).localInverse_apply_image])
    have hderiv_le : ∀ t ∈ Icc 0 T, ‖(e (α t)).symm (y₁ - y₀)‖ ≤ c0⁻¹ * ‖y₁ - y₀‖ :=
      fun t _ => he_symm_norm (α t) (y₁ - y₀)
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hα_deriv hderiv_le (convex_Icc 0 T) ht₁ ht₂
  -- Step 3: Global existence of lifts on `[0, 1]` for every straight segment
  have hexists_segment_lift : ∀ (x_start y₁ : Vec3),
      ∃ α : ℝ → Vec3,
        ContinuousOn α (Set.Icc 0 1) ∧
        α 0 = x_start ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, Φ_map (α t) = (1 - t) • Φ_map x_start + t • y₁ := by
    intro x_start y₁
    let y₀ : Vec3 := Φ_map x_start
    let γ : ℝ → Vec3 := fun t => (1 - t) • y₀ + t • y₁
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    let S : Set ℝ := {T ∈ Icc (0 : ℝ) 1 |
      ∃ α : ℝ → Vec3, ContinuousOn α (Icc 0 T) ∧ α 0 = x_start ∧
        ∀ t ∈ Icc 0 T, Φ_map (α t) = γ t}
    have h0_mem : (0 : ℝ) ∈ S := by
      refine ⟨⟨le_refl 0, zero_le_one⟩, fun _ => x_start, continuousOn_const, rfl, ?_⟩
      intro t ht
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst ht0; simp [γ, y₀]
    have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
    have hS_bdd : BddAbove S := ⟨1, fun T hT => hT.1.2⟩
    let T_star : ℝ := sSup S
    have hT_nn : 0 ≤ T_star := le_csSup hS_bdd h0_mem
    have hT_le1 : T_star ≤ 1 := csSup_le hS_ne fun T hT => hT.1.2
    -- First show `T_star ∈ S`
    have hT_star_mem : T_star ∈ S := by
      rcases eq_or_lt_of_le hT_nn with hT0 | hT_pos
      · rwa [← hT0]
      · -- For every `t ∈ [0, T_star)`, pick a witness `T ∈ S` with `t < T`
        have hex_t : ∀ t : ℝ, t < T_star → ∃ T ∈ S, t < T := fun t ht =>
          (lt_csSup_iff hS_bdd hS_ne).mp ht
        let K_lip : ℝ := c0⁻¹ * ‖y₁ - y₀‖
        have hK_nn : 0 ≤ K_lip := by dsimp [K_lip]; positivity
        let α_open : ℝ → Vec3 := fun t =>
          if h : 0 ≤ t ∧ t < T_star then
            let T := Classical.choose (hex_t t h.2)
            let hTS := (Classical.choose_spec (hex_t t h.2)).1
            Classical.choose hTS.2 t
          else x_start
        -- Value independence on `[0, T]` for any `(T, α_T)` witnessing `T ∈ S`
        have hα_open_agree : ∀ {T : ℝ} (hTS : T ∈ S) (α_T : ℝ → Vec3),
            ContinuousOn α_T (Icc 0 T) → α_T 0 = x_start →
            (∀ s ∈ Icc 0 T, Φ_map (α_T s) = γ s) →
            ∀ t ∈ Icc 0 T, t < T_star → α_open t = α_T t := by
          intro T hTS α_T hαT_cont hαT0 hαT_eq t ht hlt
          have hcond : 0 ≤ t ∧ t < T_star := ⟨ht.1, hlt⟩
          simp only [α_open, hcond]
          let T₁ := Classical.choose (hex_t t hlt)
          have hT₁S : T₁ ∈ S := (Classical.choose_spec (hex_t t hlt)).1
          have ht_lt_T₁ : t < T₁ := (Classical.choose_spec (hex_t t hlt)).2
          let α₁ := Classical.choose hT₁S.2
          obtain ⟨hα₁_cont, hα₁0, hα₁_eq⟩ := Classical.choose_spec hT₁S.2
          let Tm : ℝ := min T T₁
          have ht_Tm : t ∈ Icc 0 Tm := ⟨ht.1, le_min ht.2 (le_of_lt ht_lt_T₁)⟩
          have h0_Tm : (0 : ℝ) ∈ Icc 0 Tm := ⟨le_refl 0, le_min hTS.1.1 hT₁S.1.1⟩
          exact hlift_unique h0_Tm
            (hα₁_cont.mono (Icc_subset_Icc_right (min_le_right _ _)))
            (hαT_cont.mono (Icc_subset_Icc_right (min_le_left _ _)))
            (hα₁0.trans hαT0.symm)
            (fun s hs => (hα₁_eq s ⟨hs.1, le_trans hs.2 (min_le_right _ _)⟩).trans
              (hαT_eq s ⟨hs.1, le_trans hs.2 (min_le_left _ _)⟩).symm)
            t ht_Tm
        have hα_open_lip : ∀ t₁ ∈ Ico 0 T_star, ∀ t₂ ∈ Ico 0 T_star,
            ‖α_open t₂ - α_open t₁‖ ≤ K_lip * ‖t₂ - t₁‖ := by
          intro t₁ ht₁ t₂ ht₂
          obtain ⟨T, hTS, hmax_lt⟩ := hex_t (max t₁ t₂) (max_lt ht₁.2 ht₂.2)
          obtain ⟨α_T, hαT_cont, hαT0, hαT_eq⟩ := hTS.2
          have ht₁_T : t₁ ∈ Icc 0 T := ⟨ht₁.1, le_of_lt (lt_of_le_of_lt (le_max_left _ _) hmax_lt)⟩
          have ht₂_T : t₂ ∈ Icc 0 T := ⟨ht₂.1, le_of_lt (lt_of_le_of_lt (le_max_right _ _) hmax_lt)⟩
          rw [hα_open_agree hTS α_T hαT_cont hαT0 hαT_eq t₁ ht₁_T ht₁.2,
              hα_open_agree hTS α_T hαT_cont hαT0 hαT_eq t₂ ht₂_T ht₂.2]
          exact hlift_lip hTS.1.1 hαT_cont hαT_eq t₁ ht₁_T t₂ ht₂_T
        -- Cauchy convergence as `t → T_star` from the left
        have hne_bot : (nhdsWithin T_star (Ico 0 T_star)).NeBot := by
          rw [Filter.neBot_iff]
          intro hbot
          have hmem : (∅ : Set ℝ) ∈ nhdsWithin T_star (Ico 0 T_star) := by
            rw [hbot]; exact Filter.mem_bot
          obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hmem
          let s_wit : ℝ := max 0 (T_star - ε / 2)
          have hs_lt : s_wit < T_star := max_lt hT_pos (by linarith)
          have hs_ge : T_star - ε / 2 ≤ s_wit := le_max_right _ _
          have hs_ball : s_wit ∈ Metric.ball T_star ε := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
            linarith
          exact hsub ⟨hs_ball, ⟨le_max_left _ _, hs_lt⟩⟩
        have hcauchy : Cauchy (Filter.map α_open (nhdsWithin T_star (Ico 0 T_star))) := by
          rw [Metric.cauchy_iff]
          refine ⟨Filter.map_neBot_iff _ |>.mpr hne_bot, fun ε hε => ?_⟩
          let δ : ℝ := ε / (3 * (K_lip + 1))
          have hδ_pos : 0 < δ := div_pos hε (by positivity)
          refine ⟨α_open '' (Metric.ball T_star δ ∩ Ico 0 T_star),
            Filter.image_mem_map (Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ_pos, Subset.rfl⟩), ?_⟩
          rintro _ ⟨t₁, ⟨ht₁_ball, ht₁_ico⟩, rfl⟩ _ ⟨t₂, ⟨ht₂_ball, ht₂_ico⟩, rfl⟩
          rw [dist_eq_norm]
          have hdist_t : ‖t₁ - t₂‖ < 2 * δ := by
            rw [Metric.mem_ball, dist_eq_norm] at ht₁_ball ht₂_ball
            calc ‖t₁ - t₂‖ = ‖(t₁ - T_star) - (t₂ - T_star)‖ := by congr 1; ring
              _ ≤ ‖t₁ - T_star‖ + ‖t₂ - T_star‖ := norm_sub_le _ _
              _ < δ + δ := add_lt_add ht₁_ball ht₂_ball
              _ = 2 * δ := by ring
          have h23 : (K_lip + 1) * (2 * δ) < ε := by
            have h1 : (K_lip + 1) * (3 * δ) = ε := by
              dsimp [δ]
              have hden : K_lip + 1 ≠ 0 := by positivity
              field_simp [hden]
            nlinarith [hδ_pos, hK_nn]
          calc ‖α_open t₁ - α_open t₂‖
              ≤ K_lip * ‖t₁ - t₂‖ := hα_open_lip t₂ ht₂_ico t₁ ht₁_ico
            _ ≤ (K_lip + 1) * (2 * δ) := by
                nlinarith [norm_nonneg (t₁ - t₂), hK_nn]
            _ < ε := h23
        obtain ⟨z_star, hz_lim⟩ := cauchy_iff_exists_le_nhds.mp hcauchy
        have hz_tendsto : Tendsto α_open (nhdsWithin T_star (Ico 0 T_star)) (nhds z_star) :=
          hz_lim
        let α_full : ℝ → Vec3 := fun t => if t = T_star then z_star else α_open t
        have hα_full_0 : α_full 0 = x_start := by
          have h0_ne : (0 : ℝ) ≠ T_star := ne_of_lt hT_pos
          simp only [α_full, h0_ne, ↓reduceIte]
          have h := hα_open_agree h0_mem (fun _ => x_start) continuousOn_const rfl
            (fun s hs => by have hs0 : s = 0 := le_antisymm hs.2 hs.1; subst hs0; simp [γ, y₀])
            0 ⟨le_refl 0, le_refl 0⟩ hT_pos
          exact h
        have hα_full_Φ : ∀ t ∈ Icc 0 T_star, Φ_map (α_full t) = γ t := by
          intro t ht
          rcases eq_or_lt_of_le ht.2 with rfl | hlt
          · simp only [α_full, ↓reduceIte]
            have h1 : Tendsto (Φ_map ∘ α_open) (nhdsWithin T_star (Ico 0 T_star))
                (nhds (Φ_map z_star)) := (hΦ_cont.tendsto z_star).comp hz_tendsto
            have hev_γ : (Φ_map ∘ α_open) =ᶠ[nhdsWithin T_star (Ico 0 T_star)] γ := by
              filter_upwards [self_mem_nhdsWithin] with s hs
              obtain ⟨T, hTS, hs_lt_T⟩ := hex_t s hs.2
              obtain ⟨α_T, hαT_cont, hαT0, hαT_eq⟩ := hTS.2
              have hs_T : s ∈ Icc 0 T := ⟨hs.1, le_of_lt hs_lt_T⟩
              dsimp [Function.comp]
              rw [hα_open_agree hTS α_T hαT_cont hαT0 hαT_eq s hs_T hs.2]
              exact hαT_eq s hs_T
            have h2 : Tendsto (Φ_map ∘ α_open) (nhdsWithin T_star (Ico 0 T_star))
                (nhds (γ T_star)) :=
              ((hγ_cont.tendsto T_star).mono_left nhdsWithin_le_nhds).congr' hev_γ.symm
            exact tendsto_nhds_unique' hne_bot h1 h2
          · have hne : t ≠ T_star := ne_of_lt hlt
            simp only [α_full, hne, ↓reduceIte]
            obtain ⟨T, hTS, ht_lt_T⟩ := hex_t t hlt
            obtain ⟨α_T, hαT_cont, hαT0, hαT_eq⟩ := hTS.2
            have ht_T : t ∈ Icc 0 T := ⟨ht.1, le_of_lt ht_lt_T⟩
            rw [hα_open_agree hTS α_T hαT_cont hαT0 hαT_eq t ht_T hlt]
            exact hαT_eq t ht_T
        have hα_full_cont : ContinuousOn α_full (Icc 0 T_star) := by
          intro t ht
          rcases eq_or_lt_of_le ht.2 with rfl | hlt
          · rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
            intro ε hε
            have hmem : α_open ⁻¹' Metric.ball z_star ε ∈ nhdsWithin T_star (Ico 0 T_star) :=
              hz_tendsto (Metric.ball_mem_nhds z_star hε)
            obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hmem
            refine ⟨δ, hδ_pos, fun s hs_icc hs_dist => ?_⟩
            simp only [α_full, ↓reduceIte]
            rcases eq_or_lt_of_le hs_icc.2 with rfl | hs_lt
            · simp [hε]
            · simp only [ne_of_lt hs_lt, ↓reduceIte]
              exact hδ_sub ⟨hs_dist, ⟨hs_icc.1, hs_lt⟩⟩
          · obtain ⟨T, hTS, ht_lt_T⟩ := hex_t t hlt
            obtain ⟨α_T, hαT_cont, hαT0, hαT_eq⟩ := hTS.2
            let Tm : ℝ := min T T_star
            have ht_lt_Tm : t < Tm := lt_min ht_lt_T hlt
            have hcont_T : ContinuousWithinAt α_T (Icc 0 T_star) t := by
              have hc1 : ContinuousWithinAt α_T (Icc 0 T) t :=
                hαT_cont t ⟨ht.1, le_of_lt ht_lt_T⟩
              rw [ContinuousWithinAt] at hc1 ⊢
              have hnhds : nhdsWithin t (Icc 0 T_star) = nhdsWithin t (Icc 0 Tm) := by
                apply nhdsWithin_eq_nhdsWithin' (Metric.ball_mem_nhds t (sub_pos.mpr ht_lt_Tm))
                ext s
                simp only [Set.mem_inter_iff, Metric.mem_ball, Real.dist_eq, Set.mem_Icc]
                constructor
                · rintro ⟨⟨hs0, _⟩, hs_lt⟩
                  refine ⟨⟨hs0, ?_⟩, hs_lt⟩
                  have : s - t < Tm - t := lt_of_abs_lt hs_lt
                  linarith
                · rintro ⟨⟨hs0, hsTm⟩, hs_lt⟩
                  exact ⟨⟨hs0, le_trans hsTm (min_le_right _ _)⟩, hs_lt⟩
              have hnhds2 : nhdsWithin t (Icc 0 T) = nhdsWithin t (Icc 0 Tm) := by
                apply nhdsWithin_eq_nhdsWithin' (Metric.ball_mem_nhds t (sub_pos.mpr ht_lt_Tm))
                ext s
                simp only [Set.mem_inter_iff, Metric.mem_ball, Real.dist_eq, Set.mem_Icc]
                constructor
                · rintro ⟨⟨hs0, _⟩, hs_lt⟩
                  refine ⟨⟨hs0, ?_⟩, hs_lt⟩
                  have : s - t < Tm - t := lt_of_abs_lt hs_lt
                  linarith
                · rintro ⟨⟨hs0, hsTm⟩, hs_lt⟩
                  exact ⟨⟨hs0, le_trans hsTm (min_le_left _ _)⟩, hs_lt⟩
              rwa [hnhds, ← hnhds2]
            have hev_eq : α_full =ᶠ[nhdsWithin t (Icc 0 T_star)] α_T := by
              filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t (sub_pos.mpr ht_lt_Tm)),
                self_mem_nhdsWithin] with s hs_ball hs_icc
              rw [Metric.mem_ball, Real.dist_eq] at hs_ball
              have hs_lt_Tm : s < Tm := by
                have : s - t < Tm - t := lt_of_abs_lt hs_ball
                linarith
              have hs_lt_Tstar : s < T_star := lt_of_lt_of_le hs_lt_Tm (min_le_right _ _)
              have hs_le_T : s ≤ T := le_of_lt (lt_of_lt_of_le hs_lt_Tm (min_le_left _ _))
              have hs_ne : s ≠ T_star := ne_of_lt hs_lt_Tstar
              simp only [α_full, hs_ne, ↓reduceIte]
              exact hα_open_agree hTS α_T hαT_cont hαT0 hαT_eq s ⟨hs_icc.1, hs_le_T⟩ hs_lt_Tstar
            exact hcont_T.congr_of_eventuallyEq hev_eq (by
              have ht_ne : t ≠ T_star := ne_of_lt hlt
              simp only [α_full, ht_ne, ↓reduceIte]
              exact hα_open_agree hTS α_T hαT_cont hαT0 hαT_eq t ⟨ht.1, le_of_lt ht_lt_T⟩ hlt)
        exact ⟨⟨hT_nn, hT_le1⟩, α_full, hα_full_cont, hα_full_0, hα_full_Φ⟩
    -- Next show `T_star = 1` (if `T_star < 1`, local homeomorphism extends past `T_star`)
    have hT_eq1 : T_star = 1 := by
      by_contra hne1
      have hT_lt1 : T_star < 1 := lt_of_le_of_ne hT_le1 hne1
      obtain ⟨α_s, hαs_cont, hαs0, hαs_eq⟩ := hT_star_mem.2
      let z : Vec3 := α_s T_star
      have hz_tgt : γ T_star ∈ (O z).target := by
        rw [← hαs_eq T_star ⟨hT_nn, le_refl _⟩]
        exact hO_tgt z
      have hev_γ : ∀ᶠ s in nhds T_star, γ s ∈ (O z).target :=
        (hγ_cont.tendsto T_star).eventually ((O z).open_target.mem_nhds hz_tgt)
      obtain ⟨δ, hδ_pos, hδ_tgt⟩ := Metric.eventually_nhds_iff.mp hev_γ
      let T_ext : ℝ := min 1 (T_star + δ / 2)
      have hT_lt_ext : T_star < T_ext := lt_min hT_lt1 (by linarith)
      have hText_le1 : T_ext ≤ 1 := min_le_left _ _
      let α_ext : ℝ → Vec3 := fun s => if s ≤ T_star then α_s s else (O z).symm (γ s)
      have hγ_in_tgt : ∀ s ∈ Icc T_star T_ext, γ s ∈ (O z).target := by
        intro s hs
        apply hδ_tgt
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
        have : s ≤ T_star + δ / 2 := le_trans hs.2 (min_le_right _ _)
        linarith
      have hsymm_at_T : (O z).symm (γ T_star) = α_s T_star := by
        rw [← hαs_eq T_star ⟨hT_nn, le_refl _⟩, ← hO_coe z (α_s T_star)]
        exact (O z).left_inv (hO_src z)
      have hα_ext_cont : ContinuousOn α_ext (Icc 0 T_ext) := by
        have hunion : Icc 0 T_ext = Icc 0 T_star ∪ Icc T_star T_ext :=
          (Icc_union_Icc_eq_Icc hT_nn (le_of_lt hT_lt_ext)).symm
        rw [hunion]
        refine ContinuousOn.union_of_isClosed
          (hαs_cont.congr fun s hs => by simp [α_ext, hs.2])
          (((O z).continuousOn_symm.comp hγ_cont.continuousOn hγ_in_tgt).congr fun s hs => by
            dsimp [α_ext]
            by_cases hle : s ≤ T_star
            · have hs_eq : s = T_star := le_antisymm hle hs.1
              subst hs_eq; simp [hsymm_at_T]
            · simp [hle])
          isClosed_Icc isClosed_Icc
      have hα_ext_0 : α_ext 0 = x_start := by simp [α_ext, hT_nn, hαs0]
      have hα_ext_eq : ∀ s ∈ Icc 0 T_ext, Φ_map (α_ext s) = γ s := by
        intro s hs
        by_cases hle : s ≤ T_star
        · simp only [α_ext, hle, ↓reduceIte]; exact hαs_eq s ⟨hs.1, hle⟩
        · simp only [α_ext, hle, ↓reduceIte]; rw [← hO_coe z]
          exact (O z).right_inv (hγ_in_tgt s ⟨le_of_not_ge hle, hs.2⟩)
      have hText_mem : T_ext ∈ S :=
        ⟨⟨le_trans hT_nn (le_of_lt hT_lt_ext), hText_le1⟩, α_ext, hα_ext_cont, hα_ext_0, hα_ext_eq⟩
      exact not_lt_of_ge (le_csSup hS_bdd hText_mem) hT_lt_ext
    rw [hT_eq1] at hT_star_mem
    exact hT_star_mem.2
  -- Surjectivity of `Φ_map`
  have hsurj_Φ : Function.Surjective Φ_map := by
    intro y
    obtain ⟨α, _, _, hα_eq⟩ := hexists_segment_lift 0 y
    refine ⟨α 1, ?_⟩
    have h1 := hα_eq 1 ⟨zero_le_one, le_refl 1⟩
    simpa using h1
  -- Step 4: Global injectivity of `Φ_map` via 1-parameter family of segment lifts
  have hinj_Φ : Function.Injective Φ_map := by
    intro x₀ x₁ hΦ_x01
    let y_star : Vec3 := Φ_map x₀
    let p_seg : ℝ → Vec3 := fun s => (1 - s) • x₀ + s • x₁
    have hp_cont : Continuous p_seg :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    let γ_fam : ℝ → ℝ → Vec3 := fun s t => (1 - t) • Φ_map (p_seg s) + t • y_star
    have hγ_fam_cont : Continuous (fun q : ℝ × ℝ => γ_fam q.1 q.2) :=
      ((continuous_const.sub continuous_snd).smul (hΦ_cont.comp (hp_cont.comp continuous_fst))).add
        (continuous_snd.smul continuous_const)
    let α_fam : ℝ → ℝ → Vec3 := fun s => Classical.choose (hexists_segment_lift (p_seg s) y_star)
    have hα_fam_spec : ∀ s : ℝ,
        ContinuousOn (α_fam s) (Set.Icc 0 1) ∧
        α_fam s 0 = p_seg s ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, Φ_map (α_fam s t) = γ_fam s t :=
      fun s => Classical.choose_spec (hexists_segment_lift (p_seg s) y_star)
    have hα0_eq : α_fam 0 1 = x₀ := by
      have hp0 : p_seg 0 = x₀ := by simp [p_seg]
      have huniq := hlift_unique (a := 0) (b := 1) (t_base := 0) ⟨le_refl 0, zero_le_one⟩
        (hα_fam_spec 0).1 continuousOn_const
        ((hα_fam_spec 0).2.1.trans hp0)
        (fun t ht => by
          rw [(hα_fam_spec 0).2.2 t ht]
          dsimp [γ_fam, y_star]
          rw [hp0, sub_smul, one_smul, sub_add_cancel])
        1 ⟨zero_le_one, le_refl 1⟩
      exact huniq
    have hα1_eq : α_fam 1 1 = x₁ := by
      have hp1 : p_seg 1 = x₁ := by simp [p_seg]
      have hΦ1 : Φ_map x₁ = y_star := hΦ_x01.symm
      have huniq := hlift_unique (a := 0) (b := 1) (t_base := 0) ⟨le_refl 0, zero_le_one⟩
        (hα_fam_spec 1).1 continuousOn_const
        ((hα_fam_spec 1).2.1.trans hp1)
        (fun t ht => by
          rw [(hα_fam_spec 1).2.2 t ht]
          dsimp [γ_fam]
          rw [hp1, hΦ1, sub_smul, one_smul, sub_add_cancel])
        1 ⟨zero_le_one, le_refl 1⟩
      exact huniq
    -- Show `s ↦ α_fam s t` is continuous on `[0, 1]` for every `t ∈ [0, 1]`
    have hcont_in_s : ∀ s₀ ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Tendsto (fun s => α_fam s t) (nhdsWithin s₀ (Set.Icc 0 1)) (nhds (α_fam s₀ t)) := by
      intro s₀ hs₀ t ht
      let T_good : Set ℝ := {r ∈ Set.Icc (0 : ℝ) 1 |
        Tendsto (fun s => α_fam s r) (nhdsWithin s₀ (Set.Icc 0 1)) (nhds (α_fam s₀ r))}
      have h0_good : (0 : ℝ) ∈ T_good := by
        refine ⟨⟨le_refl 0, zero_le_one⟩, ?_⟩
        have heq0 : (fun s => α_fam s 0) = p_seg := funext fun s => (hα_fam_spec s).2.1
        rw [heq0, (hα_fam_spec s₀).2.1]
        exact (hp_cont.tendsto s₀).mono_left nhdsWithin_le_nhds
      -- Neighborhood propagation lemma: around any `t₀ ∈ [0, 1]`, if `J` meets `T_good` then `J ⊆ T_good`
      have hprop : ∀ t₀ ∈ Set.Icc (0 : ℝ) 1,
          ∃ rt : ℝ, 0 < rt ∧
            ((∃ t₁ ∈ T_good, |t₁ - t₀| < rt) →
              ∀ r ∈ Set.Icc (0 : ℝ) 1, |r - t₀| < rt → r ∈ T_good) := by
        intro t₀ ht₀
        let z₀ : Vec3 := α_fam s₀ t₀
        have hz_src : α_fam s₀ t₀ ∈ (O z₀).source := hO_src z₀
        have hz_tgt : γ_fam s₀ t₀ ∈ (O z₀).target := by
          rw [← (hα_fam_spec s₀).2.2 t₀ ht₀]
          exact hO_tgt z₀
        have hev_α : ∀ᶠ r in nhdsWithin t₀ (Icc 0 1), α_fam s₀ r ∈ (O z₀).source :=
          ((hα_fam_spec s₀).1 t₀ ht₀).eventually ((O z₀).open_source.mem_nhds hz_src)
        obtain ⟨δ₁, hδ₁_pos, hδ₁_src⟩ := Metric.mem_nhdsWithin_iff.mp hev_α
        have hev_γ : ∀ᶠ q : ℝ × ℝ in nhds (s₀, t₀), γ_fam q.1 q.2 ∈ (O z₀).target :=
          (hγ_fam_cont.tendsto (s₀, t₀)).eventually ((O z₀).open_target.mem_nhds hz_tgt)
        obtain ⟨δ₂, hδ₂_pos, hδ₂_tgt⟩ := Metric.eventually_nhds_iff.mp hev_γ
        let rt : ℝ := min δ₁ δ₂
        have hrt_pos : 0 < rt := lt_min hδ₁_pos hδ₂_pos
        refine ⟨rt, hrt_pos, ?_⟩
        rintro ⟨t₁, ht₁_good, ht₁_dist⟩ r hr_icc hr_dist
        refine ⟨hr_icc, ?_⟩
        let aJ : ℝ := max 0 (min t₁ r)
        let bJ : ℝ := min 1 (max t₁ r)
        have ht₁_J : t₁ ∈ Icc aJ bJ :=
          ⟨max_le ht₁_good.1.1 (min_le_left _ _), le_min ht₁_good.1.2 (le_max_left _ _)⟩
        have hr_J : r ∈ Icc aJ bJ :=
          ⟨max_le hr_icc.1 (min_le_right _ _), le_min hr_icc.2 (le_max_right _ _)⟩
        have hJ_sub_icc : Icc aJ bJ ⊆ Icc 0 1 := fun u hu =>
          ⟨le_trans (le_max_left _ _) hu.1, le_trans hu.2 (min_le_left _ _)⟩
        have hJ_dist : ∀ u ∈ Icc aJ bJ, |u - t₀| < rt := by
          intro u hu
          have h1 : min t₁ r ≤ u := le_trans (le_max_right _ _) hu.1
          have h2 : u ≤ max t₁ r := le_trans hu.2 (min_le_right _ _)
          rw [abs_lt] at ht₁_dist hr_dist ⊢
          constructor
          · rcases min_cases t₁ r with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> linarith
          · rcases max_cases t₁ r with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> linarith
        have ht₁_src : α_fam s₀ t₁ ∈ (O z₀).source := by
          apply hδ₁_src
          refine ⟨?_, ht₁_good.1⟩
          rw [Metric.mem_ball, Real.dist_eq]
          exact lt_of_lt_of_le ht₁_dist (min_le_left _ _)
        have hr_src : α_fam s₀ r ∈ (O z₀).source := by
          apply hδ₁_src
          refine ⟨?_, hr_icc⟩
          rw [Metric.mem_ball, Real.dist_eq]
          exact lt_of_lt_of_le hr_dist (min_le_left _ _)
        have hev_s_src : ∀ᶠ s in nhdsWithin s₀ (Icc 0 1), α_fam s t₁ ∈ (O z₀).source :=
          ht₁_good.2.eventually ((O z₀).open_source.mem_nhds ht₁_src)
        have hev_s_ball : ∀ᶠ s in nhdsWithin s₀ (Icc 0 1), |s - s₀| < δ₂ := by
          filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds s₀ hδ₂_pos)] with s hs
          simpa [Metric.mem_ball, Real.dist_eq] using hs
        have hev_formula :
            (fun s => α_fam s r) =ᶠ[nhdsWithin s₀ (Icc 0 1)]
              fun s => (O z₀).symm (γ_fam s r) := by
          filter_upwards [hev_s_src, hev_s_ball] with s hs_src hs_ball
          have hγ_J_tgt : ∀ u ∈ Icc aJ bJ, γ_fam s u ∈ (O z₀).target := by
            intro u hu
            have hdist_su : dist (s, u) (s₀, t₀) < δ₂ := by
              rw [Prod.dist_eq]
              refine max_lt (by simpa [Real.dist_eq] using hs_ball) ?_
              simpa [Real.dist_eq] using lt_of_lt_of_le (hJ_dist u hu) (min_le_right _ _)
            exact @hδ₂_tgt (s, u) hdist_su
          let β : ℝ → Vec3 := fun u => (O z₀).symm (γ_fam s u)
          have hβ_cont : ContinuousOn β (Icc aJ bJ) :=
            (O z₀).continuousOn_symm.comp
              ((hγ_fam_cont.comp (continuous_const.prodMk continuous_id)).continuousOn)
              hγ_J_tgt
          have hβ_base : α_fam s t₁ = β t₁ := by
            dsimp [β]
            rw [← (hα_fam_spec s).2.2 t₁ ht₁_good.1, ← hO_coe z₀ (α_fam s t₁)]
            exact ((O z₀).left_inv hs_src).symm
          exact hlift_unique ht₁_J
            ((hα_fam_spec s).1.mono hJ_sub_icc) hβ_cont hβ_base
            (fun u hu => by
              rw [(hα_fam_spec s).2.2 u (hJ_sub_icc hu)]
              dsimp [β]
              rw [← hO_coe z₀]
              exact ((O z₀).right_inv (hγ_J_tgt u hu)).symm)
            r hr_J
        have hsymm_r_eq : (O z₀).symm (γ_fam s₀ r) = α_fam s₀ r := by
          rw [← (hα_fam_spec s₀).2.2 r hr_icc, ← hO_coe z₀ (α_fam s₀ r)]
          exact (O z₀).left_inv hr_src
        have hr_tgt : γ_fam s₀ r ∈ (O z₀).target := by
          rw [← (hα_fam_spec s₀).2.2 r hr_icc, ← hO_coe z₀ (α_fam s₀ r)]
          exact (O z₀).map_source hr_src
        have htend_γr : Tendsto (fun s => γ_fam s r) (nhdsWithin s₀ (Icc 0 1))
            (nhds (γ_fam s₀ r)) :=
          ((hγ_fam_cont.comp (continuous_id.prodMk continuous_const)).tendsto s₀).mono_left
            nhdsWithin_le_nhds
        have hcontAt_symm : ContinuousAt (O z₀).symm (γ_fam s₀ r) :=
          ((O z₀).continuousOn_symm (γ_fam s₀ r) hr_tgt).continuousAt
            ((O z₀).open_target.mem_nhds hr_tgt)
        have htend_symm : Tendsto (fun s => (O z₀).symm (γ_fam s r))
            (nhdsWithin s₀ (Icc 0 1)) (nhds (α_fam s₀ r)) := by
          rw [← hsymm_r_eq]
          exact hcontAt_symm.tendsto.comp htend_γr
        exact htend_symm.congr' hev_formula.symm
      -- By `csInf` on `BadT := {r ∈ [0, 1] | r ∉ T_good}`, `T_good = [0, 1]`
      by_contra hnot_good
      have ht_not_good : t ∉ T_good := fun hg => hnot_good hg.2
      let BadT : Set ℝ := {r ∈ Set.Icc (0 : ℝ) 1 | r ∉ T_good}
      have hBadT_ne : BadT.Nonempty := ⟨t, ht, ht_not_good⟩
      have hBadT_bdd : BddBelow BadT := ⟨0, fun r hr => hr.1.1⟩
      let τ : ℝ := sInf BadT
      have hτ_icc : τ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_csInf hBadT_ne fun r hr => hr.1.1,
         le_trans (csInf_le hBadT_bdd ⟨ht, ht_not_good⟩) ht.2⟩
      obtain ⟨rt, hrt_pos, hrt_prop⟩ := hprop τ hτ_icc
      have hτ_in_good : τ ∈ T_good := by
        rcases eq_or_lt_of_le hτ_icc.1 with hτ0 | hτ_pos
        · rwa [← hτ0]
        · let t₁ : ℝ := max 0 (τ - rt / 2)
          have ht₁_lt_τ : t₁ < τ := max_lt hτ_pos (by linarith)
          have ht₁_icc : t₁ ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨le_max_left _ _, le_trans (le_of_lt ht₁_lt_τ) hτ_icc.2⟩
          have ht₁_good : t₁ ∈ T_good := by
            by_contra hbad1
            exact not_lt_of_ge (csInf_le hBadT_bdd ⟨ht₁_icc, hbad1⟩) ht₁_lt_τ
          have ht₁_dist : |t₁ - τ| < rt := by
            rw [abs_of_neg (by linarith)]
            have : τ - rt / 2 ≤ t₁ := le_max_right _ _
            linarith
          exact hrt_prop ⟨t₁, ht₁_good, ht₁_dist⟩ τ hτ_icc (by simp [hrt_pos])
      obtain ⟨r_bad, hr_bad_mem, hr_bad_lt⟩ :=
        (csInf_lt_iff hBadT_bdd hBadT_ne).mp (lt_add_of_pos_right τ (half_pos hrt_pos))
      have hr_ge_τ : τ ≤ r_bad := csInf_le hBadT_bdd hr_bad_mem
      have hr_dist : |r_bad - τ| < rt := by
        rw [abs_of_nonneg (by linarith)]; linarith
      exact hr_bad_mem.2 (hrt_prop ⟨τ, hτ_in_good, by simp [hrt_pos]⟩ r_bad hr_bad_mem.1 hr_dist)
    -- Now `g(s) := α_fam s 1` satisfies `Φ_map (g s) = y_star` and is locally constant on `[0, 1]`
    let g : ℝ → Vec3 := fun s => α_fam s 1
    have hg_Φ : ∀ s ∈ Set.Icc (0 : ℝ) 1, Φ_map (g s) = y_star := fun s _ => by
      have h1 := (hα_fam_spec s).2.2 1 ⟨zero_le_one, le_refl 1⟩
      simpa [g, γ_fam] using h1
    have hg_const : ∀ s ∈ Set.Icc (0 : ℝ) 1, g s = g 0 := by
      intro s hs
      by_contra hne_s
      let BadS : Set ℝ := {u ∈ Set.Icc (0 : ℝ) 1 | g u ≠ g 0}
      have hBadS_ne : BadS.Nonempty := ⟨s, hs, hne_s⟩
      have hBadS_bdd : BddBelow BadS := ⟨0, fun u hu => hu.1.1⟩
      let σ : ℝ := sInf BadS
      have hσ_icc : σ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_csInf hBadS_ne fun u hu => hu.1.1,
         le_trans (csInf_le hBadS_bdd ⟨hs, hne_s⟩) hs.2⟩
      have hg_tend_σ : Tendsto g (nhdsWithin σ (Set.Icc 0 1)) (nhds (g σ)) :=
        hcont_in_s σ hσ_icc 1 ⟨zero_le_one, le_refl 1⟩
      have hev_loc : ∀ᶠ u in nhdsWithin σ (Set.Icc 0 1), g u = g σ := by
        have hmem_src : (O (g σ)).source ∈ nhds (g σ) :=
          (O (g σ)).open_source.mem_nhds (hO_src (g σ))
        filter_upwards [hg_tend_σ.eventually hmem_src, self_mem_nhdsWithin] with u hu_src hu_icc
        have hOz_eq : O (g σ) (g u) = O (g σ) (g σ) := by
          rw [hO_coe (g σ) (g u), hO_coe (g σ) (g σ), hg_Φ u hu_icc, hg_Φ σ hσ_icc]
        exact (O (g σ)).injOn hu_src (hO_src (g σ)) hOz_eq
      obtain ⟨δ, hδ_pos, hδ_eq⟩ := Metric.mem_nhdsWithin_iff.mp hev_loc
      have hg_σ_eq_0 : g σ = g 0 := by
        rcases eq_or_lt_of_le hσ_icc.1 with hσ0 | hσ_pos
        · rw [hσ0]
        · let u₁ : ℝ := max 0 (σ - δ / 2)
          have hu₁_lt : u₁ < σ := max_lt hσ_pos (by linarith)
          have hu₁_icc : u₁ ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨le_max_left _ _, le_trans (le_of_lt hu₁_lt) hσ_icc.2⟩
          have hu₁_eq0 : g u₁ = g 0 := by
            by_contra hbad1
            exact not_lt_of_ge (csInf_le hBadS_bdd ⟨hu₁_icc, hbad1⟩) hu₁_lt
          have hu₁_ball : u₁ ∈ Metric.ball σ δ := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
            have : σ - δ / 2 ≤ u₁ := le_max_right _ _
            linarith
          exact (hδ_eq ⟨hu₁_ball, hu₁_icc⟩).symm.trans hu₁_eq0
      obtain ⟨u_bad, hu_bad_mem, hu_bad_lt⟩ :=
        (csInf_lt_iff hBadS_bdd hBadS_ne).mp (lt_add_of_pos_right σ (half_pos hδ_pos))
      have hu_ge_σ : σ ≤ u_bad := csInf_le hBadS_bdd hu_bad_mem
      have hu_ball : u_bad ∈ Metric.ball σ δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
      exact hu_bad_mem.2 ((hδ_eq ⟨hu_ball, hu_bad_mem.1⟩).trans hg_σ_eq_0)
    have h01 : g 1 = g 0 := hg_const 1 ⟨zero_le_one, le_refl 1⟩
    dsimp [g] at h01
    rw [hα0_eq, hα1_eq] at h01
    exact h01.symm
  -- Step 5: Assemble `Φ : Vec3 ≃ Vec3` and verify `ContDiff ℝ 3 Φ.symm` + `fderiv` formulas
  let Φ : Vec3 ≃ Vec3 := Equiv.ofBijective Φ_map ⟨hinj_Φ, hsurj_Φ⟩
  have hΦ_coe : ⇑Φ = Φ_map := rfl
  have hΦ_cd' : ContDiff ℝ 3 Φ := hΦ_cd
  have hsymm_local : ∀ y : Vec3,
      let x := Φ.symm y
      Φ.symm =ᶠ[nhds y] hΦ_cd.contDiffAt.localInverse (hf' x) (by norm_num) ∧
      HasFDerivAt Φ.symm ((e x).symm : Vec3 →L[ℝ] Vec3) y := by
    intro y
    let x : Vec3 := Φ.symm y
    have hΦx : Φ_map x = y := Φ.apply_symm_apply y
    let locI : Vec3 → Vec3 := hΦ_cd.contDiffAt.localInverse (hf' x) (by norm_num)
    have hev_right : ∀ᶠ z in nhds (Φ_map x), Φ_map (locI z) = z :=
      (hstrict x).eventually_right_inverse
    rw [hΦx] at hev_right
    have hev_eq : Φ.symm =ᶠ[nhds y] locI := by
      filter_upwards [hev_right] with z hz
      apply hinj_Φ
      rw [← hΦ_coe, Φ.apply_symm_apply z, hΦ_coe, hz]
    have hfderiv_loc : HasFDerivAt locI ((e x).symm : Vec3 →L[ℝ] Vec3) y := by
      have h := ((hstrict x).to_localInverse).hasFDerivAt
      rwa [hΦx] at h
    exact ⟨hev_eq, hfderiv_loc.congr_of_eventuallyEq hev_eq⟩
  have hΦ_symm_cd : ContDiff ℝ 3 Φ.symm := by
    rw [contDiff_iff_contDiffAt]
    intro y
    let x : Vec3 := Φ.symm y
    have hΦx : Φ_map x = y := Φ.apply_symm_apply y
    have hcd_loc := hΦ_cd.contDiffAt.to_localInverse (hf' x) (by norm_num)
    rw [hΦx] at hcd_loc
    exact hcd_loc.congr_of_eventuallyEq (hsymm_local y).1
  refine ⟨Φ, hΦ_coe, hΦ_cd', hΦ_symm_cd, ?_⟩
  intro y w
  let x : Vec3 := Φ.symm y
  have hfderiv_symm : fderiv ℝ Φ.symm y = ((e x).symm : Vec3 →L[ℝ] Vec3) :=
    (hsymm_local y).2.fderiv
  rw [hfderiv_symm]
  refine ⟨?_, he_symm_norm x w⟩
  change fderiv ℝ Φ_map x ((e x).symm w) = w
  rw [← he_coe x]
  exact (e x).apply_symm_apply w

/-- Continuous linear spatial projection `p ↦ spatialPart4 p` on `SpacetimePt4`. -/
private def spatialPart4CLM_mcg : SpacetimePt4 →L[ℝ] Vec3 :=
  ∑ a : Fin 3,
    ContinuousLinearMap.smulRight
      (EuclideanSpace.proj a.succ : SpacetimePt4 →L[ℝ] ℝ)
      (basisVec3 a)

private lemma spatialPart4CLM_mcg_apply (p : SpacetimePt4) :
    spatialPart4CLM_mcg p = spatialPart4 p := by
  ext a
  fin_cases a <;>
    simp [spatialPart4CLM_mcg, spatialPart4, basisVec3, Fin.sum_univ_three, EuclideanSpace.single]

/-- Global `C³` spacelike graph reconstruction `(Φ, f, nM)` in flat 4D Minkowski spacetime
`(ℝ^{1+3}, m)` from a parallel Sen–Witten spinor basis `ψ`, together with the quantitative
uniform spacelikeness criterion (`‖dΦ_x(v)‖ ≤ M_Φ ‖v‖ ⇒ ∃ θ ∈ [0, 1), |∇f|_e ≤ θ`). -/
theorem poincare_graph_embedding_with_spinor
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => k0 x i j))
    (hvac : SatisfiesVacuumConstraints3 g0 k0 Set.univ)
    (hh_c0 : ∀ i j : Fin 3,
      Tendsto (fun x : Vec3 => g0 x i j - euclidMetric3 x i j) (cocompact Vec3) (nhds 0))
    (hdh_L2 : ∀ a i j : Fin 3,
      MemLp (pderiv3 a (fun x => g0 x i j)) 2 (volume : Measure Vec3))
    (hdh_L3 : ∀ a i j : Fin 3,
      MemLp (pderiv3 a (fun x => g0 x i j)) 3 (volume : Measure Vec3))
    (hk_L2 : ∀ i j : Fin 3, MemLp (fun x : Vec3 => k0 x i j) 2 (volume : Measure Vec3))
    (hk_L3 : ∀ i j : Fin 3, MemLp (fun x : Vec3 => k0 x i j) 3 (volume : Measure Vec3))
    {ψ : Fin 8 → SpinorField3}
    (hψ_cd : ∀ A r : Fin 8, ContDiff ℝ 3 (fun x : Vec3 => ψ A x r))
    (hψ_L6 : ∀ A r : Fin 8,
      MemLp (fun x : Vec3 => ψ A x r - (Pi.single A (1 : ℝ) : Spinor8) r) 6
        (volume : Measure Vec3))
    (hψ_cov : ∀ (A : Fin 8) (x : Vec3) (j : Fin 3), senWittenCov3 g0 k0 (ψ A) x j = 0) :
    ∃ (Φ : Vec3 ≃ Vec3) (f : Vec3 → ℝ) (nM : Vec3 → Fin 4 → ℝ),
      (⇑Φ = fun x => spatialPart4 (poincareEmbed4 g0 ψ x)) ∧
      (f = fun y => poincareCoord4 g0 ψ 0 (Φ.symm y)) ∧
      (nM = fun x μ => lorentzFrame ψ x μ 0) ∧
      ContDiff ℝ 3 Φ ∧
      ContDiff ℝ 3 Φ.symm ∧
      ContDiff ℝ 3 f ∧
      (∀ y : Vec3, Real.sqrt (∑ i : Fin 3, (pderiv3 i f y) ^ 2) < 1) ∧
      InducesCauchyData4 minkowskiMetric4 Set.univ
        (fun _ => ![1, 0, 0, 0])
        (fun x => mkSpacetimePt4 (f (Φ x)) (Φ x))
        nM g0 k0 ∧
      (∀ M_Φ : ℝ, 1 ≤ M_Φ →
        (∀ x v : Vec3, ‖fderiv ℝ Φ x v‖ ≤ M_Φ * ‖v‖) →
        ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
          ∀ y : Vec3, Real.sqrt (∑ i : Fin 3, (pderiv3 i f y) ^ 2) ≤ θ) := by
  have hpos : IsRiemannianMetric3 g0 Set.univ := hvac.riemannian
  obtain ⟨_, hX_cd3, hpderiv_X, hind⟩ :=
    poincareEmbed4_inducesCauchyData4 hg_smooth hk_smooth hvac hh_c0
      hdh_L2 hdh_L3 hk_L2 hk_L3 hψ_cd hψ_L6 hψ_cov
  obtain ⟨c0, C0, hc0_pos, _, _, hpinch, _⟩ :=
    exists_uniform_eigenbounds_of_c0 (fun i j => (hg_smooth i j).continuous) hpos hh_c0
  let Φ_map : Vec3 → Vec3 := fun x => spatialPart4 (poincareEmbed4 g0 ψ x)
  have hΦ_map_cd3 : ContDiff ℝ 3 Φ_map := by
    have heq : Φ_map = fun x => spatialPart4CLM_mcg (poincareEmbed4 g0 ψ x) := by
      ext x a; rw [spatialPart4CLM_mcg_apply]
    rw [heq]
    exact spatialPart4CLM_mcg.contDiff.comp hind.contDiff_ι
  have hfderiv_coord : ∀ {F : Vec3 → ℝ} (hF : Differentiable ℝ F) (x v : Vec3),
      fderiv ℝ F x v = ∑ i : Fin 3, v i * pderiv3 i F x := by
    intro F _ x v
    have hv : v = ∑ i : Fin 3, v i • basisVec3 i := by
      ext k; fin_cases k <;> simp [basisVec3, Fin.sum_univ_three, EuclideanSpace.single]
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]; rfl
  have hfderiv_Φ_coord : ∀ (x v : Vec3) (a : Fin 3),
      (fderiv ℝ Φ_map x v) a = ∑ i : Fin 3, v i * coframeV g0 ψ x a.succ i := by
    intro x v a
    let pr_a : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj a
    have hcomp : (fun z : Vec3 => (Φ_map z) a) = poincareCoord4 g0 ψ a.succ := by
      ext z; fin_cases a <;> rfl
    have hdiff_Φ : DifferentiableAt ℝ Φ_map x :=
      (hΦ_map_cd3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiable one_ne_zero x
    have h1 : fderiv ℝ (fun z => (Φ_map z) a) x = pr_a.comp (fderiv ℝ Φ_map x) := by
      change fderiv ℝ (pr_a ∘ Φ_map) x = _
      exact (pr_a.hasFDerivAt.comp x hdiff_Φ.hasFDerivAt).fderiv
    have h2 := congrArg (fun L : Vec3 →L[ℝ] ℝ => L v) h1
    simp only [ContinuousLinearMap.comp_apply, pr_a, EuclideanSpace.coe_proj] at h2
    rw [← h2, hcomp,
      hfderiv_coord ((hX_cd3 a.succ).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3) |>.differentiable
        one_ne_zero) x v]
    exact Finset.sum_congr rfl fun i _ => by rw [hpderiv_X a.succ i x]
  -- Pythagorean-Lorentz identity: `‖dΦ_x(v)‖² = (dX⁰_x(v))² + vᵀ g₀(x) v`
  have hpyth_lorentz : ∀ x v : Vec3,
      ‖fderiv ℝ Φ_map x v‖ ^ 2 =
        (fderiv ℝ (poincareCoord4 g0 ψ 0) x v) ^ 2 +
        ∑ i : Fin 3, ∑ j : Fin 3, v i * g0 x i j * v j := by
    intro x v
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [Real.norm_eq_abs, sq_abs]
    simp_rw [hfderiv_Φ_coord x v,
      hfderiv_coord ((hX_cd3 0).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3) |>.differentiable
        one_ne_zero) x v,
      hpderiv_X 0 _ x]
    have hmet : ∀ i j : Fin 3,
        g0 x i j =
          -coframeV g0 ψ x 0 i * coframeV g0 ψ x 0 j +
          ∑ a : Fin 3, coframeV g0 ψ x a.succ i * coframeV g0 ψ x a.succ j := by
      intro i j
      have hm := (hind.induced_metric x i j).symm
      have hp : ∀ (k : Fin 3) (μ : Fin 4),
          pderiv3 k (fun y => poincareEmbed4 g0 ψ y μ) x = coframeV g0 ψ x μ k :=
        fun k μ => hpderiv_X μ k x
      simp_rw [hp] at hm
      rw [hm]
      simp only [minkowskiMetric4, Matrix.diagonal_apply, Fin.sum_univ_four, Fin.sum_univ_three,
        Fin.isValue, Fin.reduceEq, ↓reduceIte]
      have hs0 : (Fin.succ 0 : Fin 4) = 1 := rfl
      have hs1 : (Fin.succ 1 : Fin 4) = 2 := rfl
      have hs2 : (Fin.succ 2 : Fin 4) = 3 := rfl
      rw [hs0, hs1, hs2]
      ring
    simp_rw [hmet]
    simp only [Fin.sum_univ_three]
    ring
  have hΦ_coerc : ∀ x v : Vec3, c0 * ‖v‖ ≤ ‖fderiv ℝ Φ_map x v‖ := by
    intro x v
    have hv_norm_sq : ‖v‖ ^ 2 = ∑ i : Fin 3, (v i) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simp [Real.norm_eq_abs, sq_abs]
    have hsq : (c0 * ‖v‖) ^ 2 ≤ ‖fderiv ℝ Φ_map x v‖ ^ 2 := by
      rw [hpyth_lorentz x v, mul_pow, hv_norm_sq]
      nlinarith [(hpinch x v).1, sq_nonneg (fderiv ℝ (poincareCoord4 g0 ψ 0) x v)]
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (mul_nonneg (le_of_lt hc0_pos) (norm_nonneg v)),
      Real.sqrt_sq (norm_nonneg _)] at h1
  -- Apply Hadamard's global diffeomorphism theorem
  obtain ⟨Φ, hΦ_coe, hΦ_cd3, hΦ_symm_cd3, hΦ_inv_fderiv⟩ :=
    hadamard_global_diffeo3 hc0_pos hΦ_map_cd3 hΦ_coerc
  let f : Vec3 → ℝ := fun y => poincareCoord4 g0 ψ 0 (Φ.symm y)
  let nM : Vec3 → Fin 4 → ℝ := fun x μ => lorentzFrame ψ x μ 0
  have hf_cd3 : ContDiff ℝ 3 f := (hX_cd3 0).comp hΦ_symm_cd3
  have hf_diff : Differentiable ℝ f :=
    (hf_cd3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiable one_ne_zero
  have hΦ_symm_diff : Differentiable ℝ Φ.symm :=
    (hΦ_symm_cd3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiable one_ne_zero
  have hX0_diff : Differentiable ℝ (poincareCoord4 g0 ψ 0) :=
    (hX_cd3 0).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3) |>.differentiable one_ne_zero
  -- Key gradient identity: for every `y`, setting `G := ∑_i (∂_i f(y))²` and `v := dΦ⁻¹_y(∇f(y))`,
  -- we have `fderiv ℝ Φ (Φ.symm y) v = ∇f(y)`, `‖∇f(y)‖² = G`, and `G = G² + vᵀ g₀(Φ⁻¹(y)) v`
  have hgrad_identity : ∀ y : Vec3,
      let w : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i => pderiv3 i f y
      let x : Vec3 := Φ.symm y
      let v : Vec3 := fderiv ℝ Φ.symm y w
      let G : ℝ := ∑ i : Fin 3, (pderiv3 i f y) ^ 2
      ‖w‖ ^ 2 = G ∧
      fderiv ℝ Φ x v = w ∧
      G = G ^ 2 + ∑ i : Fin 3, ∑ j : Fin 3, v i * g0 x i j * v j := by
    intro y w x v G
    have hw_sq : ‖w‖ ^ 2 = G := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simp [w, G, Real.norm_eq_abs, sq_abs]
    have hΦv_eq_w : fderiv ℝ Φ x v = w := (hΦ_inv_fderiv y w).1
    have hchain_f : fderiv ℝ f y w = fderiv ℝ (poincareCoord4 g0 ψ 0) x v := by
      have hc : fderiv ℝ f y = (fderiv ℝ (poincareCoord4 g0 ψ 0) x).comp (fderiv ℝ Φ.symm y) := by
        change fderiv ℝ ((poincareCoord4 g0 ψ 0) ∘ Φ.symm) y = _
        exact ((hX0_diff x).hasFDerivAt.comp y (hΦ_symm_diff y).hasFDerivAt).fderiv
      rw [hc]; rfl
    have hfw_eq_G : fderiv ℝ f y w = G := by
      rw [hfderiv_coord hf_diff y w]
      dsimp [w, G]
      exact Finset.sum_congr rfl fun i _ => sq (pderiv3 i f y) |>.symm
    have hpyth := hpyth_lorentz x v
    have hΦ_eq : fderiv ℝ Φ_map x v = fderiv ℝ Φ x v := by rw [hΦ_coe]
    rw [hΦ_eq, hΦv_eq_w, hw_sq, ← hchain_f, hfw_eq_G] at hpyth
    exact ⟨hw_sq, hΦv_eq_w, hpyth⟩
  have hf_spacelike_pt : ∀ y : Vec3,
      Real.sqrt (∑ i : Fin 3, (pderiv3 i f y) ^ 2) < 1 := by
    intro y
    let w : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i => pderiv3 i f y
    let x : Vec3 := Φ.symm y
    let v : Vec3 := fderiv ℝ Φ.symm y w
    let G : ℝ := ∑ i : Fin 3, (pderiv3 i f y) ^ 2
    obtain ⟨hw_sq, hΦv_eq_w, hG_eq⟩ :
        ‖w‖ ^ 2 = G ∧
        fderiv ℝ Φ x v = w ∧
        G = G ^ 2 + ∑ i : Fin 3, ∑ j : Fin 3, v i * g0 x i j * v j := hgrad_identity y
    change Real.sqrt G < 1
    have hG_nn : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rcases eq_or_lt_of_le hG_nn with hG0 | hG_pos
    · rw [← hG0, Real.sqrt_zero]; exact zero_lt_one
    · have hv_ne : v ≠ 0 := by
        intro hv0
        have hw0 : w = 0 := by rw [← hΦv_eq_w, hv0, map_zero]
        have : G = 0 := by rw [← hw_sq, hw0, norm_zero, sq]; ring
        linarith
      have hv_norm_pos : 0 < ∑ i : Fin 3, (v i) ^ 2 := by
        have hpos_v : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
        have : ‖v‖ ^ 2 = ∑ i : Fin 3, (v i) ^ 2 := by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          simp [Real.norm_eq_abs, sq_abs]
        nlinarith
      have hquad_pos : 0 < ∑ i : Fin 3, ∑ j : Fin 3, v i * g0 x i j * v j :=
        lt_of_lt_of_le (mul_pos (sq_pos_of_pos hc0_pos) hv_norm_pos) (hpinch x v).1
      have hG_lt1 : G < 1 := by
        have : G * (1 - G) = ∑ i : Fin 3, ∑ j : Fin 3, v i * g0 x i j * v j := by linarith
        by_contra hge1
        have : G * (1 - G) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hG_pos) (by linarith)
        linarith
      calc Real.sqrt G < Real.sqrt 1 := Real.sqrt_lt_sqrt hG_nn hG_lt1
        _ = 1 := Real.sqrt_one
  have hι_eq : (fun x : Vec3 => mkSpacetimePt4 (f (Φ x)) (Φ x)) = poincareEmbed4 g0 ψ := by
    ext x μ
    have hfΦ : f (Φ x) = poincareCoord4 g0 ψ 0 x := by simp [f]
    have hΦx : Φ x = spatialPart4 (poincareEmbed4 g0 ψ x) := congrFun hΦ_coe x
    rw [hfΦ, hΦx]
    fin_cases μ <;> rfl
  have hind_graph :
      InducesCauchyData4 minkowskiMetric4 Set.univ
        (fun _ => ![1, 0, 0, 0])
        (fun x => mkSpacetimePt4 (f (Φ x)) (Φ x))
        nM g0 k0 := by
    rw [hι_eq]; exact hind
  refine ⟨Φ, f, nM, hΦ_coe, rfl, rfl, hΦ_cd3, hΦ_symm_cd3, hf_cd3, hf_spacelike_pt, hind_graph, ?_⟩
  -- Quantitative uniform spacelikeness from `‖fderiv ℝ Φ x v‖ ≤ M_Φ * ‖v‖`
  intro M_Φ hM_ge1 hM_bound
  have hM_pos : 0 < M_Φ := lt_of_lt_of_le zero_lt_one hM_ge1
  let δ_gap : ℝ := c0 ^ 2 / (M_Φ ^ 2 + c0 ^ 2)
  have hδ_pos : 0 < δ_gap := div_pos (sq_pos_of_pos hc0_pos) (by positivity)
  have hδ_lt1 : δ_gap < 1 := by
    dsimp [δ_gap]
    rw [div_lt_one (by positivity)]
    nlinarith [hM_pos]
  let θ : ℝ := Real.sqrt (1 - δ_gap)
  have hθ_nn : 0 ≤ θ := Real.sqrt_nonneg _
  have hθ_lt1 : θ < 1 := by
    dsimp [θ]
    calc Real.sqrt (1 - δ_gap) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
      _ = 1 := Real.sqrt_one
  refine ⟨θ, hθ_nn, hθ_lt1, fun y => ?_⟩
  let w : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i => pderiv3 i f y
  let x : Vec3 := Φ.symm y
  let v : Vec3 := fderiv ℝ Φ.symm y w
  let G : ℝ := ∑ i : Fin 3, (pderiv3 i f y) ^ 2
  obtain ⟨hw_sq, hΦv_eq_w, hG_eq⟩ :
      ‖w‖ ^ 2 = G ∧
      fderiv ℝ Φ x v = w ∧
      G = G ^ 2 + ∑ i : Fin 3, ∑ j : Fin 3, v i * g0 x i j * v j := hgrad_identity y
  change Real.sqrt G ≤ Real.sqrt (1 - δ_gap)
  refine Real.sqrt_le_sqrt ?_
  have hG_nn : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw_le_Mv : G ≤ M_Φ ^ 2 * ‖v‖ ^ 2 := by
    have h1 : ‖w‖ ≤ M_Φ * ‖v‖ := by rw [← hΦv_eq_w]; exact hM_bound x v
    have h2 : ‖w‖ ^ 2 ≤ (M_Φ * ‖v‖) ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg w), abs_of_nonneg (mul_nonneg (le_of_lt hM_pos) (norm_nonneg v))]
      exact h1)
    rwa [hw_sq, mul_pow] at h2
  have hv_norm_sq : ‖v‖ ^ 2 = ∑ i : Fin 3, (v i) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  have hquad_ge : c0 ^ 2 * ‖v‖ ^ 2 ≤ G - G ^ 2 := by
    have h1 := (hpinch x v).1
    rw [← hv_norm_sq] at h1
    linarith
  -- Multiply by `M_Φ ^ 2`: `c0^2 * G ≤ c0^2 * M_Φ^2 * ‖v‖^2 ≤ M_Φ^2 * (G - G^2)`
  have hmul1 : c0 ^ 2 * G ≤ M_Φ ^ 2 * (G - G ^ 2) := by
    calc c0 ^ 2 * G ≤ c0 ^ 2 * (M_Φ ^ 2 * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hw_le_Mv (sq_nonneg c0)
      _ = M_Φ ^ 2 * (c0 ^ 2 * ‖v‖ ^ 2) := by ring
      _ ≤ M_Φ ^ 2 * (G - G ^ 2) :=
          mul_le_mul_of_nonneg_left hquad_ge (sq_nonneg M_Φ)
  rcases eq_or_lt_of_le hG_nn with hG0 | hG_pos
  · linarith
  · have hdiv : c0 ^ 2 ≤ M_Φ ^ 2 * (1 - G) := by
      have h1 : G * c0 ^ 2 ≤ G * (M_Φ ^ 2 * (1 - G)) := by linarith
      exact le_of_mul_le_mul_left h1 hG_pos
    have h1mG_nn : 0 ≤ 1 - G :=
      nonneg_of_mul_nonneg_right (le_trans (sq_nonneg c0) hdiv) (sq_pos_of_pos hM_pos)
    have h1mG : δ_gap ≤ 1 - G := by
      dsimp [δ_gap]
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg c0, h1mG_nn]
    linarith

/-! ### 4. Global `L²` graph embedding & uniform `B^{3/2}_{2,1} × B^{1/2}_{2,1}` Cauchy graph -/

/-- **Borderline-`L²` Global Spacelike Graph Embedding into `(ℝ^{1+3}, m)`**:
Combines `exists_parallel_senWitten_spinor_basis_L2` with `poincare_graph_embedding_with_spinor`. -/
theorem poincare_graph_embedding_L2
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => k0 x i j))
    (hvac : SatisfiesVacuumConstraints3 g0 k0 Set.univ)
    (hh_c0 : ∀ i j : Fin 3,
      Tendsto (fun x : Vec3 => g0 x i j - euclidMetric3 x i j) (cocompact Vec3) (nhds 0))
    (hh_L2 : ∀ i j : Fin 3,
      MemLp (fun x : Vec3 => g0 x i j - euclidMetric3 x i j) 2 (volume : Measure Vec3))
    (hdh_L2 : ∀ a i j : Fin 3,
      MemLp (pderiv3 a (fun x => g0 x i j)) 2 (volume : Measure Vec3))
    (hdh_L3 : ∀ a i j : Fin 3,
      MemLp (pderiv3 a (fun x => g0 x i j)) 3 (volume : Measure Vec3))
    (hk_L2 : ∀ i j : Fin 3, MemLp (fun x : Vec3 => k0 x i j) 2 (volume : Measure Vec3))
    (hk_L3 : ∀ i j : Fin 3, MemLp (fun x : Vec3 => k0 x i j) 3 (volume : Measure Vec3)) :
    ∃ (Φ : Vec3 ≃ Vec3) (f : Vec3 → ℝ) (nM : Vec3 → Fin 4 → ℝ),
      ContDiff ℝ 3 Φ ∧
      ContDiff ℝ 3 Φ.symm ∧
      ContDiff ℝ 3 f ∧
      (∀ y : Vec3, Real.sqrt (∑ i : Fin 3, (pderiv3 i f y) ^ 2) < 1) ∧
      InducesCauchyData4 minkowskiMetric4 Set.univ
        (fun _ => ![1, 0, 0, 0])
        (fun x => mkSpacetimePt4 (f (Φ x)) (Φ x))
        nM g0 k0 := by
  obtain ⟨ψ, hψ_cd, hψ_L6, _, hψ_cov⟩ :=
    exists_parallel_senWitten_spinor_basis_L2 hg_smooth hk_smooth hvac hh_c0 hh_L2
      hdh_L2 hdh_L3 hk_L2 hk_L3
  obtain ⟨Φ, f, nM, _, _, _, hΦ_cd, hΦ_symm_cd, hf_cd, hf_lt1, hind, _⟩ :=
    poincare_graph_embedding_with_spinor hg_smooth hk_smooth hvac hh_c0
      hdh_L2 hdh_L3 hk_L2 hk_L3 hψ_cd hψ_L6 hψ_cov
  exact ⟨Φ, f, nM, hΦ_cd, hΦ_symm_cd, hf_cd, hf_lt1, hind⟩

/-- Uniform unit-ball ray integral bound from a uniform Riesz-potential `|y|⁻²` bound:
if `F ≥ 0` is continuous on `ℝ³` and `∫_{ℝ³} F(x + y) / ‖y‖² dy ≤ K_riesz` uniformly in `x`, then
`∫_{z ∈ B₁} (∫_0^1 F(x + s z) ds) dz ≤ K_riesz` for all `x ∈ ℝ³`. -/
private lemma ray_integral_le_of_riesz_potential
    {F : Vec3 → ℝ} {K_riesz : ℝ}
    (hF_cont : Continuous F)
    (hF_nn : ∀ y : Vec3, 0 ≤ F y)
    (hriesz : ∀ x : Vec3,
      Integrable (fun y : Vec3 => F (x + y) / ‖y‖ ^ 2) volume ∧
      (∫ y : Vec3, F (x + y) / ‖y‖ ^ 2) ≤ K_riesz)
    (x : Vec3) :
    (∫ z in Metric.ball (0 : Vec3) 1, ∫ s in (0 : ℝ)..1, F (x + s • z)) ≤ K_riesz := by
  let B1 : Set Vec3 := Metric.ball (0 : Vec3) 1
  let V1 : ℝ := (volume B1).toReal
  have hV1_nn : 0 ≤ V1 := ENNReal.toReal_nonneg
  have h_uncurry : Continuous (Function.uncurry fun (z : Vec3) (s : ℝ) => F (x + s • z)) :=
    hF_cont.comp (continuous_const.add (continuous_snd.smul continuous_fst))
  -- Compactness bound `M_x ≥ 0` on `closedBall 0 1 ×ˢ Icc 0 1` (used only for `ε → 0⁺` at fixed `x`)
  obtain ⟨M0, hM0⟩ :=
    ((isCompact_closedBall (0 : Vec3) 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      h_uncurry.continuousOn
  let Mx : ℝ := max M0 0
  have hMx_nn : 0 ≤ Mx := le_max_right _ _
  have hF_le_Mx : ∀ y ∈ Metric.closedBall (0 : Vec3) 1, F (x + y) ≤ Mx := by
    intro y hy
    have h1 := hM0 (y, 1) ⟨hy, ⟨zero_le_one, le_refl 1⟩⟩
    simp only [Function.uncurry, one_smul, Real.norm_eq_abs, abs_of_nonneg (hF_nn _)] at h1
    exact le_trans h1 (le_max_left _ _)
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε : ℝ := min (1 / 2) (δ / (V1 * Mx + 1))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_le_1 : ε ≤ 1 := le_of_lt hε_lt1
  have hcont_0ε : Continuous (fun z : Vec3 => ∫ s in (0 : ℝ)..ε, F (x + s • z)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h_uncurry 0 ε
  have hcont_ε1 : Continuous (fun z : Vec3 => ∫ s in ε..1, F (x + s • z)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h_uncurry ε 1
  have hint_0ε : IntegrableOn (fun z : Vec3 => ∫ s in (0 : ℝ)..ε, F (x + s • z)) B1 volume :=
    (hcont_0ε.locallyIntegrable.integrableOn_isCompact
      (isCompact_closedBall (0 : Vec3) 1)).mono_set Metric.ball_subset_closedBall
  have hint_ε1 : IntegrableOn (fun z : Vec3 => ∫ s in ε..1, F (x + s • z)) B1 volume :=
    (hcont_ε1.locallyIntegrable.integrableOn_isCompact
      (isCompact_closedBall (0 : Vec3) 1)).mono_set Metric.ball_subset_closedBall
  have hsplit :
      (∫ z in B1, ∫ s in (0 : ℝ)..1, F (x + s • z)) =
      (∫ z in B1, ∫ s in (0 : ℝ)..ε, F (x + s • z)) +
      (∫ z in B1, ∫ s in ε..1, F (x + s • z)) := by
    have hpt : ∀ z : Vec3,
        (∫ s in (0 : ℝ)..1, F (x + s • z)) =
        (∫ s in (0 : ℝ)..ε, F (x + s • z)) + (∫ s in ε..1, F (x + s • z)) := fun z => by
      have hcs : Continuous (fun s : ℝ => F (x + s • z)) :=
        hF_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hcs.intervalIntegrable 0 ε) (hcs.intervalIntegrable ε 1)).symm
    simp_rw [hpt]
    exact integral_add hint_0ε hint_ε1
  -- Small `[0, ε]` piece is `< δ`
  have hbd_0ε : (∫ z in B1, ∫ s in (0 : ℝ)..ε, F (x + s • z)) ≤ δ := by
    have hconst : IntegrableOn (fun _ : Vec3 => ε * Mx) B1 volume :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    have h1 : (∫ z in B1, ∫ s in (0 : ℝ)..ε, F (x + s • z)) ≤ V1 * (ε * Mx) := by
      calc (∫ z in B1, ∫ s in (0 : ℝ)..ε, F (x + s • z))
          ≤ ∫ _z in B1, (ε * Mx) := by
            refine setIntegral_mono_on hint_0ε hconst measurableSet_ball fun z hz => ?_
            have hz_norm : ‖z‖ ≤ 1 :=
              le_of_lt (by simpa [B1, Metric.mem_ball, dist_zero_right] using hz)
            have hcs : Continuous (fun s : ℝ => F (x + s • z)) :=
              hF_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
            calc (∫ s in (0 : ℝ)..ε, F (x + s • z))
                ≤ ∫ _s in (0 : ℝ)..ε, Mx := by
                  refine intervalIntegral.integral_mono_on (le_of_lt hε_pos)
                    (hcs.intervalIntegrable 0 ε) intervalIntegrable_const fun s hs => ?_
                  apply hF_le_Mx
                  rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
                    Real.norm_of_nonneg hs.1]
                  calc s * ‖z‖ ≤ ε * 1 :=
                        mul_le_mul hs.2 hz_norm (norm_nonneg z) (le_of_lt hε_pos)
                    _ ≤ 1 := by linarith
              _ = ε * Mx := by simp [smul_eq_mul]
        _ = V1 * (ε * Mx) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    have hε_le : ε ≤ δ / (V1 * Mx + 1) := min_le_right _ _
    have h2 : (V1 * Mx) * ε ≤ (V1 * Mx + 1) * (δ / (V1 * Mx + 1)) := by
      calc (V1 * Mx) * ε ≤ (V1 * Mx + 1) * ε :=
            mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hε_pos)
        _ ≤ (V1 * Mx + 1) * (δ / (V1 * Mx + 1)) :=
            mul_le_mul_of_nonneg_left hε_le (by positivity)
    have h3 : (V1 * Mx + 1) * (δ / (V1 * Mx + 1)) = δ :=
      mul_div_cancel₀ δ (by positivity)
    nlinarith
  -- Main `[ε, 1]` piece is `≤ K_riesz`
  have hbd_ε1 : (∫ z in B1, ∫ s in ε..1, F (x + s • z)) ≤ K_riesz := by
    simp_rw [intervalIntegral.integral_of_le hε_le_1]
    let μz : Measure Vec3 := volume.restrict B1
    let μs : Measure ℝ := volume.restrict (Set.Ioc ε 1)
    have hprod_int1 : Integrable (fun p : Vec3 × ℝ => F (x + p.2 • p.1)) (μz.prod μs) := by
      dsimp only [μz, μs]
      rw [Measure.prod_restrict]
      have : IsFiniteMeasure ((volume : Measure (Vec3 × ℝ)).restrict (B1 ×ˢ Set.Ioc ε 1)) := by
        refine ⟨?_⟩
        rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_lt_top measure_ball_lt_top measure_Ioc_lt_top
      refine (integrable_const Mx).mono' h_uncurry.aestronglyMeasurable ?_
      exact ae_restrict_of_forall_mem (measurableSet_ball.prod measurableSet_Ioc) fun p hp => by
        rw [Real.norm_of_nonneg (hF_nn _)]
        apply hF_le_Mx
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (le_of_lt (lt_trans hε_pos hp.2.1))]
        have hz1 : ‖p.1‖ ≤ 1 :=
          le_of_lt (by simpa [B1, Metric.mem_ball, dist_zero_right] using hp.1)
        nlinarith [hp.2.2, norm_nonneg p.1]
    rw [MeasureTheory.integral_integral_swap hprod_int1]
    -- Rewrite inner integral for `s ∈ Ioc ε 1` via `setIntegral_unitBall_smul_eq`
    let U_cone : Set (ℝ × Vec3) := {p : ℝ × Vec3 | ‖p.2‖ < p.1}
    have hU_meas : MeasurableSet U_cone :=
      (isOpen_lt continuous_snd.norm continuous_fst).measurableSet
    let H : ℝ × Vec3 → ℝ :=
      U_cone.indicator fun p => ((max p.1 ε) ^ 3)⁻¹ * F (x + p.2)
    have hH_meas : AEStronglyMeasurable H (μs.prod μz) := by
      have hcont_base : Continuous (fun p : ℝ × Vec3 => ((max p.1 ε) ^ 3)⁻¹ * F (x + p.2)) := by
        refine (Continuous.inv₀ ((continuous_fst.max continuous_const).pow 3) ?_).mul
          (hF_cont.comp (continuous_const.add continuous_snd))
        intro p
        exact pow_ne_zero 3 (ne_of_gt (lt_of_lt_of_le hε_pos (le_max_right _ _)))
      exact hcont_base.aestronglyMeasurable.indicator hU_meas
    have hH_int : Integrable H (μs.prod μz) := by
      dsimp only [μs, μz]
      rw [Measure.prod_restrict]
      have : IsFiniteMeasure ((volume : Measure (ℝ × Vec3)).restrict (Set.Ioc ε 1 ×ˢ B1)) := by
        refine ⟨?_⟩
        rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_ball_lt_top
      refine (integrable_const ((ε ^ 3)⁻¹ * Mx)).mono'
        (by rwa [← Measure.prod_restrict]) ?_
      exact ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_ball) fun p hp => by
        dsimp only [H]
        by_cases hmem : p ∈ U_cone
        · rw [Set.indicator_of_mem hmem]
          have hmax_ge : ε ≤ max p.1 ε := le_max_right _ _
          have hinv_nn : 0 ≤ ((max p.1 ε) ^ 3)⁻¹ :=
            inv_nonneg.mpr (pow_nonneg (le_trans (le_of_lt hε_pos) hmax_ge) 3)
          rw [Real.norm_of_nonneg (mul_nonneg hinv_nn (hF_nn _))]
          have hinv_le : ((max p.1 ε) ^ 3)⁻¹ ≤ (ε ^ 3)⁻¹ :=
            inv_anti₀ (pow_pos hε_pos 3) (pow_le_pow_left₀ (le_of_lt hε_pos) hmax_ge 3)
          have hFy_le : F (x + p.2) ≤ Mx := hF_le_Mx p.2 (Metric.ball_subset_closedBall hp.2)
          exact mul_le_mul hinv_le hFy_le (hF_nn _) (inv_nonneg.mpr (pow_nonneg (le_of_lt hε_pos) 3))
        · rw [Set.indicator_of_notMem hmem, norm_zero]
          exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hε_pos) 3)) hMx_nn
    have hinner_eq : ∀ s ∈ Set.Ioc ε 1,
        (∫ z in B1, F (x + s • z)) = ∫ y in B1, H (s, y) := by
      intro s hs
      have hs_pos : 0 < s := lt_trans hε_pos hs.1
      rw [setIntegral_unitBall_smul_eq x hs_pos]
      have hsub : Metric.ball (0 : Vec3) s ⊆ B1 := Metric.ball_subset_ball hs.2
      have hmax_s : max s ε = s := max_eq_left (le_of_lt hs.1)
      have hind_eq :
          (fun y : Vec3 => H (s, y)) =
            (Metric.ball (0 : Vec3) s).indicator (fun y => (s ^ 3)⁻¹ * F (x + y)) := by
        ext y
        dsimp only [H, U_cone]
        by_cases hy : ‖y‖ < s
        · have hy1 : (s, y) ∈ {p : ℝ × Vec3 | ‖p.2‖ < p.1} := hy
          have hy2 : y ∈ Metric.ball (0 : Vec3) s := by
            simpa [Metric.mem_ball, dist_zero_right] using hy
          rw [Set.indicator_of_mem hy1, Set.indicator_of_mem hy2, hmax_s]
        · have hy1 : (s, y) ∉ {p : ℝ × Vec3 | ‖p.2‖ < p.1} := hy
          have hy2 : y ∉ Metric.ball (0 : Vec3) s := by
            simpa [Metric.mem_ball, dist_zero_right] using hy
          rw [Set.indicator_of_notMem hy1, Set.indicator_of_notMem hy2]
      rw [hind_eq, setIntegral_indicator measurableSet_ball, Set.inter_eq_right.mpr hsub,
        integral_const_mul]
    have hswap2 :
        (∫ s in Set.Ioc ε 1, ∫ z in B1, F (x + s • z)) =
          ∫ y in B1, ∫ s in Set.Ioc ε 1, H (s, y) := by
      rw [setIntegral_congr_fun measurableSet_Ioc hinner_eq]
      exact MeasureTheory.integral_integral_swap hH_int
    rw [hswap2]
    -- Bound `∫_{s ∈ Ioc ε 1} H(s, y) ≤ F(x + y) / ‖y‖²` for every `y ∈ B1 \ {0}`
    have hae_ne0 : ∀ᵐ y : Vec3 ∂(volume.restrict B1), y ≠ 0 := by
      have h0 : (volume.restrict B1) ({(0 : Vec3)} : Set Vec3) = 0 := by
        rw [Measure.restrict_apply (measurableSet_singleton _)]
        exact measure_mono_null Set.inter_subset_left (measure_singleton (0 : Vec3))
      rw [ae_iff]
      refine measure_mono_null (fun y hy => ?_) h0
      have hy0 : y = 0 := Classical.not_not.mp hy
      exact Set.mem_singleton_iff.mpr hy0
    have hpt_y : ∀ y ∈ B1, y ≠ 0 →
        (∫ s in Set.Ioc ε 1, H (s, y)) ≤ F (x + y) / ‖y‖ ^ 2 := by
      intro y hy hy_ne
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
      have hy_lt1 : ‖y‖ < 1 := by simpa [B1, Metric.mem_ball, dist_zero_right] using hy
      let a : ℝ := max ε ‖y‖
      let S_gt : Set ℝ := {s : ℝ | ‖y‖ < s}
      have hSgt_meas : MeasurableSet S_gt :=
        (isOpen_lt continuous_const continuous_id).measurableSet
      have ha_pos : 0 < a := lt_of_lt_of_le hε_pos (le_max_left _ _)
      have ha_le1 : a ≤ 1 := max_le hε_le_1 (le_of_lt hy_lt1)
      have hset_eq : Set.Ioc ε 1 ∩ S_gt = Set.Ioc a 1 := by
        ext s
        simp only [S_gt, Set.mem_inter_iff, Set.mem_Ioc, a, max_lt_iff]
        exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
      have hH_slice :
          (∫ s in Set.Ioc ε 1, H (s, y)) =
            F (x + y) * ∫ s in Set.Ioc a 1, (s ^ 3)⁻¹ := by
        have hind_s :
            Set.EqOn (fun s : ℝ => H (s, y))
              (S_gt.indicator fun s => F (x + y) * (s ^ 3)⁻¹)
              (Set.Ioc ε 1) := by
          intro s hs
          dsimp only [H, U_cone]
          have hmax_s : max s ε = s := max_eq_left (le_of_lt hs.1)
          by_cases hlt : ‖y‖ < s
          · have h1 : (s, y) ∈ {p : ℝ × Vec3 | ‖p.2‖ < p.1} := hlt
            have h2 : s ∈ S_gt := hlt
            rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
            dsimp only
            rw [hmax_s, mul_comm]
          · have h1 : (s, y) ∉ {p : ℝ × Vec3 | ‖p.2‖ < p.1} := hlt
            have h2 : s ∉ S_gt := hlt
            rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
        rw [setIntegral_congr_fun measurableSet_Ioc hind_s,
          setIntegral_indicator hSgt_meas, hset_eq, integral_const_mul]
      rw [hH_slice, ← intervalIntegral.integral_of_le ha_le1]
      -- Compute `∫_a^1 s⁻³ ds = (1/2) (a⁻² - 1) ≤ 1 / ‖y‖²`
      let prim : ℝ → ℝ := fun s => -(1 / 2 : ℝ) * (s ^ 2)⁻¹
      have hprim_deriv : ∀ s ∈ Set.uIcc a 1, HasDerivAt prim ((s ^ 3)⁻¹) s := by
        intro s hs
        rw [Set.uIcc_of_le ha_le1] at hs
        have hs_pos : 0 < s := lt_of_lt_of_le ha_pos hs.1
        have hs_ne : s ≠ 0 := ne_of_gt hs_pos
        have hd1 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * s) s := by
          simpa using (hasDerivAt_pow 2 s)
        have hd2 : HasDerivAt (fun r : ℝ => (r ^ 2)⁻¹) (-(2 * s) / (s ^ 2) ^ 2) s :=
          hd1.inv (pow_ne_zero 2 hs_ne)
        have hd3 := hd2.const_mul (-(1 / 2 : ℝ))
        refine hd3.congr_deriv ?_
        field_simp [hs_ne]
      have hint_s3 : IntervalIntegrable (fun s : ℝ => (s ^ 3)⁻¹) volume a 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le ha_le1]
        exact ContinuousOn.inv₀ (continuousOn_pow 3) fun s hs =>
          pow_ne_zero 3 (ne_of_gt (lt_of_lt_of_le ha_pos hs.1))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim_deriv hint_s3
      have hbound_s : (∫ s in a..1, (s ^ 3)⁻¹) ≤ 1 / ‖y‖ ^ 2 := by
        rw [hftc]
        dsimp only [prim]
        have hy_le_a : ‖y‖ ≤ a := le_max_right _ _
        have hsq_le : ‖y‖ ^ 2 ≤ a ^ 2 :=
          pow_le_pow_left₀ (le_of_lt hy_pos) hy_le_a 2
        have hinv_le : (a ^ 2)⁻¹ ≤ (‖y‖ ^ 2)⁻¹ :=
          inv_anti₀ (sq_pos_of_pos hy_pos) hsq_le
        have hinv_nn : 0 ≤ (‖y‖ ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
        have h1sq : ((1 : ℝ) ^ 2)⁻¹ = 1 := by norm_num
        have hhalf : (-(1 / 2 : ℝ) * 1 - -(1 / 2 : ℝ) * (a ^ 2)⁻¹) = (1 / 2 : ℝ) * (a ^ 2)⁻¹ - 1 / 2 := by ring
        rw [h1sq, hhalf, one_div (‖y‖ ^ 2)]
        linarith
      calc F (x + y) * (∫ s in a..1, (s ^ 3)⁻¹)
          ≤ F (x + y) * (1 / ‖y‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hbound_s (hF_nn _)
        _ = F (x + y) / ‖y‖ ^ 2 := mul_one_div _ _
    have hint_B1_H : IntegrableOn (fun y : Vec3 => ∫ s in Set.Ioc ε 1, H (s, y)) B1 volume :=
      hH_int.swap.integral_prod_left
    calc (∫ y in B1, ∫ s in Set.Ioc ε 1, H (s, y))
        ≤ ∫ y in B1, F (x + y) / ‖y‖ ^ 2 := by
          refine integral_mono_ae hint_B1_H (hriesz x).1.integrableOn ?_
          filter_upwards [hae_ne0, self_mem_ae_restrict measurableSet_ball] with y hy_ne hy_B1
          exact hpt_y y hy_B1 hy_ne
      _ ≤ ∫ y : Vec3, F (x + y) / ‖y‖ ^ 2 :=
          setIntegral_le_integral (hriesz x).1
            (Eventually.of_forall fun y => div_nonneg (hF_nn _) (sq_nonneg _))
      _ ≤ K_riesz := (hriesz x).2
  linarith

/-- **Uniform Spacelike Cauchy-Graph Reconstruction in `B^{3/2}_{2,1}(ℝ³) × B^{1/2}_{2,1}(ℝ³)`**:
For every radial smooth Littlewood–Paley cutoff `η` (`IsLittlewoodPaleyCutoff3`) and every `C³ × C²`
3D Einstein vacuum initial data set `(g₀, k₀)` on `ℝ³` with
`(g₀ - I₃, k₀) ∈ B^{3/2}_{2,1}(ℝ³) × B^{1/2}_{2,1}(ℝ³)`:
`(g₀, k₀)` embeds globally isometrically into geodesically complete flat 4D Minkowski spacetime
`(ℝ^{1+3}, m)` as a uniformly spacelike `C³` Cauchy graph `Σ_f = {(f(Φ x), Φ x)}` (`0 ≤ θ < 1`,
`|∇f(y)|_e ≤ θ` for all `y ∈ ℝ³`), so `Σ_f` is an `IsCauchyHypersurface4` of `(ℝ^{1+3}, m)` and
`(ℝ^{1+3}, m)` with `τ_M(p) = p⁰ - f(p_sp)` is a global `IsGloballyHyperbolicVacuumDevelopment4` of
`(g₀, k₀)`. -/
theorem poincare_cauchy_graph_besov_s32
    {η : Vec3 → ℝ} (hη : IsLittlewoodPaleyCutoff3 η)
    (g0 k0 : Sym2Field3)
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => k0 x i j))
    (hvac : SatisfiesVacuumConstraints3 g0 k0 Set.univ)
    (hg_B : MemSym2BesovB21_3 η (3 / 2) (fun x => g0 x - euclidMetric3 x))
    (hk_B : MemSym2BesovB21_3 η (1 / 2) k0) :
    ∃ (Φ : Vec3 ≃ Vec3) (f : Vec3 → ℝ) (θ : ℝ) (nM : Vec3 → Fin 4 → ℝ),
      0 ≤ θ ∧ θ < 1 ∧
      ContDiff ℝ 3 Φ ∧
      ContDiff ℝ 3 Φ.symm ∧
      ContDiff ℝ 3 f ∧
      (∀ y : Vec3, Real.sqrt (∑ i : Fin 3, (pderiv3 i f y) ^ 2) ≤ θ) ∧
      InducesCauchyData4 minkowskiMetric4 Set.univ
        (fun _ => ![1, 0, 0, 0])
        (fun x => mkSpacetimePt4 (f (Φ x)) (Φ x))
        nM g0 k0 ∧
      IsCauchyHypersurface4 minkowskiMetric4 Set.univ
        (fun _ => ![1, 0, 0, 0])
        (Set.range fun x => mkSpacetimePt4 (f (Φ x)) (Φ x)) ∧
      IsGeodesicallyComplete4 minkowskiMetric4 Set.univ ∧
      IsGloballyHyperbolicVacuumDevelopment4 g0 k0 Set.univ minkowskiMetric4
        (fun p => p 0 - f (spatialPart4 p))
        (fun x => mkSpacetimePt4 (f (Φ x)) (Φ x))
        nM := by
  have hpos : IsRiemannianMetric3 g0 Set.univ := hvac.riemannian
  have hh_B : ∀ i j : Fin 3, MemBesovB21_3 η (3 / 2) (fun x => g0 x i j - euclidMetric3 x i j) :=
    fun i j => hg_B i j
  have hh_L2 : ∀ i j : Fin 3,
      MemLp (fun x : Vec3 => g0 x i j - euclidMetric3 x i j) 2 (volume : Measure Vec3) :=
    fun i j => (hh_B i j).1
  have hh_c0 : ∀ i j : Fin 3,
      Tendsto (fun x : Vec3 => g0 x i j - euclidMetric3 x i j) (cocompact Vec3) (nhds 0) :=
    fun i j => tendsto_cocompact_zero_of_memBesovB21_3_s32 hη
      ((hg_smooth i j).continuous.sub continuous_const) (hh_B i j)
  have hpderiv_sub : ∀ (a i j : Fin 3),
      pderiv3 a (fun x => g0 x i j - euclidMetric3 x i j) = pderiv3 a (fun x => g0 x i j) := by
    intro a i j
    ext x
    let gij : Vec3 → ℝ := fun y => g0 y i j
    let cij : ℝ := euclidMetric3 0 i j
    have h1 : HasFDerivAt gij (fderiv ℝ gij x) x :=
      ((hg_smooth i j).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiable
        one_ne_zero x |>.hasFDerivAt
    exact congrArg (fun L : Vec3 →L[ℝ] ℝ => L (basisVec3 a)) ((h1.sub_const cij).fderiv)
  have hdh_B : ∀ a i j : Fin 3,
      MemBesovB21_3 η (1 / 2) (pderiv3 a (fun x => g0 x i j)) := by
    intro a i j
    rw [← hpderiv_sub a i j]
    exact memBesovB21_3_pderiv3_s32 hη
      (((hg_smooth i j).sub contDiff_const).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3))
      (hh_B i j) a
  have hdh_L2 : ∀ a i j : Fin 3,
      MemLp (pderiv3 a (fun x => g0 x i j)) 2 (volume : Measure Vec3) :=
    fun a i j => (hdh_B a i j).1
  have hdh_L3 : ∀ a i j : Fin 3,
      MemLp (pderiv3 a (fun x => g0 x i j)) 3 (volume : Measure Vec3) := fun a i j => by
    have hH12 : MemH12_3 (pderiv3 a (fun x => g0 x i j)) :=
      memHs_3_of_memBesovB21_3 hη (by norm_num) (hdh_B a i j)
    exact memLp_three_of_memH12_3 hH12
  have hk_L2 : ∀ i j : Fin 3, MemLp (fun x : Vec3 => k0 x i j) 2 (volume : Measure Vec3) :=
    fun i j => (hk_B i j).1
  have hk_L3 : ∀ i j : Fin 3, MemLp (fun x : Vec3 => k0 x i j) 3 (volume : Measure Vec3) :=
    fun i j => by
      have hH12 : MemH12_3 (fun x => k0 x i j) :=
        memHs_3_of_memBesovB21_3 hη (by norm_num) (hk_B i j)
      exact memLp_three_of_memH12_3 hH12
  -- Parallel Sen-Witten spinor basis `ψ` and graph embedding `(Φ, f, nM)`
  obtain ⟨ψ, hψ_cd, hψ_L6, _, hψ_cov⟩ :=
    exists_parallel_senWitten_spinor_basis_L2 hg_smooth hk_smooth hvac hh_c0 hh_L2
      hdh_L2 hdh_L3 hk_L2 hk_L3
  obtain ⟨Φ, f, nM, hΦ_coe, _, _, hΦ_cd, hΦ_symm_cd, hf_cd, _, hind, hunif_crit⟩ :=
    poincare_graph_embedding_with_spinor hg_smooth hk_smooth hvac hh_c0
      hdh_L2 hdh_L3 hk_L2 hk_L3 hψ_cd hψ_L6 hψ_cov
  obtain ⟨hΛ_cd3, hΛ_ortho1, _, _, hΛ00, _, _⟩ :=
    lorentzFrame_ortho_and_transport hg_smooth hk_smooth hpos hh_c0
      hdh_L2 hdh_L3 hk_L2 hk_L3 hψ_cd hψ_L6 hψ_cov
  obtain ⟨_, hX_cd3, hpderiv_X, _⟩ :=
    poincareEmbed4_inducesCauchyData4 hg_smooth hk_smooth hvac hh_c0
      hdh_L2 hdh_L3 hk_L2 hk_L3 hψ_cd hψ_L6 hψ_cov
  -- Step 1: Uniform Riesz-potential bound on `connNorm3 g0 k0` across all `x ∈ ℝ³`
  obtain ⟨_, B, _, _, hB1, _, _, hB_all, _, _⟩ :=
    cholesky_uniform_and_perturbation_bounds (fun i j => (hg_smooth i j).continuous) hpos hh_c0
  have homega_bd := (spinConn3_and_curv3_identities hg_smooth hpos).2.2.2.2.1
  have hM_cd2 := (senWittenConnMat3_smooth_and_Lp hg_smooth hk_smooth hpos hh_c0
    hdh_L2 hdh_L3 hk_L2 hk_L3).1
  have hM_cont : ∀ (j : Fin 3) (r s : Fin 8), Continuous (fun y => senWittenConnMat3 g0 k0 y j r s) :=
    fun j r s => (hM_cd2 j r s).continuous
  have hfM_cont : Continuous (connNorm3 g0 k0) :=
    continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun r _ =>
      continuous_finsetSum _ fun s _ => (hM_cont j r s).abs
  have hfM_nn : ∀ y : Vec3, 0 ≤ connNorm3 g0 k0 y := fun y =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hcliff_bd : ∀ (c d : Fin 3) (r s : Fin 8), |cliffBiv c d r s| ≤ 2 := by
    intro c d r s
    have hZ : |cliffBiv2Z c d r s| ≤ 4 := by revert c d r s; decide
    rw [cliffBiv_eq_half_map]
    simp only [Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul,
      eq_intCast]
    have hR : |(cliffBiv2Z c d r s : ℝ)| ≤ 4 := by exact_mod_cast hZ
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  have hboost_bd : ∀ (c : Fin 3) (r s : Fin 8), |cliffBoost c r s| ≤ 2 := by
    intro c r s
    have hZ : |cliffBoostZ c r s| ≤ 2 := by revert c r s; decide
    rw [cliffBoost_eq_map]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
    exact_mod_cast hZ
  let C_dom : ℝ := 50000 * B ^ 4
  have hCdom_nn : 0 ≤ C_dom := by dsimp [C_dom]; positivity
  have hconn_dom : ∀ y : Vec3,
      connNorm3 g0 k0 y ≤
        C_dom * ((∑ a : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, |pderiv3 a (fun w => g0 w i j) y|) +
                 (∑ i : Fin 3, ∑ j : Fin 3, |k0 y i j|)) := by
    intro y
    let S_dg : ℝ := ∑ a : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, |pderiv3 a (fun w => g0 w i j) y|
    let S_k : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, |k0 y i j|
    have hSdg_nn : 0 ≤ S_dg :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hSk_nn : 0 ≤ S_k :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hentry : ∀ (j : Fin 3) (r s : Fin 8),
        |senWittenConnMat3 g0 k0 y j r s| ≤ 250 * B ^ 4 * (S_dg + S_k) := by
      intro j r s
      have hω : ∀ c d : Fin 3, |spinConn3 g0 y j c d| ≤ 50 * B ^ 4 * S_dg :=
        homega_bd y B hB1 (hB_all y) j
      have hA_bd : |spinConnMat3 g0 y j r s| ≤ 225 * B ^ 4 * S_dg := by
        unfold spinConnMat3
        simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
        rw [abs_mul, abs_of_neg (by norm_num : -(1 / 4 : ℝ) < 0), neg_neg]
        have hsum :
            |∑ c : Fin 3, ∑ d : Fin 3, spinConn3 g0 y j c d * cliffBiv c d r s| ≤
              ∑ _c : Fin 3, ∑ _d : Fin 3, (50 * B ^ 4 * S_dg) * 2 := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c _ => ?_)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d _ => ?_)
          rw [abs_mul]
          exact mul_le_mul (hω c d) (hcliff_bd c d r s) (abs_nonneg _) (by positivity)
        have hsum' :
            (∑ _c : Fin 3, ∑ _d : Fin 3, (50 * B ^ 4 * S_dg) * 2) = 900 * B ^ 4 * S_dg := by
          simp; ring
        linarith
      have hkj_le : ∀ l : Fin 3, |k0 y j l| ≤ S_k := fun l =>
        le_trans
          (Finset.single_le_sum (f := fun q : Fin 3 => |k0 y j q|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ l))
          (Finset.single_le_sum (f := fun p : Fin 3 => ∑ q : Fin 3, |k0 y p q|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j))
      have hB_bd : |extrinsicConnMat3 g0 k0 y j r s| ≤ 9 * B * S_k := by
        unfold extrinsicConnMat3
        simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hsum :
            |∑ c : Fin 3, (∑ l : Fin 3, k0 y j l * choleskyE g0 y c l) * cliffBoost c r s| ≤
              ∑ _c : Fin 3, (∑ _l : Fin 3, S_k * B) * 2 := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c _ => ?_)
          rw [abs_mul]
          refine mul_le_mul ?_ (hboost_bd c r s) (abs_nonneg _) (by positivity)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun l _ => ?_)
          rw [abs_mul]
          exact mul_le_mul (hkj_le l) (hB_all y l c).2.1 (abs_nonneg _) (by positivity)
        have hsum' : (∑ _c : Fin 3, (∑ _l : Fin 3, S_k * B) * 2) = 18 * B * S_k := by
          simp; ring
        linarith
      have hB_pow : B ≤ B ^ 4 := by
        have : B ^ 1 ≤ B ^ 4 := pow_le_pow_right₀ hB1 (by decide)
        simpa using this
      have hadd := abs_add_le (spinConnMat3 g0 y j r s) (extrinsicConnMat3 g0 k0 y j r s)
      change |spinConnMat3 g0 y j r s + extrinsicConnMat3 g0 k0 y j r s| ≤ _
      nlinarith
    obtain ⟨S_cn, hS_cn⟩ : ∃ S_cn : ℝ, S_cn = connNorm3 g0 k0 y := ⟨_, rfl⟩
    rw [← hS_cn]
    have hsum_bd : S_cn ≤ ∑ _j : Fin 3, ∑ _r : Fin 8, ∑ _s : Fin 8,
        (250 * B ^ 4 * (S_dg + S_k)) := by
      rw [hS_cn]
      exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun r _ =>
        Finset.sum_le_sum fun s _ => hentry j r s
    have hcard :
        (∑ _j : Fin 3, ∑ _r : Fin 8, ∑ _s : Fin 8, (250 * B ^ 4 * (S_dg + S_k))) =
          48000 * B ^ 4 * (S_dg + S_k) := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    rw [hcard] at hsum_bd
    have hB4_nn : 0 ≤ B ^ 4 := by positivity
    dsimp [C_dom]
    change S_cn ≤ 50000 * B ^ 4 * (S_dg + S_k)
    nlinarith
  -- Apply `riesz_potential_bound_of_memBesovB21_3_s12` to each of the 36 components of `(∂g₀, k₀)`
  let ι36 : Type := (Fin 3 × Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)
  let comp36 : ι36 → Vec3 → ℝ := fun idx y =>
    match idx with
    | Sum.inl (a, i, j) => pderiv3 a (fun w => g0 w i j) y
    | Sum.inr (i, j) => k0 y i j
  have hcomp_B : ∀ idx : ι36, MemBesovB21_3 η (1 / 2) (comp36 idx) := by
    intro idx
    cases idx with
    | inl p => exact hdh_B p.1 p.2.1 p.2.2
    | inr p => exact hk_B p.1 p.2
  have hriesz_each : ∀ idx : ι36,
      ∃ K_idx : ℝ, 0 ≤ K_idx ∧
        ∀ x : Vec3,
          Integrable (fun y : Vec3 => |comp36 idx (x + y)| / ‖y‖ ^ 2) volume ∧
          (∫ y : Vec3, |comp36 idx (x + y)| / ‖y‖ ^ 2) ≤ K_idx := by
    intro idx
    obtain ⟨C, hC_nn, hC_bd⟩ := riesz_potential_bound_of_memBesovB21_3_s12 hη (hcomp_B idx)
    have hnorm_nn : 0 ≤ besovB21Norm3 η (1 / 2) (comp36 idx) :=
      tsum_nonneg fun k => mul_nonneg (Real.rpow_nonneg zero_le_two _)
        (Real.sqrt_nonneg _)
    exact ⟨C * besovB21Norm3 η (1 / 2) (comp36 idx), mul_nonneg hC_nn hnorm_nn, hC_bd⟩
  choose K_idx hK_nn hK_bd using hriesz_each
  let K_riesz : ℝ := C_dom * (∑ idx : ι36, K_idx idx) + 1
  have hK_riesz_pos : 0 < K_riesz := by
    have : 0 ≤ ∑ idx : ι36, K_idx idx := Finset.sum_nonneg fun idx _ => hK_nn idx
    dsimp [K_riesz]; positivity
  have hconn_riesz : ∀ x : Vec3,
      Integrable (fun y : Vec3 => connNorm3 g0 k0 (x + y) / ‖y‖ ^ 2) volume ∧
      (∫ y : Vec3, connNorm3 g0 k0 (x + y) / ‖y‖ ^ 2) ≤ K_riesz := by
    intro x
    let domF : Vec3 → ℝ := fun y =>
      C_dom * ∑ idx : ι36, |comp36 idx (x + y)| / ‖y‖ ^ 2
    have hdom_int : Integrable domF volume :=
      (integrable_finsetSum _ fun idx _ => (hK_bd idx x).1).const_mul C_dom
    have hmeas_cn : AEStronglyMeasurable
        (fun y : Vec3 => connNorm3 g0 k0 (x + y) / ‖y‖ ^ 2) volume :=
      ((hfM_cont.comp (continuous_const.add continuous_id)).measurable.div
        (continuous_norm.pow 2).measurable).aestronglyMeasurable
    have hpw_le : ∀ y : Vec3, connNorm3 g0 k0 (x + y) / ‖y‖ ^ 2 ≤ domF y := by
      intro y
      have h1 := hconn_dom (x + y)
      have hsum_eq :
          (∑ idx : ι36, |comp36 idx (x + y)|) =
            (∑ a : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, |pderiv3 a (fun w => g0 w i j) (x + y)|) +
            (∑ i : Fin 3, ∑ j : Fin 3, |k0 (x + y) i j|) := by
        simp only [ι36, comp36, Fintype.sum_sum_type, Fintype.sum_prod_type]
      have h2 : connNorm3 g0 k0 (x + y) / ‖y‖ ^ 2 ≤
          (C_dom * ∑ idx : ι36, |comp36 idx (x + y)|) / ‖y‖ ^ 2 := by
        rw [hsum_eq]
        exact div_le_div_of_nonneg_right h1 (sq_nonneg _)
      have h3 : (C_dom * ∑ idx : ι36, |comp36 idx (x + y)|) / ‖y‖ ^ 2 = domF y := by
        dsimp [domF]
        rw [mul_div_assoc, Finset.sum_div]
      rwa [h3] at h2
    have hcn_int : Integrable (fun y : Vec3 => connNorm3 g0 k0 (x + y) / ‖y‖ ^ 2) volume :=
      hdom_int.mono' hmeas_cn (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (div_nonneg (hfM_nn _) (sq_nonneg _))]
        exact hpw_le y)
    refine ⟨hcn_int, ?_⟩
    calc (∫ y : Vec3, connNorm3 g0 k0 (x + y) / ‖y‖ ^ 2)
        ≤ ∫ y : Vec3, domF y := integral_mono hcn_int hdom_int hpw_le
      _ = C_dom * ∑ idx : ι36, ∫ y : Vec3, |comp36 idx (x + y)| / ‖y‖ ^ 2 := by
          dsimp [domF]
          rw [integral_const_mul, integral_finsetSum _ fun idx _ => (hK_bd idx x).1]
      _ ≤ C_dom * ∑ idx : ι36, K_idx idx :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun idx _ => (hK_bd idx x).2) hCdom_nn
      _ ≤ K_riesz := by dsimp [K_riesz]; linarith
  -- Step 2: Uniform `L^∞(ℝ³)` bound on the parallel spinor basis `ψ A x r` via good-ray Grönwall
  let B1 : Set Vec3 := Metric.ball (0 : Vec3) 1
  let V1 : ℝ := (volume B1).toReal
  have hV1_pos : 0 < V1 := unitBall_volume_pos_and_ball_scale.1
  have hpow6_nn : ∀ u : ℝ, 0 ≤ u ^ 6 := fun u => by
    have : u ^ 6 = (u ^ 3) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  have hψ6_int : ∀ A r : Fin 8,
      Integrable (fun y : Vec3 => (ψ A y r - (Pi.single A (1 : ℝ) : Spinor8) r) ^ 6) volume := by
    intro A r
    have h := (hψ_L6 A r).integrable_norm_rpow (by norm_num : (6 : ℝ≥0∞) ≠ 0) (by norm_num)
    refine h.congr (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat]
    have habs2 : |ψ A y r - (Pi.single A (1 : ℝ) : Spinor8) r| ^ 2 =
        (ψ A y r - (Pi.single A (1 : ℝ) : Spinor8) r) ^ 2 := sq_abs _
    calc |ψ A y r - (Pi.single A (1 : ℝ) : Spinor8) r| ^ 6
        = (|ψ A y r - (Pi.single A (1 : ℝ) : Spinor8) r| ^ 2) ^ 3 := by ring
      _ = ((ψ A y r - (Pi.single A (1 : ℝ) : Spinor8) r) ^ 2) ^ 3 := by rw [habs2]
      _ = (ψ A y r - (Pi.single A (1 : ℝ) : Spinor8) r) ^ 6 := by ring
  let I6_tot : ℝ :=
    ∑ A : Fin 8, ∑ r : Fin 8, ∫ y : Vec3, (ψ A y r - (Pi.single A (1 : ℝ) : Spinor8) r) ^ 6
  have hI6_nn : 0 ≤ I6_tot :=
    Finset.sum_nonneg fun A _ => Finset.sum_nonneg fun r _ =>
      integral_nonneg fun y => hpow6_nn (ψ A y r - (Pi.single A (1 : ℝ) : Spinor8) r)
  let L_cut : ℝ := 2 * K_riesz / V1 + 1
  let M_ψ : ℝ := 1 + (2 * Real.exp L_cut / V1) * (16 * V1 + I6_tot)
  have hMψ_ge1 : 1 ≤ M_ψ := by
    have : 0 ≤ (2 * Real.exp L_cut / V1) * (16 * V1 + I6_tot) := by positivity
    dsimp [M_ψ]; linarith
  have hψ_unif : ∀ (A r0 : Fin 8) (x : Vec3), |ψ A x r0| ≤ M_ψ := by
    intro A r0 x
    have hray_x : (∫ z in B1, ∫ s in (0 : ℝ)..1, connNorm3 g0 k0 (x + s • z)) ≤ K_riesz :=
      ray_integral_le_of_riesz_potential hfM_cont hfM_nn hconn_riesz x
    let rayF : Vec3 → ℝ := fun z => ∫ s in (0 : ℝ)..1, connNorm3 g0 k0 (x + s • z)
    have hrayF_cont : Continuous rayF :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (z : Vec3) (s : ℝ) => connNorm3 g0 k0 (x + s • z))
        (hfM_cont.comp (continuous_const.add (continuous_snd.smul continuous_fst))) 0 1
    have hrayF_nn : ∀ z : Vec3, 0 ≤ rayF z := fun z =>
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => hfM_nn _
    have hrayF_int : IntegrableOn rayF B1 volume :=
      (hrayF_cont.locallyIntegrable.integrableOn_isCompact
        (isCompact_closedBall (0 : Vec3) 1)).mono_set Metric.ball_subset_closedBall
    let Gset : Set Vec3 := B1 ∩ {z : Vec3 | rayF z ≤ L_cut}
    let Bad : Set Vec3 := B1 \ Gset
    have hG_meas : MeasurableSet Gset :=
      measurableSet_ball.inter (isClosed_le hrayF_cont continuous_const).measurableSet
    have hBad_meas : MeasurableSet Bad := measurableSet_ball.diff hG_meas
    have hG_sub : Gset ⊆ B1 := Set.inter_subset_left
    have hBad_sub : Bad ⊆ B1 := Set.sdiff_subset
    have hBad_vol : (volume Bad).toReal ≤ V1 / 2 := by
      have hBad_gt : ∀ z ∈ Bad, L_cut ≤ rayF z := fun z hz =>
        le_of_lt (lt_of_not_ge fun hle => hz.2 ⟨hz.1, hle⟩)
      have hmul_le : L_cut * (volume Bad).toReal ≤ K_riesz := by
        calc L_cut * (volume Bad).toReal
            = ∫ _z in Bad, L_cut := by
              rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
          _ ≤ ∫ z in Bad, rayF z :=
              setIntegral_mono_on
                (integrableOn_const (hs := (lt_of_le_of_lt (measure_mono hBad_sub)
                  measure_ball_lt_top).ne))
                (hrayF_int.mono_set hBad_sub) hBad_meas hBad_gt
          _ ≤ ∫ z in B1, rayF z :=
              setIntegral_mono_set hrayF_int (Eventually.of_forall hrayF_nn)
                (Eventually.of_forall hBad_sub)
          _ ≤ K_riesz := hray_x
      have h2 : (2 * K_riesz / V1) * (volume Bad).toReal ≤ K_riesz :=
        le_trans (mul_le_mul_of_nonneg_right (by dsimp [L_cut]; linarith) ENNReal.toReal_nonneg)
          hmul_le
      have hdiv : (volume Bad).toReal ≤ K_riesz / (2 * K_riesz / V1) :=
        (le_div_iff₀ (show 0 < 2 * K_riesz / V1 by positivity)).mpr
          (by rw [mul_comm] at h2; exact h2)
      have hrhs : K_riesz / (2 * K_riesz / V1) = V1 / 2 := by
        field_simp [ne_of_gt hK_riesz_pos, ne_of_gt hV1_pos]
      rwa [hrhs] at hdiv
    have hG_vol : V1 / 2 ≤ (volume Gset).toReal := by
      have hunion : Gset ∪ Bad = B1 := Set.union_sdiff_cancel hG_sub
      have hvol_sum : (volume B1).toReal = (volume Gset).toReal + (volume Bad).toReal := by
        rw [← hunion, measure_union disjoint_sdiff_self_right hBad_meas, ENNReal.toReal_add
          (lt_of_le_of_lt (measure_mono hG_sub) measure_ball_lt_top).ne
          (lt_of_le_of_lt (measure_mono hBad_sub) measure_ball_lt_top).ne]
      dsimp [V1] at hBad_vol ⊢
      linarith
    have hcov_zero : ∀ y : Vec3, covNorm3 g0 k0 (ψ A) y = 0 := by
      intro y
      unfold covNorm3
      simp [hψ_cov A y]
    let sum_ψ : Vec3 → ℝ := fun z => ∑ r : Fin 8, |ψ A (x + z) r|
    have hsum_cont : Continuous sum_ψ :=
      continuous_finsetSum _ fun r _ =>
        ((hψ_cd A r).continuous.comp (continuous_const.add continuous_id)).abs
    have hsum_B1 : IntegrableOn sum_ψ B1 volume :=
      (hsum_cont.locallyIntegrable.integrableOn_isCompact
        (isCompact_closedBall (0 : Vec3) 1)).mono_set Metric.ball_subset_closedBall
    have hpw_G : ∀ z ∈ Gset, |ψ A x r0| ≤ Real.exp L_cut * sum_ψ z := by
      intro z hz
      have hz_norm : ‖z‖ ≤ 1 :=
        le_of_lt (by simpa [B1, Metric.mem_ball, dist_zero_right] using hz.1)
      have hgr := gronwall_variable_coeff_spinor8 hM_cont
        (fun r => (hψ_cd A r).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3))
        x z hz_norm zero_le_one r0
      simp only [one_smul, hcov_zero, intervalIntegral.integral_zero, add_zero] at hgr
      exact le_trans hgr (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hz.2)
        (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    have hint_G :
        (V1 / 2) * |ψ A x r0| ≤ Real.exp L_cut * ∫ z in B1, sum_ψ z := by
      calc (V1 / 2) * |ψ A x r0|
          ≤ (volume Gset).toReal * |ψ A x r0| :=
            mul_le_mul_of_nonneg_right hG_vol (abs_nonneg _)
        _ = ∫ _z in Gset, |ψ A x r0| := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def]
        _ ≤ ∫ z in Gset, Real.exp L_cut * sum_ψ z :=
            setIntegral_mono_on
              (integrableOn_const (hs := (lt_of_le_of_lt (measure_mono hG_sub)
                measure_ball_lt_top).ne))
              ((hsum_B1.mono_set hG_sub).const_mul _) hG_meas hpw_G
        _ = Real.exp L_cut * ∫ z in Gset, sum_ψ z := integral_const_mul _ _
        _ ≤ Real.exp L_cut * ∫ z in B1, sum_ψ z :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_set hsum_B1
                (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
                (Eventually.of_forall hG_sub))
              (le_of_lt (Real.exp_pos _))
    -- Elementary bound `|ψ A (x + z) r| ≤ 2 + (ψ A (x + z) r - e_A r) ^ 6`
    have hsum_int_le : (∫ z in B1, sum_ψ z) ≤ 16 * V1 + I6_tot := by
      have hr_int : ∀ r : Fin 8, IntegrableOn (fun z : Vec3 => |ψ A (x + z) r|) B1 volume :=
        fun r => (((hψ_cd A r).continuous.comp
          (continuous_const.add continuous_id)).abs.locallyIntegrable.integrableOn_isCompact
            (isCompact_closedBall (0 : Vec3) 1)).mono_set Metric.ball_subset_closedBall
      have hsplit_r : (∫ z in B1, sum_ψ z) = ∑ r : Fin 8, ∫ z in B1, |ψ A (x + z) r| :=
        integral_finsetSum _ fun r _ => hr_int r
      rw [hsplit_r]
      have hr_le : ∀ r : Fin 8,
          (∫ z in B1, |ψ A (x + z) r|) ≤
            2 * V1 + ∫ y : Vec3, (ψ A y r - (Pi.single A (1 : ℝ) : Spinor8) r) ^ 6 := by
        intro r
        let w : Vec3 → ℝ := fun y => ψ A y r - (Pi.single A (1 : ℝ) : Spinor8) r
        have hw6_shift : Integrable (fun z : Vec3 => (w (x + z)) ^ 6) volume :=
          (hψ6_int A r).comp_add_left x
        have hpw_r : ∀ z : Vec3, |ψ A (x + z) r| ≤ 2 + (w (x + z)) ^ 6 := by
          intro z
          have he_le : |(Pi.single A (1 : ℝ) : Spinor8) r| ≤ 1 := by
            by_cases hAr : r = A <;> simp [hAr]
          have htri : |ψ A (x + z) r| ≤ |(Pi.single A (1 : ℝ) : Spinor8) r| + |w (x + z)| := by
            have h1 : ψ A (x + z) r = (Pi.single A (1 : ℝ) : Spinor8) r + w (x + z) := by
              dsimp [w]; ring
            rw [h1]; exact abs_add_le _ _
          have hu6 : |w (x + z)| ≤ 1 + (w (x + z)) ^ 6 := by
            have hw6_eq : |w (x + z)| ^ 6 = (w (x + z)) ^ 6 := by
              have h2 : |w (x + z)| ^ 2 = (w (x + z)) ^ 2 := sq_abs _
              calc |w (x + z)| ^ 6 = (|w (x + z)| ^ 2) ^ 3 := by ring
                _ = ((w (x + z)) ^ 2) ^ 3 := by rw [h2]
                _ = (w (x + z)) ^ 6 := by ring
            have hw6_nn : 0 ≤ (w (x + z)) ^ 6 := hpow6_nn _
            rcases le_total (|w (x + z)|) 1 with hle1 | hge1
            · linarith
            · have hp : |w (x + z)| ^ 1 ≤ |w (x + z)| ^ 6 :=
                pow_le_pow_right₀ hge1 (by decide)
              rw [pow_one, hw6_eq] at hp
              linarith
          linarith
        have hdom_B1 : IntegrableOn (fun z : Vec3 => 2 + (w (x + z)) ^ 6) B1 volume :=
          (integrableOn_const (hs := measure_ball_lt_top.ne)).add hw6_shift.integrableOn
        calc (∫ z in B1, |ψ A (x + z) r|)
            ≤ ∫ z in B1, (2 + (w (x + z)) ^ 6) :=
              setIntegral_mono_on (hr_int r) hdom_B1 measurableSet_ball fun z _ => hpw_r z
          _ = (∫ _z in B1, (2 : ℝ)) + ∫ z in B1, (w (x + z)) ^ 6 :=
              integral_add (integrableOn_const (hs := measure_ball_lt_top.ne))
                hw6_shift.integrableOn
          _ ≤ 2 * V1 + ∫ z : Vec3, (w (x + z)) ^ 6 := by
              have hconst2 : (∫ _z in B1, (2 : ℝ)) = 2 * V1 := by
                rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
              rw [hconst2]
              refine add_le_add_right ?_ _
              exact setIntegral_le_integral hw6_shift
                (Eventually.of_forall fun z => hpow6_nn (w (x + z)))
          _ = 2 * V1 + ∫ y : Vec3, (w y) ^ 6 := by
              rw [integral_add_left_eq_self (fun y => (w y) ^ 6) x]
      have hsum_le1 :
          (∑ r : Fin 8, ∫ z in B1, |ψ A (x + z) r|) ≤
            16 * V1 + ∑ r : Fin 8, ∫ y : Vec3, (ψ A y r - (Pi.single A (1 : ℝ) : Spinor8) r) ^ 6 := by
        calc (∑ r : Fin 8, ∫ z in B1, |ψ A (x + z) r|)
            ≤ ∑ r : Fin 8,
                (2 * V1 + ∫ y : Vec3, (ψ A y r - (Pi.single A (1 : ℝ) : Spinor8) r) ^ 6) :=
              Finset.sum_le_sum fun r _ => hr_le r
          _ = 16 * V1 +
              ∑ r : Fin 8, ∫ y : Vec3, (ψ A y r - (Pi.single A (1 : ℝ) : Spinor8) r) ^ 6 := by
              rw [Finset.sum_add_distrib]
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      have hA_le_tot :
          (∑ r : Fin 8, ∫ y : Vec3, (ψ A y r - (Pi.single A (1 : ℝ) : Spinor8) r) ^ 6) ≤ I6_tot :=
        Finset.single_le_sum
          (f := fun B : Fin 8 => ∑ r : Fin 8,
            ∫ y : Vec3, (ψ B y r - (Pi.single B (1 : ℝ) : Spinor8) r) ^ 6)
          (fun B _ => Finset.sum_nonneg fun r _ =>
            integral_nonneg fun y => hpow6_nn (ψ B y r - (Pi.single B (1 : ℝ) : Spinor8) r))
          (Finset.mem_univ A)
      linarith
    have hmul_bd : (V1 / 2) * |ψ A x r0| ≤ Real.exp L_cut * (16 * V1 + I6_tot) :=
      le_trans hint_G (mul_le_mul_of_nonneg_left hsum_int_le (le_of_lt (Real.exp_pos _)))
    have hdiv_bd : |ψ A x r0| ≤ (2 * Real.exp L_cut / V1) * (16 * V1 + I6_tot) := by
      have h1 : |ψ A x r0| * (V1 / 2) ≤ (Real.exp L_cut * (16 * V1 + I6_tot)) := by linarith
      have h2 := (le_div_iff₀ (half_pos hV1_pos)).mpr h1
      have h3 : (Real.exp L_cut * (16 * V1 + I6_tot)) / (V1 / 2) =
          (2 * Real.exp L_cut / V1) * (16 * V1 + I6_tot) := by
        field_simp [ne_of_gt hV1_pos]
      rwa [h3] at h2
    dsimp [M_ψ]; linarith
  -- Step 3: Deduce uniform bound `‖fderiv ℝ Φ x v‖ ≤ M_Φ * ‖v‖` and invoke `hunif_crit`
  have hΛ_bound : ∀ (x : Vec3) (μ ν : Fin 4), |lorentzFrame ψ x μ ν| ≤ 24 * M_ψ ^ 2 := by
    intro x μ ν
    let L : Fin 4 → Fin 4 → ℝ := fun α β => lorentzFrame ψ x α β
    have h00_le : L 0 0 ≤ 8 * M_ψ ^ 2 := by
      dsimp [L]
      rw [(hΛ00 x).1]
      have hsum_le :
          (∑ A : Fin 8, ∑ r : Fin 8, (ψ A x r) ^ 2) ≤ ∑ _A : Fin 8, ∑ _r : Fin 8, M_ψ ^ 2 := by
        refine Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun r _ => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hψ_unif A r x) 2
      have hcard : (∑ _A : Fin 8, ∑ _r : Fin 8, M_ψ ^ 2) = 64 * M_ψ ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        ring
      linarith
    have hrow0 := congrFun (congrFun ((lorentzFrame_ortho_and_transport hg_smooth hk_smooth hpos
      hh_c0 hdh_L2 hdh_L3 hk_L2 hk_L3 hψ_cd hψ_L6 hψ_cov).2.2.1 x) 0) 0
    simp only [minkowskiMetric4, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte] at hrow0
    change (L 0 0 * -1 + L 0 1 * 0 + L 0 2 * 0 + L 0 3 * 0) * L 0 0 +
        (L 0 0 * 0 + L 0 1 * 1 + L 0 2 * 0 + L 0 3 * 0) * L 0 1 +
        (L 0 0 * 0 + L 0 1 * 0 + L 0 2 * 1 + L 0 3 * 0) * L 0 2 +
        (L 0 0 * 0 + L 0 1 * 0 + L 0 2 * 0 + L 0 3 * 1) * L 0 3 = -1 at hrow0
    have hsum_row0 : ∑ β : Fin 4, (L 0 β) ^ 2 ≤ 2 * (L 0 0) ^ 2 := by
      rw [Fin.sum_univ_four]
      nlinarith
    have h0ν_sq : (L 0 ν) ^ 2 ≤ 2 * (L 0 0) ^ 2 :=
      le_trans
        (Finset.single_le_sum (f := fun β : Fin 4 => (L 0 β) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ ν))
        hsum_row0
    have hcolν := congrFun (congrFun (hΛ_ortho1 x) ν) ν
    simp only [minkowskiMetric4, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte] at hcolν
    change (L 0 ν * -1 + L 1 ν * 0 + L 2 ν * 0 + L 3 ν * 0) * L 0 ν +
        (L 0 ν * 0 + L 1 ν * 1 + L 2 ν * 0 + L 3 ν * 0) * L 1 ν +
        (L 0 ν * 0 + L 1 ν * 0 + L 2 ν * 1 + L 3 ν * 0) * L 2 ν +
        (L 0 ν * 0 + L 1 ν * 0 + L 2 ν * 0 + L 3 ν * 1) * L 3 ν =
      (if ν = 0 then (-1 : ℝ) else 1) at hcolν
    have hrhs_le1 : (if ν = 0 then (-1 : ℝ) else 1) ≤ 1 := by split_ifs <;> norm_num
    have h100 : 1 ≤ L 0 0 := (hΛ00 x).2
    have hsum_colν : ∑ α : Fin 4, (L α ν) ^ 2 ≤ (3 * L 0 0) ^ 2 := by
      rw [Fin.sum_univ_four]
      nlinarith
    have hμν_sq : (L μ ν) ^ 2 ≤ (3 * L 0 0) ^ 2 :=
      le_trans
        (Finset.single_le_sum (f := fun α : Fin 4 => (L α ν) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ μ))
        hsum_colν
    have habs_le : |L μ ν| ≤ 3 * L 0 0 := by
      have h3_nn : 0 ≤ 3 * L 0 0 := by linarith
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq h3_nn]
      exact Real.sqrt_le_sqrt hμν_sq
    dsimp [L] at habs_le h00_le
    linarith
  let M_Φ : ℝ := 600 * B * M_ψ ^ 2
  have hMΦ_ge1 : 1 ≤ M_Φ := by
    have : 1 ≤ M_ψ ^ 2 := one_le_pow₀ hMψ_ge1
    dsimp [M_Φ]; nlinarith [hB1]
  have hdΦ_bound : ∀ x v : Vec3, ‖fderiv ℝ Φ x v‖ ≤ M_Φ * ‖v‖ := by
    intro x v
    have hV_bd : ∀ (a i : Fin 3), |coframeV g0 ψ x a.succ i| ≤ 72 * B * M_ψ ^ 2 := by
      intro a i
      unfold coframeV
      calc |∑ b : Fin 3, choleskyF g0 x i b * lorentzFrame ψ x a.succ b.succ|
          ≤ ∑ b : Fin 3, |choleskyF g0 x i b * lorentzFrame ψ x a.succ b.succ| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _b : Fin 3, B * (24 * M_ψ ^ 2) := by
            refine Finset.sum_le_sum fun b _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hB_all x i b).1 (hΛ_bound x a.succ b.succ)
              (abs_nonneg _) (by positivity)
        _ = 72 * B * M_ψ ^ 2 := by simp; ring
    have hcoord_le : ∀ j : Fin 3, |v j| ≤ ‖v‖ := fun j => by
      rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      have hs := Finset.single_le_sum (f := fun k : Fin 3 => ‖v k‖ ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ j)
      simpa [Real.norm_eq_abs, sq_abs] using hs
    have hfderiv_a : ∀ a : Fin 3, |(fderiv ℝ Φ x v) a| ≤ (216 * B * M_ψ ^ 2) * ‖v‖ := by
      intro a
      let pr_a : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj a
      have hcomp : (fun z : Vec3 => (Φ z) a) = poincareCoord4 g0 ψ a.succ := by
        ext z; rw [congrFun hΦ_coe z]; fin_cases a <;> rfl
      have hdiff_Φ : DifferentiableAt ℝ Φ x :=
        (hΦ_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiable one_ne_zero x
      have h1 : fderiv ℝ (fun z => (Φ z) a) x = pr_a.comp (fderiv ℝ Φ x) := by
        change fderiv ℝ (pr_a ∘ Φ) x = _
        exact (pr_a.hasFDerivAt.comp x hdiff_Φ.hasFDerivAt).fderiv
      have h2 := congrArg (fun L : Vec3 →L[ℝ] ℝ => L v) h1
      simp only [ContinuousLinearMap.comp_apply, pr_a, EuclideanSpace.coe_proj] at h2
      have hv_exp : v = ∑ i : Fin 3, v i • basisVec3 i := by
        ext k; fin_cases k <;> simp [basisVec3, Fin.sum_univ_three, EuclideanSpace.single]
      have h3 : (fderiv ℝ Φ x v) a = ∑ i : Fin 3, v i * coframeV g0 ψ x a.succ i := by
        rw [← h2, hcomp]
        conv_lhs => rw [hv_exp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, ← hpderiv_X a.succ i x]; rfl
      rw [h3]
      calc |∑ i : Fin 3, v i * coframeV g0 ψ x a.succ i|
          ≤ ∑ i : Fin 3, |v i * coframeV g0 ψ x a.succ i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin 3, ‖v‖ * (72 * B * M_ψ ^ 2) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hcoord_le i) (hV_bd a i) (abs_nonneg _) (norm_nonneg v)
        _ = (216 * B * M_ψ ^ 2) * ‖v‖ := by simp; ring
    have hnn_rhs : 0 ≤ M_Φ * ‖v‖ := mul_nonneg (by positivity) (norm_nonneg v)
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hnn_rhs]
    refine Real.sqrt_le_sqrt ?_
    simp only [Real.norm_eq_abs, Fin.sum_univ_three]
    have ha0 : |(fderiv ℝ Φ x v) 0| ^ 2 ≤ ((216 * B * M_ψ ^ 2) * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hfderiv_a 0) 2
    have ha1 : |(fderiv ℝ Φ x v) 1| ^ 2 ≤ ((216 * B * M_ψ ^ 2) * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hfderiv_a 1) 2
    have ha2 : |(fderiv ℝ Φ x v) 2| ^ 2 ≤ ((216 * B * M_ψ ^ 2) * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hfderiv_a 2) 2
    have hBM_nn : 0 ≤ B * M_ψ ^ 2 * ‖v‖ := by positivity
    dsimp [M_Φ]
    nlinarith [sq_nonneg (B * M_ψ ^ 2 * ‖v‖)]
  obtain ⟨θ, hθ_nn, hθ_lt1, hf_grad_θ⟩ := hunif_crit M_Φ hMΦ_ge1 hdΦ_bound
  have hcauchy := isCauchyHypersurface4_minkowskiGraph Φ f θ hθ_nn hθ_lt1
    (hf_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)) hf_grad_θ
  have hgh := isGloballyHyperbolicVacuumDevelopment4_minkowskiGraph g0 k0 Φ f θ nM
    hθ_nn hθ_lt1 hf_cd hf_grad_θ hind
  exact ⟨Φ, f, θ, nM, hθ_nn, hθ_lt1, hΦ_cd, hΦ_symm_cd, hf_cd, hf_grad_θ, hind,
    hcauchy, isGeodesicallyComplete4_minkowskiMetric4, hgh⟩

end TruthMines.LukMoschidisProblem22

end
