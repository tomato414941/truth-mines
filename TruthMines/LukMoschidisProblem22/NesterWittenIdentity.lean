module

public import TruthMines.LukMoschidisProblem22.CliffordNester
public import TruthMines.LukMoschidisProblem22.CholeskyFrame

/-!
# Spacetime Sen–Witten connection, formal self-adjointness, and exact Nester–Witten identity

Pure Lean 4 formalization (`0 sorry`, `0 native_decide`) of the realified `8`-component spacetime
Sen–Witten connection `senWittenCov3`, hypersurface Dirac operator `senWittenDirac3`, and Nester
`1`-form vector field `nesterVec3` on `(ℝ³, g₀, k₀)` without maximal-slicing assumptions
(`tr_{g₀} k₀ ≠ 0`):

1. **Real Clifford & Lorentz Lie-algebra identities** lifted from `CliffordNester.lean`.
2. **Sen–Witten connection matrices `senWittenConnMat3`** (`M_j = A_j + B_j` with
   `A_j = -(1/4) ∑_{c,d} ω_{jcd} e_{[c} e_{d]}` and `B_j = +(1/2) ∑_c k_{jc} (e_c e₀)`):
   `A_jᵀ = -A_j`, `B_jᵀ = B_j`, `M_jᵀ e₀ + e₀ M_j = 0`, commutator transport of `e₀` and `e_b`,
   `C²` smoothness, and `L² ∩ L³` integrability under `g₀ - I₃ ∈ C⁰₀`, `∂g₀, k₀ ∈ L² ∩ L³`.
3. **Formal self-adjointness of `senWittenDirac3`** on `L²(ℝ³, volForm3 dx; ℝ⁸)` even when
   `tr_{g₀} k₀ ≠ 0` (`senWittenDirac3_pointwise_ibp`, `senWittenDirac3_integral_selfAdjoint`).
4. **Exact pointwise and cutoff-integrated spacetime Nester–Witten divergence identity**
   (`nester_witten_pointwise_identity`, `nester_witten_vacuum_cutoff_integral`,
   `nester_witten_vacuum_compactSupport_integral`).
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Matrix Set
open scoped ContDiff ENNReal Real Topology

namespace TruthMines.LukMoschidisProblem22

open TruthMines.VacuumTrappedSurfaces

/-! ### 1. Lifted real `8 × 8` Clifford and Lorentz generator identities -/

/-- Integer boost generator `e_c e₀` over `ℤ`. -/
def cliffBoostZ (c : Fin 3) : Matrix (Fin 8) (Fin 8) ℤ :=
  cliffEaZ c * cliffE0Z

/-- Real boost generator `e_c e₀` on `ℝ⁸`. -/
def cliffBoost (c : Fin 3) : Matrix (Fin 8) (Fin 8) ℝ :=
  cliffEa c * cliffE0

lemma cliffBiv2Z_transpose :
    ∀ a b : Fin 3, (cliffBiv2Z a b)ᵀ = -cliffBiv2Z a b := by decide

lemma cliffBiv2Z_comm_cliffE0Z :
    ∀ a b : Fin 3, cliffBiv2Z a b * cliffE0Z - cliffE0Z * cliffBiv2Z a b = 0 := by decide

lemma cliffBiv2Z_comm_cliffEaZ :
    ∀ c d b : Fin 3,
      cliffBiv2Z c d * cliffEaZ b - cliffEaZ b * cliffBiv2Z c d =
        (4 * (if c = b then (1 : ℤ) else 0)) • cliffEaZ d -
        (4 * (if d = b then (1 : ℤ) else 0)) • cliffEaZ c := by decide

lemma cliffBiv2Z_comm_cliffBiv2Z :
    ∀ a c c' b : Fin 3,
      cliffBiv2Z a c * cliffBiv2Z c' b - cliffBiv2Z c' b * cliffBiv2Z a c =
        (4 * (if a = c' then (1 : ℤ) else 0)) • cliffBiv2Z c b -
        (4 * (if c = c' then (1 : ℤ) else 0)) • cliffBiv2Z a b -
        (4 * (if a = b then (1 : ℤ) else 0)) • cliffBiv2Z c c' +
        (4 * (if c = b then (1 : ℤ) else 0)) • cliffBiv2Z a c' := by decide

lemma cliffBoostZ_transpose :
    ∀ c : Fin 3, (cliffBoostZ c)ᵀ = cliffBoostZ c := by decide

lemma cliffBoostZ_anticomm_cliffE0Z :
    ∀ c : Fin 3, cliffBoostZ c * cliffE0Z + cliffE0Z * cliffBoostZ c = 0 := by decide

lemma cliffBoostZ_comm_cliffE0Z :
    ∀ c : Fin 3, cliffBoostZ c * cliffE0Z - cliffE0Z * cliffBoostZ c =
      (2 : ℤ) • cliffEaZ c := by decide

lemma cliffBoostZ_comm_cliffEaZ :
    ∀ c b : Fin 3, cliffBoostZ c * cliffEaZ b - cliffEaZ b * cliffBoostZ c =
      (2 * (if c = b then (1 : ℤ) else 0)) • cliffE0Z := by decide

lemma cliffEaZ_anticomm_cliffBoostZ_symm :
    ∀ a c : Fin 3,
      (cliffEaZ a * cliffBoostZ c + cliffBoostZ c * cliffEaZ a) +
      (cliffEaZ c * cliffBoostZ a + cliffBoostZ a * cliffEaZ c) = 0 := by decide

lemma cliffBiv2Z_comm_cliffBoostZ :
    ∀ c d a : Fin 3,
      cliffBiv2Z c d * cliffBoostZ a - cliffBoostZ a * cliffBiv2Z c d =
        (4 * (if c = a then (1 : ℤ) else 0)) • cliffBoostZ d -
        (4 * (if d = a then (1 : ℤ) else 0)) • cliffBoostZ c := by decide

lemma cliffBoostZ_comm_cliffBoostZ :
    ∀ c d : Fin 3,
      cliffBoostZ c * cliffBoostZ d - cliffBoostZ d * cliffBoostZ c =
        -cliffBiv2Z c d := by decide

lemma cliffBoostZ_anticomm_cliffBiv2Z_symm :
    ∀ a c b : Fin 3,
      (cliffBoostZ c * cliffBiv2Z a b + cliffBiv2Z a b * cliffBoostZ c) +
      (cliffBoostZ a * cliffBiv2Z c b + cliffBiv2Z c b * cliffBoostZ a) = 0 := by decide

private lemma mapMatrix_int_smul (z : ℤ) (M : Matrix (Fin 8) (Fin 8) ℤ) :
    (Int.castRingHom ℝ).mapMatrix (z • M) = (z : ℝ) • (Int.castRingHom ℝ).mapMatrix M := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    map_mul, eq_intCast]

private lemma mapMatrix_int_transpose (M : Matrix (Fin 8) (Fin 8) ℤ) :
    (Int.castRingHom ℝ).mapMatrix Mᵀ = ((Int.castRingHom ℝ).mapMatrix M)ᵀ := by
  ext i j
  simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.transpose_apply]

lemma cliffBoost_eq_map (c : Fin 3) :
    cliffBoost c = (Int.castRingHom ℝ).mapMatrix (cliffBoostZ c) := by
  rw [cliffBoost, cliffBoostZ, map_mul, ← cliffEa, ← cliffE0]

lemma cliffBiv_eq_half_map (a b : Fin 3) :
    cliffBiv a b = (1 / 2 : ℝ) • (Int.castRingHom ℝ).mapMatrix (cliffBiv2Z a b) := by
  unfold cliffBiv cliffBiv2Z
  rw [map_sub, map_mul, map_mul, ← cliffEa, ← cliffEa]

lemma cliffE0_transpose : cliffE0ᵀ = cliffE0 := by
  have h := congrArg ((Int.castRingHom ℝ).mapMatrix) cliffE0Z_transpose
  rw [mapMatrix_int_transpose, ← cliffE0] at h
  exact h

lemma cliffE0_sq : cliffE0 * cliffE0 = 1 := by
  have h := congrArg ((Int.castRingHom ℝ).mapMatrix) cliffE0Z_sq
  rw [map_mul, map_one, ← cliffE0] at h
  exact h

lemma cliffEa_transpose (a : Fin 3) : (cliffEa a)ᵀ = -cliffEa a := by
  have h := congrArg ((Int.castRingHom ℝ).mapMatrix) (cliffEaZ_transpose a)
  rw [mapMatrix_int_transpose, map_neg, ← cliffEa] at h
  exact h

lemma cliffE0_anticomm (a : Fin 3) : cliffE0 * cliffEa a + cliffEa a * cliffE0 = 0 := by
  have h := congrArg ((Int.castRingHom ℝ).mapMatrix) (cliffE0Z_anticomm a)
  rw [map_add, map_mul, map_mul, map_zero, ← cliffE0, ← cliffEa] at h
  exact h

lemma cliffEa_anticomm (a b : Fin 3) :
    cliffEa a * cliffEa b + cliffEa b * cliffEa a =
      (if a = b then (-2 : ℝ) else 0) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
  have h := congrArg ((Int.castRingHom ℝ).mapMatrix) (cliffEaZ_anticomm a b)
  rw [map_add, map_mul, map_mul, mapMatrix_int_smul, map_one, ← cliffEa, ← cliffEa] at h
  rw [h]
  congr 1
  by_cases hab : a = b <;> simp [hab]

lemma cliffEa_mul_eq_sym_add_biv (a b : Fin 3) :
    cliffEa a * cliffEa b =
      (if a = b then (-1 : ℝ) else 0) • (1 : Matrix (Fin 8) (Fin 8) ℝ) + cliffBiv a b := by
  have hanti := cliffEa_anticomm a b
  unfold cliffBiv
  ext i j
  have hij := congrFun (congrFun hanti i) j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
  by_cases hab : a = b <;> simp only [hab, ↓reduceIte] at hij ⊢ <;> linarith

lemma cliffBiv_transpose (a b : Fin 3) : (cliffBiv a b)ᵀ = -cliffBiv a b := by
  rw [cliffBiv_eq_half_map, Matrix.transpose_smul]
  have h := congrArg ((Int.castRingHom ℝ).mapMatrix) (cliffBiv2Z_transpose a b)
  rw [mapMatrix_int_transpose, map_neg] at h
  rw [h, smul_neg]

lemma cliffBiv_comm_cliffE0 (a b : Fin 3) :
    cliffBiv a b * cliffE0 = cliffE0 * cliffBiv a b := by
  have h := congrArg ((Int.castRingHom ℝ).mapMatrix) (cliffBiv2Z_comm_cliffE0Z a b)
  rw [map_sub, map_mul, map_mul, map_zero, ← cliffE0] at h
  rw [cliffBiv_eq_half_map, Matrix.smul_mul, Matrix.mul_smul, sub_eq_zero.mp h]

lemma cliffBiv_comm_cliffEa (c d b : Fin 3) :
    cliffBiv c d * cliffEa b - cliffEa b * cliffBiv c d =
      (2 * (if c = b then (1 : ℝ) else 0)) • cliffEa d -
      (2 * (if d = b then (1 : ℝ) else 0)) • cliffEa c := by
  have h := congrArg ((Int.castRingHom ℝ).mapMatrix) (cliffBiv2Z_comm_cliffEaZ c d b)
  rw [map_sub, map_mul, map_mul, map_sub, mapMatrix_int_smul, mapMatrix_int_smul,
    ← cliffEa, ← cliffEa, ← cliffEa] at h
  rw [cliffBiv_eq_half_map, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, h,
    smul_sub, smul_smul, smul_smul]
  congr 1 <;> [by_cases hcb : c = b; by_cases hdb : d = b]
  · simp [hcb]; norm_num
  · simp [hcb]
  · simp [hdb]; norm_num
  · simp [hdb]

lemma cliffBiv_comm_cliffBiv (a c c' b : Fin 3) :
    cliffBiv a c * cliffBiv c' b - cliffBiv c' b * cliffBiv a c =
      (2 * (if a = c' then (1 : ℝ) else 0)) • cliffBiv c b -
      (2 * (if c = c' then (1 : ℝ) else 0)) • cliffBiv a b -
      (2 * (if a = b then (1 : ℝ) else 0)) • cliffBiv c c' +
      (2 * (if c = b then (1 : ℝ) else 0)) • cliffBiv a c' := by
  have h := congrArg ((Int.castRingHom ℝ).mapMatrix) (cliffBiv2Z_comm_cliffBiv2Z a c c' b)
  rw [map_sub, map_mul, map_mul, map_add, map_sub, map_sub,
    mapMatrix_int_smul, mapMatrix_int_smul, mapMatrix_int_smul, mapMatrix_int_smul] at h
  simp_rw [cliffBiv_eq_half_map]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← smul_sub, h, smul_add, smul_sub, smul_sub,
    smul_smul, smul_smul, smul_smul, smul_smul,
    smul_smul, smul_smul, smul_smul, smul_smul]
  have hc : ∀ P : Prop, [Decidable P] →
      ((1 / 2 : ℝ) * (1 / 2)) * (((4 * if P then (1 : ℤ) else 0) : ℤ) : ℝ) =
      (2 * if P then (1 : ℝ) else 0) * (1 / 2) := by
    intro P _
    by_cases hP : P
    · simp [hP]; norm_num
    · simp [hP]
  rw [hc (a = c'), hc (c = c'), hc (a = b), hc (c = b)]

lemma cliffBoost_transpose (c : Fin 3) : (cliffBoost c)ᵀ = cliffBoost c := by
  have h := congrArg ((Int.castRingHom ℝ).mapMatrix) (cliffBoostZ_transpose c)
  rw [mapMatrix_int_transpose, ← cliffBoost_eq_map] at h
  exact h

lemma cliffBoost_anticomm_cliffE0 (c : Fin 3) :
    cliffBoost c * cliffE0 + cliffE0 * cliffBoost c = 0 := by
  have h := congrArg ((Int.castRingHom ℝ).mapMatrix) (cliffBoostZ_anticomm_cliffE0Z c)
  rw [map_add, map_mul, map_mul, map_zero, ← cliffBoost_eq_map, ← cliffE0] at h
  exact h

lemma cliffBoost_comm_cliffE0 (c : Fin 3) :
    cliffBoost c * cliffE0 - cliffE0 * cliffBoost c = (2 : ℝ) • cliffEa c := by
  have h := congrArg ((Int.castRingHom ℝ).mapMatrix) (cliffBoostZ_comm_cliffE0Z c)
  rw [map_sub, map_mul, map_mul, mapMatrix_int_smul, ← cliffBoost_eq_map, ← cliffE0, ← cliffEa] at h
  simpa using h

lemma cliffBoost_comm_cliffEa (c b : Fin 3) :
    cliffBoost c * cliffEa b - cliffEa b * cliffBoost c =
      (2 * (if c = b then (1 : ℝ) else 0)) • cliffE0 := by
  have h := congrArg ((Int.castRingHom ℝ).mapMatrix) (cliffBoostZ_comm_cliffEaZ c b)
  rw [map_sub, map_mul, map_mul, mapMatrix_int_smul, ← cliffBoost_eq_map, ← cliffEa, ← cliffE0] at h
  rw [h]
  by_cases hcb : c = b <;> simp [hcb]

lemma cliffEa_anticomm_cliffBoost_symm (a c : Fin 3) :
    (cliffEa a * cliffBoost c + cliffBoost c * cliffEa a) +
    (cliffEa c * cliffBoost a + cliffBoost a * cliffEa c) = 0 := by
  have h := congrArg ((Int.castRingHom ℝ).mapMatrix) (cliffEaZ_anticomm_cliffBoostZ_symm a c)
  rw [map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_zero,
    ← cliffBoost_eq_map, ← cliffBoost_eq_map, ← cliffEa, ← cliffEa] at h
  exact h

lemma cliffBiv_comm_cliffBoost (c d a : Fin 3) :
    cliffBiv c d * cliffBoost a - cliffBoost a * cliffBiv c d =
      (2 * (if c = a then (1 : ℝ) else 0)) • cliffBoost d -
      (2 * (if d = a then (1 : ℝ) else 0)) • cliffBoost c := by
  have h := congrArg ((Int.castRingHom ℝ).mapMatrix) (cliffBiv2Z_comm_cliffBoostZ c d a)
  rw [map_sub, map_mul, map_mul, map_sub, mapMatrix_int_smul, mapMatrix_int_smul,
    ← cliffBoost_eq_map, ← cliffBoost_eq_map, ← cliffBoost_eq_map] at h
  rw [cliffBiv_eq_half_map, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, h,
    smul_sub, smul_smul, smul_smul]
  congr 1 <;> [by_cases hca : c = a; by_cases hda : d = a]
  · simp [hca]; norm_num
  · simp [hca]
  · simp [hda]; norm_num
  · simp [hda]

lemma cliffBoost_comm_cliffBoost (c d : Fin 3) :
    cliffBoost c * cliffBoost d - cliffBoost d * cliffBoost c =
      -(2 : ℝ) • cliffBiv c d := by
  have h := congrArg ((Int.castRingHom ℝ).mapMatrix) (cliffBoostZ_comm_cliffBoostZ c d)
  rw [map_sub, map_mul, map_mul, map_neg, ← cliffBoost_eq_map, ← cliffBoost_eq_map] at h
  rw [h, cliffBiv_eq_half_map, smul_smul]
  norm_num

lemma cliffBoost_anticomm_cliffBiv_symm (a c b : Fin 3) :
    (cliffBoost c * cliffBiv a b + cliffBiv a b * cliffBoost c) +
    (cliffBoost a * cliffBiv c b + cliffBiv c b * cliffBoost a) = 0 := by
  have h := congrArg ((Int.castRingHom ℝ).mapMatrix) (cliffBoostZ_anticomm_cliffBiv2Z_symm a c b)
  rw [map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_zero,
    ← cliffBoost_eq_map, ← cliffBoost_eq_map] at h
  simp_rw [cliffBiv_eq_half_map, Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
  rw [h, smul_zero]

lemma dotProduct_transpose_mulVec_self {n : Type*} [Fintype n]
    (M : Matrix n n ℝ) (v : n → ℝ) :
    dotProduct v (Mᵀ.mulVec v) = dotProduct v (M.mulVec v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
  calc (∑ i : n, v i * ∑ j : n, M j i * v j)
      = ∑ i : n, ∑ j : n, v i * (M j i * v j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    _ = ∑ j : n, ∑ i : n, v j * (M j i * v i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ j : n, v j * ∑ i : n, M j i * v i := by
        refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm

lemma dotProduct_mulVec_left {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (u : n → ℝ) (v : m → ℝ) :
    dotProduct (A.mulVec u) v = dotProduct u (Aᵀ.mulVec v) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

lemma dotProduct_mulVec_eq_half_symm {n : Type*} [Fintype n]
    (M : Matrix n n ℝ) (v : n → ℝ) :
    dotProduct v (M.mulVec v) = (1 / 2 : ℝ) * dotProduct v ((M + Mᵀ).mulVec v) := by
  rw [Matrix.add_mulVec, dotProduct_add, dotProduct_transpose_mulVec_self]
  ring

lemma nester_spatial_quad (a b c d : Fin 3) (v : Fin 8 → ℝ) :
    dotProduct v ((cliffBiv a b * cliffBiv c d).mulVec v) =
      -((if a = c ∧ b = d then (1 : ℝ) else 0) -
        (if a = d ∧ b = c then (1 : ℝ) else 0)) * dotProduct v v := by
  rw [dotProduct_mulVec_eq_half_symm]
  have h := congrArg ((Int.castRingHom ℝ).mapMatrix) (nester_spatial_symm_Z a b c d)
  rw [map_add, map_mul, mapMatrix_int_transpose, map_mul, mapMatrix_int_smul, map_one] at h
  have hsym : cliffBiv a b * cliffBiv c d + (cliffBiv a b * cliffBiv c d)ᵀ =
      (-2 * ((if a = c ∧ b = d then (1 : ℝ) else 0) -
             (if a = d ∧ b = c then (1 : ℝ) else 0))) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
    simp_rw [cliffBiv_eq_half_map]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.transpose_smul, ← smul_add, h, smul_smul]
    congr 1
    split_ifs <;> norm_num
  rw [hsym, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  ring

lemma nester_momentum_quad (a b c : Fin 3) (v : Fin 8 → ℝ) :
    dotProduct v ((cliffBiv a b * cliffBoost c).mulVec v) =
      (if a = c then (1 : ℝ) else 0) * dotProduct v ((cliffBoost b).mulVec v) -
      (if b = c then (1 : ℝ) else 0) * dotProduct v ((cliffBoost a).mulVec v) := by
  rw [dotProduct_mulVec_eq_half_symm]
  have h := congrArg ((Int.castRingHom ℝ).mapMatrix) (nester_momentum_symm_Z a b c)
  have hZ_tr : ((cliffBiv2Z a b * (cliffEaZ c * cliffE0Z))ᵀ) =
      (cliffBoostZ c)ᵀ * (cliffBiv2Z a b)ᵀ := by
    rw [← cliffBoostZ, Matrix.transpose_mul]
  change (Int.castRingHom ℝ).mapMatrix
      (cliffBiv2Z a b * cliffBoostZ c + (cliffBiv2Z a b * (cliffEaZ c * cliffE0Z))ᵀ) =
    (Int.castRingHom ℝ).mapMatrix
      ((4 * if a = c then (1 : ℤ) else 0) • cliffBoostZ b -
       (4 * if b = c then (1 : ℤ) else 0) • cliffBoostZ a) at h
  rw [hZ_tr, map_add, map_mul, map_mul, mapMatrix_int_transpose, mapMatrix_int_transpose,
    map_sub, mapMatrix_int_smul, mapMatrix_int_smul,
    ← cliffBoost_eq_map, ← cliffBoost_eq_map, ← cliffBoost_eq_map] at h
  have hsym : cliffBiv a b * cliffBoost c + (cliffBiv a b * cliffBoost c)ᵀ =
      (2 * (if a = c then (1 : ℝ) else 0)) • cliffBoost b -
      (2 * (if b = c then (1 : ℝ) else 0)) • cliffBoost a := by
    rw [cliffBiv_eq_half_map, Matrix.smul_mul, Matrix.transpose_smul, Matrix.transpose_mul,
      ← smul_add, h, smul_sub, smul_smul, smul_smul]
    congr 1 <;> [by_cases hac : a = c; by_cases hbc : b = c]
    · simp [hac]; norm_num
    · simp [hac]
    · simp [hbc]; norm_num
    · simp [hbc]
  rw [hsym, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-! ### 2. Spacetime Sen–Witten connection, hypersurface Dirac operator, and Nester vector field -/

/-- Realified `8`-component spacetime spinor `ℝ⁸ ≅ ℂ⁴`. -/
abbrev Spinor8 : Type := Fin 8 → ℝ

/-- Spinor field on `ℝ³`. -/
abbrev SpinorField3 : Type := Vec3 → Spinor8

/-- Contravariant spatial Clifford matrices `γ^i(x) = ∑_a E_{ai}(x) e_a`. -/
def cliffGamma3 (g0 : Sym2Field3) (x : Vec3) (i : Fin 3) : Matrix (Fin 8) (Fin 8) ℝ :=
  ∑ a : Fin 3, choleskyE g0 x a i • cliffEa a

/-- Contravariant Nester spatial bivector `γ^{[i} γ^{j]}(x) = ∑_{a,b} E_{ai}(x) E_{bj}(x) e_{[a} e_{b]}`. -/
def nesterBiv3 (g0 : Sym2Field3) (x : Vec3) (i j : Fin 3) : Matrix (Fin 8) (Fin 8) ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, (choleskyE g0 x a i * choleskyE g0 x b j) • cliffBiv a b

/-- Riemannian spin-connection matrix `A_j(x) = -(1/4) ∑_{c,d} ω_{jcd}(x) e_{[c} e_{d]}`. -/
def spinConnMat3 (g0 : Sym2Field3) (x : Vec3) (j : Fin 3) : Matrix (Fin 8) (Fin 8) ℝ :=
  -(1 / 4 : ℝ) • ∑ c : Fin 3, ∑ d : Fin 3, spinConn3 g0 x j c d • cliffBiv c d

/-- Extrinsic-curvature boost connection matrix
`B_j(x) = +(1/2) ∑_c (∑_l k_{0,jl}(x) E_{cl}(x)) (e_c e₀)`. -/
def extrinsicConnMat3 (g0 k0 : Sym2Field3) (x : Vec3) (j : Fin 3) : Matrix (Fin 8) (Fin 8) ℝ :=
  (1 / 2 : ℝ) • ∑ c : Fin 3, (∑ l : Fin 3, k0 x j l * choleskyE g0 x c l) • cliffBoost c

/-- Full spacetime Sen–Witten connection matrix `M_j(x) = A_j(x) + B_j(x)`. -/
def senWittenConnMat3 (g0 k0 : Sym2Field3) (x : Vec3) (j : Fin 3) : Matrix (Fin 8) (Fin 8) ℝ :=
  spinConnMat3 g0 x j + extrinsicConnMat3 g0 k0 x j

/-- Coordinate partial derivative `∂_j ψ(x)` of a spinor field `ψ : ℝ³ → ℝ⁸`. -/
def pderivSpinor3 (j : Fin 3) (ψ : SpinorField3) (x : Vec3) : Spinor8 :=
  fun r => pderiv3 j (fun y => ψ y r) x

/-- Spacetime Sen–Witten covariant derivative `(∇̂_j ψ)(x) = ∂_j ψ(x) + M_j(x) ψ(x)`. -/
def senWittenCov3 (g0 k0 : Sym2Field3) (ψ : SpinorField3) (x : Vec3) (j : Fin 3) : Spinor8 :=
  pderivSpinor3 j ψ x + (senWittenConnMat3 g0 k0 x j).mulVec (ψ x)

/-- Orthonormal-frame Sen–Witten covariant derivative `(∇̂_{e_a} ψ)(x) = ∑_i E_{ai}(x) (∇̂_i ψ)(x)`. -/
def senWittenFrameCov3 (g0 k0 : Sym2Field3) (ψ : SpinorField3) (x : Vec3) (a : Fin 3) : Spinor8 :=
  ∑ i : Fin 3, choleskyE g0 x a i • senWittenCov3 g0 k0 ψ x i

/-- Spacetime hypersurface Sen–Witten Dirac operator
`(𝒟̂ ψ)(x) = ∑_i γ^i(x) (∇̂_i ψ)(x) = ∑_a e_a (∇̂_{e_a} ψ)(x)`. -/
def senWittenDirac3 (g0 k0 : Sym2Field3) (ψ : SpinorField3) (x : Vec3) : Spinor8 :=
  ∑ i : Fin 3, (cliffGamma3 g0 x i).mulVec (senWittenCov3 g0 k0 ψ x i)

/-- Contravariant Nester vector field `Y^i(ψ)(x) = ∑_j ψ(x)ᵀ γ^{[i} γ^{j]}(x) (∇̂_j ψ)(x)`. -/
def nesterVec3 (g0 k0 : Sym2Field3) (ψ : SpinorField3) (x : Vec3) (i : Fin 3) : ℝ :=
  ∑ j : Fin 3, dotProduct (ψ x) ((nesterBiv3 g0 x i j).mulVec (senWittenCov3 g0 k0 ψ x j))

lemma senWittenDirac3_eq_sum_frame (g0 k0 : Sym2Field3) (ψ : SpinorField3) (x : Vec3) :
    senWittenDirac3 g0 k0 ψ x =
      ∑ a : Fin 3, (cliffEa a).mulVec (senWittenFrameCov3 g0 k0 ψ x a) := by
  unfold senWittenDirac3 cliffGamma3 senWittenFrameCov3
  ext r
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
    Pi.smul_apply, smul_eq_mul]
  simp only [Fin.sum_univ_three, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma cliffGamma3_transpose (g0 : Sym2Field3) (x : Vec3) (i : Fin 3) :
    (cliffGamma3 g0 x i)ᵀ = -cliffGamma3 g0 x i := by
  unfold cliffGamma3
  ext r s
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  have htr : ∀ a : Fin 3, cliffEa a s r = -cliffEa a r s := fun a => by
    have h := congrFun (congrFun (cliffEa_transpose a) r) s
    simpa [Matrix.transpose_apply] using h
  simp_rw [htr]
  simp only [Fin.sum_univ_three]
  ring

lemma nesterBiv3_transpose (g0 : Sym2Field3) (x : Vec3) (i j : Fin 3) :
    (nesterBiv3 g0 x i j)ᵀ = -nesterBiv3 g0 x i j := by
  unfold nesterBiv3
  ext r s
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  have htr : ∀ a b : Fin 3, cliffBiv a b s r = -cliffBiv a b r s := fun a b => by
    have h := congrFun (congrFun (cliffBiv_transpose a b) r) s
    simpa [Matrix.transpose_apply] using h
  simp_rw [htr]
  simp only [Fin.sum_univ_three]
  ring

lemma nesterBiv3_antisymm (g0 : Sym2Field3) (x : Vec3) (i j : Fin 3) :
    nesterBiv3 g0 x j i = -nesterBiv3 g0 x i j := by
  unfold nesterBiv3
  ext r s
  simp only [Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hba : ∀ a b : Fin 3, cliffBiv b a r s = -cliffBiv a b r s := fun a b => by
    simpa using congrFun (congrFun (cliffBiv_antisymm b a) r) s
  have h00 : cliffBiv 0 0 r s = 0 := by linarith [hba 0 0]
  have h11 : cliffBiv 1 1 r s = 0 := by linarith [hba 1 1]
  have h22 : cliffBiv 2 2 r s = 0 := by linarith [hba 2 2]
  simp only [Fin.sum_univ_three, h00, h11, h22, hba 0 1, hba 0 2, hba 1 2]
  ring

lemma cliffGamma3_mul_cliffGamma3 {g0 : Sym2Field3} {x : Vec3} (hpos : (g0 x).PosDef)
    (i j : Fin 3) :
    cliffGamma3 g0 x i * cliffGamma3 g0 x j =
      -((g0 x)⁻¹ i j) • (1 : Matrix (Fin 8) (Fin 8) ℝ) + nesterBiv3 g0 x i j := by
  have hETE := (cholesky_algebraic_identities hpos).2.2.2.2.2.2.2.2.1
  have hinv : (∑ a : Fin 3, choleskyE g0 x a i * choleskyE g0 x a j) = (g0 x)⁻¹ i j := by
    have h := congrFun (congrFun hETE i) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using h
  unfold cliffGamma3 nesterBiv3
  calc (∑ a : Fin 3, choleskyE g0 x a i • cliffEa a) *
          (∑ b : Fin 3, choleskyE g0 x b j • cliffEa b)
      = ∑ a : Fin 3, ∑ b : Fin 3,
          (choleskyE g0 x a i * choleskyE g0 x b j) • (cliffEa a * cliffEa b) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = ∑ a : Fin 3, ∑ b : Fin 3,
          (choleskyE g0 x a i * choleskyE g0 x b j) •
            ((if a = b then (-1 : ℝ) else 0) • (1 : Matrix (Fin 8) (Fin 8) ℝ) + cliffBiv a b) := by
        simp_rw [cliffEa_mul_eq_sym_add_biv]
    _ = -((g0 x)⁻¹ i j) • (1 : Matrix (Fin 8) (Fin 8) ℝ) +
          ∑ a : Fin 3, ∑ b : Fin 3, (choleskyE g0 x a i * choleskyE g0 x b j) • cliffBiv a b := by
        simp_rw [smul_add, Finset.sum_add_distrib]
        congr 1
        rw [← hinv]
        ext r s
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        ring

lemma spinConnMat3_transpose (g0 : Sym2Field3) (x : Vec3) (j : Fin 3) :
    (spinConnMat3 g0 x j)ᵀ = -spinConnMat3 g0 x j := by
  unfold spinConnMat3
  ext r s
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul]
  have htr : ∀ c d : Fin 3, cliffBiv c d s r = -cliffBiv c d r s := fun c d => by
    have h := congrFun (congrFun (cliffBiv_transpose c d) r) s
    simpa [Matrix.transpose_apply] using h
  simp_rw [htr]
  simp only [Fin.sum_univ_three]
  ring

lemma extrinsicConnMat3_transpose (g0 k0 : Sym2Field3) (x : Vec3) (j : Fin 3) :
    (extrinsicConnMat3 g0 k0 x j)ᵀ = extrinsicConnMat3 g0 k0 x j := by
  unfold extrinsicConnMat3
  ext r s
  simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have htr : ∀ c : Fin 3, cliffBoost c s r = cliffBoost c r s := fun c => by
    have h := congrFun (congrFun (cliffBoost_transpose c) r) s
    simpa [Matrix.transpose_apply] using h
  simp_rw [htr]

lemma senWittenConnMat3_cliffE0_skew (g0 k0 : Sym2Field3) (x : Vec3) (j : Fin 3) :
    (senWittenConnMat3 g0 k0 x j)ᵀ * cliffE0 + cliffE0 * senWittenConnMat3 g0 k0 x j = 0 := by
  unfold senWittenConnMat3
  rw [Matrix.transpose_add, spinConnMat3_transpose, extrinsicConnMat3_transpose,
    Matrix.add_mul, Matrix.mul_add]
  have hA : (-spinConnMat3 g0 x j) * cliffE0 + cliffE0 * spinConnMat3 g0 x j = 0 := by
    unfold spinConnMat3
    simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum,
      cliffBiv_comm_cliffE0]
    abel
  have hB : extrinsicConnMat3 g0 k0 x j * cliffE0 + cliffE0 * extrinsicConnMat3 g0 k0 x j = 0 := by
    unfold extrinsicConnMat3
    simp only [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum, ← smul_add,
      ← Finset.sum_add_distrib, cliffBoost_anticomm_cliffE0, smul_zero, Finset.sum_const_zero]
  calc (-spinConnMat3 g0 x j * cliffE0 + extrinsicConnMat3 g0 k0 x j * cliffE0) +
          (cliffE0 * spinConnMat3 g0 x j + cliffE0 * extrinsicConnMat3 g0 k0 x j)
      = (-spinConnMat3 g0 x j * cliffE0 + cliffE0 * spinConnMat3 g0 x j) +
          (extrinsicConnMat3 g0 k0 x j * cliffE0 + cliffE0 * extrinsicConnMat3 g0 k0 x j) := by
        abel
    _ = 0 := by rw [hA, hB, add_zero]

lemma spinConnMat3_comm_cliffEa {g0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hpos : IsRiemannianMetric3 g0 Set.univ)
    (x : Vec3) (j b : Fin 3) :
    spinConnMat3 g0 x j * cliffEa b - cliffEa b * spinConnMat3 g0 x j =
      ∑ a : Fin 3, spinConn3 g0 x j a b • cliffEa a := by
  have homega_anti := (spinConn3_and_curv3_identities hg_smooth hpos).2.1 x j
  unfold spinConnMat3
  calc (-(1 / 4 : ℝ) • ∑ c : Fin 3, ∑ d : Fin 3, spinConn3 g0 x j c d • cliffBiv c d) * cliffEa b -
          cliffEa b * (-(1 / 4 : ℝ) • ∑ c : Fin 3, ∑ d : Fin 3, spinConn3 g0 x j c d • cliffBiv c d)
      = -(1 / 4 : ℝ) • ∑ c : Fin 3, ∑ d : Fin 3,
          spinConn3 g0 x j c d • (cliffBiv c d * cliffEa b - cliffEa b * cliffBiv c d) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum,
          ← smul_sub, ← Finset.sum_sub_distrib]
    _ = -(1 / 4 : ℝ) • ∑ c : Fin 3, ∑ d : Fin 3,
          spinConn3 g0 x j c d •
            ((2 * (if c = b then (1 : ℝ) else 0)) • cliffEa d -
             (2 * (if d = b then (1 : ℝ) else 0)) • cliffEa c) := by
        simp_rw [cliffBiv_comm_cliffEa]
    _ = ∑ a : Fin 3, spinConn3 g0 x j a b • cliffEa a := by
        have h01 : spinConn3 g0 x j 0 1 = -spinConn3 g0 x j 1 0 := homega_anti 0 1
        have h02 : spinConn3 g0 x j 0 2 = -spinConn3 g0 x j 2 0 := homega_anti 0 2
        have h12 : spinConn3 g0 x j 1 2 = -spinConn3 g0 x j 2 1 := homega_anti 1 2
        have h00 : spinConn3 g0 x j 0 0 = 0 := by linarith [homega_anti 0 0]
        have h11 : spinConn3 g0 x j 1 1 = 0 := by linarith [homega_anti 1 1]
        have h22 : spinConn3 g0 x j 2 2 = 0 := by linarith [homega_anti 2 2]
        ext r s
        simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply, smul_eq_mul]
        fin_cases b <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.sum_univ_three,
            Fin.reduceEq, ↓reduceIte, h01, h02, h12, h00, h11, h22] <;>
          ring

lemma spinConnMat3_comm_cliffBoost {g0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hpos : IsRiemannianMetric3 g0 Set.univ)
    (x : Vec3) (j c : Fin 3) :
    spinConnMat3 g0 x j * cliffBoost c - cliffBoost c * spinConnMat3 g0 x j =
      ∑ a : Fin 3, spinConn3 g0 x j a c • cliffBoost a := by
  have homega_anti := (spinConn3_and_curv3_identities hg_smooth hpos).2.1 x j
  unfold spinConnMat3
  calc (-(1 / 4 : ℝ) • ∑ a : Fin 3, ∑ b : Fin 3, spinConn3 g0 x j a b • cliffBiv a b) * cliffBoost c -
          cliffBoost c * (-(1 / 4 : ℝ) • ∑ a : Fin 3, ∑ b : Fin 3, spinConn3 g0 x j a b • cliffBiv a b)
      = -(1 / 4 : ℝ) • ∑ a : Fin 3, ∑ b : Fin 3,
          spinConn3 g0 x j a b • (cliffBiv a b * cliffBoost c - cliffBoost c * cliffBiv a b) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum,
          ← smul_sub, ← Finset.sum_sub_distrib]
    _ = -(1 / 4 : ℝ) • ∑ a : Fin 3, ∑ b : Fin 3,
          spinConn3 g0 x j a b •
            ((2 * (if a = c then (1 : ℝ) else 0)) • cliffBoost b -
             (2 * (if b = c then (1 : ℝ) else 0)) • cliffBoost a) := by
        simp_rw [cliffBiv_comm_cliffBoost]
    _ = ∑ a : Fin 3, spinConn3 g0 x j a c • cliffBoost a := by
        have h01 : spinConn3 g0 x j 0 1 = -spinConn3 g0 x j 1 0 := homega_anti 0 1
        have h02 : spinConn3 g0 x j 0 2 = -spinConn3 g0 x j 2 0 := homega_anti 0 2
        have h12 : spinConn3 g0 x j 1 2 = -spinConn3 g0 x j 2 1 := homega_anti 1 2
        have h00 : spinConn3 g0 x j 0 0 = 0 := by linarith [homega_anti 0 0]
        have h11 : spinConn3 g0 x j 1 1 = 0 := by linarith [homega_anti 1 1]
        have h22 : spinConn3 g0 x j 2 2 = 0 := by linarith [homega_anti 2 2]
        ext r s
        simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply, smul_eq_mul]
        fin_cases c <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.sum_univ_three,
            Fin.reduceEq, ↓reduceIte, h01, h02, h12, h00, h11, h22] <;>
          ring

lemma senWittenConnMat3_comm_cliffE0_and_cliffEa
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hpos : IsRiemannianMetric3 g0 Set.univ)
    (x : Vec3) (j : Fin 3) :
    (senWittenConnMat3 g0 k0 x j * cliffE0 - cliffE0 * senWittenConnMat3 g0 k0 x j =
      ∑ c : Fin 3, (∑ l : Fin 3, k0 x j l * choleskyE g0 x c l) • cliffEa c) ∧
    (∀ b : Fin 3,
      senWittenConnMat3 g0 k0 x j * cliffEa b - cliffEa b * senWittenConnMat3 g0 k0 x j =
        (∑ a : Fin 3, spinConn3 g0 x j a b • cliffEa a) +
        (∑ l : Fin 3, k0 x j l * choleskyE g0 x b l) • cliffE0) := by
  constructor
  · unfold senWittenConnMat3
    have hA : spinConnMat3 g0 x j * cliffE0 - cliffE0 * spinConnMat3 g0 x j = 0 := by
      unfold spinConnMat3
      simp only [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum,
        cliffBiv_comm_cliffE0, sub_self]
    have hB : extrinsicConnMat3 g0 k0 x j * cliffE0 - cliffE0 * extrinsicConnMat3 g0 k0 x j =
        ∑ c : Fin 3, (∑ l : Fin 3, k0 x j l * choleskyE g0 x c l) • cliffEa c := by
      unfold extrinsicConnMat3
      calc ((1 / 2 : ℝ) • ∑ c : Fin 3,
              (∑ l : Fin 3, k0 x j l * choleskyE g0 x c l) • cliffBoost c) * cliffE0 -
            cliffE0 * ((1 / 2 : ℝ) • ∑ c : Fin 3,
              (∑ l : Fin 3, k0 x j l * choleskyE g0 x c l) • cliffBoost c)
          = (1 / 2 : ℝ) • ∑ c : Fin 3,
              (∑ l : Fin 3, k0 x j l * choleskyE g0 x c l) •
                (cliffBoost c * cliffE0 - cliffE0 * cliffBoost c) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum,
              ← smul_sub, ← Finset.sum_sub_distrib]
        _ = ∑ c : Fin 3, (∑ l : Fin 3, k0 x j l * choleskyE g0 x c l) • cliffEa c := by
            simp_rw [cliffBoost_comm_cliffE0]
            ext r s
            simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
            simp only [Fin.sum_univ_three]
            ring
    calc (spinConnMat3 g0 x j + extrinsicConnMat3 g0 k0 x j) * cliffE0 -
            cliffE0 * (spinConnMat3 g0 x j + extrinsicConnMat3 g0 k0 x j)
        = (spinConnMat3 g0 x j * cliffE0 - cliffE0 * spinConnMat3 g0 x j) +
          (extrinsicConnMat3 g0 k0 x j * cliffE0 - cliffE0 * extrinsicConnMat3 g0 k0 x j) := by
          rw [Matrix.add_mul, Matrix.mul_add]; abel
      _ = ∑ c : Fin 3, (∑ l : Fin 3, k0 x j l * choleskyE g0 x c l) • cliffEa c := by
          rw [hA, zero_add, hB]
  · intro b
    unfold senWittenConnMat3
    have hA := spinConnMat3_comm_cliffEa hg_smooth hpos x j b
    have hB : extrinsicConnMat3 g0 k0 x j * cliffEa b - cliffEa b * extrinsicConnMat3 g0 k0 x j =
        (∑ l : Fin 3, k0 x j l * choleskyE g0 x b l) • cliffE0 := by
      unfold extrinsicConnMat3
      calc ((1 / 2 : ℝ) • ∑ c : Fin 3,
              (∑ l : Fin 3, k0 x j l * choleskyE g0 x c l) • cliffBoost c) * cliffEa b -
            cliffEa b * ((1 / 2 : ℝ) • ∑ c : Fin 3,
              (∑ l : Fin 3, k0 x j l * choleskyE g0 x c l) • cliffBoost c)
          = (1 / 2 : ℝ) • ∑ c : Fin 3,
              (∑ l : Fin 3, k0 x j l * choleskyE g0 x c l) •
                (cliffBoost c * cliffEa b - cliffEa b * cliffBoost c) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum,
              ← smul_sub, ← Finset.sum_sub_distrib]
        _ = (∑ l : Fin 3, k0 x j l * choleskyE g0 x b l) • cliffE0 := by
            simp_rw [cliffBoost_comm_cliffEa]
            ext r s
            simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
            fin_cases b <;>
              simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.sum_univ_three,
                Fin.reduceEq, ↓reduceIte] <;>
              ring
    calc (spinConnMat3 g0 x j + extrinsicConnMat3 g0 k0 x j) * cliffEa b -
            cliffEa b * (spinConnMat3 g0 x j + extrinsicConnMat3 g0 k0 x j)
        = (spinConnMat3 g0 x j * cliffEa b - cliffEa b * spinConnMat3 g0 x j) +
          (extrinsicConnMat3 g0 k0 x j * cliffEa b - cliffEa b * extrinsicConnMat3 g0 k0 x j) := by
          rw [Matrix.add_mul, Matrix.mul_add]; abel
      _ = (∑ a : Fin 3, spinConn3 g0 x j a b • cliffEa a) +
          (∑ l : Fin 3, k0 x j l * choleskyE g0 x b l) • cliffE0 := by
          rw [hA, hB]

/-- `C²` smoothness and `L² ∩ L³` integrability of the full spacetime Sen–Witten connection matrix
`senWittenConnMat3 g0 k0` under `g₀ - I₃ ∈ C⁰₀(ℝ³)` and `∂g₀, k₀ ∈ L²(ℝ³) ∩ L³(ℝ³)`. -/
theorem senWittenConnMat3_smooth_and_Lp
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
    (hk_L3 : ∀ i j : Fin 3, MemLp (fun x : Vec3 => k0 x i j) 3 (volume : Measure Vec3)) :
    (∀ (j : Fin 3) (r s : Fin 8), ContDiff ℝ 2 (fun x => senWittenConnMat3 g0 k0 x j r s)) ∧
    (∀ (j : Fin 3) (r s : Fin 8),
      MemLp (fun x => senWittenConnMat3 g0 k0 x j r s) 2 (volume : Measure Vec3) ∧
      MemLp (fun x => senWittenConnMat3 g0 k0 x j r s) 3 (volume : Measure Vec3)) := by
  obtain ⟨_, hc_E, _, _, _⟩ := contDiff_cholesky_all hg_smooth hpos
  obtain ⟨hc_omega, _, _, _, homega_bd, _, _, _⟩ := spinConn3_and_curv3_identities hg_smooth hpos
  have hcd_M : ∀ (j : Fin 3) (r s : Fin 8),
      ContDiff ℝ 2 (fun x => senWittenConnMat3 g0 k0 x j r s) := by
    intro j r s
    unfold senWittenConnMat3 spinConnMat3 extrinsicConnMat3
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    refine (contDiff_const.mul (ContDiff.sum fun c _ => ContDiff.sum fun d _ =>
      (hc_omega j c d).mul contDiff_const)).add ?_
    refine contDiff_const.mul (ContDiff.sum fun c _ =>
      (ContDiff.sum fun l _ => (hk_smooth j l).mul ((hc_E c l).of_le (by norm_num))).mul
        contDiff_const)
  obtain ⟨_, B, _, _, hB1, _, _, hB_all, _, _⟩ :=
    cholesky_uniform_and_perturbation_bounds (fun i j => (hg_smooth i j).continuous) hpos hh_c0
  -- Pointwise domination of `|senWittenConnMat3 g0 k0 x j r s|` by `∂g₀` and `k₀`
  have hcliff_bd : ∀ (c d : Fin 3) (r s : Fin 8), |cliffBiv c d r s| ≤ 2 := by
    intro c d r s
    have hZ : |cliffBiv2Z c d r s| ≤ 4 := by
      revert c d r s; decide
    rw [cliffBiv_eq_half_map]
    simp only [Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul,
      eq_intCast]
    have hR : |(cliffBiv2Z c d r s : ℝ)| ≤ 4 := by exact_mod_cast hZ
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hboost_bd : ∀ (c : Fin 3) (r s : Fin 8), |cliffBoost c r s| ≤ 2 := by
    intro c r s
    have hZ : |cliffBoostZ c r s| ≤ 2 := by
      revert c r s; decide
    rw [cliffBoost_eq_map]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
    exact_mod_cast hZ
  let ι_all : Type := (Fin 3 × Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)
  let g_all : ι_all → Vec3 → ℝ := fun idx x =>
    match idx with
    | Sum.inl (k, p, q) => pderiv3 k (fun y => g0 y p q) x
    | Sum.inr (p, q) => k0 x p q
  have hdom : ∀ (j : Fin 3) (r s : Fin 8) (x : Vec3),
      |senWittenConnMat3 g0 k0 x j r s| ≤
        (250 * B ^ 4) * ∑ idx : ι_all, |g_all idx x| := by
    intro j r s x
    have hω : ∀ c d : Fin 3,
        |spinConn3 g0 x j c d| ≤
          50 * B ^ 4 * ∑ k : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
            |pderiv3 k (fun y => g0 y p q) x| :=
      homega_bd x B hB1 (hB_all x) j
    let S_dg : ℝ := ∑ k : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3, |pderiv3 k (fun y => g0 y p q) x|
    let S_k : ℝ := ∑ p : Fin 3, ∑ q : Fin 3, |k0 x p q|
    have hS_sum : (∑ idx : ι_all, |g_all idx x|) = S_dg + S_k := by
      simp only [ι_all, g_all, Fintype.sum_sum_type, Fintype.sum_prod_type, S_dg, S_k]
    have hSdg_nn : 0 ≤ S_dg :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hSk_nn : 0 ≤ S_k :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hA_bd : |spinConnMat3 g0 x j r s| ≤ 225 * B ^ 4 * S_dg := by
      unfold spinConnMat3
      simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      rw [abs_mul, abs_of_neg (by norm_num : -(1 / 4 : ℝ) < 0), neg_neg]
      have hsum :
          |∑ c : Fin 3, ∑ d : Fin 3, spinConn3 g0 x j c d * cliffBiv c d r s| ≤
            ∑ _c : Fin 3, ∑ _d : Fin 3, (50 * B ^ 4 * S_dg) * 2 := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c _ => ?_)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (hω c d) (hcliff_bd c d r s) (abs_nonneg _) (by positivity)
      have hsum' :
          (∑ _c : Fin 3, ∑ _d : Fin 3, (50 * B ^ 4 * S_dg) * 2) = 900 * B ^ 4 * S_dg := by
        simp; ring
      linarith
    have hkj_le : ∀ l : Fin 3, |k0 x j l| ≤ S_k := fun l => by
      calc |k0 x j l|
          ≤ ∑ q : Fin 3, |k0 x j q| :=
            Finset.single_le_sum (f := fun q : Fin 3 => |k0 x j q|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
        _ ≤ S_k :=
            Finset.single_le_sum (f := fun p : Fin 3 => ∑ q : Fin 3, |k0 x p q|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have hB_bd : |extrinsicConnMat3 g0 k0 x j r s| ≤ 9 * B * S_k := by
      unfold extrinsicConnMat3
      simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hsum :
          |∑ c : Fin 3, (∑ l : Fin 3, k0 x j l * choleskyE g0 x c l) * cliffBoost c r s| ≤
            ∑ _c : Fin 3, (∑ _l : Fin 3, S_k * B) * 2 := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c _ => ?_)
        rw [abs_mul]
        refine mul_le_mul ?_ (hboost_bd c r s) (abs_nonneg _) (by positivity)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun l _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (hkj_le l) (hB_all x l c).2.1 (abs_nonneg _) (by positivity)
      have hsum' : (∑ _c : Fin 3, (∑ _l : Fin 3, S_k * B) * 2) = 18 * B * S_k := by
        simp; ring
      linarith
    have hB_le_B4 : B ≤ B ^ 4 := le_self_pow₀ hB1 (by norm_num)
    have h9B_le : 9 * (B * S_k) ≤ 250 * (B ^ 4 * S_k) := by
      have h1 : B * S_k ≤ B ^ 4 * S_k := mul_le_mul_of_nonneg_right hB_le_B4 hSk_nn
      have h2 : 0 ≤ B ^ 4 * S_k := mul_nonneg (by positivity) hSk_nn
      linarith
    have h225_le : 225 * (B ^ 4 * S_dg) ≤ 250 * (B ^ 4 * S_dg) := by
      have h2 : 0 ≤ B ^ 4 * S_dg := mul_nonneg (by positivity) hSdg_nn
      linarith
    unfold senWittenConnMat3
    rw [Matrix.add_apply, hS_sum]
    calc |spinConnMat3 g0 x j r s + extrinsicConnMat3 g0 k0 x j r s|
        ≤ |spinConnMat3 g0 x j r s| + |extrinsicConnMat3 g0 k0 x j r s| := abs_add_le _ _
      _ ≤ 225 * B ^ 4 * S_dg + 9 * B * S_k := add_le_add hA_bd hB_bd
      _ = 225 * (B ^ 4 * S_dg) + 9 * (B * S_k) := by ring
      _ ≤ 250 * (B ^ 4 * S_dg) + 250 * (B ^ 4 * S_k) := add_le_add h225_le h9B_le
      _ = 250 * B ^ 4 * (S_dg + S_k) := by ring
  refine ⟨hcd_M, fun j r s => ⟨?_, ?_⟩⟩
  · refine memLp_of_continuous_abs_le_sum (hcd_M j r s).continuous Finset.univ
      (fun idx _ => ?_) (hdom j r s)
    rcases idx with ⟨k, p, q⟩ | ⟨p, q⟩
    · exact hdh_L2 k p q
    · exact hk_L2 p q
  · refine memLp_of_continuous_abs_le_sum (hcd_M j r s).continuous Finset.univ
      (fun idx _ => ?_) (hdom j r s)
    rcases idx with ⟨k, p, q⟩ | ⟨p, q⟩
    · exact hdh_L3 k p q
    · exact hk_L3 p q

/-! ### 3. Covariant constancy of `γ^i`, divergence of `γ^{[i} γ^{j]}`, and formal self-adjointness -/

lemma pderiv3_cliffGamma3_transport
    {g0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hpos : IsRiemannianMetric3 g0 Set.univ)
    (x : Vec3) (j i : Fin 3) (r s : Fin 8) :
    pderiv3 j (fun y => cliffGamma3 g0 y i r s) x +
      (∑ m : Fin 3, christoffel3 g0 x i j m * cliffGamma3 g0 x m r s) +
      (spinConnMat3 g0 x j * cliffGamma3 g0 x i -
        cliffGamma3 g0 x i * spinConnMat3 g0 x j) r s = 0 := by
  obtain ⟨_, hc_E, _, _, _⟩ := contDiff_cholesky_all hg_smooth hpos
  obtain ⟨_, homega_anti, hdE_tr, _, _, _, _, _⟩ := spinConn3_and_curv3_identities hg_smooth hpos
  have hdiff_E : ∀ a : Fin 3, DifferentiableAt ℝ (fun y => choleskyE g0 y a i) x :=
    fun a => (hc_E a i).differentiable (by norm_num) x
  have hpd : pderiv3 j (fun y => cliffGamma3 g0 y i r s) x =
      ∑ b : Fin 3, pderiv3 j (fun y => choleskyE g0 y b i) x * cliffEa b r s := by
    have hfn : (fun y => cliffGamma3 g0 y i r s) =
        fun y => ∑ b : Fin 3, choleskyE g0 y b i * cliffEa b r s := by
      ext y; simp [cliffGamma3, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hfn, pderiv3_sum j Finset.univ (fun b _ => (hdiff_E b).mul_const _)]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h1 := pderiv3_mul j (hdiff_E b) (differentiableAt_const (cliffEa b r s))
    simpa [pderiv3_const] using h1
  have hcomm : (spinConnMat3 g0 x j * cliffGamma3 g0 x i -
      cliffGamma3 g0 x i * spinConnMat3 g0 x j) r s =
      ∑ b : Fin 3, choleskyE g0 x b i *
        (∑ a : Fin 3, spinConn3 g0 x j a b * cliffEa a r s) := by
    have hmat : spinConnMat3 g0 x j * cliffGamma3 g0 x i -
        cliffGamma3 g0 x i * spinConnMat3 g0 x j =
        ∑ b : Fin 3, choleskyE g0 x b i •
          (spinConnMat3 g0 x j * cliffEa b - cliffEa b * spinConnMat3 g0 x j) := by
      unfold cliffGamma3
      simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        ← Finset.sum_sub_distrib, ← smul_sub]
    rw [hmat]
    simp_rw [spinConnMat3_comm_cliffEa hg_smooth hpos x j]
    simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hpd, hcomm]
  have hch : (∑ m : Fin 3, christoffel3 g0 x i j m * cliffGamma3 g0 x m r s) =
      ∑ b : Fin 3, (∑ m : Fin 3, christoffel3 g0 x i j m * choleskyE g0 x b m) * cliffEa b r s := by
    simp only [cliffGamma3, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [Fin.sum_univ_three]
    ring
  rw [hch]
  have hcomb :
      (∑ b : Fin 3, pderiv3 j (fun y => choleskyE g0 y b i) x * cliffEa b r s) +
      (∑ b : Fin 3, (∑ m : Fin 3, christoffel3 g0 x i j m * choleskyE g0 x b m) * cliffEa b r s) =
      ∑ b : Fin 3, (∑ a : Fin 3, spinConn3 g0 x j a b * choleskyE g0 x a i) * cliffEa b r s := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← add_mul, hdE_tr x j b i]
  rw [hcomb]
  have h01 : spinConn3 g0 x j 0 1 = -spinConn3 g0 x j 1 0 := homega_anti x j 0 1
  have h02 : spinConn3 g0 x j 0 2 = -spinConn3 g0 x j 2 0 := homega_anti x j 0 2
  have h12 : spinConn3 g0 x j 1 2 = -spinConn3 g0 x j 2 1 := homega_anti x j 1 2
  have h00 : spinConn3 g0 x j 0 0 = 0 := by linarith [homega_anti x j 0 0]
  have h11 : spinConn3 g0 x j 1 1 = 0 := by linarith [homega_anti x j 1 1]
  have h22 : spinConn3 g0 x j 2 2 = 0 := by linarith [homega_anti x j 2 2]
  simp only [Fin.sum_univ_three, h01, h02, h12, h00, h11, h22]
  ring

lemma sum_pderiv3_volForm3_cliffGamma3
    {g0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hpos : IsRiemannianMetric3 g0 Set.univ)
    (x : Vec3) (r s : Fin 8) :
    (∑ i : Fin 3, pderiv3 i (fun y => volForm3 g0 y * cliffGamma3 g0 y i r s) x) =
      -volForm3 g0 x *
        ∑ i : Fin 3,
          (spinConnMat3 g0 x i * cliffGamma3 g0 x i -
            cliffGamma3 g0 x i * spinConnMat3 g0 x i) r s := by
  obtain ⟨_, hc_E, hc_vol, _, _⟩ := contDiff_cholesky_all hg_smooth hpos
  have hdvol := (cholesky_pderiv3_identities_and_bounds hg_smooth hpos).1
  have hsym : ∀ y : Vec3, (g0 y).IsSymm := fun y =>
    Matrix.isHermitian_iff_isSymm.mp (hpos y (Set.mem_univ y)).isHermitian
  have hdiff_vol : DifferentiableAt ℝ (volForm3 g0) x :=
    hc_vol.differentiable (by norm_num) x
  have hdiff_gam : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => cliffGamma3 g0 y i r s) x := by
    intro i
    have hfn : (fun y => cliffGamma3 g0 y i r s) =
        fun y => ∑ a : Fin 3, choleskyE g0 y a i * cliffEa a r s := by
      ext y; simp [cliffGamma3, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hfn]
    exact DifferentiableAt.fun_sum fun a _ =>
      ((hc_E a i).differentiable (by norm_num) x).mul_const _
  have hstep : ∀ i : Fin 3,
      pderiv3 i (fun y => volForm3 g0 y * cliffGamma3 g0 y i r s) x =
        volForm3 g0 x *
          ((∑ m : Fin 3, christoffel3 g0 x m i m) * cliffGamma3 g0 x i r s +
            pderiv3 i (fun y => cliffGamma3 g0 y i r s) x) := fun i => by
    rw [pderiv3_mul i hdiff_vol (hdiff_gam i), hdvol i x]
    ring
  simp_rw [hstep, ← Finset.mul_sum]
  have htr : ∀ i : Fin 3,
      pderiv3 i (fun y => cliffGamma3 g0 y i r s) x =
        -(∑ m : Fin 3, christoffel3 g0 x i i m * cliffGamma3 g0 x m r s) -
        (spinConnMat3 g0 x i * cliffGamma3 g0 x i -
          cliffGamma3 g0 x i * spinConnMat3 g0 x i) r s := fun i => by
    linarith [pderiv3_cliffGamma3_transport hg_smooth hpos x i i r s]
  simp_rw [htr]
  have hchris_cancel :
      (∑ i : Fin 3, (∑ m : Fin 3, christoffel3 g0 x m i m) * cliffGamma3 g0 x i r s) -
      (∑ i : Fin 3, ∑ m : Fin 3, christoffel3 g0 x i i m * cliffGamma3 g0 x m r s) = 0 := by
    have h1 :
        (∑ i : Fin 3, (∑ m : Fin 3, christoffel3 g0 x m i m) * cliffGamma3 g0 x i r s) =
          ∑ m : Fin 3, ∑ i : Fin 3, christoffel3 g0 x m m i * cliffGamma3 g0 x i r s := by
      calc (∑ i : Fin 3, (∑ m : Fin 3, christoffel3 g0 x m i m) * cliffGamma3 g0 x i r s)
          = ∑ i : Fin 3, ∑ m : Fin 3, christoffel3 g0 x m i m * cliffGamma3 g0 x i r s := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
        _ = ∑ m : Fin 3, ∑ i : Fin 3, christoffel3 g0 x m m i * cliffGamma3 g0 x i r s := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
            rw [christoffel3_symm hsym x m i m]
    rw [h1, sub_self]
  have hlin :
      (∑ i : Fin 3,
        ((∑ m : Fin 3, christoffel3 g0 x m i m) * cliffGamma3 g0 x i r s +
          (-(∑ m : Fin 3, christoffel3 g0 x i i m * cliffGamma3 g0 x m r s) -
            (spinConnMat3 g0 x i * cliffGamma3 g0 x i -
              cliffGamma3 g0 x i * spinConnMat3 g0 x i) r s))) =
      -∑ i : Fin 3,
        (spinConnMat3 g0 x i * cliffGamma3 g0 x i -
          cliffGamma3 g0 x i * spinConnMat3 g0 x i) r s := by
    simp only [Fin.sum_univ_three] at hchris_cancel ⊢
    linarith
  rw [hlin]
  ring

lemma nesterBiv3_eq_half_comm {g0 : Sym2Field3} {x : Vec3} (hpos : (g0 x).PosDef)
    (i j : Fin 3) :
    nesterBiv3 g0 x i j =
      (1 / 2 : ℝ) • (cliffGamma3 g0 x i * cliffGamma3 g0 x j -
                     cliffGamma3 g0 x j * cliffGamma3 g0 x i) := by
  have hETE := (cholesky_algebraic_identities hpos).2.2.2.2.2.2.2.2.1
  have hinv_sym : (g0 x)⁻¹ j i = (g0 x)⁻¹ i j := by
    have h1 := congrFun (congrFun hETE j) i
    have h2 := congrFun (congrFun hETE i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at h1 h2
    rw [← h1, ← h2]
    refine Finset.sum_congr rfl fun a _ => mul_comm _ _
  rw [cliffGamma3_mul_cliffGamma3 hpos i j, cliffGamma3_mul_cliffGamma3 hpos j i,
    hinv_sym, nesterBiv3_antisymm g0 x i j]
  ext r s
  simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma pderiv3_nesterBiv3_transport
    {g0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hpos : IsRiemannianMetric3 g0 Set.univ)
    (x : Vec3) (k i j : Fin 3) (r s : Fin 8) :
    pderiv3 k (fun y => nesterBiv3 g0 y i j r s) x +
      (∑ m : Fin 3, christoffel3 g0 x i k m * nesterBiv3 g0 x m j r s) +
      (∑ m : Fin 3, christoffel3 g0 x j k m * nesterBiv3 g0 x i m r s) +
      (spinConnMat3 g0 x k * nesterBiv3 g0 x i j -
        nesterBiv3 g0 x i j * spinConnMat3 g0 x k) r s = 0 := by
  obtain ⟨_, hc_E, _, _, _⟩ := contDiff_cholesky_all hg_smooth hpos
  obtain ⟨_, homega_anti, hdE_tr, _, _, _, _, _⟩ := spinConn3_and_curv3_identities hg_smooth hpos
  have hdiff_E : ∀ a p : Fin 3, DifferentiableAt ℝ (fun y => choleskyE g0 y a p) x :=
    fun a p => (hc_E a p).differentiable (by norm_num) x
  have hpd : pderiv3 k (fun y => nesterBiv3 g0 y i j r s) x =
      ∑ a : Fin 3, ∑ b : Fin 3,
        (pderiv3 k (fun y => choleskyE g0 y a i) x * choleskyE g0 x b j +
         choleskyE g0 x a i * pderiv3 k (fun y => choleskyE g0 y b j) x) *
          cliffBiv a b r s := by
    have hfn : (fun y => nesterBiv3 g0 y i j r s) =
        fun y => ∑ a : Fin 3, ∑ b : Fin 3,
          (choleskyE g0 y a i * choleskyE g0 y b j) * cliffBiv a b r s := by
      ext y; simp [nesterBiv3, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hfn, pderiv3_sum k Finset.univ (fun a _ => DifferentiableAt.fun_sum fun b _ =>
      ((hdiff_E a i).fun_mul (hdiff_E b j)).mul_const _)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pderiv3_sum k Finset.univ (fun b _ =>
      ((hdiff_E a i).fun_mul (hdiff_E b j)).mul_const _)]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h1 := pderiv3_mul k ((hdiff_E a i).fun_mul (hdiff_E b j))
      (differentiableAt_const (cliffBiv a b r s))
    have h2 := pderiv3_mul k (hdiff_E a i) (hdiff_E b j)
    simp only [pderiv3_const, mul_zero, add_zero] at h1
    rw [h1, h2]
  have hdE_sub : ∀ a p : Fin 3,
      pderiv3 k (fun y => choleskyE g0 y a p) x =
        (∑ c : Fin 3, spinConn3 g0 x k c a * choleskyE g0 x c p) -
        (∑ m : Fin 3, christoffel3 g0 x p k m * choleskyE g0 x a m) :=
    fun a p => eq_sub_of_add_eq (hdE_tr x k a p)
  have hcomm_biv : ∀ a b : Fin 3,
      (spinConnMat3 g0 x k * cliffBiv a b - cliffBiv a b * spinConnMat3 g0 x k) =
        (∑ c : Fin 3, spinConn3 g0 x k c a • cliffBiv c b) +
        (∑ c : Fin 3, spinConn3 g0 x k c b • cliffBiv a c) := by
    intro a b
    have h01 : spinConn3 g0 x k 0 1 = -spinConn3 g0 x k 1 0 := homega_anti x k 0 1
    have h02 : spinConn3 g0 x k 0 2 = -spinConn3 g0 x k 2 0 := homega_anti x k 0 2
    have h12 : spinConn3 g0 x k 1 2 = -spinConn3 g0 x k 2 1 := homega_anti x k 1 2
    have h00 : spinConn3 g0 x k 0 0 = 0 := by linarith [homega_anti x k 0 0]
    have h11 : spinConn3 g0 x k 1 1 = 0 := by linarith [homega_anti x k 1 1]
    have h22 : spinConn3 g0 x k 2 2 = 0 := by linarith [homega_anti x k 2 2]
    have hbiv_anti : ∀ p q : Fin 3, ∀ u v : Fin 8, cliffBiv q p u v = -cliffBiv p q u v :=
      fun p q u v => by simpa using congrFun (congrFun (cliffBiv_antisymm q p) u) v
    have hbiv00 : ∀ u v : Fin 8, cliffBiv 0 0 u v = 0 := fun u v => by linarith [hbiv_anti 0 0 u v]
    have hbiv11 : ∀ u v : Fin 8, cliffBiv 1 1 u v = 0 := fun u v => by linarith [hbiv_anti 1 1 u v]
    have hbiv22 : ∀ u v : Fin 8, cliffBiv 2 2 u v = 0 := fun u v => by linarith [hbiv_anti 2 2 u v]
    unfold spinConnMat3
    have hstep :
        (-(1 / 4 : ℝ) • ∑ c : Fin 3, ∑ d : Fin 3, spinConn3 g0 x k c d • cliffBiv c d) *
          cliffBiv a b -
        cliffBiv a b *
          (-(1 / 4 : ℝ) • ∑ c : Fin 3, ∑ d : Fin 3, spinConn3 g0 x k c d • cliffBiv c d) =
        -(1 / 4 : ℝ) • ∑ c : Fin 3, ∑ d : Fin 3,
          spinConn3 g0 x k c d • (cliffBiv c d * cliffBiv a b - cliffBiv a b * cliffBiv c d) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum,
        ← smul_sub, ← Finset.sum_sub_distrib]
    rw [hstep]
    simp_rw [cliffBiv_comm_cliffBiv]
    ext u v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.sum_univ_three,
        Fin.reduceEq, ↓reduceIte, h01, h02, h12, h00, h11, h22, hbiv00, hbiv11, hbiv22,
        hbiv_anti 1 0, hbiv_anti 2 0, hbiv_anti 2 1] <;>
      ring
  have hcomm_nb :
      (spinConnMat3 g0 x k * nesterBiv3 g0 x i j -
        nesterBiv3 g0 x i j * spinConnMat3 g0 x k) r s =
      ∑ a : Fin 3, ∑ b : Fin 3,
        (choleskyE g0 x a i * choleskyE g0 x b j) *
          ((∑ c : Fin 3, spinConn3 g0 x k c a * cliffBiv c b r s) +
           (∑ c : Fin 3, spinConn3 g0 x k c b * cliffBiv a c r s)) := by
    have hmat : spinConnMat3 g0 x k * nesterBiv3 g0 x i j -
        nesterBiv3 g0 x i j * spinConnMat3 g0 x k =
        ∑ a : Fin 3, ∑ b : Fin 3,
          (choleskyE g0 x a i * choleskyE g0 x b j) •
            (spinConnMat3 g0 x k * cliffBiv a b - cliffBiv a b * spinConnMat3 g0 x k) := by
      unfold nesterBiv3
      simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        ← Finset.sum_sub_distrib, ← smul_sub]
    rw [hmat]
    simp_rw [hcomm_biv]
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hpd, hcomm_nb]
  simp_rw [hdE_sub]
  have h01 : spinConn3 g0 x k 0 1 = -spinConn3 g0 x k 1 0 := homega_anti x k 0 1
  have h02 : spinConn3 g0 x k 0 2 = -spinConn3 g0 x k 2 0 := homega_anti x k 0 2
  have h12 : spinConn3 g0 x k 1 2 = -spinConn3 g0 x k 2 1 := homega_anti x k 1 2
  have h00 : spinConn3 g0 x k 0 0 = 0 := by linarith [homega_anti x k 0 0]
  have h11 : spinConn3 g0 x k 1 1 = 0 := by linarith [homega_anti x k 1 1]
  have h22 : spinConn3 g0 x k 2 2 = 0 := by linarith [homega_anti x k 2 2]
  unfold nesterBiv3
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Fin.sum_univ_three, h01, h02, h12, h00, h11, h22]
  ring

lemma sum_pderiv3_volForm3_nesterBiv3
    {g0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hpos : IsRiemannianMetric3 g0 Set.univ)
    (x : Vec3) (j : Fin 3) (r s : Fin 8) :
    (∑ i : Fin 3, pderiv3 i (fun y => volForm3 g0 y * nesterBiv3 g0 y i j r s) x) =
      -volForm3 g0 x *
        ∑ i : Fin 3,
          (spinConnMat3 g0 x i * nesterBiv3 g0 x i j -
            nesterBiv3 g0 x i j * spinConnMat3 g0 x i) r s := by
  obtain ⟨_, hc_E, hc_vol, _, _⟩ := contDiff_cholesky_all hg_smooth hpos
  have hdvol := (cholesky_pderiv3_identities_and_bounds hg_smooth hpos).1
  have hsym : ∀ y : Vec3, (g0 y).IsSymm := fun y =>
    Matrix.isHermitian_iff_isSymm.mp (hpos y (Set.mem_univ y)).isHermitian
  have hdiff_vol : DifferentiableAt ℝ (volForm3 g0) x :=
    hc_vol.differentiable (by norm_num) x
  have hdiff_nb : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => nesterBiv3 g0 y i j r s) x := by
    intro i
    have hfn : (fun y => nesterBiv3 g0 y i j r s) =
        fun y => ∑ a : Fin 3, ∑ b : Fin 3,
          (choleskyE g0 y a i * choleskyE g0 y b j) * cliffBiv a b r s := by
      ext y; simp [nesterBiv3, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hfn]
    exact DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
      (((hc_E a i).differentiable (by norm_num) x).fun_mul
        ((hc_E b j).differentiable (by norm_num) x)).mul_const _
  have hstep : ∀ i : Fin 3,
      pderiv3 i (fun y => volForm3 g0 y * nesterBiv3 g0 y i j r s) x =
        volForm3 g0 x *
          ((∑ m : Fin 3, christoffel3 g0 x m i m) * nesterBiv3 g0 x i j r s +
            pderiv3 i (fun y => nesterBiv3 g0 y i j r s) x) := fun i => by
    rw [pderiv3_mul i hdiff_vol (hdiff_nb i), hdvol i x]
    ring
  simp_rw [hstep, ← Finset.mul_sum]
  have htr : ∀ i : Fin 3,
      pderiv3 i (fun y => nesterBiv3 g0 y i j r s) x =
        -(∑ m : Fin 3, christoffel3 g0 x i i m * nesterBiv3 g0 x m j r s) -
        (∑ m : Fin 3, christoffel3 g0 x j i m * nesterBiv3 g0 x i m r s) -
        (spinConnMat3 g0 x i * nesterBiv3 g0 x i j -
          nesterBiv3 g0 x i j * spinConnMat3 g0 x i) r s := fun i => by
    linarith [pderiv3_nesterBiv3_transport hg_smooth hpos x i i j r s]
  simp_rw [htr]
  have hchris1 :
      (∑ i : Fin 3, (∑ m : Fin 3, christoffel3 g0 x m i m) * nesterBiv3 g0 x i j r s) -
      (∑ i : Fin 3, ∑ m : Fin 3, christoffel3 g0 x i i m * nesterBiv3 g0 x m j r s) = 0 := by
    have h1 :
        (∑ i : Fin 3, (∑ m : Fin 3, christoffel3 g0 x m i m) * nesterBiv3 g0 x i j r s) =
          ∑ m : Fin 3, ∑ i : Fin 3, christoffel3 g0 x m m i * nesterBiv3 g0 x i j r s := by
      calc (∑ i : Fin 3, (∑ m : Fin 3, christoffel3 g0 x m i m) * nesterBiv3 g0 x i j r s)
          = ∑ i : Fin 3, ∑ m : Fin 3, christoffel3 g0 x m i m * nesterBiv3 g0 x i j r s := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
        _ = ∑ m : Fin 3, ∑ i : Fin 3, christoffel3 g0 x m m i * nesterBiv3 g0 x i j r s := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
            rw [christoffel3_symm hsym x m i m]
    rw [h1, sub_self]
  have hchris2 :
      (∑ i : Fin 3, ∑ m : Fin 3, christoffel3 g0 x j i m * nesterBiv3 g0 x i m r s) = 0 := by
    have hanti : ∀ p q : Fin 3, nesterBiv3 g0 x q p r s = -nesterBiv3 g0 x p q r s := fun p q => by
      simpa using congrFun (congrFun (nesterBiv3_antisymm g0 x p q) r) s
    have h00 : nesterBiv3 g0 x 0 0 r s = 0 := by linarith [hanti 0 0]
    have h11 : nesterBiv3 g0 x 1 1 r s = 0 := by linarith [hanti 1 1]
    have h22 : nesterBiv3 g0 x 2 2 r s = 0 := by linarith [hanti 2 2]
    have hc01 : christoffel3 g0 x j 1 0 = christoffel3 g0 x j 0 1 := christoffel3_symm hsym x j 1 0
    have hc02 : christoffel3 g0 x j 2 0 = christoffel3 g0 x j 0 2 := christoffel3_symm hsym x j 2 0
    have hc12 : christoffel3 g0 x j 2 1 = christoffel3 g0 x j 1 2 := christoffel3_symm hsym x j 2 1
    simp only [Fin.sum_univ_three, h00, h11, h22, hanti 0 1, hanti 0 2, hanti 1 2,
      hc01, hc02, hc12]
    ring
  have hlin :
      (∑ i : Fin 3,
        ((∑ m : Fin 3, christoffel3 g0 x m i m) * nesterBiv3 g0 x i j r s +
          (-(∑ m : Fin 3, christoffel3 g0 x i i m * nesterBiv3 g0 x m j r s) -
           (∑ m : Fin 3, christoffel3 g0 x j i m * nesterBiv3 g0 x i m r s) -
           (spinConnMat3 g0 x i * nesterBiv3 g0 x i j -
             nesterBiv3 g0 x i j * spinConnMat3 g0 x i) r s))) =
      -∑ i : Fin 3,
        (spinConnMat3 g0 x i * nesterBiv3 g0 x i j -
          nesterBiv3 g0 x i j * spinConnMat3 g0 x i) r s := by
    simp only [Fin.sum_univ_three] at hchris1 hchris2 ⊢
    linarith
  rw [hlin]
  ring

lemma sum_cliffGamma3_anticomm_extrinsic
    {g0 k0 : Sym2Field3} {x : Vec3} (hk_sym : (k0 x).IsSymm) :
    ∑ i : Fin 3,
      (cliffGamma3 g0 x i * extrinsicConnMat3 g0 k0 x i +
       extrinsicConnMat3 g0 k0 x i * cliffGamma3 g0 x i) = 0 := by
  let K : Fin 3 → Fin 3 → ℝ := fun a c =>
    ∑ i : Fin 3, ∑ l : Fin 3, choleskyE g0 x a i * k0 x i l * choleskyE g0 x c l
  have hK_sym : ∀ a c : Fin 3, K c a = K a c := fun a c => by
    dsimp [K]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    have hk : k0 x l i = k0 x i l := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hk_sym i) l
    rw [hk]; ring
  have hexpand :
      (∑ i : Fin 3,
        (cliffGamma3 g0 x i * extrinsicConnMat3 g0 k0 x i +
         extrinsicConnMat3 g0 k0 x i * cliffGamma3 g0 x i)) =
      (1 / 2 : ℝ) • ∑ a : Fin 3, ∑ c : Fin 3,
        K a c • (cliffEa a * cliffBoost c + cliffBoost c * cliffEa a) := by
    unfold cliffGamma3 extrinsicConnMat3
    simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
    ext r s
    simp only [K, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [Fin.sum_univ_three]
    ring
  rw [hexpand]
  have hanti : ∀ a c : Fin 3, ∀ r s : Fin 8,
      (cliffEa a * cliffBoost c + cliffBoost c * cliffEa a) r s +
      (cliffEa c * cliffBoost a + cliffBoost a * cliffEa c) r s = 0 := fun a c r s => by
    have h := congrFun (congrFun (cliffEa_anticomm_cliffBoost_symm a c) r) s
    simpa [Matrix.add_apply] using h
  ext r s
  have h00 := congrArg (K 0 0 * ·) (hanti 0 0 r s)
  have h11 := congrArg (K 1 1 * ·) (hanti 1 1 r s)
  have h22 := congrArg (K 2 2 * ·) (hanti 2 2 r s)
  have h01 := congrArg (K 1 0 * ·) (hanti 0 1 r s)
  have h02 := congrArg (K 2 0 * ·) (hanti 0 2 r s)
  have h12 := congrArg (K 2 1 * ·) (hanti 1 2 r s)
  simp only [Matrix.add_apply, mul_add, mul_zero] at h00 h11 h22 h01 h02 h12
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.zero_apply, Matrix.add_apply, smul_eq_mul]
  simp only [Fin.sum_univ_three, hK_sym 1 0, hK_sym 2 0, hK_sym 2 1] at *
  linarith

lemma sum_nesterBiv3_anticomm_extrinsic
    {g0 k0 : Sym2Field3} {x : Vec3} (hk_sym : (k0 x).IsSymm) (j : Fin 3) :
    ∑ i : Fin 3,
      (extrinsicConnMat3 g0 k0 x i * nesterBiv3 g0 x i j +
       nesterBiv3 g0 x i j * extrinsicConnMat3 g0 k0 x i) = 0 := by
  let K : Fin 3 → Fin 3 → ℝ := fun a c =>
    ∑ i : Fin 3, ∑ l : Fin 3, choleskyE g0 x a i * k0 x i l * choleskyE g0 x c l
  have hK_sym : ∀ a c : Fin 3, K c a = K a c := fun a c => by
    dsimp [K]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    have hk : k0 x l i = k0 x i l := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hk_sym i) l
    rw [hk]; ring
  have hexpand :
      (∑ i : Fin 3,
        (extrinsicConnMat3 g0 k0 x i * nesterBiv3 g0 x i j +
         nesterBiv3 g0 x i j * extrinsicConnMat3 g0 k0 x i)) =
      (1 / 2 : ℝ) • ∑ b : Fin 3, choleskyE g0 x b j •
        ∑ a : Fin 3, ∑ c : Fin 3,
          K a c • (cliffBoost c * cliffBiv a b + cliffBiv a b * cliffBoost c) := by
    unfold nesterBiv3 extrinsicConnMat3
    simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
    ext r s
    simp only [K, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [Fin.sum_univ_three]
    ring
  rw [hexpand]
  have hinner_zero : ∀ b : Fin 3,
      (∑ a : Fin 3, ∑ c : Fin 3,
        K a c • (cliffBoost c * cliffBiv a b + cliffBiv a b * cliffBoost c)) = 0 := fun b => by
    have hanti : ∀ a c : Fin 3, ∀ r s : Fin 8,
        (cliffBoost c * cliffBiv a b + cliffBiv a b * cliffBoost c) r s +
        (cliffBoost a * cliffBiv c b + cliffBiv c b * cliffBoost a) r s = 0 := fun a c r s => by
      have h := congrFun (congrFun (cliffBoost_anticomm_cliffBiv_symm a c b) r) s
      simpa [Matrix.add_apply] using h
    ext r s
    have h00 := congrArg (K 0 0 * ·) (hanti 0 0 r s)
    have h11 := congrArg (K 1 1 * ·) (hanti 1 1 r s)
    have h22 := congrArg (K 2 2 * ·) (hanti 2 2 r s)
    have h01 := congrArg (K 1 0 * ·) (hanti 0 1 r s)
    have h02 := congrArg (K 2 0 * ·) (hanti 0 2 r s)
    have h12 := congrArg (K 2 1 * ·) (hanti 1 2 r s)
    simp only [Matrix.add_apply, mul_add, mul_zero] at h00 h11 h22 h01 h02 h12
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.zero_apply, Matrix.add_apply,
      smul_eq_mul]
    simp only [Fin.sum_univ_three, hK_sym 1 0, hK_sym 2 0, hK_sym 2 1] at *
    linarith
  simp_rw [hinner_zero, smul_zero, Finset.sum_const_zero, smul_zero]

lemma integral_cutoff_pderiv3 (i : Fin 3) {χ g : Vec3 → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hχ_cpt : HasCompactSupport χ) (hg : ContDiff ℝ 1 g) :
    (∫ x : Vec3, χ x * pderiv3 i g x) = -∫ x : Vec3, pderiv3 i χ x * g x := by
  have hdχ_cont : Continuous (pderiv3 i χ) := (contDiff_pderiv3 i hχ).continuous
  have hdg_cont : Continuous (pderiv3 i g) := (contDiff_pderiv3 i hg).continuous
  have hdχ_cpt : HasCompactSupport (pderiv3 i χ) := by
    refine HasCompactSupport.intro hχ_cpt.isCompact fun x hx => ?_
    have hzero_nhds : χ =ᶠ[nhds x] 0 := by
      rw [Filter.EventuallyEq, eventually_nhds_iff]
      exact ⟨(tsupport χ)ᶜ, fun y hy => image_eq_zero_of_notMem_tsupport hy,
        isOpen_compl_iff.mpr hχ_cpt.isCompact.isClosed, hx⟩
    simp [pderiv3, hzero_nhds.fderiv_eq]
  have hcpt1 : HasCompactSupport (fun x => pderiv3 i χ x * g x) :=
    HasCompactSupport.intro hdχ_cpt.isCompact fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]
  have hcpt2 : HasCompactSupport (fun x => χ x * pderiv3 i g x) :=
    HasCompactSupport.intro hχ_cpt.isCompact fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]
  have hcpt3 : HasCompactSupport (fun x => χ x * g x) :=
    HasCompactSupport.intro hχ_cpt.isCompact fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hdχ_cont.mul hg.continuous).integrable_of_hasCompactSupport hcpt1)
    ((hχ.continuous.mul hdg_cont).integrable_of_hasCompactSupport hcpt2)
    ((hχ.continuous.mul hg.continuous).integrable_of_hasCompactSupport hcpt3)
    (fun x _ => hχ.differentiable one_ne_zero x)
    (fun x _ => hg.differentiable one_ne_zero x)

lemma integral_pderiv3_eq_zero_of_hasCompactSupport (i : Fin 3) {g : Vec3 → ℝ}
    (hg : ContDiff ℝ 1 g) (hg_cpt : HasCompactSupport g) :
    (∫ x : Vec3, pderiv3 i g x) = 0 := by
  obtain ⟨R, hR_sub⟩ := hg_cpt.isCompact.isBounded.subset_ball (0 : Vec3)
  let M : ℝ := max R 1 + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let χ : Vec3 → ℝ := fun x => standardLPCutoff3 ((1 / M) • x)
  have hη := isLittlewoodPaleyCutoff3_standard
  have hχ_cd : ContDiff ℝ 1 χ :=
    (hη.contDiff.of_le (by simp)).comp (contDiff_id.const_smul (1 / M))
  have hχ_cpt : HasCompactSupport χ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) (2 * M)) fun x hx => ?_
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    apply hη.eq_zero_of_two_le
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / M), one_div_mul_eq_div]
    exact (le_div_iff₀ hM_pos).mpr (le_of_lt hx)
  have hχ_one : ∀ x ∈ Metric.ball (0 : Vec3) M, χ x = 1 := fun x hx => by
    simp only [Metric.mem_ball, dist_zero_right] at hx
    apply hη.eq_one_of_le_one
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / M), one_div_mul_eq_div]
    exact (div_le_one hM_pos).mpr (le_of_lt hx)
  have hsub_ball : tsupport g ⊆ Metric.ball (0 : Vec3) M := fun x hx => by
    have hxR : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR_sub hx
    have hRM : R < M := by dsimp [M]; linarith [le_max_left R 1]
    simpa [Metric.mem_ball, dist_zero_right] using lt_trans hxR hRM
  have hlhs : (∫ x : Vec3, χ x * pderiv3 i g x) = ∫ x : Vec3, pderiv3 i g x := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Metric.ball (0 : Vec3) M
    · simp [hχ_one x hx]
    · have hnot : x ∉ tsupport g := fun h => hx (hsub_ball h)
      have hzero_nhds : g =ᶠ[nhds x] 0 := by
        rw [Filter.EventuallyEq, eventually_nhds_iff]
        exact ⟨(tsupport g)ᶜ, fun y hy => image_eq_zero_of_notMem_tsupport hy,
          isOpen_compl_iff.mpr hg_cpt.isCompact.isClosed, hnot⟩
      simp [pderiv3, hzero_nhds.fderiv_eq]
  have hrhs : (∫ x : Vec3, pderiv3 i χ x * g x) = 0 := by
    have hzero : ∀ x : Vec3, pderiv3 i χ x * g x = 0 := fun x => by
      by_cases hx : x ∈ tsupport g
      · have hball : Metric.ball (0 : Vec3) M ∈ nhds x :=
          Metric.isOpen_ball.mem_nhds (hsub_ball hx)
        have hone_nhds : χ =ᶠ[nhds x] (fun _ => (1 : ℝ)) := by
          filter_upwards [hball] with y hy using hχ_one y hy
        have hd0 : pderiv3 i χ x = 0 := by
          simp [pderiv3, hone_nhds.fderiv_eq]
        simp [hd0]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    simp [hzero]
  linarith [integral_cutoff_pderiv3 i hχ_cd hχ_cpt hg]

/-- Exact pointwise formal self-adjointness divergence identity for `senWittenDirac3` (without any
maximal-slicing hypothesis `tr_{g₀} k₀ = 0`). -/
theorem senWittenDirac3_pointwise_ibp
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hpos : IsRiemannianMetric3 g0 Set.univ)
    (hk_sym : IsSym2Tensor3 k0 Set.univ)
    {u v : SpinorField3}
    (hu : ∀ r : Fin 8, ContDiff ℝ 1 (fun x => u x r))
    (hv : ∀ r : Fin 8, ContDiff ℝ 1 (fun x => v x r))
    (x : Vec3) :
    (∑ i : Fin 3,
      pderiv3 i (fun y => volForm3 g0 y * dotProduct (u y) ((cliffGamma3 g0 y i).mulVec (v y))) x) =
    volForm3 g0 x *
      (dotProduct (u x) (senWittenDirac3 g0 k0 v x) -
       dotProduct (senWittenDirac3 g0 k0 u x) (v x)) := by
  obtain ⟨_, hc_E, hc_vol, _, _⟩ := contDiff_cholesky_all hg_smooth hpos
  have hdiff_u : ∀ r : Fin 8, DifferentiableAt ℝ (fun y => u y r) x :=
    fun r => (hu r).differentiable one_ne_zero x
  have hdiff_v : ∀ r : Fin 8, DifferentiableAt ℝ (fun y => v y r) x :=
    fun r => (hv r).differentiable one_ne_zero x
  have hdiff_vg : ∀ (i : Fin 3) (r s : Fin 8),
      DifferentiableAt ℝ (fun y => volForm3 g0 y * cliffGamma3 g0 y i r s) x := by
    intro i r s
    refine (hc_vol.differentiable (by norm_num) x).fun_mul ?_
    have hfn : (fun y => cliffGamma3 g0 y i r s) =
        fun y => ∑ a : Fin 3, choleskyE g0 y a i * cliffEa a r s := by
      ext y; simp [cliffGamma3, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hfn]
    exact DifferentiableAt.fun_sum fun a _ =>
      ((hc_E a i).differentiable (by norm_num) x).mul_const _
  -- Expand `∑_i ∂_i (∑_{r,s} (volForm3 * γ^i_{rs}) u_r v_s)`
  have hlhs :
      (∑ i : Fin 3,
        pderiv3 i (fun y => volForm3 g0 y * dotProduct (u y) ((cliffGamma3 g0 y i).mulVec (v y))) x) =
      ∑ r : Fin 8, ∑ s : Fin 8,
        ((∑ i : Fin 3, pderiv3 i (fun y => volForm3 g0 y * cliffGamma3 g0 y i r s) x) *
          u x r * v x s +
         volForm3 g0 x *
          ∑ i : Fin 3, cliffGamma3 g0 x i r s *
            (pderiv3 i (fun y => u y r) x * v x s + u x r * pderiv3 i (fun y => v y s) x)) := by
    have hfn : ∀ i : Fin 3,
        (fun y => volForm3 g0 y * dotProduct (u y) ((cliffGamma3 g0 y i).mulVec (v y))) =
        fun y => ∑ r : Fin 8, ∑ s : Fin 8,
          (volForm3 g0 y * cliffGamma3 g0 y i r s) * (u y r * v y s) := by
      intro i; ext y
      simp only [dotProduct, Matrix.mulVec]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring
    simp_rw [hfn]
    have hp_each : ∀ i : Fin 3,
        pderiv3 i (fun y => ∑ r : Fin 8, ∑ s : Fin 8,
          (volForm3 g0 y * cliffGamma3 g0 y i r s) * (u y r * v y s)) x =
        ∑ r : Fin 8, ∑ s : Fin 8,
          (pderiv3 i (fun y => volForm3 g0 y * cliffGamma3 g0 y i r s) x * (u x r * v x s) +
           (volForm3 g0 x * cliffGamma3 g0 x i r s) *
             (pderiv3 i (fun y => u y r) x * v x s + u x r * pderiv3 i (fun y => v y s) x)) := by
      intro i
      rw [pderiv3_sum i Finset.univ (fun r _ => DifferentiableAt.fun_sum fun s _ =>
        (hdiff_vg i r s).fun_mul ((hdiff_u r).fun_mul (hdiff_v s)))]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [pderiv3_sum i Finset.univ (fun s _ =>
        (hdiff_vg i r s).fun_mul ((hdiff_u r).fun_mul (hdiff_v s)))]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [pderiv3_mul i (hdiff_vg i r s) ((hdiff_u r).fun_mul (hdiff_v s)),
          pderiv3_mul i (hdiff_u r) (hdiff_v s)]
    simp_rw [hp_each]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Fin.sum_univ_three]
    ring
  rw [hlhs]
  simp_rw [sum_pderiv3_volForm3_cliffGamma3 hg_smooth hpos x]
  -- Now compare with `volForm3 * (uᵀ 𝒟̂ v - (𝒟̂ u)ᵀ v)` using `γ^iᵀ = -γ^i`, `A_iᵀ = -A_i`, `B_iᵀ = B_i`,
  -- and `∑_i (γ^i B_i + B_i γ^i) = 0`!
  have hB_anti := sum_cliffGamma3_anticomm_extrinsic (g0 := g0) (hk_sym x (Set.mem_univ x))
  have hgam_tr : ∀ (i : Fin 3) (r s : Fin 8),
      cliffGamma3 g0 x i s r = -cliffGamma3 g0 x i r s := fun i r s => by
    have h := congrFun (congrFun (cliffGamma3_transpose g0 x i) r) s
    simpa [Matrix.transpose_apply] using h
  have hA_tr : ∀ (i : Fin 3) (r s : Fin 8),
      spinConnMat3 g0 x i s r = -spinConnMat3 g0 x i r s := fun i r s => by
    have h := congrFun (congrFun (spinConnMat3_transpose g0 x i) r) s
    simpa [Matrix.transpose_apply] using h
  have hB_tr : ∀ (i : Fin 3) (r s : Fin 8),
      extrinsicConnMat3 g0 k0 x i s r = extrinsicConnMat3 g0 k0 x i r s := fun i r s => by
    have h := congrFun (congrFun (extrinsicConnMat3_transpose g0 k0 x i) r) s
    simpa [Matrix.transpose_apply] using h
  -- Rewrite the algebraic zero matrix term `uᵀ (∑_i (γ^i B_i + B_i γ^i)) v = 0`
  have hB_quad_zero :
      dotProduct (u x)
        ((∑ i : Fin 3,
          (cliffGamma3 g0 x i * extrinsicConnMat3 g0 k0 x i +
           extrinsicConnMat3 g0 k0 x i * cliffGamma3 g0 x i)).mulVec (v x)) = 0 := by
    rw [hB_anti, Matrix.zero_mulVec, dotProduct_zero]
  unfold senWittenDirac3 senWittenCov3 pderivSpinor3 senWittenConnMat3 at *
  -- Convert everything cleanly via `dotProduct` / `mulVec` matrix transpose identities
  have hDu_v :
      dotProduct
        (∑ i : Fin 3, (cliffGamma3 g0 x i).mulVec
          ((fun r => pderiv3 i (fun y => u y r) x) +
           (spinConnMat3 g0 x i + extrinsicConnMat3 g0 k0 x i).mulVec (u x)))
        (v x) =
      -∑ i : Fin 3,
        (dotProduct (fun r => pderiv3 i (fun y => u y r) x) ((cliffGamma3 g0 x i).mulVec (v x)) -
         dotProduct (u x) ((spinConnMat3 g0 x i * cliffGamma3 g0 x i).mulVec (v x)) +
         dotProduct (u x) ((extrinsicConnMat3 g0 k0 x i * cliffGamma3 g0 x i).mulVec (v x))) := by
    have hstep : ∀ i : Fin 3,
        dotProduct
          ((cliffGamma3 g0 x i).mulVec
            ((fun r => pderiv3 i (fun y => u y r) x) +
             (spinConnMat3 g0 x i + extrinsicConnMat3 g0 k0 x i).mulVec (u x)))
          (v x) =
        -(dotProduct (fun r => pderiv3 i (fun y => u y r) x) ((cliffGamma3 g0 x i).mulVec (v x)) -
          dotProduct (u x) ((spinConnMat3 g0 x i * cliffGamma3 g0 x i).mulVec (v x)) +
          dotProduct (u x) ((extrinsicConnMat3 g0 k0 x i * cliffGamma3 g0 x i).mulVec (v x))) := by
      intro i
      rw [dotProduct_mulVec_left, cliffGamma3_transpose, Matrix.neg_mulVec, dotProduct_neg,
        add_dotProduct, Matrix.add_mulVec, add_dotProduct,
        dotProduct_mulVec_left, spinConnMat3_transpose, Matrix.neg_mulVec, dotProduct_neg,
        Matrix.mulVec_mulVec,
        dotProduct_mulVec_left, extrinsicConnMat3_transpose, Matrix.mulVec_mulVec]
      ring
    simp only [sum_dotProduct, hstep, Finset.sum_neg_distrib]
  rw [hDu_v]
  -- Express both LHS and RHS as `volForm3 * (...)` and match term-by-term!
  have hlhs_dp :
      (∑ r : Fin 8, ∑ s : Fin 8,
        ((-volForm3 g0 x *
          ∑ i : Fin 3,
            (spinConnMat3 g0 x i * cliffGamma3 g0 x i -
              cliffGamma3 g0 x i * spinConnMat3 g0 x i) r s) * u x r * v x s +
         volForm3 g0 x *
          ∑ i : Fin 3, cliffGamma3 g0 x i r s *
            (pderiv3 i (fun y => u y r) x * v x s + u x r * pderiv3 i (fun y => v y s) x))) =
      volForm3 g0 x *
        ∑ i : Fin 3,
          (-dotProduct (u x)
              (((spinConnMat3 g0 x i * cliffGamma3 g0 x i -
                 cliffGamma3 g0 x i * spinConnMat3 g0 x i)).mulVec (v x)) +
           dotProduct (fun r => pderiv3 i (fun y => u y r) x) ((cliffGamma3 g0 x i).mulVec (v x)) +
           dotProduct (u x) ((cliffGamma3 g0 x i).mulVec (fun s => pderiv3 i (fun y => v y s) x))) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply]
    calc _ = volForm3 g0 x *
          ∑ r : Fin 8, ∑ s : Fin 8, ∑ i : Fin 3,
            (-((spinConnMat3 g0 x i * cliffGamma3 g0 x i) r s -
               (cliffGamma3 g0 x i * spinConnMat3 g0 x i) r s) * u x r * v x s +
             cliffGamma3 g0 x i r s *
               (pderiv3 i (fun y => u y r) x * v x s + u x r * pderiv3 i (fun y => v y s) x)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [Fin.sum_univ_three]; ring
      _ = _ := by
          congr 1
          rw [Finset.sum_comm]
          trans (∑ s : Fin 8, ∑ i : Fin 3, ∑ r : Fin 8,
            (-((spinConnMat3 g0 x i * cliffGamma3 g0 x i) r s -
               (cliffGamma3 g0 x i * spinConnMat3 g0 x i) r s) * u x r * v x s +
             cliffGamma3 g0 x i r s *
               (pderiv3 i (fun y => u y r) x * v x s + u x r * pderiv3 i (fun y => v y s) x)))
          · refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          simp_rw [Finset.sum_add_distrib]
          have h1 :
              (∑ r : Fin 8, ∑ s : Fin 8,
                -((spinConnMat3 g0 x i * cliffGamma3 g0 x i) r s -
                  (cliffGamma3 g0 x i * spinConnMat3 g0 x i) r s) * u x r * v x s) =
              -∑ r : Fin 8,
                u x r * ∑ s : Fin 8,
                  ((spinConnMat3 g0 x i * cliffGamma3 g0 x i) r s -
                    (cliffGamma3 g0 x i * spinConnMat3 g0 x i) r s) * v x s := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun s _ => by ring
          have h2 :
              (∑ r : Fin 8, ∑ s : Fin 8,
                cliffGamma3 g0 x i r s *
                  (pderiv3 i (fun y => u y r) x * v x s + u x r * pderiv3 i (fun y => v y s) x)) =
              (∑ r : Fin 8,
                pderiv3 i (fun y => u y r) x * ∑ s : Fin 8, cliffGamma3 g0 x i r s * v x s) +
              (∑ r : Fin 8,
                u x r * ∑ s : Fin 8, cliffGamma3 g0 x i r s * pderiv3 i (fun y => v y s) x) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun s _ => by ring
          linarith
  rw [hlhs_dp]
  -- Expand `dotProduct (u x) (∑ i, γ^i (∂_i v + (A_i + B_i) v))` on the RHS and use `hB_quad_zero`
  have hrhs_uDv :
      dotProduct (u x)
        (∑ i : Fin 3, (cliffGamma3 g0 x i).mulVec
          ((fun r => pderiv3 i (fun y => v y r) x) +
           (spinConnMat3 g0 x i + extrinsicConnMat3 g0 k0 x i).mulVec (v x))) =
      ∑ i : Fin 3,
        (dotProduct (u x) ((cliffGamma3 g0 x i).mulVec (fun s => pderiv3 i (fun y => v y s) x)) +
         dotProduct (u x) ((cliffGamma3 g0 x i * spinConnMat3 g0 x i).mulVec (v x)) +
         dotProduct (u x) ((cliffGamma3 g0 x i * extrinsicConnMat3 g0 k0 x i).mulVec (v x))) := by
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_add, dotProduct_add, Matrix.add_mulVec, Matrix.mulVec_add, dotProduct_add,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, add_assoc]
  rw [hrhs_uDv]
  have hB_sum :
      (∑ i : Fin 3,
        (dotProduct (u x) ((cliffGamma3 g0 x i * extrinsicConnMat3 g0 k0 x i).mulVec (v x)) +
         dotProduct (u x) ((extrinsicConnMat3 g0 k0 x i * cliffGamma3 g0 x i).mulVec (v x)))) = 0 := by
    rw [← hB_quad_zero, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [Matrix.add_mulVec, dotProduct_add]
  have hA_sub : ∀ i : Fin 3,
      dotProduct (u x)
        (((spinConnMat3 g0 x i * cliffGamma3 g0 x i -
           cliffGamma3 g0 x i * spinConnMat3 g0 x i)).mulVec (v x)) =
      dotProduct (u x) ((spinConnMat3 g0 x i * cliffGamma3 g0 x i).mulVec (v x)) -
      dotProduct (u x) ((cliffGamma3 g0 x i * spinConnMat3 g0 x i).mulVec (v x)) := fun i => by
    rw [Matrix.sub_mulVec, dotProduct_sub]
  simp_rw [hA_sub]
  congr 1
  simp only [Fin.sum_univ_three] at hB_sum ⊢
  linarith [hB_sum]

/-- Integral formal self-adjointness of `senWittenDirac3` on `L²(ℝ³, volForm3 dx; ℝ⁸)` whenever
either `u` or `v` is `C¹` with compact support (requiring no maximal-slicing assumption). -/
theorem senWittenDirac3_integral_selfAdjoint
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_cont : ∀ i j : Fin 3, Continuous (fun x => k0 x i j))
    (hpos : IsRiemannianMetric3 g0 Set.univ)
    (hk_sym : IsSym2Tensor3 k0 Set.univ)
    {u v : SpinorField3}
    (hu : ∀ r : Fin 8, ContDiff ℝ 1 (fun x => u x r))
    (hv : ∀ r : Fin 8, ContDiff ℝ 1 (fun x => v x r))
    (hcpt : (∀ r : Fin 8, HasCompactSupport (fun x => u x r)) ∨
            (∀ r : Fin 8, HasCompactSupport (fun x => v x r))) :
    (∫ x : Vec3, volForm3 g0 x * dotProduct (u x) (senWittenDirac3 g0 k0 v x)) =
      ∫ x : Vec3, volForm3 g0 x * dotProduct (senWittenDirac3 g0 k0 u x) (v x) := by
  obtain ⟨_, hc_E, hc_vol, _, _⟩ := contDiff_cholesky_all hg_smooth hpos
  obtain ⟨hc_omega, _, _, _, _, _, _, _⟩ := spinConn3_and_curv3_identities hg_smooth hpos
  let F : Fin 3 → Vec3 → ℝ := fun i y =>
    volForm3 g0 y * dotProduct (u y) ((cliffGamma3 g0 y i).mulVec (v y))
  have hF_cd : ∀ i : Fin 3, ContDiff ℝ 1 (F i) := fun i => by
    refine (hc_vol.of_le (by norm_num)).mul ?_
    have hfn : (fun y => dotProduct (u y) ((cliffGamma3 g0 y i).mulVec (v y))) =
        fun y => ∑ r : Fin 8, u y r *
          ∑ s : Fin 8, (∑ a : Fin 3, choleskyE g0 y a i * cliffEa a r s) * v y s := by
      ext y; simp [dotProduct, Matrix.mulVec, cliffGamma3, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul]
    rw [hfn]
    exact ContDiff.sum fun r _ => (hu r).mul (ContDiff.sum fun s _ =>
      (ContDiff.sum fun a _ => ((hc_E a i).of_le (by norm_num)).mul contDiff_const).mul (hv s))
  have hcont_D : ∀ {w : SpinorField3},
      (∀ r : Fin 8, ContDiff ℝ 1 (fun x => w x r)) →
      ∀ r : Fin 8, Continuous (fun x => senWittenDirac3 g0 k0 w x r) := by
    intro w hw r
    unfold senWittenDirac3 senWittenCov3 pderivSpinor3 senWittenConnMat3
      spinConnMat3 extrinsicConnMat3 cliffGamma3
    simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun s _ =>
      (continuous_finsetSum _ fun a _ => ((hc_E a i).continuous.mul continuous_const)).mul ?_
    refine (contDiff_pderiv3 i (hw s)).continuous.add (continuous_finsetSum _ fun q _ =>
      Continuous.mul ?_ (hw q).continuous)
    refine (continuous_const.mul (continuous_finsetSum _ fun c _ =>
      continuous_finsetSum _ fun d _ => (hc_omega i c d).continuous.mul continuous_const)).add ?_
    exact continuous_const.mul (continuous_finsetSum _ fun c _ =>
      (continuous_finsetSum _ fun l _ => (hk_cont i l).mul (hc_E c l).continuous).mul
        continuous_const)
  have hvanish_D : ∀ {w : SpinorField3} {K : Set Vec3},
      IsClosed K → (∀ x ∉ K, w x = 0) →
      ∀ x ∉ K, senWittenDirac3 g0 k0 w x = 0 := by
    intro w K hK_closed hw0 x hx
    have hzero_nhds : ∀ r : Fin 8, (fun y => w y r) =ᶠ[nhds x] 0 := fun r => by
      rw [Filter.EventuallyEq, eventually_nhds_iff]
      exact ⟨Kᶜ, fun y hy => congrFun (hw0 y hy) r, isOpen_compl_iff.mpr hK_closed, hx⟩
    have hpd0 : ∀ (i : Fin 3) (r : Fin 8), pderiv3 i (fun y => w y r) x = 0 := fun i r => by
      simp [pderiv3, (hzero_nhds r).fderiv_eq]
    have hcov0 : ∀ i : Fin 3, senWittenCov3 g0 k0 w x i = 0 := fun i => by
      unfold senWittenCov3 pderivSpinor3
      ext r; simp [hpd0 i r, hw0 x hx]
    unfold senWittenDirac3
    simp [hcov0]
  have ⟨hF_cpt, hint_L, hint_R⟩ :
      (∀ i : Fin 3, HasCompactSupport (F i)) ∧
      Integrable (fun x => volForm3 g0 x * dotProduct (u x) (senWittenDirac3 g0 k0 v x)) ∧
      Integrable (fun x => volForm3 g0 x * dotProduct (senWittenDirac3 g0 k0 u x) (v x)) := by
    have hcont_L : Continuous (fun x =>
        volForm3 g0 x * dotProduct (u x) (senWittenDirac3 g0 k0 v x)) :=
      hc_vol.continuous.mul (continuous_finsetSum _ fun r _ =>
        (hu r).continuous.mul (hcont_D hv r))
    have hcont_R : Continuous (fun x =>
        volForm3 g0 x * dotProduct (senWittenDirac3 g0 k0 u x) (v x)) :=
      hc_vol.continuous.mul (continuous_finsetSum _ fun r _ =>
        (hcont_D hu r).mul (hv r).continuous)
    rcases hcpt with hu_cpt | hv_cpt
    · let K : Set Vec3 := ⋃ r : Fin 8, tsupport fun x => u x r
      have hK : IsCompact K := isCompact_iUnion fun r => (hu_cpt r).isCompact
      have hu0 : ∀ x ∉ K, u x = 0 := fun x hx => by
        simp only [K, Set.mem_iUnion, not_exists] at hx
        ext r; exact image_eq_zero_of_notMem_tsupport (f := fun y => u y r) (hx r)
      have hDu0 : ∀ x ∉ K, senWittenDirac3 g0 k0 u x = 0 := hvanish_D hK.isClosed hu0
      refine ⟨fun i => HasCompactSupport.intro hK fun x hx => by simp [F, hu0 x hx],
        hcont_L.integrable_of_hasCompactSupport
          (HasCompactSupport.intro hK fun x hx => by simp [hu0 x hx]),
        hcont_R.integrable_of_hasCompactSupport
          (HasCompactSupport.intro hK fun x hx => by simp [hDu0 x hx])⟩
    · let K : Set Vec3 := ⋃ r : Fin 8, tsupport fun x => v x r
      have hK : IsCompact K := isCompact_iUnion fun r => (hv_cpt r).isCompact
      have hv0 : ∀ x ∉ K, v x = 0 := fun x hx => by
        simp only [K, Set.mem_iUnion, not_exists] at hx
        ext r; exact image_eq_zero_of_notMem_tsupport (f := fun y => v y r) (hx r)
      have hDv0 : ∀ x ∉ K, senWittenDirac3 g0 k0 v x = 0 := hvanish_D hK.isClosed hv0
      refine ⟨fun i => HasCompactSupport.intro hK fun x hx => by simp [F, hv0 x hx],
        hcont_L.integrable_of_hasCompactSupport
          (HasCompactSupport.intro hK fun x hx => by simp [hDv0 x hx]),
        hcont_R.integrable_of_hasCompactSupport
          (HasCompactSupport.intro hK fun x hx => by simp [hv0 x hx])⟩
  have hdiff_int :
      (∫ x : Vec3,
        volForm3 g0 x *
          (dotProduct (u x) (senWittenDirac3 g0 k0 v x) -
           dotProduct (senWittenDirac3 g0 k0 u x) (v x))) = 0 := by
    have hibp : ∀ x : Vec3,
        volForm3 g0 x *
          (dotProduct (u x) (senWittenDirac3 g0 k0 v x) -
           dotProduct (senWittenDirac3 g0 k0 u x) (v x)) =
        ∑ i : Fin 3, pderiv3 i (F i) x := fun x =>
      (senWittenDirac3_pointwise_ibp hg_smooth hpos hk_sym hu hv x).symm
    have hint_F : ∀ i : Fin 3, Integrable (pderiv3 i (F i)) := fun i => by
      refine (contDiff_pderiv3 i (hF_cd i)).continuous.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.intro (hF_cpt i).isCompact fun x hx => ?_
      have hzero_nhds : F i =ᶠ[nhds x] 0 := by
        rw [Filter.EventuallyEq, eventually_nhds_iff]
        exact ⟨(tsupport (F i))ᶜ, fun y hy => image_eq_zero_of_notMem_tsupport hy,
          isOpen_compl_iff.mpr (hF_cpt i).isCompact.isClosed, hx⟩
      simp [pderiv3, hzero_nhds.fderiv_eq]
    simp_rw [hibp]
    rw [integral_finsetSum Finset.univ (fun i _ => hint_F i)]
    simp [fun i => integral_pderiv3_eq_zero_of_hasCompactSupport i (hF_cd i) (hF_cpt i)]
  have hsub :
      (∫ x : Vec3, volForm3 g0 x * dotProduct (u x) (senWittenDirac3 g0 k0 v x)) -
      (∫ x : Vec3, volForm3 g0 x * dotProduct (senWittenDirac3 g0 k0 u x) (v x)) =
      ∫ x : Vec3,
        volForm3 g0 x *
          (dotProduct (u x) (senWittenDirac3 g0 k0 v x) -
           dotProduct (senWittenDirac3 g0 k0 u x) (v x)) := by
    rw [← integral_sub hint_L hint_R]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  linarith

/-! ### 4. Exact spacetime Nester–Witten divergence and integral identities -/

lemma nester_kinetic_diff
    {g0 k0 : Sym2Field3} {x : Vec3} (hpos : (g0 x).PosDef) (ψ : SpinorField3) :
    (∑ a : Fin 3, dotProduct (senWittenFrameCov3 g0 k0 ψ x a) (senWittenFrameCov3 g0 k0 ψ x a)) -
      dotProduct (senWittenDirac3 g0 k0 ψ x) (senWittenDirac3 g0 k0 ψ x) =
    ∑ i : Fin 3, ∑ j : Fin 3,
      dotProduct (senWittenCov3 g0 k0 ψ x i)
        ((nesterBiv3 g0 x i j).mulVec (senWittenCov3 g0 k0 ψ x j)) := by
  have hETE := (cholesky_algebraic_identities hpos).2.2.2.2.2.2.2.2.1
  have hinv : ∀ i j : Fin 3,
      (∑ a : Fin 3, choleskyE g0 x a i * choleskyE g0 x a j) = (g0 x)⁻¹ i j := fun i j => by
    have h := congrFun (congrFun hETE i) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using h
  let w : Fin 3 → Spinor8 := fun i => senWittenCov3 g0 k0 ψ x i
  have hframe :
      (∑ a : Fin 3, dotProduct (senWittenFrameCov3 g0 k0 ψ x a) (senWittenFrameCov3 g0 k0 ψ x a)) =
      ∑ i : Fin 3, ∑ j : Fin 3, (g0 x)⁻¹ i j * dotProduct (w i) (w j) := by
    unfold senWittenFrameCov3
    calc (∑ a : Fin 3, dotProduct (∑ i : Fin 3, choleskyE g0 x a i • w i)
            (∑ j : Fin 3, choleskyE g0 x a j • w j))
        = ∑ a : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
            (choleskyE g0 x a i * choleskyE g0 x a j) * dotProduct (w i) (w j) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [sum_dotProduct]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [dotProduct_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          ring
      _ = ∑ i : Fin 3, ∑ j : Fin 3,
            (∑ a : Fin 3, choleskyE g0 x a i * choleskyE g0 x a j) * dotProduct (w i) (w j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ i : Fin 3, ∑ j : Fin 3, (g0 x)⁻¹ i j * dotProduct (w i) (w j) := by
          simp_rw [hinv]
  have hdirac :
      dotProduct (senWittenDirac3 g0 k0 ψ x) (senWittenDirac3 g0 k0 ψ x) =
      (∑ i : Fin 3, ∑ j : Fin 3, (g0 x)⁻¹ i j * dotProduct (w i) (w j)) -
      (∑ i : Fin 3, ∑ j : Fin 3, dotProduct (w i) ((nesterBiv3 g0 x i j).mulVec (w j))) := by
    unfold senWittenDirac3
    change dotProduct (∑ i : Fin 3, (cliffGamma3 g0 x i).mulVec (w i))
      (∑ j : Fin 3, (cliffGamma3 g0 x j).mulVec (w j)) = _
    rw [sum_dotProduct]
    have hstep : ∀ i : Fin 3,
        dotProduct ((cliffGamma3 g0 x i).mulVec (w i))
          (∑ j : Fin 3, (cliffGamma3 g0 x j).mulVec (w j)) =
        ∑ j : Fin 3,
          ((g0 x)⁻¹ i j * dotProduct (w i) (w j) -
           dotProduct (w i) ((nesterBiv3 g0 x i j).mulVec (w j))) := fun i => by
      rw [dotProduct_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have htr_prod :
          dotProduct ((cliffGamma3 g0 x i).mulVec (w i)) ((cliffGamma3 g0 x j).mulVec (w j)) =
          dotProduct (w i) (((cliffGamma3 g0 x i)ᵀ * cliffGamma3 g0 x j).mulVec (w j)) := by
        calc dotProduct ((cliffGamma3 g0 x i).mulVec (w i)) ((cliffGamma3 g0 x j).mulVec (w j))
            = dotProduct ((cliffGamma3 g0 x j).mulVec (w j)) ((cliffGamma3 g0 x i).mulVec (w i)) :=
              dotProduct_comm _ _
          _ = dotProduct ((cliffGamma3 g0 x i)ᵀ.mulVec ((cliffGamma3 g0 x j).mulVec (w j))) (w i) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          _ = dotProduct (w i) (((cliffGamma3 g0 x i)ᵀ * cliffGamma3 g0 x j).mulVec (w j)) := by
              rw [dotProduct_comm, Matrix.mulVec_mulVec]
      rw [htr_prod, cliffGamma3_transpose, Matrix.neg_mul, Matrix.neg_mulVec, dotProduct_neg,
        cliffGamma3_mul_cliffGamma3 hpos i j, Matrix.add_mulVec, dotProduct_add,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      ring
    simp_rw [hstep, Finset.sum_sub_distrib]
  change (∑ a : Fin 3, dotProduct (senWittenFrameCov3 g0 k0 ψ x a)
      (senWittenFrameCov3 g0 k0 ψ x a)) -
    dotProduct (senWittenDirac3 g0 k0 ψ x) (senWittenDirac3 g0 k0 ψ x) =
    ∑ i : Fin 3, ∑ j : Fin 3, dotProduct (w i) ((nesterBiv3 g0 x i j).mulVec (w j))
  rw [hframe, hdirac]
  ring

lemma pderiv3_invMetric_eq_christoffel3
    {g0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hpos : IsRiemannianMetric3 g0 Set.univ)
    (x : Vec3) (j i l : Fin 3) :
    pderiv3 j (fun y => (g0 y)⁻¹ i l) x =
      -(∑ m : Fin 3, (g0 x)⁻¹ m l * christoffel3 g0 x i j m +
        ∑ m : Fin 3, (g0 x)⁻¹ i m * christoffel3 g0 x l j m) := by
  obtain ⟨_, hc_E, _, _, _⟩ := contDiff_cholesky_all hg_smooth hpos
  obtain ⟨_, homega_anti, hdE_tr, _, _, _, _, _⟩ := spinConn3_and_curv3_identities hg_smooth hpos
  have hdiff_E : ∀ a p : Fin 3, DifferentiableAt ℝ (fun y => choleskyE g0 y a p) x :=
    fun a p => (hc_E a p).differentiable (by norm_num) x
  have hinv_fn : (fun y => (g0 y)⁻¹ i l) =
      fun y => ∑ a : Fin 3, choleskyE g0 y a i * choleskyE g0 y a l := by
    ext y
    have hETE := (cholesky_algebraic_identities (hpos y (Set.mem_univ y))).2.2.2.2.2.2.2.2.1
    have h := congrFun (congrFun hETE i) l
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using h.symm
  rw [hinv_fn, pderiv3_sum j Finset.univ (fun a _ => (hdiff_E a i).fun_mul (hdiff_E a l))]
  have hstep : ∀ a : Fin 3,
      pderiv3 j (fun y => choleskyE g0 y a i * choleskyE g0 y a l) x =
        ((∑ c : Fin 3, spinConn3 g0 x j c a * choleskyE g0 x c i) -
         (∑ m : Fin 3, christoffel3 g0 x i j m * choleskyE g0 x a m)) * choleskyE g0 x a l +
        choleskyE g0 x a i *
        ((∑ c : Fin 3, spinConn3 g0 x j c a * choleskyE g0 x c l) -
         (∑ m : Fin 3, christoffel3 g0 x l j m * choleskyE g0 x a m)) := fun a => by
    rw [pderiv3_mul j (hdiff_E a i) (hdiff_E a l),
        eq_sub_of_add_eq (hdE_tr x j a i), eq_sub_of_add_eq (hdE_tr x j a l)]
  simp_rw [hstep]
  have hETE := (cholesky_algebraic_identities (hpos x (Set.mem_univ x))).2.2.2.2.2.2.2.2.1
  have hinv_x : ∀ p q : Fin 3,
      (g0 x)⁻¹ p q = ∑ a : Fin 3, choleskyE g0 x a p * choleskyE g0 x a q := fun p q => by
    have h := congrFun (congrFun hETE p) q
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using h.symm
  simp_rw [hinv_x]
  have h01 : spinConn3 g0 x j 0 1 = -spinConn3 g0 x j 1 0 := homega_anti x j 0 1
  have h02 : spinConn3 g0 x j 0 2 = -spinConn3 g0 x j 2 0 := homega_anti x j 0 2
  have h12 : spinConn3 g0 x j 1 2 = -spinConn3 g0 x j 2 1 := homega_anti x j 1 2
  have h00 : spinConn3 g0 x j 0 0 = 0 := by linarith [homega_anti x j 0 0]
  have h11 : spinConn3 g0 x j 1 1 = 0 := by linarith [homega_anti x j 1 1]
  have h22 : spinConn3 g0 x j 2 2 = 0 := by linarith [homega_anti x j 2 2]
  simp only [Fin.sum_univ_three, h01, h02, h12, h00, h11, h22]
  ring

/-- Entrywise coordinate partial derivative `∂_i M(x)` of an `8 × 8` matrix field on `ℝ³`. -/
def pderivMat8_3 (i : Fin 3) (M : Vec3 → Matrix (Fin 8) (Fin 8) ℝ) (x : Vec3) :
    Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun r s => pderiv3 i (fun y => M y r s) x

/-- Curvature `2`-form matrix `F_{ij}(x) = ∂_i M_j - ∂_j M_i + [M_i, M_j]` of `senWittenConnMat3`. -/
def senWittenCurvMat3 (g0 k0 : Sym2Field3) (x : Vec3) (i j : Fin 3) :
    Matrix (Fin 8) (Fin 8) ℝ :=
  pderivMat8_3 i (fun y => senWittenConnMat3 g0 k0 y j) x -
  pderivMat8_3 j (fun y => senWittenConnMat3 g0 k0 y i) x +
  (senWittenConnMat3 g0 k0 x i * senWittenConnMat3 g0 k0 x j -
   senWittenConnMat3 g0 k0 x j * senWittenConnMat3 g0 k0 x i)

lemma senWittenCurvMat3_antisymm (g0 k0 : Sym2Field3) (x : Vec3) (i j : Fin 3) :
    senWittenCurvMat3 g0 k0 x j i = -senWittenCurvMat3 g0 k0 x i j := by
  unfold senWittenCurvMat3
  ext r s
  simp [Matrix.add_apply, Matrix.sub_apply]
  ring

lemma spinConnMat3_curv_eq_spinCurv3
    {g0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hpos : IsRiemannianMetric3 g0 Set.univ)
    (x : Vec3) (i j : Fin 3) :
    pderivMat8_3 i (fun y => spinConnMat3 g0 y j) x -
      pderivMat8_3 j (fun y => spinConnMat3 g0 y i) x +
      (spinConnMat3 g0 x i * spinConnMat3 g0 x j -
       spinConnMat3 g0 x j * spinConnMat3 g0 x i) =
    -(1 / 4 : ℝ) • ∑ c : Fin 3, ∑ d : Fin 3, spinCurv3 g0 x i j c d • cliffBiv c d := by
  obtain ⟨hc_omega, homega_anti, _, _, _, _, _, _⟩ := spinConn3_and_curv3_identities hg_smooth hpos
  have hdiff_ω : ∀ (k c d : Fin 3), DifferentiableAt ℝ (fun y => spinConn3 g0 y k c d) x :=
    fun k c d => (hc_omega k c d).differentiable (by norm_num) x
  have hpd_A : ∀ k l : Fin 3,
      pderivMat8_3 k (fun y => spinConnMat3 g0 y l) x =
        -(1 / 4 : ℝ) • ∑ c : Fin 3, ∑ d : Fin 3,
          pderiv3 k (fun y => spinConn3 g0 y l c d) x • cliffBiv c d := by
    intro k l
    ext r s
    unfold pderivMat8_3 spinConnMat3
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [pderiv3_const_mul k (-(1 / 4 : ℝ))
      (DifferentiableAt.fun_sum fun c _ => DifferentiableAt.fun_sum fun d _ =>
        (hdiff_ω l c d).mul_const _)]
    congr 1
    rw [pderiv3_sum k Finset.univ (fun c _ => DifferentiableAt.fun_sum fun d _ =>
      (hdiff_ω l c d).mul_const _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [pderiv3_sum k Finset.univ (fun d _ => (hdiff_ω l c d).mul_const _)]
    refine Finset.sum_congr rfl fun d _ => ?_
    have h1 := pderiv3_mul k (hdiff_ω l c d) (differentiableAt_const (cliffBiv c d r s))
    simpa [pderiv3_const] using h1
  have hcomm_A :
      spinConnMat3 g0 x i * spinConnMat3 g0 x j - spinConnMat3 g0 x j * spinConnMat3 g0 x i =
      -(1 / 4 : ℝ) • ∑ c : Fin 3, ∑ d : Fin 3,
        (∑ m : Fin 3,
          (spinConn3 g0 x i c m * spinConn3 g0 x j m d -
           spinConn3 g0 x j c m * spinConn3 g0 x i m d)) • cliffBiv c d := by
    have hstep :
        spinConnMat3 g0 x i * spinConnMat3 g0 x j - spinConnMat3 g0 x j * spinConnMat3 g0 x i =
        (1 / 16 : ℝ) • ∑ a : Fin 3, ∑ c : Fin 3, ∑ c' : Fin 3, ∑ b : Fin 3,
          (spinConn3 g0 x i a c * spinConn3 g0 x j c' b) •
            (cliffBiv a c * cliffBiv c' b - cliffBiv c' b * cliffBiv a c) := by
      unfold spinConnMat3
      simp only [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
      ext r s
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      simp only [Fin.sum_univ_three]
      ring
    rw [hstep]
    simp_rw [cliffBiv_comm_cliffBiv]
    have hi01 : spinConn3 g0 x i 0 1 = -spinConn3 g0 x i 1 0 := homega_anti x i 0 1
    have hi02 : spinConn3 g0 x i 0 2 = -spinConn3 g0 x i 2 0 := homega_anti x i 0 2
    have hi12 : spinConn3 g0 x i 1 2 = -spinConn3 g0 x i 2 1 := homega_anti x i 1 2
    have hi00 : spinConn3 g0 x i 0 0 = 0 := by linarith [homega_anti x i 0 0]
    have hi11 : spinConn3 g0 x i 1 1 = 0 := by linarith [homega_anti x i 1 1]
    have hi22 : spinConn3 g0 x i 2 2 = 0 := by linarith [homega_anti x i 2 2]
    have hj01 : spinConn3 g0 x j 0 1 = -spinConn3 g0 x j 1 0 := homega_anti x j 0 1
    have hj02 : spinConn3 g0 x j 0 2 = -spinConn3 g0 x j 2 0 := homega_anti x j 0 2
    have hj12 : spinConn3 g0 x j 1 2 = -spinConn3 g0 x j 2 1 := homega_anti x j 1 2
    have hj00 : spinConn3 g0 x j 0 0 = 0 := by linarith [homega_anti x j 0 0]
    have hj11 : spinConn3 g0 x j 1 1 = 0 := by linarith [homega_anti x j 1 1]
    have hj22 : spinConn3 g0 x j 2 2 = 0 := by linarith [homega_anti x j 2 2]
    have hbiv_anti : ∀ p q : Fin 3, ∀ u v : Fin 8, cliffBiv q p u v = -cliffBiv p q u v :=
      fun p q u v => by simpa using congrFun (congrFun (cliffBiv_antisymm q p) u) v
    have hbiv00 : ∀ u v : Fin 8, cliffBiv 0 0 u v = 0 := fun u v => by linarith [hbiv_anti 0 0 u v]
    have hbiv11 : ∀ u v : Fin 8, cliffBiv 1 1 u v = 0 := fun u v => by linarith [hbiv_anti 1 1 u v]
    have hbiv22 : ∀ u v : Fin 8, cliffBiv 2 2 u v = 0 := fun u v => by linarith [hbiv_anti 2 2 u v]
    ext r s
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.sum_apply, smul_eq_mul]
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      hi01, hi02, hi12, hi00, hi11, hi22, hj01, hj02, hj12, hj00, hj11, hj22,
      hbiv00, hbiv11, hbiv22, hbiv_anti 1 0, hbiv_anti 2 0, hbiv_anti 2 1]
    ring
  rw [hpd_A i j, hpd_A j i, hcomm_A]
  unfold spinCurv3
  ext r s
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul]
  simp only [Fin.sum_univ_three]
  ring

lemma extrinsicConnMat3_comm_eq_biv
    (g0 k0 : Sym2Field3) (x : Vec3) (i j : Fin 3) :
    extrinsicConnMat3 g0 k0 x i * extrinsicConnMat3 g0 k0 x j -
      extrinsicConnMat3 g0 k0 x j * extrinsicConnMat3 g0 k0 x i =
    -(1 / 2 : ℝ) • ∑ c : Fin 3, ∑ d : Fin 3,
      ((∑ l : Fin 3, k0 x i l * choleskyE g0 x c l) *
       (∑ l : Fin 3, k0 x j l * choleskyE g0 x d l)) • cliffBiv c d := by
  have hstep :
      extrinsicConnMat3 g0 k0 x i * extrinsicConnMat3 g0 k0 x j -
        extrinsicConnMat3 g0 k0 x j * extrinsicConnMat3 g0 k0 x i =
      (1 / 4 : ℝ) • ∑ c : Fin 3, ∑ d : Fin 3,
        ((∑ l : Fin 3, k0 x i l * choleskyE g0 x c l) *
         (∑ l : Fin 3, k0 x j l * choleskyE g0 x d l)) •
          (cliffBoost c * cliffBoost d - cliffBoost d * cliffBoost c) := by
    unfold extrinsicConnMat3
    simp only [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
    ext r s
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    simp only [Fin.sum_univ_three]
    ring
  rw [hstep]
  simp_rw [cliffBoost_comm_cliffBoost]
  ext r s
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp only [Fin.sum_univ_three]
  ring

lemma extrinsicConnMat3_covCurl_eq_boost
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => k0 x i j))
    (hpos : IsRiemannianMetric3 g0 Set.univ)
    (x : Vec3) (i j : Fin 3) :
    pderivMat8_3 i (fun y => extrinsicConnMat3 g0 k0 y j) x -
      pderivMat8_3 j (fun y => extrinsicConnMat3 g0 k0 y i) x +
      (spinConnMat3 g0 x i * extrinsicConnMat3 g0 k0 x j -
       extrinsicConnMat3 g0 k0 x j * spinConnMat3 g0 x i) -
      (spinConnMat3 g0 x j * extrinsicConnMat3 g0 k0 x i -
       extrinsicConnMat3 g0 k0 x i * spinConnMat3 g0 x j) =
    (1 / 2 : ℝ) • ∑ c : Fin 3,
      (∑ l : Fin 3,
        ((pderiv3 i (fun y => k0 y j l) x - ∑ m : Fin 3, christoffel3 g0 x m i l * k0 x j m) -
         (pderiv3 j (fun y => k0 y i l) x - ∑ m : Fin 3, christoffel3 g0 x m j l * k0 x i m)) *
        choleskyE g0 x c l) • cliffBoost c := by
  obtain ⟨_, hc_E, _, _, _⟩ := contDiff_cholesky_all hg_smooth hpos
  obtain ⟨_, homega_anti, hdE_tr, _, _, _, _, _⟩ := spinConn3_and_curv3_identities hg_smooth hpos
  have hdiff_k : ∀ p q : Fin 3, DifferentiableAt ℝ (fun y => k0 y p q) x :=
    fun p q => (hk_smooth p q).differentiable one_ne_zero x
  have hdiff_E : ∀ c l : Fin 3, DifferentiableAt ℝ (fun y => choleskyE g0 y c l) x :=
    fun c l => (hc_E c l).differentiable (by norm_num) x
  have hcov_one : ∀ p q : Fin 3,
      pderivMat8_3 p (fun y => extrinsicConnMat3 g0 k0 y q) x +
        (spinConnMat3 g0 x p * extrinsicConnMat3 g0 k0 x q -
         extrinsicConnMat3 g0 k0 x q * spinConnMat3 g0 x p) =
      (1 / 2 : ℝ) • ∑ c : Fin 3,
        (∑ l : Fin 3,
          (pderiv3 p (fun y => k0 y q l) x - ∑ m : Fin 3, christoffel3 g0 x m p l * k0 x q m) *
          choleskyE g0 x c l) • cliffBoost c := by
    intro p q
    have hpd :
        pderivMat8_3 p (fun y => extrinsicConnMat3 g0 k0 y q) x =
        (1 / 2 : ℝ) • ∑ c : Fin 3,
          (∑ l : Fin 3,
            (pderiv3 p (fun y => k0 y q l) x * choleskyE g0 x c l +
             k0 x q l * pderiv3 p (fun y => choleskyE g0 y c l) x)) • cliffBoost c := by
      have hsum_diff : ∀ c : Fin 3,
          DifferentiableAt ℝ (fun y => ∑ l : Fin 3, k0 y q l * choleskyE g0 y c l) x :=
        fun c => DifferentiableAt.fun_sum fun l _ => (hdiff_k q l).fun_mul (hdiff_E c l)
      ext r s
      unfold pderivMat8_3 extrinsicConnMat3
      simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      rw [pderiv3_const_mul p (1 / 2 : ℝ)
        (DifferentiableAt.fun_sum fun c _ => (hsum_diff c).mul_const _)]
      congr 1
      rw [pderiv3_sum p Finset.univ (fun c _ => (hsum_diff c).mul_const _)]
      refine Finset.sum_congr rfl fun c _ => ?_
      have h1 := pderiv3_mul p (hsum_diff c) (differentiableAt_const (cliffBoost c r s))
      simp only [pderiv3_const, mul_zero, add_zero] at h1
      rw [h1, pderiv3_sum p Finset.univ (fun l _ => (hdiff_k q l).fun_mul (hdiff_E c l))]
      congr 1
      exact Finset.sum_congr rfl fun l _ => pderiv3_mul p (hdiff_k q l) (hdiff_E c l)
    have hcomm :
        spinConnMat3 g0 x p * extrinsicConnMat3 g0 k0 x q -
          extrinsicConnMat3 g0 k0 x q * spinConnMat3 g0 x p =
        (1 / 2 : ℝ) • ∑ d : Fin 3,
          (∑ l : Fin 3, k0 x q l * choleskyE g0 x d l) •
            (∑ c : Fin 3, spinConn3 g0 x p c d • cliffBoost c) := by
      have hstep :
          spinConnMat3 g0 x p * extrinsicConnMat3 g0 k0 x q -
            extrinsicConnMat3 g0 k0 x q * spinConnMat3 g0 x p =
          (1 / 2 : ℝ) • ∑ d : Fin 3,
            (∑ l : Fin 3, k0 x q l * choleskyE g0 x d l) •
              (spinConnMat3 g0 x p * cliffBoost d - cliffBoost d * spinConnMat3 g0 x p) := by
        unfold extrinsicConnMat3
        simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul,
          ← smul_sub, ← Finset.sum_sub_distrib]
      rw [hstep]
      simp_rw [spinConnMat3_comm_cliffBoost hg_smooth hpos x p]
    have hdE_sub : ∀ c l : Fin 3,
        pderiv3 p (fun y => choleskyE g0 y c l) x =
          (∑ a : Fin 3, spinConn3 g0 x p a c * choleskyE g0 x a l) -
          (∑ m : Fin 3, christoffel3 g0 x l p m * choleskyE g0 x c m) :=
      fun c l => eq_sub_of_add_eq (hdE_tr x p c l)
    rw [hpd, hcomm]
    simp_rw [hdE_sub]
    have h01 : spinConn3 g0 x p 0 1 = -spinConn3 g0 x p 1 0 := homega_anti x p 0 1
    have h02 : spinConn3 g0 x p 0 2 = -spinConn3 g0 x p 2 0 := homega_anti x p 0 2
    have h12 : spinConn3 g0 x p 1 2 = -spinConn3 g0 x p 2 1 := homega_anti x p 1 2
    have h00 : spinConn3 g0 x p 0 0 = 0 := by linarith [homega_anti x p 0 0]
    have h11 : spinConn3 g0 x p 1 1 = 0 := by linarith [homega_anti x p 1 1]
    have h22 : spinConn3 g0 x p 2 2 = 0 := by linarith [homega_anti x p 2 2]
    ext r s
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    simp only [Fin.sum_univ_three, h01, h02, h12, h00, h11, h22]
    ring
  have hrearr :
      pderivMat8_3 i (fun y => extrinsicConnMat3 g0 k0 y j) x -
        pderivMat8_3 j (fun y => extrinsicConnMat3 g0 k0 y i) x +
        (spinConnMat3 g0 x i * extrinsicConnMat3 g0 k0 x j -
         extrinsicConnMat3 g0 k0 x j * spinConnMat3 g0 x i) -
        (spinConnMat3 g0 x j * extrinsicConnMat3 g0 k0 x i -
         extrinsicConnMat3 g0 k0 x i * spinConnMat3 g0 x j) =
      (pderivMat8_3 i (fun y => extrinsicConnMat3 g0 k0 y j) x +
        (spinConnMat3 g0 x i * extrinsicConnMat3 g0 k0 x j -
         extrinsicConnMat3 g0 k0 x j * spinConnMat3 g0 x i)) -
      (pderivMat8_3 j (fun y => extrinsicConnMat3 g0 k0 y i) x +
        (spinConnMat3 g0 x j * extrinsicConnMat3 g0 k0 x i -
         extrinsicConnMat3 g0 k0 x i * spinConnMat3 g0 x j)) := by abel
  rw [hrearr, hcov_one i j, hcov_one j i]
  ext r s
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp only [Fin.sum_univ_three]
  ring

lemma nester_commutator_contraction
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => k0 x i j))
    (hpos : IsRiemannianMetric3 g0 Set.univ)
    (hk_sym : IsSym2Tensor3 k0 Set.univ)
    (x : Vec3) (v : Spinor8) :
    (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
      dotProduct v ((nesterBiv3 g0 x i j * senWittenCurvMat3 g0 k0 x i j).mulVec v) =
    (1 / 4 : ℝ) * (scalarCurvature3 g0 x + (covTrace3 g0 k0 x) ^ 2 - covNormSq3 g0 k0 x) *
      dotProduct v v +
    (1 / 2 : ℝ) * ∑ b : Fin 3, ∑ j : Fin 3,
      choleskyE g0 x b j * (covDiv3 g0 k0 x j - pderiv3 j (covTrace3 g0 k0) x) *
        dotProduct v ((cliffBoost b).mulVec v) := by
  obtain ⟨_, _, _, hc_inv, _⟩ := contDiff_cholesky_all hg_smooth hpos
  obtain ⟨_, _, _, _, _, _, _, hscal_eq⟩ := spinConn3_and_curv3_identities hg_smooth hpos
  have hsym_g : ∀ y : Vec3, (g0 y).IsSymm := fun y =>
    Matrix.isHermitian_iff_isSymm.mp (hpos y (Set.mem_univ y)).isHermitian
  have hETE := (cholesky_algebraic_identities (hpos x (Set.mem_univ x))).2.2.2.2.2.2.2.2.1
  have hinv_x : ∀ p q : Fin 3,
      (g0 x)⁻¹ p q = ∑ a : Fin 3, choleskyE g0 x a p * choleskyE g0 x a q := fun p q => by
    have h := congrFun (congrFun hETE p) q
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using h.symm
  -- Split `senWittenCurvMat3` into `curvA + curvB + curvAB`
  have hsplit_curv : ∀ i j : Fin 3,
      senWittenCurvMat3 g0 k0 x i j =
        (-(1 / 4 : ℝ) • ∑ c : Fin 3, ∑ d : Fin 3, spinCurv3 g0 x i j c d • cliffBiv c d) +
        (-(1 / 2 : ℝ) • ∑ c : Fin 3, ∑ d : Fin 3,
          ((∑ l : Fin 3, k0 x i l * choleskyE g0 x c l) *
           (∑ l : Fin 3, k0 x j l * choleskyE g0 x d l)) • cliffBiv c d) +
        ((1 / 2 : ℝ) • ∑ c : Fin 3,
          (∑ l : Fin 3,
            ((pderiv3 i (fun y => k0 y j l) x - ∑ m : Fin 3, christoffel3 g0 x m i l * k0 x j m) -
             (pderiv3 j (fun y => k0 y i l) x - ∑ m : Fin 3, christoffel3 g0 x m j l * k0 x i m)) *
            choleskyE g0 x c l) • cliffBoost c) := by
    intro i j
    rw [← spinConnMat3_curv_eq_spinCurv3 hg_smooth hpos x i j,
        ← extrinsicConnMat3_comm_eq_biv g0 k0 x i j,
        ← extrinsicConnMat3_covCurl_eq_boost hg_smooth hk_smooth hpos x i j]
    -- Also expand `pderivMat8_3` of `A + B`
    have hdiff_A : ∀ (k : Fin 3) (r s : Fin 8),
        DifferentiableAt ℝ (fun y => spinConnMat3 g0 y k r s) x := by
      intro k r s
      have hc_ω := (spinConn3_and_curv3_identities hg_smooth hpos).1
      unfold spinConnMat3
      simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      exact (differentiableAt_const _).fun_mul
        (DifferentiableAt.fun_sum fun c _ => DifferentiableAt.fun_sum fun d _ =>
          ((hc_ω k c d).differentiable (by norm_num) x).mul_const _)
    have hdiff_B : ∀ (k : Fin 3) (r s : Fin 8),
        DifferentiableAt ℝ (fun y => extrinsicConnMat3 g0 k0 y k r s) x := by
      intro k r s
      have hc_E := (contDiff_cholesky_all hg_smooth hpos).2.1
      unfold extrinsicConnMat3
      simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      exact (differentiableAt_const _).fun_mul
        (DifferentiableAt.fun_sum fun c _ =>
          (DifferentiableAt.fun_sum fun l _ =>
            ((hk_smooth k l).differentiable one_ne_zero x).fun_mul
              ((hc_E c l).differentiable (by norm_num) x)).mul_const _)
    have hpd_add : ∀ p q : Fin 3,
        pderivMat8_3 p (fun y => senWittenConnMat3 g0 k0 y q) x =
          pderivMat8_3 p (fun y => spinConnMat3 g0 y q) x +
          pderivMat8_3 p (fun y => extrinsicConnMat3 g0 k0 y q) x := by
      intro p q; ext r s
      unfold pderivMat8_3 senWittenConnMat3
      simp only [Matrix.of_apply, Matrix.add_apply]
      exact pderiv3_add p (hdiff_A q r s) (hdiff_B q r s)
    unfold senWittenCurvMat3
    rw [hpd_add i j, hpd_add j i]
    unfold senWittenConnMat3
    simp only [Matrix.add_mul, Matrix.mul_add]
    abel
  -- Helper for contracting `nesterBiv3` against a `cliffBiv` sum
  have hcontract_biv : ∀ (i j : Fin 3) (W : Fin 3 → Fin 3 → ℝ),
      dotProduct v
        ((nesterBiv3 g0 x i j * (∑ c : Fin 3, ∑ d : Fin 3, W c d • cliffBiv c d)).mulVec v) =
      -(∑ a : Fin 3, ∑ b : Fin 3,
          choleskyE g0 x a i * choleskyE g0 x b j * (W a b - W b a)) * dotProduct v v := by
    intro i j W
    have hexp :
        nesterBiv3 g0 x i j * (∑ c : Fin 3, ∑ d : Fin 3, W c d • cliffBiv c d) =
        ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
          (choleskyE g0 x a i * choleskyE g0 x b j * W c d) • (cliffBiv a b * cliffBiv c d) := by
      unfold nesterBiv3
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      rw [mul_comm]
    rw [hexp, Matrix.sum_mulVec, dotProduct_sum]
    simp_rw [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, nester_spatial_quad]
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      ↓reduceIte]
    ring
  -- Helper for contracting `nesterBiv3` against a `cliffBoost` sum
  have hcontract_boost : ∀ (i j : Fin 3) (V : Fin 3 → ℝ),
      dotProduct v
        ((nesterBiv3 g0 x i j * (∑ c : Fin 3, V c • cliffBoost c)).mulVec v) =
      ∑ a : Fin 3, ∑ b : Fin 3,
        choleskyE g0 x a i * choleskyE g0 x b j *
          (V a * dotProduct v ((cliffBoost b).mulVec v) -
           V b * dotProduct v ((cliffBoost a).mulVec v)) := by
    intro i j V
    have hexp :
        nesterBiv3 g0 x i j * (∑ c : Fin 3, V c • cliffBoost c) =
        ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
          (choleskyE g0 x a i * choleskyE g0 x b j * V c) • (cliffBiv a b * cliffBoost c) := by
      unfold nesterBiv3
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [mul_comm]
    rw [hexp, Matrix.sum_mulVec, dotProduct_sum]
    simp_rw [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, nester_momentum_quad]
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    ring
  -- Piece 1: Scalar curvature `R(g₀)`
  have hpiece1 :
      (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        dotProduct v
          ((nesterBiv3 g0 x i j *
            (-(1 / 4 : ℝ) • ∑ c : Fin 3, ∑ d : Fin 3,
              spinCurv3 g0 x i j c d • cliffBiv c d)).mulVec v) =
      (1 / 4 : ℝ) * scalarCurvature3 g0 x * dotProduct v v := by
    have homega_anti := (spinConn3_and_curv3_identities hg_smooth hpos).2.1
    have hcurv_anti : ∀ i j a b : Fin 3, spinCurv3 g0 x i j b a = -spinCurv3 g0 x i j a b := by
      intro i j a b
      have hfn : ∀ k : Fin 3,
          (fun y => spinConn3 g0 y k b a) = fun y => -spinConn3 g0 y k a b := by
        intro k; ext y; exact homega_anti y k b a
      unfold spinCurv3
      rw [hfn j, hfn i, pderiv3_neg i, pderiv3_neg j]
      have hsum :
          (∑ c : Fin 3,
            (spinConn3 g0 x i b c * spinConn3 g0 x j c a -
             spinConn3 g0 x j b c * spinConn3 g0 x i c a)) =
          -∑ c : Fin 3,
            (spinConn3 g0 x i a c * spinConn3 g0 x j c b -
             spinConn3 g0 x j a c * spinConn3 g0 x i c b) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [homega_anti x i b c, homega_anti x j c a, homega_anti x j b c, homega_anti x i c a]
        ring
      linarith
    have heach : ∀ i j : Fin 3,
        dotProduct v
          ((nesterBiv3 g0 x i j *
            (-(1 / 4 : ℝ) • ∑ c : Fin 3, ∑ d : Fin 3,
              spinCurv3 g0 x i j c d • cliffBiv c d)).mulVec v) =
        (1 / 2 : ℝ) *
          (∑ a : Fin 3, ∑ b : Fin 3,
            choleskyE g0 x a i * choleskyE g0 x b j * spinCurv3 g0 x i j a b) *
          dotProduct v v := by
      intro i j
      rw [Matrix.mul_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        hcontract_biv i j (fun c d => spinCurv3 g0 x i j c d)]
      have h00 : spinCurv3 g0 x i j 0 0 = 0 := by linarith [hcurv_anti i j 0 0]
      have h11 : spinCurv3 g0 x i j 1 1 = 0 := by linarith [hcurv_anti i j 1 1]
      have h22 : spinCurv3 g0 x i j 2 2 = 0 := by linarith [hcurv_anti i j 2 2]
      simp only [Fin.sum_univ_three, h00, h11, h22,
        hcurv_anti i j 1 0, hcurv_anti i j 2 0, hcurv_anti i j 2 1]
      ring
    simp_rw [heach]
    rw [← hscal_eq x]
    simp only [Fin.sum_univ_three]
    ring
  -- Piece 2: `(tr_{g₀} k₀)² - |k₀|²_{g₀}`
  have hpiece2 :
      (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        dotProduct v
          ((nesterBiv3 g0 x i j *
            (-(1 / 2 : ℝ) • ∑ c : Fin 3, ∑ d : Fin 3,
              ((∑ l : Fin 3, k0 x i l * choleskyE g0 x c l) *
               (∑ l : Fin 3, k0 x j l * choleskyE g0 x d l)) • cliffBiv c d)).mulVec v) =
      (1 / 4 : ℝ) * ((covTrace3 g0 k0 x) ^ 2 - covNormSq3 g0 k0 x) * dotProduct v v := by
    let K : Fin 3 → Fin 3 → ℝ := fun a c =>
      ∑ i : Fin 3, choleskyE g0 x a i * (∑ l : Fin 3, k0 x i l * choleskyE g0 x c l)
    have hK_sym : ∀ a c : Fin 3, K c a = K a c := fun a c => by
      dsimp [K]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
      have hk : k0 x l i = k0 x i l := by
        simpa [Matrix.transpose_apply] using
          congrFun (congrFun (hk_sym x (Set.mem_univ x)) i) l
      rw [hk]; ring
    have htr_K : covTrace3 g0 k0 x = ∑ a : Fin 3, K a a := by
      unfold covTrace3
      simp_rw [hinv_x]
      dsimp [K]
      calc (∑ i : Fin 3, ∑ j : Fin 3,
              (∑ a : Fin 3, choleskyE g0 x a i * choleskyE g0 x a j) * k0 x i j)
          = ∑ a : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
              choleskyE g0 x a i * (k0 x i j * choleskyE g0 x a j) := by
            rw [Finset.sum_comm]
            trans (∑ i : Fin 3, ∑ a : Fin 3, ∑ j : Fin 3,
              choleskyE g0 x a i * (k0 x i j * choleskyE g0 x a j))
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => by ring
            · exact Finset.sum_comm
        _ = ∑ a : Fin 3, K a a := by
            refine Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hnorm_K : covNormSq3 g0 k0 x = ∑ a : Fin 3, ∑ b : Fin 3, K a b * K a b := by
      unfold covNormSq3
      simp_rw [hinv_x]
      dsimp [K]
      simp only [Fin.sum_univ_three]
      ring
    have heach : ∀ i j : Fin 3,
        dotProduct v
          ((nesterBiv3 g0 x i j *
            (-(1 / 2 : ℝ) • ∑ c : Fin 3, ∑ d : Fin 3,
              ((∑ l : Fin 3, k0 x i l * choleskyE g0 x c l) *
               (∑ l : Fin 3, k0 x j l * choleskyE g0 x d l)) • cliffBiv c d)).mulVec v) =
        (1 / 2 : ℝ) *
          (∑ a : Fin 3, ∑ b : Fin 3,
            ((choleskyE g0 x a i * ∑ l : Fin 3, k0 x i l * choleskyE g0 x a l) *
               (choleskyE g0 x b j * ∑ l : Fin 3, k0 x j l * choleskyE g0 x b l) -
             (choleskyE g0 x a i * ∑ l : Fin 3, k0 x i l * choleskyE g0 x b l) *
               (choleskyE g0 x b j * ∑ l : Fin 3, k0 x j l * choleskyE g0 x a l))) *
          dotProduct v v := by
      intro i j
      rw [Matrix.mul_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        hcontract_biv i j]
      have hinner :
          (∑ a : Fin 3, ∑ b : Fin 3,
            choleskyE g0 x a i * choleskyE g0 x b j *
              ((∑ l : Fin 3, k0 x i l * choleskyE g0 x a l) *
                 (∑ l : Fin 3, k0 x j l * choleskyE g0 x b l) -
               (∑ l : Fin 3, k0 x i l * choleskyE g0 x b l) *
                 (∑ l : Fin 3, k0 x j l * choleskyE g0 x a l))) =
          (∑ a : Fin 3, ∑ b : Fin 3,
            ((choleskyE g0 x a i * ∑ l : Fin 3, k0 x i l * choleskyE g0 x a l) *
               (choleskyE g0 x b j * ∑ l : Fin 3, k0 x j l * choleskyE g0 x b l) -
             (choleskyE g0 x a i * ∑ l : Fin 3, k0 x i l * choleskyE g0 x b l) *
               (choleskyE g0 x b j * ∑ l : Fin 3, k0 x j l * choleskyE g0 x a l))) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hinner]
      ring
    simp_rw [heach, htr_K, hnorm_K]
    have hfactor :
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
          ((choleskyE g0 x a i * ∑ l : Fin 3, k0 x i l * choleskyE g0 x a l) *
             (choleskyE g0 x b j * ∑ l : Fin 3, k0 x j l * choleskyE g0 x b l) -
           (choleskyE g0 x a i * ∑ l : Fin 3, k0 x i l * choleskyE g0 x b l) *
             (choleskyE g0 x b j * ∑ l : Fin 3, k0 x j l * choleskyE g0 x a l))) =
        ∑ a : Fin 3, ∑ b : Fin 3, (K a a * K b b - K a b * K b a) := by
      trans (∑ a : Fin 3, ∑ b : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
          ((choleskyE g0 x a i * ∑ l : Fin 3, k0 x i l * choleskyE g0 x a l) *
             (choleskyE g0 x b j * ∑ l : Fin 3, k0 x j l * choleskyE g0 x b l) -
           (choleskyE g0 x a i * ∑ l : Fin 3, k0 x i l * choleskyE g0 x b l) *
             (choleskyE g0 x b j * ∑ l : Fin 3, k0 x j l * choleskyE g0 x a l)))
      · rw [Finset.sum_comm]
        trans (∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ i : Fin 3,
            ((choleskyE g0 x a i * ∑ l : Fin 3, k0 x i l * choleskyE g0 x a l) *
               (choleskyE g0 x b j * ∑ l : Fin 3, k0 x j l * choleskyE g0 x b l) -
             (choleskyE g0 x a i * ∑ l : Fin 3, k0 x i l * choleskyE g0 x b l) *
               (choleskyE g0 x b j * ∑ l : Fin 3, k0 x j l * choleskyE g0 x a l)))
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        dsimp [K]
        simp only [Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        · rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hlhs_pull :
        (1 / 2 : ℝ) *
          (∑ i : Fin 3, ∑ j : Fin 3,
            (1 / 2 : ℝ) *
              (∑ a : Fin 3, ∑ b : Fin 3,
                ((choleskyE g0 x a i * ∑ l : Fin 3, k0 x i l * choleskyE g0 x a l) *
                   (choleskyE g0 x b j * ∑ l : Fin 3, k0 x j l * choleskyE g0 x b l) -
                 (choleskyE g0 x a i * ∑ l : Fin 3, k0 x i l * choleskyE g0 x b l) *
                   (choleskyE g0 x b j * ∑ l : Fin 3, k0 x j l * choleskyE g0 x a l))) *
              dotProduct v v) =
        (1 / 4 : ℝ) *
          (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
            ((choleskyE g0 x a i * ∑ l : Fin 3, k0 x i l * choleskyE g0 x a l) *
               (choleskyE g0 x b j * ∑ l : Fin 3, k0 x j l * choleskyE g0 x b l) -
             (choleskyE g0 x a i * ∑ l : Fin 3, k0 x i l * choleskyE g0 x b l) *
               (choleskyE g0 x b j * ∑ l : Fin 3, k0 x j l * choleskyE g0 x a l))) *
          dotProduct v v := by
      calc _ = (1 / 2 : ℝ) *
              ((1 / 2 : ℝ) *
                (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
                  ((choleskyE g0 x a i * ∑ l : Fin 3, k0 x i l * choleskyE g0 x a l) *
                     (choleskyE g0 x b j * ∑ l : Fin 3, k0 x j l * choleskyE g0 x b l) -
                   (choleskyE g0 x a i * ∑ l : Fin 3, k0 x i l * choleskyE g0 x b l) *
                     (choleskyE g0 x b j * ∑ l : Fin 3, k0 x j l * choleskyE g0 x a l))) *
                dotProduct v v) := by
            congr 1
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
        _ = _ := by ring
    rw [hlhs_pull, hfactor]
    simp only [Fin.sum_univ_three, hK_sym 1 0, hK_sym 2 0, hK_sym 2 1]
    ring
  -- Piece 3: `(div_{g₀} k₀)_j - ∂_j (tr_{g₀} k₀)`
  have hpiece3 :
      (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        dotProduct v
          ((nesterBiv3 g0 x i j *
            ((1 / 2 : ℝ) • ∑ c : Fin 3,
              (∑ l : Fin 3,
                ((pderiv3 i (fun y => k0 y j l) x -
                    ∑ m : Fin 3, christoffel3 g0 x m i l * k0 x j m) -
                 (pderiv3 j (fun y => k0 y i l) x -
                    ∑ m : Fin 3, christoffel3 g0 x m j l * k0 x i m)) *
                choleskyE g0 x c l) • cliffBoost c)).mulVec v) =
      (1 / 2 : ℝ) * ∑ b : Fin 3, ∑ j : Fin 3,
        choleskyE g0 x b j * (covDiv3 g0 k0 x j - pderiv3 j (covTrace3 g0 k0) x) *
          dotProduct v ((cliffBoost b).mulVec v) := by
    let Δ : Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j l =>
      (pderiv3 i (fun y => k0 y j l) x - ∑ m : Fin 3, christoffel3 g0 x m i l * k0 x j m) -
      (pderiv3 j (fun y => k0 y i l) x - ∑ m : Fin 3, christoffel3 g0 x m j l * k0 x i m)
    have hΔ_anti : ∀ i j l : Fin 3, Δ j i l = -Δ i j l := fun i j l => by
      dsimp [Δ]; ring
    have hdiv_tr : ∀ j : Fin 3,
        (∑ i : Fin 3, ∑ l : Fin 3, (g0 x)⁻¹ i l * Δ i j l) =
          covDiv3 g0 k0 x j - pderiv3 j (covTrace3 g0 k0) x := by
      intro j
      have hdiff_inv : ∀ p q : Fin 3, DifferentiableAt ℝ (fun y => (g0 y)⁻¹ p q) x :=
        fun p q => (hc_inv p q).differentiable (by norm_num) x
      have hdiff_k : ∀ p q : Fin 3, DifferentiableAt ℝ (fun y => k0 y p q) x :=
        fun p q => (hk_smooth p q).differentiable one_ne_zero x
      have hpd_tr : pderiv3 j (covTrace3 g0 k0) x =
          ∑ i : Fin 3, ∑ l : Fin 3,
            (pderiv3 j (fun y => (g0 y)⁻¹ i l) x * k0 x i l +
             (g0 x)⁻¹ i l * pderiv3 j (fun y => k0 y i l) x) := by
        unfold covTrace3
        rw [pderiv3_sum j Finset.univ (fun i _ => DifferentiableAt.fun_sum fun l _ =>
          (hdiff_inv i l).fun_mul (hdiff_k i l))]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pderiv3_sum j Finset.univ (fun l _ => (hdiff_inv i l).fun_mul (hdiff_k i l))]
        exact Finset.sum_congr rfl fun l _ => pderiv3_mul j (hdiff_inv i l) (hdiff_k i l)
      rw [hpd_tr]
      simp_rw [pderiv3_invMetric_eq_christoffel3 hg_smooth hpos x j]
      have hk_fn : ∀ p q : Fin 3, (fun y => k0 y q p) = fun y => k0 y p q := fun p q => by
        ext y; simpa [Matrix.transpose_apply] using
          congrFun (congrFun (hk_sym y (Set.mem_univ y)) p) q
      have hk_x : ∀ p q : Fin 3, k0 x q p = k0 x p q := fun p q => congrFun (hk_fn p q) x
      have hc_sym : ∀ c p q : Fin 3, christoffel3 g0 x c q p = christoffel3 g0 x c p q :=
        fun c p q => christoffel3_symm hsym_g x c q p
      have hinv_sym : ∀ p q : Fin 3, (g0 x)⁻¹ q p = (g0 x)⁻¹ p q := fun p q => by
        rw [hinv_x q p, hinv_x p q]
        refine Finset.sum_congr rfl fun a _ => mul_comm _ _
      unfold covDiv3
      dsimp [Δ]
      fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.sum_univ_three,
          hk_fn 1 0, hk_fn 2 0, hk_fn 2 1,
          hk_x 1 0, hk_x 2 0, hk_x 2 1,
          hc_sym _ 1 0, hc_sym _ 2 0, hc_sym _ 2 1,
          hinv_sym 1 0, hinv_sym 2 0, hinv_sym 2 1] <;>
        ring
    have heach : ∀ i j : Fin 3,
        dotProduct v
          ((nesterBiv3 g0 x i j *
            ((1 / 2 : ℝ) • ∑ c : Fin 3,
              (∑ l : Fin 3, Δ i j l * choleskyE g0 x c l) • cliffBoost c)).mulVec v) =
        (1 / 2 : ℝ) *
          ∑ a : Fin 3, ∑ b : Fin 3,
            choleskyE g0 x a i * choleskyE g0 x b j *
              ((∑ l : Fin 3, Δ i j l * choleskyE g0 x a l) *
                 dotProduct v ((cliffBoost b).mulVec v) -
               (∑ l : Fin 3, Δ i j l * choleskyE g0 x b l) *
                 dotProduct v ((cliffBoost a).mulVec v)) := by
      intro i j
      rw [Matrix.mul_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        hcontract_boost i j]
    change (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
      dotProduct v
        ((nesterBiv3 g0 x i j *
          ((1 / 2 : ℝ) • ∑ c : Fin 3,
            (∑ l : Fin 3, Δ i j l * choleskyE g0 x c l) • cliffBoost c)).mulVec v) = _
    simp_rw [heach, ← hdiv_tr]
    have hcollapse : ∀ i j : Fin 3,
        (∑ a : Fin 3, ∑ b : Fin 3,
          choleskyE g0 x a i * choleskyE g0 x b j *
            ((∑ l : Fin 3, Δ i j l * choleskyE g0 x a l) * dotProduct v ((cliffBoost b).mulVec v) -
             (∑ l : Fin 3, Δ i j l * choleskyE g0 x b l) * dotProduct v ((cliffBoost a).mulVec v))) =
        (∑ b : Fin 3, choleskyE g0 x b j *
          (∑ l : Fin 3, (g0 x)⁻¹ i l * Δ i j l) * dotProduct v ((cliffBoost b).mulVec v)) -
        (∑ a : Fin 3, choleskyE g0 x a i *
          (∑ l : Fin 3, (g0 x)⁻¹ j l * Δ i j l) * dotProduct v ((cliffBoost a).mulVec v)) := by
      intro i j
      simp_rw [hinv_x]
      simp only [Fin.sum_univ_three]
      ring
    simp_rw [hcollapse]
    have hΔ00 : ∀ l : Fin 3, Δ 0 0 l = 0 := fun l => by linarith [hΔ_anti 0 0 l]
    have hΔ11 : ∀ l : Fin 3, Δ 1 1 l = 0 := fun l => by linarith [hΔ_anti 1 1 l]
    have hΔ22 : ∀ l : Fin 3, Δ 2 2 l = 0 := fun l => by linarith [hΔ_anti 2 2 l]
    simp only [Fin.sum_univ_three, hΔ00, hΔ11, hΔ22,
      hΔ_anti 1 0, hΔ_anti 2 0, hΔ_anti 2 1]
    ring
  -- Assemble all three pieces!
  have hsum_split :
      (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        dotProduct v ((nesterBiv3 g0 x i j * senWittenCurvMat3 g0 k0 x i j).mulVec v) =
      ((1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        dotProduct v
          ((nesterBiv3 g0 x i j *
            (-(1 / 4 : ℝ) • ∑ c : Fin 3, ∑ d : Fin 3,
              spinCurv3 g0 x i j c d • cliffBiv c d)).mulVec v)) +
      ((1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        dotProduct v
          ((nesterBiv3 g0 x i j *
            (-(1 / 2 : ℝ) • ∑ c : Fin 3, ∑ d : Fin 3,
              ((∑ l : Fin 3, k0 x i l * choleskyE g0 x c l) *
               (∑ l : Fin 3, k0 x j l * choleskyE g0 x d l)) • cliffBiv c d)).mulVec v)) +
      ((1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        dotProduct v
          ((nesterBiv3 g0 x i j *
            ((1 / 2 : ℝ) • ∑ c : Fin 3,
              (∑ l : Fin 3,
                ((pderiv3 i (fun y => k0 y j l) x -
                    ∑ m : Fin 3, christoffel3 g0 x m i l * k0 x j m) -
                 (pderiv3 j (fun y => k0 y i l) x -
                    ∑ m : Fin 3, christoffel3 g0 x m j l * k0 x i m)) *
                choleskyE g0 x c l) • cliffBoost c)).mulVec v)) := by
    simp_rw [hsplit_curv, Matrix.mul_add, Matrix.add_mulVec, dotProduct_add,
      Finset.sum_add_distrib]
    ring
  rw [hsum_split, hpiece1, hpiece2, hpiece3]
  ring

private lemma nester_witten_div_step1
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => k0 x i j))
    (hpos : IsRiemannianMetric3 g0 Set.univ)
    {ψ : SpinorField3}
    (hψ : ∀ r : Fin 8, ContDiff ℝ 2 (fun x => ψ x r))
    (x : Vec3) :
    (∑ i : Fin 3, pderiv3 i (fun y => volForm3 g0 y * nesterVec3 g0 k0 ψ y i) x) =
    volForm3 g0 x *
      ∑ j : Fin 3,
        (-dotProduct (ψ x)
            ((∑ i : Fin 3,
              (spinConnMat3 g0 x i * nesterBiv3 g0 x i j -
               nesterBiv3 g0 x i j * spinConnMat3 g0 x i)).mulVec (senWittenCov3 g0 k0 ψ x j)) +
         ∑ i : Fin 3,
           (dotProduct (pderivSpinor3 i ψ x)
              ((nesterBiv3 g0 x i j).mulVec (senWittenCov3 g0 k0 ψ x j)) +
            dotProduct (ψ x)
              ((nesterBiv3 g0 x i j).mulVec
                (pderivSpinor3 i (fun y => senWittenCov3 g0 k0 ψ y j) x)))) := by
  obtain ⟨_, hc_E, hc_vol, _, _⟩ := contDiff_cholesky_all hg_smooth hpos
  obtain ⟨hc_omega, _, _, _, _, _, _, _⟩ := spinConn3_and_curv3_identities hg_smooth hpos
  let w : Fin 3 → SpinorField3 := fun j y => senWittenCov3 g0 k0 ψ y j
  have hcd_M : ∀ (j : Fin 3) (r s : Fin 8),
      ContDiff ℝ 1 (fun y => senWittenConnMat3 g0 k0 y j r s) := by
    intro j r s
    unfold senWittenConnMat3 spinConnMat3 extrinsicConnMat3
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    refine (contDiff_const.mul (ContDiff.sum fun c _ => ContDiff.sum fun d _ =>
      ((hc_omega j c d).of_le (by norm_num)).mul contDiff_const)).add ?_
    refine contDiff_const.mul (ContDiff.sum fun c _ =>
      (ContDiff.sum fun l _ => (hk_smooth j l).mul ((hc_E c l).of_le (by norm_num))).mul
        contDiff_const)
  have hcd_w : ∀ (j : Fin 3) (r : Fin 8), ContDiff ℝ 1 (fun y => w j y r) := by
    intro j r
    dsimp [w]
    unfold senWittenCov3 pderivSpinor3
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    exact (contDiff_pderiv3 j (hψ r)).add
      (ContDiff.sum fun s _ => (hcd_M j r s).mul ((hψ s).of_le (by norm_num)))
  have hdiff_ψ : ∀ r : Fin 8, DifferentiableAt ℝ (fun y => ψ y r) x :=
    fun r => ((hψ r).of_le (by norm_num)).differentiable one_ne_zero x
  have hdiff_w : ∀ (j : Fin 3) (s : Fin 8), DifferentiableAt ℝ (fun y => w j y s) x :=
    fun j s => (hcd_w j s).differentiable one_ne_zero x
  have hdiff_vn : ∀ (i j : Fin 3) (r s : Fin 8),
      DifferentiableAt ℝ (fun y => volForm3 g0 y * nesterBiv3 g0 y i j r s) x := by
    intro i j r s
    refine (hc_vol.differentiable (by norm_num) x).fun_mul ?_
    have hfn : (fun y => nesterBiv3 g0 y i j r s) =
        fun y => ∑ a : Fin 3, ∑ b : Fin 3,
          (choleskyE g0 y a i * choleskyE g0 y b j) * cliffBiv a b r s := by
      ext y; simp [nesterBiv3, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hfn]
    exact DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
      (((hc_E a i).differentiable (by norm_num) x).fun_mul
        ((hc_E b j).differentiable (by norm_num) x)).mul_const _
  have hfn : ∀ i : Fin 3,
      (fun y => volForm3 g0 y * nesterVec3 g0 k0 ψ y i) =
      fun y => ∑ j : Fin 3, ∑ r : Fin 8, ∑ s : Fin 8,
        (volForm3 g0 y * nesterBiv3 g0 y i j r s) * (ψ y r * w j y s) := by
    intro i; ext y
    unfold nesterVec3
    dsimp [w]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [dotProduct, Matrix.mulVec]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by ring
  simp_rw [hfn]
  have hp_each : ∀ i : Fin 3,
      pderiv3 i (fun y => ∑ j : Fin 3, ∑ r : Fin 8, ∑ s : Fin 8,
        (volForm3 g0 y * nesterBiv3 g0 y i j r s) * (ψ y r * w j y s)) x =
      ∑ j : Fin 3, ∑ r : Fin 8, ∑ s : Fin 8,
        (pderiv3 i (fun y => volForm3 g0 y * nesterBiv3 g0 y i j r s) x * (ψ x r * w j x s) +
         (volForm3 g0 x * nesterBiv3 g0 x i j r s) *
           (pderiv3 i (fun y => ψ y r) x * w j x s + ψ x r * pderiv3 i (fun y => w j y s) x)) := by
    intro i
    rw [pderiv3_sum i Finset.univ (fun j _ => DifferentiableAt.fun_sum fun r _ =>
      DifferentiableAt.fun_sum fun s _ =>
        (hdiff_vn i j r s).fun_mul ((hdiff_ψ r).fun_mul (hdiff_w j s)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pderiv3_sum i Finset.univ (fun r _ => DifferentiableAt.fun_sum fun s _ =>
      (hdiff_vn i j r s).fun_mul ((hdiff_ψ r).fun_mul (hdiff_w j s)))]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [pderiv3_sum i Finset.univ (fun s _ =>
      (hdiff_vn i j r s).fun_mul ((hdiff_ψ r).fun_mul (hdiff_w j s)))]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [pderiv3_mul i (hdiff_vn i j r s) ((hdiff_ψ r).fun_mul (hdiff_w j s)),
        pderiv3_mul i (hdiff_ψ r) (hdiff_w j s)]
  simp_rw [hp_each]
  rw [Finset.sum_comm]
  calc _ = ∑ j : Fin 3, ∑ r : Fin 8, ∑ s : Fin 8,
          ((∑ i : Fin 3, pderiv3 i (fun y => volForm3 g0 y * nesterBiv3 g0 y i j r s) x) *
            (ψ x r * w j x s) +
           volForm3 g0 x *
            ∑ i : Fin 3, nesterBiv3 g0 x i j r s *
              (pderiv3 i (fun y => ψ y r) x * w j x s +
               ψ x r * pderiv3 i (fun y => w j y s) x)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [Fin.sum_univ_three]; ring
    _ = _ := by
        simp_rw [sum_pderiv3_volForm3_nesterBiv3 hg_smooth hpos x]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 :
            (∑ r : Fin 8, ∑ s : Fin 8,
              (-volForm3 g0 x *
                ∑ i : Fin 3,
                  (spinConnMat3 g0 x i * nesterBiv3 g0 x i j -
                    nesterBiv3 g0 x i j * spinConnMat3 g0 x i) r s) *
                (ψ x r * w j x s)) =
            volForm3 g0 x *
              (-dotProduct (ψ x)
                ((∑ i : Fin 3,
                  (spinConnMat3 g0 x i * nesterBiv3 g0 x i j -
                    nesterBiv3 g0 x i j * spinConnMat3 g0 x i)).mulVec (w j x))) := by
          have hgen : ∀ (v0 : ℝ) (M : Fin 8 → Fin 8 → ℝ) (a b : Fin 8 → ℝ),
              (∑ r : Fin 8, ∑ s : Fin 8, (-v0 * M r s) * (a r * b s)) =
                v0 * (-∑ r : Fin 8, a r * ∑ s : Fin 8, M r s * b s) := by
            intro v0 M a b
            simp only [Fin.sum_univ_eight]
            ring
          simpa only [dotProduct, Matrix.mulVec, Matrix.sum_apply] using
            hgen (volForm3 g0 x)
              (fun r s => ∑ i : Fin 3,
                (spinConnMat3 g0 x i * nesterBiv3 g0 x i j -
                  nesterBiv3 g0 x i j * spinConnMat3 g0 x i) r s)
              (ψ x) (w j x)
        have h2 :
            (∑ r : Fin 8, ∑ s : Fin 8,
              volForm3 g0 x *
                ∑ i : Fin 3, nesterBiv3 g0 x i j r s *
                  (pderiv3 i (fun y => ψ y r) x * w j x s +
                   ψ x r * pderiv3 i (fun y => w j y s) x)) =
            volForm3 g0 x *
              ∑ i : Fin 3,
                (dotProduct (pderivSpinor3 i ψ x) ((nesterBiv3 g0 x i j).mulVec (w j x)) +
                 dotProduct (ψ x) ((nesterBiv3 g0 x i j).mulVec (pderivSpinor3 i (w j) x))) := by
          have hpull :
              (∑ r : Fin 8, ∑ s : Fin 8,
                volForm3 g0 x *
                  ∑ i : Fin 3, nesterBiv3 g0 x i j r s *
                    (pderiv3 i (fun y => ψ y r) x * w j x s +
                     ψ x r * pderiv3 i (fun y => w j y s) x)) =
              volForm3 g0 x *
                ∑ r : Fin 8, ∑ s : Fin 8, ∑ i : Fin 3,
                  nesterBiv3 g0 x i j r s *
                    (pderiv3 i (fun y => ψ y r) x * w j x s +
                     ψ x r * pderiv3 i (fun y => w j y s) x) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
          rw [hpull]
          congr 1
          rw [Finset.sum_comm]
          trans (∑ s : Fin 8, ∑ i : Fin 3, ∑ r : Fin 8,
            nesterBiv3 g0 x i j r s *
              (pderiv3 i (fun y => ψ y r) x * w j x s +
               ψ x r * pderiv3 i (fun y => w j y s) x))
          · refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          simp only [dotProduct, Matrix.mulVec, pderivSpinor3]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => by ring
        have hsplit :
            (∑ r : Fin 8, ∑ s : Fin 8,
              ((-volForm3 g0 x *
                ∑ i : Fin 3,
                  (spinConnMat3 g0 x i * nesterBiv3 g0 x i j -
                    nesterBiv3 g0 x i j * spinConnMat3 g0 x i) r s) *
                (ψ x r * w j x s) +
               volForm3 g0 x *
                ∑ i : Fin 3, nesterBiv3 g0 x i j r s *
                  (pderiv3 i (fun y => ψ y r) x * w j x s +
                   ψ x r * pderiv3 i (fun y => w j y s) x))) =
            (∑ r : Fin 8, ∑ s : Fin 8,
              (-volForm3 g0 x *
                ∑ i : Fin 3,
                  (spinConnMat3 g0 x i * nesterBiv3 g0 x i j -
                    nesterBiv3 g0 x i j * spinConnMat3 g0 x i) r s) *
                (ψ x r * w j x s)) +
            (∑ r : Fin 8, ∑ s : Fin 8,
              volForm3 g0 x *
                ∑ i : Fin 3, nesterBiv3 g0 x i j r s *
                  (pderiv3 i (fun y => ψ y r) x * w j x s +
                   ψ x r * pderiv3 i (fun y => w j y s) x)) := by
          simp_rw [Finset.sum_add_distrib]
        rw [hsplit, h1, h2, ← mul_add]

private lemma nester_witten_div_step2
    {g0 k0 : Sym2Field3}
    (hk_sym : IsSym2Tensor3 k0 Set.univ)
    (ψ : SpinorField3)
    (x : Vec3) :
    (∑ j : Fin 3,
      (-dotProduct (ψ x)
          ((∑ i : Fin 3,
            (spinConnMat3 g0 x i * nesterBiv3 g0 x i j -
             nesterBiv3 g0 x i j * spinConnMat3 g0 x i)).mulVec (senWittenCov3 g0 k0 ψ x j)) +
       ∑ i : Fin 3,
         (dotProduct (pderivSpinor3 i ψ x)
            ((nesterBiv3 g0 x i j).mulVec (senWittenCov3 g0 k0 ψ x j)) +
          dotProduct (ψ x)
            ((nesterBiv3 g0 x i j).mulVec
              (pderivSpinor3 i (fun y => senWittenCov3 g0 k0 ψ y j) x))))) =
    (∑ i : Fin 3, ∑ j : Fin 3,
      dotProduct (senWittenCov3 g0 k0 ψ x i)
        ((nesterBiv3 g0 x i j).mulVec (senWittenCov3 g0 k0 ψ x j))) +
    (∑ i : Fin 3, ∑ j : Fin 3,
      dotProduct (ψ x)
        ((nesterBiv3 g0 x i j).mulVec
          (pderivSpinor3 i (fun y => senWittenCov3 g0 k0 ψ y j) x +
           (senWittenConnMat3 g0 k0 x i).mulVec (senWittenCov3 g0 k0 ψ x j)))) := by
  let w : Fin 3 → SpinorField3 := fun j y => senWittenCov3 g0 k0 ψ y j
  change (∑ j : Fin 3,
      (-dotProduct (ψ x)
          ((∑ i : Fin 3,
            (spinConnMat3 g0 x i * nesterBiv3 g0 x i j -
             nesterBiv3 g0 x i j * spinConnMat3 g0 x i)).mulVec (w j x)) +
       ∑ i : Fin 3,
         (dotProduct (pderivSpinor3 i ψ x) ((nesterBiv3 g0 x i j).mulVec (w j x)) +
          dotProduct (ψ x) ((nesterBiv3 g0 x i j).mulVec (pderivSpinor3 i (w j) x))))) =
    (∑ i : Fin 3, ∑ j : Fin 3,
      dotProduct (w i x) ((nesterBiv3 g0 x i j).mulVec (w j x))) +
    (∑ i : Fin 3, ∑ j : Fin 3,
      dotProduct (ψ x)
        ((nesterBiv3 g0 x i j).mulVec
          (pderivSpinor3 i (w j) x + (senWittenConnMat3 g0 k0 x i).mulVec (w j x))))
  have heach_j : ∀ j : Fin 3,
      (-dotProduct (ψ x)
          ((∑ i : Fin 3,
            (spinConnMat3 g0 x i * nesterBiv3 g0 x i j -
             nesterBiv3 g0 x i j * spinConnMat3 g0 x i)).mulVec (w j x)) +
       ∑ i : Fin 3,
         (dotProduct (pderivSpinor3 i ψ x) ((nesterBiv3 g0 x i j).mulVec (w j x)) +
          dotProduct (ψ x) ((nesterBiv3 g0 x i j).mulVec (pderivSpinor3 i (w j) x)))) =
      ∑ i : Fin 3,
        (dotProduct (w i x) ((nesterBiv3 g0 x i j).mulVec (w j x)) +
         dotProduct (ψ x)
           ((nesterBiv3 g0 x i j).mulVec
             (pderivSpinor3 i (w j) x + (senWittenConnMat3 g0 k0 x i).mulVec (w j x)))) := by
    intro j
    have hpd_ψ : ∀ i : Fin 3,
        pderivSpinor3 i ψ x = w i x - (senWittenConnMat3 g0 k0 x i).mulVec (ψ x) := fun i => by
      dsimp [w]; unfold senWittenCov3; abel
    have hB_anti_j := sum_nesterBiv3_anticomm_extrinsic (g0 := g0) (hk_sym x (Set.mem_univ x)) j
    have hB_zero :
        dotProduct (ψ x)
          ((∑ i : Fin 3,
            (extrinsicConnMat3 g0 k0 x i * nesterBiv3 g0 x i j +
             nesterBiv3 g0 x i j * extrinsicConnMat3 g0 k0 x i)).mulVec (w j x)) = 0 := by
      rw [hB_anti_j, Matrix.zero_mulVec, dotProduct_zero]
    rw [Matrix.sum_mulVec, dotProduct_sum] at hB_zero ⊢
    simp_rw [hpd_ψ, sub_dotProduct, Matrix.sub_mulVec, dotProduct_sub,
      Matrix.add_mulVec, dotProduct_add] at hB_zero ⊢
    have hM_tr : ∀ i : Fin 3,
        dotProduct ((senWittenConnMat3 g0 k0 x i).mulVec (ψ x))
          ((nesterBiv3 g0 x i j).mulVec (w j x)) =
        -dotProduct (ψ x) ((spinConnMat3 g0 x i * nesterBiv3 g0 x i j).mulVec (w j x)) +
         dotProduct (ψ x) ((extrinsicConnMat3 g0 k0 x i * nesterBiv3 g0 x i j).mulVec (w j x)) := by
      intro i
      unfold senWittenConnMat3
      rw [Matrix.add_mulVec, add_dotProduct,
        dotProduct_mulVec_left, spinConnMat3_transpose,
        Matrix.neg_mulVec, dotProduct_neg, Matrix.mulVec_mulVec,
        dotProduct_mulVec_left, extrinsicConnMat3_transpose,
        Matrix.mulVec_mulVec]
    simp_rw [hM_tr]
    have hcov_split : ∀ i : Fin 3,
        dotProduct (ψ x)
          ((nesterBiv3 g0 x i j).mulVec
            (pderivSpinor3 i (w j) x + (senWittenConnMat3 g0 k0 x i).mulVec (w j x))) =
        dotProduct (ψ x) ((nesterBiv3 g0 x i j).mulVec (pderivSpinor3 i (w j) x)) +
        dotProduct (ψ x) ((nesterBiv3 g0 x i j * spinConnMat3 g0 x i).mulVec (w j x)) +
        dotProduct (ψ x) ((nesterBiv3 g0 x i j * extrinsicConnMat3 g0 k0 x i).mulVec (w j x)) := by
      intro i
      unfold senWittenConnMat3
      rw [Matrix.mulVec_add, dotProduct_add, Matrix.add_mulVec, Matrix.mulVec_add,
        dotProduct_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, add_assoc]
    simp_rw [hcov_split]
    simp only [Fin.sum_univ_three] at hB_zero ⊢
    linarith
  simp_rw [heach_j, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j i => dotProduct (w i x) ((nesterBiv3 g0 x i j).mulVec (w j x))),
      Finset.sum_comm (f := fun j i => dotProduct (ψ x)
        ((nesterBiv3 g0 x i j).mulVec
          (pderivSpinor3 i (w j) x + (senWittenConnMat3 g0 k0 x i).mulVec (w j x))))]

private lemma senWittenCov3_comm_eq_curv
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => k0 x i j))
    (hpos : IsRiemannianMetric3 g0 Set.univ)
    {ψ : SpinorField3}
    (hψ : ∀ r : Fin 8, ContDiff ℝ 2 (fun x => ψ x r))
    (x : Vec3) (i j : Fin 3) :
    (pderivSpinor3 i (fun y => senWittenCov3 g0 k0 ψ y j) x +
      (senWittenConnMat3 g0 k0 x i).mulVec (senWittenCov3 g0 k0 ψ x j)) -
    (pderivSpinor3 j (fun y => senWittenCov3 g0 k0 ψ y i) x +
      (senWittenConnMat3 g0 k0 x j).mulVec (senWittenCov3 g0 k0 ψ x i)) =
    (senWittenCurvMat3 g0 k0 x i j).mulVec (ψ x) := by
  obtain ⟨_, hc_E, _, _, _⟩ := contDiff_cholesky_all hg_smooth hpos
  obtain ⟨hc_omega, _, _, _, _, _, _, _⟩ := spinConn3_and_curv3_identities hg_smooth hpos
  have hcd_M : ∀ (q : Fin 3) (r s : Fin 8),
      ContDiff ℝ 1 (fun y => senWittenConnMat3 g0 k0 y q r s) := by
    intro q r s
    unfold senWittenConnMat3 spinConnMat3 extrinsicConnMat3
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    refine (contDiff_const.mul (ContDiff.sum fun c _ => ContDiff.sum fun d _ =>
      ((hc_omega q c d).of_le (by norm_num)).mul contDiff_const)).add ?_
    exact contDiff_const.mul (ContDiff.sum fun c _ =>
      (ContDiff.sum fun l _ => (hk_smooth q l).mul ((hc_E c l).of_le (by norm_num))).mul
        contDiff_const)
  have hdiff_ψ : ∀ r : Fin 8, DifferentiableAt ℝ (fun y => ψ y r) x :=
    fun r => ((hψ r).of_le (by norm_num)).differentiable one_ne_zero x
  have hdiff_M : ∀ (q : Fin 3) (r s : Fin 8),
      DifferentiableAt ℝ (fun y => senWittenConnMat3 g0 k0 y q r s) x :=
    fun q r s => (hcd_M q r s).differentiable one_ne_zero x
  ext r
  have hpd_w : ∀ p q : Fin 3,
      pderivSpinor3 p (fun y => senWittenCov3 g0 k0 ψ y q) x r =
        pderiv3 p (pderiv3 q (fun y => ψ y r)) x +
        (∑ s : Fin 8, pderiv3 p (fun y => senWittenConnMat3 g0 k0 y q r s) x * ψ x s) +
        (∑ s : Fin 8, senWittenConnMat3 g0 k0 x q r s * pderiv3 p (fun y => ψ y s) x) := by
    intro p q
    have hw_fn : (fun y => senWittenCov3 g0 k0 ψ y q r) =
        fun y => pderiv3 q (fun z => ψ z r) y +
          ∑ s : Fin 8, senWittenConnMat3 g0 k0 y q r s * ψ y s := by
      ext y; simp [senWittenCov3, pderivSpinor3, Matrix.mulVec, dotProduct]
    unfold pderivSpinor3
    rw [hw_fn]
    have hdiff_dψ : DifferentiableAt ℝ (pderiv3 q (fun y => ψ y r)) x :=
      (contDiff_pderiv3 q (hψ r)).differentiable one_ne_zero x
    rw [pderiv3_add p hdiff_dψ
      (DifferentiableAt.fun_sum fun s _ => (hdiff_M q r s).fun_mul (hdiff_ψ s)),
      pderiv3_sum p Finset.univ (fun s _ => (hdiff_M q r s).fun_mul (hdiff_ψ s))]
    have hprod :
        (∑ s : Fin 8, pderiv3 p (fun y => senWittenConnMat3 g0 k0 y q r s * ψ y s) x) =
        (∑ s : Fin 8, pderiv3 p (fun y => senWittenConnMat3 g0 k0 y q r s) x * ψ x s) +
        (∑ s : Fin 8, senWittenConnMat3 g0 k0 x q r s * pderiv3 p (fun y => ψ y s) x) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => pderiv3_mul p (hdiff_M q r s) (hdiff_ψ s)
    rw [hprod, add_assoc]
  have hmul_cov : ∀ p q : Fin 3,
      ((senWittenConnMat3 g0 k0 x p).mulVec (senWittenCov3 g0 k0 ψ x q)) r =
        (∑ s : Fin 8, senWittenConnMat3 g0 k0 x p r s * pderiv3 q (fun y => ψ y s) x) +
        (∑ t : Fin 8,
          (∑ s : Fin 8, senWittenConnMat3 g0 k0 x p r s * senWittenConnMat3 g0 k0 x q s t) *
          ψ x t) := by
    intro p q
    unfold senWittenCov3 pderivSpinor3
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    congr 1
    calc (∑ s : Fin 8, senWittenConnMat3 g0 k0 x p r s *
            ∑ t : Fin 8, senWittenConnMat3 g0 k0 x q s t * ψ x t)
        = ∑ s : Fin 8, ∑ t : Fin 8,
            (senWittenConnMat3 g0 k0 x p r s * senWittenConnMat3 g0 k0 x q s t) * ψ x t := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => (mul_assoc _ _ _).symm
      _ = ∑ t : Fin 8,
            (∑ s : Fin 8, senWittenConnMat3 g0 k0 x p r s * senWittenConnMat3 g0 k0 x q s t) *
            ψ x t := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun t _ => (Finset.sum_mul _ _ _).symm
  have hrhs :
      ((senWittenCurvMat3 g0 k0 x i j).mulVec (ψ x)) r =
        (∑ t : Fin 8, pderiv3 i (fun y => senWittenConnMat3 g0 k0 y j r t) x * ψ x t) -
        (∑ t : Fin 8, pderiv3 j (fun y => senWittenConnMat3 g0 k0 y i r t) x * ψ x t) +
        ((∑ t : Fin 8,
          (∑ s : Fin 8, senWittenConnMat3 g0 k0 x i r s * senWittenConnMat3 g0 k0 x j s t) *
          ψ x t) -
         (∑ t : Fin 8,
          (∑ s : Fin 8, senWittenConnMat3 g0 k0 x j r s * senWittenConnMat3 g0 k0 x i s t) *
          ψ x t)) := by
    simp only [Matrix.mulVec, dotProduct]
    unfold senWittenCurvMat3 pderivMat8_3
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply,
      add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  change (pderivSpinor3 i (fun y => senWittenCov3 g0 k0 ψ y j) x r +
      ((senWittenConnMat3 g0 k0 x i).mulVec (senWittenCov3 g0 k0 ψ x j)) r) -
    (pderivSpinor3 j (fun y => senWittenCov3 g0 k0 ψ y i) x r +
      ((senWittenConnMat3 g0 k0 x j).mulVec (senWittenCov3 g0 k0 ψ x i)) r) =
    ((senWittenCurvMat3 g0 k0 x i j).mulVec (ψ x)) r
  rw [hpd_w i j, hpd_w j i, hmul_cov i j, hmul_cov j i, hrhs, pderiv3_comm i j (hψ r) x]
  abel

private lemma antisymm_bilinear_half
    (B : Fin 3 → Fin 3 → Matrix (Fin 8) (Fin 8) ℝ)
    (hB : ∀ i j : Fin 3, B j i = -B i j)
    (v : Spinor8) (u : Fin 3 → Fin 3 → Spinor8) :
    (∑ i : Fin 3, ∑ j : Fin 3, dotProduct v ((B i j).mulVec (u i j))) =
      (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        dotProduct v ((B i j).mulVec (u i j - u j i)) := by
  have hswap :
      (∑ i : Fin 3, ∑ j : Fin 3, dotProduct v ((B i j).mulVec (u i j))) =
      -∑ i : Fin 3, ∑ j : Fin 3, dotProduct v ((B i j).mulVec (u j i)) := by
    calc (∑ i : Fin 3, ∑ j : Fin 3, dotProduct v ((B i j).mulVec (u i j)))
        = ∑ i : Fin 3, ∑ j : Fin 3, dotProduct v ((B j i).mulVec (u j i)) := by
          rw [Finset.sum_comm]
      _ = ∑ i : Fin 3, ∑ j : Fin 3, -dotProduct v ((B i j).mulVec (u j i)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hB i j, Matrix.neg_mulVec, dotProduct_neg]
      _ = -∑ i : Fin 3, ∑ j : Fin 3, dotProduct v ((B i j).mulVec (u j i)) := by
          simp only [Finset.sum_neg_distrib]
  have hsub : ∀ i j : Fin 3,
      dotProduct v ((B i j).mulVec (u i j - u j i)) =
      dotProduct v ((B i j).mulVec (u i j)) - dotProduct v ((B i j).mulVec (u j i)) := fun i j => by
    rw [Matrix.mulVec_sub, dotProduct_sub]
  simp_rw [hsub, Finset.sum_sub_distrib]
  linarith

/-- **Exact Pointwise Spacetime Nester–Witten Divergence Identity**:
For every `C³` Riemannian metric `g₀`, `C¹` symmetric `2`-tensor `k₀`, and `C²` spinor field
`ψ : ℝ³ → ℝ⁸` (without any maximal-slicing or decay assumption):
`∑_i ∂_i (volForm3(x) Y^i(ψ)(x)) = volForm3(x) * (∑_a ‖∇̂_{e_a} ψ‖² - ‖𝒟̂ ψ‖² + (1/4)(R(g₀) + (tr k₀)² - |k₀|²)‖ψ‖² + (1/2) ∑_{b,j} E_{bj}((div k₀)_j - ∂_j(tr k₀)) ψᵀ(e_b e₀)ψ)`. -/
theorem nester_witten_pointwise_identity
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => k0 x i j))
    (hpos : IsRiemannianMetric3 g0 Set.univ)
    (hk_sym : IsSym2Tensor3 k0 Set.univ)
    {ψ : SpinorField3}
    (hψ : ∀ r : Fin 8, ContDiff ℝ 2 (fun x => ψ x r))
    (x : Vec3) :
    (∑ i : Fin 3, pderiv3 i (fun y => volForm3 g0 y * nesterVec3 g0 k0 ψ y i) x) =
    volForm3 g0 x *
      ((∑ a : Fin 3,
          dotProduct (senWittenFrameCov3 g0 k0 ψ x a) (senWittenFrameCov3 g0 k0 ψ x a)) -
       dotProduct (senWittenDirac3 g0 k0 ψ x) (senWittenDirac3 g0 k0 ψ x) +
       (1 / 4 : ℝ) * (scalarCurvature3 g0 x + (covTrace3 g0 k0 x) ^ 2 - covNormSq3 g0 k0 x) *
         dotProduct (ψ x) (ψ x) +
       (1 / 2 : ℝ) * ∑ b : Fin 3, ∑ j : Fin 3,
         choleskyE g0 x b j * (covDiv3 g0 k0 x j - pderiv3 j (covTrace3 g0 k0) x) *
           dotProduct (ψ x) ((cliffBoost b).mulVec (ψ x))) := by
  rw [nester_witten_div_step1 hg_smooth hk_smooth hpos hψ x,
      nester_witten_div_step2 hk_sym ψ x]
  have hcurv_half :
      (∑ i : Fin 3, ∑ j : Fin 3,
        dotProduct (ψ x)
          ((nesterBiv3 g0 x i j).mulVec
            (pderivSpinor3 i (fun y => senWittenCov3 g0 k0 ψ y j) x +
             (senWittenConnMat3 g0 k0 x i).mulVec (senWittenCov3 g0 k0 ψ x j)))) =
      (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        dotProduct (ψ x) ((nesterBiv3 g0 x i j * senWittenCurvMat3 g0 k0 x i j).mulVec (ψ x)) := by
    rw [antisymm_bilinear_half (nesterBiv3 g0 x) (nesterBiv3_antisymm g0 x) (ψ x)
      (fun i j => pderivSpinor3 i (fun y => senWittenCov3 g0 k0 ψ y j) x +
        (senWittenConnMat3 g0 k0 x i).mulVec (senWittenCov3 g0 k0 ψ x j))]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [senWittenCov3_comm_eq_curv hg_smooth hk_smooth hpos hψ x i j, Matrix.mulVec_mulVec]
  rw [hcurv_half, ← nester_kinetic_diff (hpos x (Set.mem_univ x)) ψ,
      nester_commutator_contraction hg_smooth hk_smooth hpos hk_sym x (ψ x)]
  ring

/-- **Cutoff-Integrated Vacuum Spacetime Nester–Witten Identity**:
Under the 3D Einstein vacuum constraint equations `SatisfiesVacuumConstraints3 g0 k0 Set.univ`, for
every `C²` spinor field `ψ : ℝ³ → ℝ⁸` (not required to have compact support, e.g. `ψ = e_A + φ^{(A)}`)
and every compactly supported `C¹` cutoff `χ : ℝ³ → ℝ`:
`∫ χ(x) volForm3(x) (∑_a ‖∇̂_{e_a} ψ(x)‖² - ‖𝒟̂ ψ(x)‖²) dx = -∫ volForm3(x) (∑_i ∂_i χ(x) Y^i(ψ)(x)) dx`. -/
theorem nester_witten_vacuum_cutoff_integral
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => k0 x i j))
    (hvac : SatisfiesVacuumConstraints3 g0 k0 Set.univ)
    {ψ : SpinorField3}
    (hψ : ∀ r : Fin 8, ContDiff ℝ 2 (fun x => ψ x r))
    {χ : Vec3 → ℝ}
    (hχ : ContDiff ℝ 1 χ)
    (hχ_cpt : HasCompactSupport χ) :
    (∫ x : Vec3,
      χ x * volForm3 g0 x *
        ((∑ a : Fin 3,
            dotProduct (senWittenFrameCov3 g0 k0 ψ x a) (senWittenFrameCov3 g0 k0 ψ x a)) -
         dotProduct (senWittenDirac3 g0 k0 ψ x) (senWittenDirac3 g0 k0 ψ x))) =
    -∫ x : Vec3,
      volForm3 g0 x * ∑ i : Fin 3, pderiv3 i χ x * nesterVec3 g0 k0 ψ x i := by
  obtain ⟨_, hc_E, hc_vol, _, _⟩ := contDiff_cholesky_all hg_smooth hvac.riemannian
  obtain ⟨hc_omega, _, _, _, _, _, _, _⟩ := spinConn3_and_curv3_identities hg_smooth hvac.riemannian
  have hpt : ∀ x : Vec3,
      volForm3 g0 x *
        ((∑ a : Fin 3,
            dotProduct (senWittenFrameCov3 g0 k0 ψ x a) (senWittenFrameCov3 g0 k0 ψ x a)) -
         dotProduct (senWittenDirac3 g0 k0 ψ x) (senWittenDirac3 g0 k0 ψ x)) =
      ∑ i : Fin 3, pderiv3 i (fun y => volForm3 g0 y * nesterVec3 g0 k0 ψ y i) x := by
    intro x
    have hnw := nester_witten_pointwise_identity hg_smooth hk_smooth hvac.riemannian
      hvac.symExtrinsic hψ x
    rw [hnw, hvac.hamiltonian x (Set.mem_univ x)]
    have hmom : ∀ j : Fin 3, covDiv3 g0 k0 x j - pderiv3 j (covTrace3 g0 k0) x = 0 :=
      fun j => hvac.momentum x (Set.mem_univ x) j
    simp [hmom]
  let G : Fin 3 → Vec3 → ℝ := fun i y => volForm3 g0 y * nesterVec3 g0 k0 ψ y i
  have hG_cd : ∀ i : Fin 3, ContDiff ℝ 1 (G i) := by
    intro i
    refine (hc_vol.of_le (by norm_num)).mul ?_
    unfold nesterVec3 nesterBiv3 senWittenCov3 pderivSpinor3 senWittenConnMat3
      spinConnMat3 extrinsicConnMat3
    simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, Matrix.smul_apply, Pi.add_apply,
      Matrix.add_apply, smul_eq_mul]
    refine ContDiff.sum fun j _ => ContDiff.sum fun r _ =>
      ((hψ r).of_le (by norm_num)).mul (ContDiff.sum fun s _ => ?_)
    refine (ContDiff.sum fun a _ => ContDiff.sum fun b _ =>
      (((hc_E a i).of_le (by norm_num)).mul ((hc_E b j).of_le (by norm_num))).mul
        contDiff_const).mul ?_
    refine (contDiff_pderiv3 j (hψ s)).add (ContDiff.sum fun q _ =>
      ContDiff.mul ?_ ((hψ q).of_le (by norm_num)))
    refine (contDiff_const.mul (ContDiff.sum fun c _ => ContDiff.sum fun d _ =>
      ((hc_omega j c d).of_le (by norm_num)).mul contDiff_const)).add ?_
    exact contDiff_const.mul (ContDiff.sum fun c _ =>
      (ContDiff.sum fun l _ => (hk_smooth j l).mul ((hc_E c l).of_le (by norm_num))).mul
        contDiff_const)
  have hdχ_cpt : ∀ i : Fin 3, HasCompactSupport (pderiv3 i χ) := fun i => by
    refine HasCompactSupport.intro hχ_cpt.isCompact fun x hx => ?_
    have hzero_nhds : χ =ᶠ[nhds x] 0 := by
      rw [Filter.EventuallyEq, eventually_nhds_iff]
      exact ⟨(tsupport χ)ᶜ, fun y hy => image_eq_zero_of_notMem_tsupport hy,
        isOpen_compl_iff.mpr hχ_cpt.isCompact.isClosed, hx⟩
    simp [pderiv3, hzero_nhds.fderiv_eq]
  have hlhs_eq :
      (∫ x : Vec3,
        χ x * volForm3 g0 x *
          ((∑ a : Fin 3,
              dotProduct (senWittenFrameCov3 g0 k0 ψ x a) (senWittenFrameCov3 g0 k0 ψ x a)) -
           dotProduct (senWittenDirac3 g0 k0 ψ x) (senWittenDirac3 g0 k0 ψ x))) =
      ∑ i : Fin 3, ∫ x : Vec3, χ x * pderiv3 i (G i) x := by
    have h1 :
        (fun x : Vec3 =>
          χ x * volForm3 g0 x *
            ((∑ a : Fin 3,
                dotProduct (senWittenFrameCov3 g0 k0 ψ x a) (senWittenFrameCov3 g0 k0 ψ x a)) -
             dotProduct (senWittenDirac3 g0 k0 ψ x) (senWittenDirac3 g0 k0 ψ x))) =
        fun x : Vec3 => ∑ i : Fin 3, χ x * pderiv3 i (G i) x := by
      ext x
      rw [mul_assoc, hpt x, Finset.mul_sum]
    rw [h1, integral_finsetSum Finset.univ]
    intro i _
    exact (hχ.continuous.mul (contDiff_pderiv3 i (hG_cd i)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hχ_cpt.isCompact fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport hx])
  rw [hlhs_eq]
  simp_rw [fun i => integral_cutoff_pderiv3 i hχ hχ_cpt (hG_cd i)]
  rw [Finset.sum_neg_distrib]
  congr 1
  rw [← integral_finsetSum Finset.univ]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp [G]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  · intro i _
    exact ((contDiff_pderiv3 i hχ).continuous.mul (hG_cd i).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hdχ_cpt i).isCompact fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport hx])

/-- **Compactly Supported Vacuum Spacetime Nester–Witten Integral Identity**:
Under `SatisfiesVacuumConstraints3 g0 k0 Set.univ`, every compactly supported `C²` spinor field
`ψ : ℝ³ → ℝ⁸` satisfies exact `L²(g₀)` isometry between `senWittenDirac3` and `senWittenFrameCov3`:
`∫ volForm3(x) ‖𝒟̂ ψ(x)‖² dx = ∫ volForm3(x) (∑_a ‖∇̂_{e_a} ψ(x)‖²) dx`. -/
theorem nester_witten_vacuum_compactSupport_integral
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => k0 x i j))
    (hvac : SatisfiesVacuumConstraints3 g0 k0 Set.univ)
    {ψ : SpinorField3}
    (hψ : ∀ r : Fin 8, ContDiff ℝ 2 (fun x => ψ x r))
    (hψ_cpt : ∀ r : Fin 8, HasCompactSupport (fun x => ψ x r)) :
    (∫ x : Vec3, volForm3 g0 x *
      dotProduct (senWittenDirac3 g0 k0 ψ x) (senWittenDirac3 g0 k0 ψ x)) =
    ∫ x : Vec3, volForm3 g0 x *
      ∑ a : Fin 3,
        dotProduct (senWittenFrameCov3 g0 k0 ψ x a) (senWittenFrameCov3 g0 k0 ψ x a) := by
  let K : Set Vec3 := ⋃ r : Fin 8, tsupport fun x => ψ x r
  have hK : IsCompact K := isCompact_iUnion fun r => (hψ_cpt r).isCompact
  obtain ⟨R, hR_sub⟩ := hK.isBounded.subset_ball (0 : Vec3)
  let M : ℝ := max R 1 + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let χ : Vec3 → ℝ := fun x => standardLPCutoff3 ((1 / M) • x)
  have hη := isLittlewoodPaleyCutoff3_standard
  have hχ_cd : ContDiff ℝ 1 χ :=
    (hη.contDiff.of_le (by simp)).comp (contDiff_id.const_smul (1 / M))
  have hχ_cpt : HasCompactSupport χ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) (2 * M)) fun x hx => ?_
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    apply hη.eq_zero_of_two_le
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / M), one_div_mul_eq_div]
    exact (le_div_iff₀ hM_pos).mpr (le_of_lt hx)
  have hχ_one : ∀ x ∈ Metric.ball (0 : Vec3) M, χ x = 1 := fun x hx => by
    simp only [Metric.mem_ball, dist_zero_right] at hx
    apply hη.eq_one_of_le_one
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / M), one_div_mul_eq_div]
    exact (div_le_one hM_pos).mpr (le_of_lt hx)
  have hsub_ball : K ⊆ Metric.ball (0 : Vec3) M := fun x hx => by
    have hxR : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR_sub hx
    have hRM : R < M := by dsimp [M]; linarith [le_max_left R 1]
    simpa [Metric.mem_ball, dist_zero_right] using lt_trans hxR hRM
  have hψ_zero : ∀ x ∉ K, ψ x = 0 := fun x hx => by
    simp only [K, Set.mem_iUnion, not_exists] at hx
    ext r; exact image_eq_zero_of_notMem_tsupport (f := fun y => ψ y r) (hx r)
  have hcov_zero : ∀ x ∉ K, ∀ j : Fin 3, senWittenCov3 g0 k0 ψ x j = 0 := by
    intro x hx j
    have hzero_nhds : ∀ r : Fin 8, (fun y => ψ y r) =ᶠ[nhds x] 0 := fun r => by
      rw [Filter.EventuallyEq, eventually_nhds_iff]
      exact ⟨Kᶜ, fun y hy => congrFun (hψ_zero y hy) r, isOpen_compl_iff.mpr hK.isClosed, hx⟩
    unfold senWittenCov3 pderivSpinor3
    ext r
    have hpd0 : pderiv3 j (fun y => ψ y r) x = 0 := by
      simp [pderiv3, (hzero_nhds r).fderiv_eq]
    simp [hpd0, hψ_zero x hx]
  have hcut := nester_witten_vacuum_cutoff_integral hg_smooth hk_smooth hvac hψ hχ_cd hχ_cpt
  have hrhs0 :
      (∫ x : Vec3, volForm3 g0 x * ∑ i : Fin 3, pderiv3 i χ x * nesterVec3 g0 k0 ψ x i) = 0 := by
    have hpt0 : ∀ x : Vec3,
        volForm3 g0 x * ∑ i : Fin 3, pderiv3 i χ x * nesterVec3 g0 k0 ψ x i = 0 := fun x => by
      by_cases hx : x ∈ K
      · have hball : Metric.ball (0 : Vec3) M ∈ nhds x :=
          Metric.isOpen_ball.mem_nhds (hsub_ball hx)
        have hone_nhds : χ =ᶠ[nhds x] (fun _ => (1 : ℝ)) := by
          filter_upwards [hball] with y hy using hχ_one y hy
        have hd0 : ∀ i : Fin 3, pderiv3 i χ x = 0 := fun i => by
          simp [pderiv3, hone_nhds.fderiv_eq]
        simp [hd0]
      · have hY0 : ∀ i : Fin 3, nesterVec3 g0 k0 ψ x i = 0 := fun i => by
          unfold nesterVec3; simp [hψ_zero x hx]
        simp [hY0]
    simp [hpt0]
  rw [hrhs0, neg_zero] at hcut
  -- On `K`, `χ = 1`; outside `K`, both `∇̂_{e_a} ψ` and `𝒟̂ ψ` vanish!
  obtain ⟨_, hc_E, hc_vol, _, _⟩ := contDiff_cholesky_all hg_smooth hvac.riemannian
  obtain ⟨hc_omega, _, _, _, _, _, _, _⟩ := spinConn3_and_curv3_identities hg_smooth hvac.riemannian
  have hcd_cov : ∀ j : Fin 3, ∀ r : Fin 8,
      Continuous (fun x => senWittenCov3 g0 k0 ψ x j r) := by
    intro j r
    unfold senWittenCov3 pderivSpinor3 senWittenConnMat3 spinConnMat3 extrinsicConnMat3
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.add_apply,
      Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    refine (contDiff_pderiv3 j (hψ r)).continuous.add
      (continuous_finsetSum _ fun q _ => Continuous.mul ?_ (hψ q).continuous)
    refine (continuous_const.mul (continuous_finsetSum _ fun c _ =>
      continuous_finsetSum _ fun d _ => (hc_omega j c d).continuous.mul continuous_const)).add ?_
    exact continuous_const.mul (continuous_finsetSum _ fun c _ =>
      (continuous_finsetSum _ fun l _ => (hk_smooth j l).continuous.mul (hc_E c l).continuous).mul
        continuous_const)
  have hint_grad : Integrable (fun x : Vec3 =>
      volForm3 g0 x * ∑ a : Fin 3,
        dotProduct (senWittenFrameCov3 g0 k0 ψ x a) (senWittenFrameCov3 g0 k0 ψ x a)) := by
    refine (hc_vol.continuous.mul (continuous_finsetSum _ fun a _ =>
      continuous_finsetSum _ fun r _ => ?_)).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hK fun x hx => ?_)
    · unfold senWittenFrameCov3
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact (continuous_finsetSum _ fun i _ => (hc_E a i).continuous.mul (hcd_cov i r)).mul
        (continuous_finsetSum _ fun i _ => (hc_E a i).continuous.mul (hcd_cov i r))
    · have hf0 : ∀ a : Fin 3, senWittenFrameCov3 g0 k0 ψ x a = 0 := fun a => by
        unfold senWittenFrameCov3; simp [hcov_zero x hx]
      simp [hf0]
  have hint_dirac : Integrable (fun x : Vec3 =>
      volForm3 g0 x * dotProduct (senWittenDirac3 g0 k0 ψ x) (senWittenDirac3 g0 k0 ψ x)) := by
    refine (hc_vol.continuous.mul (continuous_finsetSum _ fun r _ => ?_)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun x hx => ?_)
    · unfold senWittenDirac3 cliffGamma3
      simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul]
      have hc : Continuous (fun x => ∑ i : Fin 3, ∑ s : Fin 8,
          (∑ a : Fin 3, choleskyE g0 x a i * cliffEa a r s) * senWittenCov3 g0 k0 ψ x i s) :=
        continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun s _ =>
          (continuous_finsetSum _ fun a _ => (hc_E a i).continuous.mul continuous_const).mul
            (hcd_cov i s)
      exact hc.mul hc
    · have hd0 : senWittenDirac3 g0 k0 ψ x = 0 := by
        unfold senWittenDirac3; simp [hcov_zero x hx]
      simp [hd0]
  have hdrop_χ :
      (∫ x : Vec3,
        χ x * volForm3 g0 x *
          ((∑ a : Fin 3,
              dotProduct (senWittenFrameCov3 g0 k0 ψ x a) (senWittenFrameCov3 g0 k0 ψ x a)) -
           dotProduct (senWittenDirac3 g0 k0 ψ x) (senWittenDirac3 g0 k0 ψ x))) =
      (∫ x : Vec3, volForm3 g0 x *
        ∑ a : Fin 3,
          dotProduct (senWittenFrameCov3 g0 k0 ψ x a) (senWittenFrameCov3 g0 k0 ψ x a)) -
      (∫ x : Vec3, volForm3 g0 x *
        dotProduct (senWittenDirac3 g0 k0 ψ x) (senWittenDirac3 g0 k0 ψ x)) := by
    rw [← integral_sub hint_grad hint_dirac]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases hx : x ∈ K
    · rw [hχ_one x (hsub_ball hx)]; ring
    · have hf0 : ∀ a : Fin 3, senWittenFrameCov3 g0 k0 ψ x a = 0 := fun a => by
        unfold senWittenFrameCov3; simp [hcov_zero x hx]
      have hd0 : senWittenDirac3 g0 k0 ψ x = 0 := by
        unfold senWittenDirac3; simp [hcov_zero x hx]
      simp [hf0, hd0]
  linarith

end TruthMines.LukMoschidisProblem22
end
