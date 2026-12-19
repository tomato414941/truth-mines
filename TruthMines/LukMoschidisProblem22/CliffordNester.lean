module

public import TruthMines.VacuumTrappedSurfaces.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Realified 8D Dirac–Clifford algebra and Nester bivector identities

Kernel-verified algebraic backbone (`0 sorry`, `0 native_decide`) for the 3D spacetime
Nester–Witten spinor identity on `ℝ⁸ ≅ ℂ⁴`:

* Explicit `{0, ±1}`-valued `8 × 8` matrices `cliffE0` (`e₀ᵀ = e₀`, `e₀² = I₈`) and `cliffEa a`
  (`e_aᵀ = -e_a`, `e_a e_b + e_b e_a = -2 δ_{ab} I₈`, `e₀ e_a + e_a e₀ = 0`).
* Symmetric-part expectation identities for Nester's spatial bivector `e_{[a} e_{b]}` contracted
  against spatial spin-connection bivectors `e_{[c} e_{d]}` (ADM energy integrand) and against
  extrinsic-curvature boost generators `e_c e₀` (vacuum momentum tensor density).
* Frobenius trace orthogonality of the 6 Lorentz Lie-algebra generators
  `{e₁e₂, e₂e₃, e₃e₁, e₁e₀, e₂e₀, e₃e₀}` and explicit `±1` boost eigenvectors of `e_a e₀`.
-/

@[expose] public section

noncomputable section

open Matrix

namespace TruthMines.LukMoschidisProblem22

/-- Integer `8 × 8` timelike Dirac matrix `e₀ = diag(I₄, -I₄)`. -/
def cliffE0Z : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.diagonal fun i : Fin 8 => if i.val < 4 then 1 else -1

/-- Realified `4 × 4` quaternion blocks `M₁ = i σ₁`, `M₂ = i σ₂`, `M₃ = i σ₃` over `ℤ`. -/
def blockMZ (a : Fin 3) (r c : Fin 4) : ℤ :=
  match a.val, r.val, c.val with
  | 0, 0, 3 => -1 | 0, 1, 2 => 1  | 0, 2, 1 => -1 | 0, 3, 0 => 1
  | 1, 0, 2 => 1  | 1, 1, 3 => 1  | 1, 2, 0 => -1 | 1, 3, 1 => -1
  | 2, 0, 1 => -1 | 2, 1, 0 => 1  | 2, 2, 3 => 1  | 2, 3, 2 => -1
  | _, _, _ => 0

/-- Integer `8 × 8` spatial Clifford matrices `e_a` (`a ∈ Fin 3`). -/
def cliffEaZ (a : Fin 3) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j : Fin 8 =>
    if h1 : i.val < 4 then
      if h2 : j.val < 4 then 0
      else blockMZ a ⟨i.val, h1⟩ ⟨j.val - 4, by omega⟩
    else
      if h2 : j.val < 4 then blockMZ a ⟨i.val - 4, by omega⟩ ⟨j.val, h2⟩
      else 0

/-- Twice Nester's spatial bivector `2 e_{[a} e_{b]} = e_a e_b - e_b e_a` over `ℤ`. -/
def cliffBiv2Z (a b : Fin 3) : Matrix (Fin 8) (Fin 8) ℤ :=
  cliffEaZ a * cliffEaZ b - cliffEaZ b * cliffEaZ a
lemma cliffE0Z_transpose : cliffE0Zᵀ = cliffE0Z := by decide
lemma cliffE0Z_sq : cliffE0Z * cliffE0Z = 1 := by decide
lemma cliffEaZ_transpose : ∀ a : Fin 3, (cliffEaZ a)ᵀ = -cliffEaZ a := by decide
lemma cliffE0Z_anticomm : ∀ a : Fin 3, cliffE0Z * cliffEaZ a + cliffEaZ a * cliffE0Z = 0 := by decide

lemma cliffEaZ_anticomm :
    ∀ a b : Fin 3,
      cliffEaZ a * cliffEaZ b + cliffEaZ b * cliffEaZ a =
        (if a = b then (-2 : ℤ) else 0) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by decide

lemma nester_spatial_symm_Z :
    ∀ a b c d : Fin 3,
      cliffBiv2Z a b * cliffBiv2Z c d + (cliffBiv2Z a b * cliffBiv2Z c d)ᵀ =
        (-8 * ((if a = c ∧ b = d then (1 : ℤ) else 0) -
               (if a = d ∧ b = c then (1 : ℤ) else 0))) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by decide

lemma nester_momentum_symm_Z :
    ∀ a b c : Fin 3,
      cliffBiv2Z a b * (cliffEaZ c * cliffE0Z) +
        (cliffBiv2Z a b * (cliffEaZ c * cliffE0Z))ᵀ =
        (4 * (if a = c then (1 : ℤ) else 0)) • (cliffEaZ b * cliffE0Z) -
        (4 * (if b = c then (1 : ℤ) else 0)) • (cliffEaZ a * cliffE0Z) := by decide

/-- The 6 Lorentz Lie-algebra generators `{e₁e₂, e₂e₃, e₃e₁, e₁e₀, e₂e₀, e₃e₀}` over `ℤ`. -/
def lorentzGenZ (k : Fin 6) : Matrix (Fin 8) (Fin 8) ℤ :=
  match k.val with
  | 0 => cliffEaZ 0 * cliffEaZ 1
  | 1 => cliffEaZ 1 * cliffEaZ 2
  | 2 => cliffEaZ 2 * cliffEaZ 0
  | 3 => cliffEaZ 0 * cliffE0Z
  | 4 => cliffEaZ 1 * cliffE0Z
  | 5 => cliffEaZ 2 * cliffE0Z
  | _ => 0

lemma lorentzGenZ_trace_ortho :
    ∀ k l : Fin 6,
      Matrix.trace ((lorentzGenZ k)ᵀ * lorentzGenZ l) = if k = l then (8 : ℤ) else 0 := by decide

/-- Explicit `+1` boost eigenvectors in `ℤ⁸` of `e_a e₀` with squared Euclidean norm `2`. -/
def boostEigVecPosZ (a : Fin 3) : Fin 8 → ℤ :=
  match a.val with
  | 0 => ![1, 0, 0, 0, 0, 0, 0, 1]
  | 1 => ![1, 0, 0, 0, 0, 0, -1, 0]
  | _ => ![1, 0, 0, 0, 0, 1, 0, 0]

/-- Explicit `-1` boost eigenvectors in `ℤ⁸` of `e_a e₀` with squared Euclidean norm `2`. -/
def boostEigVecNegZ (a : Fin 3) : Fin 8 → ℤ :=
  match a.val with
  | 0 => ![1, 0, 0, 0, 0, 0, 0, -1]
  | 1 => ![1, 0, 0, 0, 0, 0, 1, 0]
  | _ => ![1, 0, 0, 0, 0, -1, 0, 0]

lemma boostEigVecZ_check :
    ∀ a : Fin 3,
      dotProduct (boostEigVecPosZ a) (boostEigVecPosZ a) = 2 ∧
      dotProduct (boostEigVecNegZ a) (boostEigVecNegZ a) = 2 ∧
      (cliffEaZ a * cliffE0Z).mulVec (boostEigVecPosZ a) = boostEigVecPosZ a ∧
      (cliffEaZ a * cliffE0Z).mulVec (boostEigVecNegZ a) = -boostEigVecNegZ a := by decide

/-- Real `8 × 8` timelike Dirac matrix `e₀` on `ℝ⁸`. -/
def cliffE0 : Matrix (Fin 8) (Fin 8) ℝ :=
  (Int.castRingHom ℝ).mapMatrix cliffE0Z

/-- Real `8 × 8` spatial Clifford matrices `e_a` (`a ∈ Fin 3`) on `ℝ⁸`. -/
def cliffEa (a : Fin 3) : Matrix (Fin 8) (Fin 8) ℝ :=
  (Int.castRingHom ℝ).mapMatrix (cliffEaZ a)

/-- Real Nester spatial bivector `e_{[a} e_{b]} = (1/2)(e_a e_b - e_b e_a)` on `ℝ⁸`. -/
def cliffBiv (a b : Fin 3) : Matrix (Fin 8) (Fin 8) ℝ :=
  (1 / 2 : ℝ) • (cliffEa a * cliffEa b - cliffEa b * cliffEa a)

lemma cliffBiv_antisymm (a b : Fin 3) : cliffBiv a b = -cliffBiv b a := by
  unfold cliffBiv
  ext i j
  simp [Matrix.sub_apply]
  ring

end TruthMines.LukMoschidisProblem22
end
