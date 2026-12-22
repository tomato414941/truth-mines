module

public import TruthMines.Core.Geometry.Lorentzian.TimelikeFrame
public import TruthMines.BlackHoleUniqueness.OpenMetricRealization
import TruthMines.BlackHoleUniqueness.WeylErnstVacuum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The exact Lorentz signature in the native four-dimensional metric interface

The normalized-observer definition and the existing determinant/time/space
criterion use the same bilinear form. The reverse direction is invariant under
any tangent basis, not just an orthogonal one.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.BlackHoleUniqueness.ManifoldVacuum
open ManifoldKilling.OpenModel
local notation "I₄" => 𝓘(ℝ,Vec4)

/-- The actual application matrix contraction agrees on all vectors with Mathlib's basis pairing. -/
theorem matrixPair4_eq_bilinForm4 (A : Matrix (Fin 4) (Fin 4) ℝ) (v w : Vec4) :
    matrixPair4 A v w = bilinForm4 A v w := by
  change (Matrix.toBilin (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis A) v w = _
  rw [Matrix.toBilin_apply]
  unfold bilinForm4
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change v i * A i j * w j = A i j * v i * w j
  ring

/-- The application's four-dimensional matrix-signature certificate supplies a
unit timelike vector with a positive orthogonal complement, on the original fibre. -/
theorem matrix4_index_one (A : Matrix (Fin 4) (Fin 4) ℝ) (h : IsLorentzianMatrix4 A) :
    ∃ t : Vec4, matrixPair4 A t t = -1 ∧
      ∀ v : Vec4, matrixPair4 A t v = 0 → v ≠ 0 → 0 < matrixPair4 A v v := by
  let B := Matrix.toBilin (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis A
  obtain ⟨t,ht⟩ := h.timelike_exists
  obtain ⟨e₁,e₂,e₃,he⟩ := h.spacelike3_exists
  let S : (Fin 3 → ℝ) →ₗ[ℝ] Vec4 :=
    (LinearMap.proj 0).smulRight e₁ + (LinearMap.proj 1).smulRight e₂ + (LinearMap.proj 2).smulRight e₃
  have hd : Module.finrank ℝ Vec4 = Module.finrank ℝ (Fin 3 → ℝ) + 1 := by
    simp [Vec4]
  have hB : B.IsSymm := (Matrix.isSymm_toBilin_iff_isSymm _).2 h.isSymm
  have hS (w : Fin 3 → ℝ) (hw : w ≠ 0) : 0 < B (S w) (S w) := by
    have hh : w 0 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0 := by
      by_contra! hh
      apply hw
      funext i
      fin_cases i <;> simp [hh]
    change 0 < matrixPair4 A (w 0 • e₁ + w 1 • e₂ + w 2 • e₃) (w 0 • e₁ + w 1 • e₂ + w 2 • e₃)
    rw [matrixPair4_eq_bilinForm4]
    exact he _ _ _ hh
  have hneg : B t t < 0 := by
    change matrixPair4 A t t < 0
    rw [matrixPair4_eq_bilinForm4]
    exact ht
  exact Inertia.normalized_timelike_of_spacelike_frame B hB S hd hS hneg

/-- Associate a genuine smooth intrinsic Lorentzian metric to the signed coordinate field.
No choices of a continuous or oriented timelike vector field are made. -/
def lorentzianOfComponents (U : TopologicalSpace.Opens Vec4) (h : Sym2Field4)
    (hs : ∀ i j : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => h z i j) U)
    (hL : IsLorentzianMetric4 h U) : LorentzianMetric I₄ U where
  toPseudoRiemannianMetric := metricOfComponents U h hs (fun z hz => (hL z hz).isSymm)
    (fun z hz => ne_of_lt (hL z hz).det_neg)
  index_one := fun x => matrix4_index_one _ (hL x x.prop)

/-- In every four-dimensional basis, intrinsic index one gives the full original
matrix certificate, including the strict determinant sign and a codimension-one positive frame. -/
theorem matrix4_of_index_one {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm) (b : Module.Basis (Fin 4) ℝ V)
    {t : V} (ht : B t t = -1) (hp : ∀ v : V, B t v = 0 → v ≠ 0 → 0 < B v v) :
    IsLorentzianMatrix4 (B.toMatrix b) := by
  have hd : Module.finrank ℝ V = 3+1 := by simp [Module.finrank_eq_card_basis b]
  obtain ⟨e,he0,heo,hep⟩ := Inertia.exists_adapted_timelike_basis B hB hd ht hp
  let a₁ := B (e 1) (e 1)
  let a₂ := B (e 2) (e 2)
  let a₃ := B (e 3) (e 3)
  have h1 : 0 < a₁ := hep 0
  have h2 : 0 < a₂ := hep 1
  have h3 : 0 < a₃ := hep 2
  have h0 : B (e 0) (e 0) = -1 := by simpa only [he0] using ht
  let G : Matrix (Fin 4) (Fin 4) ℝ := !![-1,0,0,0; 0,a₁,0,0; 0,0,a₂,0; 0,0,0,a₃]
  have hG : B.toMatrix e = G := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    fin_cases i <;> fin_cases j <;> first | exact h0 | exact heo (by decide) | rfl
  have hl : IsLorentzianMatrix4 G :=
    isLorentzianMatrix4_block211 (p := -1) (q₀ := 0) (s := a₃) (g₁ := a₁) (g₂ := a₂)
      (by linarith) h1 h2
  have hJ : IsUnit (e.toMatrix b).det := e.isUnit_det b
  rw [← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix e b B, hG]
  exact isLorentzianMatrix4_conj hl hJ

end TruthMines.BlackHoleUniqueness.ManifoldVacuum
