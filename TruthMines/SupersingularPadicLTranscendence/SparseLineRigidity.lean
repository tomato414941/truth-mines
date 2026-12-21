module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TruthMines.SupersingularPadicLTranscendence.PollackHalfLogIndependence

/-!
# Sparse Primitive-Line Rigidity at Nonzero Supersingular Trace

Establishes §1 of the functional transcendence program: for any prime `p`, any finite extension
`L / ℚ_[p]` inside `ℂ_[p]`, and any nonzero trace parameter `a ∈ L` of positive slope `v_p(a) ≥ 1/2`
(`‖a‖ ≤ p^{-1/2}`), no nonzero binary homogeneous polynomial `P(X; W₀, W₁)` of degree `d ≥ 1` with
coefficients in `LBoundedPowerSeries p L` (`L⟦X⟧ ∩ BoundedPowerSeries ℂ_[p]`, whose fraction field
inside `BoundedMeromorphicField ℂ_[p]` equals `Frac(𝒪_L⟦X⟧)`) vanishes on the primitive left kernel
line `ℓ_{m+1}(1 + z_m)` of `H_{m+1}(z_m) = C_1(z_m) ⋯ C_{m+1}(z_m)` along infinitely many layers `m`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Matrix PowerSeries BigOperators
open PowerSeries

namespace TruthMines.SupersingularPadicLTranscendence

section SparseLineRigidityDefs

/-- The subring `L⟦X⟧_bdd ⊂ BoundedPowerSeries ℂ_[p]` of uniformly coefficient-bounded
formal power series whose Taylor coefficients all lie in an intermediate field
`L : IntermediateField ℚ_[p] ℂ_[p]` (when `[FiniteDimensional ℚ_[p] L]`, `L` is discretely valued
so `Frac(LBoundedPowerSeries p L) = Frac(𝒪_L⟦X⟧)` inside `BoundedMeromorphicField ℂ_[p]`). -/
def LBoundedPowerSeries (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ_[p] ℂ_[p]) :
    Subring (BoundedPowerSeries ℂ_[p]) where
  carrier := { f | ∀ n : ℕ, coeff n (f : ℂ_[p]⟦X⟧) ∈ L }
  mul_mem' {f g} hf hg n := by
    change coeff n ((f : ℂ_[p]⟦X⟧) * (g : ℂ_[p]⟦X⟧)) ∈ L
    rw [coeff_mul]
    exact sum_mem fun ij _ ↦ mul_mem (hf ij.1) (hg ij.2)
  one_mem' n := by
    change coeff n (1 : ℂ_[p]⟦X⟧) ∈ L
    rcases eq_or_ne n 0 with rfl | hn
    · simp [one_mem]
    · simp [coeff_one, hn, zero_mem]
  add_mem' {f g} hf hg n := by
    change coeff n ((f : ℂ_[p]⟦X⟧) + (g : ℂ_[p]⟦X⟧)) ∈ L
    rw [map_add]
    exact add_mem (hf n) (hg n)
  zero_mem' n := by
    change coeff n (0 : ℂ_[p]⟦X⟧) ∈ L
    simp [zero_mem]
  neg_mem' {f} hf n := by
    change coeff n (-(f : ℂ_[p]⟦X⟧)) ∈ L
    rw [map_neg]
    exact neg_mem (hf n)

/-- Evaluation homomorphism `LBoundedPowerSeries p L →+* ℂ_[p]` at any open-disc point `z ∈ ℂ_[p]`
with `‖z‖ < 1`. -/
def evalLBoundedHom {p : ℕ} [Fact p.Prime] {L : IntermediateField ℚ_[p] ℂ_[p]}
    {z : ℂ_[p]} (hz : ‖z‖ < 1) : LBoundedPowerSeries p L →+* ℂ_[p] :=
  (evalDiscHom hz).comp
    ((boundedToOpenDiscAlgHom ℂ_[p]).toRingHom.comp (LBoundedPowerSeries p L).subtype)

/-- Column-coordinate step matrix `C_{k+1}(X) = [[a, 1], [-F_{k+1}(1 + X), 0]]` with general
scalar trace `a ∈ K`. -/
def colStepGenDisc {K : Type*} [NormedField K] [IsUltrametricDist K]
    (p : ℕ) (a : K) (k : ℕ) : Matrix (Fin 2) (Fin 2) (OpenUnitDiscSeries K) :=
  !![discC a, 1; -phiStepDisc p k, 0]

/-- Finite column-coordinate product `H_n(X) = C_1(X) ⋯ C_n(X)` with general scalar trace `a ∈ K`. -/
def colHnGenDisc {K : Type*} [NormedField K] [IsUltrametricDist K]
    (p : ℕ) (a : K) : ℕ → Matrix (Fin 2) (Fin 2) (OpenUnitDiscSeries K)
  | 0 => 1
  | n + 1 => colHnGenDisc p a n * colStepGenDisc p a n

lemma colHnGenDisc_intCast {K : Type*} [NormedField K] [IsUltrametricDist K]
    (p : ℕ) (a : ℤ) (n : ℕ) :
    colHnGenDisc (K := K) p (a : K) n = colHnDisc (K := K) p a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [colHnGenDisc, colHnDisc, ih]
    rfl

/-- Specialization `P(z; w₀, w₁) ∈ ℂ_[p]` of a binary polynomial
`P : MvPolynomial (Fin 2) (LBoundedPowerSeries p L)` at an open-disc point `z` (`‖z‖ < 1`) and row
vector `w : Fin 2 → ℂ_[p]`. -/
def evalBinFormLBounded {p : ℕ} [Fact p.Prime] {L : IntermediateField ℚ_[p] ℂ_[p]}
    {z : ℂ_[p]} (hz : ‖z‖ < 1)
    (P : MvPolynomial (Fin 2) (LBoundedPowerSeries p L)) (w : Fin 2 → ℂ_[p]) : ℂ_[p] :=
  MvPolynomial.eval₂ (evalLBoundedHom hz) w P

/-- **Sparse Primitive-Line Rigidity at Nonzero Supersingular Trace**:
for every prime `p`, every finite extension `L / ℚ_[p]` inside `ℂ_[p]`, every embedding
`ι : ℂ →+* ℂ_[p]`, every nonzero trace parameter `a ∈ L` (`a ≠ 0`) of slope `v_p(a) ≥ 1/2`
(`‖a‖ ≤ p^{-1/2}`), every degree `d ≥ 1`, and every nonzero binary homogeneous polynomial
`P : MvPolynomial (Fin 2) (LBoundedPowerSeries p L)` of degree `d`, there does not exist an
infinite set of layers `m : ℕ` admitting a shifted primitive `p^{m+1}`-th root
`z ∈ primRootSet p m ι` and a nonzero left kernel vector `w : Fin 2 → ℂ_[p]` (`w ≠ 0`,
`w ᵥ* H_{m+1}(z) = 0`) on which `P(z; w) = 0`. -/
theorem sparse_primitive_line_rigidity
    (p : ℕ) [Fact p.Prime]
    (L : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L]
    (ι : ℂ →+* ℂ_[p])
    {a : ℂ_[p]} (haL : a ∈ L) (ha_ne : a ≠ 0)
    (ha_slope : ‖a‖ ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)))
    {d : ℕ} (hd : 1 ≤ d)
    {P : MvPolynomial (Fin 2) (LBoundedPowerSeries p L)}
    (hPhom : P.IsHomogeneous d) (hP_ne : P ≠ 0) :
    ¬ Set.Infinite { m : ℕ |
      ∃ (z : ℂ_[p]) (hz : z ∈ primRootSet p m ι) (w : Fin 2 → ℂ_[p]),
        w ≠ 0 ∧
        w ᵥ* (colHnGenDisc (K := ℂ_[p]) p a (m + 1)).map
          (evalDiscHom (mem_primRootSet_norm_lt_one ι hz)) = 0 ∧
        evalBinFormLBounded (mem_primRootSet_norm_lt_one ι hz) P w = 0 } := by
  sorry

end SparseLineRigidityDefs

end TruthMines.SupersingularPadicLTranscendence

end
