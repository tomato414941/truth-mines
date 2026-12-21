module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import TruthMines.QuarticCMHochschildRank.Basic

/-!
# Two-Place `36`-Dimensional Subalgebra and Weight-Space Rank Matrices

This module sets up the `36`-dimensional two-place cohomology subalgebra
`TwoPlaceCoh K = Fin 6 → Fin 6 → K` (with basis `θ₁^i θ₂^j` for `0 ≤ i, j ≤ 4` and Weil classes
`w₁, w₂` at index `5`), its canonical embedding `twoPlaceEmbed` into Mathlib's
`DolbeaultCohomology K 8 = ExteriorAlgebra K (CotangentSpace K 8)`, and the Theorem 41
weight-space matrices (`hankel`, `kernelBase`, `kernelMatrix`, `contractionNumber`) together with
Galois-conjugacy symmetry of full-rank strata (`map_hankel`, `map_block`, `both_full`,
`maximal_of_full`).
-/

@[expose] public section
noncomputable section

namespace TruthMines.QuarticCMHochschildRank

open Matrix
open scoped BigOperators

/-- `5 × 5` matrix of polynomial Chern-character derivatives `e_{ij}` (`0 ≤ i, j ≤ 4`). -/
abbrev Entry (K : Type*) := Matrix (Fin 5) (Fin 5) K

/-- Single-place basis index `{0, 1, 2, 3, 4, 5}` representing `(1, θ, θ², θ³, θ⁴, w)`. -/
abbrev Place := Fin 6

/-- `36`-dimensional two-place character/cohomology table `Place → Place → K`. -/
abbrev TwoPlaceCoh (K : Type*) := Place → Place → K

/-- Index set for the `12` mixed Hankel columns (`Fin 3 × Fin 4`). -/
abbrev MixedCol := Fin 3 × Fin 4

/-- Column index set `Fin 6 ⊕ MixedCol ⊕ MixedCol` (`6 + 12 + 12 = 30` columns) of the `4 × 30`
coupled weight-space matrix `kernelMatrix`. -/
abbrev BlockCol := Fin 6 ⊕ MixedCol ⊕ MixedCol

section TwoPlaceAlgebraAndMatrices

variable {K : Type*} [Field K]

/-- Single-place basis element `placeBasisForm u off a ∈ DolbeaultCohomology K 8`:
`θ_p(u)^a` for `0 ≤ a ≤ 4`, and `w_p(u)` for `a = 5`. -/
def placeBasisForm (u : K) (off : Fin 2) (a : Place) : DolbeaultCohomology K 8 :=
  if a.val < 5 then placeThetaForm u off ^ a.val else placeWeilForm u off

/-- Canonical `K`-linear embedding of `TwoPlaceCoh K` into `DolbeaultCohomology K 8`. -/
def twoPlaceEmbed (u v : K) : TwoPlaceCoh K →ₗ[K] DolbeaultCohomology K 8 where
  toFun f := ∑ a : Place, ∑ b : Place, f a b • (placeBasisForm u 0 a * placeBasisForm v 1 b)
  map_add' f g := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, ← Finset.smul_sum]

/-- Structure constants of the single-place `6`-dimensional subalgebra `K[θ, w]/(θ⁵, θ w, w² - u θ⁴)`. -/
def placeMulCoeff (u : K) (i j k : Place) : K :=
  if i = 0 then if j = k then 1 else 0
  else if j = 0 then if i = k then 1 else 0
  else if i = 5 ∧ j = 5 ∧ k = 4 then u
  else if k.val ≤ 4 ∧ i.val + j.val = k.val then 1 else 0

/-- Cup / exterior product on `TwoPlaceCoh K`. -/
def twoPlaceCup (u v : K) (f g : TwoPlaceCoh K) : TwoPlaceCoh K := fun i j =>
  ∑ a : Place, ∑ b : Place, ∑ c : Place, ∑ d : Place,
    f a b * g c d * placeMulCoeff u a c i * placeMulCoeff v b d j

/-- Multiplicative identity `1` in `TwoPlaceCoh K`. -/
def twoPlaceUnit : TwoPlaceCoh K := fun i j => if i = 0 ∧ j = 0 then 1 else 0

/-- Degree-`(k, k)` component of the two-place character in `TwoPlaceCoh K`. -/
def twoPlaceCh (e : Entry K) (k : ℕ) : TwoPlaceCoh K := fun i j =>
  if hi : i.val < 5 then
    if hj : j.val < 5 then
      if i.val + j.val = k then
        e ⟨i.val, hi⟩ ⟨j.val, hj⟩ / ((i.val.factorial : K) * (j.val.factorial : K))
      else 0
    else if i = 0 ∧ k = 2 then 1 else 0
  else if j = 0 ∧ k = 2 then 1 else 0

/-- `2 × 15` place-1 Hankel catalecticant matrix `[e_{j₁ + i + 1, j₂}]` (`i ∈ Fin 2`,
`j = (j₁, j₂) ∈ Fin 3 × Fin 5`). -/
def hankel (e : Entry K) : Matrix (Fin 2) (Fin 3 × Fin 5) K :=
  Matrix.of fun i j => e ⟨j.1.val + i.val + 1, by omega⟩ j.2

/-- `4 × 6` pure weight-space block `kernelBase u e` over `K` obtained from Bhattacharjee–Bhattacharya
Theorem 41 (`https://www.preprints.org/manuscript/202611.0672`) by diagonal row/column rescaling
over `K` without adjoining fourth roots of `12 u`: in Theorem 41's normalized parameter
`κ = (12 u)^(1/4)`, scaling rows by `(κ⁻¹, κ⁻², κ, 1)` and pure columns by
`(1, κ⁻¹, κ⁻², 12 u κ², 12 u κ, 12 u)` clears all fractional powers of `12 u` while preserving rank
over any field `K` with `12 u ≠ 0`. -/
def kernelBase (u : K) (e : Entry K) : Matrix (Fin 4) (Fin 6) K :=
  !![ e 1 0, e 2 0, -e 3 0, 0, -6 * u, 0
    ; e 2 0, e 3 0, -e 4 0, -12 * u, 0, 0
    ; 0, 1 / 2, 0, e 1 0, -e 2 0, -e 3 0
    ; -1, 0, 0, e 2 0, -e 3 0, -e 4 0 ]

/-- Mixed column `(e_{j₁ + 1, j₂ + 1}, e_{j₁ + 2, j₂ + 1})` of `hankel e`. -/
def mixCol (e : Entry K) (j : MixedCol) (i : Fin 2) : K :=
  hankel e i (j.1, j.2.succ)

/-- Full `4 × 30` coupled weight-space block `kernelMatrix u e` combining the `6` pure rescaled
columns `kernelBase u e` with two diagonal copies `(mixCol e k, 0)` and `(0, mixCol e k)` of the
`12` mixed Hankel columns (`6 + 12 + 12 = 30` columns). -/
def kernelMatrix (u : K) (e : Entry K) : Matrix (Fin 4) BlockCol K :=
  Matrix.of fun i j => match j with
  | .inl k => kernelBase u e i k
  | .inr (.inl k) => ![mixCol e k 0, mixCol e k 1, 0, 0] i
  | .inr (.inr k) => ![0, 0, mixCol e k 0, mixCol e k 1] i

/-- Presence of at least one nonzero mixed polynomial entry `e_{i+1, j+1} ≠ 0` (`1 ≤ i+1, j+1 ≤ 4`). -/
def hasMix (e : Entry K) : Prop :=
  ∃ i j : Fin 4, e i.succ j.succ ≠ 0

open Classical in
/-- Weight-space block-rank formula `72 + 16 μ + 4(rk H₁ + rk H₂) + rk K₁ + rk K₂`, proved in
`hochschildContractionRank2_eq_contractionNumber` to equal the genuine exterior-algebra degree-2
Hochschild contraction rank `hochschildContractionRank2 (quarticCMCharacter u v e)` whenever
`u ≠ 0` and `v ≠ 0` in characteristic zero.

In Bhattacharjee–Bhattacharya Theorem 41, the `15` general contraction-rank strata in `[80, 112]`
are written as `64 + 16 μ + 4(ρ₁ + ρ₂) + R₁ + R₂`, where `64` counts the cross-place mixed block
when `μ = 0` (`80` when `μ = 1`) and each local place rank decomposes as `R₁ = 4 + rk K₁`,
`R₂ = 4 + rk K₂` (`4` independent pure Weil/polarization contraction directions per place, giving
`64 + 4 + 4 = 72`; more precisely, `WeightBridge.lean` decomposes `120`-dimensional `HT²` into
`inter02` of rank `48 + 16 μ`, two diagonal place blocks `diag0`, `diag1` of rank `6` each, and two
coupled blocks `cross01`, `cross10` of ranks `6 + 2 rk H₁ + rk K₁` and `6 + 2 rk H₂ + rk K₂`,
totaling `48 + 16 μ + 6 + 6 + 6 + 6 + 4(rk H₁ + rk H₂) + rk K₁ + rk K₂ = 72 + ...`, where each
copy of `H_i` appears once in a pure cross sub-block of rank `2 rk H_i` and once with multiplicity
`2` inside `cross`, contributing `4 rk H_i`). For rational characters (`Corollary 16(ii)`),
the `9` rational numerical values (`10` profiles) are `{80, 88-lin, 88-exp, 94, 95, 96, 104, 110,
111, 112}`, with `σ`-Hermitian Galois conjugacy `R₁ = R₂` ruling out the asymmetric values
`95, 111`. -/
def contractionNumber (u v : K) (e : Entry K) : ℕ :=
  72 + (if hasMix e then 16 else 0) +
    4 * ((hankel e).rank + (hankel e.transpose).rank) +
    (kernelMatrix u e).rank + (kernelMatrix v e.transpose).rank

theorem map_hankel (σ : K ≃+* K) (e : Entry K)
    (he : ∀ i j, σ (e i j) = e j i) :
    (hankel e).map σ = hankel e.transpose := by
  ext i j
  exact he _ _

theorem map_block (σ : K ≃+* K) (u : K) (e : Entry K)
    (he : ∀ i j, σ (e i j) = e j i) :
    (kernelMatrix u e).map σ = kernelMatrix (σ u) e.transpose := by
  ext i j
  rcases j with j | j
  · fin_cases i <;> fin_cases j <;>
      simp [kernelMatrix, kernelBase, he, map_ofNat]
  · rcases j with j | j <;> fin_cases i <;>
      simp [kernelMatrix, mixCol, hankel, he]

theorem onto_map {I J : Type*} [Fintype J] (σ : K ≃+* K) (M : Matrix I J K)
    (hM : Function.Surjective M.mulVec) :
    Function.Surjective (M.map σ).mulVec := by
  intro y
  obtain ⟨v, hv⟩ := hM (σ.symm ∘ y)
  refine ⟨σ ∘ v, ?_⟩
  funext i
  have h := σ.toRingHom.map_mulVec M v i
  rw [hv] at h
  change σ (σ.symm (y i)) = (M.map σ *ᵥ (σ ∘ v)) i at h
  rw [σ.apply_symm_apply] at h
  exact h.symm

theorem both_full {I J : Type*} [Fintype I] [Fintype J] (σ : K ≃+* K)
    {M N : Matrix I J K} (he : M.map σ = N) :
    M.rank = Fintype.card I ↔ N.rank = Fintype.card I := by
  rw [← Matrix.mulVec_surjective_iff_rank_eq_card, ← Matrix.mulVec_surjective_iff_rank_eq_card]
  subst N
  refine ⟨onto_map σ M, fun h => ?_⟩
  have q := onto_map σ.symm (M.map σ) h
  have e : (M.map σ).map σ.symm = M := by ext; simp
  rwa [e] at q

theorem maximal_of_full (σ : K ≃+* K) (u : K) (e : Entry K)
    (he : ∀ i j, σ (e i j) = e j i) (hm : hasMix e)
    (hh : (hankel e).rank = 2) (hk : (kernelMatrix u e).rank = 4) :
    contractionNumber u (σ u) e = 112 := by
  have hh' := both_full σ (map_hankel σ e he)
  have hk' := both_full σ (map_block σ u e he)
  rw [Fintype.card_fin] at hh' hk'
  rw [contractionNumber, ite_eq_left hm, hh, hh'.mp hh, hk, hk'.mp hk]

end TwoPlaceAlgebraAndMatrices

end TruthMines.QuarticCMHochschildRank
