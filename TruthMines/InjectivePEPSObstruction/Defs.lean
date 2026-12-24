/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TruthMines.Core.InformationTheory.Quantum.DensityAndPartialTrace
public import TruthMines.Core.LinearAlgebra.PauliOperators
public import TruthMines.Core.OperatorTheory.ManyBody.Kitaev.Verifier

/-!
# Physical Injective-PEPS Circuit-to-Hamiltonian Model and Output Readout Structures

Formalizes on the full `(2 * D + 1) * N`-qubit tensor-product Hilbert space the injective projected
entangled pair state (PEPS) circuit-to-Hamiltonian construction of Anshu, Breuckmann, and Nguyen
(STOC 2024, `arXiv:2309.16475v2`, Section 2.2–2.4, `Claim 2.1`, `Definition 2.2`, and Section 6.1),
together with commuting local output projection families:

* **`PEPSBasis D N`**: Computational basis `BulkBasis D N × OutBasis N` of `(2 * D + 1) * N`
  physical qubits arranged in `2 * D + 1` columns and `N` rows, where `BulkBasis D N` indexes the
  `D * N` shifted two-qubit EPR locations `(Column (2ℓ + 1), Column (2ℓ + 2))` (`ℓ : Fin D`,
  `j : Fin N`) and `OutBasis N = Kitaev.Qubits (Fin N)` indexes the physical output column
  `Column (2D + 1)`, witnessed explicitly by `pepsGridEquiv`.
* **`realPauli`, `bellVec`, `bellProj`, `perturbQ`, `perturbLambda`**: The four real Bell-Pauli
  operators `{I, X, XZ, Z}` (`arXiv:2309.16475v2`, Section 2.3 & Appendix C), orthonormal two-qubit
  Bell states `|Φ_p⟩`, `δ`-injective perturbation `Q(δ) = |Φ_I⟩⟨Φ_I| + δ ∑_{p ≠ 0} |Φ_p⟩⟨Φ_p|`,
  and inverse parent weight `Λ(δ) = δ |Φ_I⟩⟨Φ_I| + ∑_{p ≠ 0} |Φ_p⟩⟨Φ_p|` satisfying
  `Λ(δ) * Q(δ) = δ • 1`.
* **`InjectivityMap`, `LayerGate`, `CircuitLayer`, `PEPSCircuit`, `InputCheckFamily`**:
  Location-dependent injectivity maps `δ : Fin D → Fin N → ℝ` (`0 < δ ℓ j ≤ 1`), parallel circuit
  layers of pairwise wire-disjoint unitary gates over `Kitaev.On wires`, and frustration-free local
  input plus stabilizer Hamiltonians (`H_in` and optional `H_stab`, `Definition 2.2` and
  `Section 6.1`).
* **`inputParentTerm`, `bulkPropTerm`, `lastPropTerm`, `parentHamiltonian`, `pepsUnnorm`,
  `pepsState`**: Exact physical `(2 * D + 1) * N`-qubit parent Hamiltonian terms of `Definition 2.2`
  and the injective PEPS state `|Ψ_{W, v₀}⟩ = (⨂ Q(δ_{ℓ, j}) ⊗ I_out) |Φ_{W, v₀}⟩`.
* **`CommutingOutputChecks`, `acceptOutputWeight`**: Families of `p` mutually commuting `w`-local
  output rejection projectors `H_out = ∑_{i=1}^p h_i^out` (`Section 6.1`) and output
  `ε₁`-accepting subspace weight.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder

namespace TruthMines.InjectivePEPSObstruction

noncomputable section

open TruthMines.Core
open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev (Qubits On Off Op)

/-! ## Physical `(2 * D + 1) * N`-qubit grid and subsystem equivalences -/

/-- A shifted two-qubit EPR site `(left, right)` storing `(Col_{2ℓ+1, j}, Col_{2ℓ+2, j})`. -/
abbrev EPRSite : Type := Fin 2 × Fin 2

/-- Bulk EPR spacetime coordinate `(layer, wire)` with `layer : Fin D` and `wire : Fin N`. -/
abbrev BulkLoc (D N : ℕ) : Type := Fin D × Fin N

/-- Computational basis of the `2 * D * N` bulk qubits across Columns `1, …, 2D`. -/
abbrev BulkBasis (D N : ℕ) : Type := BulkLoc D N → EPRSite

/-- Computational basis of the `N` physical qubits in the output column `Column (2D + 1)`. -/
abbrev OutBasis (N : ℕ) : Type := Qubits (Fin N)

/-- Computational basis of the full `(2 * D + 1) * N`-qubit physical PEPS grid. -/
abbrev PEPSBasis (D N : ℕ) : Type := BulkBasis D N × OutBasis N

/-- Explicit bijection between `PEPSBasis D N` and the `(2 * D + 1) × N` 2D grid of qubits:
column `2 * ℓ` (`ℓ < D`) is `(b (ℓ, j)).1`, column `2 * ℓ + 1` (`ℓ < D`) is `(b (ℓ, j)).2`, and
column `2 * D` is the output qubit `c j`. -/
def pepsGridEquiv (D N : ℕ) : PEPSBasis D N ≃ (Fin (2 * D + 1) × Fin N → Fin 2) where
  toFun bc colRow :=
    if h : (colRow.1 : ℕ) < 2 * D then
      let ℓ : Fin D := ⟨(colRow.1 : ℕ) / 2, by omega⟩
      if (colRow.1 : ℕ) % 2 = 0 then (bc.1 (ℓ, colRow.2)).1 else (bc.1 (ℓ, colRow.2)).2
    else
      bc.2 colRow.2
  invFun g :=
    (fun ⟨ℓ, j⟩ =>
      (g (⟨2 * (ℓ : ℕ), by omega⟩, j), g (⟨2 * (ℓ : ℕ) + 1, by omega⟩, j)),
     fun j => g (⟨2 * D, by omega⟩, j))
  left_inv := by
    rintro ⟨b, c⟩
    refine Prod.ext ?_ ?_
    · funext ⟨ℓ, j⟩
      have hlt0 : 2 * (ℓ : ℕ) < 2 * D := by omega
      have hdiv0 : (2 * (ℓ : ℕ)) / 2 = (ℓ : ℕ) := by omega
      have hmod0 : (2 * (ℓ : ℕ)) % 2 = 0 := by omega
      have hlt1 : 2 * (ℓ : ℕ) + 1 < 2 * D := by omega
      have hdiv1 : (2 * (ℓ : ℕ) + 1) / 2 = (ℓ : ℕ) := by omega
      have hmod1 : (2 * (ℓ : ℕ) + 1) % 2 = 1 := by omega
      apply Prod.ext
      · dsimp
        rw [dite_eq_left hlt0, ite_eq_left hmod0]
        have hfin0 : (⟨(2 * (ℓ : ℕ)) / 2, by omega⟩ : Fin D) = ℓ := Fin.ext hdiv0
        rw [hfin0]
      · dsimp
        rw [dite_eq_left hlt1, ite_eq_right (by omega : ¬ (2 * (ℓ : ℕ) + 1) % 2 = 0)]
        have hfin1 : (⟨(2 * (ℓ : ℕ) + 1) / 2, by omega⟩ : Fin D) = ℓ := Fin.ext hdiv1
        rw [hfin1]
    · funext j
      dsimp
      rw [dite_eq_right (by omega : ¬ 2 * D < 2 * D)]
  right_inv := by
    intro g
    funext ⟨col, j⟩
    dsimp
    by_cases hlt : (col : ℕ) < 2 * D
    · rw [dite_eq_left hlt]
      by_cases hmod : (col : ℕ) % 2 = 0
      · rw [ite_eq_left hmod]
        have hcol : (⟨2 * ((col : ℕ) / 2), by omega⟩ : Fin (2 * D + 1)) = col := by
          apply Fin.ext; dsimp; omega
        rw [hcol]
      · rw [ite_eq_right hmod]
        have hcol : (⟨2 * ((col : ℕ) / 2) + 1, by omega⟩ : Fin (2 * D + 1)) = col := by
          apply Fin.ext; dsimp; omega
        rw [hcol]
    · rw [dite_eq_right hlt]
      have hcol : (⟨2 * D, by omega⟩ : Fin (2 * D + 1)) = col := by
        apply Fin.ext; dsimp; omega
      rw [hcol]

/-- Rank-one outer product `|v⟩⟨v|` of a coordinate amplitude vector `v : α → ℂ`. -/
def outerSelf {α : Type*} (v : α → ℂ) : Op α :=
  Matrix.of fun x y => v x * star (v y)

/-- Lift an operator on a single qubit register `Qubits (Fin N)` from a site subset `S`. -/
def liftSingle {N : ℕ} (S : Finset (Fin N)) (A : Op (On S)) : Op (OutBasis N) :=
  Kitaev.lift S A

/-- Lift an output-column operator `A : Op (OutBasis N)` to the full PEPS space `I_bulk ⊗ A`. -/
def liftOut (D : ℕ) {N : ℕ} (A : Op (OutBasis N)) : Op (PEPSBasis D N) :=
  (1 : Op (BulkBasis D N)) ⊗ₖ A

/-- Lift a bulk-only operator `B : Op (BulkBasis D N)` to the full PEPS space `B ⊗ I_out`. -/
def liftBulk {D N : ℕ} (B : Op (BulkBasis D N)) : Op (PEPSBasis D N) :=
  B ⊗ₖ (1 : Op (OutBasis N))

/-- Reduced density matrix on the output column `Column (2D + 1)` obtained by tracing out all
`2 * D * N` bulk qubits of a pure PEPS vector `Ψ : PEPSBasis D N → ℂ`. -/
def outputReducedState {D N : ℕ} (Ψ : PEPSBasis D N → ℂ) : Op (OutBasis N) :=
  partialTraceLeft (outerSelf Ψ)

/-! ## Bell basis, real Pauli strings `{I, X, XZ, Z}`, and `δ`-injective maps `Q(δ)`, `Λ(δ)` -/

/-- The four real Pauli matrices `{I, X, XZ, Z}` of Anshu–Breuckmann–Nguyen (`arXiv:2309.16475v2`,
Section 2.3 and Appendix C), built from `TruthMines.Core.pauliMatrix`. -/
def realPauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => pauliMatrix 1
  | 2 => pauliMatrix 1 * pauliMatrix 3
  | 3 => pauliMatrix 3

/-- Single-EPR Bell vector `|Φ_p⟩ = (I ⊗ P_p) (|00⟩ + |11⟩) / √2` (`p : Fin 4`). -/
def bellVec (p : Fin 4) : EPRSite → ℂ :=
  fun ab => ((Real.sqrt 2 : ℂ))⁻¹ * realPauli p ab.2 ab.1

/-- Rank-one projector `|Φ_p⟩⟨Φ_p|` onto the `p`-th Bell state on `EPRSite`. -/
def bellProj (p : Fin 4) : Op EPRSite :=
  outerSelf (bellVec p)

/-- Single-pair `δ`-injective EPR perturbation `Q(d) = |Φ_I⟩⟨Φ_I| + d ∑_{p ≠ 0} |Φ_p⟩⟨Φ_p|`
(`arXiv:2309.16475v2`, Eq. 7). -/
def perturbQ (d : ℝ) : Op EPRSite :=
  bellProj 0 + (d : ℂ) • (bellProj 1 + bellProj 2 + bellProj 3)

/-- Single-pair parent-Hamiltonian weight `Λ(d) = d |Φ_I⟩⟨Φ_I| + ∑_{p ≠ 0} |Φ_p⟩⟨Φ_p|`
(`arXiv:2309.16475v2`, Section 2.4), satisfying `perturbLambda d * perturbQ d = (d : ℂ) • 1`. -/
def perturbLambda (d : ℝ) : Op EPRSite :=
  (d : ℂ) • bellProj 0 + (bellProj 1 + bellProj 2 + bellProj 3)

/-- Location-dependent injectivity assignment `δ : Fin D → Fin N → ℝ` with `0 < δ ℓ j ≤ 1`
(`arXiv:2309.16475v2`, Section 2.3, Theorem 4.10, and Section 6.3). -/
structure InjectivityMap (D N : ℕ) where
  val : Fin D → Fin N → ℝ
  pos : ∀ ℓ j, 0 < val ℓ j
  le_one : ∀ ℓ j, val ℓ j ≤ 1

/-- Uniform injectivity `δ ℓ j = d` across all `D * N` bulk EPR pairs. -/
def InjectivityMap.uniform (D N : ℕ) (d : ℝ) (hd0 : 0 < d) (hd1 : d ≤ 1) : InjectivityMap D N where
  val := fun _ _ => d
  pos := fun _ _ => hd0
  le_one := fun _ _ => hd1

/-- EPR configurations restricted to a wire subset `S : Finset (Fin N)`. -/
abbrev EPROn {N : ℕ} (S : Finset (Fin N)) : Type := {j // j ∈ S} → EPRSite

/-- Canonical equivalence `(S → Fin 2 × Fin 2) ≃ On S × On S` separating left and right columns. -/
def eprOnSplitCols {N : ℕ} (S : Finset (Fin N)) : EPROn S ≃ On S × On S :=
  Equiv.arrowProdEquivProdArrow ({j // j ∈ S}) (fun _ => Fin 2) (fun _ => Fin 2)

/-- Tensor product `⨂_{j ∈ S} Λ(d j)` on the EPR sites in `S`. -/
def lambdaOnWires {N : ℕ} (d : Fin N → ℝ) (S : Finset (Fin N)) : Op (EPROn S) :=
  Matrix.of fun x y => ∏ j : {j // j ∈ S}, perturbLambda (d j.val) (x j) (y j)

/-- Tensor product `⨂_{(ℓ, j)} Q(δ ℓ j)` across all `D * N` bulk EPR locations. -/
def bulkQOp {D N : ℕ} (δ : InjectivityMap D N) : Op (BulkBasis D N) :=
  Matrix.of fun x y => ∏ loc : BulkLoc D N, perturbQ (δ.val loc.1 loc.2) (x loc) (y loc)

/-- Full bulk Bell basis vector `|Φ_{P}⟩ = ⨂_{(ℓ, j)} |Φ_{P (ℓ, j)}⟩` for `P : BulkLoc D N → Fin 4`. -/
def bulkBellVec {D N : ℕ} (P : BulkLoc D N → Fin 4) : BulkBasis D N → ℂ :=
  fun x => ∏ loc : BulkLoc D N, bellVec (P loc) (x loc)

/-- Tensor product of `N` single-wire real Paulis `P : Fin N → Fin 4` on `OutBasis N`. -/
def layerPauliOp {N : ℕ} (P : Fin N → Fin 4) : Op (OutBasis N) :=
  Matrix.of fun x y => ∏ j : Fin N, realPauli (P j) (x j) (y j)

/-! ## Layered unitary circuits and `ABN24 Definition 2.2` parent Hamiltonian -/

/-- A unitary gate acting on a subset `wires : Finset (Fin N)` of the `N` circuit wires. -/
structure LayerGate (N : ℕ) where
  wires : Finset (Fin N)
  matrix : Matrix.unitaryGroup (On wires) ℂ

/-- Action of a `LayerGate` extended by the identity to the full `N`-wire register. -/
def LayerGate.onWires {N : ℕ} (g : LayerGate N) : Op (OutBasis N) :=
  liftSingle g.wires g.matrix.val

/-- Choi vector `|Φ_U⟩ = (I ⊗ U) |Φ_I⟩^{⊗ |B|}` on `On B × On B` (`arXiv:2309.16475v2`, Eq. 1). -/
def choiGateVec {N : ℕ} (g : LayerGate N) : On g.wires × On g.wires → ℂ :=
  fun xy => (((Real.sqrt 2 : ℂ)) ^ g.wires.card)⁻¹ * g.matrix.val xy.2 xy.1

/-- Rank-one Choi projector `|Φ_U⟩⟨Φ_U|` on `On g.wires × On g.wires`. -/
def choiGateProj {N : ℕ} (g : LayerGate N) : Op (On g.wires × On g.wires) :=
  outerSelf (choiGateVec g)

/-- A parallel circuit layer of `numGates` unitary gates on pairwise disjoint wire supports.
Wires outside all listed gates carry the identity (or may be listed explicitly as 1-wire `1` gates;
for propagation soundness in `Definition 2.2`, every active wire of `Fin N` is covered by a unique
gate in each layer `covers_all`). -/
structure CircuitLayer (N : ℕ) where
  numGates : ℕ
  gates : Fin numGates → LayerGate N
  pairwise_disjoint : Pairwise fun i₁ i₂ => Disjoint (gates i₁).wires (gates i₂).wires
  covers_all : ∀ j : Fin N, ∃ i : Fin numGates, j ∈ (gates i).wires

/-- Total `N`-qubit unitary `W_ℓ = ⨂_{i} U_i` of a `CircuitLayer`, defined as the ordered product
of its pairwise wire-disjoint gates lifted to `OutBasis N`. -/
def CircuitLayer.unitary {N : ℕ} (L : CircuitLayer N) : Op (OutBasis N) :=
  (List.ofFn fun i => (L.gates i).onWires).prod

/-- A depth-`D` layered circuit `W = (W_0, …, W_{D-1})` on `N` wires. -/
abbrev PEPSCircuit (D N : ℕ) : Type := Fin D → CircuitLayer N

/-- Ordered noiseless circuit unitary `W_{D-1} ⋯ W_0` on `OutBasis N`. -/
def PEPSCircuit.noiselessUnitary {D N : ℕ} (C : PEPSCircuit D N) : Op (OutBasis N) :=
  ((List.ofFn fun ℓ => (C ℓ).unitary).reverse).prod

/-- Noisy circuit unitary `W_{D-1} P̃_{D-1} ⋯ W_0 P̃_0` under bulk Pauli pattern `P`
(`arXiv:2309.16475v2`, Claim 2.1). -/
def PEPSCircuit.noisyUnitary {D N : ℕ} (C : PEPSCircuit D N)
    (P : BulkLoc D N → Fin 4) : Op (OutBasis N) :=
  ((List.ofFn fun ℓ => (C ℓ).unitary * layerPauliOp (fun j => P (ℓ, j))).reverse).prod

/-- A local positive-semidefinite bare input or stabilizer check `0 ≤ g ≤ 1` acting on `Column 1`
wires `wires ⊆ Fin N` (`arXiv:2309.16475v2`, Definition 2.2 `g_j` and Section 6.1 stabilizer
terms `(1 - S_j) / 2`). -/
structure LocalInputCheck (N : ℕ) where
  wires : Finset (Fin N)
  op : Op (On wires)
  posSemidef : op.PosSemidef
  le_one : op ≤ 1

/-- Lift a bare input check `g` to `OutBasis N`. -/
def LocalInputCheck.onInput {N : ℕ} (chk : LocalInputCheck N) : Op (OutBasis N) :=
  liftSingle chk.wires chk.op

/-- An indexed family of `numChecks` bare input and stabilizer checks (`H_in + H_stab`). -/
structure InputCheckFamily (N : ℕ) where
  numChecks : ℕ
  checks : Fin numChecks → LocalInputCheck N

/-- Bare input + stabilizer Hamiltonian `∑_s g_s` on `OutBasis N` (`Column 1`). -/
def InputCheckFamily.bareHamiltonian {N : ℕ} (F : InputCheckFamily N) : Op (OutBasis N) :=
  ∑ s : Fin F.numChecks, (F.checks s).onInput

/-! ## Subsystem splittings and physical `Definition 2.2` parent Hamiltonian terms -/

/-- Bulk location finset `{(ℓ, j) | j ∈ S}` for a fixed layer `ℓ : Fin D` and wire set `S`. -/
def layerLocs {D N : ℕ} (ℓ : Fin D) (S : Finset (Fin N)) : Finset (BulkLoc D N) :=
  S.map ⟨fun j => (ℓ, j), fun _ _ h => (Prod.mk.inj h).2⟩

/-- Equivalence between `{loc // loc ∈ layerLocs ℓ S} → EPRSite` and `EPROn S`. -/
def bulkLayerSubEquiv {D N : ℕ} (ℓ : Fin D) (S : Finset (Fin N)) :
    ({loc // loc ∈ layerLocs ℓ S} → EPRSite) ≃ EPROn S where
  toFun f j := f ⟨(ℓ, j.val), mem_map.mpr ⟨j.val, j.property, rfl⟩⟩
  invFun g loc :=
    g ⟨loc.val.2, by
      rcases mem_map.mp loc.property with ⟨j, hj, hEq⟩
      have h2 : j = loc.val.2 := congrArg Prod.snd hEq
      rwa [← h2]⟩
  left_inv f := by
    funext ⟨⟨ℓ', j⟩, hloc⟩
    rcases mem_map.mp hloc with ⟨j', hj', hEq⟩
    cases hEq
    rfl
  right_inv g := by
    funext ⟨j, hj⟩
    rfl

/-- Split `BulkBasis D N` into the EPR sites of `(ℓ, S)` and the spectator bulk sites. -/
def splitBulkSingleLayer {D N : ℕ} (ℓ : Fin D) (S : Finset (Fin N)) :
    BulkBasis D N ≃ EPROn S × ({loc // loc ∉ layerLocs ℓ S} → EPRSite) :=
  (Equiv.piEquivPiSubtypeProd (fun loc : BulkLoc D N => loc ∈ layerLocs ℓ S)
    (fun _ => EPRSite)).trans ((bulkLayerSubEquiv ℓ S).prodCongr (Equiv.refl _))

/-- Physical `Definition 2.2` / `Section 6.1` input or stabilizer parent term
`Λ^{⊗ R} (g_R ⊗ I_{Col_2(R)}) Λ^{⊗ R} ⊗ I_{rest}` acting on Layer 0 (`hD : 0 < D`). -/
def inputParentTerm {D N : ℕ} (hD : 0 < D) (δ : InjectivityMap D N)
    (chk : LocalInputCheck N) : Op (PEPSBasis D N) :=
  let ℓ₀ : Fin D := ⟨0, hD⟩
  let ΛR : Op (EPROn chk.wires) := lambdaOnWires (δ.val ℓ₀) chk.wires
  let gCol1 : Op (EPROn chk.wires) :=
    Matrix.reindex (eprOnSplitCols chk.wires).symm (eprOnSplitCols chk.wires).symm
      (chk.op ⊗ₖ (1 : Op (On chk.wires)))
  let localOp : Op (EPROn chk.wires) := ΛR * gCol1 * ΛR
  liftBulk (Kitaev.inflate (splitBulkSingleLayer ℓ₀ chk.wires) localOp)

/-- Two-layer bulk location finset `layerLocs ℓ₁ S ∪ layerLocs ℓ₂ S` for distinct layers `ℓ₁ ≠ ℓ₂`. -/
def twoLayerLocs {D N : ℕ} (ℓ₁ ℓ₂ : Fin D) (S : Finset (Fin N)) : Finset (BulkLoc D N) :=
  layerLocs ℓ₁ S ∪ layerLocs ℓ₂ S

/-- Equivalence between `{loc // loc ∈ twoLayerLocs ℓ₁ ℓ₂ S} → EPRSite` and `EPROn S × EPROn S`
when `ℓ₁ ≠ ℓ₂`. -/
def bulkTwoLayerSubEquiv {D N : ℕ} {ℓ₁ ℓ₂ : Fin D} (hne : ℓ₁ ≠ ℓ₂) (S : Finset (Fin N)) :
    ({loc // loc ∈ twoLayerLocs ℓ₁ ℓ₂ S} → EPRSite) ≃ EPROn S × EPROn S where
  toFun f :=
    (fun j => f ⟨(ℓ₁, j.val), mem_union_left _ (mem_map.mpr ⟨j.val, j.property, rfl⟩)⟩,
     fun j => f ⟨(ℓ₂, j.val), mem_union_right _ (mem_map.mpr ⟨j.val, j.property, rfl⟩)⟩)
  invFun fg loc :=
    if h1 : loc.val.1 = ℓ₁ then
      fg.1 ⟨loc.val.2, by
        rcases mem_union.mp loc.property with hL | hR
        · rcases mem_map.mp hL with ⟨j, hj, hEq⟩
          have h2 : j = loc.val.2 := congrArg Prod.snd hEq
          rwa [← h2]
        · rcases mem_map.mp hR with ⟨j, _, hEq⟩
          have h0 : ℓ₂ = loc.val.1 := congrArg Prod.fst hEq
          exact (hne (h0.trans h1).symm).elim⟩
    else
      fg.2 ⟨loc.val.2, by
        rcases mem_union.mp loc.property with hL | hR
        · rcases mem_map.mp hL with ⟨j, _, hEq⟩
          have h0 : ℓ₁ = loc.val.1 := congrArg Prod.fst hEq
          exact (h1 h0.symm).elim
        · rcases mem_map.mp hR with ⟨j, hj, hEq⟩
          have h2 : j = loc.val.2 := congrArg Prod.snd hEq
          rwa [← h2]⟩
  left_inv f := by
    funext ⟨⟨ℓ', j⟩, hloc⟩
    rcases mem_union.mp hloc with hL | hR
    · rcases mem_map.mp hL with ⟨j', hj', hEq⟩
      cases hEq
      dsimp
      rw [dite_eq_left rfl]
    · rcases mem_map.mp hR with ⟨j', hj', hEq⟩
      cases hEq
      dsimp
      rw [dite_eq_right hne.symm]
  right_inv := by
    rintro ⟨f₁, f₂⟩
    refine Prod.ext ?_ ?_
    · funext ⟨j, hj⟩
      simp
    · funext ⟨j, hj⟩
      simp [hne.symm]

/-- Split `BulkBasis D N` into `(EPROn S × EPROn S)` on layers `(ℓ₁, ℓ₂)` (`ℓ₁ ≠ ℓ₂`) and spectators. -/
def splitBulkTwoLayers {D N : ℕ} {ℓ₁ ℓ₂ : Fin D} (hne : ℓ₁ ≠ ℓ₂) (S : Finset (Fin N)) :
    BulkBasis D N ≃ (EPROn S × EPROn S) × ({loc // loc ∉ twoLayerLocs ℓ₁ ℓ₂ S} → EPRSite) :=
  (Equiv.piEquivPiSubtypeProd (fun loc : BulkLoc D N => loc ∈ twoLayerLocs ℓ₁ ℓ₂ S)
    (fun _ => EPRSite)).trans ((bulkTwoLayerSubEquiv hne S).prodCongr (Equiv.refl _))

/-- Equivalence rearranging `(Col_{2ℓ+1}, Col_{2ℓ+2}) × (Col_{2ℓ+3}, Col_{2ℓ+4})` on `S` into
`(Col_{2ℓ+2} × Col_{2ℓ+3}) × (Col_{2ℓ+1} × Col_{2ℓ+4})` so the Choi projector `|Φ_U⟩⟨Φ_U|` acts
on `(Col_{2ℓ+2}(S), Col_{2ℓ+3}(S))`. -/
def twoLayerChoiColsEquiv {N : ℕ} (S : Finset (Fin N)) :
    EPROn S × EPROn S ≃ (On S × On S) × (On S × On S) where
  toFun xy :=
    let c12 := eprOnSplitCols S xy.1
    let c34 := eprOnSplitCols S xy.2
    ((c12.2, c34.1), (c12.1, c34.2))
  invFun midOut :=
    ((eprOnSplitCols S).symm (midOut.2.1, midOut.1.1),
     (eprOnSplitCols S).symm (midOut.1.2, midOut.2.2))
  left_inv := by
    rintro ⟨x, y⟩
    simp
  right_inv := by
    rintro ⟨⟨b1, a2⟩, ⟨a1, b2⟩⟩
    simp

/-- Physical `Definition 2.2` bulk propagation term (`ℓ.val + 1 < D`) for gate `g : LayerGate N`:
`(Λ^{(ℓ)}_B ⊗ Λ^{(ℓ+1)}_B) (I - |Φ_U⟩⟨Φ_U|_{Col_{2ℓ+2, B}, Col_{2ℓ+3, B}}) (Λ^{(ℓ)}_B ⊗ Λ^{(ℓ+1)}_B)`
lifted to `PEPSBasis D N`. For a 2-qubit gate `|B| = 2`, this acts on `8` physical qubits. -/
def bulkPropTerm {D N : ℕ} (δ : InjectivityMap D N) (ℓ : Fin D) (hℓ : ℓ.val + 1 < D)
    (g : LayerGate N) : Op (PEPSBasis D N) :=
  let ℓ' : Fin D := ⟨ℓ.val + 1, hℓ⟩
  have hne : ℓ ≠ ℓ' := fun h => by
    have hv := congrArg Fin.val h
    dsimp [ℓ'] at hv
    omega
  let Λ12 : Op (EPROn g.wires × EPROn g.wires) :=
    lambdaOnWires (δ.val ℓ) g.wires ⊗ₖ lambdaOnWires (δ.val ℓ') g.wires
  let projDef : Op (EPROn g.wires × EPROn g.wires) :=
    Kitaev.inflate (twoLayerChoiColsEquiv g.wires) (1 - choiGateProj g)
  let localOp : Op (EPROn g.wires × EPROn g.wires) := Λ12 * projDef * Λ12
  liftBulk (Kitaev.inflate (splitBulkTwoLayers hne g.wires) localOp)

/-- Equivalence rearranging `(Col_{2D-1}, Col_{2D}) × Col_{2D+1}` on `S` into
`(Col_{2D} × Col_{2D+1}) × Col_{2D-1}` for the final layer `D - 1`. -/
def lastLayerChoiColsEquiv {N : ℕ} (S : Finset (Fin N)) :
    EPROn S × On S ≃ (On S × On S) × On S where
  toFun xc :=
    let c12 := eprOnSplitCols S xc.1
    ((c12.2, xc.2), c12.1)
  invFun midLeft :=
    ((eprOnSplitCols S).symm (midLeft.2, midLeft.1.1), midLeft.1.2)
  left_inv := by
    rintro ⟨x, c⟩
    simp
  right_inv := by
    rintro ⟨⟨b, c⟩, a⟩
    simp

/-- Split `PEPSBasis D N` into `(EPROn S × On S)` at `(⟨D - 1, _⟩, S)` + output `S`, and spectators. -/
def splitPEPSLastLayer {D N : ℕ} (hD : 0 < D) (S : Finset (Fin N)) :
    PEPSBasis D N ≃
      (EPROn S × On S) ×
        (({loc // loc ∉ layerLocs (⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ : Fin D) S} → EPRSite) ×
          Off S) :=
  ((splitBulkSingleLayer (⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ : Fin D) S).prodCongr
    (Kitaev.splitSites S)).trans (Equiv.prodProdProdComm _ _ _ _)

/-- Physical `Definition 2.2` final-layer propagation term (`ℓ = D - 1`, `hD : 0 < D`) for gate `g`:
`(Λ^{(D-1)}_B ⊗ I_{out, B}) (I - |Φ_U⟩⟨Φ_U|_{Col_{2D, B}, Col_{2D+1, B}}) (Λ^{(D-1)}_B ⊗ I_{out, B})`
lifted to `PEPSBasis D N`. For a 2-qubit gate `|B| = 2`, this acts on `6` physical qubits. -/
def lastPropTerm {D N : ℕ} (hD : 0 < D) (δ : InjectivityMap D N)
    (g : LayerGate N) : Op (PEPSBasis D N) :=
  let ℓL : Fin D := ⟨D - 1, by omega⟩
  let ΛL : Op (EPROn g.wires × On g.wires) :=
    lambdaOnWires (δ.val ℓL) g.wires ⊗ₖ (1 : Op (On g.wires))
  let projDef : Op (EPROn g.wires × On g.wires) :=
    Kitaev.inflate (lastLayerChoiColsEquiv g.wires) (1 - choiGateProj g)
  let localOp : Op (EPROn g.wires × On g.wires) := ΛL * projDef * ΛL
  Kitaev.inflate (splitPEPSLastLayer hD g.wires) localOp

/-- Dispatch a layer-`ℓ` propagation term (`bulkPropTerm` when `ℓ + 1 < D`, `lastPropTerm` when
`ℓ = D - 1`). -/
def layerPropTerm {D N : ℕ} (hD : 0 < D) (δ : InjectivityMap D N) (C : PEPSCircuit D N)
    (ℓ : Fin D) (i : Fin (C ℓ).numGates) : Op (PEPSBasis D N) :=
  if hℓ : ℓ.val + 1 < D then
    bulkPropTerm δ ℓ hℓ ((C ℓ).gates i)
  else
    lastPropTerm hD δ ((C ℓ).gates i)

/-- Sum of all propagation terms in layer `ℓ : Fin D`. -/
def layerPropHamiltonian {D N : ℕ} (hD : 0 < D) (δ : InjectivityMap D N) (C : PEPSCircuit D N)
    (ℓ : Fin D) : Op (PEPSBasis D N) :=
  ∑ i : Fin (C ℓ).numGates, layerPropTerm hD δ C ℓ i

/-- Sum of all input and stabilizer parent terms `H_in (+ H_stab)`. -/
def inputParentHamiltonian {D N : ℕ} (hD : 0 < D) (δ : InjectivityMap D N)
    (F : InputCheckFamily N) : Op (PEPSBasis D N) :=
  ∑ s : Fin F.numChecks, inputParentTerm hD δ (F.checks s)

/-- Complete `ABN24 Definition 2.2` (+ `Section 6.1` stabilizer) parent Hamiltonian
`H_parent = H_in + H_stab + H_prop` on `(2 * D + 1) * N` physical qubits. -/
def parentHamiltonian {D N : ℕ} (hD : 0 < D) (δ : InjectivityMap D N)
    (F : InputCheckFamily N) (C : PEPSCircuit D N) : Op (PEPSBasis D N) :=
  inputParentHamiltonian hD δ F + ∑ ℓ : Fin D, layerPropHamiltonian hD δ C ℓ

/-- Total number of local terms `m` in `parentHamiltonian`. -/
def totalParentTerms {D N : ℕ} (F : InputCheckFamily N) (C : PEPSCircuit D N) : ℕ :=
  F.numChecks + ∑ ℓ : Fin D, (C ℓ).numGates

/-! ## Physical PEPS state `|Ψ_{W, v₀}⟩` (`Eq. 5`, `Eq. 8`, `Claim 2.1`) -/

/-- Unnormalized pre-perturbation product tensor state `|Φ_{W, v₀}⟩` (`arXiv:2309.16475v2`, Eq. 5):
`Column 1` holds `v₀ : OutBasis N → ℂ`, while each layer `ℓ : Fin D` places the Choi tensor
`⨂_{i} |Φ_{U_{ℓ, i}}⟩` on `(Column (2ℓ + 2), Column (2ℓ + 3))` (with `Column (2D + 1)` as the
output column of layer `D - 1`). Expressed equivalently via the layer unitaries `(C ℓ).unitary` on
`(I ⊗ W_ℓ) |Φ_I⟩^{⊗ N}`. -/
def prePEPSVec {D N : ℕ} (hD : 0 < D) (C : PEPSCircuit D N) (v₀ : OutBasis N → ℂ) :
    PEPSBasis D N → ℂ :=
  fun ⟨b, c⟩ =>
    let colOdd : Fin (D + 1) → OutBasis N := fun t =>
      if ht : t.val < D then fun j => (b (⟨t.val, ht⟩, j)).1 else c
    let colEven : Fin D → OutBasis N := fun ℓ j => (b (ℓ, j)).2
    v₀ (colOdd ⟨0, by omega⟩) *
      ∏ ℓ : Fin D,
        (((Real.sqrt 2 : ℂ)) ^ N)⁻¹ *
          (C ℓ).unitary (colOdd ⟨ℓ.val + 1, by omega⟩) (colEven ℓ)

/-- Physical `δ`-injective PEPS state `|Ψ_{W, v₀}⟩ = (⨂_{(ℓ, j)} Q(δ ℓ j) ⊗ I_out) |Φ_{W, v₀}⟩`
(`arXiv:2309.16475v2`, Eq. 8). -/
def pepsUnnorm {D N : ℕ} (hD : 0 < D) (δ : InjectivityMap D N) (C : PEPSCircuit D N)
    (v₀ : OutBasis N → ℂ) : PEPSBasis D N → ℂ :=
  (liftBulk (bulkQOp δ)) *ᵥ prePEPSVec hD C v₀

/-- Normalized coordinate vector `v / √(vectorNormSq v)`. -/
def normalizeVec {α : Type*} [Fintype α] (v : α → ℂ) : α → ℂ :=
  ((Real.sqrt (Kitaev.vectorNormSq v))⁻¹ : ℝ) • v

/-- Normalized `δ`-injective PEPS ground state `|Ψ_{W, v₀}⟩ / ‖|Ψ_{W, v₀}⟩‖`. -/
def pepsState {D N : ℕ} (hD : 0 < D) (δ : InjectivityMap D N) (C : PEPSCircuit D N)
    (v₀ : OutBasis N → ℂ) : PEPSBasis D N → ℂ :=
  normalizeVec (pepsUnnorm hD δ C v₀)

/-! ## Output readout structures: commuting local output projectors -/

/-- A `w`-local orthogonal projection `h^{\mathrm{out}}_i` on `OutBasis N`. -/
structure LocalOutputProj (N w : ℕ) where
  wires : Finset (Fin N)
  card_le : wires.card ≤ w
  localOp : Op (On wires)
  isProj : IsStarProjection localOp

/-- Full `N`-qubit matrix of a `LocalOutputProj`. -/
def LocalOutputProj.op {N w : ℕ} (h : LocalOutputProj N w) : Op (OutBasis N) :=
  liftSingle h.wires h.localOp

/-- A family of `p` mutually commuting `w`-local output rejection projectors
`H_out = ∑_{i=1}^p h^{\mathrm{out}}_i` (`arXiv:2309.16475v2`, Section 6.1, p. 15:
*"We assume the terms `h^out_i` are commuting projectors"*). -/
structure CommutingOutputChecks (N w p : ℕ) where
  terms : Fin p → LocalOutputProj N w
  pairwise_commute : ∀ i j : Fin p, Commute (terms i).op (terms j).op

/-- Output Hamiltonian `H_out = ∑_{i : Fin p} h^{\mathrm{out}}_i` on `OutBasis N`. -/
def CommutingOutputChecks.hamiltonian {N w p : ℕ}
    (Hout : CommutingOutputChecks N w p) : Op (OutBasis N) :=
  ∑ i : Fin p, (Hout.terms i).op

/-- Output Hamiltonian lifted to `PEPSBasis D N`: `I_bulk ⊗ H_out`. -/
def CommutingOutputChecks.onPEPS {D N w p : ℕ}
    (Hout : CommutingOutputChecks N w p) : Op (PEPSBasis D N) :=
  liftOut D Hout.hamiltonian

/-- Boundary postselection projector `Π_I = ∏_{i ∈ I} (I - h^{\mathrm{out}}_i)` on `OutBasis N`
enforcing exact satisfaction of the selected subset `I : Finset (Fin p)` of output checks.
Because the `h^{\mathrm{out}}_i` pairwise commute, the ordered product over `I.sort (· ≤ ·)` is
canonical and order-independent. -/
def CommutingOutputChecks.postselectProj {N w p : ℕ}
    (Hout : CommutingOutputChecks N w p) (I : Finset (Fin p)) : Op (OutBasis N) :=
  ((I.sort (· ≤ ·)).map fun i => 1 - (Hout.terms i).op).prod

/-- Joint eigenvalue projector `Π_{z}` onto the simultaneous eigenspace of `{h^{\mathrm{out}}_i}`
with syndrome pattern `z : Fin p → Bool` (`true` = violated `h_i`, `false` = satisfied `1 - h_i`). -/
def CommutingOutputChecks.syndromeProj {N w p : ℕ}
    (Hout : CommutingOutputChecks N w p) (z : Fin p → Bool) : Op (OutBasis N) :=
  ((List.finRange p).map fun i =>
    if z i then (Hout.terms i).op else 1 - (Hout.terms i).op).prod

/-- Number of violated output checks `|{i | z i = true}|` in syndrome `z : Fin p → Bool`. -/
def syndromeWeight {p : ℕ} (z : Fin p → Bool) : ℕ :=
  (univ.filter fun i : Fin p => z i = true).card

/-- Output-column acceptance subspace projector `Π_{|z| ≤ ε₁ p}` summing `syndromeProj z` over all
syndromes of violation fraction at most `ε₁`. -/
def CommutingOutputChecks.acceptSubspaceProj {N w p : ℕ}
    (Hout : CommutingOutputChecks N w p) (ε₁ : ℝ) : Op (OutBasis N) :=
  ∑ z : Fin p → Bool,
    if (syndromeWeight z : ℝ) ≤ ε₁ * (p : ℝ) then Hout.syndromeProj z else 0

/-- Output acceptance weight `s_{ε₁}(|Ψ⟩) = ⟨Ψ| (I_bulk ⊗ Π_{|z| ≤ ε₁ p}) |Ψ⟩` of a PEPS vector. -/
def acceptOutputWeight {D N w p : ℕ} (Hout : CommutingOutputChecks N w p)
    (ε₁ : ℝ) (Ψ : PEPSBasis D N → ℂ) : ℝ :=
  Kitaev.energy (liftOut D (Hout.acceptSubspaceProj ε₁)) Ψ

end

end TruthMines.InjectivePEPSObstruction
