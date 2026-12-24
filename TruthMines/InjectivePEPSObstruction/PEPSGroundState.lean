/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.InjectivePEPSObstruction.Defs

/-!
# Bell-Basis Expansion, Output Reduced State, and Frustration-Free Ground-State Fidelity

Proves on the full `(2 * D + 1) * N`-qubit physical PEPS Hilbert space `PEPSBasis D N`:
1. **Orthonormality & completeness of the Bell basis (`bellVec`, `bellProj`) and `Λ(d) * Q(d) = d • 1`**.
2. **Exact Bell-basis noisy-circuit expansion (`pepsUnnorm_eq_bell_sum`, `arXiv:2309.16475v2`,
   `Claim 2.1`)**:
   `|Ψ_{W, v₀}⟩ = (1 / 2)^{D N} ∑_P w_δ(P) |Φ_P⟩_bulk ⊗ (W_{D-1} P̃_{D-1} ⋯ W_0 P̃_0 |v₀⟩)_out`,
   yielding exact squared norm `((1 / 4) ^ (D * N)) * (∏ loc, (1 + 3 * δ(loc)^2)) * ‖v₀‖²` and the
   exact output reduced density matrix decomposition (`pepsState_outputReducedState`):
   `outputReducedState (pepsState hD δ C v₀) = ∑_P bulkNoiseProb δ P • |ψ(P)⟩⟨ψ(P)|`.
3. **Positivity `0 ≤ h ≤ 1` and frustration-free zero-energy ground state
   (`pepsState_mem_ker_parentHamiltonian`, `arXiv:2309.16475v2`, `Definition 2.2`)**.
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

/-! ## Single-site real Paulis `{I, X, XZ, Z}`, Bell basis, `perturbQ`, and `perturbLambda` -/

theorem realPauli_star (p : Fin 4) (a b : Fin 2) :
    star (realPauli p a b) = realPauli p a b := by
  fin_cases p <;> fin_cases a <;> fin_cases b <;>
    simp [realPauli, pauliMatrix, Matrix.mul_apply, Fin.sum_univ_two]

theorem realPauli_unitary (p : Fin 4) :
    realPauli p ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b
  fin_cases p <;> fin_cases a <;> fin_cases b <;>
    norm_num [realPauli, pauliMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.one_apply]

theorem bellVec_star (p : Fin 4) (ab : EPRSite) :
    star (bellVec p ab) = bellVec p ab := by
  unfold bellVec
  rw [star_mul', realPauli_star, star_inv₀]
  have hsqrt : star ((Real.sqrt 2 : ℂ)) = (Real.sqrt 2 : ℂ) := Complex.conj_ofReal _
  rw [hsqrt]

theorem bellVec_overlap (p q : Fin 4) :
    Kitaev.overlap (bellVec p) (bellVec q) = if p = q then 1 else 0 := by
  have hsq2 : ((Real.sqrt 2 : ℂ)) * ((Real.sqrt 2 : ℂ)) = 2 := by
    norm_cast
    exact Real.mul_self_sqrt (by norm_num)
  have hinv2 : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (1 / 2 : ℂ) := by
    rw [← mul_inv, hsq2, one_div]
  unfold Kitaev.overlap dotProduct
  rw [Fintype.sum_prod_type]
  fin_cases p <;> fin_cases q <;>
    simp only [Fin.sum_univ_two, Pi.star_apply, bellVec, realPauli, pauliMatrix,
      Matrix.one_apply, Matrix.mul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one] <;>
    ring_nf <;>
    simp [hinv2] <;>
    norm_num

theorem outerSelf_conjTranspose {α : Type*} (v : α → ℂ) :
    (outerSelf v)ᴴ = outerSelf v := by
  ext x y
  simp [outerSelf, mul_comm]

theorem outerSelf_mulVec {α : Type*} [Fintype α] (u w : α → ℂ) :
    outerSelf u *ᵥ w = (Kitaev.overlap u w) • u := by
  funext x
  simp only [outerSelf, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply,
    Kitaev.overlap, Pi.star_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

theorem outerSelf_mul_outerSelf {α : Type*} [Fintype α] (u v : α → ℂ) :
    outerSelf u * outerSelf v = (Kitaev.overlap u v) • Matrix.of (fun x y => u x * star (v y)) := by
  ext x y
  simp only [outerSelf, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply,
    Kitaev.overlap, dotProduct, Pi.star_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

theorem outerSelf_posSemidef {α : Type*} [Fintype α] (v : α → ℂ) :
    (outerSelf v).PosSemidef := by
  classical
  let M : Matrix Unit α ℂ := Matrix.of fun _ y => star (v y)
  have hEq : outerSelf v = Mᴴ * M := by
    ext x y
    simp [outerSelf, M, Matrix.mul_apply]
  rw [hEq]
  exact Matrix.posSemidef_conjTranspose_mul_self M

theorem outerSelf_isStarProjection {α : Type*} [Fintype α] {v : α → ℂ}
    (hv : Kitaev.vectorNormSq v = 1) :
    IsStarProjection (outerSelf v) := by
  refine ⟨?_, outerSelf_conjTranspose v⟩
  change outerSelf v * outerSelf v = outerSelf v
  rw [outerSelf_mul_outerSelf, Kitaev.overlap_self, hv, Complex.ofReal_one, one_smul]
  rfl

theorem bellProj_mul_bellProj (p q : Fin 4) :
    bellProj p * bellProj q = if p = q then bellProj p else 0 := by
  unfold bellProj
  rw [outerSelf_mul_outerSelf, bellVec_overlap]
  by_cases hpq : p = q
  · subst hpq; simp [outerSelf]
  · simp [hpq]

theorem bellProj_isStarProjection (p : Fin 4) :
    IsStarProjection (bellProj p) := by
  refine ⟨?_, outerSelf_conjTranspose _⟩
  change bellProj p * bellProj p = bellProj p
  simp [bellProj_mul_bellProj]

theorem sum_bellProj : (∑ p : Fin 4, bellProj p) = (1 : Op EPRSite) := by
  have hsq2 : ((Real.sqrt 2 : ℂ)) * ((Real.sqrt 2 : ℂ)) = 2 := by
    norm_cast; exact Real.mul_self_sqrt (by norm_num)
  have hinv2 : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (1 / 2 : ℂ) := by
    rw [← mul_inv, hsq2, one_div]
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    simp only [Fin.sum_univ_four, Matrix.sum_apply, bellProj, outerSelf, Matrix.of_apply,
      bellVec, realPauli, pauliMatrix, Matrix.one_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Prod.mk.injEq, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.zero_eta, Fin.mk_one] <;>
    ring_nf <;>
    simp [hinv2] <;>
    norm_num

theorem perturbQ_eq_sum (d : ℝ) :
    perturbQ d = ∑ p : Fin 4, (if p = 0 then (1 : ℂ) else (d : ℂ)) • bellProj p := by
  unfold perturbQ
  rw [Fin.sum_univ_four]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, one_smul, smul_add]
  abel

theorem perturbLambda_eq_sum (d : ℝ) :
    perturbLambda d = ∑ p : Fin 4, (if p = 0 then (d : ℂ) else (1 : ℂ)) • bellProj p := by
  unfold perturbLambda
  rw [Fin.sum_univ_four]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, one_smul]
  abel

theorem perturbLambda_mul_perturbQ (d : ℝ) :
    perturbLambda d * perturbQ d = (d : ℂ) • (1 : Op EPRSite) := by
  rw [perturbLambda_eq_sum, perturbQ_eq_sum, Finset.sum_mul]
  have hterm : ∀ p : Fin 4,
      ((if p = 0 then (d : ℂ) else 1) • bellProj p) *
        (∑ q : Fin 4, (if q = 0 then (1 : ℂ) else (d : ℂ)) • bellProj q) =
        (d : ℂ) • bellProj p := by
    intro p
    rw [Finset.mul_sum, Finset.sum_eq_single p]
    · rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, bellProj_mul_bellProj, ite_eq_left rfl,
        smul_smul]
      by_cases hp : p = 0 <;> simp [hp]
    · intro q _ hqp
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, bellProj_mul_bellProj,
        ite_eq_right hqp.symm, smul_zero, smul_zero]
    · intro habs; exact (habs (mem_univ p)).elim
  rw [Finset.sum_congr rfl fun p _ => hterm p, ← Finset.smul_sum, sum_bellProj]

theorem perturbLambda_conjTranspose (d : ℝ) :
    (perturbLambda d)ᴴ = perturbLambda d := by
  rw [perturbLambda_eq_sum, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.conjTranspose_smul, bellProj, outerSelf_conjTranspose]
  by_cases hp : p = 0 <;> simp [hp]

/-! ## Multi-site Bell basis, `lambdaOnWires` bounds, and `choiGateProj` projection -/

/-- Multi-site Bell vector `⨂_{i : ι} |Φ_{p i}⟩` on `ι → EPRSite`. -/
def piBellVec {ι : Type*} [Fintype ι] (p : ι → Fin 4) : (ι → EPRSite) → ℂ :=
  fun x => ∏ i : ι, bellVec (p i) (x i)

theorem piBellVec_overlap {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι → Fin 4) :
    Kitaev.overlap (piBellVec p) (piBellVec q) = if p = q then 1 else 0 := by
  unfold Kitaev.overlap dotProduct piBellVec
  simp only [Pi.star_apply]
  have hSwap :
      (∑ x : ι → EPRSite, star (∏ i : ι, bellVec (p i) (x i)) * ∏ i : ι, bellVec (q i) (x i)) =
        ∏ i : ι, ∑ ab : EPRSite, star (bellVec (p i) ab) * bellVec (q i) ab := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [star_prod, ← Finset.prod_mul_distrib]
  rw [hSwap]
  have hFactor :
      (∏ i : ι, ∑ ab : EPRSite, star (bellVec (p i) ab) * bellVec (q i) ab) =
        ∏ i : ι, (if p i = q i then (1 : ℂ) else 0) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    exact bellVec_overlap (p i) (q i)
  rw [hFactor]
  by_cases hpq : p = q
  · subst hpq; simp
  · rw [ite_eq_right hpq]
    have hex : ∃ i : ι, p i ≠ q i := Function.ne_iff.mp hpq
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (mem_univ i₀) (by simp [hi₀])

theorem sum_outerSelf_piBellVec {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (∑ p : ι → Fin 4, outerSelf (piBellVec p)) = (1 : Op (ι → EPRSite)) := by
  classical
  ext x y
  simp only [Matrix.sum_apply, outerSelf, Matrix.of_apply, piBellVec, Matrix.one_apply]
  have hSwap :
      (∑ p : ι → Fin 4, (∏ i : ι, bellVec (p i) (x i)) * star (∏ i : ι, bellVec (p i) (y i))) =
        ∏ i : ι, ∑ pi : Fin 4, bellVec pi (x i) * star (bellVec pi (y i)) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [star_prod, ← Finset.prod_mul_distrib]
  rw [hSwap]
  have hSite : ∀ i : ι,
      (∑ pi : Fin 4, bellVec pi (x i) * star (bellVec pi (y i))) =
        if x i = y i then (1 : ℂ) else 0 := by
    intro i
    have h1 := congrFun (congrFun sum_bellProj (x i)) (y i)
    simpa [Matrix.sum_apply, bellProj, outerSelf, Matrix.one_apply] using h1
  simp only [hSite]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [ite_eq_right hxy]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hxy
    exact Finset.prod_eq_zero (mem_univ i₀) (by simp [hi₀])

theorem lambdaOnWires_eq_sum {N : ℕ} (d : Fin N → ℝ) (S : Finset (Fin N)) :
    lambdaOnWires d S =
      ∑ p : ({j // j ∈ S} → Fin 4),
        (∏ j : {j // j ∈ S}, if p j = 0 then (d j.val : ℂ) else 1) •
          outerSelf (piBellVec p) := by
  ext x y
  simp only [lambdaOnWires, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    outerSelf, piBellVec, smul_eq_mul]
  have hSite : ∀ j : {j // j ∈ S},
      perturbLambda (d j.val) (x j) (y j) =
        ∑ pj : Fin 4, (if pj = 0 then (d j.val : ℂ) else 1) *
          (bellVec pj (x j) * star (bellVec pj (y j))) := by
    intro j
    have h := congrFun (congrFun (perturbLambda_eq_sum (d j.val)) (x j)) (y j)
    rw [h, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun pj _ => ?_
    simp [Matrix.smul_apply, bellProj, outerSelf, smul_eq_mul]
  simp only [hSite]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, star_prod]

theorem lambdaOnWires_conjTranspose {N : ℕ} (d : Fin N → ℝ) (S : Finset (Fin N)) :
    (lambdaOnWires d S)ᴴ = lambdaOnWires d S := by
  ext x y
  simp only [lambdaOnWires, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h := congrFun (congrFun (perturbLambda_conjTranspose (d j.val)) (x j)) (y j)
  simpa [Matrix.conjTranspose_apply] using h

theorem lambdaOnWires_sq_le_one {N : ℕ} {d : Fin N → ℝ} (S : Finset (Fin N))
    (hd0 : ∀ j, 0 ≤ d j) (hd1 : ∀ j, d j ≤ 1) :
    lambdaOnWires d S * lambdaOnWires d S ≤ 1 := by
  classical
  have hSq :
      lambdaOnWires d S * lambdaOnWires d S =
        ∑ p : ({j // j ∈ S} → Fin 4),
          (((∏ j : {j // j ∈ S}, if p j = 0 then d j.val else (1 : ℝ)) ^ 2 : ℝ) : ℂ) •
            outerSelf (piBellVec p) := by
    rw [lambdaOnWires_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single p]
    · rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, outerSelf_mul_outerSelf,
        piBellVec_overlap, ite_eq_left rfl, one_smul, smul_smul]
      have hScalar :
          ((∏ j : {j // j ∈ S}, if p j = 0 then (d j.val : ℂ) else (1 : ℂ)) *
            (∏ j : {j // j ∈ S}, if p j = 0 then (d j.val : ℂ) else (1 : ℂ))) =
            (((∏ j : {j // j ∈ S}, if p j = 0 then d j.val else (1 : ℝ)) ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_pow, sq, Complex.ofReal_prod]
        congr 1 <;> refine Finset.prod_congr rfl fun j _ => by by_cases hp : p j = 0 <;> simp [hp]
      rw [hScalar]
      rfl
    · intro q _ hqp
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, outerSelf_mul_outerSelf,
        piBellVec_overlap, ite_eq_right hqp.symm, zero_smul, smul_zero, smul_zero]
    · intro habs; exact (habs (mem_univ p)).elim
  change (1 - lambdaOnWires d S * lambdaOnWires d S).PosSemidef
  have hDiff :
      (1 : Op (EPROn S)) - lambdaOnWires d S * lambdaOnWires d S =
        ∑ p : ({j // j ∈ S} → Fin 4),
          (((1 : ℝ) - (∏ j : {j // j ∈ S}, if p j = 0 then d j.val else (1 : ℝ)) ^ 2 : ℝ) : ℂ) •
            outerSelf (piBellVec p) := by
    rw [← sum_outerSelf_piBellVec, hSq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    push_cast
    rw [sub_smul, one_smul]
  rw [hDiff]
  refine Matrix.posSemidef_sum _ fun p _ => ?_
  let f : {j // j ∈ S} → ℝ := fun j => if p j = 0 then d j.val else 1
  have hProdBounds : 0 ≤ (∏ j : {j // j ∈ S}, f j) ∧ (∏ j : {j // j ∈ S}, f j) ≤ 1 := by
    refine Finset.prod_induction f (fun x => 0 ≤ x ∧ x ≤ 1) ?_ ⟨by norm_num, by norm_num⟩ ?_
    · rintro a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩
      exact ⟨mul_nonneg ha0 hb0, by nlinarith⟩
    · intro j _
      dsimp [f]; split_ifs <;> exact ⟨by linarith [hd0 j.val], by linarith [hd1 j.val]⟩
  have hCoeff : 0 ≤ (1 : ℝ) - (∏ j : {j // j ∈ S}, f j) ^ 2 := by
    nlinarith [hProdBounds.1, hProdBounds.2]
  exact (outerSelf_posSemidef _).smul (Complex.zero_le_real.mpr hCoeff)

/-! ## Positivity `0 ≤ h ≤ 1` of all `Definition 2.2` parent Hamiltonian terms -/

theorem choiGateVec_normSq {N : ℕ} (g : LayerGate N) :
    Kitaev.vectorNormSq (choiGateVec g) = 1 := by
  have hU : g.matrix.valᴴ * g.matrix.val = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp g.matrix.property
  unfold Kitaev.vectorNormSq choiGateVec
  rw [Fintype.sum_prod_type]
  have hCol : ∀ x : On g.wires, (∑ y : On g.wires, ‖g.matrix.val y x‖ ^ 2) = 1 := by
    intro x
    have hdiag := congrFun (congrFun hU x) x
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at hdiag
    have hre := congrArg Complex.re hdiag
    simp only [Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hsq := TruthMines.Core.complex_star_mul_eq_norm_sq (g.matrix.val y x)
    have hre2 := congrArg Complex.re hsq
    rw [Complex.ofReal_re] at hre2
    exact hre2.symm
  have hTerm : ∀ x y : On g.wires,
      ‖(((Real.sqrt 2 : ℂ)) ^ g.wires.card)⁻¹ * g.matrix.val y x‖ ^ 2 =
        ((2 : ℝ) ^ g.wires.card)⁻¹ * ‖g.matrix.val y x‖ ^ 2 := by
    intro x y
    rw [norm_mul, mul_pow, norm_inv, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow, ← pow_mul, mul_comm g.wires.card 2,
      pow_mul, Real.sq_sqrt (by norm_num)]
  simp only [hTerm, ← Finset.mul_sum, hCol, mul_one, Finset.sum_const, nsmul_eq_mul]
  have hCard : (Fintype.card (On g.wires) : ℝ) = (2 : ℝ) ^ g.wires.card := by
    have hc : Fintype.card (On g.wires) = 2 ^ g.wires.card := by
      simp [On, Qubits]
    exact_mod_cast hc
  rw [Finset.card_univ, hCard, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num))]

theorem choiGateProj_isStarProjection {N : ℕ} (g : LayerGate N) :
    IsStarProjection (choiGateProj g) :=
  outerSelf_isStarProjection (choiGateVec_normSq g)

theorem isStarProjection_posSemidef {α : Type*} [Fintype α] [DecidableEq α]
    {P : Op α} (hP : IsStarProjection P) : P.PosSemidef := by
  have hEq : P = Pᴴ * P := by
    have hs : Pᴴ = P := hP.isSelfAdjoint.star_eq
    have hi : P * P = P := hP.isIdempotentElem
    rw [hs, hi]
  rw [hEq]
  exact Matrix.posSemidef_conjTranspose_mul_self P

private theorem sub_kronecker_eq {α β : Type*} (A₁ A₂ : Op α) (B : Op β) :
    (A₁ - A₂) ⊗ₖ B = A₁ ⊗ₖ B - A₂ ⊗ₖ B := by
  ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  simp [Matrix.kroneckerMap_apply, sub_mul]

private theorem kronecker_sub_eq {α β : Type*} (A : Op α) (B₁ B₂ : Op β) :
    A ⊗ₖ (B₁ - B₂) = A ⊗ₖ B₁ - A ⊗ₖ B₂ := by
  ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  simp [Matrix.kroneckerMap_apply, mul_sub]

private theorem reindex_posSemidef {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) {A : Op α} (hA : A.PosSemidef) :
    (Matrix.reindex e e A).PosSemidef :=
  hA.submatrix e.symm

private theorem reindex_le_one {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) {A : Op α} (hA : A ≤ 1) :
    Matrix.reindex e e A ≤ 1 := by
  change (1 - Matrix.reindex e e A).PosSemidef
  have hSub : (1 : Op β) - Matrix.reindex e e A = Matrix.reindex e e (1 - A) := by
    ext x y
    simp only [Matrix.sub_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hne : e.symm x ≠ e.symm y := fun h => hxy (e.symm.injective h)
      simp [hxy, hne]
  rw [hSub]
  exact reindex_posSemidef e hA

private theorem inflate_posSemidef_le_one {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (e : α ≃ β × γ) {A : Op β} (h0 : A.PosSemidef) (h1 : A ≤ 1) :
    (Kitaev.inflate e A).PosSemidef ∧ Kitaev.inflate e A ≤ 1 := by
  refine ⟨?_, ?_⟩
  · unfold Kitaev.inflate
    exact reindex_posSemidef e.symm (h0.kronecker Matrix.PosSemidef.one)
  · change (1 - Kitaev.inflate e A).PosSemidef
    rw [← Kitaev.inflate_one e, ← Kitaev.inflate_sub e]
    unfold Kitaev.inflate
    exact reindex_posSemidef e.symm (h1.kronecker Matrix.PosSemidef.one)

private theorem liftBulk_posSemidef_le_one {D N : ℕ} {B : Op (BulkBasis D N)}
    (h0 : B.PosSemidef) (h1 : B ≤ 1) :
    (liftBulk B).PosSemidef ∧ liftBulk B ≤ 1 := by
  refine ⟨h0.kronecker Matrix.PosSemidef.one, ?_⟩
  change ((1 : Op (PEPSBasis D N)) - (B ⊗ₖ (1 : Op (OutBasis N)))).PosSemidef
  have hSub : (1 : Op (PEPSBasis D N)) - (B ⊗ₖ (1 : Op (OutBasis N))) =
      (1 - B) ⊗ₖ (1 : Op (OutBasis N)) := by
    rw [sub_kronecker_eq, Matrix.one_kronecker_one]
  rw [hSub]
  exact h1.kronecker Matrix.PosSemidef.one

private theorem conj_herm_posSemidef_le_one {α : Type*} [Fintype α] [DecidableEq α]
    {Λ M : Op α} (hΛh : Λᴴ = Λ) (hΛsq : Λ * Λ ≤ 1)
    (hM0 : M.PosSemidef) (hM1 : M ≤ 1) :
    (Λ * M * Λ).PosSemidef ∧ Λ * M * Λ ≤ 1 := by
  have h0 : (Λ * M * Λ).PosSemidef := by
    have hc := hM0.conjTranspose_mul_mul_same Λ
    rwa [hΛh] at hc
  refine ⟨h0, ?_⟩
  have h1 : Λ * M * Λ ≤ Λ * Λ := by
    change (Λ * Λ - Λ * M * Λ).PosSemidef
    have hEq : Λ * Λ - Λ * M * Λ = Λᴴ * (1 - M) * Λ := by
      rw [hΛh, mul_sub, mul_one, sub_mul]
    rw [hEq]
    exact hM1.conjTranspose_mul_mul_same Λ
  exact h1.trans hΛsq

theorem inputParentTerm_posSemidef_le_one {D N : ℕ} (hD : 0 < D)
    (δ : InjectivityMap D N) (chk : LocalInputCheck N) :
    (inputParentTerm hD δ chk).PosSemidef ∧ inputParentTerm hD δ chk ≤ 1 := by
  let ℓ₀ : Fin D := ⟨0, hD⟩
  let ΛR : Op (EPROn chk.wires) := lambdaOnWires (δ.val ℓ₀) chk.wires
  let gCol1 : Op (EPROn chk.wires) :=
    Matrix.reindex (eprOnSplitCols chk.wires).symm (eprOnSplitCols chk.wires).symm
      (chk.op ⊗ₖ (1 : Op (On chk.wires)))
  have hg0 : gCol1.PosSemidef :=
    reindex_posSemidef _ (chk.posSemidef.kronecker Matrix.PosSemidef.one)
  have hg1 : gCol1 ≤ 1 := by
    refine reindex_le_one _ ?_
    change ((1 : Op (On chk.wires × On chk.wires)) - (chk.op ⊗ₖ 1)).PosSemidef
    rw [← Matrix.one_kronecker_one, ← sub_kronecker_eq]
    exact chk.le_one.kronecker Matrix.PosSemidef.one
  have hΛh : ΛRᴴ = ΛR := lambdaOnWires_conjTranspose (δ.val ℓ₀) chk.wires
  have hΛsq : ΛR * ΛR ≤ 1 :=
    lambdaOnWires_sq_le_one chk.wires (fun j => le_of_lt (δ.pos ℓ₀ j)) (δ.le_one ℓ₀)
  obtain ⟨hLoc0, hLoc1⟩ := conj_herm_posSemidef_le_one hΛh hΛsq hg0 hg1
  obtain ⟨hInf0, hInf1⟩ := inflate_posSemidef_le_one (splitBulkSingleLayer ℓ₀ chk.wires) hLoc0 hLoc1
  exact liftBulk_posSemidef_le_one hInf0 hInf1

theorem bulkPropTerm_posSemidef_le_one {D N : ℕ} (δ : InjectivityMap D N)
    (ℓ : Fin D) (hℓ : ℓ.val + 1 < D) (g : LayerGate N) :
    (bulkPropTerm δ ℓ hℓ g).PosSemidef ∧ bulkPropTerm δ ℓ hℓ g ≤ 1 := by
  let ℓ' : Fin D := ⟨ℓ.val + 1, hℓ⟩
  have hne : ℓ ≠ ℓ' := fun h => by have hv := congrArg Fin.val h; dsimp [ℓ'] at hv; omega
  let Λ1 := lambdaOnWires (δ.val ℓ) g.wires
  let Λ2 := lambdaOnWires (δ.val ℓ') g.wires
  let Λ12 : Op (EPROn g.wires × EPROn g.wires) := Λ1 ⊗ₖ Λ2
  have hΛ12h : Λ12ᴴ = Λ12 := by
    dsimp [Λ12, Λ1, Λ2]
    rw [TruthMines.Core.kronecker_conjTranspose, lambdaOnWires_conjTranspose,
      lambdaOnWires_conjTranspose]
  have hΛ12sq : Λ12 * Λ12 ≤ 1 := by
    dsimp [Λ12]
    rw [TruthMines.Core.kronecker_mul_kronecker]
    have h1 : Λ1 * Λ1 ≤ 1 :=
      lambdaOnWires_sq_le_one g.wires (fun j => le_of_lt (δ.pos ℓ j)) (δ.le_one ℓ)
    have h2 : Λ2 * Λ2 ≤ 1 :=
      lambdaOnWires_sq_le_one g.wires (fun j => le_of_lt (δ.pos ℓ' j)) (δ.le_one ℓ')
    have hA : (Λ1 * Λ1) ⊗ₖ (Λ2 * Λ2) ≤ (1 : Op (EPROn g.wires)) ⊗ₖ (Λ2 * Λ2) := by
      change (((1 : Op (EPROn g.wires)) ⊗ₖ (Λ2 * Λ2)) - ((Λ1 * Λ1) ⊗ₖ (Λ2 * Λ2))).PosSemidef
      rw [← sub_kronecker_eq]
      have h2pos : (Λ2 * Λ2).PosSemidef := by
        have hp := Matrix.posSemidef_conjTranspose_mul_self Λ2
        rwa [lambdaOnWires_conjTranspose] at hp
      exact h1.kronecker h2pos
    have hB : (1 : Op (EPROn g.wires)) ⊗ₖ (Λ2 * Λ2) ≤ 1 := by
      change ((1 : Op (EPROn g.wires × EPROn g.wires)) - (1 ⊗ₖ (Λ2 * Λ2))).PosSemidef
      rw [← Matrix.one_kronecker_one, ← kronecker_sub_eq]
      exact Matrix.PosSemidef.one.kronecker h2
    exact hA.trans hB
  have hP : IsStarProjection (1 - choiGateProj g) := (choiGateProj_isStarProjection g).one_sub
  have hP0 : (1 - choiGateProj g).PosSemidef := isStarProjection_posSemidef hP
  have hP1 : 1 - choiGateProj g ≤ 1 := by
    change (1 - (1 - choiGateProj g)).PosSemidef
    rw [sub_sub_cancel]
    exact isStarProjection_posSemidef (choiGateProj_isStarProjection g)
  obtain ⟨hDef0, hDef1⟩ := inflate_posSemidef_le_one (twoLayerChoiColsEquiv g.wires) hP0 hP1
  obtain ⟨hLoc0, hLoc1⟩ := conj_herm_posSemidef_le_one hΛ12h hΛ12sq hDef0 hDef1
  obtain ⟨hInf0, hInf1⟩ := inflate_posSemidef_le_one (splitBulkTwoLayers hne g.wires) hLoc0 hLoc1
  exact liftBulk_posSemidef_le_one hInf0 hInf1

theorem lastPropTerm_posSemidef_le_one {D N : ℕ} (hD : 0 < D)
    (δ : InjectivityMap D N) (g : LayerGate N) :
    (lastPropTerm hD δ g).PosSemidef ∧ lastPropTerm hD δ g ≤ 1 := by
  let ℓL : Fin D := ⟨D - 1, by omega⟩
  let Λ1 := lambdaOnWires (δ.val ℓL) g.wires
  let ΛL : Op (EPROn g.wires × On g.wires) := Λ1 ⊗ₖ (1 : Op (On g.wires))
  have hΛLh : ΛLᴴ = ΛL := by
    dsimp [ΛL, Λ1]
    rw [TruthMines.Core.kronecker_conjTranspose, lambdaOnWires_conjTranspose,
      Matrix.conjTranspose_one]
  have hΛLsq : ΛL * ΛL ≤ 1 := by
    dsimp [ΛL]
    rw [TruthMines.Core.kronecker_mul_kronecker, one_mul]
    have h1 : Λ1 * Λ1 ≤ 1 :=
      lambdaOnWires_sq_le_one g.wires (fun j => le_of_lt (δ.pos ℓL j)) (δ.le_one ℓL)
    change ((1 : Op (EPROn g.wires × On g.wires)) - ((Λ1 * Λ1) ⊗ₖ 1)).PosSemidef
    rw [← Matrix.one_kronecker_one, ← sub_kronecker_eq]
    exact h1.kronecker Matrix.PosSemidef.one
  have hP : IsStarProjection (1 - choiGateProj g) := (choiGateProj_isStarProjection g).one_sub
  have hP1 : 1 - choiGateProj g ≤ 1 := by
    change (1 - (1 - choiGateProj g)).PosSemidef
    rw [sub_sub_cancel]
    exact isStarProjection_posSemidef (choiGateProj_isStarProjection g)
  obtain ⟨hDef0, hDef1⟩ :=
    inflate_posSemidef_le_one (lastLayerChoiColsEquiv g.wires) (isStarProjection_posSemidef hP) hP1
  obtain ⟨hLoc0, hLoc1⟩ := conj_herm_posSemidef_le_one hΛLh hΛLsq hDef0 hDef1
  exact inflate_posSemidef_le_one (splitPEPSLastLayer hD g.wires) hLoc0 hLoc1

theorem layerPropTerm_posSemidef_le_one {D N : ℕ} (hD : 0 < D)
    (δ : InjectivityMap D N) (C : PEPSCircuit D N) (ℓ : Fin D) (i : Fin (C ℓ).numGates) :
    (layerPropTerm hD δ C ℓ i).PosSemidef ∧ layerPropTerm hD δ C ℓ i ≤ 1 := by
  unfold layerPropTerm
  split_ifs with hℓ
  · exact bulkPropTerm_posSemidef_le_one δ ℓ hℓ ((C ℓ).gates i)
  · exact lastPropTerm_posSemidef_le_one hD δ ((C ℓ).gates i)


theorem inputParentHamiltonian_posSemidef {D N : ℕ} (hD : 0 < D)
    (δ : InjectivityMap D N) (F : InputCheckFamily N) :
    (inputParentHamiltonian hD δ F).PosSemidef :=
  Matrix.posSemidef_sum _ fun s _ => (inputParentTerm_posSemidef_le_one hD δ (F.checks s)).1

theorem layerPropHamiltonian_posSemidef {D N : ℕ} (hD : 0 < D)
    (δ : InjectivityMap D N) (C : PEPSCircuit D N) (ℓ : Fin D) :
    (layerPropHamiltonian hD δ C ℓ).PosSemidef :=
  Matrix.posSemidef_sum _ fun i _ => (layerPropTerm_posSemidef_le_one hD δ C ℓ i).1

theorem parentHamiltonian_posSemidef {D N : ℕ} (hD : 0 < D)
    (δ : InjectivityMap D N) (F : InputCheckFamily N) (C : PEPSCircuit D N) :
    (parentHamiltonian hD δ F C).PosSemidef :=
  (inputParentHamiltonian_posSemidef hD δ F).add
    (Matrix.posSemidef_sum _ fun ℓ _ => layerPropHamiltonian_posSemidef hD δ C ℓ)

/-! ## Positive-semidefinite energy, kernel, and ordering helpers -/

theorem posSemidef_exists_conjTranspose_mul_self {α : Type*} [Fintype α] [DecidableEq α]
    {M : Op α} (hM : M.PosSemidef) :
    ∃ R : Op α, M = Rᴴ * R := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  rw [Matrix.star_eq_conjTranspose] at hR
  exact ⟨R, hR⟩

theorem posSemidef_energy_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    {M : Op α} (hM : M.PosSemidef) (ψ : α → ℂ) :
    0 ≤ Kitaev.energy M ψ := by
  obtain ⟨R, rfl⟩ := posSemidef_exists_conjTranspose_mul_self hM
  rw [Kitaev.energy_gram]
  exact Kitaev.vectorNormSq_nonneg _

theorem posSemidef_energy_eq_zero_iff {α : Type*} [Fintype α] [DecidableEq α]
    {M : Op α} (hM : M.PosSemidef) (ψ : α → ℂ) :
    Kitaev.energy M ψ = 0 ↔ M *ᵥ ψ = 0 := by
  constructor
  · intro h0
    obtain ⟨R, rfl⟩ := posSemidef_exists_conjTranspose_mul_self hM
    rw [Kitaev.energy_gram, Kitaev.vectorNormSq_eq_zero] at h0
    rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  · intro h0
    simp [Kitaev.energy, Kitaev.overlap, h0]

theorem energy_sub_eq {α : Type*} [Fintype α] (A B : Op α) (ψ : α → ℂ) :
    Kitaev.energy (A - B) ψ = Kitaev.energy A ψ - Kitaev.energy B ψ := by
  simp [Kitaev.energy, Matrix.sub_mulVec, Kitaev.overlap_sub_right]

theorem energy_add_eq {α : Type*} [Fintype α] (A B : Op α) (ψ : α → ℂ) :
    Kitaev.energy (A + B) ψ = Kitaev.energy A ψ + Kitaev.energy B ψ := by
  simp [Kitaev.energy, Kitaev.overlap, Matrix.add_mulVec, dotProduct_add]

theorem energy_le_of_le {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Op α} (h : A ≤ B) (ψ : α → ℂ) :
    Kitaev.energy A ψ ≤ Kitaev.energy B ψ := by
  have h0 : 0 ≤ Kitaev.energy (B - A) ψ := posSemidef_energy_nonneg h ψ
  rw [energy_sub_eq] at h0
  linarith

theorem energy_le_vectorNormSq_of_le_one {α : Type*} [Fintype α] [DecidableEq α]
    {A : Op α} (h : A ≤ 1) (ψ : α → ℂ) :
    Kitaev.energy A ψ ≤ Kitaev.vectorNormSq ψ := by
  have hle := energy_le_of_le h ψ
  have hone : Kitaev.energy (1 : Op α) ψ = Kitaev.vectorNormSq ψ := by
    simp [Kitaev.energy, Kitaev.overlap_self]
  linarith

/-! ## Bell-basis noisy-circuit expansion and output reduced state (`Claim 2.1`) -/

/-- Amplitude weight `∏_{(ℓ, j)} δ_{ℓ, j}^{1_{P(ℓ, j) ≠ 0}}` of bulk Pauli configuration `P`. -/
def bulkWeight {D N : ℕ} (δ : InjectivityMap D N) (P : BulkLoc D N → Fin 4) : ℝ :=
  ∏ loc : BulkLoc D N, if P loc = 0 then 1 else δ.val loc.1 loc.2

/-- Normalization denominator `∏_{(ℓ, j)} (1 + 3 δ_{ℓ, j}^2)` of the bulk Bell distribution. -/
def bulkNormFactor {D N : ℕ} (δ : InjectivityMap D N) : ℝ :=
  ∏ loc : BulkLoc D N, (1 + 3 * (δ.val loc.1 loc.2) ^ 2)

/-- Exact bulk depolarizing probability `w_δ(P)^2 / ∏ (1 + 3 δ^2)` (`arXiv:2309.16475v2`, Eq. 9). -/
def bulkNoiseProb {D N : ℕ} (δ : InjectivityMap D N) (P : BulkLoc D N → Fin 4) : ℝ :=
  (bulkWeight δ P) ^ 2 / bulkNormFactor δ

theorem bulkWeight_pos {D N : ℕ} (δ : InjectivityMap D N) (P : BulkLoc D N → Fin 4) :
    0 < bulkWeight δ P := by
  unfold bulkWeight
  refine Finset.prod_pos fun loc _ => ?_
  split_ifs
  · norm_num
  · exact δ.pos loc.1 loc.2

theorem bulkNormFactor_pos {D N : ℕ} (δ : InjectivityMap D N) :
    0 < bulkNormFactor δ := by
  unfold bulkNormFactor
  refine Finset.prod_pos fun loc _ => ?_
  have h := δ.pos loc.1 loc.2
  positivity

theorem sum_bulkWeight_sq {D N : ℕ} (δ : InjectivityMap D N) :
    (∑ P : BulkLoc D N → Fin 4, (bulkWeight δ P) ^ 2) = bulkNormFactor δ := by
  unfold bulkWeight bulkNormFactor
  have hPow : ∀ P : BulkLoc D N → Fin 4,
      (∏ loc : BulkLoc D N, if P loc = 0 then (1 : ℝ) else δ.val loc.1 loc.2) ^ 2 =
        ∏ loc : BulkLoc D N, (if P loc = 0 then (1 : ℝ) else δ.val loc.1 loc.2) ^ 2 := by
    intro P
    rw [← Finset.prod_pow]
  simp only [hPow]
  rw [← Fintype.prod_sum (fun (loc : BulkLoc D N) (p : Fin 4) =>
    (if p = 0 then (1 : ℝ) else δ.val loc.1 loc.2) ^ 2)]
  refine Finset.prod_congr rfl fun loc _ => ?_
  rw [Fin.sum_univ_four]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
  ring

theorem bulkNoiseProb_pos {D N : ℕ} (δ : InjectivityMap D N) (P : BulkLoc D N → Fin 4) :
    0 < bulkNoiseProb δ P :=
  div_pos (pow_pos (bulkWeight_pos δ P) 2) (bulkNormFactor_pos δ)

theorem sum_bulkNoiseProb {D N : ℕ} (δ : InjectivityMap D N) :
    (∑ P : BulkLoc D N → Fin 4, bulkNoiseProb δ P) = 1 := by
  unfold bulkNoiseProb
  rw [← Finset.sum_div, sum_bulkWeight_sq, div_self (ne_of_gt (bulkNormFactor_pos δ))]

theorem bulkQOp_eq_bell_sum {D N : ℕ} (δ : InjectivityMap D N) (b b' : BulkBasis D N) :
    bulkQOp δ b b' =
      ∑ P : BulkLoc D N → Fin 4,
        (bulkWeight δ P : ℂ) * bulkBellVec P b * bulkBellVec P b' := by
  unfold bulkQOp bulkWeight bulkBellVec
  simp only [Matrix.of_apply]
  have hSite : ∀ loc : BulkLoc D N,
      perturbQ (δ.val loc.1 loc.2) (b loc) (b' loc) =
        ∑ p : Fin 4, (if p = 0 then (1 : ℂ) else (δ.val loc.1 loc.2 : ℂ)) *
          (bellVec p (b loc) * bellVec p (b' loc)) := by
    intro loc
    have h := congrFun (congrFun (perturbQ_eq_sum (δ.val loc.1 loc.2)) (b loc)) (b' loc)
    rw [h, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [Matrix.smul_apply, bellProj, outerSelf, bellVec_star, smul_eq_mul]
  simp only [hSite]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Complex.ofReal_prod]
  have hW :
      (∏ loc : BulkLoc D N, if P loc = 0 then (1 : ℂ) else (δ.val loc.1 loc.2 : ℂ)) =
        ∏ loc : BulkLoc D N, Complex.ofReal (if P loc = 0 then (1 : ℝ) else δ.val loc.1 loc.2) := by
    refine Finset.prod_congr rfl fun loc _ => ?_
    by_cases hp : P loc = 0 <;> simp [hp]
  rw [hW]
  ring

private theorem list_prod_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (xs : List (Op α)),
      (∀ A ∈ xs, A ∈ Matrix.unitaryGroup α ℂ) → xs.prod ∈ Matrix.unitaryGroup α ℂ
  | [], _ => by
      change (1 : Op α) ∈ Matrix.unitaryGroup α ℂ
      exact Matrix.mem_unitaryGroup_iff'.mpr (by simp)
  | A :: as, h => by
      rw [List.prod_cons]
      exact mul_mem (h A List.mem_cons_self)
        (list_prod_mem_unitaryGroup as fun B hB => h B (List.mem_cons_of_mem A hB))

theorem layerPauliOp_mem_unitaryGroup {N : ℕ} (P : Fin N → Fin 4) :
    layerPauliOp P ∈ Matrix.unitaryGroup (OutBasis N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext x y
  change (∑ z : OutBasis N, star (layerPauliOp P z x) * layerPauliOp P z y) =
    (1 : Op (OutBasis N)) x y
  simp only [layerPauliOp, Matrix.of_apply, Matrix.one_apply]
  have hSwap :
      (∑ z : OutBasis N,
        star (∏ j : Fin N, realPauli (P j) (z j) (x j)) *
          ∏ j : Fin N, realPauli (P j) (z j) (y j)) =
        ∏ j : Fin N, ∑ b : Fin 2, star (realPauli (P j) b (x j)) * realPauli (P j) b (y j) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [star_prod, ← Finset.prod_mul_distrib]
  rw [hSwap]
  have hSite : ∀ j : Fin N,
      (∑ b : Fin 2, star (realPauli (P j) b (x j)) * realPauli (P j) b (y j)) =
        if x j = y j then (1 : ℂ) else 0 := by
    intro j
    have hu := Matrix.mem_unitaryGroup_iff'.mp (realPauli_unitary (P j))
    have hxy := congrFun (congrFun hu (x j)) (y j)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hxy
  simp only [hSite]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [ite_eq_right hxy]
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hxy
    exact Finset.prod_eq_zero (mem_univ j₀) (by simp [hj₀])

theorem LayerGate.onWires_mem_unitaryGroup {N : ℕ} (g : LayerGate N) :
    g.onWires ∈ Matrix.unitaryGroup (OutBasis N) ℂ :=
  Kitaev.inflate_unitary (Kitaev.splitSites g.wires) g.matrix.property

theorem CircuitLayer.unitary_mem_unitaryGroup {N : ℕ} (L : CircuitLayer N) :
    L.unitary ∈ Matrix.unitaryGroup (OutBasis N) ℂ := by
  unfold CircuitLayer.unitary
  refine list_prod_mem_unitaryGroup _ fun A hA => ?_
  rw [List.mem_ofFn] at hA
  rcases hA with ⟨i, rfl⟩
  exact (L.gates i).onWires_mem_unitaryGroup

theorem PEPSCircuit.noiselessUnitary_mem_unitaryGroup {D N : ℕ} (C : PEPSCircuit D N) :
    C.noiselessUnitary ∈ Matrix.unitaryGroup (OutBasis N) ℂ := by
  unfold PEPSCircuit.noiselessUnitary
  refine list_prod_mem_unitaryGroup _ fun A hA => ?_
  rw [List.mem_reverse, List.mem_ofFn] at hA
  rcases hA with ⟨ℓ, rfl⟩
  exact (C ℓ).unitary_mem_unitaryGroup

theorem PEPSCircuit.noisyUnitary_mem_unitaryGroup {D N : ℕ} (C : PEPSCircuit D N)
    (P : BulkLoc D N → Fin 4) :
    C.noisyUnitary P ∈ Matrix.unitaryGroup (OutBasis N) ℂ := by
  unfold PEPSCircuit.noisyUnitary
  refine list_prod_mem_unitaryGroup _ fun A hA => ?_
  rw [List.mem_reverse, List.mem_ofFn] at hA
  rcases hA with ⟨ℓ, rfl⟩
  exact mul_mem (C ℓ).unitary_mem_unitaryGroup (layerPauliOp_mem_unitaryGroup _)

theorem layerPauliOp_zero {N : ℕ} :
    layerPauliOp (fun _ : Fin N => (0 : Fin 4)) = (1 : Op (OutBasis N)) := by
  ext x y
  simp only [layerPauliOp, Matrix.of_apply, realPauli, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [ite_eq_right hxy]
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hxy
    exact Finset.prod_eq_zero (mem_univ j₀) (by simp [hj₀])

theorem PEPSCircuit.noisyUnitary_zero {D N : ℕ} (C : PEPSCircuit D N) :
    C.noisyUnitary (fun _ => 0) = C.noiselessUnitary := by
  unfold PEPSCircuit.noisyUnitary PEPSCircuit.noiselessUnitary
  apply congrArg List.prod
  apply congrArg List.reverse
  apply congrArg List.ofFn
  funext ℓ
  rw [layerPauliOp_zero, mul_one]

private def snocFinEquiv (k : ℕ) (α : Type*) :
    ((Fin (k + 1) → α) × α) ≃ (Fin (k + 2) → α) where
  toFun p i := if hi : i.val < k + 1 then p.1 ⟨i.val, hi⟩ else p.2
  invFun a := (fun i => a i.castSucc, a (Fin.last (k + 1)))
  left_inv := by
    rintro ⟨aInit, aLast⟩
    refine Prod.ext ?_ ?_
    · funext i
      simp [i.isLt]
    · simp
  right_inv := by
    intro a
    funext i
    dsimp
    by_cases hi : i.val < k + 1
    · simp [hi]
    · simp [hi]
      have hEq : (Fin.last (k + 1) : Fin (k + 2)) = i := by
        apply Fin.ext; dsimp; omega
      rw [hEq]

private theorem list_ofFn_snoc {β : Type*} (m : ℕ) (f : Fin (m + 1) → β) :
    List.ofFn f = (List.ofFn fun i : Fin m => f i.castSucc) ++ [f (Fin.last m)] := by
  refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
  rw [List.getElem_ofFn]
  have hlt : idx < m + 1 := by simpa using h1
  by_cases hm : idx < m
  · have hlen : idx < (List.ofFn fun i : Fin m => f i.castSucc).length := by simpa using hm
    rw [List.getElem_append_left hlen, List.getElem_ofFn]
    rfl
  · have hlen : (List.ofFn fun i : Fin m => f i.castSucc).length ≤ idx := by
      simp; omega
    rw [List.getElem_append_right hlen]
    have hidx : idx - (List.ofFn fun i : Fin m => f i.castSucc).length = 0 := by
      simp; omega
    simp only [hidx, List.getElem_cons_zero]
    congr 1
    apply Fin.ext
    dsimp
    omega

private theorem chain_prod_sum {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (D : ℕ) (hD : 0 < D) (M : Fin D → Op α) (v₀ : α → ℂ) (c : α),
      (∑ a : Fin D → α,
        v₀ (a ⟨0, hD⟩) *
          ∏ ℓ : Fin D, M ℓ (if hℓ : ℓ.val + 1 < D then a ⟨ℓ.val + 1, hℓ⟩ else c) (a ℓ)) =
        (((List.ofFn M).reverse).prod *ᵥ v₀) c
  | 0, hD, _, _, _ => (Nat.lt_irrefl 0 hD).elim
  | 1, _, M, v₀, c => by
      have hEquiv :
          (∑ a : Fin 1 → α,
            v₀ (a ⟨0, Nat.one_pos⟩) *
              ∏ ℓ : Fin 1, M ℓ (if hℓ : ℓ.val + 1 < 1 then a ⟨ℓ.val + 1, hℓ⟩ else c) (a ℓ)) =
            ∑ x : α, v₀ x * M 0 c x := by
        refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) α) _ _ fun a => ?_
        rw [Fin.prod_univ_one]
        have h0 : (⟨0, Nat.one_pos⟩ : Fin 1) = 0 := rfl
        have hnot : ¬ ((0 : Fin 1).val + 1 < 1) := by decide
        rw [h0, dite_eq_right hnot]
        rfl
      rw [hEquiv, list_ofFn_snoc 0 M]
      simp [Matrix.mulVec, dotProduct, mul_comm]
  | k + 2, hD, M, v₀, c => by
      have hReindex :=
        (Fintype.sum_equiv (snocFinEquiv k α)
          (fun p : (Fin (k + 1) → α) × α =>
            let a := snocFinEquiv k α p
            v₀ (a ⟨0, hD⟩) *
              ∏ ℓ : Fin (k + 2),
                M ℓ (if hℓ : ℓ.val + 1 < k + 2 then a ⟨ℓ.val + 1, hℓ⟩ else c) (a ℓ))
          (fun a : Fin (k + 2) → α =>
            v₀ (a ⟨0, hD⟩) *
              ∏ ℓ : Fin (k + 2),
                M ℓ (if hℓ : ℓ.val + 1 < k + 2 then a ⟨ℓ.val + 1, hℓ⟩ else c) (a ℓ))
          (fun _ => rfl)).symm
      rw [hReindex, Fintype.sum_prod_type, Finset.sum_comm]
      have hInner : ∀ aLast : α,
          (∑ aInit : Fin (k + 1) → α,
            let a := snocFinEquiv k α (aInit, aLast)
            v₀ (a ⟨0, hD⟩) *
              ∏ ℓ : Fin (k + 2),
                M ℓ (if hℓ : ℓ.val + 1 < k + 2 then a ⟨ℓ.val + 1, hℓ⟩ else c) (a ℓ)) =
            M (Fin.last (k + 1)) c aLast *
              ((((List.ofFn fun i : Fin (k + 1) => M i.castSucc).reverse).prod) *ᵥ v₀) aLast := by
        intro aLast
        have hTerm : ∀ aInit : Fin (k + 1) → α,
            (let a := snocFinEquiv k α (aInit, aLast)
             v₀ (a ⟨0, hD⟩) *
               ∏ ℓ : Fin (k + 2),
                 M ℓ (if hℓ : ℓ.val + 1 < k + 2 then a ⟨ℓ.val + 1, hℓ⟩ else c) (a ℓ)) =
              M (Fin.last (k + 1)) c aLast *
                (v₀ (aInit ⟨0, Nat.succ_pos k⟩) *
                  ∏ ℓ : Fin (k + 1),
                    M ℓ.castSucc
                      (if hℓ : ℓ.val + 1 < k + 1 then aInit ⟨ℓ.val + 1, hℓ⟩ else aLast)
                      (aInit ℓ)) := by
          intro aInit
          dsimp only
          rw [Fin.prod_univ_castSucc]
          have h0 : snocFinEquiv k α (aInit, aLast) ⟨0, hD⟩ = aInit ⟨0, Nat.succ_pos k⟩ := by
            simp [snocFinEquiv]
          have hLast :
              M (Fin.last (k + 1))
                (if hℓ : (Fin.last (k + 1)).val + 1 < k + 2 then
                  snocFinEquiv k α (aInit, aLast) ⟨(Fin.last (k + 1)).val + 1, hℓ⟩
                 else c)
                (snocFinEquiv k α (aInit, aLast) (Fin.last (k + 1))) =
                M (Fin.last (k + 1)) c aLast := by
            have hnot1 : ¬ ((Fin.last (k + 1)).val + 1 < k + 2) := by
              change ¬ (k + 1 + 1 < k + 2); omega
            rw [dite_eq_right hnot1]
            simp [snocFinEquiv]
          have hPrefix :
              (∏ ℓ : Fin (k + 1),
                M ℓ.castSucc
                  (if hℓ : (ℓ.castSucc).val + 1 < k + 2 then
                    snocFinEquiv k α (aInit, aLast) ⟨(ℓ.castSucc).val + 1, hℓ⟩
                   else c)
                  (snocFinEquiv k α (aInit, aLast) ℓ.castSucc)) =
                ∏ ℓ : Fin (k + 1),
                  M ℓ.castSucc
                    (if hℓ : ℓ.val + 1 < k + 1 then aInit ⟨ℓ.val + 1, hℓ⟩ else aLast)
                    (aInit ℓ) := by
            refine Finset.prod_congr rfl fun ℓ _ => ?_
            have hlt2 : (ℓ.castSucc).val + 1 < k + 2 := by
              change ℓ.val + 1 < k + 2; omega
            rw [dite_eq_left hlt2]
            have hRight : snocFinEquiv k α (aInit, aLast) ℓ.castSucc = aInit ℓ := by
              dsimp [snocFinEquiv]
              exact dite_eq_left ℓ.isLt
            have hLeft :
                snocFinEquiv k α (aInit, aLast) ⟨(ℓ.castSucc).val + 1, hlt2⟩ =
                  (if hℓ : ℓ.val + 1 < k + 1 then aInit ⟨ℓ.val + 1, hℓ⟩ else aLast) := rfl
            rw [hRight, hLeft]
          rw [h0, hLast, hPrefix]
          ring
        simp only [hTerm, ← Finset.mul_sum]
        rw [chain_prod_sum (k + 1) (Nat.succ_pos k) (fun i => M i.castSucc) v₀ aLast]
      simp only [hInner]
      rw [list_ofFn_snoc (k + 1) M, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.prod_cons, ← Matrix.mulVec_mulVec]
      rfl

private def bulkSplitColsEquiv (D N : ℕ) :
    BulkBasis D N ≃ (Fin D → OutBasis N) × (Fin D → OutBasis N) where
  toFun b := (fun ℓ j => (b (ℓ, j)).1, fun ℓ j => (b (ℓ, j)).2)
  invFun ae loc := (ae.1 loc.1 loc.2, ae.2 loc.1 loc.2)
  left_inv b := by funext loc; simp
  right_inv := by rintro ⟨a, e⟩; rfl

/-- **Exact Bell-Basis Noisy-Circuit Expansion (`arXiv:2309.16475v2`, Claim 2.1)**:
On the full `(2 * D + 1) * N`-qubit physical PEPS register `PEPSBasis D N`,
`|Ψ_{W, v₀}⟩ = (1 / 2)^{D N} ∑_P w_δ(P) |Φ_P⟩_bulk ⊗ (W_{D-1} P̃_{D-1} ⋯ W_0 P̃_0 |v₀⟩)_out`. -/
theorem pepsUnnorm_eq_bell_sum {D N : ℕ} (hD : 0 < D) (δ : InjectivityMap D N)
    (C : PEPSCircuit D N) (v₀ : OutBasis N → ℂ) (b : BulkBasis D N) (c : OutBasis N) :
    pepsUnnorm hD δ C v₀ (b, c) =
      ((1 / 2 : ℂ) ^ (D * N)) *
        ∑ P : BulkLoc D N → Fin 4,
          (bulkWeight δ P : ℂ) * bulkBellVec P b * (C.noisyUnitary P *ᵥ v₀) c := by
  have hsq2 : ((Real.sqrt 2 : ℂ)) * ((Real.sqrt 2 : ℂ)) = 2 := by
    norm_cast; exact Real.mul_self_sqrt (by norm_num)
  have hinvPow : (((Real.sqrt 2 : ℂ)) ^ N)⁻¹ * (((Real.sqrt 2 : ℂ)) ^ N)⁻¹ =
      ((1 / 2 : ℂ) ^ N) := by
    rw [← mul_inv, ← mul_pow, hsq2, ← inv_pow, one_div]
  conv_lhs =>
    unfold pepsUnnorm liftBulk
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
  have hCollapseOut :
      (∑ b' : BulkBasis D N, ∑ c' : OutBasis N,
        bulkQOp δ b b' * (if c = c' then (1 : ℂ) else 0) * prePEPSVec hD C v₀ (b', c')) =
        ∑ b' : BulkBasis D N, bulkQOp δ b b' * prePEPSVec hD C v₀ (b', c) := by
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hc'; simp [hc'.symm]
    · intro habs; exact (habs (mem_univ c)).elim
  rw [hCollapseOut]
  simp only [bulkQOp_eq_bell_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hTeleport : ∀ P : BulkLoc D N → Fin 4,
      (∑ b' : BulkBasis D N,
        (bulkWeight δ P : ℂ) * bulkBellVec P b * bulkBellVec P b' * prePEPSVec hD C v₀ (b', c)) =
        ((1 / 2 : ℂ) ^ (D * N)) *
          ((bulkWeight δ P : ℂ) * bulkBellVec P b * (C.noisyUnitary P *ᵥ v₀) c) := by
    intro P
    have hPull :
        (∑ b' : BulkBasis D N,
          (bulkWeight δ P : ℂ) * bulkBellVec P b * bulkBellVec P b' * prePEPSVec hD C v₀ (b', c)) =
          ((bulkWeight δ P : ℂ) * bulkBellVec P b) *
            ∑ b' : BulkBasis D N, bulkBellVec P b' * prePEPSVec hD C v₀ (b', c) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b' _ => by ring
    rw [hPull]
    have hSumAE :
        (∑ b' : BulkBasis D N, bulkBellVec P b' * prePEPSVec hD C v₀ (b', c)) =
          ((1 / 2 : ℂ) ^ (D * N)) * (C.noisyUnitary P *ᵥ v₀) c := by
      have hEqv :=
        (Fintype.sum_equiv (bulkSplitColsEquiv D N).symm
          (fun ae : (Fin D → OutBasis N) × (Fin D → OutBasis N) =>
            let b' := (bulkSplitColsEquiv D N).symm ae
            bulkBellVec P b' * prePEPSVec hD C v₀ (b', c))
          (fun b' : BulkBasis D N => bulkBellVec P b' * prePEPSVec hD C v₀ (b', c))
          (fun _ => rfl)).symm
      rw [hEqv, Fintype.sum_prod_type]
      have hIntegrand : ∀ (a e : Fin D → OutBasis N),
          (let b' := (bulkSplitColsEquiv D N).symm (a, e)
           bulkBellVec P b' * prePEPSVec hD C v₀ (b', c)) =
            (((1 / 2 : ℂ) ^ (D * N)) * v₀ (a ⟨0, hD⟩)) *
              ∏ ℓ : Fin D,
                (C ℓ).unitary (if hℓ : ℓ.val + 1 < D then a ⟨ℓ.val + 1, hℓ⟩ else c) (e ℓ) *
                  layerPauliOp (fun j => P (ℓ, j)) (e ℓ) (a ℓ) := by
        intro a e
        dsimp only [bulkSplitColsEquiv, Equiv.coe_fn_symm_mk]
        have hBell :
            bulkBellVec P (fun loc => (a loc.1 loc.2, e loc.1 loc.2)) =
              ∏ ℓ : Fin D,
                (((Real.sqrt 2 : ℂ)) ^ N)⁻¹ *
                  layerPauliOp (fun j => P (ℓ, j)) (e ℓ) (a ℓ) := by
          unfold bulkBellVec
          rw [Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun ℓ _ => ?_
          unfold bellVec layerPauliOp
          simp only [Matrix.of_apply]
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            inv_pow]
        have hPre :
            prePEPSVec hD C v₀ ((fun loc => (a loc.1 loc.2, e loc.1 loc.2)), c) =
              v₀ (a ⟨0, hD⟩) *
                ∏ ℓ : Fin D,
                  (((Real.sqrt 2 : ℂ)) ^ N)⁻¹ *
                    (C ℓ).unitary (if hℓ : ℓ.val + 1 < D then a ⟨ℓ.val + 1, hℓ⟩ else c) (e ℓ) := by
          unfold prePEPSVec
          dsimp only
          rw [dite_eq_left hD]
        rw [hBell, hPre, ← mul_assoc, mul_comm _ (v₀ (a ⟨0, hD⟩)), mul_assoc,
          ← Finset.prod_mul_distrib]
        have hFactor :
            (∏ ℓ : Fin D,
              ((((Real.sqrt 2 : ℂ)) ^ N)⁻¹ * layerPauliOp (fun j => P (ℓ, j)) (e ℓ) (a ℓ)) *
                ((((Real.sqrt 2 : ℂ)) ^ N)⁻¹ *
                  (C ℓ).unitary (if hℓ : ℓ.val + 1 < D then a ⟨ℓ.val + 1, hℓ⟩ else c) (e ℓ))) =
              ((1 / 2 : ℂ) ^ (D * N)) *
                ∏ ℓ : Fin D,
                  (C ℓ).unitary (if hℓ : ℓ.val + 1 < D then a ⟨ℓ.val + 1, hℓ⟩ else c) (e ℓ) *
                    layerPauliOp (fun j => P (ℓ, j)) (e ℓ) (a ℓ) := by
          have hEach : ∀ ℓ : Fin D,
              ((((Real.sqrt 2 : ℂ)) ^ N)⁻¹ * layerPauliOp (fun j => P (ℓ, j)) (e ℓ) (a ℓ)) *
                ((((Real.sqrt 2 : ℂ)) ^ N)⁻¹ *
                  (C ℓ).unitary (if hℓ : ℓ.val + 1 < D then a ⟨ℓ.val + 1, hℓ⟩ else c) (e ℓ)) =
                ((1 / 2 : ℂ) ^ N) *
                  ((C ℓ).unitary (if hℓ : ℓ.val + 1 < D then a ⟨ℓ.val + 1, hℓ⟩ else c) (e ℓ) *
                    layerPauliOp (fun j => P (ℓ, j)) (e ℓ) (a ℓ)) := by
            intro ℓ
            calc
              ((((Real.sqrt 2 : ℂ)) ^ N)⁻¹ * layerPauliOp (fun j => P (ℓ, j)) (e ℓ) (a ℓ)) *
                  ((((Real.sqrt 2 : ℂ)) ^ N)⁻¹ *
                    (C ℓ).unitary (if hℓ : ℓ.val + 1 < D then a ⟨ℓ.val + 1, hℓ⟩ else c) (e ℓ))
                  = ((((Real.sqrt 2 : ℂ)) ^ N)⁻¹ * (((Real.sqrt 2 : ℂ)) ^ N)⁻¹) *
                      ((C ℓ).unitary (if hℓ : ℓ.val + 1 < D then a ⟨ℓ.val + 1, hℓ⟩ else c) (e ℓ) *
                        layerPauliOp (fun j => P (ℓ, j)) (e ℓ) (a ℓ)) := by ring
              _ = ((1 / 2 : ℂ) ^ N) *
                    ((C ℓ).unitary (if hℓ : ℓ.val + 1 < D then a ⟨ℓ.val + 1, hℓ⟩ else c) (e ℓ) *
                      layerPauliOp (fun j => P (ℓ, j)) (e ℓ) (a ℓ)) := by rw [hinvPow]
          simp only [hEach]
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← pow_mul, mul_comm N D]
        rw [hFactor]
        ring
      simp only [hIntegrand, ← Finset.mul_sum]
      have hSumE : ∀ a : Fin D → OutBasis N,
          (∑ e : Fin D → OutBasis N,
            ∏ ℓ : Fin D,
              (C ℓ).unitary (if hℓ : ℓ.val + 1 < D then a ⟨ℓ.val + 1, hℓ⟩ else c) (e ℓ) *
                layerPauliOp (fun j => P (ℓ, j)) (e ℓ) (a ℓ)) =
            ∏ ℓ : Fin D,
              ((C ℓ).unitary * layerPauliOp (fun j => P (ℓ, j)))
                (if hℓ : ℓ.val + 1 < D then a ⟨ℓ.val + 1, hℓ⟩ else c) (a ℓ) := by
        intro a
        exact (Fintype.prod_sum (fun (ℓ : Fin D) (eℓ : OutBasis N) =>
          (C ℓ).unitary (if hℓ : ℓ.val + 1 < D then a ⟨ℓ.val + 1, hℓ⟩ else c) eℓ *
            layerPauliOp (fun j => P (ℓ, j)) eℓ (a ℓ))).symm
      simp only [hSumE, mul_assoc]
      rw [← Finset.mul_sum]
      rw [chain_prod_sum D hD (fun ℓ => (C ℓ).unitary * layerPauliOp (fun j => P (ℓ, j))) v₀ c]
      rfl
    rw [hSumAE]
    ring
  simp only [hTeleport, ← Finset.mul_sum]

theorem energy_liftOut_eq_trace_mul_outputReducedState {D N : ℕ}
    (A : Op (OutBasis N)) (Ψ : PEPSBasis D N → ℂ) :
    Kitaev.energy (liftOut D A) Ψ = ((A * outputReducedState Ψ).trace).re := by
  unfold Kitaev.energy Kitaev.overlap dotProduct liftOut outputReducedState
  congr 1
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Pi.star_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    partialTraceLeft_apply, outerSelf, Matrix.of_apply]
  have hLHS :
      (∑ b : BulkBasis D N, ∑ c₁ : OutBasis N,
        star (Ψ (b, c₁)) *
          ∑ b' : BulkBasis D N, ∑ c₂ : OutBasis N,
            (if b = b' then (1 : ℂ) else 0) * A c₁ c₂ * Ψ (b', c₂)) =
        ∑ b : BulkBasis D N, ∑ c₁ : OutBasis N, ∑ c₂ : OutBasis N,
          A c₁ c₂ * (Ψ (b, c₂) * star (Ψ (b, c₁))) := by
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c₁ _ => ?_
    have collapse :
        (∑ b' : BulkBasis D N, ∑ c₂ : OutBasis N,
          (if b = b' then (1 : ℂ) else 0) * A c₁ c₂ * Ψ (b', c₂)) =
          ∑ c₂ : OutBasis N, A c₁ c₂ * Ψ (b, c₂) := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; simp [hb'.symm]
      · intro habs; exact (habs (mem_univ b)).elim
    rw [collapse, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₂ _ => by ring
  rw [hLHS, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c₂ _ => ?_
  rw [Finset.mul_sum]

theorem pepsUnnorm_outputReducedState {D N : ℕ} (hD : 0 < D) (δ : InjectivityMap D N)
    (C : PEPSCircuit D N) (v₀ : OutBasis N → ℂ) :
    outputReducedState (pepsUnnorm hD δ C v₀) =
      ((1 / 4 : ℂ) ^ (D * N)) •
        ∑ P : BulkLoc D N → Fin 4,
          (((bulkWeight δ P) ^ 2 : ℝ) : ℂ) • outerSelf (C.noisyUnitary P *ᵥ v₀) := by
  ext c₁ c₂
  simp only [outputReducedState, partialTraceLeft_apply, outerSelf, Matrix.of_apply,
    pepsUnnorm_eq_bell_sum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hStarHalf : star (((1 / 2 : ℂ) ^ (D * N))) = ((1 / 2 : ℂ) ^ (D * N)) := by
    rw [star_pow, one_div, star_inv₀, star_ofNat]
  have hHalfMul :
      ((1 / 2 : ℂ) ^ (D * N)) * ((1 / 2 : ℂ) ^ (D * N)) = ((1 / 4 : ℂ) ^ (D * N)) := by
    rw [← mul_pow]
    congr 1
    norm_num
  have hTerm : ∀ b : BulkBasis D N,
      (((1 / 2 : ℂ) ^ (D * N)) *
        ∑ P₁ : BulkLoc D N → Fin 4,
          (bulkWeight δ P₁ : ℂ) * bulkBellVec P₁ b * (C.noisyUnitary P₁ *ᵥ v₀) c₁) *
        star (((1 / 2 : ℂ) ^ (D * N)) *
          ∑ P₂ : BulkLoc D N → Fin 4,
            (bulkWeight δ P₂ : ℂ) * bulkBellVec P₂ b * (C.noisyUnitary P₂ *ᵥ v₀) c₂) =
        ((1 / 4 : ℂ) ^ (D * N)) *
          ∑ P₁ : BulkLoc D N → Fin 4, ∑ P₂ : BulkLoc D N → Fin 4,
            ((bulkWeight δ P₁ : ℂ) * (bulkWeight δ P₂ : ℂ) *
              (C.noisyUnitary P₁ *ᵥ v₀) c₁ * star ((C.noisyUnitary P₂ *ᵥ v₀) c₂)) *
              (star (bulkBellVec P₂ b) * bulkBellVec P₁ b) := by
    intro b
    rw [star_mul, hStarHalf]
    have hAssoc :
        (((1 / 2 : ℂ) ^ (D * N)) *
          ∑ P₁ : BulkLoc D N → Fin 4,
            (bulkWeight δ P₁ : ℂ) * bulkBellVec P₁ b * (C.noisyUnitary P₁ *ᵥ v₀) c₁) *
          (star (∑ P₂ : BulkLoc D N → Fin 4,
            (bulkWeight δ P₂ : ℂ) * bulkBellVec P₂ b * (C.noisyUnitary P₂ *ᵥ v₀) c₂) *
            ((1 / 2 : ℂ) ^ (D * N))) =
          (((1 / 2 : ℂ) ^ (D * N)) * ((1 / 2 : ℂ) ^ (D * N))) *
            ((∑ P₁ : BulkLoc D N → Fin 4,
              (bulkWeight δ P₁ : ℂ) * bulkBellVec P₁ b * (C.noisyUnitary P₁ *ᵥ v₀) c₁) *
              star (∑ P₂ : BulkLoc D N → Fin 4,
                (bulkWeight δ P₂ : ℂ) * bulkBellVec P₂ b * (C.noisyUnitary P₂ *ᵥ v₀) c₂)) := by
      ring
    rw [hAssoc, hHalfMul, star_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun P₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P₂ _ => ?_
    rw [star_mul', star_mul']
    have hsr : star (bulkWeight δ P₂ : ℂ) = (bulkWeight δ P₂ : ℂ) :=
      Complex.conj_ofReal _
    rw [hsr]
    ring
  simp only [hTerm, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P₁ _ => ?_
  rw [Finset.sum_comm]
  have hOrth :
      (∑ P₂ : BulkLoc D N → Fin 4,
        ∑ b : BulkBasis D N,
          ((bulkWeight δ P₁ : ℂ) * (bulkWeight δ P₂ : ℂ) *
            (C.noisyUnitary P₁ *ᵥ v₀) c₁ * star ((C.noisyUnitary P₂ *ᵥ v₀) c₂)) *
            (star (bulkBellVec P₂ b) * bulkBellVec P₁ b)) =
        (((bulkWeight δ P₁) ^ 2 : ℝ) : ℂ) *
          ((C.noisyUnitary P₁ *ᵥ v₀) c₁ * star ((C.noisyUnitary P₁ *ᵥ v₀) c₂)) := by
    have hFactor : ∀ P₂ : BulkLoc D N → Fin 4,
        (∑ b : BulkBasis D N,
          ((bulkWeight δ P₁ : ℂ) * (bulkWeight δ P₂ : ℂ) *
            (C.noisyUnitary P₁ *ᵥ v₀) c₁ * star ((C.noisyUnitary P₂ *ᵥ v₀) c₂)) *
            (star (bulkBellVec P₂ b) * bulkBellVec P₁ b)) =
          ((bulkWeight δ P₁ : ℂ) * (bulkWeight δ P₂ : ℂ) *
            (C.noisyUnitary P₁ *ᵥ v₀) c₁ * star ((C.noisyUnitary P₂ *ᵥ v₀) c₂)) *
            Kitaev.overlap (piBellVec P₂) (piBellVec P₁) := by
      intro P₂
      rw [← Finset.mul_sum]
      rfl
    simp only [hFactor, piBellVec_overlap]
    rw [Finset.sum_eq_single P₁]
    · simp [sq, mul_assoc]
    · intro P₂ _ hne; simp [hne]
    · intro habs; exact (habs (mem_univ P₁)).elim
  exact hOrth

theorem pepsUnnorm_vectorNormSq {D N : ℕ} (hD : 0 < D) (δ : InjectivityMap D N)
    (C : PEPSCircuit D N) (v₀ : OutBasis N → ℂ) :
    Kitaev.vectorNormSq (pepsUnnorm hD δ C v₀) =
      ((1 / 4 : ℝ) ^ (D * N)) * bulkNormFactor δ * Kitaev.vectorNormSq v₀ := by
  have hEnergy :
      Kitaev.vectorNormSq (pepsUnnorm hD δ C v₀) =
        Kitaev.energy (liftOut D (1 : Op (OutBasis N))) (pepsUnnorm hD δ C v₀) := by
    unfold liftOut
    rw [Matrix.one_kronecker_one]
    simp [Kitaev.energy, Kitaev.overlap_self]
  rw [hEnergy, energy_liftOut_eq_trace_mul_outputReducedState, one_mul,
    pepsUnnorm_outputReducedState]
  have hCast : (((1 / 4 : ℝ) ^ (D * N) : ℝ) : ℂ) = ((1 / 4 : ℂ) ^ (D * N)) := by
    push_cast; rfl
  rw [← hCast, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Matrix.trace_sum, Complex.re_sum]
  have hEach : ∀ P : BulkLoc D N → Fin 4,
      ((((bulkWeight δ P) ^ 2 : ℝ) : ℂ) • outerSelf (C.noisyUnitary P *ᵥ v₀)).trace.re =
        (bulkWeight δ P) ^ 2 * Kitaev.vectorNormSq v₀ := by
    intro P
    rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hTr : (outerSelf (C.noisyUnitary P *ᵥ v₀)).trace.re =
        Kitaev.vectorNormSq (C.noisyUnitary P *ᵥ v₀) := by
      unfold Matrix.trace outerSelf Kitaev.vectorNormSq
      simp only [Matrix.diag_apply, Matrix.of_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [mul_comm]
      have hsq := TruthMines.Core.complex_star_mul_eq_norm_sq ((C.noisyUnitary P *ᵥ v₀) c)
      have hre := congrArg Complex.re hsq
      rw [Complex.ofReal_re] at hre
      exact hre
    rw [hTr, Kitaev.vectorNormSq_unitary (C.noisyUnitary_mem_unitaryGroup P) v₀]
  simp only [hEach, ← Finset.sum_mul, sum_bulkWeight_sq]
  ring

theorem normalizeVec_vectorNormSq {α : Type*} [Fintype α] {v : α → ℂ}
    (hv : 0 < Kitaev.vectorNormSq v) :
    Kitaev.vectorNormSq (normalizeVec v) = 1 := by
  unfold normalizeVec
  rw [Kitaev.vectorNormSq_smul_real, inv_pow, Real.sq_sqrt (le_of_lt hv),
    inv_mul_cancel₀ (ne_of_gt hv)]

theorem pepsState_vectorNormSq {D N : ℕ} (hD : 0 < D) (δ : InjectivityMap D N)
    (C : PEPSCircuit D N) {v₀ : OutBasis N → ℂ} (hv₀ : Kitaev.vectorNormSq v₀ = 1) :
    Kitaev.vectorNormSq (pepsState hD δ C v₀) = 1 := by
  unfold pepsState
  refine normalizeVec_vectorNormSq ?_
  rw [pepsUnnorm_vectorNormSq, hv₀, mul_one]
  exact mul_pos (pow_pos (by norm_num) _) (bulkNormFactor_pos δ)

/-- **Output Reduced Density Matrix of the Normalized Injective PEPS (`arXiv:2309.16475v2`, Eq. 9)**:
Tracing out the `2 * D * N` bulk qubits of `pepsState hD δ C v₀` (`‖v₀‖ = 1`) yields the exact
convex mixture of depolarized circuit executions `∑_P bulkNoiseProb δ P • |W_P v₀⟩⟨W_P v₀|`. -/
theorem pepsState_outputReducedState {D N : ℕ} (hD : 0 < D) (δ : InjectivityMap D N)
    (C : PEPSCircuit D N) {v₀ : OutBasis N → ℂ} (hv₀ : Kitaev.vectorNormSq v₀ = 1) :
    outputReducedState (pepsState hD δ C v₀) =
      ∑ P : BulkLoc D N → Fin 4,
        (bulkNoiseProb δ P : ℂ) • outerSelf (C.noisyUnitary P *ᵥ v₀) := by
  unfold pepsState normalizeVec
  set r : ℝ := (Real.sqrt (Kitaev.vectorNormSq (pepsUnnorm hD δ C v₀)))⁻¹
  have hSmul :
      outputReducedState (r • pepsUnnorm hD δ C v₀) =
        ((r ^ 2 : ℝ) : ℂ) • outputReducedState (pepsUnnorm hD δ C v₀) := by
    ext c₁ c₂
    simp only [outputReducedState, partialTraceLeft_apply, outerSelf, Matrix.of_apply,
      Pi.smul_apply, Matrix.smul_apply, Complex.real_smul, star_mul', smul_eq_mul, sq]
    have hsr : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
    rw [hsr, Complex.ofReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  have hPos : 0 < Kitaev.vectorNormSq (pepsUnnorm hD δ C v₀) := by
    rw [pepsUnnorm_vectorNormSq, hv₀, mul_one]
    exact mul_pos (pow_pos (by norm_num) _) (bulkNormFactor_pos δ)
  have hr2 : r ^ 2 = (((1 / 4 : ℝ) ^ (D * N)) * bulkNormFactor δ)⁻¹ := by
    dsimp [r]
    rw [inv_pow, Real.sq_sqrt (le_of_lt hPos), pepsUnnorm_vectorNormSq, hv₀, mul_one]
  rw [hSmul, pepsUnnorm_outputReducedState, smul_smul]
  have hCancel :
      ((r ^ 2 : ℝ) : ℂ) * ((1 / 4 : ℂ) ^ (D * N)) = (((bulkNormFactor δ)⁻¹ : ℝ) : ℂ) := by
    have h4 : ((1 / 4 : ℂ) ^ (D * N)) = (((1 / 4 : ℝ) ^ (D * N) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [h4, ← Complex.ofReal_mul, hr2]
    congr 1
    have h4ne : ((1 / 4 : ℝ) ^ (D * N)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hBne : bulkNormFactor δ ≠ 0 := ne_of_gt (bulkNormFactor_pos δ)
    field_simp [h4ne, hBne]
  rw [hCancel, Finset.smul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [smul_smul, ← Complex.ofReal_mul]
  congr 1
  unfold bulkNoiseProb
  rw [div_eq_inv_mul]

/-! ## Frustration-free zero-energy ground-state proof (`Definition 2.2`, `Claim 2.1`) -/

private theorem inflate_mulVec_apply {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (E : α ≃ β × γ) (M : Op β) (φ : α → ℂ) (a : α) :
    (Kitaev.inflate E M *ᵥ φ) a = ∑ x : β, M (E a).1 x * φ (E.symm (x, (E a).2)) := by
  simp only [Matrix.mulVec, dotProduct, Kitaev.inflate_apply]
  have hEqv :=
    (Fintype.sum_equiv E.symm
      (fun xy : β × γ =>
        (if (E a).2 = (E (E.symm xy)).2 then M (E a).1 (E (E.symm xy)).1 else 0) * φ (E.symm xy))
      (fun a' : α => (if (E a).2 = (E a').2 then M (E a).1 (E a').1 else 0) * φ a')
      (fun _ => rfl)).symm
  rw [hEqv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single (E a).2]
  · simp
  · intro y _ hy; simp [hy.symm]
  · intro habs; exact (habs (mem_univ _)).elim

theorem reindex_mul_reindex {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (A B : Op α) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm
    (fun z : β => A (e.symm x) (e.symm z) * B (e.symm z) (e.symm y))
    (fun z : α => A (e.symm x) z * B z (e.symm y)) (fun _ => rfl)

private theorem inflate_conj_mulVec_eq_zero {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (E : α ≃ β × γ) (Λ P Q : Op β) (R : Op γ) (c : ℂ) (φ : α → ℂ)
    (hΛQ : Λ * Q = c • 1)
    (hBare : Kitaev.inflate E P *ᵥ φ = 0) :
    Kitaev.inflate E (Λ * P * Λ) *ᵥ (Matrix.reindex E.symm E.symm (Q ⊗ₖ R) *ᵥ φ) = 0 := by
  have hMul :
      Kitaev.inflate E (Λ * P * Λ) * Matrix.reindex E.symm E.symm (Q ⊗ₖ R) =
        Matrix.reindex E.symm E.symm ((c • Λ) ⊗ₖ R) * Kitaev.inflate E P := by
    unfold Kitaev.inflate
    rw [reindex_mul_reindex, reindex_mul_reindex,
      TruthMines.Core.kronecker_mul_kronecker, TruthMines.Core.kronecker_mul_kronecker,
      one_mul, mul_one]
    congr 2
    rw [mul_assoc (Λ * P) Λ Q, hΛQ, Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc]
  rw [Matrix.mulVec_mulVec, hMul, ← Matrix.mulVec_mulVec, hBare, Matrix.mulVec_zero]

private def qOnWires {N : ℕ} (d : Fin N → ℝ) (S : Finset (Fin N)) : Op (EPROn S) :=
  Matrix.of fun x y => ∏ j : {j // j ∈ S}, perturbQ (d j.val) (x j) (y j)

private def complQOp {D N : ℕ} (L : Finset (BulkLoc D N)) (δ : InjectivityMap D N) :
    Op ({loc // loc ∉ L} → EPRSite) :=
  Matrix.of fun x y => ∏ loc : {loc // loc ∉ L}, perturbQ (δ.val loc.val.1 loc.val.2) (x loc) (y loc)

private theorem lambdaOnWires_mul_qOnWires {N : ℕ} (d : Fin N → ℝ) (S : Finset (Fin N)) :
    lambdaOnWires d S * qOnWires d S =
      (∏ j : {j // j ∈ S}, (d j.val : ℂ)) • (1 : Op (EPROn S)) := by
  ext x y
  simp only [Matrix.mul_apply, lambdaOnWires, qOnWires, Matrix.of_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  have hSwap :
      (∑ z : EPROn S,
        (∏ j : {j // j ∈ S}, perturbLambda (d j.val) (x j) (z j)) *
          ∏ j : {j // j ∈ S}, perturbQ (d j.val) (z j) (y j)) =
        ∏ j : {j // j ∈ S},
          ∑ ab : EPRSite, perturbLambda (d j.val) (x j) ab * perturbQ (d j.val) ab (y j) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun z _ => by rw [← Finset.prod_mul_distrib]
  rw [hSwap]
  have hSite : ∀ j : {j // j ∈ S},
      (∑ ab : EPRSite, perturbLambda (d j.val) (x j) ab * perturbQ (d j.val) ab (y j)) =
        (d j.val : ℂ) * (if x j = y j then 1 else 0) := by
    intro j
    have h := congrFun (congrFun (perturbLambda_mul_perturbQ (d j.val)) (x j)) (y j)
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  simp only [hSite, Finset.prod_mul_distrib]
  congr 1
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [ite_eq_right hxy]
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hxy
    exact Finset.prod_eq_zero (mem_univ j₀) (by simp [hj₀])

private theorem prod_sub_mul_compl {α : Type*} [Fintype α] [DecidableEq α]
    (L : Finset α) (f : α → ℂ) :
    (∏ a : {a // a ∈ L}, f a.val) * (∏ a : {a // a ∉ L}, f a.val) = ∏ a : α, f a := by
  have h1 : (∏ a : {a // a ∈ L}, f a.val) = ∏ a ∈ L, f a := Finset.prod_coe_sort L f
  have h2 : (∏ a : {a // a ∉ L}, f a.val) = ∏ a ∈ Lᶜ, f a := by
    rw [← Finset.prod_coe_sort Lᶜ f]
    exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun a => Finset.mem_compl.symm)
      (fun a => f a.val) (fun a => f a.val) fun _ => rfl
  rw [h1, h2, mul_comm, Finset.compl_eq_univ_sdiff]
  exact Finset.prod_sdiff (Finset.subset_univ L)

private theorem bulkQOp_splitSingleLayer {D N : ℕ} (ℓ : Fin D) (S : Finset (Fin N))
    (δ : InjectivityMap D N) :
    bulkQOp δ =
      Matrix.reindex (splitBulkSingleLayer ℓ S).symm (splitBulkSingleLayer ℓ S).symm
        (qOnWires (δ.val ℓ) S ⊗ₖ complQOp (layerLocs ℓ S) δ) := by
  ext x y
  simp only [bulkQOp, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, Matrix.kroneckerMap_apply, qOnWires, complQOp]
  let f : BulkLoc D N → ℂ := fun loc => perturbQ (δ.val loc.1 loc.2) (x loc) (y loc)
  have hSub :
      (∏ j : {j // j ∈ S},
        perturbQ (δ.val ℓ j.val) ((splitBulkSingleLayer ℓ S x).1 j)
          ((splitBulkSingleLayer ℓ S y).1 j)) =
        ∏ loc : {loc // loc ∈ layerLocs ℓ S}, f loc.val := by
    rw [Finset.prod_coe_sort (layerLocs ℓ S) f]
    unfold layerLocs
    rw [Finset.prod_map]
    exact Finset.prod_coe_sort S (fun j => f (ℓ, j))
  have hCompl :
      (∏ loc : {loc // loc ∉ layerLocs ℓ S},
        perturbQ (δ.val loc.val.1 loc.val.2) ((splitBulkSingleLayer ℓ S x).2 loc)
          ((splitBulkSingleLayer ℓ S y).2 loc)) =
        ∏ loc : {loc // loc ∉ layerLocs ℓ S}, f loc.val := rfl
  rw [hSub, hCompl]
  exact (prod_sub_mul_compl (layerLocs ℓ S) f).symm

private theorem bulkQOp_splitTwoLayers {D N : ℕ} {ℓ₁ ℓ₂ : Fin D} (hne : ℓ₁ ≠ ℓ₂)
    (S : Finset (Fin N)) (δ : InjectivityMap D N) :
    bulkQOp δ =
      Matrix.reindex (splitBulkTwoLayers hne S).symm (splitBulkTwoLayers hne S).symm
        ((qOnWires (δ.val ℓ₁) S ⊗ₖ qOnWires (δ.val ℓ₂) S) ⊗ₖ
          complQOp (twoLayerLocs ℓ₁ ℓ₂ S) δ) := by
  ext x y
  simp only [bulkQOp, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, Matrix.kroneckerMap_apply, qOnWires, complQOp]
  let f : BulkLoc D N → ℂ := fun loc => perturbQ (δ.val loc.1 loc.2) (x loc) (y loc)
  have hSub :
      (∏ j : {j // j ∈ S},
        perturbQ (δ.val ℓ₁ j.val) ((splitBulkTwoLayers hne S x).1.1 j)
          ((splitBulkTwoLayers hne S y).1.1 j)) *
        (∏ j : {j // j ∈ S},
          perturbQ (δ.val ℓ₂ j.val) ((splitBulkTwoLayers hne S x).1.2 j)
            ((splitBulkTwoLayers hne S y).1.2 j)) =
        ∏ loc : {loc // loc ∈ twoLayerLocs ℓ₁ ℓ₂ S}, f loc.val := by
    have hDisj : Disjoint (layerLocs ℓ₁ S) (layerLocs ℓ₂ S) := by
      rw [Finset.disjoint_left]
      intro loc h1 h2
      rcases mem_map.mp h1 with ⟨j1, _, he1⟩
      rcases mem_map.mp h2 with ⟨j2, _, he2⟩
      exact hne ((congrArg Prod.fst he1).trans (congrArg Prod.fst he2).symm)
    rw [Finset.prod_coe_sort (twoLayerLocs ℓ₁ ℓ₂ S) f]
    unfold twoLayerLocs
    rw [Finset.prod_union hDisj]
    congr 1
    · unfold layerLocs; rw [Finset.prod_map]; exact Finset.prod_coe_sort S (fun j => f (ℓ₁, j))
    · unfold layerLocs; rw [Finset.prod_map]; exact Finset.prod_coe_sort S (fun j => f (ℓ₂, j))
  have hCompl :
      (∏ loc : {loc // loc ∉ twoLayerLocs ℓ₁ ℓ₂ S},
        perturbQ (δ.val loc.val.1 loc.val.2) ((splitBulkTwoLayers hne S x).2 loc)
          ((splitBulkTwoLayers hne S y).2 loc)) =
        ∏ loc : {loc // loc ∉ twoLayerLocs ℓ₁ ℓ₂ S}, f loc.val := rfl
  rw [hSub, hCompl]
  exact (prod_sub_mul_compl (twoLayerLocs ℓ₁ ℓ₂ S) f).symm

private theorem liftBulk_bulkQOp_splitLastLayer {D N : ℕ} (hD : 0 < D)
    (S : Finset (Fin N)) (δ : InjectivityMap D N) :
    let ℓL : Fin D := ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩
    liftBulk (bulkQOp δ) =
      Matrix.reindex (splitPEPSLastLayer hD S).symm (splitPEPSLastLayer hD S).symm
        ((qOnWires (δ.val ℓL) S ⊗ₖ (1 : Op (On S))) ⊗ₖ
          (complQOp (layerLocs ℓL S) δ ⊗ₖ (1 : Op (Off S)))) := by
  intro ℓL
  ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
  have hB := congrFun (congrFun (bulkQOp_splitSingleLayer ℓL S δ) b₁) b₂
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Matrix.kroneckerMap_apply] at hB
  simp only [liftBulk, Matrix.kroneckerMap_apply, hB, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm, splitPEPSLastLayer, Equiv.trans_apply,
    Equiv.prodCongr_apply, Equiv.prodProdProdComm_apply, Matrix.one_apply]
  by_cases hc : c₁ = c₂
  · subst hc; simp; rfl
  · have hsp : Kitaev.splitSites S c₁ ≠ Kitaev.splitSites S c₂ :=
      fun h => hc ((Kitaev.splitSites S).injective h)
    by_cases h1 : (Kitaev.splitSites S c₁).1 = (Kitaev.splitSites S c₂).1
    · have h2 : (Kitaev.splitSites S c₁).2 ≠ (Kitaev.splitSites S c₂).2 :=
        fun h2 => hsp (Prod.ext h1 h2)
      simp [hc, h1, h2]
    · simp [hc, h1]

private theorem liftBulk_mulVec_apply {D N : ℕ}
    (A : Op (BulkBasis D N)) (Ψ : PEPSBasis D N → ℂ) (b : BulkBasis D N) (c : OutBasis N) :
    (liftBulk A *ᵥ Ψ) (b, c) = (A *ᵥ fun b' => Ψ (b', c)) b := by
  simp only [liftBulk, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Finset.sum_eq_single c]
  · simp
  · intro c' _ hc'; simp [hc'.symm]
  · intro habs; exact (habs (mem_univ c)).elim

theorem disjoint_lift_eq_reindex_one_kronecker {N : ℕ}
    {T S : Finset (Fin N)} (hDisj : Disjoint T S) (U : Op (On T)) :
    ∃ R : Op (Off S),
      Kitaev.lift T U =
        Matrix.reindex (Kitaev.splitSites S).symm (Kitaev.splitSites S).symm
          ((1 : Op (On S)) ⊗ₖ R) := by
  let eS := Kitaev.splitSites S
  let z0 : On S := fun _ => 0
  refine ⟨Matrix.of fun yOff xOff =>
    Kitaev.lift T U (eS.symm (z0, yOff)) (eS.symm (z0, xOff)), ?_⟩
  ext y x
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
  have hy : y = eS.symm ((eS y).1, (eS y).2) := by simp [eS]
  have hx : x = eS.symm ((eS x).1, (eS x).2) := by simp [eS]
  by_cases hOn : (eS y).1 = (eS x).1
  · rw [ite_eq_left hOn, one_mul]
    conv_lhs => rw [hy, hx, hOn]
    simp only [Kitaev.lift, Kitaev.inflate_apply]
    have hSub : ∀ (wOn : On S) (wOff : Off S) (k : {k // k ∈ T}),
        (Kitaev.splitSites T (eS.symm (wOn, wOff))).1 k =
          wOff ⟨k.val, Finset.disjoint_left.mp hDisj k.property⟩ := by
      intro wOn wOff k
      have hkS : k.val ∉ S := Finset.disjoint_left.mp hDisj k.property
      simp [Kitaev.splitSites, eS, Equiv.piEquivPiSubtypeProd, hkS]
    have hEqOn1 :
        (Kitaev.splitSites T (eS.symm ((eS x).1, (eS y).2))).1 =
          (Kitaev.splitSites T (eS.symm (z0, (eS y).2))).1 := by
      funext k; rw [hSub, hSub]
    have hEqOn2 :
        (Kitaev.splitSites T (eS.symm ((eS x).1, (eS x).2))).1 =
          (Kitaev.splitSites T (eS.symm (z0, (eS x).2))).1 := by
      funext k; rw [hSub, hSub]
    have hCond :
        ((Kitaev.splitSites T (eS.symm ((eS x).1, (eS y).2))).2 =
          (Kitaev.splitSites T (eS.symm ((eS x).1, (eS x).2))).2) ↔
          ((Kitaev.splitSites T (eS.symm (z0, (eS y).2))).2 =
            (Kitaev.splitSites T (eS.symm (z0, (eS x).2))).2) := by
      simp only [funext_iff, Kitaev.splitSites, eS, Equiv.piEquivPiSubtypeProd]
      constructor <;> intro h k <;> specialize h k <;> dsimp at h ⊢
      · by_cases hkS : k.val ∈ S
        · simp [hkS]
        · simpa [hkS] using h
      · by_cases hkS : k.val ∈ S
        · simp [hkS]
        · simpa [hkS] using h
    rw [hEqOn1, hEqOn2]
    by_cases hc :
        (Kitaev.splitSites T (eS.symm (z0, (eS y).2))).2 =
          (Kitaev.splitSites T (eS.symm (z0, (eS x).2))).2
    · rw [ite_eq_left (hCond.mpr hc), ite_eq_left hc]
    · rw [ite_eq_right (fun h => hc (hCond.mp h)), ite_eq_right hc]
  · rw [ite_eq_right hOn, zero_mul]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hOn
    have hjT : j.val ∉ T := fun hT => Finset.disjoint_left.mp hDisj hT j.property
    have hneOff : (Kitaev.splitSites T y).2 ⟨j.val, hjT⟩ ≠
        (Kitaev.splitSites T x).2 ⟨j.val, hjT⟩ := hj
    have hne2 : (Kitaev.splitSites T y).2 ≠ (Kitaev.splitSites T x).2 :=
      fun h => hneOff (congrFun h ⟨j.val, hjT⟩)
    simp [Kitaev.lift, Kitaev.inflate_apply, hne2]

private theorem list_prod_reindex_one_kronecker {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (e : α ≃ β × γ) :
    ∀ (xs : List (Op α)),
      (∀ A ∈ xs, ∃ R : Op γ, A = Matrix.reindex e.symm e.symm ((1 : Op β) ⊗ₖ R)) →
        ∃ R : Op γ, xs.prod = Matrix.reindex e.symm e.symm ((1 : Op β) ⊗ₖ R)
  | [], _ => ⟨1, by simp [Matrix.reindex_apply, Matrix.submatrix_one_equiv]⟩
  | A :: as, h => by
      obtain ⟨R₁, hR₁⟩ := h A List.mem_cons_self
      obtain ⟨R₂, hR₂⟩ := list_prod_reindex_one_kronecker e as
        (fun B hB => h B (List.mem_cons_of_mem A hB))
      refine ⟨R₁ * R₂, ?_⟩
      rw [List.prod_cons, hR₁, hR₂, reindex_mul_reindex,
        TruthMines.Core.kronecker_mul_kronecker, one_mul]

private theorem CircuitLayer.unitary_isolate_gate {N : ℕ} (L : CircuitLayer N)
    (i : Fin L.numGates) :
    let g := L.gates i
    ∃ R : Op (Off g.wires),
      L.unitary =
        Matrix.reindex (Kitaev.splitSites g.wires).symm (Kitaev.splitSites g.wires).symm
          (g.matrix.val ⊗ₖ R) := by
  intro g
  let eS := Kitaev.splitSites g.wires
  have hOfFn :
      List.ofFn (fun i' => (L.gates i').onWires) =
        (List.finRange L.numGates).map (fun i' => (L.gates i').onWires) := by
    refine List.ext_getElem (by simp) fun k h1 h2 => by simp
  have hNodup : (List.finRange L.numGates).Nodup := List.nodup_finRange _
  obtain ⟨xsL, xsR, hSplit⟩ := List.append_of_mem (List.mem_finRange i)
  have hNodupSplit : (xsL ++ i :: xsR).Nodup := hSplit ▸ hNodup
  have hNotL : i ∉ xsL := fun hL => by
    rw [List.nodup_append] at hNodupSplit
    exact hNodupSplit.2.2 i hL i List.mem_cons_self rfl
  have hNotR : i ∉ xsR := by
    rw [List.nodup_append] at hNodupSplit
    exact (List.nodup_cons.mp hNodupSplit.2.1).1
  obtain ⟨RL, hRL⟩ :=
    list_prod_reindex_one_kronecker eS (xsL.map fun i' => (L.gates i').onWires) (by
      intro A hA
      rw [List.mem_map] at hA
      rcases hA with ⟨i', hi', rfl⟩
      have hne : i' ≠ i := fun hEq => hNotL (hEq ▸ hi')
      exact disjoint_lift_eq_reindex_one_kronecker (L.pairwise_disjoint hne) _)
  obtain ⟨RR, hRR⟩ :=
    list_prod_reindex_one_kronecker eS (xsR.map fun i' => (L.gates i').onWires) (by
      intro A hA
      rw [List.mem_map] at hA
      rcases hA with ⟨i', hi', rfl⟩
      have hne : i' ≠ i := fun hEq => hNotR (hEq ▸ hi')
      exact disjoint_lift_eq_reindex_one_kronecker (L.pairwise_disjoint hne) _)
  refine ⟨RL * RR, ?_⟩
  unfold CircuitLayer.unitary
  rw [hOfFn, hSplit, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
    hRL, hRR]
  change Matrix.reindex eS.symm eS.symm ((1 : Op (On g.wires)) ⊗ₖ RL) *
      (Matrix.reindex eS.symm eS.symm (g.matrix.val ⊗ₖ (1 : Op (Off g.wires))) *
        Matrix.reindex eS.symm eS.symm ((1 : Op (On g.wires)) ⊗ₖ RR)) = _
  rw [reindex_mul_reindex, reindex_mul_reindex,
    TruthMines.Core.kronecker_mul_kronecker, TruthMines.Core.kronecker_mul_kronecker,
    mul_one, one_mul, one_mul]

private theorem one_sub_choiGateProj_mulVec_choiGateVec {N : ℕ} (g : LayerGate N) :
    (1 - choiGateProj g) *ᵥ choiGateVec g = 0 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, choiGateProj, outerSelf_mulVec,
    Kitaev.overlap_self, choiGateVec_normSq, Complex.ofReal_one, one_smul, sub_self]

private theorem pow_inv_split (z : ℂ) {n a b : ℕ} (h : n = a + b) :
    (z ^ n)⁻¹ = (z ^ a)⁻¹ * (z ^ b)⁻¹ := by
  subst h
  rw [pow_add, mul_inv]

private theorem isolate_layer_choiFactor {N : ℕ} {L : CircuitLayer N} {i : Fin L.numGates}
    {R : Op (Off (L.gates i).wires)}
    (hIso : L.unitary =
      Matrix.reindex (Kitaev.splitSites (L.gates i).wires).symm
        (Kitaev.splitSites (L.gates i).wires).symm ((L.gates i).matrix.val ⊗ₖ R))
    (x y : OutBasis N) :
    let g := L.gates i
    let eS := Kitaev.splitSites g.wires
    (((Real.sqrt 2 : ℂ)) ^ N)⁻¹ * L.unitary y x =
      choiGateVec g ((eS x).1, (eS y).1) *
        ((((Real.sqrt 2 : ℂ)) ^ Fintype.card {j // j ∉ g.wires})⁻¹ * R (eS y).2 (eS x).2) := by
  intro g eS
  have hCard : N = g.wires.card + Fintype.card {j // j ∉ g.wires} := by
    have hc := Fintype.card_subtype_compl (fun j : Fin N => j ∈ g.wires)
    have hOn : Fintype.card {j : Fin N // j ∈ g.wires} = g.wires.card := Fintype.card_coe _
    have hN : Fintype.card (Fin N) = N := Fintype.card_fin N
    have hle : g.wires.card ≤ N := (Finset.card_le_univ g.wires).trans_eq hN
    omega
  rw [hIso, pow_inv_split _ hCard]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Matrix.kroneckerMap_apply, choiGateVec]
  ring

theorem inputParentTerm_mulVec_pepsUnnorm {D N : ℕ} (hD : 0 < D)
    (δ : InjectivityMap D N) (C : PEPSCircuit D N) (chk : LocalInputCheck N)
    {v₀ : OutBasis N → ℂ} (hchk : chk.onInput *ᵥ v₀ = 0) :
    inputParentTerm hD δ chk *ᵥ pepsUnnorm hD δ C v₀ = 0 := by
  let ℓ₀ : Fin D := ⟨0, hD⟩
  let S := chk.wires
  let E := splitBulkSingleLayer ℓ₀ S
  let EC := eprOnSplitCols S
  let gCol1 : Op (EPROn S) := Kitaev.inflate EC chk.op
  funext ⟨b, c⟩
  unfold inputParentTerm pepsUnnorm
  change (liftBulk (Kitaev.inflate E (lambdaOnWires (δ.val ℓ₀) S * gCol1 *
      lambdaOnWires (δ.val ℓ₀) S)) *ᵥ (liftBulk (bulkQOp δ) *ᵥ prePEPSVec hD C v₀)) (b, c) = 0
  rw [liftBulk_mulVec_apply]
  have hInner : (fun b' => (liftBulk (bulkQOp δ) *ᵥ prePEPSVec hD C v₀) (b', c)) =
      bulkQOp δ *ᵥ fun b' => prePEPSVec hD C v₀ (b', c) := by
    funext b'; exact liftBulk_mulVec_apply _ _ b' c
  rw [hInner, bulkQOp_splitSingleLayer ℓ₀ S δ]
  refine congrFun (inflate_conj_mulVec_eq_zero E (lambdaOnWires (δ.val ℓ₀) S) gCol1
    (qOnWires (δ.val ℓ₀) S) (complQOp (layerLocs ℓ₀ S) δ)
    (∏ j : {j // j ∈ S}, (δ.val ℓ₀ j.val : ℂ))
    (fun b' => prePEPSVec hD C v₀ (b', c))
    (lambdaOnWires_mul_qOnWires (δ.val ℓ₀) S) ?_) b
  funext b₀
  simp only [Pi.zero_apply]
  rw [inflate_mulVec_apply E gCol1]
  dsimp only [gCol1]
  have hStep :
      (∑ x : EPROn S,
        Kitaev.inflate EC chk.op (E b₀).1 x *
          prePEPSVec hD C v₀ (E.symm (x, (E b₀).2), c)) =
        ∑ u : On S,
          chk.op (EC (E b₀).1).1 u *
            prePEPSVec hD C v₀ (E.symm (EC.symm (u, (EC (E b₀).1).2), (E b₀).2), c) := by
    exact inflate_mulVec_apply EC chk.op
      (fun x => prePEPSVec hD C v₀ (E.symm (x, (E b₀).2), c)) (E b₀).1
  rw [hStep]
  let col1b₀ : OutBasis N := fun j => (b₀ (ℓ₀, j)).1
  let eS := Kitaev.splitSites S
  let tail : ℂ :=
    ∏ ℓ : Fin D,
      (((Real.sqrt 2 : ℂ)) ^ N)⁻¹ *
        (C ℓ).unitary
          (if hℓ : ℓ.val + 1 < D then fun j => (b₀ (⟨ℓ.val + 1, hℓ⟩, j)).1 else c)
          (fun j => (b₀ (ℓ, j)).2)
  have hEval : ∀ u : On S,
      prePEPSVec hD C v₀ (E.symm (EC.symm (u, (EC (E b₀).1).2), (E b₀).2), c) =
        v₀ (eS.symm (u, (eS col1b₀).2)) * tail := by
    intro u
    let bu := E.symm (EC.symm (u, (EC (E b₀).1).2), (E b₀).2)
    have hbu : ∀ (m : Fin D) (j : Fin N),
        bu (m, j) =
          if hm : m = ℓ₀ then
            if hj : j ∈ S then (u ⟨j, hj⟩, (b₀ (ℓ₀, j)).2) else b₀ (ℓ₀, j)
          else b₀ (m, j) := by
      intro m j
      dsimp [bu, E, splitBulkSingleLayer, Equiv.piEquivPiSubtypeProd, bulkLayerSubEquiv,
        EC, eprOnSplitCols, Equiv.arrowProdEquivProdArrow]
      by_cases hm : m = ℓ₀
      · subst hm
        by_cases hj : j ∈ S
        · have hmem : (ℓ₀, j) ∈ layerLocs ℓ₀ S := mem_map.mpr ⟨j, hj, rfl⟩
          simp [hmem, hj]
        · have hnot : (ℓ₀, j) ∉ layerLocs ℓ₀ S := by
            intro hmem
            rcases mem_map.mp hmem with ⟨j', hj', hEq⟩
            exact hj ((Prod.mk.inj hEq).2 ▸ hj')
          simp [hnot, hj]
      · have hnot : (m, j) ∉ layerLocs ℓ₀ S := by
          intro hmem
          rcases mem_map.mp hmem with ⟨j', _, hEq⟩
          exact hm (Prod.mk.inj hEq).1.symm
        simp [hnot, hm]
    unfold prePEPSVec
    dsimp only
    rw [dite_eq_left hD]
    congr 1
    · congr 1
      funext j
      change (bu (ℓ₀, j)).1 = (eS.symm (u, (eS col1b₀).2)) j
      rw [hbu ℓ₀ j, dite_eq_left rfl]
      dsimp [eS, Kitaev.splitSites, Equiv.piEquivPiSubtypeProd, col1b₀]
      by_cases hj : j ∈ S <;> simp [hj]
    · refine Finset.prod_congr rfl fun ℓ _ => ?_
      congr 1
      have hEven : (fun j => (bu (ℓ, j)).2) = (fun j => (b₀ (ℓ, j)).2) := by
        funext j
        rw [hbu ℓ j]
        by_cases h1 : ℓ = ℓ₀
        · subst ℓ
          rw [dite_eq_left rfl]
          by_cases h2 : j ∈ S <;> simp [h2]
        · rw [dite_eq_right h1]
      rw [hEven]
      by_cases hℓ : ℓ.val + 1 < D
      · simp only [dite_eq_left hℓ]
        have hOdd : (fun j => (bu (⟨ℓ.val + 1, hℓ⟩, j)).1) =
            (fun j => (b₀ (⟨ℓ.val + 1, hℓ⟩, j)).1) := by
          funext j
          have hne : (⟨ℓ.val + 1, hℓ⟩ : Fin D) ≠ ℓ₀ := by
            intro hEq; have hv := congrArg Fin.val hEq; dsimp [ℓ₀] at hv; omega
          change (bu (⟨ℓ.val + 1, hℓ⟩, j)).1 = (b₀ (⟨ℓ.val + 1, hℓ⟩, j)).1
          rw [hbu ⟨ℓ.val + 1, hℓ⟩ j, dite_eq_right hne]
        rw [hOdd]
      · simp [hℓ]
  simp only [hEval, ← mul_assoc, ← Finset.sum_mul]
  have hCol1 : (EC (E b₀).1).1 = (eS col1b₀).1 := rfl
  rw [hCol1, ← inflate_mulVec_apply eS chk.op v₀ col1b₀]
  have hZero : (Kitaev.inflate eS chk.op *ᵥ v₀) col1b₀ = 0 :=
    congrFun hchk col1b₀
  rw [hZero, zero_mul]

theorem bulkPropTerm_mulVec_pepsUnnorm {D N : ℕ} (hD : 0 < D)
    (δ : InjectivityMap D N) (C : PEPSCircuit D N) (ℓ : Fin D) (hℓ : ℓ.val + 1 < D)
    (i : Fin (C ℓ).numGates) (v₀ : OutBasis N → ℂ) :
    bulkPropTerm δ ℓ hℓ ((C ℓ).gates i) *ᵥ pepsUnnorm hD δ C v₀ = 0 := by
  let g := (C ℓ).gates i
  let S := g.wires
  let ℓ' : Fin D := ⟨ℓ.val + 1, hℓ⟩
  have hne : ℓ ≠ ℓ' := fun h => by have hv := congrArg Fin.val h; dsimp [ℓ'] at hv; omega
  let E := splitBulkTwoLayers hne S
  let EC := twoLayerChoiColsEquiv S
  let Λ12 : Op (EPROn S × EPROn S) :=
    lambdaOnWires (δ.val ℓ) S ⊗ₖ lambdaOnWires (δ.val ℓ') S
  let Q12 : Op (EPROn S × EPROn S) :=
    qOnWires (δ.val ℓ) S ⊗ₖ qOnWires (δ.val ℓ') S
  let projDef : Op (EPROn S × EPROn S) := Kitaev.inflate EC (1 - choiGateProj g)
  have hΛQ : Λ12 * Q12 =
      ((∏ j : {j // j ∈ S}, (δ.val ℓ j.val : ℂ)) *
        (∏ j : {j // j ∈ S}, (δ.val ℓ' j.val : ℂ))) • 1 := by
    dsimp [Λ12, Q12]
    rw [TruthMines.Core.kronecker_mul_kronecker, lambdaOnWires_mul_qOnWires,
      lambdaOnWires_mul_qOnWires]
    ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : x₁ = y₁ <;> by_cases h2 : x₂ = y₂ <;> simp [h1, h2]
  funext ⟨b, c⟩
  unfold bulkPropTerm pepsUnnorm
  change (liftBulk (Kitaev.inflate E (Λ12 * projDef * Λ12)) *ᵥ
      (liftBulk (bulkQOp δ) *ᵥ prePEPSVec hD C v₀)) (b, c) = 0
  rw [liftBulk_mulVec_apply]
  have hInner : (fun b' => (liftBulk (bulkQOp δ) *ᵥ prePEPSVec hD C v₀) (b', c)) =
      bulkQOp δ *ᵥ fun b' => prePEPSVec hD C v₀ (b', c) := by
    funext b'; exact liftBulk_mulVec_apply _ _ b' c
  rw [hInner, bulkQOp_splitTwoLayers hne S δ]
  refine congrFun (inflate_conj_mulVec_eq_zero E Λ12 projDef Q12
    (complQOp (twoLayerLocs ℓ ℓ' S) δ) _
    (fun b' => prePEPSVec hD C v₀ (b', c)) hΛQ ?_) b
  obtain ⟨R, hIso⟩ := (C ℓ).unitary_isolate_gate i
  let eS := Kitaev.splitSites S
  funext b₀
  simp only [Pi.zero_apply]
  rw [inflate_mulVec_apply E projDef]
  have hStep :
      (∑ x : EPROn S × EPROn S,
        projDef (E b₀).1 x * prePEPSVec hD C v₀ (E.symm (x, (E b₀).2), c)) =
        ∑ uv : On S × On S,
          (1 - choiGateProj g) (EC (E b₀).1).1 uv *
            prePEPSVec hD C v₀ (E.symm (EC.symm (uv, (EC (E b₀).1).2), (E b₀).2), c) :=
    inflate_mulVec_apply EC (1 - choiGateProj g)
      (fun x => prePEPSVec hD C v₀ (E.symm (x, (E b₀).2), c)) (E b₀).1
  rw [hStep]
  let x₀ : OutBasis N := fun j => (b₀ (ℓ, j)).2
  let y₀ : OutBasis N := fun j => (b₀ (ℓ', j)).1
  let restConst : ℂ :=
    v₀ (fun j => (b₀ (⟨0, hD⟩, j)).1) *
      (((((Real.sqrt 2 : ℂ)) ^ Fintype.card {j // j ∉ S})⁻¹ * R (eS y₀).2 (eS x₀).2) *
        ∏ m ∈ univ.erase ℓ,
          (((Real.sqrt 2 : ℂ)) ^ N)⁻¹ *
            (C m).unitary
              (if hm : m.val + 1 < D then fun j => (b₀ (⟨m.val + 1, hm⟩, j)).1 else c)
              (fun j => (b₀ (m, j)).2))
  have hEval : ∀ uv : On S × On S,
      prePEPSVec hD C v₀ (E.symm (EC.symm (uv, (EC (E b₀).1).2), (E b₀).2), c) =
        choiGateVec g uv * restConst := by
    intro uv
    let buv := E.symm (EC.symm (uv, (EC (E b₀).1).2), (E b₀).2)
    have hbuv : ∀ (m : Fin D) (j : Fin N),
        buv (m, j) =
          if m = ℓ then
            if hj : j ∈ S then ((b₀ (ℓ, j)).1, uv.1 ⟨j, hj⟩) else b₀ (ℓ, j)
          else if m = ℓ' then
            if hj : j ∈ S then (uv.2 ⟨j, hj⟩, (b₀ (ℓ', j)).2) else b₀ (ℓ', j)
          else b₀ (m, j) := by
      intro m j
      let xMod := EC.symm (uv, (EC (E b₀).1).2)
      change (if h : (m, j) ∈ twoLayerLocs ℓ ℓ' S then
          (bulkTwoLayerSubEquiv hne S).symm xMod ⟨(m, j), h⟩
        else (E b₀).2 ⟨(m, j), h⟩) = _
      by_cases hm1 : m = ℓ
      · subst m
        rw [ite_eq_left rfl]
        by_cases hj : j ∈ S
        · have hmem : (ℓ, j) ∈ twoLayerLocs ℓ ℓ' S :=
            mem_union_left _ (mem_map.mpr ⟨j, hj, rfl⟩)
          rw [dite_eq_left hmem, dite_eq_left hj]
          change (if h1 : ℓ = ℓ then xMod.1 ⟨j, _⟩ else xMod.2 ⟨j, _⟩) = _
          rw [dite_eq_left rfl]
          rfl
        · have hnot : (ℓ, j) ∉ twoLayerLocs ℓ ℓ' S := by
            intro hmem
            rcases mem_union.mp hmem with hL | hR
            · rcases mem_map.mp hL with ⟨j', hj', hEq⟩
              exact hj ((Prod.mk.inj hEq).2 ▸ hj')
            · rcases mem_map.mp hR with ⟨j', _, hEq⟩
              exact hne (Prod.mk.inj hEq).1.symm
          rw [dite_eq_right hnot, dite_eq_right hj]
          rfl
      · rw [ite_eq_right hm1]
        by_cases hm2 : m = ℓ'
        · subst m
          rw [ite_eq_left rfl]
          by_cases hj : j ∈ S
          · have hmem : (ℓ', j) ∈ twoLayerLocs ℓ ℓ' S :=
              mem_union_right _ (mem_map.mpr ⟨j, hj, rfl⟩)
            rw [dite_eq_left hmem, dite_eq_left hj]
            change (if h1 : ℓ' = ℓ then xMod.1 ⟨j, _⟩ else xMod.2 ⟨j, _⟩) = _
            rw [dite_eq_right hm1]
            rfl
          · have hnot : (ℓ', j) ∉ twoLayerLocs ℓ ℓ' S := by
              intro hmem
              rcases mem_union.mp hmem with hL | hR
              · rcases mem_map.mp hL with ⟨j', _, hEq⟩
                exact hm1 (Prod.mk.inj hEq).1.symm
              · rcases mem_map.mp hR with ⟨j', hj', hEq⟩
                exact hj ((Prod.mk.inj hEq).2 ▸ hj')
            rw [dite_eq_right hnot, dite_eq_right hj]
            rfl
        · rw [ite_eq_right hm2]
          have hnot : (m, j) ∉ twoLayerLocs ℓ ℓ' S := by
            intro hmem
            rcases mem_union.mp hmem with hL | hR
            · rcases mem_map.mp hL with ⟨j', _, hEq⟩
              exact hm1 (Prod.mk.inj hEq).1.symm
            · rcases mem_map.mp hR with ⟨j', _, hEq⟩
              exact hm2 (Prod.mk.inj hEq).1.symm
          rw [dite_eq_right hnot]
          rfl
    unfold prePEPSVec
    dsimp only
    rw [dite_eq_left hD]
    have h0 : (fun j => (buv (⟨0, hD⟩, j)).1) = (fun j => (b₀ (⟨0, hD⟩, j)).1) := by
      funext j
      have hne' : (⟨0, hD⟩ : Fin D) ≠ ℓ' := by
        intro hEq; have hv := congrArg Fin.val hEq; dsimp [ℓ'] at hv; omega
      rw [hbuv ⟨0, hD⟩ j]
      by_cases h1 : (⟨0, hD⟩ : Fin D) = ℓ
      · rw [ite_eq_left h1, ← h1]
        by_cases h2 : j ∈ S <;> simp [h2]
      · rw [ite_eq_right h1, ite_eq_right hne']
    rw [h0, ← Finset.mul_prod_erase univ _ (mem_univ ℓ)]
    have hLayer :
        (((Real.sqrt 2 : ℂ)) ^ N)⁻¹ *
          (C ℓ).unitary
            (if h1 : ℓ.val + 1 < D then fun j => (buv (⟨ℓ.val + 1, h1⟩, j)).1 else c)
            (fun j => (buv (ℓ, j)).2) =
          choiGateVec g uv *
            ((((Real.sqrt 2 : ℂ)) ^ Fintype.card {j // j ∉ S})⁻¹ * R (eS y₀).2 (eS x₀).2) := by
      rw [dite_eq_left hℓ]
      have hX : (fun j => (buv (ℓ, j)).2) = eS.symm (uv.1, (eS x₀).2) := by
        funext j
        rw [hbuv ℓ j, ite_eq_left rfl]
        dsimp [eS, Kitaev.splitSites, Equiv.piEquivPiSubtypeProd, x₀]
        by_cases hj : j ∈ S <;> simp [hj]
      have hY : (fun j => (buv (ℓ', j)).1) = eS.symm (uv.2, (eS y₀).2) := by
        funext j
        rw [hbuv ℓ' j, ite_eq_right hne.symm, ite_eq_left rfl]
        dsimp [eS, Kitaev.splitSites, Equiv.piEquivPiSubtypeProd, y₀]
        by_cases hj : j ∈ S <;> simp [hj]
      change (((Real.sqrt 2 : ℂ)) ^ N)⁻¹ *
          (C ℓ).unitary (fun j => (buv (ℓ', j)).1) (fun j => (buv (ℓ, j)).2) = _
      rw [hX, hY]
      have hIsoApp := isolate_layer_choiFactor hIso (eS.symm (uv.1, (eS x₀).2))
        (eS.symm (uv.2, (eS y₀).2))
      simpa [g, eS, S] using hIsoApp
    have hOther :
        (∏ m ∈ univ.erase ℓ,
          (((Real.sqrt 2 : ℂ)) ^ N)⁻¹ *
            (C m).unitary
              (if hm : m.val + 1 < D then fun j => (buv (⟨m.val + 1, hm⟩, j)).1 else c)
              (fun j => (buv (m, j)).2)) =
          ∏ m ∈ univ.erase ℓ,
            (((Real.sqrt 2 : ℂ)) ^ N)⁻¹ *
              (C m).unitary
                (if hm : m.val + 1 < D then fun j => (b₀ (⟨m.val + 1, hm⟩, j)).1 else c)
                (fun j => (b₀ (m, j)).2) := by
      refine Finset.prod_congr rfl fun m hm => ?_
      have hm_ne : m ≠ ℓ := (mem_erase.mp hm).1
      congr 1
      have hEven : (fun j => (buv (m, j)).2) = (fun j => (b₀ (m, j)).2) := by
        funext j
        rw [hbuv m j, ite_eq_right hm_ne]
        by_cases hm2 : m = ℓ'
        · subst m
          rw [ite_eq_left rfl]
          by_cases hj : j ∈ S <;> simp [hj]
        · rw [ite_eq_right hm2]
      rw [hEven]
      by_cases hm1 : m.val + 1 < D
      · simp only [dite_eq_left hm1]
        have hOdd : (fun j => (buv (⟨m.val + 1, hm1⟩, j)).1) =
            (fun j => (b₀ (⟨m.val + 1, hm1⟩, j)).1) := by
          funext j
          have hne_succ : (⟨m.val + 1, hm1⟩ : Fin D) ≠ ℓ' := by
            intro hEq
            have hv := congrArg Fin.val hEq
            dsimp [ℓ'] at hv
            exact hm_ne (Fin.ext (by omega))
          rw [hbuv ⟨m.val + 1, hm1⟩ j]
          by_cases h1 : (⟨m.val + 1, hm1⟩ : Fin D) = ℓ
          · rw [ite_eq_left h1, ← h1]
            by_cases hj : j ∈ S <;> simp [hj]
          · rw [ite_eq_right h1, ite_eq_right hne_succ]
        rw [hOdd]
      · simp [hm1]
    rw [hLayer, hOther]
    dsimp [restConst]
    ring
  simp only [hEval, ← mul_assoc, ← Finset.sum_mul]
  have hZero :
      (∑ uv : On S × On S, (1 - choiGateProj g) (EC (E b₀).1).1 uv * choiGateVec g uv) = 0 :=
    congrFun (one_sub_choiGateProj_mulVec_choiGateVec g) (EC (E b₀).1).1
  rw [hZero, zero_mul]

theorem lastPropTerm_mulVec_pepsUnnorm {D N : ℕ} (hD : 0 < D)
    (δ : InjectivityMap D N) (C : PEPSCircuit D N)
    (i : Fin (C ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩).numGates) (v₀ : OutBasis N → ℂ) :
    let ℓL : Fin D := ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩
    lastPropTerm hD δ ((C ℓL).gates i) *ᵥ pepsUnnorm hD δ C v₀ = 0 := by
  intro ℓL
  let g := (C ℓL).gates i
  let S := g.wires
  let E := splitPEPSLastLayer hD S
  let EC := lastLayerChoiColsEquiv S
  let ΛL : Op (EPROn S × On S) := lambdaOnWires (δ.val ℓL) S ⊗ₖ (1 : Op (On S))
  let QL : Op (EPROn S × On S) := qOnWires (δ.val ℓL) S ⊗ₖ (1 : Op (On S))
  let projDef : Op (EPROn S × On S) := Kitaev.inflate EC (1 - choiGateProj g)
  have hΛQ : ΛL * QL = (∏ j : {j // j ∈ S}, (δ.val ℓL j.val : ℂ)) • 1 := by
    dsimp [ΛL, QL]
    rw [TruthMines.Core.kronecker_mul_kronecker, lambdaOnWires_mul_qOnWires, one_mul]
    ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : x₁ = y₁ <;> by_cases h2 : x₂ = y₂ <;> simp [h1, h2]
  unfold lastPropTerm pepsUnnorm
  change Kitaev.inflate E (ΛL * projDef * ΛL) *ᵥ (liftBulk (bulkQOp δ) *ᵥ prePEPSVec hD C v₀) = 0
  rw [liftBulk_bulkQOp_splitLastLayer hD S δ]
  refine inflate_conj_mulVec_eq_zero E ΛL projDef QL
    (complQOp (layerLocs ℓL S) δ ⊗ₖ (1 : Op (Off S))) _
    (prePEPSVec hD C v₀) hΛQ ?_
  obtain ⟨R, hIso⟩ := (C ℓL).unitary_isolate_gate i
  let eS := Kitaev.splitSites S
  funext ⟨b₀, c₀⟩
  simp only [Pi.zero_apply]
  rw [inflate_mulVec_apply E projDef]
  have hStep :
      (∑ x : EPROn S × On S,
        projDef (E (b₀, c₀)).1 x * prePEPSVec hD C v₀ (E.symm (x, (E (b₀, c₀)).2))) =
        ∑ uv : On S × On S,
          (1 - choiGateProj g) (EC (E (b₀, c₀)).1).1 uv *
            prePEPSVec hD C v₀ (E.symm (EC.symm (uv, (EC (E (b₀, c₀)).1).2), (E (b₀, c₀)).2)) :=
    inflate_mulVec_apply EC (1 - choiGateProj g)
      (fun x => prePEPSVec hD C v₀ (E.symm (x, (E (b₀, c₀)).2))) (E (b₀, c₀)).1
  rw [hStep]
  let x₀ : OutBasis N := fun j => (b₀ (ℓL, j)).2
  let restConst : ℂ :=
    v₀ (fun j => (b₀ (⟨0, hD⟩, j)).1) *
      (((((Real.sqrt 2 : ℂ)) ^ Fintype.card {j // j ∉ S})⁻¹ * R (eS c₀).2 (eS x₀).2) *
        ∏ m ∈ univ.erase ℓL,
          (((Real.sqrt 2 : ℂ)) ^ N)⁻¹ *
            (C m).unitary
              (if hm : m.val + 1 < D then fun j => (b₀ (⟨m.val + 1, hm⟩, j)).1 else c₀)
              (fun j => (b₀ (m, j)).2))
  have hEval : ∀ uv : On S × On S,
      prePEPSVec hD C v₀ (E.symm (EC.symm (uv, (EC (E (b₀, c₀)).1).2), (E (b₀, c₀)).2)) =
        choiGateVec g uv * restConst := by
    intro uv
    let bcuv := E.symm (EC.symm (uv, (EC (E (b₀, c₀)).1).2), (E (b₀, c₀)).2)
    have hCuv : bcuv.2 = eS.symm (uv.2, (eS c₀).2) := rfl
    have hBuv : ∀ (m : Fin D) (j : Fin N),
        bcuv.1 (m, j) =
          if m = ℓL then
            if hj : j ∈ S then ((b₀ (ℓL, j)).1, uv.1 ⟨j, hj⟩) else b₀ (ℓL, j)
          else b₀ (m, j) := by
      intro m j
      let xMod := (EC.symm (uv, (EC (E (b₀, c₀)).1).2)).1
      change (if h : (m, j) ∈ layerLocs ℓL S then
          (bulkLayerSubEquiv ℓL S).symm xMod ⟨(m, j), h⟩
        else (E (b₀, c₀)).2.1 ⟨(m, j), h⟩) = _
      by_cases hm : m = ℓL
      · subst m
        rw [ite_eq_left rfl]
        by_cases hj : j ∈ S
        · have hmem : (ℓL, j) ∈ layerLocs ℓL S := mem_map.mpr ⟨j, hj, rfl⟩
          rw [dite_eq_left hmem, dite_eq_left hj]
          rfl
        · have hnot : (ℓL, j) ∉ layerLocs ℓL S := by
            intro hmem
            rcases mem_map.mp hmem with ⟨j', hj', hEq⟩
            exact hj ((Prod.mk.inj hEq).2 ▸ hj')
          rw [dite_eq_right hnot, dite_eq_right hj]
          rfl
      · rw [ite_eq_right hm]
        have hnot : (m, j) ∉ layerLocs ℓL S := by
          intro hmem
          rcases mem_map.mp hmem with ⟨j', _, hEq⟩
          exact hm (Prod.mk.inj hEq).1.symm
        rw [dite_eq_right hnot]
        rfl
    unfold prePEPSVec
    dsimp only
    rw [dite_eq_left hD]
    have hLeftAll : ∀ (m : Fin D), (fun j => (bcuv.1 (m, j)).1) = (fun j => (b₀ (m, j)).1) := by
      intro m; funext j
      rw [hBuv m j]
      by_cases hm : m = ℓL
      · subst m
        rw [ite_eq_left rfl]
        by_cases hj : j ∈ S <;> simp [hj]
      · rw [ite_eq_right hm]
    rw [hLeftAll ⟨0, hD⟩, ← Finset.mul_prod_erase univ _ (mem_univ ℓL)]
    have hLayer :
        (((Real.sqrt 2 : ℂ)) ^ N)⁻¹ *
          (C ℓL).unitary
            (if h1 : ℓL.val + 1 < D then fun j => (bcuv.1 (⟨ℓL.val + 1, h1⟩, j)).1 else bcuv.2)
            (fun j => (bcuv.1 (ℓL, j)).2) =
          choiGateVec g uv *
            ((((Real.sqrt 2 : ℂ)) ^ Fintype.card {j // j ∉ S})⁻¹ * R (eS c₀).2 (eS x₀).2) := by
      have hnotL : ¬ (ℓL.val + 1 < D) := by dsimp [ℓL]; omega
      rw [dite_eq_right hnotL, hCuv]
      have hX : (fun j => (bcuv.1 (ℓL, j)).2) = eS.symm (uv.1, (eS x₀).2) := by
        funext j
        rw [hBuv ℓL j, ite_eq_left rfl]
        dsimp [eS, Kitaev.splitSites, Equiv.piEquivPiSubtypeProd, x₀]
        by_cases hj : j ∈ S <;> simp [hj]
      rw [hX]
      have hIsoApp := isolate_layer_choiFactor hIso (eS.symm (uv.1, (eS x₀).2))
        (eS.symm (uv.2, (eS c₀).2))
      simpa [g, eS, S] using hIsoApp
    have hOther :
        (∏ m ∈ univ.erase ℓL,
          (((Real.sqrt 2 : ℂ)) ^ N)⁻¹ *
            (C m).unitary
              (if hm : m.val + 1 < D then fun j => (bcuv.1 (⟨m.val + 1, hm⟩, j)).1 else bcuv.2)
              (fun j => (bcuv.1 (m, j)).2)) =
          ∏ m ∈ univ.erase ℓL,
            (((Real.sqrt 2 : ℂ)) ^ N)⁻¹ *
              (C m).unitary
                (if hm : m.val + 1 < D then fun j => (b₀ (⟨m.val + 1, hm⟩, j)).1 else c₀)
                (fun j => (b₀ (m, j)).2) := by
      refine Finset.prod_congr rfl fun m hm => ?_
      have hm_ne : m ≠ ℓL := (mem_erase.mp hm).1
      have hm_lt : m.val + 1 < D := by
        have h1 : m.val < D := m.isLt
        have h2 : m.val ≠ D - 1 := fun hEq => hm_ne (Fin.ext hEq)
        omega
      simp only [dite_eq_left hm_lt, hLeftAll ⟨m.val + 1, hm_lt⟩]
      congr 2
      funext j
      simp [hBuv m j, hm_ne]
    rw [hLayer, hOther]
    dsimp [restConst]
    ring
  simp only [hEval, ← mul_assoc, ← Finset.sum_mul]
  have hZero :
      (∑ uv : On S × On S, (1 - choiGateProj g) (EC (E (b₀, c₀)).1).1 uv * choiGateVec g uv) = 0 :=
    congrFun (one_sub_choiGateProj_mulVec_choiGateVec g) (EC (E (b₀, c₀)).1).1
  rw [hZero, zero_mul]

theorem layerPropTerm_mulVec_pepsUnnorm {D N : ℕ} (hD : 0 < D)
    (δ : InjectivityMap D N) (C : PEPSCircuit D N) (ℓ : Fin D)
    (i : Fin (C ℓ).numGates) (v₀ : OutBasis N → ℂ) :
    layerPropTerm hD δ C ℓ i *ᵥ pepsUnnorm hD δ C v₀ = 0 := by
  unfold layerPropTerm
  split_ifs with hℓ
  · exact bulkPropTerm_mulVec_pepsUnnorm hD δ C ℓ hℓ i v₀
  · have hEq : ℓ = ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ := by
      apply Fin.ext; dsimp; omega
    subst hEq
    exact lastPropTerm_mulVec_pepsUnnorm hD δ C i v₀

theorem LocalInputCheck.onInput_posSemidef {N : ℕ} (chk : LocalInputCheck N) :
    chk.onInput.PosSemidef :=
  (inflate_posSemidef_le_one (Kitaev.splitSites chk.wires) chk.posSemidef chk.le_one).1

theorem pepsUnnorm_mem_ker_parentHamiltonian {D N : ℕ} (hD : 0 < D)
    (δ : InjectivityMap D N) (F : InputCheckFamily N) (C : PEPSCircuit D N)
    {v₀ : OutBasis N → ℂ} (hv₀_ker : F.bareHamiltonian *ᵥ v₀ = 0) :
    parentHamiltonian hD δ F C *ᵥ pepsUnnorm hD δ C v₀ = 0 := by
  have hInEach : ∀ s : Fin F.numChecks, (F.checks s).onInput *ᵥ v₀ = 0 := by
    intro s
    rw [← posSemidef_energy_eq_zero_iff (F.checks s).onInput_posSemidef]
    have hSum0 : Kitaev.energy F.bareHamiltonian v₀ = 0 := by
      simp [Kitaev.energy, Kitaev.overlap, hv₀_ker]
    unfold InputCheckFamily.bareHamiltonian at hSum0
    rw [Kitaev.energy_sum] at hSum0
    have hNonneg : ∀ s' ∈ (univ : Finset (Fin F.numChecks)),
        0 ≤ Kitaev.energy (F.checks s').onInput v₀ :=
      fun s' _ => posSemidef_energy_nonneg (F.checks s').onInput_posSemidef v₀
    exact (Finset.sum_eq_zero_iff_of_nonneg hNonneg).mp hSum0 s (mem_univ s)
  unfold parentHamiltonian inputParentHamiltonian layerPropHamiltonian
  rw [Matrix.add_mulVec]
  have hIn0 : (∑ s : Fin F.numChecks, inputParentTerm hD δ (F.checks s)) *ᵥ
      pepsUnnorm hD δ C v₀ = 0 := by
    rw [Matrix.sum_mulVec]
    exact Finset.sum_eq_zero fun s _ =>
      inputParentTerm_mulVec_pepsUnnorm hD δ C (F.checks s) (hInEach s)
  have hProp0 :
      (∑ ℓ : Fin D, ∑ i : Fin (C ℓ).numGates, layerPropTerm hD δ C ℓ i) *ᵥ
        pepsUnnorm hD δ C v₀ = 0 := by
    rw [Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    rw [Matrix.sum_mulVec]
    exact Finset.sum_eq_zero fun i _ => layerPropTerm_mulVec_pepsUnnorm hD δ C ℓ i v₀
  rw [hIn0, hProp0, add_zero]

/-- **Frustration-Free Zero-Energy Ground State (`arXiv:2309.16475v2`, Definition 2.2)**:
Whenever `v₀` lies in the zero-energy subspace of `F.bareHamiltonian` (`H_in + H_stab`), the
normalized `δ`-injective PEPS `pepsState hD δ C v₀` is a frustration-free zero-energy ground state
of `parentHamiltonian hD δ F C` across all `D`, `N`, and location-varying `δ`. -/
theorem pepsState_mem_ker_parentHamiltonian {D N : ℕ} (hD : 0 < D)
    (δ : InjectivityMap D N) (F : InputCheckFamily N) (C : PEPSCircuit D N)
    {v₀ : OutBasis N → ℂ} (hv₀_ker : F.bareHamiltonian *ᵥ v₀ = 0) :
    parentHamiltonian hD δ F C *ᵥ pepsState hD δ C v₀ = 0 ∧
      Kitaev.energy (parentHamiltonian hD δ F C) (pepsState hD δ C v₀) = 0 := by
  have hKer : parentHamiltonian hD δ F C *ᵥ pepsState hD δ C v₀ = 0 := by
    unfold pepsState normalizeVec
    set r : ℝ := (Real.sqrt (Kitaev.vectorNormSq (pepsUnnorm hD δ C v₀)))⁻¹
    have hC : r • pepsUnnorm hD δ C v₀ = (r : ℂ) • pepsUnnorm hD δ C v₀ := by
      funext x; simp [Complex.real_smul]
    rw [hC, Matrix.mulVec_smul, pepsUnnorm_mem_ker_parentHamiltonian hD δ F C hv₀_ker, smul_zero]
  exact ⟨hKer, (posSemidef_energy_eq_zero_iff (parentHamiltonian_posSemidef hD δ F C) _).mpr hKer⟩

end

end TruthMines.InjectivePEPSObstruction
