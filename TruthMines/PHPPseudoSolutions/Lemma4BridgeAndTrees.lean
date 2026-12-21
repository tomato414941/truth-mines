import TruthMines.PvsNPBarriers.KrajicekLemma4Obstructions
import TruthMines.PHPPseudoSolutions.OctetDesign
import TruthMines.PHPPseudoSolutions.ProbeDuality

/-!
# Adaptive Hole-Deficit & Linear-Probe Trees in Krajíček's Lemma 5.1 and Eq. (3) Models

Interfaces directly with `TruthMines.PvsNPBarriers.KrajicekLemma4Obstructions` (`Lemma4`) to:
1. Discharge `Nonempty (Lemma4.PhpFiniteDesign Fq d ρ)` constructively for **all** degrees `d ≥ 1`
   with `2 * d ≤ m + 1` over any commutative ring `Fq` (`nonempty_phpFiniteDesign_of_two_mul_le`),
   together with single-matched-pair basis designs for `2 * d ≤ m` (`exists_basis_phpFiniteDesign`).
2. Construct an adaptive degree-`≤ 1` search tree `T' : Lemma4.PhpSearchTree Fq n e'`
   (`Nat.clog 2 n + t + Nat.clog 2 (n + 1) ≤ e'`) whose **actual Lemma 5.1 design-sampling error**
   satisfies `Lemma4.lemma5_1ExpectedError (m := m) d T' ≤ 1 / |Fq|^t + 1 / |Fq|^m` while its
   **uniform-path Equation (3) error** satisfies `Pr_P[Lemma4.krajicekChiEvent d T' ρ P] ≤
   1 / |Fq|^(t + Nat.clog 2 (n + 1))` pointwise for every `ρ : Lemma4.PhpRestriction n m`.
-/

set_option autoImplicit false

namespace TruthMines.PHPPseudoSolutions

open TruthMines.PvsNPBarriers
open scoped BigOperators Classical

/-! ### Part 1: Constructive All-Degree Non-Vacuity and Basis Designs for `Lemma4.PhpFiniteDesign` -/

private noncomputable def onlyLivePhpVar (Fq : Type) [CommRing Fq] {n m : ℕ}
    (ρ : Lemma4.PhpRestriction n m) (p : Lemma4.PhpVar n) :
    MvPolynomial ({ i : Fin (n + 1) // i ∈ Lemma4.livePigeons ρ } ×
      { j : Fin n // j ∈ Lemma4.liveHoles ρ }) Fq :=
  if hi : p.1 ∈ Lemma4.livePigeons ρ then
    if hj : p.2 ∈ Lemma4.liveHoles ρ then
      MvPolynomial.X (⟨p.1, hi⟩, ⟨p.2, hj⟩)
    else 0
  else 0

private lemma totalDegree_onlyLivePhpVar_le_one (Fq : Type) [CommRing Fq] {n m : ℕ}
    (ρ : Lemma4.PhpRestriction n m) (p : Lemma4.PhpVar n) :
    (onlyLivePhpVar Fq ρ p).totalDegree ≤ 1 := by
  unfold onlyLivePhpVar
  split_ifs
  · exact totalDegree_X_le_one_ring _
  · simp
  · simp

private lemma totalDegree_restrictedPhpVar_le_one (Fq : Type) [CommRing Fq] {n m : ℕ}
    (ρ : Lemma4.PhpRestriction n m) (p : Lemma4.PhpVar n) :
    (Lemma4.restrictedPhpVar Fq ρ p).totalDegree ≤ 1 := by
  unfold Lemma4.restrictedPhpVar
  split_ifs
  · simp
  · exact totalDegree_X_le_one_ring _
  · simp

lemma totalDegree_applyPhpRestriction_le (Fq : Type) [CommRing Fq] {n m : ℕ}
    (ρ : Lemma4.PhpRestriction n m) (g : MvPolynomial (Lemma4.PhpVar n) Fq) :
    (Lemma4.applyPhpRestriction Fq ρ g).totalDegree ≤ g.totalDegree :=
  totalDegree_aeval_le_of_le_one (Lemma4.restrictedPhpVar Fq ρ)
    (totalDegree_restrictedPhpVar_le_one Fq ρ) g

private noncomputable def tableOfLinearMap {Fq : Type} [CommRing Fq] {n : ℕ} (d : ℕ)
    (L : MvPolynomial (Lemma4.PhpVar n) Fq →ₗ[Fq] Fq) :
    Lemma4.PhpBoundedMonomial n d → Fq :=
  fun f => L (MvPolynomial.monomial (Lemma4.boundedMonomialToFinsupp f) 1)

private lemma boundedMonomialToFinsupp_injective {n d : ℕ} :
    Function.Injective (Lemma4.boundedMonomialToFinsupp (n := n) (d := d)) := by
  intro f₁ f₂ h
  apply Subtype.ext
  funext p
  have hp : Lemma4.boundedMonomialToFinsupp f₁ p = Lemma4.boundedMonomialToFinsupp f₂ p :=
    congrArg (fun e => e p) h
  exact Fin.ext hp

private lemma linearMapOfBoundedTable_tableOfLinearMap_eq {Fq : Type} [CommRing Fq]
    {n d : ℕ} (L : MvPolynomial (Lemma4.PhpVar n) Fq →ₗ[Fq] Fq)
    {q : MvPolynomial (Lemma4.PhpVar n) Fq} (hq : q.totalDegree ≤ d) :
    Lemma4.linearMapOfBoundedTable Fq n d (tableOfLinearMap d L) q = L q := by
  have hmon : ∀ (e : Lemma4.PhpVar n →₀ ℕ) (c : Fq),
      e.sum (fun _ k => k) ≤ d →
      Lemma4.linearMapOfBoundedTable Fq n d (tableOfLinearMap d L)
        (MvPolynomial.monomial e c) = L (MvPolynomial.monomial e c) := by
    intro e c he
    rcases Lemma4.exists_boundedMonomial_of_degree_le (n := n) he with ⟨f₀, hf₀⟩
    have hsmul : MvPolynomial.monomial e c =
        c • (MvPolynomial.monomial e (1 : Fq)) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, map_smul]
    congr 1
    dsimp [Lemma4.linearMapOfBoundedTable, tableOfLinearMap]
    rw [LinearMap.sum_apply, Finset.sum_eq_single f₀]
    · simp [hf₀]
    · intro f _ hne
      have hne_e : Lemma4.boundedMonomialToFinsupp f ≠ e := by
        rw [← hf₀]
        exact fun h => hne (boundedMonomialToFinsupp_injective h)
      have hcoeff0 : (MvPolynomial.monomial e (1 : Fq)).coeff
          (Lemma4.boundedMonomialToFinsupp f) = 0 := by
        rw [MvPolynomial.coeff_monomial]
        simp [hne_e.symm]
      simp [hcoeff0]
    · intro hmem; exact absurd (Finset.mem_univ f₀) hmem
  rw [q.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun e he => ?_)
  exact hmon e (q.coeff e) ((MvPolynomial.le_totalDegree he).trans hq)

private lemma isPhpRestrictedDesign_of_subLinearMap {Fq : Type} [CommRing Fq] {n m d : ℕ}
    (ρ : Lemma4.PhpRestriction n m)
    (Lsub : MvPolynomial ({ i : Fin (n + 1) // i ∈ Lemma4.livePigeons ρ } ×
      { j : Fin n // j ∈ Lemma4.liveHoles ρ }) Fq →ₗ[Fq] Fq)
    (h1 : Lsub 1 = 1)
    (hpcoll : ∀ (i₁ i₂ : { i // i ∈ Lemma4.livePigeons ρ })
      (j : { j // j ∈ Lemma4.liveHoles ρ }), i₁ ≠ i₂ →
      ∀ g, Lsub ((MvPolynomial.X (i₁, j) * MvPolynomial.X (i₂, j)) * g) = 0)
    (hhcoll : ∀ (i : { i // i ∈ Lemma4.livePigeons ρ })
      (j₁ j₂ : { j // j ∈ Lemma4.liveHoles ρ }), j₁ ≠ j₂ →
      ∀ g, Lsub ((MvPolynomial.X (i, j₁) * MvPolynomial.X (i, j₂)) * g) = 0)
    (hbool : ∀ v g, Lsub ((MvPolynomial.X v ^ 2 - MvPolynomial.X v) * g) = 0)
    (htot : ∀ (i : { i // i ∈ Lemma4.livePigeons ρ })
      (g : MvPolynomial ({ i : Fin (n + 1) // i ∈ Lemma4.livePigeons ρ } ×
        { j : Fin n // j ∈ Lemma4.liveHoles ρ }) Fq),
      ((1 - ∑ j : { j // j ∈ Lemma4.liveHoles ρ }, MvPolynomial.X (R := Fq) (i, j)) * g).totalDegree ≤ d →
      Lsub ((1 - ∑ j : { j // j ∈ Lemma4.liveHoles ρ }, MvPolynomial.X (R := Fq) (i, j)) * g) = 0) :
    let ψ : MvPolynomial (Lemma4.PhpVar n) Fq →ₐ[Fq]
      MvPolynomial ({ i : Fin (n + 1) // i ∈ Lemma4.livePigeons ρ } ×
        { j : Fin n // j ∈ Lemma4.liveHoles ρ }) Fq :=
      MvPolynomial.aeval (onlyLivePhpVar Fq ρ)
    let Lfull := Lsub.comp ψ.toLinearMap
    Lemma4.IsPhpRestrictedDesign d ρ
      (Lemma4.linearMapOfBoundedTable Fq n d (tableOfLinearMap d Lfull)) := by
  intro ψ Lfull
  have hψ_deg : ∀ h : MvPolynomial (Lemma4.PhpVar n) Fq, (ψ h).totalDegree ≤ h.totalDegree :=
    totalDegree_aeval_le_of_le_one (onlyLivePhpVar Fq ρ) (totalDegree_onlyLivePhpVar_le_one Fq ρ)
  have hψ_var : ∀ (i : Fin (n + 1)) (j : Fin n),
      ψ (Lemma4.applyPhpRestriction Fq ρ (MvPolynomial.X (i, j))) =
        if ρ.toFun i = some j then 1
        else if hi : i ∈ Lemma4.livePigeons ρ then
          if hj : j ∈ Lemma4.liveHoles ρ then MvPolynomial.X (⟨i, hi⟩, ⟨j, hj⟩)
          else 0
        else 0 := by
    intro i j
    dsimp [Lemma4.applyPhpRestriction]
    rw [MvPolynomial.aeval_X]
    unfold Lemma4.restrictedPhpVar
    by_cases hsome : ρ.toFun i = some j
    · simp [hsome]
    · simp only [hsome, ↓reduceIte]
      by_cases hi : i ∈ Lemma4.livePigeons ρ
      · by_cases hj : j ∈ Lemma4.liveHoles ρ
        · simp only [hi, hj, and_self, ↓reduceIte]
          dsimp [ψ]
          rw [MvPolynomial.aeval_X]
          dsimp [onlyLivePhpVar]
          simp [hi, hj]
        · simp [hi, hj]
      · simp [hi]
  refine ⟨?_, ?_⟩
  · rw [linearMapOfBoundedTable_tableOfLinearMap_eq Lfull (by simp)]
    change Lsub (ψ 1) = 1
    rw [map_one, h1]
  · intro v hv
    rcases hv with ⟨u, hu, rfl⟩
    induction hu using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨f, hf, g, hdeg, rfl⟩
      have hdeg_r : (Lemma4.applyPhpRestriction Fq ρ (g * f)).totalDegree ≤ d :=
        (totalDegree_applyPhpRestriction_le Fq ρ (g * f)).trans hdeg
      change (Lemma4.linearMapOfBoundedTable Fq n d (tableOfLinearMap d Lfull))
        (Lemma4.applyPhpRestriction Fq ρ (g * f)) = 0
      rw [linearMapOfBoundedTable_tableOfLinearMap_eq Lfull hdeg_r]
      change Lsub (ψ (Lemma4.applyPhpRestriction Fq ρ (g * f))) = 0
      have hmul_eq : ψ (Lemma4.applyPhpRestriction Fq ρ (g * f)) =
          ψ (Lemma4.applyPhpRestriction Fq ρ f) * ψ (Lemma4.applyPhpRestriction Fq ρ g) := by
        rw [map_mul, map_mul, mul_comm]
      rcases hf with (⟨i₁, i₂, j, hne, rfl⟩ | ⟨i, j₁, j₂, hne, rfl⟩ | ⟨i, rfl⟩ | ⟨p, rfl⟩)
      · rw [hmul_eq]
        have hpc : ψ (Lemma4.applyPhpRestriction Fq ρ (Lemma4.phpPigeonCollision Fq i₁ i₂ j)) =
            ψ (Lemma4.applyPhpRestriction Fq ρ (MvPolynomial.X (i₁, j))) *
              ψ (Lemma4.applyPhpRestriction Fq ρ (MvPolynomial.X (i₂, j))) := by
          unfold Lemma4.phpPigeonCollision
          rw [map_mul, map_mul]
        rw [hpc, hψ_var i₁ j, hψ_var i₂ j]
        by_cases hs1 : ρ.toFun i₁ = some j
        · have hnot_live_j : j ∉ Lemma4.liveHoles ρ := by
            rw [Lemma4.mem_liveHoles_iff]; intro hall; exact hall i₁ hs1
          have hs2 : ρ.toFun i₂ ≠ some j := fun h => hne (ρ.injective' i₁ i₂ j hs1 h)
          simp [hs1, hs2, hnot_live_j]
        · by_cases hs2 : ρ.toFun i₂ = some j
          · have hnot_live_j : j ∉ Lemma4.liveHoles ρ := by
              rw [Lemma4.mem_liveHoles_iff]; intro hall; exact hall i₂ hs2
            simp [hs1, hs2, hnot_live_j]
          · simp only [hs1, hs2, ↓reduceIte]
            by_cases hi1 : i₁ ∈ Lemma4.livePigeons ρ
            · by_cases hi2 : i₂ ∈ Lemma4.livePigeons ρ
              · by_cases hj : j ∈ Lemma4.liveHoles ρ
                · simp only [hi1, hi2, hj, ↓reduceDIte]
                  exact hpcoll ⟨i₁, hi1⟩ ⟨i₂, hi2⟩ ⟨j, hj⟩
                    (fun h => hne (congrArg Subtype.val h)) _
                · simp [hi1, hi2, hj]
              · simp [hi2]
            · simp [hi1]
      · rw [hmul_eq]
        have hhc : ψ (Lemma4.applyPhpRestriction Fq ρ (Lemma4.phpHoleCollision Fq i j₁ j₂)) =
            ψ (Lemma4.applyPhpRestriction Fq ρ (MvPolynomial.X (i, j₁))) *
              ψ (Lemma4.applyPhpRestriction Fq ρ (MvPolynomial.X (i, j₂))) := by
          unfold Lemma4.phpHoleCollision
          rw [map_mul, map_mul]
        rw [hhc, hψ_var i j₁, hψ_var i j₂]
        by_cases hs1 : ρ.toFun i = some j₁
        · have hnot_live_i : i ∉ Lemma4.livePigeons ρ := by
            rw [Lemma4.mem_livePigeons_iff, hs1]; simp
          simp [hs1, hne, hnot_live_i]
        · by_cases hs2 : ρ.toFun i = some j₂
          · have hnot_live_i : i ∉ Lemma4.livePigeons ρ := by
              rw [Lemma4.mem_livePigeons_iff, hs2]; simp
            simp [hs2, hne.symm, hnot_live_i]
          · simp only [hs1, hs2, ↓reduceIte]
            by_cases hi : i ∈ Lemma4.livePigeons ρ
            · by_cases hj1 : j₁ ∈ Lemma4.liveHoles ρ
              · by_cases hj2 : j₂ ∈ Lemma4.liveHoles ρ
                · simp only [hi, hj1, hj2, ↓reduceDIte]
                  exact hhcoll ⟨i, hi⟩ ⟨j₁, hj1⟩ ⟨j₂, hj2⟩
                    (fun h => hne (congrArg Subtype.val h)) _
                · simp [hi, hj1, hj2]
              · simp [hi, hj1]
            · simp [hi]
      · by_cases hi : i ∈ Lemma4.livePigeons ρ
        · have hnone : ρ.toFun i = none := (Lemma4.mem_livePigeons_iff ρ i).mp hi
          have htot_eq : ψ (Lemma4.applyPhpRestriction Fq ρ (Lemma4.phpPigeonTotality Fq i)) =
              1 - ∑ j' : { j // j ∈ Lemma4.liveHoles ρ }, MvPolynomial.X (⟨i, hi⟩, j') := by
            unfold Lemma4.phpPigeonTotality
            rw [map_sub, map_sub, map_one, map_one, map_sum, map_sum]
            congr 1
            have hterm : ∀ x : Fin n,
                ψ (Lemma4.applyPhpRestriction Fq ρ (MvPolynomial.X (i, x))) =
                  if hj : x ∈ Lemma4.liveHoles ρ then
                    MvPolynomial.X ((⟨i, hi⟩ : { i // i ∈ Lemma4.livePigeons ρ }), ⟨x, hj⟩)
                  else 0 := by
              intro x; rw [hψ_var i x, hnone]; simp [hi]
            simp_rw [hterm]
            exact sum_dite_mem_eq_sum_subtype (Lemma4.liveHoles ρ)
              (fun j' => MvPolynomial.X ((⟨i, hi⟩ : { i // i ∈ Lemma4.livePigeons ρ }), j'))
          have hdeg_ψ :
              ((1 - ∑ j' : { j // j ∈ Lemma4.liveHoles ρ },
                MvPolynomial.X ((⟨i, hi⟩ : { i // i ∈ Lemma4.livePigeons ρ }), j')) *
                ψ (Lemma4.applyPhpRestriction Fq ρ g)).totalDegree ≤ d := by
            rw [← htot_eq, ← hmul_eq]
            exact (hψ_deg _).trans hdeg_r
          rw [hmul_eq, htot_eq]
          exact htot ⟨i, hi⟩ _ hdeg_ψ
        · have hsome : ∃ j₀ : Fin n, ρ.toFun i = some j₀ := by
            rw [Lemma4.mem_livePigeons_iff] at hi
            cases hopt : ρ.toFun i with
            | none => exact absurd hopt hi
            | some j₀ => exact ⟨j₀, rfl⟩
          rcases hsome with ⟨j₀, hj₀⟩
          have htot0 : ψ (Lemma4.applyPhpRestriction Fq ρ (Lemma4.phpPigeonTotality Fq i)) = 0 := by
            unfold Lemma4.phpPigeonTotality
            rw [map_sub, map_sub, map_one, map_one, map_sum, map_sum]
            have hterm : ∀ x : Fin n,
                ψ (Lemma4.applyPhpRestriction Fq ρ (MvPolynomial.X (i, x))) =
                  if x = j₀ then 1 else 0 := by
              intro x
              rw [hψ_var i x, hj₀]
              by_cases hx : j₀ = x
              · subst hx; simp
              · have hne' : x ≠ j₀ := Ne.symm hx
                simp [hx, hne', hi]
            simp_rw [hterm]
            simp
          rw [hmul_eq, htot0, zero_mul, map_zero]
      · rw [hmul_eq]
        have hba : ψ (Lemma4.applyPhpRestriction Fq ρ (Lemma4.phpBoolAxiom Fq p)) =
            ψ (Lemma4.applyPhpRestriction Fq ρ (MvPolynomial.X p)) ^ 2 -
              ψ (Lemma4.applyPhpRestriction Fq ρ (MvPolynomial.X p)) := by
          unfold Lemma4.phpBoolAxiom
          rw [map_sub, map_sub, map_pow, map_pow]
        rw [hba, hψ_var p.1 p.2]
        split_ifs
        · simp
        · exact hbool _ _
        · simp
        · simp
    | zero => simp
    | add x y _ _ ihx ihy => rw [map_add, map_add, ihx, ihy, add_zero]
    | smul a x _ ihx => rw [map_smul, map_smul, ihx, smul_eq_mul, mul_zero]

/-- **Constructive All-Degree Non-Vacuity for `Lemma4.PhpFiniteDesign`**:
Discharges `Nonempty (Lemma4.PhpFiniteDesign Fq d ρ)` for all `1 ≤ d` with `2 * d ≤ m + 1` over
every commutative ring `Fq` (extending `Lemma4.nonempty_phpFiniteDesign_degree2` from `d = 2` to
arbitrary `d ≥ 1`). -/
theorem nonempty_phpFiniteDesign_of_two_mul_le (Fq : Type) [CommRing Fq] {n m d : ℕ}
    (hd : 1 ≤ d) (hdm : 2 * d ≤ m + 1) (ρ : Lemma4.PhpRestriction n m) :
    Nonempty (Lemma4.PhpFiniteDesign Fq d ρ) := by
  have hm_pos : 1 ≤ m := by omega
  have hH_card : Fintype.card { j : Fin n // j ∈ Lemma4.liveHoles ρ } = m := by
    rw [Fintype.card_coe, Lemma4.card_liveHoles]
  have hneH : (Lemma4.liveHoles ρ).Nonempty :=
    Finset.card_pos.mp (by rw [Lemma4.card_liveHoles]; omega)
  rcases hneH with ⟨j₀, hj₀⟩
  rcases exists_octet_linearMap Fq { i : Fin (n + 1) // i ∈ Lemma4.livePigeons ρ }
      { j : Fin n // j ∈ Lemma4.liveHoles ρ } d hd (by rw [hH_card]; exact hdm) ⟨j₀, hj₀⟩ with
    ⟨Lsub, h1, _, hpcoll, hhcoll, hbool, htot⟩
  let ψ : MvPolynomial (Lemma4.PhpVar n) Fq →ₐ[Fq]
      MvPolynomial ({ i : Fin (n + 1) // i ∈ Lemma4.livePigeons ρ } ×
        { j : Fin n // j ∈ Lemma4.liveHoles ρ }) Fq :=
    MvPolynomial.aeval (onlyLivePhpVar Fq ρ)
  let Lfull := Lsub.comp ψ.toLinearMap
  exact ⟨⟨tableOfLinearMap d Lfull,
    isPhpRestrictedDesign_of_subLinearMap ρ Lsub h1 hpcoll hhcoll hbool htot⟩⟩

/-- **Single-Matched-Pair Basis Design in `Lemma4.PhpFiniteDesign`**:
When `1 ≤ d` and `2 * d ≤ m`, for any `i₀ ∈ livePigeons ρ` and `j₀ ≠ j₁ ∈ liveHoles ρ`, there
exists `D : Lemma4.PhpFiniteDesign Fq d ρ` whose column-`j₀` values on `livePigeons ρ` equal the
standard basis vector $e_{i_0}$ and whose column sums are independent of `i₀`. -/
theorem exists_basis_phpFiniteDesign (Fq : Type) [CommRing Fq] {n m d : ℕ}
    (hd : 1 ≤ d) (hdm : 2 * d ≤ m) (ρ : Lemma4.PhpRestriction n m)
    {i₀ : Fin (n + 1)} (hi₀ : i₀ ∈ Lemma4.livePigeons ρ)
    {j₀ j₁ : Fin n} (hj₀ : j₀ ∈ Lemma4.liveHoles ρ) (hj₁ : j₁ ∈ Lemma4.liveHoles ρ)
    (hj : j₀ ≠ j₁) :
    ∃ D : Lemma4.PhpFiniteDesign Fq d ρ,
      ∀ (i : Fin (n + 1)) (j : Fin n),
        i ∈ Lemma4.livePigeons ρ → j ∈ Lemma4.liveHoles ρ →
        Lemma4.phpFiniteDesignLinearMap D (MvPolynomial.X (i, j)) =
          if j = j₀ then (if i = i₀ then 1 else 0)
          else if j = j₁ then (if i = i₀ then 0 else 1)
          else 0 := by
  have hH_card : Fintype.card { j : Fin n // j ∈ Lemma4.liveHoles ρ } = m := by
    rw [Fintype.card_coe, Lemma4.card_liveHoles]
  rcases exists_basis_octet_linearMap Fq { i : Fin (n + 1) // i ∈ Lemma4.livePigeons ρ }
      { j : Fin n // j ∈ Lemma4.liveHoles ρ } d hd (by rw [hH_card]; exact hdm)
      ⟨i₀, hi₀⟩ ⟨j₀, hj₀⟩ ⟨j₁, hj₁⟩ (fun h => hj (congrArg Subtype.val h)) with
    ⟨Lsub, h1, hX, hpcoll, hhcoll, hbool, htot⟩
  let ψ : MvPolynomial (Lemma4.PhpVar n) Fq →ₐ[Fq]
      MvPolynomial ({ i : Fin (n + 1) // i ∈ Lemma4.livePigeons ρ } ×
        { j : Fin n // j ∈ Lemma4.liveHoles ρ }) Fq :=
    MvPolynomial.aeval (onlyLivePhpVar Fq ρ)
  let Lfull := Lsub.comp ψ.toLinearMap
  let D : Lemma4.PhpFiniteDesign Fq d ρ :=
    ⟨tableOfLinearMap d Lfull,
      isPhpRestrictedDesign_of_subLinearMap ρ Lsub h1 hpcoll hhcoll hbool htot⟩
  refine ⟨D, ?_⟩
  intro i j hi hj_mem
  dsimp [Lemma4.phpFiniteDesignLinearMap, D]
  have hdegX : (MvPolynomial.X (R := Fq) (i, j)).totalDegree ≤ d :=
    (totalDegree_X_le_one_ring (i, j)).trans hd
  rw [linearMapOfBoundedTable_tableOfLinearMap_eq Lfull hdegX]
  change Lsub (ψ (MvPolynomial.X (i, j))) = _
  dsimp [ψ]
  rw [MvPolynomial.aeval_X]
  dsimp [onlyLivePhpVar]
  simp only [hi, hj_mem, ↓reduceDIte, hX]
  by_cases h0 : j = j₀
  · subst h0
    by_cases h_i : i = i₀ <;> simp [h_i]
  · have h0' : (⟨j, hj_mem⟩ : { j // j ∈ Lemma4.liveHoles ρ }) ≠ ⟨j₀, hj₀⟩ :=
      fun h => h0 (congrArg Subtype.val h)
    by_cases h1_eq : j = j₁
    · subst h1_eq
      by_cases h_i : i = i₀ <;> simp [h0, h_i]
    · have h1' : (⟨j, hj_mem⟩ : { j // j ∈ Lemma4.liveHoles ρ }) ≠ ⟨j₁, hj₁⟩ :=
        fun h => h1_eq (congrArg Subtype.val h)
      simp [h0, h0', h1_eq, h1']

/-! ### Part 2: Hole-Deficit Identities and Adaptive Degree-`≤ 1` `Lemma4.PhpSearchTree` -/

/-- Column sum $S_j = \sum_{i \in [n + 1]} x_{ij}$. -/
noncomputable def holeColSum (Fq : Type) [CommRing Fq] {n : ℕ} (j : Fin n) :
    MvPolynomial (Lemma4.PhpVar n) Fq :=
  ∑ i : Fin (n + 1), MvPolynomial.X (i, j)

/-- Hole-deficit polynomial $\delta_j = S_j - 1 = (\sum_{i \in [n + 1]} x_{ij}) - 1$. -/
noncomputable def holeDeficit (Fq : Type) [CommRing Fq] {n : ℕ} (j : Fin n) :
    MvPolynomial (Lemma4.PhpVar n) Fq :=
  holeColSum Fq j - 1

/-- Weighted column probe $\sum_{i \in [n + 1]} w_i x_{ij}$. -/
noncomputable def weightedColPoly (Fq : Type) [CommRing Fq] {n : ℕ}
    (w : Fin (n + 1) → Fq) (j : Fin n) : MvPolynomial (Lemma4.PhpVar n) Fq :=
  ∑ i : Fin (n + 1), MvPolynomial.C (w i) * MvPolynomial.X (i, j)

lemma sum_holeDeficit_add_totality (Fq : Type) [CommRing Fq] (n : ℕ) :
    (∑ j : Fin n, holeDeficit Fq j) + (∑ i : Fin (n + 1), Lemma4.phpPigeonTotality Fq i) = 1 := by
  dsimp [holeDeficit, holeColSum, Lemma4.phpPigeonTotality]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
  simp

lemma phpPigeonTotality_mem_phpPcSubspace (Fq : Type) [CommRing Fq] {n d : ℕ}
    (hd : 1 ≤ d) (i : Fin (n + 1)) :
    Lemma4.phpPigeonTotality Fq i ∈ Lemma4.phpPcSubspace Fq n d := by
  refine Submodule.subset_span ?_
  refine ⟨Lemma4.phpPigeonTotality Fq i, Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)), 1, ?_, (one_mul _).symm⟩
  rw [one_mul]
  unfold Lemma4.phpPigeonTotality
  have hneg : (1 : MvPolynomial (Lemma4.PhpVar n) Fq) - ∑ j : Fin n, MvPolynomial.X (i, j) =
      1 + MvPolynomial.C (-1 : Fq) * ∑ j : Fin n, MvPolynomial.X (i, j) := by
    simp; ring
  rw [hneg]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  exact Finset.sup_le (fun j _ => (totalDegree_X_le_one_ring (i, j)).trans hd)

lemma design_eval_sum_holeDeficit {Fq : Type} [CommRing Fq] {n m d : ℕ}
    (hd : 1 ≤ d) (ρ : Lemma4.PhpRestriction n m)
    {L : MvPolynomial (Lemma4.PhpVar n) Fq →ₗ[Fq] Fq}
    (hDes : Lemma4.IsPhpRestrictedDesign d ρ L) :
    L (Lemma4.applyPhpRestriction Fq ρ (∑ j : Fin n, holeDeficit Fq j)) = 1 := by
  have htot_sum : L (Lemma4.applyPhpRestriction Fq ρ
      (∑ i : Fin (n + 1), Lemma4.phpPigeonTotality Fq i)) = 0 := by
    rw [map_sum, map_sum]
    exact Finset.sum_eq_zero (fun i _ =>
      hDes.2 _ ⟨Lemma4.phpPigeonTotality Fq i, phpPigeonTotality_mem_phpPcSubspace Fq hd i, rfl⟩)
  have h1 : L (Lemma4.applyPhpRestriction Fq ρ
      ((∑ j : Fin n, holeDeficit Fq j) + ∑ i : Fin (n + 1), Lemma4.phpPigeonTotality Fq i)) = 1 := by
    rw [sum_holeDeficit_add_totality, map_one, hDes.1]
  rw [map_add, map_add, htot_sum, add_zero] at h1
  exact h1

lemma applyPhpRestriction_X_of_liveHole (Fq : Type) [CommRing Fq] {n m : ℕ}
    (ρ : Lemma4.PhpRestriction n m) {j : Fin n} (hj : j ∈ Lemma4.liveHoles ρ)
    (i : Fin (n + 1)) :
    Lemma4.applyPhpRestriction Fq ρ (MvPolynomial.X (i, j)) =
      if i ∈ Lemma4.livePigeons ρ then MvPolynomial.X (i, j) else 0 := by
  dsimp [Lemma4.applyPhpRestriction]
  rw [MvPolynomial.aeval_X]
  unfold Lemma4.restrictedPhpVar
  have hns : ρ.toFun i ≠ some j := (Lemma4.mem_liveHoles_iff ρ j).mp hj i
  by_cases hi : i ∈ Lemma4.livePigeons ρ <;> simp [hns, hi, hj]

lemma applyPhpRestriction_holeDeficit_of_not_live (Fq : Type) [CommRing Fq] {n m : ℕ}
    (ρ : Lemma4.PhpRestriction n m) {j : Fin n} (hj : j ∉ Lemma4.liveHoles ρ) :
    Lemma4.applyPhpRestriction Fq ρ (holeDeficit Fq j) = 0 := by
  have hex : ∃ i₀ : Fin (n + 1), ρ.toFun i₀ = some j := by
    rw [Lemma4.mem_liveHoles_iff] at hj
    by_contra hnone
    exact hj (fun i hs => hnone ⟨i, hs⟩)
  rcases hex with ⟨i₀, hi₀⟩
  dsimp [holeDeficit, holeColSum]
  rw [map_sub, map_one, map_sum]
  have hterm : ∀ i : Fin (n + 1),
      Lemma4.applyPhpRestriction Fq ρ (MvPolynomial.X (i, j)) = if i = i₀ then 1 else 0 := by
    intro i
    dsimp [Lemma4.applyPhpRestriction]
    rw [MvPolynomial.aeval_X]
    unfold Lemma4.restrictedPhpVar
    by_cases h_eq : i = i₀
    · subst h_eq; simp [hi₀]
    · have hns : ρ.toFun i ≠ some j := fun hs => h_eq (ρ.injective' i i₀ j hs hi₀)
      simp [h_eq, hns, hj]
  simp_rw [hterm]
  simp

lemma eval_holeDeficit_of_liveHole {Fq : Type} [CommRing Fq] {n m : ℕ}
    (ρ : Lemma4.PhpRestriction n m) {j : Fin n} (hj : j ∈ Lemma4.liveHoles ρ)
    (L : MvPolynomial (Lemma4.PhpVar n) Fq →ₗ[Fq] Fq) :
    L (Lemma4.applyPhpRestriction Fq ρ (holeDeficit Fq j)) =
      (∑ i : { i // i ∈ Lemma4.livePigeons ρ }, L (MvPolynomial.X (i.1, j))) - L 1 := by
  dsimp [holeDeficit, holeColSum]
  rw [map_sub, map_one, map_sub, map_sum, map_sum]
  congr 1
  simp_rw [applyPhpRestriction_X_of_liveHole Fq ρ hj]
  have hterm : ∀ i : Fin (n + 1),
      L (if i ∈ Lemma4.livePigeons ρ then MvPolynomial.X (i, j) else 0) =
        if hi : i ∈ Lemma4.livePigeons ρ then L (MvPolynomial.X (i, j)) else 0 := by
    intro i; by_cases hi : i ∈ Lemma4.livePigeons ρ <;> simp [hi]
  simp_rw [hterm]
  exact sum_dite_mem_eq_sum_subtype (Lemma4.livePigeons ρ) (fun i => L (MvPolynomial.X (i.1, j)))

lemma eval_weightedColPoly_of_liveHole {Fq : Type} [CommRing Fq] {n m : ℕ}
    (ρ : Lemma4.PhpRestriction n m) {j : Fin n} (hj : j ∈ Lemma4.liveHoles ρ)
    (w : Fin (n + 1) → Fq) (L : MvPolynomial (Lemma4.PhpVar n) Fq →ₗ[Fq] Fq) :
    L (Lemma4.applyPhpRestriction Fq ρ (weightedColPoly Fq w j)) =
      ∑ i : { i // i ∈ Lemma4.livePigeons ρ }, w i.1 * L (MvPolynomial.X (i.1, j)) := by
  dsimp [weightedColPoly]
  rw [map_sum, map_sum]
  have hterm : ∀ i : Fin (n + 1),
      L (Lemma4.applyPhpRestriction Fq ρ (MvPolynomial.C (w i) * MvPolynomial.X (i, j))) =
        if hi : i ∈ Lemma4.livePigeons ρ then w i * L (MvPolynomial.X (i, j)) else 0 := by
    intro i
    have hC : Lemma4.applyPhpRestriction Fq ρ (MvPolynomial.C (w i)) = MvPolynomial.C (w i) := by
      simp [Lemma4.applyPhpRestriction]
    rw [map_mul, hC, applyPhpRestriction_X_of_liveHole Fq ρ hj i]
    by_cases hi : i ∈ Lemma4.livePigeons ρ
    · simp only [hi, ↓reduceIte, ↓reduceDIte]
      have hsmul : MvPolynomial.C (w i) * MvPolynomial.X (R := Fq) (i, j) =
          w i • MvPolynomial.X (i, j) := by
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
      rw [hsmul, map_smul, smul_eq_mul]
    · simp [hi]
  simp_rw [hterm]
  exact sum_dite_mem_eq_sum_subtype (Lemma4.livePigeons ρ)
    (fun i => w i.1 * L (MvPolynomial.X (i.1, j)))

/-- Phase 3: Uniform-depth weighted pigeon binary search on `[lo, hi) ⊆ [0, n + 1)`. -/
noncomputable def pigeonBisectTree {Fq : Type} [CommRing Fq] {n : ℕ}
    (jStar : Fin n) (w : Fin (n + 1) → Fq) (lo hi : ℕ) :
    ∀ (rem : ℕ), Lemma4.PhpSearchTree Fq n rem
  | 0 =>
      let iStar : Fin (n + 1) := ⟨if lo < n + 1 then lo else 0, by split_ifs <;> omega⟩
      .leaf (iStar, jStar)
  | rem + 1 =>
      if hi ≤ lo + 1 then
        .query 0 (fun _ => pigeonBisectTree jStar w lo hi rem)
      else
        let mid := (lo + hi) / 2
        .query
          (intervalFinSum (fun i : Fin (n + 1) => MvPolynomial.C (w i) * MvPolynomial.X (i, jStar))
            lo mid)
          (fun a =>
            if a ≠ 0 then pigeonBisectTree jStar w lo mid rem
            else pigeonBisectTree jStar w mid hi rem)

lemma evalPhpSearchTree_pigeonBisectTree_mem {Fq : Type} [CommRing Fq] {n m : ℕ}
    (ρ : Lemma4.PhpRestriction n m) (L : MvPolynomial (Lemma4.PhpVar n) Fq →ₗ[Fq] Fq)
    {jStar : Fin n} (hj : jStar ∈ Lemma4.liveHoles ρ) (w : Fin (n + 1) → Fq) :
    ∀ (rem lo hi : ℕ),
      lo < hi → hi ≤ n + 1 → hi - lo ≤ 2 ^ rem →
      L (Lemma4.applyPhpRestriction Fq ρ
        (intervalFinSum (fun i : Fin (n + 1) => MvPolynomial.C (w i) * MvPolynomial.X (i, jStar))
          lo hi)) ≠ 0 →
      (Lemma4.evalPhpSearchTree ρ L (pigeonBisectTree jStar w lo hi rem)).1 ∈
          Lemma4.livePigeons ρ ∧
        (Lemma4.evalPhpSearchTree ρ L (pigeonBisectTree jStar w lo hi rem)).2 ∈
          Lemma4.liveHoles ρ
  | 0, lo, hi, hlt, hhi, hpow, hne => by
      have hhi_eq : hi = lo + 1 := by simp at hpow; omega
      have hlo_lt : lo < n + 1 := by omega
      dsimp [pigeonBisectTree, Lemma4.evalPhpSearchTree]
      simp only [hlo_lt, ↓reduceIte]
      refine ⟨?_, hj⟩
      rw [hhi_eq, intervalFinSum_singleton _ hlo_lt] at hne
      by_contra hnot_live
      have hX0 : Lemma4.applyPhpRestriction Fq ρ (MvPolynomial.X (⟨lo, hlo_lt⟩, jStar)) = 0 := by
        rw [applyPhpRestriction_X_of_liveHole Fq ρ hj]; simp [hnot_live]
      rw [map_mul, hX0, mul_zero, map_zero] at hne
      exact hne rfl
  | rem + 1, lo, hi, hlt, hhi, hpow, hne => by
      dsimp [pigeonBisectTree]
      by_cases hsingle : hi ≤ lo + 1
      · simp only [hsingle, ↓reduceIte, Lemma4.evalPhpSearchTree]
        refine evalPhpSearchTree_pigeonBisectTree_mem ρ L hj w rem lo hi hlt hhi ?_ hne
        have : 1 ≤ 2 ^ rem := Nat.one_le_two_pow
        omega
      · simp only [hsingle, ↓reduceIte, Lemma4.evalPhpSearchTree]
        let mid := (lo + hi) / 2
        have h1 : lo < mid := by omega
        have h2 : mid < hi := by omega
        have hpow1 : mid - lo ≤ 2 ^ rem := by rw [pow_succ] at hpow; omega
        have hpow2 : hi - mid ≤ 2 ^ rem := by rw [pow_succ] at hpow; omega
        let f := fun i : Fin (n + 1) => MvPolynomial.C (w i) * MvPolynomial.X (i, jStar)
        by_cases ha0 : L (Lemma4.applyPhpRestriction Fq ρ
            (intervalFinSum (fun i : Fin (n + 1) => MvPolynomial.C (w i) * MvPolynomial.X (i, jStar))
              lo ((lo + hi) / 2))) = 0
        · simp only [ha0, not_true_eq_false, ↓reduceIte]
          have hne_r : L (Lemma4.applyPhpRestriction Fq ρ (intervalFinSum f mid hi)) ≠ 0 := by
            have hsplit := intervalFinSum_split f (le_of_lt h1) (le_of_lt h2)
            rw [hsplit, map_add, map_add] at hne
            change L (Lemma4.applyPhpRestriction Fq ρ
                (intervalFinSum (fun i : Fin (n + 1) =>
                  MvPolynomial.C (w i) * MvPolynomial.X (i, jStar)) lo ((lo + hi) / 2))) +
              L (Lemma4.applyPhpRestriction Fq ρ (intervalFinSum f mid hi)) ≠ 0 at hne
            rw [ha0, zero_add] at hne
            exact hne
          exact evalPhpSearchTree_pigeonBisectTree_mem ρ L hj w rem mid hi h2 hhi hpow2 hne_r
        · simp only [ha0, not_false_eq_true, ↓reduceIte]
          exact evalPhpSearchTree_pigeonBisectTree_mem ρ L hj w rem lo mid h1 (by omega) hpow1 ha0

/-- Phase 2: Sequential linear probes `A 0, ..., A (t - 1)` on column `jStar`, transitioning to
`pigeonBisectTree` on the first nonzero response and padding with `0` queries after index `t`. -/
noncomputable def probePhaseTree {Fq : Type} [CommRing Fq] {n t : ℕ} (hn : 1 ≤ n)
    (A : Fin t → Fin (n + 1) → Fq) (jStar : Fin n) (idx : ℕ) :
    ∀ (rem : ℕ), Lemma4.PhpSearchTree Fq n rem
  | 0 => .leaf (⟨0, by omega⟩, jStar)
  | rem + 1 =>
      if hidx : idx < t then
        .query (weightedColPoly Fq (A ⟨idx, hidx⟩) jStar) (fun a =>
          if a ≠ 0 then
            pigeonBisectTree jStar (A ⟨idx, hidx⟩) 0 (n + 1) rem
          else
            probePhaseTree hn A jStar (idx + 1) rem)
      else
        .query 0 (fun _ => probePhaseTree hn A jStar idx rem)

lemma probePhaseTree_mem_of_exists_nonzero {Fq : Type} [CommRing Fq] {n m t : ℕ}
    (hn : 1 ≤ n) (ρ : Lemma4.PhpRestriction n m)
    (L : MvPolynomial (Lemma4.PhpVar n) Fq →ₗ[Fq] Fq)
    {jStar : Fin n} (hj : jStar ∈ Lemma4.liveHoles ρ)
    (A : Fin t → Fin (n + 1) → Fq) :
    ∀ (rem idx : ℕ),
      (t - idx) + Nat.clog 2 (n + 1) ≤ rem →
      (∃ r : Fin t, idx ≤ r.1 ∧
        L (Lemma4.applyPhpRestriction Fq ρ (weightedColPoly Fq (A r) jStar)) ≠ 0) →
      (Lemma4.evalPhpSearchTree ρ L (probePhaseTree hn A jStar idx rem)).1 ∈
          Lemma4.livePigeons ρ ∧
        (Lemma4.evalPhpSearchTree ρ L (probePhaseTree hn A jStar idx rem)).2 ∈
          Lemma4.liveHoles ρ
  | 0, idx, hrem, ⟨r, hle, _⟩ => by
      have : 1 ≤ t - idx := by omega
      omega
  | rem + 1, idx, hrem, hex => by
      rcases hex with ⟨r, hle, hr_ne⟩
      have hidx : idx < t := lt_of_le_of_lt hle r.2
      dsimp [probePhaseTree]
      simp only [hidx, ↓reduceDIte, Lemma4.evalPhpSearchTree]
      by_cases ha0 : L (Lemma4.applyPhpRestriction Fq ρ
          (weightedColPoly Fq (A ⟨idx, hidx⟩) jStar)) = 0
      · simp only [ha0, not_true_eq_false, ↓reduceIte]
        have hr_gt : idx + 1 ≤ r.1 := by
          by_cases heq : r.1 = idx
          · exfalso
            have hr_eq : r = ⟨idx, hidx⟩ := Fin.ext heq
            rw [← hr_eq] at ha0
            exact hr_ne ha0
          · omega
        exact probePhaseTree_mem_of_exists_nonzero hn ρ L hj A rem (idx + 1)
          (by omega) ⟨r, hr_gt, hr_ne⟩
      · simp only [ha0, not_false_eq_true, ↓reduceIte]
        have hk2 : Nat.clog 2 (n + 1) ≤ rem := by omega
        have hpow : (n + 1) - 0 ≤ 2 ^ rem :=
          (Nat.le_pow_clog (by norm_num : 1 < 2) (n + 1)).trans
            (Nat.pow_le_pow_right (by norm_num) hk2)
        refine evalPhpSearchTree_pigeonBisectTree_mem ρ L hj (A ⟨idx, hidx⟩) rem 0 (n + 1)
          (by omega) (le_refl _) hpow ?_
        rw [intervalFinSum_full]
        exact ha0

lemma evalPhpTreePath_probePhaseTree_of_ge {Fq : Type} [CommRing Fq] {n m t : ℕ}
    (hn : 1 ≤ n) (ρ : Lemma4.PhpRestriction n m)
    (L : MvPolynomial (Lemma4.PhpVar n) Fq →ₗ[Fq] Fq)
    (jStar : Fin n) (A : Fin t → Fin (n + 1) → Fq) {idx : ℕ} (hge : ¬ idx < t) :
    ∀ (rem : ℕ) (s : Fin rem),
      Lemma4.evalPhpTreePath ρ L (probePhaseTree hn A jStar idx rem) s = 0
  | 0, s => s.elim0
  | rem + 1, s => by
      dsimp [probePhaseTree]
      refine Fin.cases ?_ (fun s' => ?_) s
      · simp [hge, Lemma4.evalPhpTreePath]
      · simp only [hge, ↓reduceDIte, Lemma4.evalPhpTreePath, Fin.cons_succ]
        exact evalPhpTreePath_probePhaseTree_of_ge hn ρ L jStar A hge rem s'

lemma evalPhpTreePath_probePhaseTree_eq_zero_of_errs {Fq : Type} [CommRing Fq] {n m t : ℕ}
    (hn : 1 ≤ n) (ρ : Lemma4.PhpRestriction n m)
    (L : MvPolynomial (Lemma4.PhpVar n) Fq →ₗ[Fq] Fq)
    {jStar : Fin n} (hj : jStar ∈ Lemma4.liveHoles ρ)
    (A : Fin t → Fin (n + 1) → Fq) :
    ∀ (rem idx : ℕ),
      (t - idx) + Nat.clog 2 (n + 1) ≤ rem →
      Lemma4.phpTreeErrsOn ρ L (probePhaseTree hn A jStar idx rem) →
      ∀ (s : Fin rem), Lemma4.evalPhpTreePath ρ L (probePhaseTree hn A jStar idx rem) s = 0
  | 0, _, _, _, s => s.elim0
  | rem + 1, idx, hrem, herr, s => by
      by_cases hidx : idx < t
      · dsimp [Lemma4.phpTreeErrsOn, probePhaseTree] at herr ⊢
        simp only [hidx, ↓reduceDIte, Lemma4.evalPhpSearchTree] at herr
        have ha0 : L (Lemma4.applyPhpRestriction Fq ρ
            (weightedColPoly Fq (A ⟨idx, hidx⟩) jStar)) = 0 := by
          by_contra ha
          have hite :
              (if L (Lemma4.applyPhpRestriction Fq ρ
                  (weightedColPoly Fq (A ⟨idx, hidx⟩) jStar)) ≠ 0 then
                pigeonBisectTree jStar (A ⟨idx, hidx⟩) 0 (n + 1) rem
              else
                probePhaseTree hn A jStar (idx + 1) rem) =
              pigeonBisectTree jStar (A ⟨idx, hidx⟩) 0 (n + 1) rem := by
            split_ifs with h <;> [rfl; exact absurd ha h]
          rw [hite] at herr
          have hk2 : Nat.clog 2 (n + 1) ≤ rem := by omega
          have hpow : (n + 1) - 0 ≤ 2 ^ rem :=
            (Nat.le_pow_clog (by norm_num : 1 < 2) (n + 1)).trans
              (Nat.pow_le_pow_right (by norm_num) hk2)
          have hmem := evalPhpSearchTree_pigeonBisectTree_mem ρ L hj (A ⟨idx, hidx⟩) rem 0 (n + 1)
            (by omega) (le_refl _) hpow (by rw [intervalFinSum_full]; exact ha)
          exact herr hmem
        have hite0 :
            (if L (Lemma4.applyPhpRestriction Fq ρ
                (weightedColPoly Fq (A ⟨idx, hidx⟩) jStar)) ≠ 0 then
              pigeonBisectTree jStar (A ⟨idx, hidx⟩) 0 (n + 1) rem
            else
              probePhaseTree hn A jStar (idx + 1) rem) =
            probePhaseTree hn A jStar (idx + 1) rem := by
          split_ifs with h <;> [exact absurd ha0 h; rfl]
        rw [hite0] at herr
        refine Fin.cases ?_ (fun s' => ?_) s
        · simp [hidx, Lemma4.evalPhpTreePath, ha0]
        · simp only [hidx, ↓reduceDIte, Lemma4.evalPhpTreePath, Fin.cons_succ]
          rw [hite0]
          exact evalPhpTreePath_probePhaseTree_eq_zero_of_errs hn ρ L hj A rem (idx + 1)
            (by omega) herr s'
      · exact evalPhpTreePath_probePhaseTree_of_ge hn ρ L jStar A hidx (rem + 1) s

/-- Phase 1 deterministic outcome `(jStar, sStar)` traced on a linear functional `L`. -/
noncomputable def holeBisectOutcome {Fq : Type} [CommRing Fq] {n : ℕ} (hn : 1 ≤ n)
    (evalPoly : MvPolynomial (Lemma4.PhpVar n) Fq → Fq) (lo hi : ℕ) (curVal : Fq) :
    ℕ → Fin n × Fq
  | 0 => (⟨if lo < n then lo else 0, by split_ifs <;> omega⟩, curVal)
  | fuel + 1 =>
      if hi ≤ lo + 1 then
        holeBisectOutcome hn evalPoly lo hi curVal fuel
      else
        let mid := (lo + hi) / 2
        let a := evalPoly (intervalFinSum (holeDeficit Fq) lo mid)
        if a ≠ 0 then holeBisectOutcome hn evalPoly lo mid a fuel
        else holeBisectOutcome hn evalPoly mid hi curVal fuel

/-- Phase 1 + Phase 2 + Phase 3 adaptive tree of exact uniform depth `rest + fuel`. -/
noncomputable def holeBisectTree {Fq : Type} [CommRing Fq] {n t : ℕ} (hn : 1 ≤ n)
    (A : Fin t → Fin (n + 1) → Fq) (rest lo hi : ℕ) (curVal : Fq) :
    ∀ (fuel : ℕ), Lemma4.PhpSearchTree Fq n (rest + fuel)
  | 0 =>
      let jStar : Fin n := ⟨if lo < n then lo else 0, by split_ifs <;> omega⟩
      if 1 + curVal ≠ 0 then
        pigeonBisectTree jStar (fun _ => 1) 0 (n + 1) rest
      else
        probePhaseTree hn A jStar 0 rest
  | fuel + 1 =>
      if hi ≤ lo + 1 then
        .query 0 (fun _ => holeBisectTree hn A rest lo hi curVal fuel)
      else
        let mid := (lo + hi) / 2
        .query (intervalFinSum (holeDeficit Fq) lo mid) (fun a =>
          if a ≠ 0 then holeBisectTree hn A rest lo mid a fuel
          else holeBisectTree hn A rest mid hi curVal fuel)

lemma holeBisectOutcome_invariant {Fq : Type} [CommRing Fq] {n m : ℕ}
    (hn : 1 ≤ n) (ρ : Lemma4.PhpRestriction n m)
    (L : MvPolynomial (Lemma4.PhpVar n) Fq →ₗ[Fq] Fq) :
    ∀ (fuel lo hi : ℕ) (curVal : Fq),
      lo < hi → hi ≤ n → hi - lo ≤ 2 ^ fuel →
      curVal ≠ 0 →
      L (Lemma4.applyPhpRestriction Fq ρ (intervalFinSum (holeDeficit Fq) lo hi)) = curVal →
      let out := holeBisectOutcome hn (fun g => L (Lemma4.applyPhpRestriction Fq ρ g))
        lo hi curVal fuel
      out.1 ∈ Lemma4.liveHoles ρ ∧
      out.2 ≠ 0 ∧
      L (Lemma4.applyPhpRestriction Fq ρ (holeDeficit Fq out.1)) = out.2
  | 0, lo, hi, curVal, hlt, hhi, hpow, hcur, heval => by
      have hhi_eq : hi = lo + 1 := by simp at hpow; omega
      have hlo_lt : lo < n := by omega
      dsimp [holeBisectOutcome]
      simp only [hlo_lt, ↓reduceIte]
      rw [hhi_eq, intervalFinSum_singleton _ hlo_lt] at heval
      refine ⟨?_, hcur, heval⟩
      by_contra hnot_live
      rw [applyPhpRestriction_holeDeficit_of_not_live Fq ρ hnot_live, map_zero] at heval
      exact hcur heval.symm
  | fuel + 1, lo, hi, curVal, hlt, hhi, hpow, hcur, heval => by
      dsimp [holeBisectOutcome]
      by_cases hsingle : hi ≤ lo + 1
      · simp only [hsingle, ↓reduceIte]
        refine holeBisectOutcome_invariant hn ρ L fuel lo hi curVal hlt hhi ?_ hcur heval
        have : 1 ≤ 2 ^ fuel := Nat.one_le_two_pow
        omega
      · simp only [hsingle, ↓reduceIte]
        let mid := (lo + hi) / 2
        have h1 : lo < mid := by omega
        have h2 : mid < hi := by omega
        have hpow1 : mid - lo ≤ 2 ^ fuel := by rw [pow_succ] at hpow; omega
        have hpow2 : hi - mid ≤ 2 ^ fuel := by rw [pow_succ] at hpow; omega
        by_cases ha0 : L (Lemma4.applyPhpRestriction Fq ρ
            (intervalFinSum (holeDeficit Fq) lo ((lo + hi) / 2))) = 0
        · simp only [ha0, not_true_eq_false, ↓reduceIte]
          have heval2 : L (Lemma4.applyPhpRestriction Fq ρ
              (intervalFinSum (holeDeficit Fq) mid hi)) = curVal := by
            have hsplit := intervalFinSum_split (holeDeficit Fq (n := n))
              (le_of_lt h1) (le_of_lt h2)
            rw [hsplit, map_add, map_add] at heval
            change L (Lemma4.applyPhpRestriction Fq ρ
                (intervalFinSum (holeDeficit Fq) lo ((lo + hi) / 2))) +
              L (Lemma4.applyPhpRestriction Fq ρ
                (intervalFinSum (holeDeficit Fq) mid hi)) = curVal at heval
            rw [ha0, zero_add] at heval
            exact heval
          exact holeBisectOutcome_invariant hn ρ L fuel mid hi curVal h2 hhi hpow2 hcur heval2
        · simp only [ha0, not_false_eq_true, ↓reduceIte]
          exact holeBisectOutcome_invariant hn ρ L fuel lo mid _ h1 (by omega) hpow1 ha0 rfl

lemma holeBisectOutcome_congr {Fq : Type} [CommRing Fq] {n : ℕ} (hn : 1 ≤ n)
    (e₁ e₂ : MvPolynomial (Lemma4.PhpVar n) Fq → Fq)
    (hadd₁ : ∀ a b, e₁ (a + b) = e₁ a + e₁ b) (h0₁ : e₁ 0 = 0)
    (hadd₂ : ∀ a b, e₂ (a + b) = e₂ a + e₂ b) (h0₂ : e₂ 0 = 0)
    (heq : ∀ j : Fin n, e₁ (holeDeficit Fq j) = e₂ (holeDeficit Fq j)) :
    ∀ (fuel lo hi : ℕ) (curVal : Fq),
      holeBisectOutcome hn e₁ lo hi curVal fuel = holeBisectOutcome hn e₂ lo hi curVal fuel := by
  have hint : ∀ lo hi : ℕ,
      e₁ (intervalFinSum (holeDeficit Fq (n := n)) lo hi) =
        e₂ (intervalFinSum (holeDeficit Fq (n := n)) lo hi) := by
    intro lo hi
    unfold intervalFinSum
    have hsum : ∀ (s : Finset (Fin n)),
        e₁ (∑ idx ∈ s, if lo ≤ idx.1 ∧ idx.1 < hi then holeDeficit Fq idx else 0) =
          e₂ (∑ idx ∈ s, if lo ≤ idx.1 ∧ idx.1 < hi then holeDeficit Fq idx else 0) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp [h0₁, h0₂]
      | cons j s hj ih =>
        rw [Finset.sum_cons, hadd₁, hadd₂, ih]
        by_cases hcond : lo ≤ j.1 ∧ j.1 < hi <;> simp [hcond, heq, h0₁, h0₂]
    exact hsum Finset.univ
  intro fuel
  induction fuel with
  | zero => intro lo hi curVal; rfl
  | succ fuel ih =>
      intro lo hi curVal
      dsimp [holeBisectOutcome]
      by_cases hsingle : hi ≤ lo + 1
      · simp [hsingle, ih]
      · simp only [hsingle, ↓reduceIte, hint]
        split_ifs <;> exact ih _ _ _

lemma evalPhpSearchTree_holeBisectTree_eq {Fq : Type} [CommRing Fq] {n m t : ℕ}
    (hn : 1 ≤ n) (ρ : Lemma4.PhpRestriction n m)
    (L : MvPolynomial (Lemma4.PhpVar n) Fq →ₗ[Fq] Fq)
    (A : Fin t → Fin (n + 1) → Fq) (rest : ℕ) :
    ∀ (fuel lo hi : ℕ) (curVal : Fq),
      let out := holeBisectOutcome hn (fun g => L (Lemma4.applyPhpRestriction Fq ρ g))
        lo hi curVal fuel
      Lemma4.evalPhpSearchTree ρ L (holeBisectTree hn A rest lo hi curVal fuel) =
        Lemma4.evalPhpSearchTree ρ L
          (if 1 + out.2 ≠ 0 then
            pigeonBisectTree out.1 (fun _ => 1) 0 (n + 1) rest
          else
            probePhaseTree hn A out.1 0 rest)
  | 0, lo, hi, curVal => rfl
  | fuel + 1, lo, hi, curVal => by
      dsimp [holeBisectTree, holeBisectOutcome]
      by_cases hsingle : hi ≤ lo + 1
      · simp only [hsingle, ↓reduceIte, Lemma4.evalPhpSearchTree]
        exact evalPhpSearchTree_holeBisectTree_eq hn ρ L A rest fuel lo hi curVal
      · simp only [hsingle, ↓reduceIte, Lemma4.evalPhpSearchTree]
        by_cases ha0 : L (Lemma4.applyPhpRestriction Fq ρ
            (intervalFinSum (holeDeficit Fq) lo ((lo + hi) / 2))) = 0
        · simp only [ha0, not_true_eq_false, ↓reduceIte]
          exact evalPhpSearchTree_holeBisectTree_eq hn ρ L A rest fuel ((lo + hi) / 2) hi curVal
        · simp only [ha0, not_false_eq_true, ↓reduceIte]
          exact evalPhpSearchTree_holeBisectTree_eq hn ρ L A rest fuel lo ((lo + hi) / 2) _

lemma evalPhpTreePath_holeBisectTree_tail_eq {Fq : Type} [CommRing Fq] {n m t : ℕ}
    (hn : 1 ≤ n) (ρ : Lemma4.PhpRestriction n m)
    (L : MvPolynomial (Lemma4.PhpVar n) Fq →ₗ[Fq] Fq)
    (A : Fin t → Fin (n + 1) → Fq) (rest : ℕ) :
    ∀ (fuel lo hi : ℕ) (curVal : Fq) (s : Fin rest),
      let out := holeBisectOutcome hn (fun g => L (Lemma4.applyPhpRestriction Fq ρ g))
        lo hi curVal fuel
      Lemma4.evalPhpTreePath ρ L (holeBisectTree hn A rest lo hi curVal fuel)
        ⟨fuel + s.1, by omega⟩ =
        Lemma4.evalPhpTreePath ρ L
          (if 1 + out.2 ≠ 0 then
            pigeonBisectTree out.1 (fun _ => 1) 0 (n + 1) rest
          else
            probePhaseTree hn A out.1 0 rest) s
  | 0, lo, hi, curVal, s => by
      dsimp [holeBisectTree, holeBisectOutcome]
      congr 1
      exact Fin.ext (by simp)
  | fuel + 1, lo, hi, curVal, s => by
      have hidx_eq : (⟨(fuel + 1) + s.1, by omega⟩ : Fin ((rest + fuel) + 1)) =
          (⟨fuel + s.1, by omega⟩ : Fin (rest + fuel)).succ :=
        Fin.ext (by dsimp; omega)
      dsimp [holeBisectTree, holeBisectOutcome]
      by_cases hsingle : hi ≤ lo + 1
      · simp only [hsingle, ↓reduceIte, Lemma4.evalPhpTreePath]
        rw [hidx_eq, Fin.cons_succ]
        exact evalPhpTreePath_holeBisectTree_tail_eq hn ρ L A rest fuel lo hi curVal s
      · simp only [hsingle, ↓reduceIte, Lemma4.evalPhpTreePath]
        rw [hidx_eq, Fin.cons_succ]
        by_cases ha0 : L (Lemma4.applyPhpRestriction Fq ρ
            (intervalFinSum (holeDeficit Fq) lo ((lo + hi) / 2))) = 0
        · simp only [ha0, not_true_eq_false, ↓reduceIte]
          exact evalPhpTreePath_holeBisectTree_tail_eq hn ρ L A rest fuel ((lo + hi) / 2) hi curVal s
        · simp only [ha0, not_false_eq_true, ↓reduceIte]
          exact evalPhpTreePath_holeBisectTree_tail_eq hn ρ L A rest fuel lo ((lo + hi) / 2) _ s

/-! ### Part 3: Lemma 5.1 Design-Sampling Error and Uniform-Path Equation (3) Bounds -/

private lemma phpTreeErrsOn_holeBisectTree_imp {Fq : Type} [Field Fq] {n m d t : ℕ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (ρ : Lemma4.PhpRestriction n m)
    {L : MvPolynomial (Lemma4.PhpVar n) Fq →ₗ[Fq] Fq}
    (hDes : Lemma4.IsPhpRestrictedDesign d ρ L)
    (A : Fin t → Fin (n + 1) → Fq) {rest : ℕ} (hrest : t + Nat.clog 2 (n + 1) ≤ rest)
    (herr : Lemma4.phpTreeErrsOn ρ L (holeBisectTree hn A rest 0 n 1 (Nat.clog 2 n))) :
    let out := holeBisectOutcome hn (fun g => L (Lemma4.applyPhpRestriction Fq ρ g))
      0 n 1 (Nat.clog 2 n)
    out.1 ∈ Lemma4.liveHoles ρ ∧
    out.2 = -1 ∧
    (∀ r : Fin t,
      ∑ i : { i // i ∈ Lemma4.livePigeons ρ }, A r i.1 * L (MvPolynomial.X (i.1, out.1)) = 0) ∧
    (∀ s : Fin rest,
      Lemma4.evalPhpTreePath ρ L (holeBisectTree hn A rest 0 n 1 (Nat.clog 2 n))
        ⟨Nat.clog 2 n + s.1, by omega⟩ = 0) := by
  have hpow1 : n - 0 ≤ 2 ^ (Nat.clog 2 n) := by
    simpa using Nat.le_pow_clog (by norm_num : 1 < 2) n
  have heval_full : L (Lemma4.applyPhpRestriction Fq ρ
      (intervalFinSum (holeDeficit Fq) 0 n)) = 1 := by
    rw [intervalFinSum_full]
    exact design_eval_sum_holeDeficit hd ρ hDes
  have hinv := holeBisectOutcome_invariant hn ρ L (Nat.clog 2 n) 0 n 1
    (by omega) (le_refl _) hpow1 one_ne_zero heval_full
  let out := holeBisectOutcome hn (fun g => L (Lemma4.applyPhpRestriction Fq ρ g))
    0 n 1 (Nat.clog 2 n)
  rcases hinv with ⟨hout_live, _, hout_eval⟩
  have htree_eq :
      Lemma4.evalPhpSearchTree ρ L (holeBisectTree hn A rest 0 n 1 (Nat.clog 2 n)) =
        Lemma4.evalPhpSearchTree ρ L
          (if 1 + out.2 ≠ 0 then pigeonBisectTree out.1 (fun _ => 1) 0 (n + 1) rest
           else probePhaseTree hn A out.1 0 rest) :=
    evalPhpSearchTree_holeBisectTree_eq hn ρ L A rest (Nat.clog 2 n) 0 n 1
  have herr' : Lemma4.phpTreeErrsOn ρ L
      (if 1 + out.2 ≠ 0 then pigeonBisectTree out.1 (fun _ => 1) 0 (n + 1) rest
       else probePhaseTree hn A out.1 0 rest) := by
    dsimp [Lemma4.phpTreeErrsOn] at herr ⊢
    rw [← htree_eq]
    exact herr
  have h1add0 : 1 + out.2 = 0 := by
    by_contra hne0
    have hite_pos :
        (if 1 + out.2 ≠ 0 then pigeonBisectTree out.1 (fun _ => 1) 0 (n + 1) rest
         else probePhaseTree hn A out.1 0 rest) =
        pigeonBisectTree out.1 (fun _ => 1) 0 (n + 1) rest := by
      split_ifs with h <;> [rfl; exact absurd hne0 h]
    rw [hite_pos] at herr'
    have hk2 : Nat.clog 2 (n + 1) ≤ rest := by omega
    have hpow2 : (n + 1) - 0 ≤ 2 ^ rest :=
      (Nat.le_pow_clog (by norm_num : 1 < 2) (n + 1)).trans
        (Nat.pow_le_pow_right (by norm_num) hk2)
    have hcol_ne : L (Lemma4.applyPhpRestriction Fq ρ
        (intervalFinSum (fun i : Fin (n + 1) =>
          MvPolynomial.C (1 : Fq) * MvPolynomial.X (i, out.1)) 0 (n + 1))) ≠ 0 := by
      rw [intervalFinSum_full]
      have h1mul : ∀ i : Fin (n + 1),
          MvPolynomial.C (1 : Fq) * MvPolynomial.X (i, out.1) = MvPolynomial.X (i, out.1) := by
        intro i; simp
      simp_rw [h1mul]
      change L (Lemma4.applyPhpRestriction Fq ρ (holeColSum Fq out.1)) ≠ 0
      have hdef : holeColSum Fq out.1 = 1 + holeDeficit Fq out.1 := by
        dsimp [holeDeficit]; ring
      rw [hdef, map_add, map_one, map_add, hDes.1, hout_eval]
      exact hne0
    exact herr' (evalPhpSearchTree_pigeonBisectTree_mem ρ L hout_live (fun _ => 1) rest
      0 (n + 1) (by omega) (le_refl _) hpow2 hcol_ne)
  have hout2 : out.2 = -1 := by
    have : out.2 + 1 = 0 := by rw [add_comm]; exact h1add0
    exact eq_neg_of_add_eq_zero_left this
  have hite_neg :
      (if 1 + out.2 ≠ 0 then pigeonBisectTree out.1 (fun _ => 1) 0 (n + 1) rest
       else probePhaseTree hn A out.1 0 rest) =
      probePhaseTree hn A out.1 0 rest := by
    split_ifs with h <;> [exact absurd h1add0 h; rfl]
  rw [hite_neg] at herr'
  have hall_probes0 : ∀ r : Fin t,
      ∑ i : { i // i ∈ Lemma4.livePigeons ρ }, A r i.1 * L (MvPolynomial.X (i.1, out.1)) = 0 := by
    intro r
    rw [← eval_weightedColPoly_of_liveHole ρ hout_live (A r) L]
    by_contra hr_ne
    exact herr' (probePhaseTree_mem_of_exists_nonzero hn ρ L hout_live A rest 0
      (by omega) ⟨r, Nat.zero_le _, hr_ne⟩)
  refine ⟨hout_live, hout2, hall_probes0, ?_⟩
  intro s
  have hpath_eq :
      Lemma4.evalPhpTreePath ρ L (holeBisectTree hn A rest 0 n 1 (Nat.clog 2 n))
        ⟨Nat.clog 2 n + s.1, by omega⟩ =
        Lemma4.evalPhpTreePath ρ L
          (if 1 + out.2 ≠ 0 then pigeonBisectTree out.1 (fun _ => 1) 0 (n + 1) rest
           else probePhaseTree hn A out.1 0 rest) s :=
    evalPhpTreePath_holeBisectTree_tail_eq hn ρ L A rest (Nat.clog 2 n) 0 n 1 s
  rw [hpath_eq, hite_neg]
  exact evalPhpTreePath_probePhaseTree_eq_zero_of_errs hn ρ L hout_live A rest 0
    (by omega) herr' s

private lemma per_rho_hole_err_card_mul
    {Fq : Type} [Field Fq] [Fintype Fq]
    {α_tab : Type} [AddCommGroup α_tab] [Module Fq α_tab] [Fintype α_tab]
    {n m d t : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hdm : 2 * d ≤ m) (hmn : m ≤ n)
    (ρ : Lemma4.PhpRestriction n m)
    (A : Fin t → Fin (n + 1) → Fq)
    (L_of : α_tab →ₗ[Fq] (MvPolynomial (Lemma4.PhpVar n) Fq →ₗ[Fq] Fq))
    (tabOf : Lemma4.PhpFiniteDesign Fq d ρ → α_tab)
    (htab_inj : Function.Injective tabOf)
    (hL_tab : ∀ D : Lemma4.PhpFiniteDesign Fq d ρ,
      L_of (tabOf D) = Lemma4.phpFiniteDesignLinearMap D)
    (hmk_D : ∀ w : α_tab, Lemma4.IsPhpRestrictedDesign d ρ (L_of w) →
      ∃ D : Lemma4.PhpFiniteDesign Fq d ρ, tabOf D = w)
    {j₀ : Fin n} (hj₀ : j₀ ∈ Lemma4.liveHoles ρ) :
    let outOf (D : Lemma4.PhpFiniteDesign Fq d ρ) : Fin n × Fq :=
      holeBisectOutcome hn (fun g => Lemma4.phpFiniteDesignLinearMap D
        (Lemma4.applyPhpRestriction Fq ρ g)) 0 n 1 (Nat.clog 2 n)
    let F_hole : Finset (Lemma4.PhpFiniteDesign Fq d ρ) :=
      Finset.univ.filter (fun D => (outOf D).1 = j₀ ∧ (outOf D).2 = -1)
    let Pzero : ({ i : Fin (n + 1) // i ∈ Lemma4.livePigeons ρ } → Fq) → Prop := fun x =>
      ∀ r : Fin t, (∑ i : { i // i ∈ Lemma4.livePigeons ρ }, A r i.1 * x i) = 0
    let E_hole : Finset (Lemma4.PhpFiniteDesign Fq d ρ) :=
      F_hole.filter (fun D => Pzero (fun i =>
        Lemma4.phpFiniteDesignLinearMap D (MvPolynomial.X (i.1, j₀))))
    E_hole.card * (Fintype.card Fq) ^ m =
      Fintype.card (LinearMap.ker (probeEvalMap Fq A (Lemma4.livePigeons ρ))) *
        F_hole.card := by
  intro outOf F_hole Pzero E_hole
  let V₀ := zeroSumSubmodule Fq (Lemma4.livePigeons ρ)
  let H_p := { i : Fin (n + 1) // i ∈ Lemma4.livePigeons ρ } → Fq
  let W_grp : AddSubgroup H_p := V₀.toAddSubgroup
  have hcardW : Fintype.card W_grp = (Fintype.card Fq) ^ m := by
    have heqW : W_grp ≃ V₀ :=
      { toFun := fun w => ⟨w.1, w.2⟩
        invFun := fun v => ⟨v.1, v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heqW]
    exact card_zeroSumSubmodule Fq (Lemma4.livePigeons ρ) (Lemma4.card_livePigeons ρ hmn)
  have hcard_ker :
      (Finset.univ.filter (fun w : W_grp => Pzero w.1)).card =
        Fintype.card (LinearMap.ker (probeEvalMap Fq A (Lemma4.livePigeons ρ))) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun (w : W_grp) hw =>
        (⟨⟨w.1, w.2⟩, by
          have hP : Pzero w.1 := (Finset.mem_filter.mp hw).2
          rw [LinearMap.mem_ker]
          funext r
          exact hP r⟩ : LinearMap.ker (probeEvalMap Fq A (Lemma4.livePigeons ρ))))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Subtype.ext (congrArg (fun z => z.1.1) h))
      (fun z _ =>
        ⟨⟨z.1.1, z.1.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => congrFun z.2 r⟩,
          Subtype.ext (Subtype.ext rfl)⟩)
  let K : AddSubgroup α_tab :=
    { carrier := { w : α_tab |
        L_of w 1 = 0 ∧
        (∀ v ∈ (Lemma4.phpPcSubspace Fq n d).map (Lemma4.applyPhpRestriction Fq ρ).toLinearMap,
          L_of w v = 0) ∧
        (∀ j : Fin n, L_of w (Lemma4.applyPhpRestriction Fq ρ (holeDeficit Fq j)) = 0) }
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        refine ⟨?_, ?_, ?_⟩
        · rw [L_of.map_add, LinearMap.add_apply, ha.1, hb.1, add_zero]
        · intro v hv; rw [L_of.map_add, LinearMap.add_apply, ha.2.1 v hv, hb.2.1 v hv, add_zero]
        · intro j; rw [L_of.map_add, LinearMap.add_apply, ha.2.2 j, hb.2.2 j, add_zero]
      neg_mem' := fun {a} ha => by
        refine ⟨?_, ?_, ?_⟩
        · rw [L_of.map_neg, LinearMap.neg_apply, ha.1, neg_zero]
        · intro v hv; rw [L_of.map_neg, LinearMap.neg_apply, ha.2.1 v hv, neg_zero]
        · intro j; rw [L_of.map_neg, LinearMap.neg_apply, ha.2.2 j, neg_zero] }
  let F_tab : Finset α_tab := F_hole.image tabOf
  have hF_card : F_tab.card = F_hole.card :=
    Finset.card_image_of_injective _ htab_inj
  have hDes1 : ∀ D : Lemma4.PhpFiniteDesign Fq d ρ,
      Lemma4.phpFiniteDesignLinearMap D 1 = 1 := fun D => D.isDesign.1
  have hDes2 : ∀ (D : Lemma4.PhpFiniteDesign Fq d ρ) {v},
      v ∈ (Lemma4.phpPcSubspace Fq n d).map (Lemma4.applyPhpRestriction Fq ρ).toLinearMap →
      Lemma4.phpFiniteDesignLinearMap D v = 0 := fun D {_} hv => D.isDesign.2 _ hv
  let π : α_tab →+ H_p :=
    { toFun := fun w i => L_of w (MvPolynomial.X (i.1, j₀))
      map_zero' := by funext i; rw [L_of.map_zero]; rfl
      map_add' := fun a b => by
        funext i; rw [L_of.map_add]; rfl }
  have hE_card : (F_tab.filter (fun w => Pzero (π w))).card = E_hole.card := by
    dsimp [F_tab, E_hole]
    rw [Finset.filter_image]
    have hfilt_eq :
        F_hole.filter (fun D => Pzero (π (tabOf D))) =
        F_hole.filter (fun D => Pzero (fun i =>
          Lemma4.phpFiniteDesignLinearMap D (MvPolynomial.X (i.1, j₀)))) := by
      refine Finset.filter_congr (fun D _ => ?_)
      have hfn : π (tabOf D) = (fun i : { i // i ∈ Lemma4.livePigeons ρ } =>
          Lemma4.phpFiniteDesignLinearMap D (MvPolynomial.X (i.1, j₀))) := by
        funext i
        change L_of (tabOf D) (MvPolynomial.X (i.1, j₀)) = _
        rw [hL_tab D]
      rw [hfn]
    rw [hfilt_eq]
    exact Finset.card_image_of_injective _ htab_inj
  have hclosed : ∀ w ∈ F_tab, ∀ k : K, w + k.1 ∈ F_tab := by
    intro w hw k
    rcases Finset.mem_image.mp hw with ⟨D, hDF, rfl⟩
    rcases Finset.mem_filter.mp hDF with ⟨_, hDj, hDs⟩
    have hDes' : Lemma4.IsPhpRestrictedDesign d ρ (L_of (tabOf D + k.1)) := by
      refine ⟨?_, ?_⟩
      · rw [L_of.map_add, LinearMap.add_apply, hL_tab D, hDes1 D, k.2.1, add_zero]
      · intro v hv
        rw [L_of.map_add, LinearMap.add_apply, hL_tab D, hDes2 D hv, k.2.2.1 v hv, add_zero]
    rcases hmk_D (tabOf D + k.1) hDes' with ⟨D', hD'_tab⟩
    refine Finset.mem_image.mpr ⟨D', Finset.mem_filter.mpr ⟨Finset.mem_univ D', ?_⟩, hD'_tab⟩
    have hout_eq : outOf D' = outOf D := by
      refine holeBisectOutcome_congr hn
        (fun g => Lemma4.phpFiniteDesignLinearMap D' (Lemma4.applyPhpRestriction Fq ρ g))
        (fun g => Lemma4.phpFiniteDesignLinearMap D (Lemma4.applyPhpRestriction Fq ρ g))
        (fun a b => by rw [map_add, map_add]) (by simp)
        (fun a b => by rw [map_add, map_add]) (by simp)
        (fun j => ?_) (Nat.clog 2 n) 0 n 1
      rw [← hL_tab D', hD'_tab, L_of.map_add, LinearMap.add_apply, hL_tab D, k.2.2.2 j, add_zero]
    rw [hout_eq]
    exact ⟨hDj, hDs⟩
  have hFW : ∀ w ∈ F_tab, π w ∈ W_grp := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨D, hDF, rfl⟩
    rcases Finset.mem_filter.mp hDF with ⟨_, hDj, hDs⟩
    have hinv := holeBisectOutcome_invariant hn ρ (Lemma4.phpFiniteDesignLinearMap D)
      (Nat.clog 2 n) 0 n 1 (by omega) (le_refl _)
      (by simpa using Nat.le_pow_clog (by norm_num : 1 < 2) n) one_ne_zero
      (by rw [intervalFinSum_full]; exact design_eval_sum_holeDeficit hd ρ D.isDesign)
    have hev : Lemma4.phpFiniteDesignLinearMap D
        (Lemma4.applyPhpRestriction Fq ρ (holeDeficit Fq j₀)) = -1 := by
      rw [← hDj, hinv.2.2, hDs]
    have hD1 : Lemma4.phpFiniteDesignLinearMap D 1 = 1 := D.isDesign.1
    rw [eval_holeDeficit_of_liveHole ρ hj₀, hD1] at hev
    change (∑ i : { i // i ∈ Lemma4.livePigeons ρ },
      L_of (tabOf D) (MvPolynomial.X (i.1, j₀))) = 0
    simp_rw [hL_tab D]
    exact sub_eq_iff_eq_add.mp hev |>.trans (neg_add_cancel 1)
  have hKW : ∀ k : K, π k.1 ∈ W_grp := by
    intro k
    have hk0 := k.2.2.2 j₀
    rw [eval_holeDeficit_of_liveHole ρ hj₀, k.2.1, sub_zero] at hk0
    exact hk0
  have hsurj : Function.Surjective (fun k : K => (⟨π k.1, hKW k⟩ : W_grp)) := by
    intro w
    have hm2 : 2 ≤ m := by omega
    have hex_j1 : ∃ j₁ ∈ Lemma4.liveHoles ρ, j₀ ≠ j₁ := by
      have hcard_er : ((Lemma4.liveHoles ρ).erase j₀).card = m - 1 := by
        rw [Finset.card_erase_of_mem hj₀, Lemma4.card_liveHoles]
      rcases Finset.card_pos.mp (by omega : 0 < ((Lemma4.liveHoles ρ).erase j₀).card) with
        ⟨j₁, hj₁_er⟩
      exact ⟨j₁, (Finset.mem_erase.mp hj₁_er).2, (Finset.mem_erase.mp hj₁_er).1.symm⟩
    rcases hex_j1 with ⟨j₁, hj₁, hj01⟩
    have hneP : (Lemma4.livePigeons ρ).Nonempty :=
      Finset.card_pos.mp (by rw [Lemma4.card_livePigeons ρ hmn]; omega)
    rcases hneP with ⟨i₀, hi₀⟩
    have hD_ex : ∀ p : { i // i ∈ Lemma4.livePigeons ρ },
        ∃ D : Lemma4.PhpFiniteDesign Fq d ρ,
          ∀ (i : Fin (n + 1)) (j : Fin n),
            i ∈ Lemma4.livePigeons ρ → j ∈ Lemma4.liveHoles ρ →
            Lemma4.phpFiniteDesignLinearMap D (MvPolynomial.X (i, j)) =
              if j = j₀ then (if i = p.1 then 1 else 0)
              else if j = j₁ then (if i = p.1 then 0 else 1)
              else 0 :=
      fun p => exists_basis_phpFiniteDesign Fq hd hdm ρ p.2 hj₀ hj₁ hj01
    choose D_of hD_of using hD_ex
    let p₀ : { i // i ∈ Lemma4.livePigeons ρ } := ⟨i₀, hi₀⟩
    let tab : α_tab :=
      ∑ p : { i // i ∈ Lemma4.livePigeons ρ }, w.1 p • (tabOf (D_of p) - tabOf (D_of p₀))
    have hdiff_in_K : ∀ p : { i // i ∈ Lemma4.livePigeons ρ },
        tabOf (D_of p) - tabOf (D_of p₀) ∈ K := by
      intro p
      refine ⟨?_, ?_, ?_⟩
      · rw [L_of.map_sub, LinearMap.sub_apply, hL_tab, hL_tab,
          hDes1 (D_of p), hDes1 (D_of p₀), sub_self]
      · intro v hv
        rw [L_of.map_sub, LinearMap.sub_apply, hL_tab, hL_tab,
          hDes2 (D_of p) hv, hDes2 (D_of p₀) hv, sub_self]
      · intro j
        by_cases hj_live : j ∈ Lemma4.liveHoles ρ
        · rw [eval_holeDeficit_of_liveHole ρ hj_live, L_of.map_sub, LinearMap.sub_apply,
            hL_tab, hL_tab, hDes1 (D_of p), hDes1 (D_of p₀), sub_self, sub_zero]
          have hsum_eq :
              (∑ q : { i // i ∈ Lemma4.livePigeons ρ },
                Lemma4.phpFiniteDesignLinearMap (D_of p) (MvPolynomial.X (q.1, j))) =
              ∑ q : { i // i ∈ Lemma4.livePigeons ρ },
                Lemma4.phpFiniteDesignLinearMap (D_of p₀) (MvPolynomial.X (q.1, j)) := by
            have hq1 : ∀ q : { i // i ∈ Lemma4.livePigeons ρ },
                Lemma4.phpFiniteDesignLinearMap (D_of p) (MvPolynomial.X (q.1, j)) =
                  if j = j₀ then (if q = p then 1 else 0)
                  else if j = j₁ then (if q = p then 0 else 1) else 0 := by
              intro q
              rw [hD_of p q.1 j q.2 hj_live]
              by_cases hqp : q = p
              · subst hqp; simp
              · have hval : q.1 ≠ p.1 := fun h => hqp (Subtype.ext h)
                simp [hqp, hval]
            have hq2 : ∀ q : { i // i ∈ Lemma4.livePigeons ρ },
                Lemma4.phpFiniteDesignLinearMap (D_of p₀) (MvPolynomial.X (q.1, j)) =
                  if j = j₀ then (if q = p₀ then 1 else 0)
                  else if j = j₁ then (if q = p₀ then 0 else 1) else 0 := by
              intro q
              rw [hD_of p₀ q.1 j q.2 hj_live]
              by_cases hqp : q = p₀
              · subst hqp; simp
              · have hval : q.1 ≠ p₀.1 := fun h => hqp (Subtype.ext h)
                simp [hqp, hval]
            simp_rw [hq1, hq2]
            by_cases h_0 : j = j₀
            · subst h_0; simp
            · by_cases h_1 : j = j₁
              · subst h_1
                simp only [h_0, ↓reduceIte]
                have hsum_er : ∀ x : { i // i ∈ Lemma4.livePigeons ρ },
                    (∑ q : { i // i ∈ Lemma4.livePigeons ρ }, (if q = x then (0 : Fq) else 1)) =
                      (((Finset.univ : Finset { i // i ∈ Lemma4.livePigeons ρ }).erase x).card : Fq) := by
                  intro x
                  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ x)]
                  have her : ∀ q ∈ (Finset.univ : Finset _).erase x,
                      (if q = x then (0 : Fq) else 1) = 1 :=
                    fun q hq => by
                      have hne_qx : q ≠ x := (Finset.mem_erase.mp hq).1
                      simp [hne_qx]
                  rw [Finset.sum_congr rfl her]
                  simp
                rw [hsum_er p, hsum_er p₀,
                  Finset.card_erase_of_mem (Finset.mem_univ p),
                  Finset.card_erase_of_mem (Finset.mem_univ p₀)]
              · simp [h_0, h_1]
          have hsub_sum :
              (∑ q : { i // i ∈ Lemma4.livePigeons ρ },
                (Lemma4.phpFiniteDesignLinearMap (D_of p) -
                  Lemma4.phpFiniteDesignLinearMap (D_of p₀)) (MvPolynomial.X (q.1, j))) =
              (∑ q : { i // i ∈ Lemma4.livePigeons ρ },
                Lemma4.phpFiniteDesignLinearMap (D_of p) (MvPolynomial.X (q.1, j))) -
                ∑ q : { i // i ∈ Lemma4.livePigeons ρ },
                  Lemma4.phpFiniteDesignLinearMap (D_of p₀) (MvPolynomial.X (q.1, j)) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl (fun _ _ => rfl)
          rw [hsub_sum, hsum_eq, sub_self]
        · rw [applyPhpRestriction_holeDeficit_of_not_live Fq ρ hj_live, map_zero]
    have htab_K : tab ∈ K := by
      dsimp [tab]
      refine Submodule.sum_mem
        { carrier := K.carrier
          add_mem' := K.add_mem'
          zero_mem' := K.zero_mem'
          smul_mem' := fun c {a} ha => by
            refine ⟨?_, ?_, ?_⟩
            · rw [L_of.map_smul, LinearMap.smul_apply, ha.1, smul_zero]
            · intro v hv; rw [L_of.map_smul, LinearMap.smul_apply, ha.2.1 v hv, smul_zero]
            · intro j; rw [L_of.map_smul, LinearMap.smul_apply, ha.2.2 j, smul_zero] }
        (fun p _ => ?_)
      change w.1 p • (tabOf (D_of p) - tabOf (D_of p₀)) ∈ K
      have hp := hdiff_in_K p
      refine ⟨?_, ?_, ?_⟩
      · rw [L_of.map_smul, LinearMap.smul_apply, hp.1, smul_zero]
      · intro v hv; rw [L_of.map_smul, LinearMap.smul_apply, hp.2.1 v hv, smul_zero]
      · intro j; rw [L_of.map_smul, LinearMap.smul_apply, hp.2.2 j, smul_zero]
    refine ⟨⟨tab, htab_K⟩, Subtype.ext ?_⟩
    funext q
    change L_of (∑ p : { i // i ∈ Lemma4.livePigeons ρ },
      w.1 p • (tabOf (D_of p) - tabOf (D_of p₀))) (MvPolynomial.X (q.1, j₀)) = w.1 q
    rw [map_sum L_of, LinearMap.sum_apply]
    have hterm : ∀ p : { i // i ∈ Lemma4.livePigeons ρ },
        L_of (w.1 p • (tabOf (D_of p) - tabOf (D_of p₀))) (MvPolynomial.X (q.1, j₀)) =
          w.1 p * (if q = p then 1 else 0) - w.1 p * (if q = p₀ then 1 else 0) := by
      intro p
      rw [L_of.map_smul, L_of.map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
        hL_tab, hL_tab, smul_eq_mul, mul_sub,
        hD_of p q.1 j₀ q.2 hj₀, hD_of p₀ q.1 j₀ q.2 hj₀]
      simp only [↓reduceIte]
      congr 2
      · by_cases h1 : q = p
        · subst h1; simp
        · have hv : q.1 ≠ p.1 := fun h => h1 (Subtype.ext h); simp [h1, hv]
      · by_cases h1 : q = p₀
        · subst h1; simp
        · have hv : q.1 ≠ p₀.1 := fun h => h1 (Subtype.ext h); simp [h1, hv]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hw0 : (∑ p : { i // i ∈ Lemma4.livePigeons ρ }, w.1 p) = 0 := w.2
    rw [hw0, zero_mul, sub_zero]
    simp
  have hpush := card_filter_closed_under_surjective_subgroup
    F_tab K W_grp hclosed π hFW hKW hsurj Pzero
  rw [hE_card, hcardW, hcard_ker, hF_card] at hpush
  exact hpush

private lemma per_rho_err_card_mul_le {Fq : Type} [Field Fq] [Fintype Fq] {n m d t : ℕ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hdm : 2 * d ≤ m) (hmn : m ≤ n)
    (ρ : Lemma4.PhpRestriction n m)
    (A : Fin t → Fin (n + 1) → Fq) {rest : ℕ} (hrest : t + Nat.clog 2 (n + 1) ≤ rest) :
    ((Finset.univ.filter (fun D : Lemma4.PhpFiniteDesign Fq d ρ =>
        Lemma4.phpTreeErrsOn ρ (Lemma4.phpFiniteDesignLinearMap D)
          (holeBisectTree hn A rest 0 n 1 (Nat.clog 2 n)))).card) *
      (Fintype.card Fq) ^ m ≤
    Fintype.card (LinearMap.ker (probeEvalMap Fq A (Lemma4.livePigeons ρ))) *
      Fintype.card (Lemma4.PhpFiniteDesign Fq d ρ) := by
  let T₀ := holeBisectTree hn A rest 0 n 1 (Nat.clog 2 n)
  let outOf (D : Lemma4.PhpFiniteDesign Fq d ρ) : Fin n × Fq :=
    holeBisectOutcome hn (fun g => Lemma4.phpFiniteDesignLinearMap D
      (Lemma4.applyPhpRestriction Fq ρ g)) 0 n 1 (Nat.clog 2 n)
  let Pzero : ({ i : Fin (n + 1) // i ∈ Lemma4.livePigeons ρ } → Fq) → Prop := fun x =>
    ∀ r : Fin t, (∑ i : { i // i ∈ Lemma4.livePigeons ρ }, A r i.1 * x i) = 0
  let F_hole (j₀ : Fin n) : Finset (Lemma4.PhpFiniteDesign Fq d ρ) :=
    Finset.univ.filter (fun D => (outOf D).1 = j₀ ∧ (outOf D).2 = -1)
  let E_hole (j₀ : Fin n) : Finset (Lemma4.PhpFiniteDesign Fq d ρ) :=
    (F_hole j₀).filter (fun D => Pzero (fun i =>
      Lemma4.phpFiniteDesignLinearMap D (MvPolynomial.X (i.1, j₀))))
  have herr_sub :
      Finset.univ.filter (fun D : Lemma4.PhpFiniteDesign Fq d ρ =>
        Lemma4.phpTreeErrsOn ρ (Lemma4.phpFiniteDesignLinearMap D) T₀) ⊆
      (Lemma4.liveHoles ρ).biUnion E_hole := by
    intro D hD
    have himp := phpTreeErrsOn_holeBisectTree_imp hn hd ρ D.isDesign A hrest
      (Finset.mem_filter.mp hD).2
    rcases himp with ⟨hlive, hout2, hprobes, _⟩
    refine Finset.mem_biUnion.mpr ⟨(outOf D).1, hlive, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ D, rfl, hout2⟩, hprobes⟩
  have hdisj_F : Set.PairwiseDisjoint (↑(Lemma4.liveHoles ρ)) F_hole := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro D h1 h2
    exact hne (((Finset.mem_filter.mp h1).2.1).symm.trans (Finset.mem_filter.mp h2).2.1)
  have hsum_F_le :
      (∑ j₀ ∈ Lemma4.liveHoles ρ, (F_hole j₀).card) ≤
        Fintype.card (Lemma4.PhpFiniteDesign Fq d ρ) := by
    rw [← Finset.card_biUnion hdisj_F]
    exact Finset.card_le_univ _
  have hper_hole : ∀ j₀ ∈ Lemma4.liveHoles ρ,
      (E_hole j₀).card * (Fintype.card Fq) ^ m =
        Fintype.card (LinearMap.ker (probeEvalMap Fq A (Lemma4.livePigeons ρ))) *
          (F_hole j₀).card := fun j₀ hj₀ =>
    per_rho_hole_err_card_mul hn hd hdm hmn ρ A
      (Lemma4.linearMapOfBoundedTable Fq n d) (fun D => D.table)
      (fun a b h => by cases a; cases b; congr)
      (fun _ => rfl)
      (fun w hw => ⟨⟨w, hw⟩, rfl⟩)
      hj₀
  calc ((Finset.univ.filter (fun D : Lemma4.PhpFiniteDesign Fq d ρ =>
          Lemma4.phpTreeErrsOn ρ (Lemma4.phpFiniteDesignLinearMap D) T₀)).card) *
        (Fintype.card Fq) ^ m
    _ ≤ ((Lemma4.liveHoles ρ).biUnion E_hole).card * (Fintype.card Fq) ^ m :=
          Nat.mul_le_mul_right _ (Finset.card_le_card herr_sub)
    _ ≤ (∑ j₀ ∈ Lemma4.liveHoles ρ, (E_hole j₀).card) * (Fintype.card Fq) ^ m :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ j₀ ∈ Lemma4.liveHoles ρ, ((E_hole j₀).card * (Fintype.card Fq) ^ m) :=
          Finset.sum_mul _ _ _
    _ = ∑ j₀ ∈ Lemma4.liveHoles ρ,
          (Fintype.card (LinearMap.ker (probeEvalMap Fq A (Lemma4.livePigeons ρ))) *
            (F_hole j₀).card) :=
          Finset.sum_congr rfl hper_hole
    _ = Fintype.card (LinearMap.ker (probeEvalMap Fq A (Lemma4.livePigeons ρ))) *
          (∑ j₀ ∈ Lemma4.liveHoles ρ, (F_hole j₀).card) :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ Fintype.card (LinearMap.ker (probeEvalMap Fq A (Lemma4.livePigeons ρ))) *
          Fintype.card (Lemma4.PhpFiniteDesign Fq d ρ) :=
          Nat.mul_le_mul_left _ hsum_F_le

private lemma exists_linearMap_of_not_mem {Fq V : Type} [Field Fq] [AddCommGroup V] [Module Fq V]
    (W : Submodule Fq V) {v₀ : V} (hv₀ : v₀ ∉ W) :
    ∃ L : V →ₗ[Fq] Fq, L v₀ = 1 ∧ ∀ w ∈ W, L w = 0 := by
  let u := W.mkQ v₀
  have hu : u ≠ 0 := by
    intro h0
    exact hv₀ ((Submodule.Quotient.mk_eq_zero W).mp h0)
  let S := Submodule.span Fq ({u} : Set (V ⧸ W))
  have hinj : Function.Injective (fun c : Fq => c • u) := by
    intro c₁ c₂ h
    dsimp at h
    have hsub : (c₁ - c₂) • u = 0 := by rw [sub_smul, h, sub_self]
    rcases smul_eq_zero.mp hsub with hc | hu0
    · exact sub_eq_zero.mp hc
    · exact absurd hu0 hu
  have hex_c : ∀ y : S, ∃ c : Fq, c • u = y.1 := fun y =>
    Submodule.mem_span_singleton.mp y.2
  choose cOf hcOf using hex_c
  let f₀ : S →ₗ[Fq] Fq :=
    { toFun := cOf
      map_add' := fun x y => hinj (by
        dsimp
        rw [hcOf (x + y), add_smul, hcOf x, hcOf y]
        rfl)
      map_smul' := fun r x => hinj (by
        dsimp
        rw [hcOf (r • x), Submodule.coe_smul, mul_smul, hcOf x]) }
  rcases f₀.exists_extend with ⟨g, hg⟩
  let L : V →ₗ[Fq] Fq := g.comp W.mkQ
  refine ⟨L, ?_, ?_⟩
  · have hu_mem : u ∈ S := Submodule.mem_span_singleton_self u
    have hgu : g u = f₀ ⟨u, hu_mem⟩ := by
      rw [← hg]; rfl
    change g u = 1
    rw [hgu]
    exact hinj (by dsimp [f₀]; rw [hcOf ⟨u, hu_mem⟩, one_smul])
  · intro w hw
    change g (W.mkQ w) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hw, map_zero]

private lemma evalPhpTreePath_eq_of_forall_pathEquations_zero {Fq : Type} [CommRing Fq] {n m : ℕ}
    (ρ : Lemma4.PhpRestriction n m) (L : MvPolynomial (Lemma4.PhpVar n) Fq →ₗ[Fq] Fq)
    (h1 : L 1 = 1) :
    ∀ {e : ℕ} (T : Lemma4.PhpSearchTree Fq n e) (P : Fin e → Fq),
      (∀ r : Fin e,
        L (Lemma4.applyPhpRestriction Fq ρ (Lemma4.phpPathEquations T P r)) = 0) →
      Lemma4.evalPhpTreePath ρ L T = P
  | 0, .leaf _, P, _ => by funext i; exact i.elim0
  | _ + 1, .query g child, P, hall => by
      have h0 := hall 0
      dsimp [Lemma4.phpPathEquations, Lemma4.phpPathQueries] at h0
      have hC : Lemma4.applyPhpRestriction Fq ρ (MvPolynomial.C (P 0)) = MvPolynomial.C (P 0) := by
        simp [Lemma4.applyPhpRestriction]
      rw [map_sub, map_sub, hC, Lemma4.linearMap_C_eq_of_one L h1] at h0
      have hg_eq : L (Lemma4.applyPhpRestriction Fq ρ g) = P 0 := sub_eq_zero.mp h0
      have htail : Lemma4.evalPhpTreePath ρ L (child (P 0)) = Lemma4.tailPhpPath P :=
        evalPhpTreePath_eq_of_forall_pathEquations_zero ρ L h1 (child (P 0))
          (Lemma4.tailPhpPath P) (fun r => by
            simpa [Lemma4.phpPathEquations, Lemma4.phpPathQueries, Lemma4.tailPhpPath] using
              hall r.succ)
      funext i
      refine Fin.cases ?_ (fun r => ?_) i
      · simp [Lemma4.evalPhpTreePath, hg_eq]
      · simp only [Lemma4.evalPhpTreePath]
        change Lemma4.evalPhpTreePath ρ L (child (L (Lemma4.applyPhpRestriction Fq ρ g))) r = P r.succ
        rw [hg_eq, htail]
        rfl

private lemma card_chi_holeBisectTree_mul_le {Fq : Type} [Field Fq] [Fintype Fq] {n m d t : ℕ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (ρ : Lemma4.PhpRestriction n m)
    (A : Fin t → Fin (n + 1) → Fq) {rest : ℕ} (hrest : t + Nat.clog 2 (n + 1) ≤ rest) :
    ((Finset.univ.filter (fun P : Fin (rest + Nat.clog 2 n) → Fq =>
        Lemma4.krajicekChiEvent d (holeBisectTree hn A rest 0 n 1 (Nat.clog 2 n)) ρ P)).card) *
      (Fintype.card Fq) ^ rest ≤
    (Fintype.card Fq) ^ (rest + Nat.clog 2 n) := by
  let k₁ := Nat.clog 2 n
  let T₀ := holeBisectTree hn A rest 0 n 1 k₁
  have htail0 : ∀ P : Fin (rest + k₁) → Fq,
      Lemma4.krajicekChiEvent d T₀ ρ P →
      ∀ s : Fin rest, P ⟨k₁ + s.1, by omega⟩ = 0 := by
    intro P ⟨herr_lbl, hnot_mem⟩
    rcases exists_linearMap_of_not_mem (Lemma4.phpRestrictedPathSpan d ρ T₀ P) hnot_mem with
      ⟨L, hL1, hLW⟩
    have hDes : Lemma4.IsPhpRestrictedDesign d ρ L :=
      ⟨hL1, fun v hv => hLW v (by
        dsimp [Lemma4.phpRestrictedPathSpan]
        rw [Submodule.map_sup]
        exact Submodule.mem_sup_left hv)⟩
    have hP_eq : Lemma4.evalPhpTreePath ρ L T₀ = P :=
      evalPhpTreePath_eq_of_forall_pathEquations_zero ρ L hL1 T₀ P (fun r =>
        hLW _ (by
          dsimp [Lemma4.phpRestrictedPathSpan]
          rw [Submodule.map_sup]
          refine Submodule.mem_sup_right ?_
          exact ⟨Lemma4.phpPathEquations T₀ P r,
            Submodule.subset_span ⟨r, rfl⟩, rfl⟩))
    have herr_L : Lemma4.phpTreeErrsOn ρ L T₀ := by
      dsimp [Lemma4.phpTreeErrsOn]
      rw [← Lemma4.phpTreeLabel_evalPhpTreePath, hP_eq]
      exact herr_lbl
    have himp := phpTreeErrsOn_holeBisectTree_imp hn hd ρ hDes A hrest herr_L
    intro s
    rw [← hP_eq]
    exact himp.2.2.2 s
  have hcard_le :
      (Finset.univ.filter (fun P : Fin (rest + k₁) → Fq =>
        Lemma4.krajicekChiEvent d T₀ ρ P)).card ≤ (Fintype.card Fq) ^ k₁ := by
    calc (Finset.univ.filter (fun P : Fin (rest + k₁) → Fq =>
            Lemma4.krajicekChiEvent d T₀ ρ P)).card
      _ ≤ (Finset.univ : Finset (Fin k₁ → Fq)).card := by
          refine Finset.card_le_card_of_injOn
            (fun (P : Fin (rest + k₁) → Fq) (i : Fin k₁) => P ⟨i.1, by omega⟩)
            (fun _ _ => Finset.mem_univ _) ?_
          intro P₁ hP₁ P₂ hP₂ heq
          have ht₁ := htail0 P₁ (Finset.mem_filter.mp hP₁).2
          have ht₂ := htail0 P₂ (Finset.mem_filter.mp hP₂).2
          funext idx
          by_cases hlt : idx.1 < k₁
          · have hi := congrFun heq ⟨idx.1, hlt⟩
            dsimp at hi
            exact hi
          · have hs : idx.1 - k₁ < rest := by omega
            have hidx : idx = ⟨k₁ + (idx.1 - k₁), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hidx, ht₁ ⟨idx.1 - k₁, hs⟩, ht₂ ⟨idx.1 - k₁, hs⟩]
      _ = (Fintype.card Fq) ^ k₁ := by simp
  calc ((Finset.univ.filter (fun P : Fin (rest + k₁) → Fq =>
          Lemma4.krajicekChiEvent d T₀ ρ P)).card) * (Fintype.card Fq) ^ rest
    _ ≤ (Fintype.card Fq) ^ k₁ * (Fintype.card Fq) ^ rest :=
          Nat.mul_le_mul_right _ hcard_le
    _ = (Fintype.card Fq) ^ (rest + k₁) := by rw [← pow_add, Nat.add_comm]

/-- **Simultaneous Exponentially Small Actual Lemma 5.1 Error and Equation (3) Bound**:
For every finite field `Fq`, `1 ≤ n`, `1 ≤ d`, `2 * d ≤ m`, `m ≤ n`, `t : ℕ`, and
`Nat.clog 2 n + t + Nat.clog 2 (n + 1) ≤ e'`, there exists an adaptive search tree
`T' : Lemma4.PhpSearchTree Fq n e'` such that:
1. `Lemma4.lemma5_1ExpectedError (m := m) d T' ≤ 1 / |Fq|^t + 1 / |Fq|^m`;
2. For every `ρ : Lemma4.PhpRestriction n m`,
   `(|{P : Fin e' → Fq | Lemma4.krajicekChiEvent d T' ρ P}| : ℚ) / |Fq|^{e'} ≤
   1 / |Fq|^(t + Nat.clog 2 (n + 1))`. -/
theorem exists_adaptive_phpSearchTree_lemma5_1_and_chi_le
    (Fq : Type) [Field Fq] [Fintype Fq] {n m d : ℕ} (t e' : ℕ)
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hdm : 2 * d ≤ m) (hmn : m ≤ n)
    (he' : Nat.clog 2 n + t + Nat.clog 2 (n + 1) ≤ e') :
    ∃ T' : Lemma4.PhpSearchTree Fq n e',
      Lemma4.lemma5_1ExpectedError (Fq := Fq) (n := n) (m := m) d T' ≤
        (1 : ℚ) / ((Fintype.card Fq : ℚ) ^ t) + (1 : ℚ) / ((Fintype.card Fq : ℚ) ^ m) ∧
      ∀ ρ : Lemma4.PhpRestriction n m,
        (((Finset.univ.filter (fun P : Fin e' → Fq =>
            Lemma4.krajicekChiEvent d T' ρ P)).card : ℚ) /
          ((Fintype.card Fq : ℚ) ^ e')) ≤
        (1 : ℚ) / ((Fintype.card Fq : ℚ) ^ (t + Nat.clog 2 (n + 1))) := by
  have : Nonempty (Lemma4.PhpRestriction n m) := ⟨Lemma4.canonicalPhpRestriction hmn⟩
  rcases exists_probe_matrix_zeroSum_ker_bound Fq t m
      (fun ρ : Lemma4.PhpRestriction n m => Lemma4.livePigeons ρ)
      (fun ρ => Lemma4.card_livePigeons ρ hmn) with ⟨A, hA⟩
  let k₁ := Nat.clog 2 n
  let rest := e' - k₁
  have hrest : t + Nat.clog 2 (n + 1) ≤ rest := by omega
  have hdepth : rest + k₁ = e' := by omega
  suffices hmain : ∀ (e'' : ℕ), rest + k₁ = e'' →
      ∃ T' : Lemma4.PhpSearchTree Fq n e'',
        Lemma4.lemma5_1ExpectedError (Fq := Fq) (n := n) (m := m) d T' ≤
          (1 : ℚ) / ((Fintype.card Fq : ℚ) ^ t) + (1 : ℚ) / ((Fintype.card Fq : ℚ) ^ m) ∧
        ∀ ρ : Lemma4.PhpRestriction n m,
          (((Finset.univ.filter (fun P : Fin e'' → Fq =>
              Lemma4.krajicekChiEvent d T' ρ P)).card : ℚ) /
            ((Fintype.card Fq : ℚ) ^ e'')) ≤
          (1 : ℚ) / ((Fintype.card Fq : ℚ) ^ (t + Nat.clog 2 (n + 1))) from
    hmain e' hdepth
  intro e'' heq
  cases heq
  let T₀ := holeBisectTree hn A rest 0 n 1 k₁
  let q : ℕ := Fintype.card Fq
  have hq_pos : (0 : ℚ) < (q : ℚ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (⟨0⟩ : Nonempty Fq))
  have hqm_pos : (0 : ℚ) < (q : ℚ) ^ m := pow_pos hq_pos m
  have hqt_pos : (0 : ℚ) < (q : ℚ) ^ t := pow_pos hq_pos t
  have hR_pos : (0 : ℚ) < (Fintype.card (Lemma4.PhpRestriction n m) : ℚ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (⟨Lemma4.canonicalPhpRestriction hmn⟩))
  refine ⟨T₀, ?_, ?_⟩
  · unfold Lemma4.lemma5_1ExpectedError
    have hper_q : ∀ ρ : Lemma4.PhpRestriction n m,
        (((@Finset.filter (Lemma4.PhpFiniteDesign Fq d ρ)
            (fun D => Lemma4.phpTreeErrsOn ρ (Lemma4.phpFiniteDesignLinearMap D) T₀)
            (Classical.decPred _) Finset.univ).card : ℚ) /
          (Fintype.card (Lemma4.PhpFiniteDesign Fq d ρ) : ℚ)) ≤
        (Fintype.card (LinearMap.ker (probeEvalMap Fq A (Lemma4.livePigeons ρ))) : ℚ) /
          ((q : ℚ) ^ m) := by
      intro ρ
      have : Nonempty (Lemma4.PhpFiniteDesign Fq d ρ) :=
        nonempty_phpFiniteDesign_of_two_mul_le Fq hd (by omega) ρ
      have hD_pos : (0 : ℚ) < (Fintype.card (Lemma4.PhpFiniteDesign Fq d ρ) : ℚ) := by
        exact_mod_cast (Fintype.card_pos (α := Lemma4.PhpFiniteDesign Fq d ρ))
      rw [div_le_div_iff₀ hD_pos hqm_pos]
      have hnat := per_rho_err_card_mul_le hn hd hdm hmn ρ A hrest
      have hfilt_eq :
          (@Finset.filter (Lemma4.PhpFiniteDesign Fq d ρ)
            (fun D => Lemma4.phpTreeErrsOn ρ (Lemma4.phpFiniteDesignLinearMap D) T₀)
            (Classical.decPred _) Finset.univ).card =
          (Finset.univ.filter (fun D : Lemma4.PhpFiniteDesign Fq d ρ =>
            Lemma4.phpTreeErrsOn ρ (Lemma4.phpFiniteDesignLinearMap D) T₀)).card := by
        congr 1
      rw [hfilt_eq]
      exact_mod_cast hnat
    have hsum_le :
        (∑ ρ : Lemma4.PhpRestriction n m,
          ((@Finset.filter (Lemma4.PhpFiniteDesign Fq d ρ)
              (fun D => Lemma4.phpTreeErrsOn ρ (Lemma4.phpFiniteDesignLinearMap D) T₀)
              (Classical.decPred _) Finset.univ).card : ℚ) /
          (Fintype.card (Lemma4.PhpFiniteDesign Fq d ρ) : ℚ)) ≤
        (∑ ρ : Lemma4.PhpRestriction n m,
          (Fintype.card (LinearMap.ker (probeEvalMap Fq A (Lemma4.livePigeons ρ))) : ℚ)) /
          ((q : ℚ) ^ m) := by
      have hdiv_sum :
          (∑ ρ : Lemma4.PhpRestriction n m,
            (Fintype.card (LinearMap.ker (probeEvalMap Fq A (Lemma4.livePigeons ρ))) : ℚ)) /
            ((q : ℚ) ^ m) =
          ∑ ρ : Lemma4.PhpRestriction n m,
            (Fintype.card (LinearMap.ker (probeEvalMap Fq A (Lemma4.livePigeons ρ))) : ℚ) /
              ((q : ℚ) ^ m) := by
        simp only [div_eq_mul_inv, Finset.sum_mul]
      rw [hdiv_sum]
      exact Finset.sum_le_sum (fun ρ _ => hper_q ρ)
    have hA_q :
        ((∑ ρ : Lemma4.PhpRestriction n m,
          (Fintype.card (LinearMap.ker (probeEvalMap Fq A (Lemma4.livePigeons ρ))) : ℚ)) /
          ((q : ℚ) ^ m)) /
        (Fintype.card (Lemma4.PhpRestriction n m) : ℚ) ≤
        (1 : ℚ) / ((q : ℚ) ^ t) + (1 : ℚ) / ((q : ℚ) ^ m) := by
      have hA_cast :
          (∑ ρ : Lemma4.PhpRestriction n m,
            (Fintype.card (LinearMap.ker (probeEvalMap Fq A (Lemma4.livePigeons ρ))) : ℚ)) *
            ((q : ℚ) ^ t) ≤
          (Fintype.card (Lemma4.PhpRestriction n m) : ℚ) * (((q : ℚ) ^ m) + ((q : ℚ) ^ t)) := by
        exact_mod_cast hA
      have hdenom_pos : (0 : ℚ) <
          ((q : ℚ) ^ m) * (Fintype.card (Lemma4.PhpRestriction n m) : ℚ) :=
        mul_pos hqm_pos hR_pos
      rw [div_div, one_div_add_one_div (ne_of_gt hqt_pos) (ne_of_gt hqm_pos),
        div_le_div_iff₀ hdenom_pos (mul_pos hqt_pos hqm_pos)]
      calc (∑ ρ : Lemma4.PhpRestriction n m,
              (Fintype.card (LinearMap.ker (probeEvalMap Fq A (Lemma4.livePigeons ρ))) : ℚ)) *
            ((q : ℚ) ^ t * (q : ℚ) ^ m)
        _ = ((∑ ρ : Lemma4.PhpRestriction n m,
              (Fintype.card (LinearMap.ker (probeEvalMap Fq A (Lemma4.livePigeons ρ))) : ℚ)) *
              (q : ℚ) ^ t) * (q : ℚ) ^ m := by ring
        _ ≤ ((Fintype.card (Lemma4.PhpRestriction n m) : ℚ) *
              ((q : ℚ) ^ m + (q : ℚ) ^ t)) * (q : ℚ) ^ m :=
              mul_le_mul_of_nonneg_right hA_cast (le_of_lt hqm_pos)
        _ = ((q : ℚ) ^ t + (q : ℚ) ^ m) *
              ((q : ℚ) ^ m * (Fintype.card (Lemma4.PhpRestriction n m) : ℚ)) := by ring
    exact (div_le_div_of_nonneg_right hsum_le (le_of_lt hR_pos)).trans hA_q
  · intro ρ
    have hnat_chi := card_chi_holeBisectTree_mul_le hn hd ρ A hrest
    have hq_rest_pos : (0 : ℚ) < (q : ℚ) ^ rest := pow_pos hq_pos rest
    have hq_tot_pos : (0 : ℚ) < (q : ℚ) ^ (rest + k₁) := pow_pos hq_pos (rest + k₁)
    have hq_tk_pos : (0 : ℚ) < (q : ℚ) ^ (t + Nat.clog 2 (n + 1)) :=
      pow_pos hq_pos (t + Nat.clog 2 (n + 1))
    have h1 :
        (((Finset.univ.filter (fun P : Fin (rest + k₁) → Fq =>
            Lemma4.krajicekChiEvent d T₀ ρ P)).card : ℚ) /
          ((q : ℚ) ^ (rest + k₁))) ≤
        (1 : ℚ) / ((q : ℚ) ^ rest) := by
      rw [div_le_div_iff₀ hq_tot_pos hq_rest_pos, one_mul]
      exact_mod_cast hnat_chi
    refine h1.trans ?_
    rw [div_le_div_iff₀ hq_rest_pos hq_tk_pos, one_mul, one_mul]
    have hq_ge1 : (1 : ℚ) ≤ (q : ℚ) := by
      have : 1 ≤ q := Fintype.card_pos_iff.mpr (⟨0⟩ : Nonempty Fq)
      exact_mod_cast this
    exact pow_le_pow_right₀ hq_ge1 hrest

end TruthMines.PHPPseudoSolutions
