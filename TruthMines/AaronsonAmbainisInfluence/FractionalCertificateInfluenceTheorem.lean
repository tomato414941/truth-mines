import TruthMines.AaronsonAmbainisInfluence.Core
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Fractional-Certificate Influence Theorem and OSSS Covariance Bound

This module formalizes:
1. **Huffstutler–Miloschewsky–Podder (2026) Lemma 4**:
   For any Boolean function `g : Cube n → ℝ` (with values in `{0, 1}`) and nonempty subsets
   `U₀ ⊆ g⁻¹(0)`, `U₁ ⊆ g⁻¹(1)` of densities `δ₀, δ₁` admitting one-sided fractional
   certificates of costs `≤ γ₀, γ₁`, there exists a coordinate `i` with
   `boolInf g i ≥ δ₀ * δ₁ / (γ₀ * γ₁)`.
2. **Turturean (2026) §9.5 Boolean Row-Cost Theorem**:
   Every Boolean function `g : Cube n → ℝ` with a row certificate of cost `≤ K` satisfies
   `max_i inf2 g i ≥ variance g / (4 * K^2) ≥ variance g ^ 2 / K^2`.
3. **OSSS Covariance–Influence Inequality (HMP Lemma 6)**:
   For any `p : Cube n → ℝ` and any decision tree `t` of depth `≤ D` computing `h : Cube n → [-1, 1]`,
   `covariance p h ^ 2 ≤ D ^ 2 * maxInf2 p`.
-/

set_option autoImplicit false

namespace TruthMines.AaronsonAmbainisInfluence

open MvPolynomial

section AgreementMatrix

variable {n : ℕ}

private def subcubeFlip {n : ℕ} (x : Cube n) (S : Finset (Fin n)) : Cube n :=
  fun i => if i ∈ S then !x i else x i

private lemma subcubeFlip_empty {n : ℕ} (x : Cube n) : subcubeFlip x ∅ = x := by
  ext i; simp [subcubeFlip]

private lemma subcubeFlip_insert {n : ℕ} (x : Cube n) {i : Fin n} {S : Finset (Fin n)}
    (hi : i ∉ S) : subcubeFlip x (insert i S) = bitFlip (subcubeFlip x S) i := by
  ext j
  by_cases hji : j = i
  · subst hji; simp [subcubeFlip, bitFlip, hi]
  · simp [subcubeFlip, bitFlip, hji]

private lemma subcubeFlip_mem {n : ℕ} (x : Cube n) {S : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ S) : subcubeFlip x S i = !x i := by
  simp [subcubeFlip, hi]

private lemma subcubeFlip_not_mem {n : ℕ} (x : Cube n) {S : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ S) : subcubeFlip x S i = x i := by
  simp [subcubeFlip, hi]

private lemma subcubeFlip_involutive {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    subcubeFlip (subcubeFlip x S) S = x := by
  ext i
  by_cases hi : i ∈ S <;> simp [subcubeFlip, hi]

private lemma subcubeFlip_symmDiff {n : ℕ} (x : Cube n) (S T : Finset (Fin n)) :
    subcubeFlip (subcubeFlip x S) T = subcubeFlip x (symmDiff S T) := by
  ext i
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
    simp [subcubeFlip, hS, hT, Finset.mem_symmDiff]

/-- Agreement-matrix entry `M_{xz} = ∏_{i ∈ J, x_i = z_i} X_i` over `MvPolynomial (Fin n) ℝ`. -/
private noncomputable def agreeEntry (J : Finset (Fin n)) (x z : Cube n) :
    MvPolynomial (Fin n) ℝ :=
  ∏ i ∈ J, if x i = z i then X i else 1

private lemma agreeEntry_diag (J : Finset (Fin n)) (x : Cube n) :
    agreeEntry J x x = ∏ i ∈ J, X i := by
  simp [agreeEntry]

private lemma agreeEntry_eq_monomial (J : Finset (Fin n)) (x z : Cube n) :
    agreeEntry J x z =
      monomial (∑ i ∈ J.filter (fun i => x i = z i), Finsupp.single i 1) (1 : ℝ) := by
  unfold agreeEntry
  rw [← Finset.prod_filter_mul_prod_filter_not J (fun i => x i = z i)]
  have h1 : ∏ i ∈ J.filter (fun i => x i = z i), (if x i = z i then X i else (1 : MvPolynomial (Fin n) ℝ)) =
      ∏ i ∈ J.filter (fun i => x i = z i), X i := by
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [(Finset.mem_filter.mp hi).2]
  have h2 : ∏ i ∈ J.filter (fun i => ¬x i = z i), (if x i = z i then X i else (1 : MvPolynomial (Fin n) ℝ)) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    simp [(Finset.mem_filter.mp hi).2]
  rw [h1, h2, mul_one]
  induction (J.filter (fun i => x i = z i)) using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
      rw [X, monomial_mul_monomial, one_mul, add_comm]

private lemma agreeEntry_comm (J : Finset (Fin n)) (x z : Cube n) :
    agreeEntry J x z = agreeEntry J z x := by
  unfold agreeEntry
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [eq_comm]

private lemma agreeEntry_single_step (J : Finset (Fin n)) {i : Fin n} (hi : i ∈ J)
    (x z : Cube n) :
    agreeEntry J x z - X i * agreeEntry J (bitFlip x i) z =
      if x i = z i then 0 else (1 - X i ^ 2) * agreeEntry J x z := by
  unfold agreeEntry
  rw [← Finset.mul_prod_erase J _ hi, ← Finset.mul_prod_erase J _ hi]
  have hrest : ∏ j ∈ J.erase i, (if bitFlip x i j = z j then X j else (1 : MvPolynomial (Fin n) ℝ)) =
      ∏ j ∈ J.erase i, (if x j = z j then X j else 1) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [bitFlip_other x (Finset.ne_of_mem_erase hj)]
  rw [hrest, bitFlip_same]
  cases hxi : x i <;> cases hzi : z i <;> simp <;> ring

private lemma agreeEntry_subset_identity (J K : Finset (Fin n)) (hKJ : K ⊆ J) (x z : Cube n) :
    ∑ S ∈ K.powerset, (-1 : MvPolynomial (Fin n) ℝ) ^ S.card * (∏ i ∈ S, X i) *
      agreeEntry J (subcubeFlip x S) z =
      (if ∀ i ∈ K, x i ≠ z i then 1 else 0) * agreeEntry J x z *
        ∏ i ∈ K, (1 - X i ^ 2) := by
  induction K using Finset.induction_on generalizing x with
  | empty => simp [subcubeFlip_empty]
  | @insert i K hi ih =>
      have hKsub : K ⊆ J := Finset.Subset.trans (Finset.subset_insert i K) hKJ
      have hiJ : i ∈ J := hKJ (Finset.mem_insert_self i K)
      rw [Finset.powerset_insert]
      have hdisj : Disjoint K.powerset (Finset.image (insert i) K.powerset) := by
        rw [Finset.disjoint_left]
        intro S hS1 hS2
        rw [Finset.mem_image] at hS2
        obtain ⟨T, hT, rfl⟩ := hS2
        exact hi (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self i T))
      rw [Finset.sum_union hdisj, Finset.sum_image]
      · have ih1 := ih hKsub x
        have hpart2 : ∑ S ∈ K.powerset, (-1 : MvPolynomial (Fin n) ℝ) ^ (insert i S).card *
            (∏ j ∈ insert i S, X j) * agreeEntry J (subcubeFlip x (insert i S)) z =
            - X i * ∑ S ∈ K.powerset, (-1 : MvPolynomial (Fin n) ℝ) ^ S.card *
              (∏ j ∈ S, X j) * agreeEntry J (bitFlip (subcubeFlip x S) i) z := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS => ?_
          have hiS : i ∉ S := fun h => hi (Finset.mem_powerset.mp hS h)
          rw [Finset.card_insert_of_notMem hiS, Finset.prod_insert hiS, subcubeFlip_insert x hiS]
          rw [pow_succ]
          ring
        have hstep : ∑ S ∈ K.powerset, (-1 : MvPolynomial (Fin n) ℝ) ^ S.card * (∏ j ∈ S, X j) *
            (agreeEntry J (subcubeFlip x S) z - X i * agreeEntry J (bitFlip (subcubeFlip x S) i) z) =
            (if ∀ j ∈ K, x j ≠ z j then 1 else 0) *
              (if x i = z i then 0 else (1 - X i ^ 2) * agreeEntry J x z) *
              ∏ j ∈ K, (1 - X j ^ 2) := by
          have hcon : ∀ S ∈ K.powerset,
              agreeEntry J (subcubeFlip x S) z - X i * agreeEntry J (bitFlip (subcubeFlip x S) i) z =
                if x i = z i then 0 else (1 - X i ^ 2) * agreeEntry J (subcubeFlip x S) z := by
            intro S hS
            have hiS : i ∉ S := fun h => hi (Finset.mem_powerset.mp hS h)
            rw [agreeEntry_single_step J hiJ (subcubeFlip x S) z, subcubeFlip_not_mem x hiS]
          calc
            ∑ S ∈ K.powerset, (-1 : MvPolynomial (Fin n) ℝ) ^ S.card * (∏ j ∈ S, X j) *
                (agreeEntry J (subcubeFlip x S) z - X i * agreeEntry J (bitFlip (subcubeFlip x S) i) z)
                = ∑ S ∈ K.powerset, (-1 : MvPolynomial (Fin n) ℝ) ^ S.card * (∏ j ∈ S, X j) *
                    (if x i = z i then 0 else (1 - X i ^ 2) * agreeEntry J (subcubeFlip x S) z) :=
                  Finset.sum_congr rfl fun S hS => by rw [hcon S hS]
            _ = (if x i = z i then 0 else (1 - X i ^ 2)) *
                  ∑ S ∈ K.powerset, (-1 : MvPolynomial (Fin n) ℝ) ^ S.card * (∏ j ∈ S, X j) *
                    agreeEntry J (subcubeFlip x S) z := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun S _ => ?_
                  split_ifs <;> ring
            _ = (if x i = z i then 0 else (1 - X i ^ 2)) *
                  ((if ∀ j ∈ K, x j ≠ z j then 1 else 0) * agreeEntry J x z *
                    ∏ j ∈ K, (1 - X j ^ 2)) := by rw [ih1]
            _ = (if ∀ j ∈ K, x j ≠ z j then 1 else 0) *
                  (if x i = z i then 0 else (1 - X i ^ 2) * agreeEntry J x z) *
                  ∏ j ∈ K, (1 - X j ^ 2) := by
                  split_ifs <;> ring
        have hsumsplit : ∑ S ∈ K.powerset, (-1 : MvPolynomial (Fin n) ℝ) ^ S.card * (∏ j ∈ S, X j) *
              agreeEntry J (subcubeFlip x S) z +
            ∑ S ∈ K.powerset, (-1 : MvPolynomial (Fin n) ℝ) ^ (insert i S).card *
              (∏ j ∈ insert i S, X j) * agreeEntry J (subcubeFlip x (insert i S)) z =
            ∑ S ∈ K.powerset, (-1 : MvPolynomial (Fin n) ℝ) ^ S.card * (∏ j ∈ S, X j) *
              (agreeEntry J (subcubeFlip x S) z - X i * agreeEntry J (bitFlip (subcubeFlip x S) i) z) := by
          rw [hpart2, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun S _ => by ring
        rw [hsumsplit, hstep, Finset.prod_insert hi]
        by_cases hxi : x i = z i
        · simp [hxi]
        · have hne : x i ≠ z i := hxi
          by_cases hK : ∀ j ∈ K, x j ≠ z j
          · have hall : ∀ j ∈ insert i K, x j ≠ z j := by
              intro j hj
              rcases Finset.mem_insert.mp hj with rfl | hjK
              · exact hne
              · exact hK j hjK
            simp [hxi]; ring_nf
          · have hnot : ¬∀ j ∈ insert i K, x j ≠ z j := fun h =>
              hK fun j hjK => h j (Finset.mem_insert_of_mem hjK)
            simp [hxi, hK]
      · intro A hA B hB hab
        have hAi : i ∉ A := fun h => hi (Finset.mem_powerset.mp hA h)
        have hBi : i ∉ B := fun h => hi (Finset.mem_powerset.mp hB h)
        have := congrArg (fun S => S.erase i) hab
        simpa [Finset.erase_insert hAi, Finset.erase_insert hBi] using this

end AgreementMatrix

section MatrixDeterminantBounds

open Matrix

private noncomputable def agreeMat {n : ℕ} (J : Finset (Fin n)) (X₁ : Finset (Cube n)) :
    Matrix X₁ X₁ (MvPolynomial (Fin n) ℝ) :=
  fun x z => agreeEntry J x.1 z.1

private def totDeg {n : ℕ} (d : Fin n →₀ ℕ) : ℕ :=
  d.sum (fun _ k => k)

private lemma totDeg_add {n : ℕ} (d₁ d₂ : Fin n →₀ ℕ) :
    totDeg (d₁ + d₂) = totDeg d₁ + totDeg d₂ := by
  unfold totDeg
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private lemma agreeMat_det_ne_zero {n : ℕ} (J : Finset (Fin n)) (X₁ : Finset (Cube n))
    (hJ : ∀ x ∈ X₁, ∀ z ∈ X₁, x ≠ z → ∃ i ∈ J, x i ≠ z i) :
    (agreeMat J X₁).det ≠ 0 := by
  let diagMon : Fin n →₀ ℕ := ∑ i ∈ J, Finsupp.single i X₁.card
  have hcoeff : (agreeMat J X₁).det.coeff diagMon = 1 := by
    rw [Matrix.det_apply]
    simp only [coeff_sum, coeff_smul]
    rw [Finset.sum_eq_single (1 : Equiv.Perm X₁)]
    · simp only [Equiv.Perm.sign_one, Equiv.Perm.coe_one,
        id_eq, agreeMat, agreeEntry_diag]
      have hprod : ∏ _x : X₁, ∏ i ∈ J, (X i : MvPolynomial (Fin n) ℝ) =
          monomial diagMon (1 : ℝ) := by
        have h1 : ∏ _x : X₁, ∏ i ∈ J, (X i : MvPolynomial (Fin n) ℝ) =
            ∏ i ∈ J, (X i : MvPolynomial (Fin n) ℝ) ^ X₁.card := by
          rw [Finset.prod_comm]
          simp [Finset.prod_const]
        rw [h1]
        clear h1 hJ
        dsimp only [diagMon]
        induction J using Finset.induction_on with
        | empty => simp
        | @insert i J' hi ih =>
            rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
            rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, add_comm]
      rw [hprod, coeff_monomial]
      simp
    · intro σ _ hσ1
      have hex : ∃ x₀ : X₁, σ x₀ ≠ x₀ := by
        by_contra h
        apply hσ1
        exact Equiv.Perm.ext fun x => not_not.mp fun hne => h ⟨x, hne⟩
      obtain ⟨x₀, hx₀⟩ := hex
      have hne_cube : x₀.1 ≠ (σ x₀).1 := fun h => hx₀ (Subtype.ext h).symm
      obtain ⟨i₀, hi₀J, hi₀ne⟩ := hJ x₀.1 x₀.2 (σ x₀).1 (σ x₀).2 hne_cube
      have hprod_mon : ∏ x : X₁, agreeMat J X₁ (σ x) x =
          monomial (∑ x : X₁, ∑ i ∈ J.filter (fun i => x.1 i = (σ x).1 i), Finsupp.single i 1)
            (1 : ℝ) := by
        have hterm : ∀ x : X₁, agreeMat J X₁ (σ x) x =
            monomial (∑ i ∈ J.filter (fun i => x.1 i = (σ x).1 i), Finsupp.single i 1) (1 : ℝ) :=
          fun x => by rw [agreeMat, agreeEntry_comm, agreeEntry_eq_monomial]
        simp_rw [hterm]
        induction (Finset.univ : Finset X₁) using Finset.induction_on with
        | empty => simp
        | @insert x S hx ih =>
            rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, monomial_mul_monomial, one_mul, add_comm]
      rw [hprod_mon, coeff_monomial]
      have hne_mon : (∑ x : X₁, ∑ i ∈ J.filter (fun i => x.1 i = (σ x).1 i), Finsupp.single i 1) ≠
          diagMon := by
        intro heq
        have heval := congrArg (fun f : Fin n →₀ ℕ => f i₀) heq
        dsimp only [diagMon] at heval
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply] at heval
        have hrhs : (∑ i ∈ J, if i = i₀ then X₁.card else 0) = X₁.card := by
          rw [Finset.sum_ite_eq']
          simp [hi₀J]
        rw [hrhs] at heval
        have hlhs_lt : (∑ x : X₁, ∑ i ∈ J.filter (fun i => x.1 i = (σ x).1 i),
            if i = i₀ then (1 : ℕ) else 0) < X₁.card := by
          have hle : ∀ x : X₁, (∑ i ∈ J.filter (fun i => x.1 i = (σ x).1 i),
              if i = i₀ then (1 : ℕ) else 0) ≤ 1 := by
            intro x
            rw [Finset.sum_ite_eq']
            split_ifs <;> omega
          have hx0_zero : (∑ i ∈ J.filter (fun i => x₀.1 i = (σ x₀).1 i),
              if i = i₀ then (1 : ℕ) else 0) = 0 := by
            rw [Finset.sum_ite_eq']
            simp [hi₀ne]
          have hsplit_sum : (∑ x : X₁, ∑ i ∈ J.filter (fun i => x.1 i = (σ x).1 i),
              if i = i₀ then (1 : ℕ) else 0) =
              (∑ i ∈ J.filter (fun i => x₀.1 i = (σ x₀).1 i), if i = i₀ then (1 : ℕ) else 0) +
              ∑ x ∈ Finset.univ.erase x₀,
                ∑ i ∈ J.filter (fun i => x.1 i = (σ x).1 i), if i = i₀ then (1 : ℕ) else 0 := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀)]
          rw [hsplit_sum, hx0_zero, zero_add]
          have hle_sum : ∑ x ∈ Finset.univ.erase x₀,
              (∑ i ∈ J.filter (fun i => x.1 i = (σ x).1 i), if i = i₀ then (1 : ℕ) else 0) ≤
              ∑ _x ∈ Finset.univ.erase x₀, (1 : ℕ) :=
            Finset.sum_le_sum fun x _ => hle x
          have hcard_lt : (Finset.univ.erase x₀ : Finset X₁).card < X₁.card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, Fintype.card_coe]
            have hpos : 0 < X₁.card := Finset.card_pos.mpr ⟨x₀.1, x₀.2⟩
            omega
          simp only [Finset.sum_const, smul_eq_mul, mul_one] at hle_sum
          omega
        omega
      split_ifs with heq
      · exfalso
        apply hne_mon
        simpa [Finset.univ_eq_attach] using heq
      · simp
    · simp
  intro h0
  rw [h0] at hcoeff
  simp at hcoeff

private lemma det_updateRow_sub_smul_set {α R : Type*} [DecidableEq α] [Fintype α]
    [CommRing R] (S : Finset α) (f : α → α) (hf_not : ∀ x ∈ S, f x ∉ S)
    (c : R) (A : Matrix α α R) :
    Matrix.det (fun x z => if x ∈ S then A x z - c * A (f x) z else A x z) = A.det := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x₀ S hx₀ ih =>
      have hfS : ∀ y ∈ S, f y ∉ S := fun y hy hmem =>
        hf_not y (Finset.mem_insert_of_mem hy) (Finset.mem_insert_of_mem hmem)
      have hfx_not : f x₀ ∉ insert x₀ S := hf_not x₀ (Finset.mem_insert_self x₀ S)
      have hfx_ne : f x₀ ≠ x₀ := fun h => hfx_not (by rw [h]; exact Finset.mem_insert_self x₀ S)
      have hfx_not_S : f x₀ ∉ S := fun h => hfx_not (Finset.mem_insert_of_mem h)
      let B : Matrix α α R := fun y z => if y ∈ S then A y z - c * A (f y) z else A y z
      have hupd : (fun y z => if y ∈ insert x₀ S then A y z - c * A (f y) z else A y z) =
          B.updateRow x₀ (B x₀ + (-c) • B (f x₀)) := by
        ext y z
        by_cases hyx : y = x₀
        · subst hyx
          simp [B, hx₀, hfx_not_S, sub_eq_add_neg, Matrix.updateRow, Function.update]
        · simp [B, hyx, Matrix.updateRow, Function.update]
      rw [hupd, Matrix.det_updateRow_add_smul_self B hfx_ne.symm, ih hfS]

private lemma det_smul_rows_set {α R : Type*} [DecidableEq α] [Fintype α] [CommRing R]
    (S : Finset α) (c : R) (A : Matrix α α R) :
    Matrix.det (fun x z => if x ∈ S then c * A x z else A x z) = c ^ S.card * A.det := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x₀ S hx₀ ih =>
      let B : Matrix α α R := fun y z => if y ∈ S then c * A y z else A y z
      have hupd : (fun y z => if y ∈ insert x₀ S then c * A y z else A y z) =
          B.updateRow x₀ (c • B x₀) := by
        ext y z
        by_cases hyx : y = x₀
        · subst hyx; simp [B, hx₀, Matrix.updateRow, Function.update]
        · simp [B, hyx, Matrix.updateRow, Function.update]
      have hself : B.updateRow x₀ (B x₀) = B := by
        ext y z
        by_cases hyx : y = x₀
        · subst hyx; simp [Matrix.updateRow, Function.update]
        · simp [hyx, Matrix.updateRow, Function.update]
      rw [hupd, Matrix.det_updateRow_smul, hself, ih, Finset.card_insert_of_notMem hx₀, pow_succ']
      ring

end MatrixDeterminantBounds

section DegreeAndMinMonomial

private noncomputable def leadSlice {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ d ∈ p.support.filter (fun d => d i = p.degreeOf i), monomial d (p.coeff d)

private lemma leadSlice_ne_zero {n : ℕ} (i : Fin n) {p : MvPolynomial (Fin n) ℝ} (hp : p ≠ 0) :
    leadSlice i p ≠ 0 := by
  have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  obtain ⟨d₀, hd₀_mem, hd₀_max⟩ := Finset.exists_max_image p.support (fun d => d i) hne
  have hdeg : d₀ i = p.degreeOf i := by
    rw [MvPolynomial.degreeOf_eq_sup]
    exact le_antisymm (Finset.le_sup (f := fun d : Fin n →₀ ℕ => d i) hd₀_mem)
      (Finset.sup_le fun d hd => hd₀_max d hd)
  have hcoeff : (leadSlice i p).coeff d₀ = p.coeff d₀ := by
    unfold leadSlice
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single d₀]
    · simp
    · intro d _ hd; simp [hd]
    · intro hd0; exfalso; exact hd0 (Finset.mem_filter.mpr ⟨hd₀_mem, hdeg⟩)
  intro h0
  rw [h0, MvPolynomial.coeff_zero] at hcoeff
  exact (MvPolynomial.mem_support_iff.mp hd₀_mem) hcoeff.symm

private lemma degreeOf_mul_eq {n : ℕ} (i : Fin n) {p q : MvPolynomial (Fin n) ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).degreeOf i = p.degreeOf i + q.degreeOf i := by
  apply le_antisymm (MvPolynomial.degreeOf_mul_le i p q)
  have hlead_ne : leadSlice i p * leadSlice i q ≠ 0 :=
    mul_ne_zero (leadSlice_ne_zero i hp) (leadSlice_ne_zero i hq)
  obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hlead_ne
  have hdi : d i = p.degreeOf i + q.degreeOf i := by
    have hcoeff_ne : (leadSlice i p * leadSlice i q).coeff d ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hd
    rw [MvPolynomial.coeff_mul] at hcoeff_ne
    obtain ⟨⟨d₁, d₂⟩, hmem, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff_ne
    have hd12 : d₁ + d₂ = d := (Finset.mem_antidiagonal.mp hmem)
    have h1 : d₁ ∈ (leadSlice i p).support := by
      by_contra h
      have : (leadSlice i p).coeff d₁ = 0 := MvPolynomial.notMem_support_iff.mp h
      simp [this] at hterm
    have h2 : d₂ ∈ (leadSlice i q).support := by
      by_contra h
      have : (leadSlice i q).coeff d₂ = 0 := MvPolynomial.notMem_support_iff.mp h
      simp [this] at hterm
    have hd1i : d₁ i = p.degreeOf i := by
      unfold leadSlice at h1
      have h1' := MvPolynomial.mem_support_iff.mp h1
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at h1'
      obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1'
      split_ifs at hne with hed
      · subst hed; exact (Finset.mem_filter.mp he).2
      · contradiction
    have hd2i : d₂ i = q.degreeOf i := by
      unfold leadSlice at h2
      have h2' := MvPolynomial.mem_support_iff.mp h2
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at h2'
      obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2'
      split_ifs at hne with hed
      · subst hed; exact (Finset.mem_filter.mp he).2
      · contradiction
    rw [← hd12, Finsupp.coe_add, Pi.add_apply, hd1i, hd2i]
  have hcoeff_eq : (p * q).coeff d = (leadSlice i p * leadSlice i q).coeff d := by
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun ⟨d₁, d₂⟩ hmem => ?_
    have hd12 : d₁ + d₂ = d := Finset.mem_antidiagonal.mp hmem
    have hsumi : d₁ i + d₂ i = p.degreeOf i + q.degreeOf i := by
      rw [← hdi, ← hd12, Finsupp.coe_add, Pi.add_apply]
    by_cases h1 : d₁ ∈ p.support
    · by_cases h2 : d₂ ∈ q.support
      · have hle1 : d₁ i ≤ p.degreeOf i := MvPolynomial.le_degreeOf_of_mem_support i h1
        have hle2 : d₂ i ≤ q.degreeOf i := MvPolynomial.le_degreeOf_of_mem_support i h2
        have heq1 : d₁ i = p.degreeOf i := by omega
        have heq2 : d₂ i = q.degreeOf i := by omega
        have hc1 : (leadSlice i p).coeff d₁ = p.coeff d₁ := by
          unfold leadSlice
          simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
          rw [Finset.sum_eq_single d₁]
          · simp
          · intro e _ hed; simp [hed]
          · intro hd1; exfalso; exact hd1 (Finset.mem_filter.mpr ⟨h1, heq1⟩)
        have hc2 : (leadSlice i q).coeff d₂ = q.coeff d₂ := by
          unfold leadSlice
          simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
          rw [Finset.sum_eq_single d₂]
          · simp
          · intro e _ hed; simp [hed]
          · intro hd2; exfalso; exact hd2 (Finset.mem_filter.mpr ⟨h2, heq2⟩)
        rw [hc1, hc2]
      · have hq0 : q.coeff d₂ = 0 := MvPolynomial.notMem_support_iff.mp h2
        have hlq0 : (leadSlice i q).coeff d₂ = 0 := by
          unfold leadSlice
          simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
          refine Finset.sum_eq_zero fun e he => ?_
          split_ifs with hed
          · subst hed; exfalso; exact h2 (Finset.mem_filter.mp he).1
          · rfl
        rw [hq0, hlq0, mul_zero, mul_zero]
    · have hp0 : p.coeff d₁ = 0 := MvPolynomial.notMem_support_iff.mp h1
      have hlp0 : (leadSlice i p).coeff d₁ = 0 := by
        unfold leadSlice
        simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        refine Finset.sum_eq_zero fun e he => ?_
        split_ifs with hed
        · subst hed; exfalso; exact h1 (Finset.mem_filter.mp he).1
        · rfl
      rw [hp0, hlp0, zero_mul, zero_mul]
  have hd_pq : d ∈ (p * q).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff_eq]
    exact MvPolynomial.mem_support_iff.mp hd
  rw [← hdi]
  exact MvPolynomial.le_degreeOf_of_mem_support i hd_pq

private lemma one_sub_X_sq_pow_decomp {n : ℕ} (i : Fin n) (r : ℕ) :
    ∃ Q : MvPolynomial (Fin n) ℝ,
      (1 - (X i : MvPolynomial (Fin n) ℝ) ^ 2) ^ r = 1 + Q ∧
      ∀ d ∈ Q.support, 0 < totDeg d := by
  induction r with
  | zero =>
      refine ⟨0, by simp, fun d hd => by simp at hd⟩
  | succ r ih =>
      obtain ⟨Q, hQeq, hQdeg⟩ := ih
      refine ⟨Q - X i ^ 2 - X i ^ 2 * Q, ?_, ?_⟩
      · rw [pow_succ, hQeq]; ring
      · intro d hd
        have hd_ne := MvPolynomial.mem_support_iff.mp hd
        rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub] at hd_ne
        by_cases hQ : d ∈ Q.support
        · exact hQdeg d hQ
        · by_cases hX : d ∈ (X i ^ 2 : MvPolynomial (Fin n) ℝ).support
          · rw [X_pow_eq_monomial, MvPolynomial.support_monomial] at hX
            simp at hX
            subst hX
            simp [totDeg]
          · have h2 : d ∈ (X i ^ 2 * Q).support := by
              rw [MvPolynomial.mem_support_iff]
              intro h0
              simp [MvPolynomial.notMem_support_iff.mp hQ,
                MvPolynomial.notMem_support_iff.mp hX, h0] at hd_ne
            have hmul := MvPolynomial.support_mul (X i ^ 2) Q h2
            obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hmul
            rw [totDeg_add]
            have hb_pos := hQdeg b hb
            omega

private lemma one_sub_X_sq_pow_degreeOf {n : ℕ} (i : Fin n) (r : ℕ) :
    ((1 - (X i : MvPolynomial (Fin n) ℝ) ^ 2) ^ r).degreeOf i = 2 * r := by
  induction r with
  | zero => simp
  | succ r ih =>
      have h1 : (1 - (X i : MvPolynomial (Fin n) ℝ) ^ 2) ≠ 0 := by
        intro h
        have hc := congrArg (MvPolynomial.eval 0) h
        simp at hc
      have h2 : (1 - (X i : MvPolynomial (Fin n) ℝ) ^ 2) ^ r ≠ 0 := pow_ne_zero r h1
      rw [pow_succ, degreeOf_mul_eq i h2 h1, ih]
      have hdeg1 : (1 - (X i : MvPolynomial (Fin n) ℝ) ^ 2).degreeOf i = 2 := by
        apply le_antisymm
        · refine le_trans (MvPolynomial.degreeOf_sub_le _ _ _) ?_
          simp [X_pow_eq_monomial, MvPolynomial.degreeOf_monomial_eq]
        · have hmem : Finsupp.single i 2 ∈ (1 - (X i : MvPolynomial (Fin n) ℝ) ^ 2).support := by
            rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_one,
              X_pow_eq_monomial, MvPolynomial.coeff_monomial]
            have hne : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 2 := by
              intro h
              have := congrArg (fun f : Fin n →₀ ℕ => f i) h
              simp at this
            simp [hne]
          simpa using MvPolynomial.le_degreeOf_of_mem_support i hmem
      omega

private lemma minDeg_mem_factor {n : ℕ} (i : Fin n) (r : ℕ) (P : MvPolynomial (Fin n) ℝ)
    {d_min : Fin n →₀ ℕ}
    (hmin_mem : d_min ∈ ((1 - (X i : MvPolynomial (Fin n) ℝ) ^ 2) ^ r * P).support)
    (hmin : ∀ d ∈ ((1 - (X i : MvPolynomial (Fin n) ℝ) ^ 2) ^ r * P).support,
      totDeg d_min ≤ totDeg d) :
    d_min ∈ P.support := by
  obtain ⟨Q, hQeq, hQdeg⟩ := one_sub_X_sq_pow_decomp i r
  have hprod : (1 - (X i : MvPolynomial (Fin n) ℝ) ^ 2) ^ r * P = P + Q * P := by
    rw [hQeq, add_mul, one_mul]
  rw [hprod] at hmin_mem hmin
  by_contra hnot
  have hQP_mem : d_min ∈ (Q * P).support := by
    have := MvPolynomial.support_add hmin_mem
    rcases Finset.mem_union.mp this with hP | hQP
    · exact absurd hP hnot
    · exact hQP
  have hmul_sub := MvPolynomial.support_mul Q P hQP_mem
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp hmul_sub
  have hP_ne : P.support.Nonempty := ⟨b, hb⟩
  obtain ⟨b_min, hb_min_mem, hb_min⟩ := Finset.exists_min_image P.support totDeg hP_ne
  have hb_lt : totDeg b_min < totDeg d_min := by
    rw [← hab, totDeg_add]
    have ha_pos := hQdeg a ha
    have := hb_min b hb
    omega
  have hb_not_QP : b_min ∉ (Q * P).support := by
    intro hmem
    obtain ⟨a', ha', b', hb', hab'⟩ := Finset.mem_add.mp (MvPolynomial.support_mul Q P hmem)
    have := congrArg totDeg hab'
    rw [totDeg_add] at this
    have ha'_pos := hQdeg a' ha'
    have := hb_min b' hb'
    omega
  have hb_in_sum : b_min ∈ (P + Q * P).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add,
      MvPolynomial.notMem_support_iff.mp hb_not_QP, add_zero]
    exact MvPolynomial.mem_support_iff.mp hb_min_mem
  have := hmin b_min hb_in_sum
  omega

end DegreeAndMinMonomial

section WeightAndRowReplacement

open Matrix

private noncomputable def monWeight {n : ℕ} (w : Fin n → ℝ) (d : Fin n →₀ ℕ) : ℝ :=
  d.sum (fun i k => w i * (k : ℝ))

private lemma monWeight_add {n : ℕ} (w : Fin n → ℝ) (d₁ d₂ : Fin n →₀ ℕ) :
    monWeight w (d₁ + d₂) = monWeight w d₁ + monWeight w d₂ := by
  unfold monWeight
  exact Finsupp.sum_add_index' (fun _ => by ring) (fun _ _ _ => by rw [Nat.cast_add]; ring)

private lemma monWeight_single {n : ℕ} (w : Fin n → ℝ) (i : Fin n) (k : ℕ) :
    monWeight w (Finsupp.single i k) = w i * (k : ℝ) := by
  unfold monWeight
  simp [Finsupp.sum_single_index]

private lemma monWeight_nonneg {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (d : Fin n →₀ ℕ) : 0 ≤ monWeight w d := by
  unfold monWeight
  exact Finsupp.sum_nonneg fun i _ => mul_nonneg (hw i) (Nat.cast_nonneg _)

private lemma monWeight_lower_of_sum {n : ℕ} {w : Fin n → ℝ} (_hw : ∀ i, 0 ≤ w i)
    {c : ℝ} {p q : MvPolynomial (Fin n) ℝ}
    (hp : ∀ d ∈ p.support, c ≤ monWeight w d)
    (hq : ∀ d ∈ q.support, 0 ≤ monWeight w d) :
    ∀ d ∈ (p * q).support, c ≤ monWeight w d := by
  intro d hd
  have hmul := MvPolynomial.support_mul p q hd
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hmul
  rw [monWeight_add]
  have := hp a ha
  have := hq b hb
  linarith

private lemma monWeight_lower_prod {α : Type*} {n : ℕ} {w : Fin n → ℝ} (_hw : ∀ i, 0 ≤ w i)
    (S : Finset α) (f : α → MvPolynomial (Fin n) ℝ) (c : α → ℝ) (hc : ∀ a ∈ S, 0 ≤ c a)
    (hf : ∀ a ∈ S, ∀ d ∈ (f a).support, c a ≤ monWeight w d) :
    ∀ d ∈ (∏ a ∈ S, f a).support, (∑ a ∈ S, c a) ≤ monWeight w d := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      intro d hd
      simp only [Finset.prod_empty, MvPolynomial.support_one, Finset.mem_singleton] at hd
      subst hd
      simp [monWeight]
  | @insert a S ha ih =>
      intro d hd
      rw [Finset.prod_insert ha] at hd
      rw [Finset.sum_insert ha]
      have hmul := MvPolynomial.support_mul (f a) (∏ b ∈ S, f b) hd
      obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.mp hmul
      rw [monWeight_add]
      have hca := hf a (Finset.mem_insert_self a S) d₁ hd₁
      have hS := ih (fun b hb => hc b (Finset.mem_insert_of_mem hb))
        (fun b hb => hf b (Finset.mem_insert_of_mem hb)) d₂ hd₂
      linarith

private lemma det_monWeight_lower {α : Type*} [DecidableEq α] [Fintype α]
    {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (A : Matrix α α (MvPolynomial (Fin n) ℝ)) (c : α → ℝ)
    (hc : ∀ x, 0 ≤ c x)
    (hA : ∀ x z, ∀ d ∈ (A x z).support, c x ≤ monWeight w d) :
    ∀ d ∈ A.det.support, (∑ x : α, c x) ≤ monWeight w d := by
  intro d hd
  rw [Matrix.det_apply] at hd
  have hd_ne : (∑ σ : Equiv.Perm α, Equiv.Perm.sign σ • ∏ i, A (σ i) i).coeff d ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hd
  rw [MvPolynomial.coeff_sum] at hd_ne
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd_ne
  rw [MvPolynomial.coeff_smul] at hσ
  have hprod_ne : (∏ i, A (σ i) i).coeff d ≠ 0 := fun h0 => by simp [h0] at hσ
  have hprod := monWeight_lower_prod hw Finset.univ (fun i => A (σ i) i)
    (fun i => c (σ i)) (fun i _ => hc (σ i))
    (fun i _ d' hd' => hA (σ i) i d' hd') d (MvPolynomial.mem_support_iff.mpr hprod_ne)
  have hsum_eq : ∑ i : α, c (σ i) = ∑ x : α, c x :=
    Fintype.sum_bijective σ σ.bijective _ _ (fun _ => rfl)
  linarith

private lemma agreeMat_perm_det_minDeg {n : ℕ} (J : Finset (Fin n)) (X₁ : Finset (Cube n))
    (g : X₁ → Cube n) (hg : ∀ x, g x ∈ X₁) (d_min : Fin n →₀ ℕ)
    (hmin : ∀ d ∈ (agreeMat J X₁).det.support, totDeg d_min ≤ totDeg d) :
    ∀ d ∈ (Matrix.det (fun x z : X₁ => agreeEntry J (g x) z.1)).support,
      totDeg d_min ≤ totDeg d := by
  intro d hd
  by_cases hinj : Function.Injective g
  · let e : Equiv.Perm X₁ :=
      Equiv.ofBijective (fun x => ⟨g x, hg x⟩)
        (Finite.injective_iff_bijective.mp fun x y hxy =>
          hinj (congrArg Subtype.val hxy))
    have hmat : (fun x z : X₁ => agreeEntry J (g x) z.1) =
        (agreeMat J X₁).submatrix e id := by
      ext x z
      simp [e, agreeMat]
    rw [hmat, Matrix.det_permute] at hd
    rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h
    · simp only [h, Units.val_one, Int.cast_one, one_mul] at hd
      exact hmin d hd
    · simp only [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
        MvPolynomial.support_neg] at hd
      exact hmin d hd
  · rw [Function.not_injective_iff] at hinj
    obtain ⟨x₁, x₂, hgx, hne⟩ := hinj
    have h0 : Matrix.det (fun x z : X₁ => agreeEntry J (g x) z.1) = 0 :=
      Matrix.det_zero_of_row_eq hne (funext fun z => by simp [hgx])
    rw [h0, MvPolynomial.support_zero] at hd
    simp at hd

private lemma det_updateRow_finset_sum {α β R : Type*} [DecidableEq α] [Fintype α] [CommRing R]
    (A : Matrix α α R) (i : α) (s : Finset β) (b : β → α → R) :
    (A.updateRow i (∑ k ∈ s, b k)).det = ∑ k ∈ s, (A.updateRow i (b k)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact Matrix.det_eq_zero_of_row_eq_zero i (fun j => by simp)
  | @insert k s hk ih =>
      rw [Finset.sum_insert hk, Matrix.det_updateRow_add, ih, Finset.sum_insert hk]

private lemma prod_X_eq_monomial {n : ℕ} (S : Finset (Fin n)) :
    ∏ i ∈ S, (X i : MvPolynomial (Fin n) ℝ) =
      monomial (∑ i ∈ S, Finsupp.single i 1) (1 : ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, X, monomial_mul_monomial, one_mul,
        add_comm]

private lemma row_replacement_minDeg {n : ℕ} (J : Finset (Fin n)) (X₁ : Finset (Cube n))
    (K : X₁ → Finset (Fin n))
    (hsub : ∀ x : X₁, ∀ S ∈ (K x).powerset, subcubeFlip x.1 S ∈ X₁)
    (d_min : Fin n →₀ ℕ)
    (hmin : ∀ d ∈ (agreeMat J X₁).det.support, totDeg d_min ≤ totDeg d)
    (R : Finset X₁) (g : X₁ → Cube n) (hg : ∀ x, g x ∈ X₁) :
    ∃ E : MvPolynomial (Fin n) ℝ,
      Matrix.det (fun x z : X₁ =>
        if x ∈ R then
          ∑ S ∈ (K x).powerset, (-1 : MvPolynomial (Fin n) ℝ) ^ S.card * (∏ i ∈ S, X i) *
            agreeEntry J (subcubeFlip x.1 S) z.1
        else agreeEntry J (g x) z.1) =
      Matrix.det (fun x z : X₁ => agreeEntry J (if x ∈ R then x.1 else g x) z.1) + E ∧
      ∀ d ∈ E.support, totDeg d_min < totDeg d := by
  induction R using Finset.induction_on generalizing g with
  | empty =>
      refine ⟨0, by simp, fun d hd => by simp at hd⟩
  | @insert x₀ R hx₀ ih =>
      let M_R : Matrix X₁ X₁ (MvPolynomial (Fin n) ℝ) := fun x z =>
        if x ∈ R then
          ∑ S ∈ (K x).powerset, (-1 : MvPolynomial (Fin n) ℝ) ^ S.card * (∏ i ∈ S, X i) *
            agreeEntry J (subcubeFlip x.1 S) z.1
        else agreeEntry J (g x) z.1
      let row_rep : X₁ → MvPolynomial (Fin n) ℝ := fun z =>
        ∑ S ∈ (K x₀).powerset, (-1 : MvPolynomial (Fin n) ℝ) ^ S.card * (∏ i ∈ S, X i) *
          agreeEntry J (subcubeFlip x₀.1 S) z.1
      have hupd : (fun x z : X₁ =>
          if x ∈ insert x₀ R then
            ∑ S ∈ (K x).powerset, (-1 : MvPolynomial (Fin n) ℝ) ^ S.card * (∏ i ∈ S, X i) *
              agreeEntry J (subcubeFlip x.1 S) z.1
          else agreeEntry J (g x) z.1) =
          Matrix.updateRow M_R x₀ row_rep := by
        ext x z
        by_cases hxx : x = x₀
        · subst hxx; simp [row_rep]
        · simp [Matrix.updateRow, Function.update, M_R, hxx]
      have hrow_split : row_rep = (fun z => agreeEntry J x₀.1 z.1) +
          ∑ S ∈ (K x₀).powerset.erase ∅,
            ((-1 : MvPolynomial (Fin n) ℝ) ^ S.card * (∏ i ∈ S, X i)) •
              (fun z => agreeEntry J (subcubeFlip x₀.1 S) z.1) := by
        ext z
        simp only [row_rep, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr (Finset.empty_subset _))]
        simp [subcubeFlip_empty]
      rw [hupd, hrow_split, Matrix.det_updateRow_add, det_updateRow_finset_sum]
      let g0 : X₁ → Cube n := Function.update g x₀ x₀.1
      have hg0 : ∀ x, g0 x ∈ X₁ := fun x => by
        by_cases hxx : x = x₀
        · subst hxx; simp [g0]
        · simp [g0, hxx, hg x]
      have hmat0 : Matrix.updateRow M_R x₀ (fun z => agreeEntry J x₀.1 z.1) =
          fun x z => if x ∈ R then
            ∑ S ∈ (K x).powerset, (-1 : MvPolynomial (Fin n) ℝ) ^ S.card * (∏ i ∈ S, X i) *
              agreeEntry J (subcubeFlip x.1 S) z.1
          else agreeEntry J (g0 x) z.1 := by
        ext x z
        by_cases hxx : x = x₀
        · subst hxx; simp [hx₀, g0]
        · simp [Matrix.updateRow, Function.update, M_R, g0, hxx]
      obtain ⟨E0, hE0eq, hE0deg⟩ := ih g0 hg0
      rw [hmat0, hE0eq]
      have hif_eq : (fun x z : X₁ => agreeEntry J (if x ∈ R then x.1 else g0 x) z.1) =
          (fun x z : X₁ => agreeEntry J (if x ∈ insert x₀ R then x.1 else g x) z.1) := by
        ext x z
        by_cases hxx : x = x₀
        · subst hxx; simp [g0]
        · simp [g0, hxx]
      rw [hif_eq]
      let E1 := ∑ S ∈ (K x₀).powerset.erase ∅,
        (Matrix.updateRow M_R x₀
          (((-1 : MvPolynomial (Fin n) ℝ) ^ S.card * (∏ i ∈ S, X i)) •
            (fun z => agreeEntry J (subcubeFlip x₀.1 S) z.1))).det
      refine ⟨E0 + E1, by ring, fun d hd => ?_⟩
      rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h0 | h1
      · exact hE0deg d h0
      · have hd_ne : E1.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp h1
        dsimp only [E1] at hd_ne
        rw [MvPolynomial.coeff_sum] at hd_ne
        obtain ⟨S, hSmem, hSd_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd_ne
        have hSd : d ∈ (Matrix.updateRow M_R x₀
            (((-1 : MvPolynomial (Fin n) ℝ) ^ S.card * (∏ i ∈ S, X i)) •
              (fun z => agreeEntry J (subcubeFlip x₀.1 S) z.1))).det.support :=
          MvPolynomial.mem_support_iff.mpr hSd_ne
        have hSne : S ≠ ∅ := (Finset.mem_erase.mp hSmem).1
        have hSsub : S ∈ (K x₀).powerset := (Finset.mem_erase.mp hSmem).2
        rw [Matrix.det_updateRow_smul] at hSd
        let gS : X₁ → Cube n := Function.update g x₀ (subcubeFlip x₀.1 S)
        have hgS : ∀ x, gS x ∈ X₁ := fun x => by
          by_cases hxx : x = x₀
          · subst hxx; simp [gS, hsub x S hSsub]
          · simp [gS, hxx, hg x]
        have hmatS : Matrix.updateRow M_R x₀ (fun z => agreeEntry J (subcubeFlip x₀.1 S) z.1) =
            fun x z => if x ∈ R then
              ∑ T ∈ (K x).powerset, (-1 : MvPolynomial (Fin n) ℝ) ^ T.card * (∏ i ∈ T, X i) *
                agreeEntry J (subcubeFlip x.1 T) z.1
            else agreeEntry J (gS x) z.1 := by
          ext x z
          by_cases hxx : x = x₀
          · subst hxx; simp [hx₀, gS]
          · simp [Matrix.updateRow, Function.update, M_R, gS, hxx]
        obtain ⟨ES, hESeq, hESdeg⟩ := ih gS hgS
        rw [hmatS, hESeq] at hSd
        have hmul := MvPolynomial.support_mul _ _ hSd
        obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hmul
        rw [totDeg_add]
        have ha_pos : 0 < totDeg a := by
          have hnonempty : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSne
          obtain ⟨i₀, hi₀⟩ := hnonempty
          have hneg : (-1 : MvPolynomial (Fin n) ℝ) ^ S.card = C ((-1 : ℝ) ^ S.card) := by simp
          have hprod_mon : (-1 : MvPolynomial (Fin n) ℝ) ^ S.card * (∏ i ∈ S, X i) =
              monomial (∑ i ∈ S, Finsupp.single i 1) ((-1 : ℝ) ^ S.card) := by
            rw [hneg, prod_X_eq_monomial S, C_mul_monomial, mul_one]
          rw [hprod_mon, MvPolynomial.support_monomial] at ha
          split_ifs at ha with hpow
          · exact absurd hpow (pow_ne_zero S.card (by norm_num : (-1 : ℝ) ≠ 0))
          · rw [Finset.mem_singleton] at ha
            subst ha
            have hsum_ge : 1 ≤ totDeg (∑ i ∈ S, Finsupp.single i 1) := by
              rw [← Finset.add_sum_erase S _ hi₀]
              unfold totDeg
              rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
              simp [Finsupp.sum_single_index]
            exact hsum_ge
        have hb_ge : totDeg d_min ≤ totDeg b := by
          rcases Finset.mem_union.mp (MvPolynomial.support_add hb) with hb1 | hb2
          · exact agreeMat_perm_det_minDeg J X₁ (fun x => if x ∈ R then x.1 else gS x)
              (fun x => by split_ifs <;> [exact x.2; exact hgS x]) d_min hmin b hb1
          · exact le_of_lt (hESdeg b hb2)
        omega

end WeightAndRowReplacement

section MainInfluenceTheorems

open Matrix

/-- If `J` separates all distinct points of `X₁` and `K x` is subcube-closed inside `X₁`,
then the row-replaced agreement matrix has nonzero determinant (its minimum-total-degree
monomial survives). -/
theorem agreeMat_subcube_replacement_ne_zero {n : ℕ} (J : Finset (Fin n)) (X₁ : Finset (Cube n))
    (hJ : ∀ x ∈ X₁, ∀ z ∈ X₁, x ≠ z → ∃ i ∈ J, x i ≠ z i)
    (K : X₁ → Finset (Fin n))
    (hsub : ∀ x : X₁, ∀ S ∈ (K x).powerset, subcubeFlip x.1 S ∈ X₁) :
    Matrix.det (fun x z : X₁ =>
      ∑ S ∈ (K x).powerset, (-1 : MvPolynomial (Fin n) ℝ) ^ S.card * (∏ i ∈ S, X i) *
        agreeEntry J (subcubeFlip x.1 S) z.1) ≠ 0 := by
  have hne : (agreeMat J X₁).det ≠ 0 := agreeMat_det_ne_zero J X₁ hJ
  have hsupp : (agreeMat J X₁).det.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
  obtain ⟨d_min, hd_min_mem, hd_min⟩ :=
    Finset.exists_min_image (agreeMat J X₁).det.support totDeg hsupp
  obtain ⟨E, hEeq, hEdeg⟩ :=
    row_replacement_minDeg J X₁ K hsub d_min hd_min Finset.univ (fun x => x.1) (fun x => x.2)
  have hmat_eq : (fun x z : X₁ => agreeEntry J (if x ∈ (Finset.univ : Finset X₁) then x.1 else x.1) z.1) =
      agreeMat J X₁ := by
    ext x z; simp [agreeMat]
  rw [show (fun x z : X₁ =>
      ∑ S ∈ (K x).powerset, (-1 : MvPolynomial (Fin n) ℝ) ^ S.card * (∏ i ∈ S, X i) *
        agreeEntry J (subcubeFlip x.1 S) z.1) =
      (fun x z : X₁ =>
        if x ∈ (Finset.univ : Finset X₁) then
          ∑ S ∈ (K x).powerset, (-1 : MvPolynomial (Fin n) ℝ) ^ S.card * (∏ i ∈ S, X i) *
            agreeEntry J (subcubeFlip x.1 S) z.1
        else agreeEntry J x.1 z.1) from by ext x z; simp]
  rw [hEeq, hmat_eq]
  have hnot : d_min ∉ E.support := fun h => absurd (hEdeg d_min h) (lt_irrefl _)
  intro h0
  have hc := congrArg (fun p : MvPolynomial (Fin n) ℝ => p.coeff d_min) h0
  simp [MvPolynomial.notMem_support_iff.mp hnot] at hc
  exact (MvPolynomial.mem_support_iff.mp hd_min_mem) hc

/-- Binary decision trees over `Cube n` with real-valued leaves. -/
inductive DTree (n : ℕ) : Type
  | leaf (val : ℝ) : DTree n
  | node (coord : Fin n) (left right : DTree n) : DTree n

namespace DTree

def eval {n : ℕ} : DTree n → Cube n → ℝ
  | leaf v, _ => v
  | node j l r, x => if x j then r.eval x else l.eval x

def depth {n : ℕ} : DTree n → ℕ
  | leaf _ => 0
  | node _ l r => 1 + max l.depth r.depth

def queries {n : ℕ} : DTree n → Cube n → Fin n → Bool
  | leaf _, _ => fun _ => false
  | node j l r, x => fun i => (i == j) || (if x j then r.queries x i else l.queries x i)

noncomputable def revealProb {n : ℕ} (T : DTree n) (i : Fin n) : ℝ :=
  expectation (fun x => if T.queries x i then 1 else 0)

lemma queries_count_le_depth {n : ℕ} (T : DTree n) (x : Cube n) :
    (∑ i : Fin n, if T.queries x i then (1 : ℝ) else 0) ≤ T.depth := by
  induction T with
  | leaf v => simp [queries, depth]
  | node j l r ihl ihr =>
      simp only [queries, depth, Nat.cast_add, Nat.cast_one, Nat.cast_max]
      have hsplit : ∀ i : Fin n,
          (if ((i == j) || (if x j then r.queries x i else l.queries x i)) then (1 : ℝ) else 0) ≤
          (if i = j then 1 else 0) +
            (if (if x j then r.queries x i else l.queries x i) then 1 else 0) := by
        intro i
        by_cases hij : i = j
        · simp [hij]; split_ifs <;> norm_num
        · simp [hij]
      calc (∑ i : Fin n, if ((i == j) || (if x j then r.queries x i else l.queries x i)) then (1 : ℝ) else 0)
          ≤ ∑ i : Fin n, ((if i = j then (1 : ℝ) else 0) +
              (if (if x j then r.queries x i else l.queries x i) then 1 else 0)) :=
            Finset.sum_le_sum fun i _ => hsplit i
        _ = (∑ i : Fin n, if i = j then (1 : ℝ) else 0) +
              (∑ i : Fin n, if (if x j then r.queries x i else l.queries x i) then 1 else 0) :=
            Finset.sum_add_distrib
        _ ≤ 1 + max (l.depth : ℝ) (r.depth : ℝ) := by
            have h1 : (∑ i : Fin n, if i = j then (1 : ℝ) else 0) = 1 := by simp
            rw [h1]
            by_cases hxj : x j
            · simp only [hxj, ↓reduceIte]
              linarith [ihr, le_max_right (l.depth : ℝ) (r.depth : ℝ)]
            · simp only [hxj, Bool.false_eq_true, ↓reduceIte]
              linarith [ihl, le_max_left (l.depth : ℝ) (r.depth : ℝ)]

lemma sum_revealProb_le_depth {n : ℕ} (T : DTree n) :
    ∑ i : Fin n, T.revealProb i ≤ T.depth := by
  unfold revealProb
  rw [← expectation_sum]
  calc expectation (fun x => ∑ i : Fin n, if T.queries x i then (1 : ℝ) else 0)
      ≤ expectation (fun _ => (T.depth : ℝ)) :=
        expectation_le_expectation fun x => queries_count_le_depth T x
    _ = T.depth := expectation_const _

end DTree

/-- Total-influence OSSS-type covariance bound: for any `p : Cube n → ℝ` and any `h : Cube n → ℝ`
bounded in `[0, 1]`, `|covariance p h| ≤ (1 / 2) * totalInf1 p`. -/
theorem osss_total_inf1_bound {n : ℕ} (p h : Cube n → ℝ) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1) :
    |covariance p h| ≤ (1 / 2 : ℝ) * totalInf1 p := by
  induction n with
  | zero =>
      have hconst : ∀ f : Cube 0 → ℝ, f = fun _ => f (fun i => Fin.elim0 i) := by
        intro f; ext x; congr 1; ext i; exact Fin.elim0 i
      have hp : p = fun _ => p (fun i => Fin.elim0 i) := hconst p
      have hh0 : h = fun _ => h (fun i => Fin.elim0 i) := hconst h
      rw [hp, hh0]
      unfold covariance totalInf1
      simp [expectation_const]
  | succ n ih =>
      let j₀ : Fin (n + 1) := 0
      let drop0 : Cube n → Cube (n + 1) := fun y => Fin.cons false y
      let drop1 : Cube n → Cube (n + 1) := fun y => Fin.cons true y
      let p0 : Cube n → ℝ := fun y => p (drop0 y)
      let p1 : Cube n → ℝ := fun y => p (drop1 y)
      let h0 : Cube n → ℝ := fun y => h (drop0 y)
      let h1 : Cube n → ℝ := fun y => h (drop1 y)
      have hdrop_exp : ∀ f : Cube (n + 1) → ℝ,
          expectation f = (expectation (fun y : Cube n => f (drop0 y)) +
            expectation (fun y : Cube n => f (drop1 y))) / 2 := by
        intro f
        unfold expectation
        have hsum : ∑ x : Cube (n + 1), f x =
            ∑ y : Cube n, f (drop0 y) + ∑ y : Cube n, f (drop1 y) := by
          rw [Fintype.sum_equiv (Fin.consEquiv (fun _ => Bool)).symm _
            (fun p : Bool × Cube n => f (Fin.cons p.1 p.2))
            (fun p => by simp [Fin.consEquiv])]
          rw [Fintype.sum_prod_type, Fintype.sum_bool]
          ring
        rw [hsum, pow_succ']
        ring
      have hcov : covariance p h =
          (covariance p0 h0 + covariance p1 h1) / 2 +
          ((expectation p1 - expectation p0) * (expectation h1 - expectation h0)) / 4 := by
        unfold covariance
        simp_rw [sub_mul, expectation_sub, expectation_smul]
        rw [hdrop_exp (fun x => p x * h x), hdrop_exp p, hdrop_exp h]
        simp only [p0, p1, h0, h1]
        ring
      have hh0 : ∀ y, 0 ≤ h0 y ∧ h0 y ≤ 1 := fun y => hh (drop0 y)
      have hh1 : ∀ y, 0 ≤ h1 y ∧ h1 y ≤ 1 := fun y => hh (drop1 y)
      have ih0 := ih p0 h0 hh0
      have ih1 := ih p1 h1 hh1
      have hdiff_h : |expectation h1 - expectation h0| ≤ 1 := by
        have h0_ge : 0 ≤ expectation h0 := expectation_nonneg fun y => (hh0 y).1
        have h0_le : expectation h0 ≤ 1 := by
          calc expectation h0 ≤ expectation (fun _ => (1 : ℝ)) :=
                expectation_le_expectation fun y => (hh0 y).2
            _ = 1 := expectation_const 1
        have h1_ge : 0 ≤ expectation h1 := expectation_nonneg fun y => (hh1 y).1
        have h1_le : expectation h1 ≤ 1 := by
          calc expectation h1 ≤ expectation (fun _ => (1 : ℝ)) :=
                expectation_le_expectation fun y => (hh1 y).2
            _ = 1 := expectation_const 1
        rw [abs_le]
        constructor <;> linarith
      have hdiff_p : |expectation p1 - expectation p0| ≤ 2 * inf1 p j₀ := by
        have hsplit : expectation p1 - expectation p0 = expectation (fun y => p1 y - p0 y) :=
          (expectation_sub p1 p0).symm
        rw [hsplit]
        have habs : |expectation (fun y => p1 y - p0 y)| ≤
            expectation (fun y => |p1 y - p0 y|) := by
          rw [abs_le]
          constructor
          · have := expectation_le_expectation (fun y : Cube n => neg_abs_le (p1 y - p0 y))
            rw [show (fun y : Cube n => -|p1 y - p0 y|) =
                fun y => (-1 : ℝ) * |p1 y - p0 y| from by ext y; ring, expectation_smul] at this
            linarith
          · exact expectation_le_expectation (fun y => le_abs_self _)
        have hinf : inf1 p j₀ = expectation (fun y => |p1 y - p0 y|) / 2 := by
          unfold inf1
          rw [hdrop_exp (fun x => |p x - p (bitFlip x j₀)| / 2)]
          have hb0 : ∀ y : Cube n, bitFlip (drop0 y) j₀ = drop1 y := by
            intro y; ext i
            refine Fin.cases ?_ (fun k => ?_) i <;> simp [bitFlip, j₀, drop0, drop1]
          have hb1 : ∀ y : Cube n, bitFlip (drop1 y) j₀ = drop0 y := by
            intro y; ext i
            refine Fin.cases ?_ (fun k => ?_) i <;> simp [bitFlip, j₀, drop0, drop1]
          have he0 : expectation (fun y : Cube n => |p (drop0 y) - p (bitFlip (drop0 y) j₀)| / 2) =
              expectation (fun y => |p1 y - p0 y|) / 2 := by
            simp_rw [hb0]
            have : (fun y : Cube n => |p (drop0 y) - p (drop1 y)| / 2) =
                fun y => (1 / 2 : ℝ) * |p1 y - p0 y| := by
              ext y; simp [p0, p1, abs_sub_comm]; ring
            rw [this, expectation_smul]; ring
          have he1 : expectation (fun y : Cube n => |p (drop1 y) - p (bitFlip (drop1 y) j₀)| / 2) =
              expectation (fun y => |p1 y - p0 y|) / 2 := by
            simp_rw [hb1]
            have : (fun y : Cube n => |p (drop1 y) - p (drop0 y)| / 2) =
                fun y => (1 / 2 : ℝ) * |p1 y - p0 y| := by ext y; simp [p0, p1]; ring
            rw [this, expectation_smul]; ring
          rw [he0, he1]; ring
        linarith
      have htot : (totalInf1 p0 + totalInf1 p1) / 2 + inf1 p j₀ = totalInf1 p := by
        unfold totalInf1
        rw [Fin.sum_univ_succ]
        have hsucc : ∀ k : Fin n, (inf1 p0 k + inf1 p1 k) / 2 = inf1 p k.succ := by
          intro k
          unfold inf1
          rw [hdrop_exp (fun x => |p x - p (bitFlip x k.succ)| / 2)]
          have hb0 : ∀ y : Cube n, bitFlip (drop0 y) k.succ = drop0 (bitFlip y k) := by
            intro y; ext i
            refine Fin.cases ?_ (fun m => ?_) i
            · simp [drop0, bitFlip, (Fin.succ_ne_zero k).symm]
            · by_cases hmk : m = k
              · subst hmk; simp [drop0, bitFlip]
              · simp [drop0, bitFlip, hmk]
          have hb1 : ∀ y : Cube n, bitFlip (drop1 y) k.succ = drop1 (bitFlip y k) := by
            intro y; ext i
            refine Fin.cases ?_ (fun m => ?_) i
            · simp [drop1, bitFlip, (Fin.succ_ne_zero k).symm]
            · by_cases hmk : m = k
              · subst hmk; simp [drop1, bitFlip]
              · simp [drop1, bitFlip, hmk]
          simp_rw [hb0, hb1]
          rfl
        have hsum_eq : (∑ k : Fin n, inf1 p0 k + ∑ k : Fin n, inf1 p1 k) / 2 =
            ∑ k : Fin n, inf1 p k.succ := by
          rw [← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← div_eq_mul_inv]; exact hsucc k
        change (∑ k : Fin n, inf1 p0 k + ∑ k : Fin n, inf1 p1 k) / 2 + inf1 p 0 =
          inf1 p 0 + ∑ k : Fin n, inf1 p k.succ
        rw [hsum_eq]; ring
      have hmul_le : |expectation p1 - expectation p0| * |expectation h1 - expectation h0| ≤
          2 * inf1 p j₀ * 1 :=
        mul_le_mul hdiff_p hdiff_h (abs_nonneg _) (by linarith [inf1_nonneg p j₀])
      calc |covariance p h|
          ≤ |(covariance p0 h0 + covariance p1 h1) / 2| +
              |((expectation p1 - expectation p0) * (expectation h1 - expectation h0)) / 4| := by
            rw [hcov]; exact abs_add_le _ _
        _ ≤ (|covariance p0 h0| + |covariance p1 h1|) / 2 +
              (|expectation p1 - expectation p0| * |expectation h1 - expectation h0|) / 4 := by
            rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_mul]
            gcongr
            exact abs_add_le _ _
        _ ≤ ((1 / 2 : ℝ) * totalInf1 p0 + (1 / 2 : ℝ) * totalInf1 p1) / 2 +
              (2 * inf1 p j₀ * 1) / 4 := by
            linarith
        _ = (1 / 2 : ℝ) * ((totalInf1 p0 + totalInf1 p1) / 2 + inf1 p j₀) := by ring
        _ = (1 / 2 : ℝ) * totalInf1 p := by rw [htot]

/-- Squared `L_2` total-influence covariance bound:
`(covariance p h) ^ 2 ≤ ((n : ℝ) / 4) * totalInf2 p` for any `h : Cube n → ℝ` in `[0, 1]`. -/
theorem osss_total_inf2_sq_bound {n : ℕ} (p h : Cube n → ℝ) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1) :
    (covariance p h) ^ 2 ≤ ((n : ℝ) / 4) * totalInf2 p := by
  have h1 := osss_total_inf1_bound p h hh
  have hsq : (covariance p h) ^ 2 ≤ ((1 / 2 : ℝ) * totalInf1 p) ^ 2 := by
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * totalInf1 p := by
      apply mul_nonneg (by positivity)
      unfold totalInf1
      exact Finset.sum_nonneg fun i _ => inf1_nonneg p i
    nlinarith [abs_nonneg (covariance p h), sq_abs (covariance p h)]
  have hcs : (totalInf1 p) ^ 2 ≤ (n : ℝ) * totalInf2 p := by
    unfold totalInf1 totalInf2
    have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (inf1 p i - inf1 p j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ i : Fin n, ∑ j : Fin n, (inf1 p i - inf1 p j) ^ 2 =
        2 * (n : ℝ) * (∑ i : Fin n, (inf1 p i) ^ 2) - 2 * (∑ i : Fin n, inf1 p i) ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcross : ∑ i : Fin n, ∑ j : Fin n, 2 * inf1 p i * inf1 p j =
          2 * (∑ i : Fin n, inf1 p i) ^ 2 := by
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hcross, ← Finset.mul_sum]
      ring
    have hle : ∑ i : Fin n, (inf1 p i) ^ 2 ≤ ∑ i : Fin n, inf2 p i :=
      Finset.sum_le_sum fun i _ => inf1_sq_le_inf2 p i
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  nlinarith

end MainInfluenceTheorems
