import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Data.Nat.Log

/-!
# Alford–Granville–Pomerance Character-Covering Davenport Bounds for Finite Abelian Groups

Establishes pure-kernel Lean 4 upper bounds on zero-sum-free subset sizes in arbitrary finite
additive abelian groups `H` of exponent dividing `m ≥ 2` via complex Pontryagin character
orthogonality (`AddChar H ℂ`) and greedy finite pigeonhole elimination over `m`-th roots of unity:

* `card_le_of_zeroSumFree_of_pow_mul_card_le`: if `2 ≤ m`, `∀ h : H, m • h = 0`, and
  `(m - 1) ^ k * Fintype.card H ≤ m ^ k`, then every zero-sum-free indexed subset over `H` has
  cardinality at most `k`.
* `card_le_ten_mul_of_zeroSumFree_exp_six`: for composite modulus `m = 6`, if `∀ h : H, 6 • h = 0`
  and `Fintype.card H ≤ 6 ^ r`, every zero-sum-free indexed subset over `H` has cardinality at
  most `10 * r` (via `6 * 5 ^ 10 ≤ 6 ^ 10`).
* `card_le_davenportSlope_mul_of_zeroSumFree`: for every modulus `m ≥ 2`, setting
  `davenportSlope m = (m - 1) * Nat.clog 2 m`, if `∀ h : H, m • h = 0` and
  `Fintype.card H ≤ m ^ r`, every zero-sum-free indexed subset over `H` has cardinality at most
  `davenportSlope m * r`.
-/

set_option autoImplicit false

namespace TruthMines.MajorityMod6

open scoped BigOperators

/-- Universal integer slope `(m - 1) * ⌈log₂ m⌉` bounding zero-sum-free lengths in any finite
abelian group `H` of exponent dividing `m` and size `|H| ≤ m ^ r`. -/
def davenportSlope (m : ℕ) : ℕ :=
  (m - 1) * Nat.clog 2 m

theorem davenportSlope_pos {m : ℕ} (hm : 2 ≤ m) : 0 < davenportSlope m := by
  unfold davenportSlope
  have h1 : 0 < m - 1 := by omega
  have h2 : 0 < Nat.clog 2 m := Nat.clog_pos (by decide) hm
  exact Nat.mul_pos h1 h2

private lemma prod_sub_eq_powerset_sum {ι R : Type*} [CommRing R] [DecidableEq ι]
    (S : Finset ι) (f a : ι → R) :
    (∏ j ∈ S, (f j - a j)) =
      ∑ J ∈ S.powerset, (∏ j ∈ S \ J, (-a j)) * (∏ j ∈ J, f j) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      rw [Finset.prod_insert hx, ih, Finset.powerset_insert]
      have hdisj : Disjoint s.powerset (s.powerset.image (insert x)) := by
        rw [Finset.disjoint_left]
        intro J hJ hmem
        rcases Finset.mem_image.mp hmem with ⟨K, _, hKeq⟩
        have hxJ : x ∈ J := by rw [← hKeq]; exact Finset.mem_insert_self x K
        exact hx (Finset.mem_powerset.mp hJ hxJ)
      rw [Finset.sum_union hdisj, Finset.sum_image]
      · have hleft :
            (∑ J ∈ s.powerset, (∏ j ∈ insert x s \ J, (-a j)) * (∏ j ∈ J, f j)) =
              (-a x) * ∑ J ∈ s.powerset, (∏ j ∈ s \ J, (-a j)) * (∏ j ∈ J, f j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun J hJ => ?_
          have hxJ : x ∉ J := fun h => hx (Finset.mem_powerset.mp hJ h)
          have hsdiff : insert x s \ J = insert x (s \ J) := by
            ext y
            by_cases hy : y = x <;> simp [hy, hxJ]
          have hxnot : x ∉ s \ J := fun h => hx (Finset.sdiff_subset h)
          rw [hsdiff, Finset.prod_insert hxnot, mul_assoc]
        have hright :
            (∑ J ∈ s.powerset,
                (∏ j ∈ insert x s \ insert x J, (-a j)) * (∏ j ∈ insert x J, f j)) =
              f x * ∑ J ∈ s.powerset, (∏ j ∈ s \ J, (-a j)) * (∏ j ∈ J, f j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun J hJ => ?_
          have hxJ : x ∉ J := fun h => hx (Finset.mem_powerset.mp hJ h)
          have hsdiff : insert x s \ insert x J = s \ J := by
            ext y
            by_cases hy : y = x <;> simp [hy, hx]
          rw [hsdiff, Finset.prod_insert hxJ]
          ring
        rw [hleft, hright]
        ring
      · intro J₁ hJ₁ J₂ hJ₂ heq
        have hx1 : x ∉ J₁ := fun h => hx (Finset.mem_powerset.mp hJ₁ h)
        have hx2 : x ∉ J₂ := fun h => hx (Finset.mem_powerset.mp hJ₂ h)
        ext y
        by_cases hy : y = x
        · subst hy; simp [hx1, hx2]
        · have : y ∈ insert x J₁ ↔ y ∈ insert x J₂ := by rw [heq]
          simpa [hy] using this

private lemma addChar_prod_eq_apply_sum {ι H : Type*} [AddCommGroup H] [DecidableEq ι]
    (ψ : AddChar H ℂ) (J : Finset ι) (g : ι → H) :
    (∏ j ∈ J, ψ (g j)) = ψ (∑ j ∈ J, g j) := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx, AddChar.map_add_eq_mul, ih]

private lemma character_product_sum_ne_zero {H : Type*} [AddCommGroup H] [Fintype H]
    [DecidableEq H] {N : ℕ} (g : Fin N → H)
    (hzsf : ∀ J : Finset (Fin N), J.Nonempty → (∑ j ∈ J, g j) ≠ 0)
    (a : Fin N → ℂ) (ha : ∀ j : Fin N, a j ≠ 0) :
    (∑ ψ : AddChar H ℂ, ∏ j : Fin N, (ψ (g j) - a j)) ≠ 0 := by
  have hexp :
      (∑ ψ : AddChar H ℂ, ∏ j : Fin N, (ψ (g j) - a j)) =
        (∏ j : Fin N, (-a j)) * (Fintype.card H : ℂ) := by
    simp_rw [prod_sub_eq_powerset_sum (Finset.univ : Finset (Fin N)), addChar_prod_eq_apply_sum]
    rw [Finset.sum_comm]
    have hsum :
        (∑ J ∈ (Finset.univ : Finset (Fin N)).powerset,
            ∑ ψ : AddChar H ℂ,
              (∏ j ∈ (Finset.univ : Finset (Fin N)) \ J, (-a j)) * ψ (∑ j ∈ J, g j)) =
          ∑ J ∈ (Finset.univ : Finset (Fin N)).powerset,
            if J = ∅ then (∏ j : Fin N, (-a j)) * (Fintype.card H : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [← Finset.mul_sum]
      by_cases hJ : J = ∅
      · subst hJ
        simp
      · have hne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJ
        have hnz : (∑ j ∈ J, g j) ≠ 0 := hzsf J hne
        simp [hJ, AddChar.sum_apply_eq_ite, hnz]
    rw [hsum]
    simp
  rw [hexp]
  refine mul_ne_zero ?_ ?_
  · rw [Finset.prod_ne_zero_iff]
    intro j _
    exact neg_ne_zero.mpr (ha j)
  · exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

private lemma exists_root_shrink_remaining {H : Type*} [AddCommGroup H] [Fintype H]
    {m : ℕ} (hm : 2 ≤ m) [DecidableEq (AddChar H ℂ)]
    (R : Finset (AddChar H ℂ)) (x : H) (hx : m • x = 0) :
    ∃ u : ℂ, u ≠ 0 ∧
      m * (R.filter (fun ψ => ψ x ≠ u)).card ≤ (m - 1) * R.card ∧
      (R.card ≤ 1 → R.filter (fun ψ => ψ x ≠ u) = ∅) := by
  classical
  have hmpos : 0 < m := by omega
  by_cases hle1 : R.card ≤ 1
  · by_cases hne : R.Nonempty
    · rcases hne with ⟨ψ₀, hψ₀⟩
      have hu_pow : (ψ₀ x) ^ m = 1 := by
        rw [← AddChar.map_nsmul_eq_pow, hx, AddChar.map_zero_eq_one]
      have hu_nz : ψ₀ x ≠ 0 := by
        intro hz
        rw [hz, zero_pow (by omega)] at hu_pow
        exact zero_ne_one hu_pow
      have hemp : R.filter (fun ψ => ψ x ≠ ψ₀ x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ψ hψ
        have heq : ψ = ψ₀ := Finset.card_le_one_iff.mp hle1 hψ hψ₀
        simp [heq]
      refine ⟨ψ₀ x, hu_nz, ?_, fun _ => hemp⟩
      rw [hemp, Finset.card_empty, Nat.mul_zero]
      exact Nat.zero_le _
    · have hR0 : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      refine ⟨1, one_ne_zero, ?_, fun _ => by simp [hR0]⟩
      simp [hR0]
  · let U : Finset ℂ := (Polynomial.nthRoots m (1 : ℂ)).toFinset
    have h1U : (1 : ℂ) ∈ U := by
      simp [U, Polynomial.mem_nthRoots hmpos]
    have hUcard : U.card ≤ m :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots m (1 : ℂ))
    have hmemU : ∀ ψ ∈ R, ψ x ∈ U := by
      intro ψ _
      simp only [U, Multiset.mem_toFinset, Polynomial.mem_nthRoots hmpos]
      rw [← AddChar.map_nsmul_eq_pow, hx, AddChar.map_zero_eq_one]
    rcases Finset.exists_max_image U (fun u => (R.filter (fun ψ => ψ x = u)).card) ⟨1, h1U⟩ with
      ⟨u, huU, humax⟩
    have hu_pow : u ^ m = 1 := by
      simpa [U, Polynomial.mem_nthRoots hmpos] using huU
    have hu_nz : u ≠ 0 := by
      intro hz
      rw [hz, zero_pow (by omega)] at hu_pow
      exact zero_ne_one hu_pow
    have hpart : (∑ v ∈ U, (R.filter (fun ψ => ψ x = v)).card) = R.card := by
      simpa using (Finset.card_eq_sum_card_fiberwise (f := fun ψ : AddChar H ℂ => ψ x) hmemU).symm
    have hsum_le : R.card ≤ U.card * (R.filter (fun ψ => ψ x = u)).card := by
      rw [← hpart]
      simpa [smul_eq_mul] using
        (Finset.sum_le_card_nsmul U (fun v => (R.filter (fun ψ => ψ x = v)).card)
          ((R.filter (fun ψ => ψ x = u)).card) humax)
    have hmul_le : R.card ≤ m * (R.filter (fun ψ => ψ x = u)).card :=
      hsum_le.trans (Nat.mul_le_mul_right _ hUcard)
    have hcompl :
        (R.filter (fun ψ => ψ x = u)).card + (R.filter (fun ψ => ψ x ≠ u)).card = R.card :=
      Finset.card_filter_add_card_filter_not (s := R) (fun ψ => ψ x = u)
    refine ⟨u, hu_nz, ?_, fun h => (hle1 h).elim⟩
    have h6 :
        m * (R.filter (fun ψ => ψ x ≠ u)).card + R.card ≤ m * R.card := by
      calc
        m * (R.filter (fun ψ => ψ x ≠ u)).card + R.card
            ≤ m * (R.filter (fun ψ => ψ x ≠ u)).card + m * (R.filter (fun ψ => ψ x = u)).card :=
              Nat.add_le_add_left hmul_le _
        _ = m * ((R.filter (fun ψ => ψ x = u)).card + (R.filter (fun ψ => ψ x ≠ u)).card) := by
              ring
        _ = m * R.card := by rw [hcompl]
    have hsub : m * R.card = (m - 1) * R.card + R.card := by
      have : (m - 1) + 1 = m := by omega
      calc
        m * R.card = ((m - 1) + 1) * R.card := by rw [this]
        _ = (m - 1) * R.card + R.card := by ring
    omega

private lemma exists_greedy_partial_cover {H : Type*} [AddCommGroup H] [Fintype H]
    {m : ℕ} (hm : 2 ≤ m) [DecidableEq (AddChar H ℂ)]
    (R : Finset (AddChar H ℂ)) :
    ∀ (k : ℕ) (g : Fin k → H), (∀ j : Fin k, m • g j = 0) →
      ∃ (a : Fin k → ℂ) (Rend : Finset (AddChar H ℂ)),
        (∀ j : Fin k, a j ≠ 0) ∧
        Rend ⊆ R ∧
        m ^ k * Rend.card ≤ (m - 1) ^ k * R.card ∧
        (∀ ψ ∈ R, ψ ∉ Rend → ∃ j : Fin k, ψ (g j) = a j)
  | 0, _, _ =>
      ⟨Fin.elim0, R, fun j => Fin.elim0 j, Finset.Subset.refl R, by simp,
        fun _ hin hnot => (hnot hin).elim⟩
  | k + 1, g, hexp => by
      rcases exists_greedy_partial_cover hm R k (fun i => g i.castSucc)
          (fun i => hexp i.castSucc) with
        ⟨a₀, Rk, ha₀, hsubk, hcardk, hcovk⟩
      rcases exists_root_shrink_remaining hm Rk (g (Fin.last k)) (hexp (Fin.last k)) with
        ⟨u, hu, hshrink, _⟩
      let a : Fin (k + 1) → ℂ := Fin.snoc a₀ u
      let Rend : Finset (AddChar H ℂ) := Rk.filter (fun ψ => ψ (g (Fin.last k)) ≠ u)
      refine ⟨a, Rend, ?_, ?_, ?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simpa [a] using hu
        · intro i
          simpa [a] using ha₀ i
      · exact (Finset.filter_subset _ Rk).trans hsubk
      · calc
          m ^ (k + 1) * Rend.card
              = m ^ k * (m * Rend.card) := by rw [pow_succ, mul_assoc]
          _ ≤ m ^ k * ((m - 1) * Rk.card) := Nat.mul_le_mul_left _ hshrink
          _ = (m - 1) * (m ^ k * Rk.card) := by ring
          _ ≤ (m - 1) * ((m - 1) ^ k * R.card) := Nat.mul_le_mul_left _ hcardk
          _ = (m - 1) ^ (k + 1) * R.card := by rw [pow_succ]; ring
      · intro ψ hψR hψnot
        by_cases hψRk : ψ ∈ Rk
        · have heq : ψ (g (Fin.last k)) = u := by
            by_contra hne
            exact hψnot (Finset.mem_filter.mpr ⟨hψRk, hne⟩)
          refine ⟨Fin.last k, ?_⟩
          simpa [a] using heq
        · rcases hcovk ψ hψR hψRk with ⟨i, hi⟩
          refine ⟨i.castSucc, ?_⟩
          simpa [a] using hi

/-- **Alford–Granville–Pomerance Finite-Abelian Zero-Sum-Free Bound**:
In any finite additive abelian group `H` of exponent dividing `m ≥ 2`, if
`(m - 1) ^ k * Fintype.card H ≤ m ^ k`, then every zero-sum-free subset `S : Finset ι` indexed by
`g : ι → H` has cardinality `S.card ≤ k`. -/
theorem card_le_of_zeroSumFree_of_pow_mul_card_le {ι H : Type*} [DecidableEq ι]
    [AddCommGroup H] [Fintype H] [DecidableEq H]
    {m k : ℕ} (hm : 2 ≤ m) (hexp : ∀ h : H, m • h = 0)
    (hpow : (m - 1) ^ k * Fintype.card H ≤ m ^ k)
    (S : Finset ι) (g : ι → H)
    (hzsf : ∀ J : Finset ι, J ⊆ S → J.Nonempty → (∑ j ∈ J, g j) ≠ 0) :
    S.card ≤ k := by
  classical
  by_contra hgt
  have hge : k + 1 ≤ S.card := by omega
  rcases Finset.exists_subset_card_eq hge with ⟨T, hTS, hTcard⟩
  let e : Fin (k + 1) ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  let gT : Fin (k + 1) → H := fun i => g (e i).val
  have hzsfT : ∀ J : Finset (Fin (k + 1)), J.Nonempty → (∑ i ∈ J, gT i) ≠ 0 := by
    intro J hJne
    let J' : Finset ι := J.map ⟨fun i => (e i).val, fun i₁ i₂ h => e.injective (Subtype.ext h)⟩
    have hJ'sub : J' ⊆ S := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
      exact hTS (e i).property
    have hsum : (∑ x ∈ J', g x) = ∑ i ∈ J, gT i := by
      simp only [J', Finset.sum_map]
      rfl
    rw [← hsum]
    exact hzsf J' hJ'sub hJne.map
  rcases exists_greedy_partial_cover hm (Finset.univ : Finset (AddChar H ℂ)) k
      (fun i => gT i.castSucc) (fun i => hexp _) with
    ⟨a₀, Rk, ha₀, _, hcardk, hcovk⟩
  have hUnivCard : (Finset.univ : Finset (AddChar H ℂ)).card = Fintype.card H := by
    rw [Finset.card_univ, AddChar.card_eq]
  rw [hUnivCard] at hcardk
  have hRk_le_one : Rk.card ≤ 1 := by
    have hpos : 0 < m ^ k := Nat.pow_pos (by omega)
    have hle : m ^ k * Rk.card ≤ m ^ k * 1 := by
      rw [mul_one]
      exact hcardk.trans hpow
    exact Nat.le_of_mul_le_mul_left hle hpos
  rcases exists_root_shrink_remaining hm Rk (gT (Fin.last k)) (hexp _) with
    ⟨u, hu, _, hemp_of_le⟩
  have hRend_empty : Rk.filter (fun ψ => ψ (gT (Fin.last k)) ≠ u) = ∅ :=
    hemp_of_le hRk_le_one
  let a : Fin (k + 1) → ℂ := Fin.snoc a₀ u
  have ha_nz : ∀ j : Fin (k + 1), a j ≠ 0 := by
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simpa [a] using hu
    · intro i
      simpa [a] using ha₀ i
  have hall_zero : ∀ ψ : AddChar H ℂ, (∏ j : Fin (k + 1), (ψ (gT j) - a j)) = 0 := by
    intro ψ
    have hhit : ∃ j : Fin (k + 1), ψ (gT j) = a j := by
      by_cases hψRk : ψ ∈ Rk
      · have heq : ψ (gT (Fin.last k)) = u := by
          by_contra hne
          have hmem : ψ ∈ Rk.filter (fun χ => χ (gT (Fin.last k)) ≠ u) :=
            Finset.mem_filter.mpr ⟨hψRk, hne⟩
          rw [hRend_empty] at hmem
          exact Finset.notMem_empty ψ hmem
        exact ⟨Fin.last k, by simpa [a] using heq⟩
      · rcases hcovk ψ (Finset.mem_univ ψ) hψRk with ⟨i, hi⟩
        exact ⟨i.castSucc, by simpa [a] using hi⟩
    rcases hhit with ⟨j₀, hj₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (sub_eq_zero.mpr hj₀)
  have hsum_zero : (∑ ψ : AddChar H ℂ, ∏ j : Fin (k + 1), (ψ (gT j) - a j)) = 0 := by
    simp [hall_zero]
  exact character_product_sum_ne_zero gT hzsfT a ha_nz hsum_zero

private lemma bernoulli_succ_pow_ge (a : ℕ) :
    ∀ n : ℕ, a ^ (n + 1) + (n + 1) * a ^ n ≤ (a + 1) ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
      have ih := bernoulli_succ_pow_ge a n
      calc
        a ^ (n + 2) + (n + 2) * a ^ (n + 1)
            ≤ a ^ (n + 2) + (n + 2) * a ^ (n + 1) + (n + 1) * a ^ n := Nat.le_add_right _ _
        _ = (a ^ (n + 1) + (n + 1) * a ^ n) * (a + 1) := by ring
        _ ≤ (a + 1) ^ (n + 1) * (a + 1) := Nat.mul_le_mul_right (a + 1) ih
        _ = (a + 1) ^ (n + 2) := by ring

theorem two_mul_pred_pow_le_pow {m : ℕ} (hm : 2 ≤ m) :
    2 * (m - 1) ^ (m - 1) ≤ m ^ (m - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 2 := ⟨m - 2, by omega⟩
  have h := bernoulli_succ_pow_ge (d + 1) d
  have hsum : (d + 1) ^ (d + 1) + (d + 1) * (d + 1) ^ d = 2 * (d + 1) ^ (d + 1) := by
    rw [pow_succ]; ring
  simpa [hsum] using h

theorem pow_davenportSlope_mul_le {m : ℕ} (hm : 2 ≤ m) (r : ℕ) :
    (m - 1) ^ (davenportSlope m * r) * m ^ r ≤ m ^ (davenportSlope m * r) := by
  let L := Nat.clog 2 m
  have hbase : (m - 1) ^ ((m - 1) * L) * m ≤ m ^ ((m - 1) * L) := by
    have hm_le : m ≤ 2 ^ L := Nat.le_pow_clog (by decide) m
    have h2 : 2 * (m - 1) ^ (m - 1) ≤ m ^ (m - 1) := two_mul_pred_pow_le_pow hm
    calc
      (m - 1) ^ ((m - 1) * L) * m
          ≤ (m - 1) ^ ((m - 1) * L) * 2 ^ L := Nat.mul_le_mul_left _ hm_le
      _ = (2 * (m - 1) ^ (m - 1)) ^ L := by
          rw [pow_mul, mul_pow, mul_comm]
      _ ≤ (m ^ (m - 1)) ^ L := Nat.pow_le_pow_left h2 L
      _ = m ^ ((m - 1) * L) := by rw [← pow_mul]
  calc
    (m - 1) ^ (davenportSlope m * r) * m ^ r
        = ((m - 1) ^ ((m - 1) * L) * m) ^ r := by
            unfold davenportSlope
            rw [pow_mul, mul_pow]
    _ ≤ (m ^ ((m - 1) * L)) ^ r := Nat.pow_le_pow_left hbase r
    _ = m ^ (davenportSlope m * r) := by
            unfold davenportSlope
            rw [← pow_mul]

/-- **Sharp Exponent-6 Finite-Abelian Zero-Sum-Free Bound (`κ = 10`)**:
In any finite additive abelian group `H` with `∀ h : H, 6 • h = 0` and `Fintype.card H ≤ 6 ^ r`,
every zero-sum-free subset `S : Finset ι` indexed by `g : ι → H` satisfies `S.card ≤ 10 * r`. -/
theorem card_le_ten_mul_of_zeroSumFree_exp_six {ι H : Type*} [DecidableEq ι]
    [AddCommGroup H] [Fintype H] [DecidableEq H]
    {r : ℕ} (hexp : ∀ h : H, 6 • h = 0) (hcard : Fintype.card H ≤ 6 ^ r)
    (S : Finset ι) (g : ι → H)
    (hzsf : ∀ J : Finset ι, J ⊆ S → J.Nonempty → (∑ j ∈ J, g j) ≠ 0) :
    S.card ≤ 10 * r := by
  have h10 : 5 ^ 10 * 6 ≤ 6 ^ 10 := by decide
  have hpow : (6 - 1) ^ (10 * r) * Fintype.card H ≤ 6 ^ (10 * r) := by
    calc
      5 ^ (10 * r) * Fintype.card H
          ≤ 5 ^ (10 * r) * 6 ^ r := Nat.mul_le_mul_left _ hcard
      _ = (5 ^ 10 * 6) ^ r := by rw [pow_mul, mul_pow]
      _ ≤ (6 ^ 10) ^ r := Nat.pow_le_pow_left h10 r
      _ = 6 ^ (10 * r) := by rw [← pow_mul]
  exact card_le_of_zeroSumFree_of_pow_mul_card_le (m := 6) (by decide) hexp hpow S g hzsf

/-- **Universal Modulus-`m` Finite-Abelian Zero-Sum-Free Bound (`κ = (m - 1) ⌈log₂ m⌉`)**:
In any finite additive abelian group `H` with `2 ≤ m`, `∀ h : H, m • h = 0`, and
`Fintype.card H ≤ m ^ r`, every zero-sum-free subset `S : Finset ι` indexed by `g : ι → H`
satisfies `S.card ≤ davenportSlope m * r`. -/
theorem card_le_davenportSlope_mul_of_zeroSumFree {ι H : Type*} [DecidableEq ι]
    [AddCommGroup H] [Fintype H] [DecidableEq H]
    {m r : ℕ} (hm : 2 ≤ m) (hexp : ∀ h : H, m • h = 0) (hcard : Fintype.card H ≤ m ^ r)
    (S : Finset ι) (g : ι → H)
    (hzsf : ∀ J : Finset ι, J ⊆ S → J.Nonempty → (∑ j ∈ J, g j) ≠ 0) :
    S.card ≤ davenportSlope m * r := by
  have hpow : (m - 1) ^ (davenportSlope m * r) * Fintype.card H ≤ m ^ (davenportSlope m * r) :=
    (Nat.mul_le_mul_left _ hcard).trans (pow_davenportSlope_mul_le hm r)
  exact card_le_of_zeroSumFree_of_pow_mul_card_le hm hexp hpow S g hzsf

end TruthMines.MajorityMod6
