module

public import TruthMines.Results.HeckeTwistDensity.RowEnvelope
public import TruthMines.Results.HybridDensity.Weight
public import TruthMines.Results.HybridDensity.Polynomials
import TruthMines.Core.NumberTheory.Arith.Prime.Summable
public import TruthMines.Core.NumberTheory.Arith.Place.Below
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Data.Fintype.Pi
import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Ideal factorization monoid, formal Satake inversion, and uniform prime-power energy

This module builds the arithmetic and Dirichlet-series engine over the free
commutative monoid `IdealFactor K := FinPlace K →₀ ℕ` of effective ideals of a
number field `K`:

1. Finite enumeration `idealsUpTo K N` and norm fibers `idealsOfNorm K n`,
   together with the finite Euler product inequality `finite_ideal_euler`.
2. Formal power-series inversion between `completeSym α` and `invPolyCoeff α`,
   and the convergent local geometric series `hasSum_completeSym`.
3. Multiplicative family coefficients `aCoeff F`, `bCoeff F`, `heckeIdeal χ`,
   grouping map `dirichletGroup : (IdealFactor K → ℂ) → (ℕ → ℂ)` intertwining
   ideal convolution with `LSeries.convolution`, family-uniform `L²` and `L¹`
   Dirichlet-series bounds from `Family.PrimePowerBound`, `LSeriesHasSum` for
   `F.L_bad χ`, and family-uniform shifted local energy `ideal_energy_polynomial`.
-/

@[expose] public section

namespace TruthMines.Results.HeckeTwistDensity

open Complex Finset NumberField
open scoped Classical Topology BigOperators
open TruthMines.Core.NumberTheory.Arith

/-! ## Section 1: Ideal factorization monoid and finite norm enumeration -/

section IdealMonoid

/-- Effective ideals of `K` represented as finitely supported prime-place exponents. -/
abbrev IdealFactor (K : Type*) [Field K] [NumberField K] := FinPlace K →₀ ℕ

variable {K : Type*} [Field K] [NumberField K]

/-- Absolute ideal norm `N(I) = ∏_v (N v)^{I(v)}` on `IdealFactor K`. -/
noncomputable def idealNorm (I : IdealFactor K) : ℕ :=
  I.prod fun v k => v.asIdeal.absNorm ^ k

@[simp]
lemma idealNorm_zero : idealNorm (0 : IdealFactor K) = 1 := by
  simp [idealNorm]

lemma idealNorm_add (I J : IdealFactor K) :
    idealNorm (I + J) = idealNorm I * idealNorm J := by
  unfold idealNorm
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

@[simp]
lemma idealNorm_single (v : FinPlace K) (k : ℕ) :
    idealNorm (Finsupp.single v k) = v.asIdeal.absNorm ^ k := by
  unfold idealNorm
  exact Finsupp.prod_single_index (pow_zero _)

lemma one_le_idealNorm (I : IdealFactor K) : 1 ≤ idealNorm I := by
  unfold idealNorm Finsupp.prod
  refine Nat.one_le_iff_ne_zero.mpr ?_
  rw [Finset.prod_ne_zero_iff]
  intro v _
  have hpos : 0 < v.asIdeal.absNorm :=
    lt_trans Nat.zero_lt_one (HeightOneSpectrum.one_lt_absNorm v)
  exact Nat.ne_of_gt (pow_pos hpos _)

lemma idealNorm_pos (I : IdealFactor K) : 0 < idealNorm I :=
  lt_of_lt_of_le Nat.zero_lt_one (one_le_idealNorm I)

lemma pow_le_idealNorm (I : IdealFactor K) (v : FinPlace K) :
    v.asIdeal.absNorm ^ (I v) ≤ idealNorm I := by
  by_cases hv : v ∈ I.support
  · unfold idealNorm Finsupp.prod
    exact Nat.le_of_dvd (idealNorm_pos I) (Finset.dvd_prod_of_mem _ hv)
  · have hv0 : I v = 0 := Finsupp.notMem_support_iff.mp hv
    rw [hv0, pow_zero]
    exact one_le_idealNorm I

lemma idealNorm_eq_one_iff (I : IdealFactor K) :
    idealNorm I = 1 ↔ I = 0 := by
  constructor
  · intro h1
    ext v
    by_contra hv_ne
    have hv_ge1 : 1 ≤ I v := Nat.one_le_iff_ne_zero.mpr hv_ne
    have h2 : 2 ≤ v.asIdeal.absNorm := HeightOneSpectrum.one_lt_absNorm v
    have hpow : 2 ≤ v.asIdeal.absNorm ^ (I v) :=
      le_trans h2 (Nat.le_self_pow hv_ne _)
    have hle := pow_le_idealNorm I v
    omega
  · rintro rfl
    exact idealNorm_zero

/-- Finite set of finite places of `K` lying above rational primes `p ≤ N`. -/
noncomputable def placesUpTo (K : Type*) [Field K] [NumberField K] (N : ℕ) :
    Finset (FinPlace K) :=
  (Finset.Icc 1 N).biUnion (pPlaces K)

lemma mem_placesUpTo_of_absNorm_le {v : FinPlace K} {N : ℕ}
    (hv : v.asIdeal.absNorm ≤ N) : v ∈ placesUpTo K N := by
  rw [placesUpTo, Finset.mem_biUnion]
  refine ⟨v.resPrime.val, Finset.mem_Icc.mpr ⟨v.resPrime.prop.one_lt.le, ?_⟩,
    mem_pPlaces.mpr rfl⟩
  have hle : v.resPrime.val ≤ v.asIdeal.absNorm := by
    rw [v.absNorm_eq]
    exact Nat.le_self_pow v.f_pos.ne' _
  exact hle.trans hv

/-- Reconstruct an `IdealFactor K` from exponents on a finite set `P` of places. -/
noncomputable def idealOfBox (P : Finset (FinPlace K)) (g : ↥P → ℕ) : IdealFactor K :=
  ∑ v : ↥P, Finsupp.single v.val (g v)

lemma idealOfBox_apply (P : Finset (FinPlace K)) (g : ↥P → ℕ) (w : FinPlace K) :
    idealOfBox P g w = if hw : w ∈ P then g ⟨w, hw⟩ else 0 := by
  classical
  unfold idealOfBox
  rw [Finsupp.finsetSum_apply]
  by_cases hw : w ∈ P
  · rw [dite_eq_left hw]
    rw [Finset.sum_eq_single (⟨w, hw⟩ : ↥P)]
    · simp
    · intro u _ hu
      have hne : u.val ≠ w := fun h => hu (Subtype.ext h)
      rw [Finsupp.single_apply, ite_eq_right hne]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  · rw [dite_eq_right hw]
    refine Finset.sum_eq_zero fun u _ => ?_
    have hne : u.val ≠ w := fun h => hw (h ▸ u.prop)
    rw [Finsupp.single_apply, ite_eq_right hne]

/-- Finite set of all `I : IdealFactor K` with `idealNorm I ≤ N`. -/
noncomputable def idealsUpTo (K : Type*) [Field K] [NumberField K] (N : ℕ) :
    Finset (IdealFactor K) :=
  ((Fintype.piFinset fun _ : ↥(placesUpTo K N) => Finset.range (N + 1)).image
    (idealOfBox (placesUpTo K N))).filter fun I => idealNorm I ≤ N

@[simp]
lemma mem_idealsUpTo {I : IdealFactor K} {N : ℕ} :
    I ∈ idealsUpTo K N ↔ idealNorm I ≤ N := by
  rw [idealsUpTo, Finset.mem_filter]
  refine ⟨fun h => h.2, fun hle => ⟨?_, hle⟩⟩
  rw [Finset.mem_image]
  let g : ↥(placesUpTo K N) → ℕ := fun v => I v.val
  refine ⟨g, Fintype.mem_piFinset.mpr fun v => ?_, ?_⟩
  · rw [Finset.mem_range]
    have hpow := (pow_le_idealNorm I v.val).trans hle
    have h2 : 2 ≤ v.val.asIdeal.absNorm := HeightOneSpectrum.one_lt_absNorm v.val
    have hlt : I v.val < 2 ^ (I v.val) := Nat.lt_two_pow_self
    have h2pow : 2 ^ (I v.val) ≤ v.val.asIdeal.absNorm ^ (I v.val) :=
      Nat.pow_le_pow_left h2 _
    exact lt_of_lt_of_le (lt_of_lt_of_le hlt (h2pow.trans hpow)) (Nat.le_succ N)
  · ext w
    rw [idealOfBox_apply]
    by_cases hw : w ∈ placesUpTo K N
    · simp [hw, g]
    · rw [dite_eq_right hw]
      by_contra hne
      have hne' : I w ≠ 0 := Ne.symm hne
      have habs : w.asIdeal.absNorm ≤ N := by
        calc w.asIdeal.absNorm ≤ w.asIdeal.absNorm ^ (I w) := Nat.le_self_pow hne' _
          _ ≤ idealNorm I := pow_le_idealNorm I w
          _ ≤ N := hle
      exact hw (mem_placesUpTo_of_absNorm_le habs)

/-- Finite set of all `I : IdealFactor K` with `idealNorm I = n`. -/
noncomputable def idealsOfNorm (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    Finset (IdealFactor K) :=
  (idealsUpTo K n).filter fun I => idealNorm I = n

lemma mem_idealsOfNorm {I : IdealFactor K} {n : ℕ} :
    I ∈ idealsOfNorm K n ↔ idealNorm I = n := by
  rw [idealsOfNorm, Finset.mem_filter, mem_idealsUpTo]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

@[simp]
lemma idealsOfNorm_zero : idealsOfNorm K 0 = ∅ := by
  ext I
  rw [mem_idealsOfNorm]
  simp [(idealNorm_pos I).ne']

@[simp]
lemma idealsOfNorm_one : idealsOfNorm K 1 = {0} := by
  ext I
  rw [mem_idealsOfNorm, Finset.mem_singleton, idealNorm_eq_one_iff]

lemma sum_idealsUpTo_eq_sum_norm {M : Type*} [AddCommMonoid M]
    (N : ℕ) (f : IdealFactor K → M) :
    (∑ I ∈ idealsUpTo K N, f I) =
      ∑ n ∈ Finset.Icc 1 N, ∑ I ∈ idealsOfNorm K n, f I := by
  have hmaps : ∀ I ∈ idealsUpTo K N, idealNorm I ∈ Finset.Icc 1 N := fun I hI =>
    Finset.mem_Icc.mpr ⟨one_le_idealNorm I, mem_idealsUpTo.mp hI⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun n hn => Finset.sum_congr ?_ (fun _ _ => rfl)
  ext I
  rw [Finset.mem_filter, mem_idealsUpTo, mem_idealsOfNorm]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ (Finset.mem_Icc.mp hn).2, h⟩⟩

end IdealMonoid

/-! ## Section 2: Finite Euler product bound on `IdealFactor K` -/

section FiniteIdealEuler

variable {K : Type*} [Field K] [NumberField K]

/-- Finite box of prime-power pairs `(v, k)` with `k ≥ 1` and `(N v)^k ≤ N`. -/
noncomputable def primeIdealBox (K : Type*) [Field K] [NumberField K] (N : ℕ) :
    Finset (FinPlace K × ℕ) :=
  ((placesUpTo K N) ×ˢ (Finset.Icc 1 N)).filter fun p => p.1.asIdeal.absNorm ^ p.2 ≤ N

lemma mem_primeIdealBox {p : FinPlace K × ℕ} {N : ℕ} :
    p ∈ primeIdealBox K N ↔ 1 ≤ p.2 ∧ p.1.asIdeal.absNorm ^ p.2 ≤ N := by
  rcases p with ⟨v, k⟩
  rw [primeIdealBox, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨fun h => ⟨h.1.2.1, h.2⟩, fun ⟨hk1, hpow⟩ => ⟨⟨?_, hk1, ?_⟩, hpow⟩⟩
  · have hne : k ≠ 0 := by omega
    exact mem_placesUpTo_of_absNorm_le ((Nat.le_self_pow hne _).trans hpow)
  · have h2 : 2 ≤ v.asIdeal.absNorm := HeightOneSpectrum.one_lt_absNorm v
    have hlt : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
    exact (hlt.trans (Nat.pow_le_pow_left h2 k)).trans hpow

/-- Finite Euler product upper bound on `IdealFactor K`: for any nonnegative local
weights `u_loc v k ≥ 0` with `u_loc v 0 = 1`, the sum of `I.prod u_loc` over
`idealsUpTo K N` is bounded by `exp (∑ p ∈ primeIdealBox K N, u_loc p.1 p.2)`. -/
theorem finite_ideal_euler {u_loc : FinPlace K → ℕ → ℝ}
    (h0 : ∀ v, u_loc v 0 = 1) (hnn : ∀ v k, 0 ≤ u_loc v k) (N : ℕ) :
    (∑ I ∈ idealsUpTo K N, I.prod u_loc) ≤
      Real.exp (∑ p ∈ primeIdealBox K N, u_loc p.1 p.2) := by
  let P : Finset (FinPlace K) := placesUpTo K N
  let K_set (v : ↥P) : Finset ℕ :=
    insert 0 ((Finset.Icc 1 N).filter fun k => v.val.asIdeal.absNorm ^ k ≤ N)
  let Box : Finset (↥P → ℕ) := Fintype.piFinset K_set
  have hinj : Set.InjOn (idealOfBox P) (↑Box : Set (↥P → ℕ)) := by
    intro g₁ _ g₂ _ heq
    funext v
    have h := congrArg (fun I : IdealFactor K => I v.val) heq
    simpa [idealOfBox_apply, v.prop] using h
  have hsub : idealsUpTo K N ⊆ Box.image (idealOfBox P) := by
    intro I hI
    have hle : idealNorm I ≤ N := mem_idealsUpTo.mp hI
    rw [Finset.mem_image]
    let g : ↥P → ℕ := fun v => I v.val
    refine ⟨g, Fintype.mem_piFinset.mpr fun v => ?_, ?_⟩
    · simp only [K_set, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc, g]
      rcases Nat.eq_zero_or_pos (I v.val) with hzero | hpos
      · exact Or.inl hzero
      · refine Or.inr ⟨⟨hpos, ?_⟩, (pow_le_idealNorm I v.val).trans hle⟩
        have h2 : 2 ≤ v.val.asIdeal.absNorm := HeightOneSpectrum.one_lt_absNorm v.val
        exact (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h2 _)).trans
          ((pow_le_idealNorm I v.val).trans hle)
    · ext w
      rw [idealOfBox_apply]
      by_cases hw : w ∈ P
      · simp [hw, g]
      · rw [dite_eq_right hw]
        by_contra hne
        have habs : w.asIdeal.absNorm ≤ N :=
          ((Nat.le_self_pow (Ne.symm hne) _).trans (pow_le_idealNorm I w)).trans hle
        exact hw (mem_placesUpTo_of_absNorm_le habs)
  have hprod_eq (g : ↥P → ℕ) :
      (idealOfBox P g).prod u_loc = ∏ v : ↥P, u_loc v.val (g v) := by
    unfold Finsupp.prod
    have hsupp_sub : (idealOfBox P g).support ⊆ P := by
      intro w hw
      rw [Finsupp.mem_support_iff, idealOfBox_apply] at hw
      by_contra hnot
      simp [hnot] at hw
    rw [Finset.prod_subset hsupp_sub (fun w _ hw => by
      rw [Finsupp.notMem_support_iff.mp hw, h0])]
    rw [← Finset.prod_attach P]
    refine Finset.prod_congr rfl fun v _ => ?_
    simp [idealOfBox_apply, v.prop]
  calc
    (∑ I ∈ idealsUpTo K N, I.prod u_loc)
      ≤ ∑ I ∈ Box.image (idealOfBox P), I.prod u_loc :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun I _ _ => Finset.prod_nonneg fun v _ => hnn v (I v))
    _ = ∑ g ∈ Box, ∏ v : ↥P, u_loc v.val (g v) := by
        rw [Finset.sum_image hinj]
        exact Finset.sum_congr rfl fun g _ => hprod_eq g
    _ = ∏ v : ↥P, ∑ k ∈ K_set v, u_loc v.val k :=
        (Finset.prod_univ_sum K_set (fun v k => u_loc v.val k)).symm
    _ ≤ ∏ v : ↥P, Real.exp
          (∑ k ∈ (Finset.Icc 1 N).filter (fun k => v.val.asIdeal.absNorm ^ k ≤ N),
            u_loc v.val k) := by
        refine Finset.prod_le_prod₀ (fun v _ => Finset.sum_nonneg fun k _ => hnn v.val k)
          fun v _ => ?_
        have h0_not : 0 ∉ (Finset.Icc 1 N).filter (fun k => v.val.asIdeal.absNorm ^ k ≤ N) := by
          simp
        dsimp [K_set]
        rw [Finset.sum_insert h0_not, h0 v.val, add_comm]
        exact Real.add_one_le_exp _
    _ = Real.exp (∑ v : ↥P,
          ∑ k ∈ (Finset.Icc 1 N).filter (fun k => v.val.asIdeal.absNorm ^ k ≤ N),
            u_loc v.val k) := by
        rw [← Real.exp_sum]
    _ = Real.exp (∑ p ∈ primeIdealBox K N, u_loc p.1 p.2) := by
        congr 1
        rw [Finset.univ_eq_attach, Finset.sum_attach P (fun v =>
          ∑ k ∈ (Finset.Icc 1 N).filter (fun k => v.asIdeal.absNorm ^ k ≤ N), u_loc v k)]
        unfold primeIdealBox
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_filter]

end FiniteIdealEuler

/-! ## Section 3: Formal inversion and geometric series for `completeSym` and `invPolyCoeff` -/

section SatakePolynomials

@[simp]
lemma completeSym_zero_right : ∀ {d : ℕ} (α : Fin d → ℂ), completeSym α 0 = 1
  | 0, _ => rfl
  | _ + 1, α => by
    simp [completeSym, completeSym_zero_right (α ∘ Fin.succ)]

lemma completeSym_succ_step {d : ℕ} (α : Fin (d + 1) → ℂ) (m : ℕ) :
    completeSym α (m + 1) =
      completeSym (α ∘ Fin.succ) (m + 1) + α 0 * completeSym α m := by
  simp only [completeSym]
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, add_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_succ', Nat.succ_sub_succ_eq_sub, mul_assoc]

lemma invPolyCoeff_zero : ∀ {d : ℕ} (α : Fin d → ℂ), invPolyCoeff α 0 = 1
  | 0, _ => by simp [invPolyCoeff]
  | _ + 1, α => by
    unfold invPolyCoeff
    rw [Fin.prod_univ_succ, Polynomial.mul_coeff_zero]
    have h0 : (1 - Polynomial.C (α 0) * Polynomial.X).coeff 0 = 1 := by simp
    rw [h0, one_mul]
    exact invPolyCoeff_zero (α ∘ Fin.succ)

lemma invPolyCoeff_eq_zero_of_lt :
    ∀ {d : ℕ} (α : Fin d → ℂ) {r : ℕ}, d < r → invPolyCoeff α r = 0
  | 0, _, r, hr => by
    unfold invPolyCoeff
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Polynomial.coeff_one]
    exact ite_eq_right (by omega)
  | d + 1, α, r, hr => by
    unfold invPolyCoeff
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    refine lt_of_le_of_lt (Polynomial.natDegree_prod_le _ _) ?_
    have hle : (∑ _i : Fin (d + 1), (1 : ℕ)) = d + 1 := by simp
    refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) (hle.trans_lt hr)
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    simp only [Polynomial.natDegree_one, zero_max]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)

private lemma invPoly_step {d : ℕ} (α : Fin (d + 1) → ℂ) (j : ℕ) :
    invPolyCoeff α j =
      invPolyCoeff (α ∘ Fin.succ) j -
        if j = 0 then 0 else α 0 * invPolyCoeff (α ∘ Fin.succ) (j - 1) := by
  unfold invPolyCoeff
  rw [Fin.prod_univ_succ]
  rcases j with _ | j
  · rw [Polynomial.mul_coeff_zero]
    simp
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [sub_mul, Polynomial.coeff_sub, one_mul, mul_assoc,
      Polynomial.C_mul', Polynomial.X_mul, Polynomial.coeff_smul,
      Polynomial.coeff_mul_X, smul_eq_mul]
    rfl

/-- Formal Dirichlet-series inverse identity between `invPolyCoeff α` and `completeSym α`. -/
theorem invPolyCoeff_mul_completeSym {d : ℕ} (α : Fin d → ℂ) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), invPolyCoeff α j * completeSym α (k - j)) =
      if k = 0 then 1 else 0 := by
  induction d generalizing k with
  | zero =>
    rcases k with _ | k
    · simp [invPolyCoeff_zero, completeSym_zero_right]
    · rw [Finset.sum_range_succ']
      simp [completeSym, invPolyCoeff_eq_zero_of_lt α (Nat.zero_lt_succ _)]
  | succ d ih =>
    rcases k with _ | k
    · simp [invPolyCoeff_zero, completeSym_zero_right]
    · have ih_step := ih (α ∘ Fin.succ) (k + 1)
      simp only [Nat.succ_ne_zero, ↓reduceIte] at ih_step ⊢
      let β := α ∘ Fin.succ
      have hsplit :
          (∑ j ∈ Finset.range (k + 2), invPolyCoeff α j * completeSym α (k + 1 - j)) =
            (∑ j ∈ Finset.range (k + 2), invPolyCoeff β j * completeSym α (k + 1 - j)) -
              ∑ j ∈ Finset.range (k + 1),
                α 0 * invPolyCoeff β j * completeSym α (k - j) := by
        simp_rw [invPoly_step α, sub_mul, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_range_succ']
        simp [β]
      rw [hsplit]
      have hbody :
          (∑ j ∈ Finset.range (k + 1), invPolyCoeff β j * completeSym α (k + 1 - j)) =
            (∑ j ∈ Finset.range (k + 1), invPolyCoeff β j * completeSym β (k + 1 - j)) +
              ∑ j ∈ Finset.range (k + 1),
                α 0 * invPolyCoeff β j * completeSym α (k - j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub_eq : k + 1 - j = (k - j) + 1 := by omega
        rw [hsub_eq, completeSym_succ_step α (k - j)]
        dsimp [β]
        ring
      have hfirst :
          (∑ j ∈ Finset.range (k + 2), invPolyCoeff β j * completeSym α (k + 1 - j)) =
            (∑ j ∈ Finset.range (k + 2), invPolyCoeff β j * completeSym β (k + 1 - j)) +
              ∑ j ∈ Finset.range (k + 1),
                α 0 * invPolyCoeff β j * completeSym α (k - j) := by
        conv_lhs => rw [Finset.sum_range_succ]
        conv_rhs => rw [Finset.sum_range_succ]
        simp only [Nat.sub_self, completeSym_zero_right, mul_one]
        rw [hbody]
        ring
      rw [hfirst, add_sub_cancel_right]
      exact ih_step

/-- Absolute summability of the local Satake Taylor series when `‖α i * z‖ < 1`. -/
lemma summable_norm_completeSym {d : ℕ} (α : Fin d → ℂ) {z : ℂ}
    (hz : ∀ i : Fin d, ‖α i * z‖ < 1) :
    Summable (fun k : ℕ => ‖completeSym α k * z ^ k‖) := by
  induction d with
  | zero =>
    refine (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).summable.of_nonneg_of_le
      (fun _ => norm_nonneg _) fun k => ?_
    rcases k with _ | k <;> simp [completeSym]
  | succ d ih =>
    have hs1 : Summable (fun j : ℕ => ‖(α 0 * z) ^ j‖) := by
      simp_rw [norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg _) (hz 0)
    have hs2 : Summable (fun m : ℕ => ‖completeSym (α ∘ Fin.succ) m * z ^ m‖) :=
      ih (α ∘ Fin.succ) (fun i => hz i.succ)
    have hanti := summable_norm_sum_mul_antidiagonal_of_summable_norm hs1 hs2
    refine hanti.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
    refine le_of_eq (congrArg norm ?_)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [completeSym, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hk_eq : z ^ k = z ^ j * z ^ (k - j) := by
      rw [← pow_add, Nat.add_sub_of_le hjk]
    rw [hk_eq, mul_pow]
    ring

/-- Local geometric-series expansion of `∏ i : Fin d, (1 - α i * z)⁻¹` in terms of `completeSym α`. -/
theorem hasSum_completeSym {d : ℕ} (α : Fin d → ℂ) {z : ℂ}
    (hz : ∀ i : Fin d, ‖α i * z‖ < 1) :
    HasSum (fun k : ℕ => completeSym α k * z ^ k) (∏ i : Fin d, (1 - α i * z)⁻¹) := by
  induction d with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    refine (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun fun k => ?_
    rcases k with _ | k <;> simp [completeSym]
  | succ d ih =>
    rw [Fin.prod_univ_succ]
    have h0 : HasSum (fun j : ℕ => (α 0 * z) ^ j) ((1 - α 0 * z)⁻¹) :=
      hasSum_geometric_of_norm_lt_one (hz 0)
    have h0_abs : Summable (fun j : ℕ => ‖(α 0 * z) ^ j‖) := by
      simp_rw [norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg _) (hz 0)
    have htail : HasSum (fun m : ℕ => completeSym (α ∘ Fin.succ) m * z ^ m)
        (∏ i : Fin d, (1 - α i.succ * z)⁻¹) :=
      ih (α ∘ Fin.succ) (fun i => hz i.succ)
    have htail_abs : Summable (fun m : ℕ => ‖completeSym (α ∘ Fin.succ) m * z ^ m‖) :=
      summable_norm_completeSym (α ∘ Fin.succ) (fun i => hz i.succ)
    have hsum_anti : Summable (fun k : ℕ =>
        ∑ p ∈ Finset.antidiagonal k,
          (α 0 * z) ^ p.1 * (completeSym (α ∘ Fin.succ) p.2 * z ^ p.2)) :=
      (summable_norm_sum_mul_antidiagonal_of_summable_norm h0_abs htail_abs).of_norm
    have htsum_eq := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h0_abs htail_abs
    rw [h0.tsum_eq, htail.tsum_eq] at htsum_eq
    have hprod : HasSum (fun k : ℕ =>
        ∑ p ∈ Finset.antidiagonal k,
          (α 0 * z) ^ p.1 * (completeSym (α ∘ Fin.succ) p.2 * z ^ p.2))
        ((1 - α 0 * z)⁻¹ * ∏ i : Fin d, (1 - α i.succ * z)⁻¹) := by
      rw [htsum_eq]
      exact hsum_anti.hasSum
    refine hprod.congr_fun fun k => ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [completeSym, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hk_eq : z ^ k = z ^ j * z ^ (k - j) := by
      rw [← pow_add, Nat.add_sub_of_le hjk]
    rw [hk_eq, mul_pow]
    ring

end SatakePolynomials

/-! ## Section 4: Family ideal coefficients, convolution, `dirichletGroup`, and `F.L_bad` -/

section FamilyDirichletSeries

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}

/-- Local prime-power coefficient of `F` outside `F.badPlaces`. -/
noncomputable def aLoc (F : Family K d) (v : FinPlace K) (k : ℕ) : ℂ :=
  if k = 0 then 1 else if v ∈ F.badPlaces then 0 else completeSym (F.satake v) k

/-- Local inverse prime-power coefficient of `F` outside `F.badPlaces`. -/
noncomputable def bLoc (F : Family K d) (v : FinPlace K) (k : ℕ) : ℂ :=
  if k = 0 then 1 else if v ∈ F.badPlaces then 0 else invPolyCoeff (F.satake v) k

@[simp] lemma aLoc_zero (F : Family K d) (v : FinPlace K) : aLoc F v 0 = 1 := rfl
@[simp] lemma bLoc_zero (F : Family K d) (v : FinPlace K) : bLoc F v 0 = 1 := rfl

lemma bLoc_eq_zero_of_lt (F : Family K d) (v : FinPlace K) {r : ℕ} (hr : d < r) :
    bLoc F v r = 0 := by
  have hr0 : r ≠ 0 := by omega
  simp only [bLoc, ite_eq_right hr0]
  split_ifs
  · rfl
  · exact invPolyCoeff_eq_zero_of_lt (F.satake v) hr

lemma bLoc_mul_aLoc (F : Family K d) (v : FinPlace K) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), bLoc F v j * aLoc F v (k - j)) =
      if k = 0 then 1 else 0 := by
  rcases k with _ | k
  · simp
  simp only [Nat.succ_ne_zero, ↓reduceIte]
  by_cases hv : v ∈ F.badPlaces
  · refine Finset.sum_eq_zero fun j hj => ?_
    rcases j with _ | j
    · simp [aLoc, hv]
    · simp [bLoc, hv]
  · have ha (m : ℕ) : aLoc F v m = completeSym (F.satake v) m := by
      rcases m with _ | m <;> simp [aLoc, hv]
    have hb (m : ℕ) : bLoc F v m = invPolyCoeff (F.satake v) m := by
      rcases m with _ | m <;> simp [bLoc, hv, invPolyCoeff_zero]
    simp_rw [ha, hb]
    simpa using invPolyCoeff_mul_completeSym (F.satake v) (k + 1)

/-- Multiplicative Satake coefficient `a_F(I)` on `IdealFactor K`. -/
noncomputable def aCoeff (F : Family K d) (I : IdealFactor K) : ℂ :=
  I.prod (aLoc F)

/-- Multiplicative inverse coefficient `b_F(I)` on `IdealFactor K`. -/
noncomputable def bCoeff (F : Family K d) (I : IdealFactor K) : ℂ :=
  I.prod (bLoc F)

/-- Multiplicative Hecke character value `χ(I)` on `IdealFactor K`. -/
noncomputable def heckeIdeal (χ : CFT.Hecke K) (I : IdealFactor K) : ℂ :=
  I.prod fun v k => (χ.euler v : ℂ) ^ k

@[simp] lemma aCoeff_zero (F : Family K d) : aCoeff F 0 = 1 := by simp [aCoeff]
@[simp] lemma bCoeff_zero (F : Family K d) : bCoeff F 0 = 1 := by simp [bCoeff]
@[simp] lemma heckeIdeal_zero (χ : CFT.Hecke K) : heckeIdeal χ 0 = 1 := by simp [heckeIdeal]

lemma heckeIdeal_add (χ : CFT.Hecke K) (I J : IdealFactor K) :
    heckeIdeal χ (I + J) = heckeIdeal χ I * heckeIdeal χ J := by
  unfold heckeIdeal
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

lemma norm_heckeIdeal_le_one (χ : CFT.Hecke K) (I : IdealFactor K) :
    ‖heckeIdeal χ I‖ ≤ 1 := by
  unfold heckeIdeal Finsupp.prod
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun v _ => ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (norm_hecke_euler_le_one χ v)

/-- Multiplicativity of `I.prod f_loc` on `Finsupp.single a j + q` when `a ∉ q.support`. -/
lemma prod_single_add_of_notMem {M : Type*} [CommMonoid M]
    {f_loc : FinPlace K → ℕ → M} (hf0 : ∀ v, f_loc v 0 = 1)
    {a : FinPlace K} {q : IdealFactor K} (ha : a ∉ q.support) (j : ℕ) :
    (Finsupp.single a j + q).prod f_loc = f_loc a j * q.prod f_loc := by
  have hqa : q a = 0 := Finsupp.notMem_support_iff.mp ha
  by_cases hj : j = 0
  · subst hj
    simp [hf0 a]
  · unfold Finsupp.prod
    have hsupp : (Finsupp.single a j + q).support = insert a q.support := by
      ext w
      simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
        Finset.mem_insert]
      by_cases haw : a = w
      · subst haw
        simp [hqa, hj]
      · simp [haw, Ne.symm haw]
    rw [hsupp, Finset.prod_insert ha]
    congr 1
    · simp [hqa]
    · refine Finset.prod_congr rfl fun w hw => ?_
      have haw : a ≠ w := fun h => ha (h ▸ hw)
      simp [haw]

/-- Dirichlet convolution on the ideal monoid `IdealFactor K`. -/
noncomputable def idealConv (f g : IdealFactor K → ℂ) (I : IdealFactor K) : ℂ :=
  ∑ p ∈ Finset.antidiagonal I, f p.1 * g p.2

/-- Factorizable functions convolve locally on `IdealFactor K`. -/
lemma idealConv_prod {f_loc g_loc : FinPlace K → ℕ → ℂ}
    (hf0 : ∀ v, f_loc v 0 = 1) (hg0 : ∀ v, g_loc v 0 = 1) (I : IdealFactor K) :
    idealConv (fun J => J.prod f_loc) (fun J => J.prod g_loc) I =
      I.prod (fun v k => ∑ j ∈ Finset.range (k + 1), f_loc v j * g_loc v (k - j)) := by
  classical
  induction I using Finsupp.induction with
  | zero => simp [idealConv]
  | single_add a k s ha hk ih =>
    rw [prod_single_add_of_notMem
      (fun v => by simp [hf0 v, hg0 v]) ha k, ← ih]
    unfold idealConv
    let S_prod := (Finset.range (k + 1)) ×ˢ (Finset.antidiagonal s)
    let φ : ℕ × (IdealFactor K × IdealFactor K) → IdealFactor K × IdealFactor K :=
      fun x => (Finsupp.single a x.1 + x.2.1, Finsupp.single a (k - x.1) + x.2.2)
    have hsa : s a = 0 := Finsupp.notMem_support_iff.mp ha
    have hq_not {q₁ q₂ : IdealFactor K} (hq : (q₁, q₂) ∈ Finset.antidiagonal s) :
        a ∉ q₁.support ∧ a ∉ q₂.support := by
      have hsum : q₁ a + q₂ a = 0 := by
        have := congrArg (fun J : IdealFactor K => J a) (Finset.mem_antidiagonal.mp hq)
        simpa [hsa] using this
      exact ⟨Finsupp.notMem_support_iff.mpr (by omega),
        Finsupp.notMem_support_iff.mpr (by omega)⟩
    have hinj : Set.InjOn φ (↑S_prod : Set _) := by
      rintro ⟨j, q₁, q₂⟩ h₁ ⟨j', q₁', q₂'⟩ h₂ heq
      obtain ⟨_, hq⟩ := Finset.mem_product.mp h₁
      obtain ⟨_, hq'⟩ := Finset.mem_product.mp h₂
      have hqa := hq_not hq
      have hqa' := hq_not hq'
      have hqa1 : q₁ a = 0 := Finsupp.notMem_support_iff.mp hqa.1
      have hqa1' : q₁' a = 0 := Finsupp.notMem_support_iff.mp hqa'.1
      have heq1 : Finsupp.single a j + q₁ = Finsupp.single a j' + q₁' := congrArg Prod.fst heq
      have heq2 : Finsupp.single a (k - j) + q₂ = Finsupp.single a (k - j') + q₂' :=
        congrArg Prod.snd heq
      have hj_eq : j = j' := by
        have hval := congrArg (fun J : IdealFactor K => J a) heq1
        simpa [hqa1, hqa1'] using hval
      subst hj_eq
      exact Prod.ext rfl (Prod.ext (add_left_cancel heq1) (add_left_cancel heq2))
    have himg : S_prod.image φ = Finset.antidiagonal (Finsupp.single a k + s) := by
      ext ⟨p₁, p₂⟩
      simp only [Finset.mem_image, Finset.mem_antidiagonal, S_prod, Finset.mem_product,
        Finset.mem_range, Prod.exists, φ, Prod.mk.injEq]
      constructor
      · rintro ⟨j, q₁, q₂, ⟨hjk, hqs⟩, rfl, rfl⟩
        have hjk_le : j ≤ k := Nat.lt_succ_iff.mp hjk
        calc
          (Finsupp.single a j + q₁) + (Finsupp.single a (k - j) + q₂)
            = (Finsupp.single a j + Finsupp.single a (k - j)) + (q₁ + q₂) := by abel
          _ = Finsupp.single a k + s := by
              rw [← Finsupp.single_add, Nat.add_sub_of_le hjk_le, hqs]
      · intro hp
        let j : ℕ := p₁ a
        let q₁ : IdealFactor K := p₁.erase a
        let q₂ : IdealFactor K := p₂.erase a
        have hpa : p₁ a + p₂ a = k := by
          have := congrArg (fun J : IdealFactor K => J a) hp
          simpa [hsa] using this
        have hj_lt : j < k + 1 := by dsimp [j]; omega
        have hp2a : p₂ a = k - j := by dsimp [j]; omega
        have hq_sum : q₁ + q₂ = s := by
          ext w
          simp only [q₁, q₂, Finsupp.add_apply]
          by_cases hwa : w = a
          · subst hwa
            simp [hsa]
          · rw [Finsupp.erase_ne hwa, Finsupp.erase_ne hwa]
            have hw := congrArg (fun J : IdealFactor K => J w) hp
            simpa [Finsupp.single_apply, Ne.symm hwa] using hw
        refine ⟨j, q₁, q₂, ⟨hj_lt, hq_sum⟩, ?_, ?_⟩
        · exact Finsupp.single_add_erase a p₁
        · rw [← hp2a]
          exact Finsupp.single_add_erase a p₂
    rw [← himg, Finset.sum_image hinj]
    dsimp [S_prod]
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨hq1, hq2⟩ := hq_not hq
    dsimp [φ]
    rw [prod_single_add_of_notMem hf0 hq1 j, prod_single_add_of_notMem hg0 hq2 (k - j)]
    ring

/-- Global Dirichlet inverse identity `(b_F ★ a_F)(I) = δ_0(I)`. -/
theorem idealConv_bCoeff_aCoeff (F : Family K d) (I : IdealFactor K) :
    idealConv (bCoeff F) (aCoeff F) I = if I = 0 then 1 else 0 := by
  unfold bCoeff aCoeff
  rw [idealConv_prod (bLoc_zero F) (aLoc_zero F) I]
  simp_rw [bLoc_mul_aLoc F]
  by_cases hI : I = 0
  · subst hI; simp
  · rw [ite_eq_right hI]
    obtain ⟨v, hv⟩ : ∃ v, I v ≠ 0 := by
      by_contra! hall
      exact hI (Finsupp.ext hall)
    unfold Finsupp.prod
    exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hv) (ite_eq_right hv)

/-- Twisting commutes with ideal convolution for any completely multiplicative weight. -/
lemma idealConv_mul_hom (φ : IdealFactor K → ℂ)
    (hadd : ∀ I J, φ (I + J) = φ I * φ J) (f g : IdealFactor K → ℂ) (I : IdealFactor K) :
    idealConv (fun J => f J * φ J) (fun J => g J * φ J) I =
      idealConv f g I * φ I := by
  unfold idealConv
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.mem_antidiagonal.mp hp, hadd p.1 p.2]
  ring

/-- Group an ideal function `f : IdealFactor K → ℂ` into a Dirichlet series sequence `ℕ → ℂ`
by absolute ideal norm. -/
noncomputable def dirichletGroup (f : IdealFactor K → ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else ∑ I ∈ idealsOfNorm K n, f I

@[simp] lemma dirichletGroup_zero (f : IdealFactor K → ℂ) : dirichletGroup f 0 = 0 := rfl

lemma dirichletGroup_one (f : IdealFactor K → ℂ) : dirichletGroup f 1 = f 0 := by
  simp [dirichletGroup]

lemma poly_dirichletGroup (f : IdealFactor K → ℂ) (N : ℕ) (w : ℕ → ℝ) (s : ℂ) :
    HybridDensity.poly (dirichletGroup f) N w s =
      ∑ I ∈ idealsUpTo K N,
        f I * (idealNorm I : ℂ) ^ (-s) * (w (idealNorm I) : ℂ) := by
  unfold HybridDensity.poly
  rw [sum_idealsUpTo_eq_sum_norm N]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
  simp only [dirichletGroup, ite_eq_right hn0, Finset.sum_mul]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [mem_idealsOfNorm.mp hI]

/-- `dirichletGroup` intertwines `idealConv` on `IdealFactor K` with `LSeries.convolution` on `ℕ`. -/
theorem dirichletGroup_idealConv (f g : IdealFactor K → ℂ) :
    LSeries.convolution (dirichletGroup f) (dirichletGroup g) =
      dirichletGroup (idealConv f g) := by
  funext n
  rw [LSeries.convolution_def]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  simp only [dirichletGroup, ite_eq_right hn0]
  let P_box : Finset (IdealFactor K × IdealFactor K) :=
    ((idealsUpTo K n) ×ˢ (idealsUpTo K n)).filter
      fun p => idealNorm p.1 * idealNorm p.2 = n
  -- Group `P_box` first by `(idealNorm p.1, idealNorm p.2) ∈ Nat.divisorsAntidiagonal n`
  have hmaps1 : ∀ p ∈ P_box, (idealNorm p.1, idealNorm p.2) ∈ Nat.divisorsAntidiagonal n := by
    intro p hp
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨(Finset.mem_filter.mp hp).2, hn0⟩
  have hlhs :
      (∑ ab ∈ Nat.divisorsAntidiagonal n,
        (if ab.1 = 0 then 0 else ∑ I ∈ idealsOfNorm K ab.1, f I) *
          (if ab.2 = 0 then 0 else ∑ J ∈ idealsOfNorm K ab.2, g J)) =
        ∑ p ∈ P_box, f p.1 * g p.2 := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps1]
    refine Finset.sum_congr rfl fun ab hab => ?_
    obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hab
    have ha0 : ab.1 ≠ 0 := fun h => hn0 (by rw [← hprod, h, zero_mul])
    have hb0 : ab.2 ≠ 0 := fun h => hn0 (by rw [← hprod, h, mul_zero])
    simp only [ite_eq_right ha0, ite_eq_right hb0]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ⟨I, J⟩
    simp only [Finset.mem_product, mem_idealsOfNorm, Finset.mem_filter, P_box,
      mem_idealsUpTo]
    constructor
    · rintro ⟨hI_eq, hJ_eq⟩
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, Prod.ext hI_eq hJ_eq⟩
      · rw [hI_eq, ← hprod]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hb0)
      · rw [hJ_eq, ← hprod]; exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ha0)
      · rw [hI_eq, hJ_eq, hprod]
    · rintro ⟨_, hpair⟩
      exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
  -- Group `P_box` second by `p.1 + p.2 ∈ idealsOfNorm K n`
  have hmaps2 : ∀ p ∈ P_box, p.1 + p.2 ∈ idealsOfNorm K n := by
    intro p hp
    rw [mem_idealsOfNorm, idealNorm_add]
    exact (Finset.mem_filter.mp hp).2
  have hrhs :
      (∑ M ∈ idealsOfNorm K n, idealConv f g M) = ∑ p ∈ P_box, f p.1 * g p.2 := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps2]
    refine Finset.sum_congr rfl fun M hM => ?_
    have hMn : idealNorm M = n := mem_idealsOfNorm.mp hM
    unfold idealConv
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ⟨I, J⟩
    simp only [Finset.mem_antidiagonal, Finset.mem_filter, P_box, Finset.mem_product,
      mem_idealsUpTo]
    constructor
    · intro hsum
      have hmul : idealNorm I * idealNorm J = n := by
        rw [← idealNorm_add, hsum, hMn]
      refine ⟨⟨⟨?_, ?_⟩, hmul⟩, hsum⟩
      · rw [← hmul]; exact Nat.le_mul_of_pos_right _ (idealNorm_pos J)
      · rw [← hmul]; exact Nat.le_mul_of_pos_left _ (idealNorm_pos I)
    · exact fun h => h.2
  exact hlhs.trans hrhs.symm

/-! ### Prime-power logarithmic mass bounds and family-uniform summability -/

lemma primePowerMass_nonneg (F : Family K d) (v : FinPlace K) (k : ℕ) :
    0 ≤ F.primePowerMass v k := by
  unfold Family.primePowerMass
  split_ifs
  · exact le_rfl
  · positivity

lemma log_finPlace_pow_pos (v : FinPlace K) {k : ℕ} (hk : 1 ≤ k) :
    0 < Real.log (((v.asIdeal.absNorm : ℝ) ^ k)) := by
  have h1 : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  exact Real.log_pos (one_lt_pow₀ h1 (by omega))

lemma PrimePowerBound.single {F : Family K d} {A_prime : ℝ}
    (hF : F.PrimePowerBound A_prime) (v : FinPlace K) {k : ℕ} (hk : 1 ≤ k) :
    F.primePowerMass v k ≤ A_prime := by
  have hl := log_finPlace_pow_pos v hk
  have hs := hF _ hl {(v, k)} (by simp [hk])
  simpa only [Finset.sum_singleton, mul_le_mul_iff_left₀ hl] using hs

/-- Uniform `δ`-damped prime-power sum bound from `Family.PrimePowerBound A_prime`. -/
lemma primePower_damped_sum_le {A_prime δ : ℝ} (hA : 1 ≤ A_prime) (hδ : 0 < δ) :
    ∃ C_pp : ℝ, 0 ≤ C_pp ∧
      ∀ (F : Family K d), F.PrimePowerBound A_prime →
        ∀ N : ℕ,
          (∑ p ∈ primeIdealBox K N,
            F.primePowerMass p.1 p.2 /
              (((p.1.asIdeal.absNorm : ℝ) ^ p.2) ^ δ)) ≤ C_pp := by
  -- Use `(N v)^(k * δ) = exp (δ * log ((N v)^k)) ≥ δ * log ((N v)^k)`?
  -- Wait: `1 / x^δ` is NOT summable with `1 / (δ * log x)`, we need `x^δ ≥ (δ^2 / 2) * (log x)^2`!
  -- YES!! `exp (δ * t) ≥ 1 + δ * t + (δ * t)^2 / 2` for `t ≥ 0`!!
  -- Even simpler: dyadic blocks `t ∈ (2^m, 2^(m+1)]` with `exp (δ * t) ≥ (1 + δ * 2^m)^2 / ...`!
  -- Let's use `exp u ≥ u^2 / 2` (`Real.pow_div_factorial_le_exp u hu 2`) on dyadic blocks!
  let C_pp : ℝ := 4 * A_prime + (8 * A_prime / δ ^ 2) * (∑' m : ℕ, (1 / (2 : ℝ)) ^ m)
  have hgeom : Summable (fun m : ℕ => (1 / (2 : ℝ)) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hC_nn : 0 ≤ C_pp := by
    dsimp [C_pp]
    have htsum_nn : 0 ≤ ∑' m : ℕ, (1 / (2 : ℝ)) ^ m :=
      tsum_nonneg fun m => by positivity
    positivity
  refine ⟨C_pp, hC_nn, fun F hF N => ?_⟩
  let t_fn (p : FinPlace K × ℕ) : ℝ := Real.log (((p.1.asIdeal.absNorm : ℝ) ^ p.2))
  let g_term (p : FinPlace K × ℕ) : ℝ :=
    F.primePowerMass p.1 p.2 / (((p.1.asIdeal.absNorm : ℝ) ^ p.2) ^ δ)
  have hg_nn (p : FinPlace K × ℕ) : 0 ≤ g_term p :=
    div_nonneg (primePowerMass_nonneg F p.1 p.2) (by positivity)
  -- Split `primeIdealBox K N` into `S₀ = {t ≤ 1}` and `S_hi = {1 < t}`
  let B_box := primeIdealBox K N
  let S₀ := B_box.filter fun p => t_fn p ≤ 1
  let S_hi := B_box.filter fun p => ¬ t_fn p ≤ 1
  have hsplit : (∑ p ∈ B_box, g_term p) = (∑ p ∈ S₀, g_term p) + (∑ p ∈ S_hi, g_term p) :=
    (Finset.sum_filter_add_sum_filter_not B_box (fun p => t_fn p ≤ 1) g_term).symm
  -- Bound `S₀`: every `p ∈ B_box` has `(N p.1)^p.2 ≥ 2`, so `t_fn p ≥ log 2 ≥ 1 / 2`!
  have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    rw [Real.le_log_iff_exp_le zero_lt_two]
    have hneg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    calc
      Real.exp (1 / 2) = Real.exp (1 / 2) * 1 := (mul_one _).symm
      _ ≤ Real.exp (1 / 2) * (2 * Real.exp (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = 2 * (Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ))) := by ring
      _ = 2 := by rw [← Real.exp_add]; simp
  have hS0_le : (∑ p ∈ S₀, g_term p) ≤ 4 * A_prime := by
    have h1 := hF 1 zero_lt_one S₀ fun p hp =>
      ⟨(mem_primeIdealBox.mp (Finset.mem_filter.mp hp).1).1, (Finset.mem_filter.mp hp).2⟩
    calc
      (∑ p ∈ S₀, g_term p)
        ≤ ∑ p ∈ S₀, 2 * (F.primePowerMass p.1 p.2 * t_fn p) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hp_box, _⟩ := Finset.mem_filter.mp hp
          obtain ⟨hk1, _⟩ := mem_primeIdealBox.mp hp_box
          have h2 : (2 : ℝ) ≤ ((p.1.asIdeal.absNorm : ℝ) ^ p.2) := by
            have hge2 : (2 : ℝ) ≤ (p.1.asIdeal.absNorm : ℝ) := by
              exact_mod_cast HeightOneSpectrum.one_lt_absNorm p.1
            calc (2 : ℝ) ≤ (p.1.asIdeal.absNorm : ℝ) ^ (1 : ℕ) := by simpa using hge2
              _ ≤ (p.1.asIdeal.absNorm : ℝ) ^ p.2 :=
                  pow_le_pow_right₀ (by linarith) hk1
          have ht_half : 1 / 2 ≤ t_fn p :=
            hlog2_half.trans (Real.log_le_log zero_lt_two h2)
          have hrpow_ge1 : 1 ≤ (((p.1.asIdeal.absNorm : ℝ) ^ p.2) ^ δ) :=
            Real.one_le_rpow (by linarith) hδ.le
          have hdiv_le : g_term p ≤ F.primePowerMass p.1 p.2 :=
            div_le_self (primePowerMass_nonneg F p.1 p.2) hrpow_ge1
          have hm_nn := primePowerMass_nonneg F p.1 p.2
          nlinarith
      _ = 2 * ∑ p ∈ S₀, F.primePowerMass p.1 p.2 * t_fn p := by rw [← Finset.mul_sum]
      _ ≤ 2 * (A_prime * 1) := mul_le_mul_of_nonneg_left h1 zero_le_two
      _ ≤ 4 * A_prime := by linarith
  -- Bound `S_hi`: every `p ∈ S_hi` has `1 < t_fn p ≤ N + 1 ≤ 2^(N + 1)`
  let M_top : ℕ := N + 1
  let block (m : ℕ) : Finset (FinPlace K × ℕ) :=
    S_hi.filter fun p => (2 : ℝ) ^ m < t_fn p ∧ t_fn p ≤ (2 : ℝ) ^ (m + 1)
  have hcover : S_hi ⊆ (Finset.range M_top).biUnion block := by
    intro p hp
    obtain ⟨hp_box, ht_gt1⟩ := Finset.mem_filter.mp hp
    push Not at ht_gt1
    obtain ⟨_, hpow_N⟩ := mem_primeIdealBox.mp hp_box
    have ht_le_N : t_fn p ≤ (N : ℝ) := by
      dsimp [t_fn]
      have hpos : (0 : ℝ) < ((p.1.asIdeal.absNorm : ℝ) ^ p.2) := by
        have : 0 < p.1.asIdeal.absNorm :=
          lt_trans Nat.zero_lt_one (HeightOneSpectrum.one_lt_absNorm p.1)
        positivity
      have hle_N : ((p.1.asIdeal.absNorm : ℝ) ^ p.2) ≤ (N : ℝ) := by exact_mod_cast hpow_N
      exact (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
    -- Choose minimal `k ≥ 1` with `t_fn p ≤ 2^k`? Wait: `m = ⌊log₂(t_fn p)⌋` or `Nat.find`!
    have hex_m : ∃ k : ℕ, t_fn p ≤ (2 : ℝ) ^ (k + 1) := by
      refine ⟨N, ht_le_N.trans ?_⟩
      have hnat : N ≤ 2 ^ (N + 1) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ N))
      exact_mod_cast hnat
    let m := Nat.find hex_m
    have hm_le : t_fn p ≤ (2 : ℝ) ^ (m + 1) := Nat.find_spec hex_m
    have hm_gt : (2 : ℝ) ^ m < t_fn p := by
      rcases hm_eq : m with _ | m'
      · simpa using ht_gt1
      · have hlt_m : m' < Nat.find hex_m := by
          change m' < m
          omega
        have hnot := Nat.find_min hex_m hlt_m
        push Not at hnot
        exact hnot
    have hm_lt : m < M_top := by
      have hm_le_N : m ≤ N := Nat.find_min' hex_m (ht_le_N.trans (by
        have hnat : N ≤ 2 ^ (N + 1) :=
          Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ N))
        exact_mod_cast hnat))
      dsimp [M_top]; omega
    exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm_lt,
      Finset.mem_filter.mpr ⟨hp, hm_gt, hm_le⟩⟩
  have hblock_le (m : ℕ) :
      (∑ p ∈ block m, g_term p) ≤ (8 * A_prime / δ ^ 2) * (1 / (2 : ℝ)) ^ m := by
    have hR_pos : 0 < (2 : ℝ) ^ (m + 1) := by positivity
    have hPm := hF ((2 : ℝ) ^ (m + 1)) hR_pos (block m) fun p hp =>
      ⟨(mem_primeIdealBox.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1,
        (Finset.mem_filter.mp hp).2.2⟩
    have hpt (p : FinPlace K × ℕ) (hp : p ∈ block m) :
        g_term p ≤ (4 / (δ ^ 2 * ((2 : ℝ) ^ m) ^ 2)) * (F.primePowerMass p.1 p.2 * t_fn p) := by
      obtain ⟨_, hm_gt, _⟩ := Finset.mem_filter.mp hp
      have hp_pos : (0 : ℝ) < ((p.1.asIdeal.absNorm : ℝ) ^ p.2) := by
        have : 0 < p.1.asIdeal.absNorm :=
          lt_trans Nat.zero_lt_one (HeightOneSpectrum.one_lt_absNorm p.1)
        positivity
      have hexp_eq : (((p.1.asIdeal.absNorm : ℝ) ^ p.2) ^ δ) = Real.exp (δ * t_fn p) := by
        dsimp [t_fn]
        rw [Real.rpow_def_of_pos hp_pos, mul_comm]
      have hu_nn : 0 ≤ δ * (2 : ℝ) ^ m := by positivity
      have hexp_quad : (δ * (2 : ℝ) ^ m) ^ 2 / 2 ≤ Real.exp (δ * t_fn p) := by
        have h1 := Real.pow_div_factorial_le_exp (δ * (2 : ℝ) ^ m) hu_nn 2
        have h2 : Real.exp (δ * (2 : ℝ) ^ m) ≤ Real.exp (δ * t_fn p) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm_gt.le hδ.le)
        simpa [Nat.factorial] using h1.trans h2
      have hquad_pos : 0 < (δ * (2 : ℝ) ^ m) ^ 2 / 2 := by positivity
      have hinv_le : (((p.1.asIdeal.absNorm : ℝ) ^ p.2) ^ δ)⁻¹ ≤
          2 / (δ ^ 2 * ((2 : ℝ) ^ m) ^ 2) := by
        rw [hexp_eq]
        have hi := inv_anti₀ hquad_pos hexp_quad
        convert hi using 1
        field_simp
      have ht_ratio : 1 ≤ t_fn p / (2 : ℝ) ^ m := (one_le_div (by positivity)).mpr hm_gt.le
      calc
        g_term p = F.primePowerMass p.1 p.2 * (((p.1.asIdeal.absNorm : ℝ) ^ p.2) ^ δ)⁻¹ :=
          div_eq_mul_inv _ _
        _ ≤ F.primePowerMass p.1 p.2 * (2 / (δ ^ 2 * ((2 : ℝ) ^ m) ^ 2)) :=
          mul_le_mul_of_nonneg_left hinv_le (primePowerMass_nonneg F p.1 p.2)
        _ ≤ F.primePowerMass p.1 p.2 * (2 / (δ ^ 2 * ((2 : ℝ) ^ m) ^ 2)) *
              (2 * (t_fn p / (2 : ℝ) ^ m)) := by
            refine le_mul_of_one_le_right
              (mul_nonneg (primePowerMass_nonneg F p.1 p.2) (by positivity)) (by linarith)
        _ ≤ (4 / (δ ^ 2 * ((2 : ℝ) ^ m) ^ 2)) * (F.primePowerMass p.1 p.2 * t_fn p) := by
            have h2m_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two
            have hdiv_le1 : t_fn p / (2 : ℝ) ^ m ≤ t_fn p :=
              div_le_self (by linarith [hm_gt, show (0 : ℝ) < 2 ^ m by positivity]) h2m_ge1
            have hcoeff : 0 ≤ F.primePowerMass p.1 p.2 * (4 / (δ ^ 2 * ((2 : ℝ) ^ m) ^ 2)) :=
              mul_nonneg (primePowerMass_nonneg F p.1 p.2) (by positivity)
            calc
              F.primePowerMass p.1 p.2 * (2 / (δ ^ 2 * ((2 : ℝ) ^ m) ^ 2)) *
                  (2 * (t_fn p / (2 : ℝ) ^ m))
                = (F.primePowerMass p.1 p.2 * (4 / (δ ^ 2 * ((2 : ℝ) ^ m) ^ 2))) *
                    (t_fn p / (2 : ℝ) ^ m) := by ring
              _ ≤ (F.primePowerMass p.1 p.2 * (4 / (δ ^ 2 * ((2 : ℝ) ^ m) ^ 2))) * t_fn p :=
                  mul_le_mul_of_nonneg_left hdiv_le1 hcoeff
              _ = (4 / (δ ^ 2 * ((2 : ℝ) ^ m) ^ 2)) * (F.primePowerMass p.1 p.2 * t_fn p) := by
                  ring
    calc
      (∑ p ∈ block m, g_term p)
        ≤ (4 / (δ ^ 2 * ((2 : ℝ) ^ m) ^ 2)) * ∑ p ∈ block m, F.primePowerMass p.1 p.2 * t_fn p := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum hpt
      _ ≤ (4 / (δ ^ 2 * ((2 : ℝ) ^ m) ^ 2)) * (A_prime * (2 : ℝ) ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left hPm (by positivity)
      _ = (8 * A_prime / δ ^ 2) * (1 / (2 : ℝ)) ^ m := by
          rw [pow_succ, one_div_pow]
          field_simp
          ring
  have hShi_le :
      (∑ p ∈ S_hi, g_term p) ≤ (8 * A_prime / δ ^ 2) * (∑' m : ℕ, (1 / (2 : ℝ)) ^ m) := by
    calc
      (∑ p ∈ S_hi, g_term p)
        ≤ ∑ p ∈ (Finset.range M_top).biUnion block, g_term p :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun p _ _ => hg_nn p)
      _ = ∑ m ∈ Finset.range M_top, ∑ p ∈ block m, g_term p := by
          refine Finset.sum_biUnion fun m₁ _ m₂ _ hne => Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
          obtain ⟨_, h1a, h1b⟩ := Finset.mem_filter.mp hp1
          obtain ⟨_, h2a, h2b⟩ := Finset.mem_filter.mp hp2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (2 : ℝ) ^ (m₁ + 1) ≤ (2 : ℝ) ^ m₂ := pow_le_pow_right₀ one_le_two hlt
            linarith
          · have : (2 : ℝ) ^ (m₂ + 1) ≤ (2 : ℝ) ^ m₁ := pow_le_pow_right₀ one_le_two hgt
            linarith
      _ ≤ ∑ m ∈ Finset.range M_top, (8 * A_prime / δ ^ 2) * (1 / (2 : ℝ)) ^ m :=
          Finset.sum_le_sum fun m _ => hblock_le m
      _ = (8 * A_prime / δ ^ 2) * ∑ m ∈ Finset.range M_top, (1 / (2 : ℝ)) ^ m := by
          rw [← Finset.mul_sum]
      _ ≤ (8 * A_prime / δ ^ 2) * (∑' m : ℕ, (1 / (2 : ℝ)) ^ m) :=
          mul_le_mul_of_nonneg_left
            (hgeom.sum_le_tsum (Finset.range M_top) fun m _ => by positivity)
            (by positivity)
  rw [hsplit]
  dsimp [C_pp]
  linarith

/-- Summability of `(idealNorm I : ℝ) ^ (-(1 + δ))` over `IdealFactor K` for `δ > 0`. -/
lemma summable_idealNorm_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ Z_K : ℝ, 1 ≤ Z_K ∧
      Summable (fun I : IdealFactor K => 1 / (idealNorm I : ℝ) ^ (1 + δ)) ∧
      (∑' I : IdealFactor K, 1 / (idealNorm I : ℝ) ^ (1 + δ)) ≤ Z_K := by
  let g (v : FinPlace K) : ℝ := 2 * (v.asIdeal.absNorm : ℝ) ^ (-(1 + δ))
  have hg_sum : Summable g :=
    (FinPlace.summable_absNorm K (by linarith : (1 : ℝ) < 1 + δ)).mul_left 2
  let Z_K : ℝ := Real.exp (∑' v : FinPlace K, g v)
  have hZ_ge1 : 1 ≤ Z_K :=
    Real.one_le_exp (tsum_nonneg fun v => by dsimp [g]; positivity)
  have hfin_le (S : Finset (IdealFactor K)) :
      (∑ I ∈ S, 1 / (idealNorm I : ℝ) ^ (1 + δ)) ≤ Z_K := by
    let N : ℕ := S.sup idealNorm
    have hsub : S ⊆ idealsUpTo K N := fun I hI =>
      mem_idealsUpTo.mpr (Finset.le_sup hI)
    let u_loc (v : FinPlace K) (k : ℕ) : ℝ :=
      1 / (((v.asIdeal.absNorm : ℝ) ^ k) ^ (1 + δ))
    have hu0 (v : FinPlace K) : u_loc v 0 = 1 := by simp [u_loc]
    have hunn (v : FinPlace K) (k : ℕ) : 0 ≤ u_loc v k := by dsimp [u_loc]; positivity
    have hu_prod (I : IdealFactor K) :
        1 / (idealNorm I : ℝ) ^ (1 + δ) = I.prod u_loc := by
      unfold idealNorm Finsupp.prod u_loc
      dsimp only
      rw [Nat.cast_prod, ← Real.finsetProd_rpow _ _ (fun _ _ => by positivity),
        one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [one_div, Nat.cast_pow]
    calc
      (∑ I ∈ S, 1 / (idealNorm I : ℝ) ^ (1 + δ))
        ≤ ∑ I ∈ idealsUpTo K N, 1 / (idealNorm I : ℝ) ^ (1 + δ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∑ I ∈ idealsUpTo K N, I.prod u_loc :=
          Finset.sum_congr rfl fun I _ => hu_prod I
      _ ≤ Real.exp (∑ p ∈ primeIdealBox K N, u_loc p.1 p.2) :=
          finite_ideal_euler hu0 hunn N
      _ ≤ Z_K := by
          dsimp [Z_K]
          rw [Real.exp_le_exp]
          have hbox_sub : primeIdealBox K N ⊆ (placesUpTo K N) ×ˢ (Finset.Icc 1 N) :=
            Finset.filter_subset _ _
          calc
            (∑ p ∈ primeIdealBox K N, u_loc p.1 p.2)
              ≤ ∑ p ∈ (placesUpTo K N) ×ˢ (Finset.Icc 1 N), u_loc p.1 p.2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hbox_sub fun p _ _ => hunn p.1 p.2
            _ = ∑ v ∈ placesUpTo K N, ∑ k ∈ Finset.Icc 1 N, u_loc v k := by
                rw [Finset.sum_product]
            _ ≤ ∑ v ∈ placesUpTo K N, g v := by
                refine Finset.sum_le_sum fun v _ => ?_
                let r : ℝ := (v.asIdeal.absNorm : ℝ) ^ (-(1 + δ))
                have hge2 : (2 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
                  exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
                have hr_pos : 0 ≤ r := by dsimp [r]; positivity
                have hr_half : r ≤ 1 / 2 := by
                  dsimp [r]
                  have h1 := Real.rpow_le_rpow_of_nonpos zero_lt_two hge2
                    (by linarith : -(1 + δ) ≤ 0)
                  have h2 := Real.rpow_le_rpow_of_exponent_le one_le_two
                    (by linarith : -(1 + δ) ≤ -1)
                  exact h1.trans (h2.trans (by norm_num))
                have hterm_eq (k : ℕ) : u_loc v k = r ^ k := by
                  dsimp [u_loc, r]
                  have hv_pos : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := by linarith
                  rw [one_div, ← Real.rpow_neg (by positivity),
                    ← Real.rpow_natCast, ← Real.rpow_mul hv_pos.le,
                    ← Real.rpow_natCast, ← Real.rpow_mul hv_pos.le]
                  congr 1; ring
                have hr_sum : Summable (fun k : ℕ => r ^ (k + 1)) := by
                  simp_rw [pow_succ']
                  exact (summable_geometric_of_lt_one hr_pos (by linarith)).mul_left r
                have hshift : ∀ M : ℕ,
                    (∑ k ∈ Finset.Icc 1 M, u_loc v k) = ∑ j ∈ Finset.range M, r ^ (j + 1) := by
                  intro M
                  induction M with
                  | zero => simp
                  | succ m ihm =>
                    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m),
                      Finset.sum_range_succ, ihm, hterm_eq (m + 1)]
                have hshift := hshift N
                rw [hshift]
                calc
                  (∑ j ∈ Finset.range N, r ^ (j + 1))
                    ≤ ∑' j : ℕ, r ^ (j + 1) :=
                      hr_sum.sum_le_tsum (Finset.range N) fun j _ => pow_nonneg hr_pos _
                  _ = r * (1 - r)⁻¹ := by
                      simp_rw [pow_succ']
                      rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos (by linarith)]
                  _ ≤ 2 * r := by
                      have h1r : 1 / 2 ≤ 1 - r := by linarith
                      have hinv : (1 - r)⁻¹ ≤ 2 := by
                        rw [inv_le_iff_one_le_mul₀ (by linarith)]
                        linarith
                      nlinarith
                  _ = g v := rfl
            _ ≤ ∑' v : FinPlace K, g v :=
                hg_sum.sum_le_tsum (placesUpTo K N) fun v _ => by dsimp [g]; positivity
  have hsum : Summable (fun I : IdealFactor K => 1 / (idealNorm I : ℝ) ^ (1 + δ)) :=
    summable_of_sum_le (fun _ => by positivity) hfin_le
  exact ⟨Z_K, hZ_ge1, hsum, hsum.tsum_le_of_sum_le hfin_le⟩

/-- Family-uniform `L²` and `L¹` summability of `aCoeff F` and `bCoeff F` against
`(idealNorm I : ℝ) ^ (-(1 + δ))` under `F.PrimePowerBound A_prime`. -/
theorem summable_family_coeffs {A_prime δ : ℝ} (hA : 1 ≤ A_prime) (hδ : 0 < δ) :
    ∃ C_sum : ℝ, 1 ≤ C_sum ∧
      ∀ (F : Family K d), F.PrimePowerBound A_prime →
        (Summable (fun I : IdealFactor K => ‖aCoeff F I‖ ^ 2 / (idealNorm I : ℝ) ^ (1 + δ)) ∧
          (∑' I : IdealFactor K, ‖aCoeff F I‖ ^ 2 / (idealNorm I : ℝ) ^ (1 + δ)) ≤ C_sum) ∧
        (Summable (fun I : IdealFactor K => ‖bCoeff F I‖ ^ 2 / (idealNorm I : ℝ) ^ (1 + δ)) ∧
          (∑' I : IdealFactor K, ‖bCoeff F I‖ ^ 2 / (idealNorm I : ℝ) ^ (1 + δ)) ≤ C_sum) ∧
        (Summable (fun I : IdealFactor K => ‖aCoeff F I‖ / (idealNorm I : ℝ) ^ (1 + δ)) ∧
          (∑' I : IdealFactor K, ‖aCoeff F I‖ / (idealNorm I : ℝ) ^ (1 + δ)) ≤ C_sum) ∧
        (Summable (fun I : IdealFactor K => ‖bCoeff F I‖ / (idealNorm I : ℝ) ^ (1 + δ)) ∧
          (∑' I : IdealFactor K, ‖bCoeff F I‖ / (idealNorm I : ℝ) ^ (1 + δ)) ≤ C_sum) := by
  obtain ⟨C_pp, hC_pp_nn, hpp⟩ := primePower_damped_sum_le (K := K) (d := d) hA hδ
  obtain ⟨Z_K, hZ_ge1, hZ_sum, hZ_le⟩ := summable_idealNorm_rpow (K := K) hδ
  let C_sq : ℝ := Real.exp C_pp
  let C_sum : ℝ := C_sq + Z_K
  have hC_ge1 : 1 ≤ C_sum := by
    dsimp [C_sum, C_sq]
    have : 1 ≤ Real.exp C_pp := Real.one_le_exp hC_pp_nn
    linarith
  refine ⟨C_sum, hC_ge1, fun F hF => ?_⟩
  -- Prove finite-set `L^2` bounds for both `aCoeff F` and `bCoeff F` via `finite_ideal_euler`
  have hfin_a (S : Finset (IdealFactor K)) :
      (∑ I ∈ S, ‖aCoeff F I‖ ^ 2 / (idealNorm I : ℝ) ^ (1 + δ)) ≤ C_sq := by
    let N : ℕ := S.sup idealNorm
    have hsub : S ⊆ idealsUpTo K N := fun I hI => mem_idealsUpTo.mpr (Finset.le_sup hI)
    let u_loc (v : FinPlace K) (k : ℕ) : ℝ :=
      ‖aLoc F v k‖ ^ 2 / (((v.asIdeal.absNorm : ℝ) ^ k) ^ (1 + δ))
    have hu0 (v : FinPlace K) : u_loc v 0 = 1 := by simp [u_loc]
    have hunn (v : FinPlace K) (k : ℕ) : 0 ≤ u_loc v k := by dsimp [u_loc]; positivity
    have hu_eq (I : IdealFactor K) :
        ‖aCoeff F I‖ ^ 2 / (idealNorm I : ℝ) ^ (1 + δ) = I.prod u_loc := by
      unfold aCoeff idealNorm Finsupp.prod u_loc
      dsimp only
      rw [norm_prod, ← Finset.prod_pow, Nat.cast_prod,
        ← Real.finsetProd_rpow _ _ (fun _ _ => by positivity), ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun v _ => by rw [Nat.cast_pow]
    have hloc_le (p : FinPlace K × ℕ) (hp : p ∈ primeIdealBox K N) :
        u_loc p.1 p.2 ≤
          F.primePowerMass p.1 p.2 / (((p.1.asIdeal.absNorm : ℝ) ^ p.2) ^ δ) := by
      obtain ⟨hk1, _⟩ := mem_primeIdealBox.mp hp
      have hk0 : p.2 ≠ 0 := by omega
      dsimp [u_loc, aLoc, Family.primePowerMass]
      rw [ite_eq_right hk0]
      by_cases hv : p.1 ∈ F.badPlaces
      · simp [hv]
      · simp only [ite_eq_right hv]
        have hpos : (0 : ℝ) < ((p.1.asIdeal.absNorm : ℝ) ^ p.2) := by
          have : 0 < p.1.asIdeal.absNorm :=
            lt_trans Nat.zero_lt_one (HeightOneSpectrum.one_lt_absNorm p.1)
          positivity
        rw [Real.rpow_add hpos, Real.rpow_one, ← div_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) hpos.le
    calc
      (∑ I ∈ S, ‖aCoeff F I‖ ^ 2 / (idealNorm I : ℝ) ^ (1 + δ))
        ≤ ∑ I ∈ idealsUpTo K N, ‖aCoeff F I‖ ^ 2 / (idealNorm I : ℝ) ^ (1 + δ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∑ I ∈ idealsUpTo K N, I.prod u_loc :=
          Finset.sum_congr rfl fun I _ => hu_eq I
      _ ≤ Real.exp (∑ p ∈ primeIdealBox K N, u_loc p.1 p.2) :=
          finite_ideal_euler hu0 hunn N
      _ ≤ C_sq := by
          dsimp [C_sq]
          rw [Real.exp_le_exp]
          exact (Finset.sum_le_sum hloc_le).trans (hpp F hF N)
  have hfin_b (S : Finset (IdealFactor K)) :
      (∑ I ∈ S, ‖bCoeff F I‖ ^ 2 / (idealNorm I : ℝ) ^ (1 + δ)) ≤ C_sq := by
    let N : ℕ := S.sup idealNorm
    have hsub : S ⊆ idealsUpTo K N := fun I hI => mem_idealsUpTo.mpr (Finset.le_sup hI)
    let u_loc (v : FinPlace K) (k : ℕ) : ℝ :=
      ‖bLoc F v k‖ ^ 2 / (((v.asIdeal.absNorm : ℝ) ^ k) ^ (1 + δ))
    have hu0 (v : FinPlace K) : u_loc v 0 = 1 := by simp [u_loc]
    have hunn (v : FinPlace K) (k : ℕ) : 0 ≤ u_loc v k := by dsimp [u_loc]; positivity
    have hu_eq (I : IdealFactor K) :
        ‖bCoeff F I‖ ^ 2 / (idealNorm I : ℝ) ^ (1 + δ) = I.prod u_loc := by
      unfold bCoeff idealNorm Finsupp.prod u_loc
      dsimp only
      rw [norm_prod, ← Finset.prod_pow, Nat.cast_prod,
        ← Real.finsetProd_rpow _ _ (fun _ _ => by positivity), ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun v _ => by rw [Nat.cast_pow]
    have hloc_le (p : FinPlace K × ℕ) (hp : p ∈ primeIdealBox K N) :
        u_loc p.1 p.2 ≤
          F.primePowerMass p.1 p.2 / (((p.1.asIdeal.absNorm : ℝ) ^ p.2) ^ δ) := by
      obtain ⟨hk1, _⟩ := mem_primeIdealBox.mp hp
      have hk0 : p.2 ≠ 0 := by omega
      dsimp [u_loc, bLoc, Family.primePowerMass]
      rw [ite_eq_right hk0]
      by_cases hv : p.1 ∈ F.badPlaces
      · simp [hv]
      · simp only [ite_eq_right hv]
        have hpos : (0 : ℝ) < ((p.1.asIdeal.absNorm : ℝ) ^ p.2) := by
          have : 0 < p.1.asIdeal.absNorm :=
            lt_trans Nat.zero_lt_one (HeightOneSpectrum.one_lt_absNorm p.1)
          positivity
        rw [Real.rpow_add hpos, Real.rpow_one, ← div_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) hpos.le
    calc
      (∑ I ∈ S, ‖bCoeff F I‖ ^ 2 / (idealNorm I : ℝ) ^ (1 + δ))
        ≤ ∑ I ∈ idealsUpTo K N, ‖bCoeff F I‖ ^ 2 / (idealNorm I : ℝ) ^ (1 + δ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∑ I ∈ idealsUpTo K N, I.prod u_loc :=
          Finset.sum_congr rfl fun I _ => hu_eq I
      _ ≤ Real.exp (∑ p ∈ primeIdealBox K N, u_loc p.1 p.2) :=
          finite_ideal_euler hu0 hunn N
      _ ≤ C_sq := by
          dsimp [C_sq]
          rw [Real.exp_le_exp]
          exact (Finset.sum_le_sum hloc_le).trans (hpp F hF N)
  have hsa2 : Summable (fun I : IdealFactor K => ‖aCoeff F I‖ ^ 2 / (idealNorm I : ℝ) ^ (1 + δ)) :=
    summable_of_sum_le (fun _ => by positivity) hfin_a
  have hsb2 : Summable (fun I : IdealFactor K => ‖bCoeff F I‖ ^ 2 / (idealNorm I : ℝ) ^ (1 + δ)) :=
    summable_of_sum_le (fun _ => by positivity) hfin_b
  have ha2_le : (∑' I : IdealFactor K, ‖aCoeff F I‖ ^ 2 / (idealNorm I : ℝ) ^ (1 + δ)) ≤ C_sum :=
    (hsa2.tsum_le_of_sum_le hfin_a).trans (by dsimp [C_sum]; linarith)
  have hb2_le : (∑' I : IdealFactor K, ‖bCoeff F I‖ ^ 2 / (idealNorm I : ℝ) ^ (1 + δ)) ≤ C_sum :=
    (hsb2.tsum_le_of_sum_le hfin_b).trans (by dsimp [C_sum]; linarith)
  have hamgm_a (I : IdealFactor K) :
      ‖aCoeff F I‖ / (idealNorm I : ℝ) ^ (1 + δ) ≤
        ‖aCoeff F I‖ ^ 2 / (idealNorm I : ℝ) ^ (1 + δ) + 1 / (idealNorm I : ℝ) ^ (1 + δ) := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [sq_nonneg (‖aCoeff F I‖ - 1)]
  have hamgm_b (I : IdealFactor K) :
      ‖bCoeff F I‖ / (idealNorm I : ℝ) ^ (1 + δ) ≤
        ‖bCoeff F I‖ ^ 2 / (idealNorm I : ℝ) ^ (1 + δ) + 1 / (idealNorm I : ℝ) ^ (1 + δ) := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [sq_nonneg (‖bCoeff F I‖ - 1)]
  have hsa1 : Summable (fun I : IdealFactor K => ‖aCoeff F I‖ / (idealNorm I : ℝ) ^ (1 + δ)) :=
    (hsa2.add hZ_sum).of_nonneg_of_le (fun _ => by positivity) hamgm_a
  have hsb1 : Summable (fun I : IdealFactor K => ‖bCoeff F I‖ / (idealNorm I : ℝ) ^ (1 + δ)) :=
    (hsb2.add hZ_sum).of_nonneg_of_le (fun _ => by positivity) hamgm_b
  have ha1_le : (∑' I : IdealFactor K, ‖aCoeff F I‖ / (idealNorm I : ℝ) ^ (1 + δ)) ≤ C_sum := by
    calc
      (∑' I : IdealFactor K, ‖aCoeff F I‖ / (idealNorm I : ℝ) ^ (1 + δ))
        ≤ ∑' I : IdealFactor K,
            (‖aCoeff F I‖ ^ 2 / (idealNorm I : ℝ) ^ (1 + δ) +
              1 / (idealNorm I : ℝ) ^ (1 + δ)) :=
          Summable.tsum_le_tsum hamgm_a hsa1 (hsa2.add hZ_sum)
      _ = (∑' I : IdealFactor K, ‖aCoeff F I‖ ^ 2 / (idealNorm I : ℝ) ^ (1 + δ)) +
            (∑' I : IdealFactor K, 1 / (idealNorm I : ℝ) ^ (1 + δ)) :=
          hsa2.tsum_add hZ_sum
      _ ≤ C_sq + Z_K := add_le_add (hsa2.tsum_le_of_sum_le hfin_a) hZ_le
  have hb1_le : (∑' I : IdealFactor K, ‖bCoeff F I‖ / (idealNorm I : ℝ) ^ (1 + δ)) ≤ C_sum := by
    calc
      (∑' I : IdealFactor K, ‖bCoeff F I‖ / (idealNorm I : ℝ) ^ (1 + δ))
        ≤ ∑' I : IdealFactor K,
            (‖bCoeff F I‖ ^ 2 / (idealNorm I : ℝ) ^ (1 + δ) +
              1 / (idealNorm I : ℝ) ^ (1 + δ)) :=
          Summable.tsum_le_tsum hamgm_b hsb1 (hsb2.add hZ_sum)
      _ = (∑' I : IdealFactor K, ‖bCoeff F I‖ ^ 2 / (idealNorm I : ℝ) ^ (1 + δ)) +
            (∑' I : IdealFactor K, 1 / (idealNorm I : ℝ) ^ (1 + δ)) :=
          hsb2.tsum_add hZ_sum
      _ ≤ C_sq + Z_K := add_le_add (hsb2.tsum_le_of_sum_le hfin_b) hZ_le
  exact ⟨⟨hsa2, ha2_le⟩, ⟨hsb2, hb2_le⟩, ⟨hsa1, ha1_le⟩, ⟨hsb1, hb1_le⟩⟩

/-! ### Bad-place-stripped `F.L_bad` and `LSeriesHasSum` on `Re(s) > 1` -/

/-- Bad-place-stripped entire `L`-function `F.L χ s * ∏_{v ∈ F.badPlaces} F.eulerDen χ v s`. -/
noncomputable def Family.L_bad (F : Family K d) (χ : CFT.Hecke K) (s : ℂ) : ℂ :=
  F.L χ s * ∏ v ∈ F.badPlaces, F.eulerDen χ v s

private lemma completeSym_mul_const {e : ℕ} (β : Fin e → ℂ) (c : ℂ) (m : ℕ) :
    completeSym (fun i => β i * c) m = completeSym β m * c ^ m := by
  induction e generalizing m with
  | zero =>
    rcases m with _ | m
    · simp [completeSym]
    · simp [completeSym]
  | succ e ihe =>
    simp only [completeSym, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hc : c ^ m = c ^ j * c ^ (m - j) := by
      rw [← pow_add, Nat.add_sub_of_le hjm]
    have hcomp : ((fun i : Fin (e + 1) => β i * c) ∘ Fin.succ) =
        fun i : Fin e => (β ∘ Fin.succ) i * c := rfl
    rw [hcomp, ihe (β ∘ Fin.succ) (m - j), mul_pow, hc]
    ring

/-- Finite-set Euler product expansion over `P : Finset (FinPlace K)` into `tsum` over
`IdealFactor K` supported in `P`. -/
private lemma hasSum_supported_euler {F : Family K d}
    {A_cond A_bad δ_arch A_prime : ℝ}
    (hf : F.UniformAdmissible A_cond A_bad δ_arch A_prime)
    {χ : CFT.Hecke K} (hχ : χ ∈ F.twists) {s : ℂ} (hs : 1 < s.re)
    (P : Finset (FinPlace K)) :
    (∑' I : {I : IdealFactor K // (I.support : Set (FinPlace K)) ⊆ (↑P : Set (FinPlace K))},
      aCoeff F I.val * heckeIdeal χ I.val * (idealNorm I.val : ℂ) ^ (-s)) =
      ∏ v ∈ P, if v ∈ F.badPlaces then 1 else (F.eulerDen χ v s)⁻¹ := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    let z0 : {I : IdealFactor K //
        (I.support : Set (FinPlace K)) ⊆ (↑(∅ : Finset (FinPlace K)) : Set (FinPlace K))} :=
      ⟨0, by simp⟩
    have hzero : ∀ I : {I : IdealFactor K //
        (I.support : Set (FinPlace K)) ⊆ (↑(∅ : Finset (FinPlace K)) : Set (FinPlace K))},
        I = z0 := by
      rintro ⟨I, hI⟩
      apply Subtype.ext
      ext v
      by_contra hv
      have hm : v ∈ (I.support : Set (FinPlace K)) :=
        Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hv)
      exact Set.notMem_empty v (by simpa using hI hm)
    rw [tsum_eq_single z0 (fun I hne => False.elim (hne (hzero I)))]
    simp [z0]
  | @insert v₀ P hv₀ ih =>
    rw [Finset.prod_insert hv₀, ← ih]
    let term (I : IdealFactor K) : ℂ :=
      aCoeff F I * heckeIdeal χ I * (idealNorm I : ℂ) ^ (-s)
    let loc (k : ℕ) : ℂ :=
      aLoc F v₀ k * (χ.euler v₀ : ℂ) ^ k * ((v₀.asIdeal.absNorm : ℂ) ^ (-s)) ^ k
    have hloc_hasSum : HasSum loc (if v₀ ∈ F.badPlaces then 1 else (F.eulerDen χ v₀ s)⁻¹) := by
      by_cases hbad : v₀ ∈ F.badPlaces
      · rw [ite_eq_left hbad]
        refine (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun fun k => ?_
        rcases k with _ | k
        · simp [loc, aLoc]
        · simp [loc, aLoc, hbad]
      · rw [ite_eq_right hbad]
        let α_tw : Fin d → ℂ := fun i => F.satake v₀ i * (χ.euler v₀ : ℂ)
        let z : ℂ := (v₀.asIdeal.absNorm : ℂ) ^ (-s)
        have hz_lt : ∀ i : Fin d, ‖α_tw i * z‖ < 1 := by
          intro i
          have h1 : α_tw i * z = localCoeff F χ v₀ i * (v₀.asIdeal.absNorm : ℂ) ^ (-s) := by
            simp [α_tw, z, localCoeff, hbad]
          rw [h1]
          have h2 : (2 : ℝ) ≤ (v₀.asIdeal.absNorm : ℝ) := by
            exact_mod_cast HeightOneSpectrum.one_lt_absNorm v₀
          refine (norm_localCoeff_term_le hf hχ v₀ i le_rfl).trans_lt ?_
          exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
        have hcs := hasSum_completeSym α_tw hz_lt
        have hden : (F.eulerDen χ v₀ s)⁻¹ = ∏ i : Fin d, (1 - α_tw i * z)⁻¹ := by
          unfold Family.eulerDen
          rw [ite_eq_right hbad, Finset.prod_inv_distrib]
        rw [hden]
        refine hcs.congr_fun fun k => ?_
        rcases k with _ | k
        · simp [loc, aLoc, completeSym_zero_right]
        · simp only [loc, aLoc, Nat.succ_ne_zero, ↓reduceIte, ite_eq_right hbad, z]
          rw [completeSym_mul_const (F.satake v₀) (χ.euler v₀ : ℂ) (k + 1)]
    have hloc_abs : Summable (fun k : ℕ => ‖loc k‖) := by
      by_cases hbad : v₀ ∈ F.badPlaces
      · refine (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).summable.of_nonneg_of_le
          (fun _ => norm_nonneg _) fun k => ?_
        rcases k with _ | k
        · simp [loc, aLoc]
        · simp [loc, aLoc, hbad]
      · let α_tw : Fin d → ℂ := fun i => F.satake v₀ i * (χ.euler v₀ : ℂ)
        let z : ℂ := (v₀.asIdeal.absNorm : ℂ) ^ (-s)
        have hz_lt : ∀ i : Fin d, ‖α_tw i * z‖ < 1 := by
          intro i
          have h1 : α_tw i * z = localCoeff F χ v₀ i * (v₀.asIdeal.absNorm : ℂ) ^ (-s) := by
            simp [α_tw, z, localCoeff, hbad]
          rw [h1]
          have h2 : (2 : ℝ) ≤ (v₀.asIdeal.absNorm : ℝ) := by
            exact_mod_cast HeightOneSpectrum.one_lt_absNorm v₀
          refine (norm_localCoeff_term_le hf hχ v₀ i le_rfl).trans_lt ?_
          exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
        refine (summable_norm_completeSym α_tw hz_lt).of_nonneg_of_le
          (fun _ => norm_nonneg _) fun k => le_of_eq (congrArg norm ?_)
        rcases k with _ | k
        · simp [loc, aLoc, completeSym_zero_right]
        · simp only [loc, aLoc, Nat.succ_ne_zero, ↓reduceIte, ite_eq_right hbad, z]
          rw [completeSym_mul_const (F.satake v₀) (χ.euler v₀ : ℂ) (k + 1)]
    obtain ⟨_, _, hfam⟩ := summable_family_coeffs (K := K) (d := d)
      (A_prime := max 1 A_prime) (δ := s.re - 1) (le_max_left _ _) (by linarith)
    have hFP_max : F.PrimePowerBound (max 1 A_prime) := fun R hR S hS =>
      (hf.primePower R hR S hS).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hR.le)
    have hterm_abs : Summable (fun I : IdealFactor K => ‖term I‖) := by
      refine (hfam F hFP_max).2.2.1.1.of_nonneg_of_le (fun _ => norm_nonneg _) fun I => ?_
      dsimp [term]
      rw [norm_mul, norm_mul, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast idealNorm_pos I),
        Complex.neg_re, show 1 + (s.re - 1) = s.re by ring,
        div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (norm_nonneg _) (norm_heckeIdeal_le_one χ I)) (by positivity)
    let SubP := {I : IdealFactor K // (I.support : Set (FinPlace K)) ⊆ (↑P : Set (FinPlace K))}
    let SubIns := {I : IdealFactor K //
      (I.support : Set (FinPlace K)) ⊆ (↑(insert v₀ P) : Set (FinPlace K))}
    have hSubP_abs : Summable (fun J : SubP => ‖term J.val‖) :=
      hterm_abs.comp_injective Subtype.val_injective
    let e_split : ℕ × SubP ≃ SubIns :=
      { toFun := fun ⟨k, J⟩ => ⟨Finsupp.single v₀ k + J.val, by
          intro w hw
          have hw' : w ∈ (Finsupp.single v₀ k + J.val).support := Finset.mem_coe.mp hw
          rcases Finset.mem_union.mp (Finsupp.support_add hw') with hw1 | hw2
          · have heq : w = v₀ := Finset.mem_singleton.mp (Finsupp.support_single_subset hw1)
            rw [heq]
            exact Finset.mem_coe.mpr (Finset.mem_insert_self v₀ P)
          · exact Finset.mem_coe.mpr
              (Finset.mem_insert_of_mem (Finset.mem_coe.mp (J.prop (Finset.mem_coe.mpr hw2))))⟩
        invFun := fun I => (I.val v₀, ⟨I.val.erase v₀, by
          intro w hw
          have hw_supp : w ∈ (I.val.erase v₀).support := Finset.mem_coe.mp hw
          have hw_ne : w ≠ v₀ := by
            intro h
            subst h
            exact (Finsupp.notMem_support_iff.mpr Finsupp.erase_same) hw_supp
          have hw_I : w ∈ I.val.support := by
            rw [Finsupp.mem_support_iff] at hw_supp ⊢
            rwa [Finsupp.erase_ne hw_ne] at hw_supp
          have hw_in : w ∈ insert v₀ P :=
            Finset.mem_coe.mp (I.prop (Finset.mem_coe.mpr hw_I))
          exact Finset.mem_coe.mpr (Finset.mem_of_mem_insert_of_ne hw_in hw_ne)⟩)
        left_inv := fun ⟨k, J⟩ => by
          have hv0_not : v₀ ∉ J.val.support :=
            fun h => hv₀ (Finset.mem_coe.mp (J.prop (Finset.mem_coe.mpr h)))
          have hJ0 : J.val v₀ = 0 := Finsupp.notMem_support_iff.mp hv0_not
          refine Prod.ext (by simp [hJ0]) (Subtype.ext ?_)
          ext w
          by_cases hw : w = v₀
          · subst hw; simp [hJ0]
          · rw [Finsupp.erase_ne hw, Finsupp.add_apply, Finsupp.single_eq_of_ne hw, zero_add]
        right_inv := fun I => Subtype.ext (Finsupp.single_add_erase v₀ I.val) }
    have hpow_cpow : ∀ m : ℕ, (((v₀.asIdeal.absNorm : ℂ) ^ m) ^ (-s)) =
        ((v₀.asIdeal.absNorm : ℂ) ^ (-s)) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        have h1 : (0 : ℝ) ≤ ((v₀.asIdeal.absNorm : ℝ) ^ m) := by positivity
        have h2 : (0 : ℝ) ≤ (v₀.asIdeal.absNorm : ℝ) := by positivity
        rw [pow_succ,
          show ((v₀.asIdeal.absNorm : ℂ) ^ m * (v₀.asIdeal.absNorm : ℂ)) =
            (((v₀.asIdeal.absNorm : ℝ) ^ m : ℝ) : ℂ) * ((v₀.asIdeal.absNorm : ℝ) : ℂ) by
              push_cast; rfl,
          Complex.mul_cpow_ofReal_nonneg h1 h2,
          show (((v₀.asIdeal.absNorm : ℝ) ^ m : ℝ) : ℂ) = (v₀.asIdeal.absNorm : ℂ) ^ m by
            push_cast; rfl,
          show ((v₀.asIdeal.absNorm : ℝ) : ℂ) = (v₀.asIdeal.absNorm : ℂ) by push_cast; rfl,
          ihm, pow_succ]
    have hmul_eq (p : ℕ × SubP) : term (e_split p).val = loc p.1 * term p.2.val := by
      rcases p with ⟨k, J⟩
      have hv0_not : v₀ ∉ J.val.support :=
        fun h => hv₀ (Finset.mem_coe.mp (J.prop (Finset.mem_coe.mpr h)))
      dsimp [e_split, term, loc]
      have ha_eq : aCoeff F (Finsupp.single v₀ k + J.val) = aLoc F v₀ k * aCoeff F J.val :=
        prod_single_add_of_notMem (aLoc_zero F) hv0_not k
      have hχ_eq : heckeIdeal χ (Finsupp.single v₀ k + J.val) =
          (χ.euler v₀ : ℂ) ^ k * heckeIdeal χ J.val := by
        rw [heckeIdeal_add]
        congr 1
        unfold heckeIdeal
        exact Finsupp.prod_single_index (pow_zero _)
      have hn_eq : ((idealNorm (Finsupp.single v₀ k + J.val) : ℂ) ^ (-s)) =
          ((v₀.asIdeal.absNorm : ℂ) ^ (-s)) ^ k * (idealNorm J.val : ℂ) ^ (-s) := by
        rw [idealNorm_add, idealNorm_single, Nat.cast_mul, Nat.cast_pow]
        have h1 : (0 : ℝ) ≤ ((v₀.asIdeal.absNorm : ℝ) ^ k) := by positivity
        have h2 : (0 : ℝ) ≤ (idealNorm J.val : ℝ) := by positivity
        rw [show ((v₀.asIdeal.absNorm : ℂ) ^ k) = (((v₀.asIdeal.absNorm : ℝ) ^ k : ℝ) : ℂ) by
              push_cast; rfl,
          show (idealNorm J.val : ℂ) = ((idealNorm J.val : ℝ) : ℂ) by push_cast; rfl,
          Complex.mul_cpow_ofReal_nonneg h1 h2,
          show (((v₀.asIdeal.absNorm : ℝ) ^ k : ℝ) : ℂ) = (v₀.asIdeal.absNorm : ℂ) ^ k by
            push_cast; rfl,
          show ((idealNorm J.val : ℝ) : ℂ) = (idealNorm J.val : ℂ) by push_cast; rfl,
          hpow_cpow k]
      rw [ha_eq, hχ_eq, hn_eq]
      ring
    rw [← e_split.tsum_eq (fun I : SubIns => term I.val)]
    simp_rw [hmul_eq]
    rw [← tsum_mul_tsum_of_summable_norm hloc_abs hSubP_abs, hloc_hasSum.tsum_eq]

/-- Absolute ideal-monoid series identity for `F.L_bad χ s` on `Re(s) > 1`. -/
theorem tsum_L_bad_eq {F : Family K d}
    {A_cond A_bad δ_arch A_prime : ℝ}
    (hf : F.UniformAdmissible A_cond A_bad δ_arch A_prime)
    {χ : CFT.Hecke K} (hχ : χ ∈ F.twists) {s : ℂ} (hs : 1 < s.re) :
    (∑' I : IdealFactor K, aCoeff F I * heckeIdeal χ I * (idealNorm I : ℂ) ^ (-s)) =
      F.L_bad χ s := by
  let term (I : IdealFactor K) : ℂ :=
    aCoeff F I * heckeIdeal χ I * (idealNorm I : ℂ) ^ (-s)
  obtain ⟨_, _, hfam⟩ := summable_family_coeffs (K := K) (d := d)
    (A_prime := max 1 A_prime) (δ := s.re - 1) (le_max_left _ _) (by linarith)
  have hFP_max : F.PrimePowerBound (max 1 A_prime) := fun R hR S hS =>
    (hf.primePower R hR S hS).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hR.le)
  have hterm_abs : Summable (fun I : IdealFactor K => ‖term I‖) := by
    refine (hfam F hFP_max).2.2.1.1.of_nonneg_of_le (fun _ => norm_nonneg _) fun I => ?_
    dsimp [term]
    rw [norm_mul, norm_mul, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast idealNorm_pos I),
      Complex.neg_re, show 1 + (s.re - 1) = s.re by ring,
      div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (norm_nonneg _) (norm_heckeIdeal_le_one χ I)) (by positivity)
  have hterm_sum : Summable term := hterm_abs.of_norm
  have hbad_prod : HasProd (fun v : FinPlace K => if v ∈ F.badPlaces then F.eulerDen χ v s else 1)
      (∏ v ∈ F.badPlaces, F.eulerDen χ v s) := by
    have heq : (∏ v ∈ F.badPlaces, F.eulerDen χ v s) =
        ∏ v ∈ F.badPlaces, if v ∈ F.badPlaces then F.eulerDen χ v s else 1 :=
      Finset.prod_congr rfl fun v hv => (ite_eq_left hv).symm
    rw [heq]
    exact hasProd_prod_of_ne_finset_one fun v hv => ite_eq_right hv
  have hL_bad_prod :
      HasProd (fun v : FinPlace K => if v ∈ F.badPlaces then 1 else (F.eulerDen χ v s)⁻¹)
        (F.L_bad χ s) := by
    unfold Family.L_bad
    convert (hf.euler χ hχ s hs).mul hbad_prod using 1
    funext v
    by_cases hv : v ∈ F.badPlaces
    · have hne := eulerDen_ne_zero_of_half_lt (s := s) hf hχ v (by linarith)
      simp [hv, inv_mul_cancel₀ hne]
    · simp [hv]
  have hP_tendsto1 :
      Filter.Tendsto (fun P : Finset (FinPlace K) =>
        ∏ v ∈ P, if v ∈ F.badPlaces then 1 else (F.eulerDen χ v s)⁻¹)
        Filter.atTop (𝓝 (F.L_bad χ s)) := by
    simpa [HasProd, SummationFilter.unconditional_filter] using hL_bad_prod
  have hP_tendsto2 :
      Filter.Tendsto (fun P : Finset (FinPlace K) =>
        ∑' I : {I : IdealFactor K // (I.support : Set (FinPlace K)) ⊆ (↑P : Set (FinPlace K))},
          term I.val)
        Filter.atTop (𝓝 (∑' I : IdealFactor K, term I)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.mp hterm_abs.hasSum (ε / 2) (half_pos hε)
    let P₀ : Finset (FinPlace K) := S₀.biUnion Finsupp.support
    refine ⟨P₀, fun P hP => ?_⟩
    rw [dist_eq_norm]
    let SubP := {I : IdealFactor K // (I.support : Set (FinPlace K)) ⊆ (↑P : Set (FinPlace K))}
    have hSub_eq :
        (∑' I : SubP, term I.val) =
          ∑' I : IdealFactor K,
            if (I.support : Set (FinPlace K)) ⊆ (↑P : Set (FinPlace K)) then term I else 0 := by
      have h1 := _root_.tsum_subtype
        (s := {I : IdealFactor K | (I.support : Set (FinPlace K)) ⊆ (↑P : Set (FinPlace K))}) term
      exact h1.trans (tsum_congr fun I => by simp [Set.indicator])
    have hsub_summable : Summable (fun I : IdealFactor K =>
        if (I.support : Set (FinPlace K)) ⊆ (↑P : Set (FinPlace K)) then term I else 0) :=
      hterm_abs.of_norm_bounded fun I => by split_ifs <;> simp
    rw [hSub_eq, ← Summable.tsum_sub hsub_summable hterm_sum]
    have hS0_in_P : ∀ I ∈ S₀, (I.support : Set (FinPlace K)) ⊆ (↑P : Set (FinPlace K)) := by
      intro I hI w hw
      exact Finset.mem_coe.mpr (hP (Finset.mem_biUnion.mpr ⟨I, hI, Finset.mem_coe.mp hw⟩))
    have htail_sum : Summable (fun I : IdealFactor K =>
        if I ∈ S₀ then (0 : ℝ) else ‖term I‖) :=
      hterm_abs.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun I => by split_ifs <;> simp)
    have hpt (I : IdealFactor K) :
        ‖(if (I.support : Set (FinPlace K)) ⊆ (↑P : Set (FinPlace K)) then term I else 0) -
          term I‖ ≤ if I ∈ S₀ then 0 else ‖term I‖ := by
      by_cases hIS : I ∈ S₀
      · simp [hIS, hS0_in_P I hIS]
      · simp only [ite_eq_right hIS]
        split_ifs <;> simp
    have hfin_sum : Summable (fun I : IdealFactor K => if I ∈ S₀ then ‖term I‖ else 0) :=
      summable_of_ne_finset_zero (s := S₀) fun I hI => ite_eq_right hI
    have htsum_split :
        (∑' I : IdealFactor K, ‖term I‖) =
          (∑ I ∈ S₀, ‖term I‖) + ∑' I : IdealFactor K, if I ∈ S₀ then 0 else ‖term I‖ := by
      have heq : (fun I : IdealFactor K => ‖term I‖) =
          fun I => (if I ∈ S₀ then ‖term I‖ else 0) + (if I ∈ S₀ then 0 else ‖term I‖) := by
        funext I; by_cases h : I ∈ S₀ <;> simp [h]
      conv_lhs => rw [heq]
      rw [Summable.tsum_add hfin_sum htail_sum,
        tsum_eq_sum (s := S₀) (fun I hI => ite_eq_right hI)]
      congr 1
      exact Finset.sum_congr rfl fun I hI => ite_eq_left hI
    have hdiff_sum : Summable (fun I : IdealFactor K =>
        ‖(if (I.support : Set (FinPlace K)) ⊆ (↑P : Set (FinPlace K)) then term I else 0) -
          term I‖) :=
      htail_sum.of_nonneg_of_le (fun _ => norm_nonneg _) hpt
    have hdiff_le :
        ‖∑' I : IdealFactor K,
            ((if (I.support : Set (FinPlace K)) ⊆ (↑P : Set (FinPlace K)) then term I else 0) -
              term I)‖ ≤
          (∑' I : IdealFactor K, ‖term I‖) - ∑ I ∈ S₀, ‖term I‖ := by
      calc
        ‖∑' I : IdealFactor K,
            ((if (I.support : Set (FinPlace K)) ⊆ (↑P : Set (FinPlace K)) then term I else 0) -
              term I)‖
          ≤ ∑' I : IdealFactor K, if I ∈ S₀ then 0 else ‖term I‖ :=
            (norm_tsum_le_tsum_norm hdiff_sum).trans
              (Summable.tsum_le_tsum hpt hdiff_sum htail_sum)
        _ = (∑' I : IdealFactor K, ‖term I‖) - ∑ I ∈ S₀, ‖term I‖ := by linarith
    have hclose := hS₀ S₀ le_rfl
    rw [Real.dist_eq, abs_of_nonpos (by
      linarith [hterm_abs.sum_le_tsum S₀ fun _ _ => norm_nonneg _])] at hclose
    linarith
  have hP_eq :
      (fun P : Finset (FinPlace K) =>
        ∑' I : {I : IdealFactor K // (I.support : Set (FinPlace K)) ⊆ (↑P : Set (FinPlace K))},
          term I.val) =
      (fun P : Finset (FinPlace K) =>
        ∏ v ∈ P, if v ∈ F.badPlaces then 1 else (F.eulerDen χ v s)⁻¹) :=
    funext (hasSum_supported_euler hf hχ hs)
  rw [hP_eq] at hP_tendsto2
  exact tendsto_nhds_unique hP_tendsto2 hP_tendsto1

/-- **Dirichlet series representation `LSeriesHasSum` of `F.L_bad χ s` on `Re(s) > 1`**. -/
theorem lSeriesHasSum_L_bad {F : Family K d}
    {A_cond A_bad δ_arch A_prime : ℝ}
    (hf : F.UniformAdmissible A_cond A_bad δ_arch A_prime)
    {χ : CFT.Hecke K} (hχ : χ ∈ F.twists) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (dirichletGroup (fun I => aCoeff F I * heckeIdeal χ I)) s (F.L_bad χ s) := by
  let term (I : IdealFactor K) : ℂ :=
    aCoeff F I * heckeIdeal χ I * (idealNorm I : ℂ) ^ (-s)
  obtain ⟨_, _, hfam⟩ := summable_family_coeffs (K := K) (d := d)
    (A_prime := max 1 A_prime) (δ := s.re - 1) (le_max_left _ _) (by linarith)
  have hFP_max : F.PrimePowerBound (max 1 A_prime) := fun R hR S hS =>
    (hf.primePower R hR S hS).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hR.le)
  have hterm_abs : Summable (fun I : IdealFactor K => ‖term I‖) := by
    refine (hfam F hFP_max).2.2.1.1.of_nonneg_of_le (fun _ => norm_nonneg _) fun I => ?_
    dsimp [term]
    rw [norm_mul, norm_mul, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast idealNorm_pos I),
      Complex.neg_re, show 1 + (s.re - 1) = s.re by ring,
      div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (norm_nonneg _) (norm_heckeIdeal_le_one χ I)) (by positivity)
  have hterm_sum : Summable term := hterm_abs.of_norm
  rw [← tsum_L_bad_eq hf hχ hs]
  unfold LSeriesHasSum
  have hl_term (n : ℕ) :
      LSeries.term (dirichletGroup (fun I => aCoeff F I * heckeIdeal χ I)) s n =
        ∑ I ∈ idealsOfNorm K n, term I := by
    rcases eq_or_ne n 0 with rfl | hn0
    · have hempty0 : idealsOfNorm K 0 = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun I hI =>
          Nat.ne_of_gt (idealNorm_pos I) (mem_idealsOfNorm.mp hI)
      simp [hempty0]
    rw [LSeries.term_of_ne_zero hn0]
    simp only [dirichletGroup, ite_eq_right hn0, Finset.sum_div]
    refine Finset.sum_congr rfl fun I hI => ?_
    dsimp [term]
    rw [mem_idealsOfNorm.mp hI, Complex.cpow_neg, div_eq_mul_inv]
  rw [show LSeries.term (dirichletGroup (fun I => aCoeff F I * heckeIdeal χ I)) s =
        (fun n => ∑ I ∈ idealsOfNorm K n, term I) from funext hl_term]
  have hfiber := (Equiv.sigmaFiberEquiv idealNorm).hasSum_iff.mpr hterm_sum.hasSum
  refine hfiber.sigma fun n => ?_
  let e_fin : {I : IdealFactor K // idealNorm I = n} ≃ ↥(idealsOfNorm K n) :=
    Equiv.subtypeEquivRight fun I => mem_idealsOfNorm.symm
  rw [← Finset.sum_attach (idealsOfNorm K n)]
  exact e_fin.hasSum_iff.mpr (hasSum_fintype _)

/-- Family-uniform upper bound on `‖F.L_bad χ s‖` across `1 + ξ ≤ s.re` (`ξ > 0`),
depending only on `(K, A_prime, ξ)`. -/
theorem norm_L_bad_right_bound {A_prime ξ : ℝ} (hA : 1 ≤ A_prime) (hξ : 0 < ξ) :
    ∃ C_right : ℝ, 1 ≤ C_right ∧
      ∀ {A_cond A_bad δ_arch : ℝ} (F : Family K d),
        F.UniformAdmissible A_cond A_bad δ_arch A_prime →
        ∀ χ ∈ F.twists, ∀ s : ℂ, 1 + ξ ≤ s.re →
          ‖F.L_bad χ s‖ ≤ C_right := by
  obtain ⟨C_sum, hC_ge1, hfam⟩ := summable_family_coeffs (K := K) (d := d) hA hξ
  refine ⟨C_sum, hC_ge1, fun F hf χ hχ s hs => ?_⟩
  rw [← tsum_L_bad_eq hf hχ (by linarith : 1 < s.re)]
  have hdom := (hfam F hf.primePower).2.2.1.1
  have hpt (I : IdealFactor K) :
      ‖aCoeff F I * heckeIdeal χ I * (idealNorm I : ℂ) ^ (-s)‖ ≤
        ‖aCoeff F I‖ / (idealNorm I : ℝ) ^ (1 + ξ) := by
    rw [norm_mul, norm_mul, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast idealNorm_pos I),
      Complex.neg_re, div_eq_mul_inv,
      Real.rpow_neg (Nat.cast_nonneg _)]
    have hI1 : (1 : ℝ) ≤ (idealNorm I : ℝ) := by exact_mod_cast idealNorm_pos I
    exact mul_le_mul
      (mul_le_of_le_one_right (norm_nonneg _) (norm_heckeIdeal_le_one χ I))
      (inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hI1 hs))
      (by positivity) (norm_nonneg _)
  have habs : Summable (fun I : IdealFactor K =>
      ‖aCoeff F I * heckeIdeal χ I * (idealNorm I : ℂ) ^ (-s)‖) :=
    hdom.of_nonneg_of_le (fun _ => norm_nonneg _) hpt
  exact (norm_tsum_le_tsum_norm habs).trans
    ((Summable.tsum_le_tsum hpt habs hdom).trans (hfam F hf.primePower).2.2.1.2)

end FamilyDirichletSeries

/-! ## Section 5: Shifted local energy and family-uniform `ideal_energy_polynomial` -/

section ShiftedIdealEnergy

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}

/-- Ideal multiplicative weight `∏_{v ∈ supp I} (1 - (N v)^(-h))`. -/
noncomputable def idealWeight (h : ℝ) (I : IdealFactor K) : ℝ :=
  ∏ v ∈ I.support, HybridDensity.LogFree.localWeight h v.asIdeal.absNorm

lemma idealLocalWeight_pos {h : ℝ} (hh : 0 < h) (v : FinPlace K) :
    0 < HybridDensity.LogFree.localWeight h v.asIdeal.absNorm := by
  have hl : 0 < Real.log (v.asIdeal.absNorm : ℝ) :=
    Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)
  rw [HybridDensity.LogFree.localWeight, sub_pos, Real.exp_lt_one_iff]
  exact neg_neg_of_pos (mul_pos hh hl)

lemma idealWeight_pos {h : ℝ} (hh : 0 < h) (I : IdealFactor K) :
    0 < idealWeight h I :=
  Finset.prod_pos fun v _ => idealLocalWeight_pos hh v

lemma idealWeight_le_one {h : ℝ} (hh : 0 < h) (I : IdealFactor K) :
    idealWeight h I ≤ 1 :=
  Finset.prod_le_one₀ (fun v _ => (idealLocalWeight_pos hh v).le)
    (fun _ _ => HybridDensity.LogFree.localWeight_le_one h _)

@[simp] lemma idealWeight_zero (h : ℝ) : idealWeight h (0 : IdealFactor K) = 1 := by
  simp [idealWeight]

lemma idealWeight_eq_prod (h : ℝ) (I : IdealFactor K) :
    idealWeight h I =
      I.prod (fun v k => if k = 0 then 1
        else HybridDensity.LogFree.localWeight h v.asIdeal.absNorm) := by
  unfold idealWeight Finsupp.prod
  refine Finset.prod_congr rfl fun v hv => ?_
  dsimp only
  rw [ite_eq_right (Finsupp.mem_support_iff.mp hv)]

/-- Phase-difference estimate at a finite place `w` for exponent `r ≤ d`. -/
lemma ideal_phase_diff_bound {h v : ℝ} (hh : 0 < h) (hv : |v| ≤ h)
    (w : FinPlace K) {r : ℕ} (hd : 1 ≤ d) (hr : r ≤ d) :
    ‖HybridDensity.LogFree.phase v (w.asIdeal.absNorm ^ r) - 1‖ ≤
      3 * (d : ℝ) * HybridDensity.LogFree.localWeight h w.asIdeal.absNorm := by
  have h1 : (1 : ℝ) < (w.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm w
  have hl : 0 < Real.log (w.asIdeal.absNorm : ℝ) := Real.log_pos h1
  have hm : ‖HybridDensity.LogFree.phase v (w.asIdeal.absNorm ^ r) - 1‖ ≤
      (d : ℝ) * min 2 (h * Real.log (w.asIdeal.absNorm : ℝ)) := by
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg d)]
    refine le_min ((norm_sub_le _ _).trans ?_) ?_
    · rw [HybridDensity.LogFree.norm_phase, norm_one]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le
      (x := v * Real.log ((w.asIdeal.absNorm ^ r : ℕ) : ℝ))).trans ?_
    rw [Real.norm_eq_abs, abs_mul, Nat.cast_pow, Real.log_pow,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hl.le)]
    have hr_le : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast hr
    calc
      |v| * ((r : ℝ) * Real.log (w.asIdeal.absNorm : ℝ))
        ≤ h * ((d : ℝ) * Real.log (w.asIdeal.absNorm : ℝ)) := by gcongr
      _ = (d : ℝ) * (h * Real.log (w.asIdeal.absNorm : ℝ)) := by ring
  -- Lower bound `min 2 x ≤ 3 * (1 - exp (-x))`
  have hlow : min 2 (h * Real.log (w.asIdeal.absNorm : ℝ)) ≤
      3 * HybridDensity.LogFree.localWeight h w.asIdeal.absNorm := by
    let x := h * Real.log (w.asIdeal.absNorm : ℝ)
    have hx : 0 ≤ x := (mul_pos hh hl).le
    change min 2 x ≤ 3 * (1 - Real.exp (-x))
    rw [Real.exp_neg]
    have hex := Real.add_one_le_exp x
    have hl' : (Real.exp x)⁻¹ ≤ (x + 1)⁻¹ := inv_anti₀ (by positivity) hex
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left hl' _) (by norm_num : (0 : ℝ) ≤ 3))
    rcases le_total 2 x with h2 | h2
    · rw [min_eq_left h2]
      have hi : (x + 1)⁻¹ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      linarith
    · rw [min_eq_right h2]
      have hpos : 0 < x + 1 := by positivity
      field_simp
      nlinarith
  refine hm.trans ?_
  calc
    (d : ℝ) * min 2 (h * Real.log (w.asIdeal.absNorm : ℝ))
      ≤ (d : ℝ) * (3 * HybridDensity.LogFree.localWeight h w.asIdeal.absNorm) :=
        mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg d)
    _ = 3 * (d : ℝ) * HybridDensity.LogFree.localWeight h w.asIdeal.absNorm := by ring

/-- Shifted inverse-times-direct ideal coefficients `(modulate b_F v ★ a_F)`. -/
noncomputable def shiftedIdeal (F : Family K d) (v : ℝ) (I : IdealFactor K) : ℂ :=
  idealConv (fun J => bCoeff F J * HybridDensity.LogFree.phase v (idealNorm J)) (aCoeff F) I

/-- Local shifted energy `‖shiftedIdeal F v I‖^2 / (N(I) * idealWeight h I)`. -/
noncomputable def localEnergyIdeal (F : Family K d) (h v : ℝ) (I : IdealFactor K) : ℝ :=
  ‖shiftedIdeal F v I‖ ^ 2 / ((idealNorm I : ℝ) * idealWeight h I)

lemma localEnergyIdeal_nonneg (F : Family K d) {h : ℝ} (hh : 0 < h) (v : ℝ)
    (I : IdealFactor K) : 0 ≤ localEnergyIdeal F h v I :=
  div_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (idealWeight_pos hh I).le)

/-- Dyadic prime-power weighted mass sum bound matching `LogMass.PrimeBound.dyadic`. -/
private lemma primePower_dyadic {F : Family K d} {A_prime h R : ℝ}
    (hF : F.PrimePowerBound A_prime) (hA : 0 ≤ A_prime) (hh : 0 < h)
    (n : ℕ) (hR : 0 < R) (hn : h * R ≤ 2 ^ n)
    (S : Finset (FinPlace K × ℕ))
    (hS : ∀ p ∈ S, 1 ≤ p.2 ∧ Real.log (((p.1.asIdeal.absNorm : ℝ) ^ p.2)) ≤ R) :
    (∑ p ∈ S, F.primePowerMass p.1 p.2 *
      HybridDensity.LogFree.localWeight h p.1.asIdeal.absNorm) ≤
      A_prime * (1 + 2 * (n : ℝ)) := by
  induction n generalizing R S with
  | zero =>
    have he := hF R hR S hS
    rw [pow_zero] at hn
    calc
      (∑ p ∈ S, F.primePowerMass p.1 p.2 *
          HybridDensity.LogFree.localWeight h p.1.asIdeal.absNorm)
        ≤ h * ∑ p ∈ S, F.primePowerMass p.1 p.2 *
            Real.log (((p.1.asIdeal.absNorm : ℝ) ^ p.2)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hk1, _⟩ := hS p hp
          rw [mul_left_comm h]
          refine mul_le_mul_of_nonneg_left ?_ (primePowerMass_nonneg F p.1 p.2)
          refine (HybridDensity.LogFree.localWeight_le h _).trans ?_
          rw [Real.log_pow]
          have hlog_nn : 0 ≤ Real.log (p.1.asIdeal.absNorm : ℝ) :=
            Real.log_nonneg (by
              have : 1 < p.1.asIdeal.absNorm := HeightOneSpectrum.one_lt_absNorm p.1
              exact_mod_cast this.le)
          exact mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_left hlog_nn (by exact_mod_cast hk1)) hh.le
      _ ≤ h * (A_prime * R) := mul_le_mul_of_nonneg_left he hh.le
      _ ≤ A_prime * (1 + 2 * (0 : ℕ)) := by
          push_cast; nlinarith [mul_le_mul_of_nonneg_left hn hA]
  | succ n ih =>
    let P_lo := fun p : FinPlace K × ℕ =>
      Real.log (((p.1.asIdeal.absNorm : ℝ) ^ p.2)) ≤ R / 2
    have hn' : h * (R / 2) ≤ 2 ^ n := by rw [pow_succ] at hn; linarith
    have hl := ih (half_pos hR) hn' (S.filter P_lo) fun p hp =>
      ⟨(hS p (Finset.mem_filter.mp hp).1).1, (Finset.mem_filter.mp hp).2⟩
    let U := S.filter fun p => ¬ P_lo p
    have he := hF R hR U fun p hp => hS p (Finset.mem_filter.mp hp).1
    have hu :
        (∑ p ∈ U, F.primePowerMass p.1 p.2 *
          HybridDensity.LogFree.localWeight h p.1.asIdeal.absNorm) ≤ 2 * A_prime := by
      apply le_of_mul_le_mul_right _ (half_pos hR)
      rw [Finset.sum_mul]
      calc
        (∑ p ∈ U, F.primePowerMass p.1 p.2 *
            HybridDensity.LogFree.localWeight h p.1.asIdeal.absNorm * (R / 2))
          ≤ ∑ p ∈ U, F.primePowerMass p.1 p.2 *
              Real.log (((p.1.asIdeal.absNorm : ℝ) ^ p.2)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hm : R / 2 ≤ Real.log (((p.1.asIdeal.absNorm : ℝ) ^ p.2)) :=
              le_of_not_ge (Finset.mem_filter.mp hp).2
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              ((mul_le_of_le_one_left (half_pos hR).le
                (HybridDensity.LogFree.localWeight_le_one h _)).trans hm)
              (primePowerMass_nonneg F p.1 p.2)
        _ ≤ A_prime * R := he
        _ = 2 * A_prime * (R / 2) := by ring
    have hsplit := (Finset.sum_filter_add_sum_filter_not S P_lo
      (fun p => F.primePowerMass p.1 p.2 *
        HybridDensity.LogFree.localWeight h p.1.asIdeal.absNorm)).symm
    rw [hsplit]
    push_cast
    linarith

/-- **Family-uniform polynomial local-energy bound over `idealsUpTo K N`**:
The constant `C ≥ 1` and exponent `m : ℕ` depend only on `(d, A_prime, B)`,
completely independent of `K` and `F : Family K d`. -/
theorem ideal_energy_polynomial {A_prime B : ℝ} (hA : 1 ≤ A_prime) (hB : 1 ≤ B) :
    ∃ (C : ℝ) (m : ℕ), 1 ≤ C ∧
      ∀ (F : Family K d), F.PrimePowerBound A_prime →
        ∀ (U L h v : ℝ), 1 ≤ U → 0 < L → 0 < h → |v| ≤ h → h * L ≤ U →
          ∀ N : ℕ, Real.log N ≤ B * L →
            (∑ I ∈ idealsUpTo K N, localEnergyIdeal F h v I) ≤ C * U ^ m := by
  let C_box : ℝ := (d : ℝ) * ((3 * (d : ℝ)) ^ 2 * A_prime) * ((d : ℝ) * (2 * A_prime))
  have hC_box_nn : 0 ≤ C_box := by dsimp [C_box]; positivity
  -- Polynomial majorant `exp (C_box * (1 + 2 * ⌈log₂(B * U)⌉₊)) ≤ D * U ^ m`
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hB_pos : 0 < B := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * C_box / Real.log 2)
  let a_exp : ℝ := 3 * C_box + (2 * C_box / Real.log 2) * Real.log B
  have ha_nn : 0 ≤ a_exp := add_nonneg (by positivity)
    (mul_nonneg (by positivity) (Real.log_nonneg hB))
  refine ⟨Real.exp a_exp, m, Real.one_le_exp ha_nn,
    fun F hF U L h v hU hL hh hv hhl N hN => ?_⟩
  have hU_pos : 0 < U := by linarith
  have hBU_ge1 : 1 ≤ B * U := one_le_mul_of_one_le_of_one_le hB hU
  let t_log : ℝ := Real.log (B * U) / Real.log 2
  have ht_nn : 0 ≤ t_log := div_nonneg (Real.log_nonneg hBU_ge1) hlog2.le
  let n_dyad : ℕ := ⌈t_log⌉₊
  have hn_dyad : h * (B * L) ≤ 2 ^ n_dyad := by
    have h1 : h * (B * L) ≤ B * U := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hhl hB_pos.le
    have h2 : B * U ≤ (2 : ℝ) ^ n_dyad := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
      exact (div_le_iff₀ hlog2).mp (Nat.le_ceil t_log)
    exact h1.trans h2
  -- Express `localEnergyIdeal F h v I` as `I.prod u_loc`
  let sh_loc (w : FinPlace K) (k : ℕ) : ℂ :=
    ∑ j ∈ Finset.range (k + 1),
      (bLoc F w j * HybridDensity.LogFree.phase v (w.asIdeal.absNorm ^ j)) *
        aLoc F w (k - j)
  let u_loc (w : FinPlace K) (k : ℕ) : ℝ :=
    if k = 0 then 1
    else ‖sh_loc w k‖ ^ 2 /
      (((w.asIdeal.absNorm : ℝ) ^ k) * HybridDensity.LogFree.localWeight h w.asIdeal.absNorm)
  have hu0 (w : FinPlace K) : u_loc w 0 = 1 := rfl
  have hunn (w : FinPlace K) (k : ℕ) : 0 ≤ u_loc w k := by
    dsimp [u_loc]
    split_ifs
    · norm_num
    · exact div_nonneg (sq_nonneg _)
        (mul_nonneg (by positivity) (idealLocalWeight_pos hh w).le)
  have hsh_eq (I : IdealFactor K) : shiftedIdeal F v I = I.prod sh_loc := by
    unfold shiftedIdeal bCoeff aCoeff
    have hmod (J : IdealFactor K) :
        J.prod (bLoc F) * HybridDensity.LogFree.phase v (idealNorm J) =
          J.prod (fun w k => bLoc F w k *
            HybridDensity.LogFree.phase v (w.asIdeal.absNorm ^ k)) := by
      induction J using Finsupp.induction with
      | zero => simp
      | single_add w k q hw hk ihq =>
        rw [prod_single_add_of_notMem (bLoc_zero F) hw k,
          prod_single_add_of_notMem (fun u => by simp) hw k,
          idealNorm_add, idealNorm_single,
          HybridDensity.LogFree.phase_mul v
            (Nat.ne_of_gt (pow_pos (lt_trans Nat.zero_lt_one (HeightOneSpectrum.one_lt_absNorm w)) k))
            (Nat.ne_of_gt (idealNorm_pos q)),
          ← ihq]
        ring
    simp_rw [hmod]
    exact idealConv_prod (fun w => by simp) (aLoc_zero F) I
  have hu_prod (I : IdealFactor K) : localEnergyIdeal F h v I = I.prod u_loc := by
    unfold localEnergyIdeal
    rw [hsh_eq I, idealWeight_eq_prod]
    unfold idealNorm Finsupp.prod
    rw [norm_prod, ← Finset.prod_pow, Nat.cast_prod, ← Finset.prod_mul_distrib,
      ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun w hw => ?_
    have hk0 : I w ≠ 0 := Finsupp.mem_support_iff.mp hw
    simp [u_loc, hk0]
  -- Pointwise prime-power bound on `u_loc w k` for `(w, k) ∈ primeIdealBox K N`
  let wMass (p : FinPlace K × ℕ) : ℝ :=
    F.primePowerMass p.1 p.2 * HybridDensity.LogFree.localWeight h p.1.asIdeal.absNorm
  let cost (r : ℕ) (p : FinPlace K × ℕ) : ℝ :=
    wMass p + if r < p.2 then wMass (p.1, p.2 - r) else 0
  have hu_loc_le (p : FinPlace K × ℕ) (hp : p ∈ primeIdealBox K N) :
      u_loc p.1 p.2 ≤
        ((d : ℝ) * ((3 * (d : ℝ)) ^ 2 * A_prime)) *
          ∑ r ∈ Finset.Ioc 0 d, cost r p := by
    rcases p with ⟨w, k⟩
    obtain ⟨hk1, _⟩ := mem_primeIdealBox.mp hp
    have hk0 : k ≠ 0 := by omega
    dsimp only [u_loc]
    rw [ite_eq_right hk0]
    -- Subtract `(bLoc ★ aLoc)(k) = 0` to isolate `r ∈ Ioc 0 d`
    let lTerm (r : ℕ) : ℂ :=
      if r ≤ k then
        bLoc F w r * aLoc F w (k - r) *
          (HybridDensity.LogFree.phase v (w.asIdeal.absNorm ^ r) - 1)
      else 0
    have hsh_sub : sh_loc w k = ∑ r ∈ Finset.Ioc 0 d, lTerm r := by
      have hzero := bLoc_mul_aLoc F w k
      rw [ite_eq_right hk0] at hzero
      have hdiff : sh_loc w k =
          ∑ r ∈ Finset.range (k + 1), lTerm r := by
        rw [← sub_zero (sh_loc w k), ← hzero]
        dsimp [sh_loc]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        dsimp [lTerm]
        rw [ite_eq_left hrk]
        ring
      rw [hdiff]
      have hvanish (r : ℕ) (hr : r ∉ Finset.Ioc 0 d) : lTerm r = 0 := by
        rw [Finset.mem_Ioc] at hr
        by_cases hr0 : r = 0
        · subst hr0; simp [lTerm]
        · have hrd : d < r := by omega
          simp [lTerm, bLoc_eq_zero_of_lt F w hrd]
      calc
        (∑ r ∈ Finset.range (k + 1), lTerm r)
          = ∑ r ∈ Finset.range (k + 1) ∪ Finset.Ioc 0 d, lTerm r := by
            refine Finset.sum_subset Finset.subset_union_left fun r _ hrs => ?_
            have hnle : ¬ r ≤ k := by rw [Finset.mem_range] at hrs; omega
            simp [lTerm, hnle]
        _ = ∑ r ∈ Finset.Ioc 0 d, lTerm r :=
            (Finset.sum_subset Finset.subset_union_right fun r _ hr => hvanish r hr).symm
    rw [hsh_sub]
    have hcs_sq :
        ‖∑ r ∈ Finset.Ioc 0 d, lTerm r‖ ^ 2 ≤
          (d : ℝ) * ∑ r ∈ Finset.Ioc 0 d, ‖lTerm r‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (Finset.Ioc 0 d) lTerm) 2
      have h2 : (∑ r ∈ Finset.Ioc 0 d, ‖lTerm r‖) ^ 2 ≤
          ((Finset.Ioc 0 d).card : ℝ) * ∑ r ∈ Finset.Ioc 0 d, ‖lTerm r‖ ^ 2 := by
        let S_r := Finset.Ioc 0 d
        have hdiff : 0 ≤ ∑ r₁ ∈ S_r, ∑ r₂ ∈ S_r, (‖lTerm r₁‖ - ‖lTerm r₂‖) ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hexp : (∑ r₁ ∈ S_r, ∑ r₂ ∈ S_r, (‖lTerm r₁‖ - ‖lTerm r₂‖) ^ 2) =
            2 * (S_r.card : ℝ) * (∑ r ∈ S_r, ‖lTerm r‖ ^ 2) -
              2 * (∑ r ∈ S_r, ‖lTerm r‖) ^ 2 := by
          simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          have ha : (∑ r₁ ∈ S_r, ∑ _r₂ ∈ S_r, ‖lTerm r₁‖ ^ 2) =
              (S_r.card : ℝ) * ∑ r ∈ S_r, ‖lTerm r‖ ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
          have hb : (∑ _r₁ ∈ S_r, ∑ r₂ ∈ S_r, ‖lTerm r₂‖ ^ 2) =
              (S_r.card : ℝ) * ∑ r ∈ S_r, ‖lTerm r‖ ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
          have hc : (∑ r₁ ∈ S_r, ∑ r₂ ∈ S_r, 2 * ‖lTerm r₁‖ * ‖lTerm r₂‖) =
              2 * (∑ r ∈ S_r, ‖lTerm r‖) ^ 2 := by
            have h1 : ∀ r₁ : ℕ, (∑ r₂ ∈ S_r, 2 * ‖lTerm r₁‖ * ‖lTerm r₂‖) =
                (2 * ‖lTerm r₁‖) * (∑ r₂ ∈ S_r, ‖lTerm r₂‖) :=
              fun r₁ => (Finset.mul_sum _ _ _).symm
            simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
            ring
          rw [ha, hb, hc]
          ring
        linarith
      simpa only [Nat.card_Ioc, Nat.sub_zero] using h1.trans h2
    have hden_pos : 0 < ((w.asIdeal.absNorm : ℝ) ^ k) *
        HybridDensity.LogFree.localWeight h w.asIdeal.absNorm :=
      mul_pos (by
        have : 0 < w.asIdeal.absNorm :=
          lt_trans Nat.zero_lt_one (HeightOneSpectrum.one_lt_absNorm w)
        positivity) (idealLocalWeight_pos hh w)
    refine (div_le_div_of_nonneg_right hcs_sq hden_pos.le).trans ?_
    rw [mul_div_assoc, mul_assoc (d : ℝ), Finset.sum_div]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    obtain ⟨hr_pos, hr_le_d⟩ := Finset.mem_Ioc.mp hr
    have hd_ge1 : 1 ≤ d := by omega
    have hph := ideal_phase_diff_bound hh hv w hd_ge1 hr_le_d
    have hw_pos := idealLocalWeight_pos hh w
    dsimp [lTerm]
    split_ifs with hrk
    · by_cases hbad : w ∈ F.badPlaces
      · have hr0 : r ≠ 0 := by omega
        simp only [bLoc, ite_eq_right hr0, ite_eq_left hbad, zero_mul, norm_zero,
          zero_pow (by decide : 2 ≠ 0), zero_div]
        have hc_nn : 0 ≤ cost r (w, k) := by
          dsimp [cost, wMass]
          refine add_nonneg (mul_nonneg (primePowerMass_nonneg F w k) hw_pos.le) ?_
          split_ifs <;> positivity [primePowerMass_nonneg F w (k - r), hw_pos.le]
        positivity
      · rw [norm_mul, norm_mul, mul_pow, mul_pow]
        have hstep1 :
            ‖bLoc F w r‖ ^ 2 * ‖aLoc F w (k - r)‖ ^ 2 *
              ‖HybridDensity.LogFree.phase v (w.asIdeal.absNorm ^ r) - 1‖ ^ 2 /
              (((w.asIdeal.absNorm : ℝ) ^ k) *
                HybridDensity.LogFree.localWeight h w.asIdeal.absNorm) ≤
            (3 * (d : ℝ)) ^ 2 *
              ((‖bLoc F w r‖ ^ 2 * ‖aLoc F w (k - r)‖ ^ 2 /
                ((w.asIdeal.absNorm : ℝ) ^ k)) *
                HybridDensity.LogFree.localWeight h w.asIdeal.absNorm) := by
          have hp_sq := pow_le_pow_left₀ (norm_nonneg _) hph 2
          calc
            ‖bLoc F w r‖ ^ 2 * ‖aLoc F w (k - r)‖ ^ 2 *
                ‖HybridDensity.LogFree.phase v (w.asIdeal.absNorm ^ r) - 1‖ ^ 2 /
                (((w.asIdeal.absNorm : ℝ) ^ k) *
                  HybridDensity.LogFree.localWeight h w.asIdeal.absNorm)
              ≤ ‖bLoc F w r‖ ^ 2 * ‖aLoc F w (k - r)‖ ^ 2 *
                  (3 * (d : ℝ) * HybridDensity.LogFree.localWeight h w.asIdeal.absNorm) ^ 2 /
                  (((w.asIdeal.absNorm : ℝ) ^ k) *
                    HybridDensity.LogFree.localWeight h w.asIdeal.absNorm) := by gcongr
            _ = (3 * (d : ℝ)) ^ 2 *
                  ((‖bLoc F w r‖ ^ 2 * ‖aLoc F w (k - r)‖ ^ 2 /
                    ((w.asIdeal.absNorm : ℝ) ^ k)) *
                    HybridDensity.LogFree.localWeight h w.asIdeal.absNorm) := by
                field_simp [hw_pos.ne']
        refine hstep1.trans ?_
        rw [mul_assoc ((3 * (d : ℝ)) ^ 2) A_prime]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hr0 : r ≠ 0 := by omega
        have hb_mass : ‖bLoc F w r‖ ^ 2 / ((w.asIdeal.absNorm : ℝ) ^ r) ≤
            F.primePowerMass w r := by
          simp only [bLoc, ite_eq_right hr0, Family.primePowerMass, ite_eq_right hbad]
          exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)
        rcases hrk.eq_or_lt with rfl | hlt
        · simp only [Nat.sub_self, aLoc_zero, norm_one, one_pow, mul_one,
            cost, lt_self_iff_false, ↓reduceIte, add_zero, wMass]
          exact (mul_le_mul_of_nonneg_right hb_mass hw_pos.le).trans
            (le_mul_of_one_le_left
              (mul_nonneg (primePowerMass_nonneg F w r) hw_pos.le) hA)
        · have hkr0 : k - r ≠ 0 := by omega
          have ha_mass : ‖aLoc F w (k - r)‖ ^ 2 / ((w.asIdeal.absNorm : ℝ) ^ (k - r)) ≤
              F.primePowerMass w (k - r) := by
            simp only [aLoc, ite_eq_right hkr0, Family.primePowerMass, ite_eq_right hbad]
            exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
          have hpow_split : ((w.asIdeal.absNorm : ℝ) ^ k) =
              ((w.asIdeal.absNorm : ℝ) ^ r) * ((w.asIdeal.absNorm : ℝ) ^ (k - r)) := by
            rw [← pow_add, Nat.add_sub_of_le hrk]
          rw [hpow_split, ← div_mul_div_comm]
          have hb_A := hb_mass.trans (PrimePowerBound.single hF w hr_pos)
          simp only [cost, ite_eq_left hlt, wMass]
          calc
            (‖bLoc F w r‖ ^ 2 / ((w.asIdeal.absNorm : ℝ) ^ r)) *
                (‖aLoc F w (k - r)‖ ^ 2 / ((w.asIdeal.absNorm : ℝ) ^ (k - r))) *
                HybridDensity.LogFree.localWeight h w.asIdeal.absNorm
              ≤ (A_prime * F.primePowerMass w (k - r)) *
                  HybridDensity.LogFree.localWeight h w.asIdeal.absNorm :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hb_A ha_mass (by positivity) (by linarith)) hw_pos.le
            _ = A_prime * (F.primePowerMass w (k - r) *
                  HybridDensity.LogFree.localWeight h w.asIdeal.absNorm) := by ring
            _ ≤ A_prime * (F.primePowerMass w k *
                  HybridDensity.LogFree.localWeight h w.asIdeal.absNorm +
                  F.primePowerMass w (k - r) *
                  HybridDensity.LogFree.localWeight h w.asIdeal.absNorm) := by
                refine mul_le_mul_of_nonneg_left ?_ (by linarith)
                exact le_add_of_nonneg_left
                  (mul_nonneg (primePowerMass_nonneg F w k) hw_pos.le)
    · rw [norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div]
      have hc_nn : 0 ≤ cost r (w, k) := by
        dsimp [cost, wMass]
        refine add_nonneg (mul_nonneg (primePowerMass_nonneg F w k) hw_pos.le) ?_
        split_ifs
        · exact mul_nonneg (primePowerMass_nonneg F w (k - r)) hw_pos.le
        · exact le_rfl
      positivity
  -- Sum `cost r p` over `p ∈ primeIdealBox K N` and apply `primePower_dyadic`
  have hcost_sum (r : ℕ) :
      (∑ p ∈ primeIdealBox K N, cost r p) ≤
        2 * ∑ p ∈ primeIdealBox K N, wMass p := by
    let S_sh := (primeIdealBox K N).filter fun p => r < p.2
    let sh_fn (p : FinPlace K × ℕ) : FinPlace K × ℕ := (p.1, p.2 - r)
    have hsh_sub : S_sh.image sh_fn ⊆ primeIdealBox K N := by
      intro q hq
      obtain ⟨⟨w, k⟩, hi, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hm, hrk⟩ := Finset.mem_filter.mp hi
      obtain ⟨hk1, hpow⟩ := mem_primeIdealBox.mp hm
      dsimp only at hrk hk1 hpow
      have hw_pos : 0 < w.asIdeal.absNorm :=
        lt_trans Nat.zero_lt_one (HeightOneSpectrum.one_lt_absNorm w)
      dsimp only [sh_fn]
      exact mem_primeIdealBox.mpr ⟨by omega,
        (Nat.pow_le_pow_right hw_pos (Nat.sub_le k r)).trans hpow⟩
    have hsh_inj : Set.InjOn sh_fn (↑S_sh : Set _) := by
      rintro ⟨w₁, k₁⟩ h₁ ⟨w₂, k₂⟩ h₂ heq
      have hr1 : r < k₁ := (Finset.mem_filter.mp h₁).2
      have hr2 : r < k₂ := (Finset.mem_filter.mp h₂).2
      have heq' : w₁ = w₂ ∧ k₁ - r = k₂ - r := by simpa [sh_fn] using heq
      exact Prod.ext heq'.1 (by omega)
    dsimp only [cost]
    rw [Finset.sum_add_distrib, two_mul]
    refine add_le_add le_rfl ?_
    rw [← Finset.sum_filter]
    change (∑ p ∈ S_sh, wMass (sh_fn p)) ≤ _
    rw [← Finset.sum_image hsh_inj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsh_sub fun p _ _ =>
      mul_nonneg (primePowerMass_nonneg F p.1 p.2) (idealLocalWeight_pos hh p.1).le
  have hdyad := primePower_dyadic hF (by linarith) hh n_dyad (mul_pos hB_pos hL) hn_dyad
    (primeIdealBox K N) fun p hp => by
      obtain ⟨hk1, hpow⟩ := mem_primeIdealBox.mp hp
      have hp_pos : (0 : ℝ) < ((p.1.asIdeal.absNorm : ℝ) ^ p.2) := by
        have : 0 < p.1.asIdeal.absNorm :=
          lt_trans Nat.zero_lt_one (HeightOneSpectrum.one_lt_absNorm p.1)
        positivity
      exact ⟨hk1, (Real.log_le_log hp_pos (by exact_mod_cast hpow)).trans hN⟩
  have hbox_exp :
      (∑ I ∈ idealsUpTo K N, localEnergyIdeal F h v I) ≤
        Real.exp (C_box * (1 + 2 * (n_dyad : ℝ))) := by
    simp_rw [hu_prod]
    refine (finite_ideal_euler hu0 hunn N).trans (Real.exp_le_exp.mpr ?_)
    calc
      (∑ p ∈ primeIdealBox K N, u_loc p.1 p.2)
        ≤ ∑ p ∈ primeIdealBox K N,
            ((d : ℝ) * ((3 * (d : ℝ)) ^ 2 * A_prime)) *
              ∑ r ∈ Finset.Ioc 0 d, cost r p :=
          Finset.sum_le_sum hu_loc_le
      _ = ((d : ℝ) * ((3 * (d : ℝ)) ^ 2 * A_prime)) *
            ∑ r ∈ Finset.Ioc 0 d, ∑ p ∈ primeIdealBox K N, cost r p := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ ((d : ℝ) * ((3 * (d : ℝ)) ^ 2 * A_prime)) *
            ∑ _r ∈ Finset.Ioc 0 d, (2 * (A_prime * (1 + 2 * (n_dyad : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (by positivity)
          exact (hcost_sum r).trans (mul_le_mul_of_nonneg_left hdyad zero_le_two)
      _ = C_box * (1 + 2 * (n_dyad : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
          dsimp [C_box]
          ring
  refine hbox_exp.trans ?_
  rw [← Real.exp_log hU_pos, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have hceil_lt := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one ht_nn).le hC_box_nn
  have hm_log := mul_le_mul_of_nonneg_right hm.le (Real.log_nonneg hU)
  calc
    C_box * (1 + 2 * (n_dyad : ℝ))
      ≤ C_box * (1 + 2 * (t_log + 1)) := by dsimp [n_dyad]; linarith
    _ = a_exp + (2 * C_box / Real.log 2) * Real.log U := by
        dsimp [a_exp, t_log]
        rw [Real.log_mul hB_pos.ne' hU_pos.ne']
        ring
    _ ≤ a_exp + (m : ℝ) * Real.log U := add_le_add le_rfl hm_log

end ShiftedIdealEnergy

end TruthMines.Results.HeckeTwistDensity
