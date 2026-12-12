/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import TruthMines.DivisorDiscWeilHyperelliptic.Questions
import TruthMines.AllGenusHyperellipticWeilOfDiscs.WeightedNullstellensatzAndAllGenusHyperellipticDisc

/-!
# Exact Number-Field Height Base Change, All-Genus Hyperelliptic `WeilOfDiscs`, Smooth-Point Restoration, and Northcott Finiteness

Building on `WeightedNullstellensatzAndAllGenusHyperellipticDisc.lean`, this module settles the open
frontier question `TruthMines.DivisorDiscWeilHyperelliptic.HigherGenusHyperellipticWeilOfDiscsBound`
and proves the extension-free all-genus (`g ≥ 1`) `WeilOfDiscs` point-height lower bound,
smooth-point restoration on singular `(2, 2g + 1)` curves, and Northcott finiteness over arbitrary
algebraic number fields `F`:

1. **Exact Degree-Power and Linear Base-Change Scaling of Weil Heights Across Arbitrary
   Number-Field Extensions (`mulHeight₁_algebraMap`, `logHeight₁_algebraMap`,
   `absoluteLogHeight_algebraMap`)**:
   Combining fiberwise ramification counting of infinite places
   (`InfinitePlace.unramifiedPlacesOver_ncard_add_eq_finrank`) with relative ideal norm scaling
   (`Ideal.absNorm_algebraMap`) and `NumberField.absNorm_mul_finprod_finitePlace_eq_one`, we prove
   that for every extension of number fields `K ⊆ L` and every `x : K`,
   `Height.mulHeight₁ (algebraMap K L x) = (Height.mulHeight₁ x) ^ (Module.finrank K L)` and
   `Height.logHeight₁ (algebraMap K L x) = (Module.finrank K L : ℝ) * Height.logHeight₁ x`
   (and hence base-change invariance of the normalized absolute logarithmic height).
2. **All-Genus Simultaneous Laurent / Point-Character Extraction and Weighted-Nullstellensatz Point
   Valuation Bound (`exists_genus_uniform_hyperelliptic_marked_point_bounds`)**:
   At every place `v` of `E`, lifting the `k = 2g` witness `(c₂g, f₂g)` simultaneously to `(ι xA, ι yA)`
   in `E⸨X⸩` and `(x_{0,E}, y_{0,E})` in `E`, even/odd pole-order uniqueness identifies
   `c₂g.sum (fun u e => e * algebraMap F E (φ u)) = aeval (μ^2 * algebraMap F E (x₀ + hypTranslationShift g a)) (monicAPolyR g rT)`.
   Applying `exists_nat_mul_and_archCap_of_posWeight_zeroLocus_origin` to each depressed parameter
   `rT k` (`k : Fin g`) produces genus-only constants `M_pt ≥ 1` and `C_pt ≥ 1` bounding
   `v ((M_pt : E) * algebraMap F E (x₀ + hypTranslationShift g a)) * (v μ)^2` by `1` at every
   nonarchimedean place and by `C_pt` at every place.
3. **All-Genus Smooth-Point Restoration Without `Squarefree`
   (`allGenus_hyperelliptic_shiftedNonzero_formalDivisorHeightLe_lower_bound`,
   `hyperellipticZero_smoothPoint_bddBelow`)**:
   Without assuming `Squarefree (hyperellipticPoly g a)`, whenever `x₀ + hypTranslationShift g a ≠ 0`
   — in particular at every non-singular affine point `(x₀, y₀)` (`x₀ ≠ 0`) on the singular
   `(2, 2g + 1)` curve `y^2 = x^(2g + 1)` across all `g ≥ 1` — `FormalDivisorHeightLe g` is bounded
   below (`BddBelow`).
4. **Unconditional Resolution of `HigherGenusHyperellipticWeilOfDiscsBound`, Extension-Free
   All-Genus Number-Field `WeilOfDiscs`, and Northcott Finiteness
   (`allGenus_smooth_hyperelliptic_weilOfDiscs_numberField`,
   `higherGenusHyperellipticWeilOfDiscsBound_proved`,
   `allGenus_smooth_hyperelliptic_finite_points_of_formalDivisorHeightLe_le`)**:
   Combining the `2g(2g + 1)`-th power of the marked-point valuation bound with the resultant
   valuation bound from Module 1 and cancelling the extension degree `[E : F]` via
   `logHeight₁_algebraMap` proves `(1 / 2 : ℝ) * Height.logHeight₁ x₀ ≤ h + c` over every number
   field `F` and every `g ≥ 1`, unconditionally resolving `HigherGenusHyperellipticWeilOfDiscsBound`
   and establishing Northcott finiteness of `F`-rational points of bounded `FormalDivisorHeightLe g`.
-/

set_option autoImplicit false

namespace TruthMines.AllGenusHyperellipticWeilOfDiscs

open scoped BigOperators Classical LaurentSeries Matrix NumberField Polynomial
open Height Module NumberField
open TruthMines.DivisorDiscWeilHyperelliptic

noncomputable section

/-! ## Section 1: Exact Base-Change Scaling of Number-Field Weil Heights (`K ⊆ L`) -/

/-- Fiberwise multiplicity sum for infinite places of `L` lying over `v : InfinitePlace K`:
`∑_{w | v} w.mult = v.mult * [L : K]`. -/
lemma infinitePlace_sum_mult_over_eq {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (v : InfinitePlace K) :
    (∑ w ∈ (Finset.univ : Finset (InfinitePlace L)).filter
        (fun w => w.comap (algebraMap K L) = v), w.mult) =
      v.mult * Module.finrank K L := by
  let U := (InfinitePlace.unramifiedPlacesOver L v).toFinset
  let R := (InfinitePlace.ramifiedPlacesOver L v).toFinset
  have hdisj : Disjoint U R :=
    Set.disjoint_toFinset.mpr
      (InfinitePlace.disjoint_ramifiedPlacesOver_unramifiedPlacesOver L v).symm
  have hunion :
      (Finset.univ : Finset (InfinitePlace L)).filter (fun w => w.comap (algebraMap K L) = v) =
        U ∪ R := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      U, R, Set.mem_toFinset]
    have hmem : w ∈ InfinitePlace.placesOver L v ↔ w.comap (algebraMap K L) = v := by
      constructor
      · intro hw; have : w.LiesOver v := hw; exact InfinitePlace.LiesOver.comap_eq w v
      · rintro rfl; exact ⟨by ext x; rfl⟩
    rw [← hmem, ← InfinitePlace.union_ramifiedPlacesOver_unramifiedPlacesOver L v,
      Set.mem_union, or_comm]
  rw [hunion, Finset.sum_union hdisj]
  have hU_sum : ∑ w ∈ U, w.mult = U.card * v.mult := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hw' : w ∈ InfinitePlace.unramifiedPlacesOver L v := (Set.mem_toFinset).mp hw
    have : w.LiesOver v := hw'.1
    rw [← hw'.2.eq, InfinitePlace.LiesOver.comap_eq w v]
  have hR_sum : ∑ w ∈ R, w.mult = R.card * (2 * v.mult) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hw' : w ∈ InfinitePlace.ramifiedPlacesOver L v := (Set.mem_toFinset).mp hw
    have : w.LiesOver v := hw'.1
    have hram : w.IsRamified K := hw'.2
    have hwc : w.IsComplex := hram.isComplex
    have hvr : v.IsReal := hram.liesOver_isReal_under w v
    have hwnr : ¬ w.IsReal := InfinitePlace.not_isReal_iff_isComplex.mpr hwc
    simp [InfinitePlace.mult, hvr, hwnr]
  rw [hU_sum, hR_sum]
  have hU_card : U.card = (InfinitePlace.unramifiedPlacesOver L v).ncard :=
    (Set.ncard_eq_toFinset_card' _).symm
  have hR_card : R.card = (InfinitePlace.ramifiedPlacesOver L v).ncard :=
    (Set.ncard_eq_toFinset_card' _).symm
  rw [hU_card, hR_card, ← InfinitePlace.unramifiedPlacesOver_ncard_add_eq_finrank L v]
  ring

/-- **Exact Base-Change Scaling of Multiplicative Weil Height (`K ⊆ L`)**:
For every extension of algebraic number fields `K ⊆ L` and every `x : K`,
`Height.mulHeight₁ (algebraMap K L x) = (Height.mulHeight₁ x) ^ (Module.finrank K L)`. -/
theorem mulHeight₁_algebraMap {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (x : K) :
    Height.mulHeight₁ (algebraMap K L x) = (Height.mulHeight₁ x) ^ (Module.finrank K L) := by
  obtain ⟨n, hn, _, hn_int⟩ := NumberField.exists_nat_le_mulHeight₁ x
  let a : 𝓞 K := ⟨(n : K) * x, hn_int⟩
  have ha : (n : K) * x = (a : K) := rfl
  let b : 𝓞 K := (n : 𝓞 K)
  let aL : 𝓞 L := algebraMap (𝓞 K) (𝓞 L) a
  let bL : 𝓞 L := (n : 𝓞 L)
  have hnK : (n : K) ≠ 0 := mod_cast hn
  have hnL : (n : L) ≠ 0 := mod_cast hn
  have hb_coe : (b : K) = (n : K) := by dsimp [b]; simp
  have hx_div : x = (a : K) / (b : K) := by
    rw [hb_coe, ← ha, mul_div_cancel_left₀ _ hnK]
  have haL_coe : (aL : L) = algebraMap K L (a : K) := by
    dsimp [aL]
    exact (IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L a).symm.trans
      (IsScalarTower.algebraMap_apply (𝓞 K) K L a)
  have hbL_coe : (bL : L) = (n : L) := by dsimp [bL]; simp
  have hxL_div : algebraMap K L x = (aL : L) / (bL : L) := by
    rw [hx_div, map_div₀, haL_coe, hbL_coe, hb_coe, map_natCast]
  have htK_ne : ![(a : K), (b : K)] ≠ 0 := Function.ne_iff.mpr ⟨1, by simp [hb_coe, hnK]⟩
  have htL_ne : ![(aL : L), (bL : L)] ≠ 0 := Function.ne_iff.mpr ⟨1, by simp [hbL_coe, hnL]⟩
  have htK_int : ![a, b] ≠ 0 := Function.ne_iff.mpr ⟨1, by simp [b, hn]⟩
  have htL_int : ![aL, bL] ≠ 0 := Function.ne_iff.mpr ⟨1, by simp [bL, hn]⟩
  have hK_eq : Height.mulHeight₁ x =
      (∏ v : InfinitePlace K, (⨆ i : Fin 2, v (![(a : K), (b : K)] i)) ^ v.mult) *
        ∏ᶠ u : FinitePlace K, ⨆ i : Fin 2, u (![(a : K), (b : K)] i) := by
    rw [hx_div, Height.mulHeight₁_div_eq_mulHeight, NumberField.mulHeight_eq htK_ne]
  have hL_eq : Height.mulHeight₁ (algebraMap K L x) =
      (∏ w : InfinitePlace L, (⨆ i : Fin 2, w (![(aL : L), (bL : L)] i)) ^ w.mult) *
        ∏ᶠ u : FinitePlace L, ⨆ i : Fin 2, u (![(aL : L), (bL : L)] i) := by
    rw [hxL_div, Height.mulHeight₁_div_eq_mulHeight, NumberField.mulHeight_eq htL_ne]
  have hfinK := NumberField.absNorm_mul_finprod_finitePlace_eq_one (K := K) (x := ![a, b]) htK_int
  have hfinL :=
    NumberField.absNorm_mul_finprod_finitePlace_eq_one (K := L) (x := ![aL, bL]) htL_int
  simp only [show ∀ u : FinitePlace K,
      (⨆ i : Fin 2, u (![a, b] i)) = ⨆ i : Fin 2, u (![(a : K), (b : K)] i)
    from fun u => by congr; ext i; fin_cases i <;> rfl] at hfinK
  simp only [show ∀ u : FinitePlace L,
      (⨆ i : Fin 2, u (![aL, bL] i)) = ⨆ i : Fin 2, u (![(aL : L), (bL : L)] i)
    from fun u => by congr; ext i; fin_cases i <;> rfl] at hfinL
  have hspan_map :
      Ideal.span (Set.range ![aL, bL]) =
        (Ideal.span (Set.range ![a, b])).map (algebraMap (𝓞 K) (𝓞 L)) := by
    rw [Ideal.map_span]
    congr 1
    ext z
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨![a, b] i, ⟨i, rfl⟩, ?_⟩
      fin_cases i
      · rfl
      · dsimp [b, bL]; simp
    · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
      refine ⟨i, ?_⟩
      fin_cases i
      · rfl
      · dsimp [b, bL]; simp
  have hnorm_pow :
      (Ideal.span (Set.range ![aL, bL])).absNorm =
        (Ideal.span (Set.range ![a, b])).absNorm ^ (Module.finrank K L) := by
    let _ : Algebra (FractionRing (𝓞 K)) (FractionRing (𝓞 L)) := FractionRing.liftAlgebra _ _
    rw [hspan_map, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]
  have hinf_pow :
      (∏ w : InfinitePlace L, (⨆ i : Fin 2, w (![(aL : L), (bL : L)] i)) ^ w.mult) =
        (∏ v : InfinitePlace K, (⨆ i : Fin 2, v (![(a : K), (b : K)] i)) ^ v.mult) ^
          (Module.finrank K L) := by
    rw [← Finset.prod_fiberwise_of_maps_to
      (g := fun w : InfinitePlace L => w.comap (algebraMap K L))
      (fun _ _ => Finset.mem_univ _), ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun v _ => ?_
    have hw_eq : ∀ w ∈ (Finset.univ : Finset (InfinitePlace L)).filter
        (fun w => w.comap (algebraMap K L) = v),
        (⨆ i : Fin 2, w (![(aL : L), (bL : L)] i)) =
          ⨆ i : Fin 2, v (![(a : K), (b : K)] i) := by
      intro w hw
      rw [Finset.mem_filter] at hw
      congr 1; ext i; fin_cases i
      · simp [haL_coe, ← hw.2]
      · simp [hbL_coe, hb_coe, ← hw.2]
    calc
      (∏ w ∈ Finset.univ.filter (fun w : InfinitePlace L => w.comap (algebraMap K L) = v),
          (⨆ i : Fin 2, w (![(aL : L), (bL : L)] i)) ^ w.mult)
        = ∏ w ∈ Finset.univ.filter (fun w : InfinitePlace L => w.comap (algebraMap K L) = v),
            (⨆ i : Fin 2, v (![(a : K), (b : K)] i)) ^ w.mult :=
          Finset.prod_congr rfl fun w hw => by rw [hw_eq w hw]
      _ = (⨆ i : Fin 2, v (![(a : K), (b : K)] i)) ^
            (∑ w ∈ Finset.univ.filter (fun w : InfinitePlace L => w.comap (algebraMap K L) = v),
              w.mult) := Finset.prod_pow_eq_pow_sum _ _ _
      _ = ((⨆ i : Fin 2, v (![(a : K), (b : K)] i)) ^ v.mult) ^ (Module.finrank K L) := by
          rw [infinitePlace_sum_mult_over_eq v, pow_mul]
  have hnorm_pos : (0 : ℝ) < ((Ideal.span (Set.range ![a, b])).absNorm : ℝ) := by
    have hne0 : (Ideal.span (Set.range ![a, b])).absNorm ≠ 0 := by
      intro h0; rw [h0, Nat.cast_zero, zero_mul] at hfinK; norm_num at hfinK
    exact_mod_cast Nat.pos_of_ne_zero hne0
  have hnormL_pos : (0 : ℝ) < ((Ideal.span (Set.range ![aL, bL])).absNorm : ℝ) := by
    rw [hnorm_pow]; push_cast; exact pow_pos hnorm_pos _
  refine mul_left_cancel₀ (ne_of_gt hnormL_pos) ?_
  calc
    ((Ideal.span (Set.range ![aL, bL])).absNorm : ℝ) * Height.mulHeight₁ (algebraMap K L x)
      = (∏ w : InfinitePlace L, (⨆ i : Fin 2, w (![(aL : L), (bL : L)] i)) ^ w.mult) *
          (((Ideal.span (Set.range ![aL, bL])).absNorm : ℝ) *
            ∏ᶠ u : FinitePlace L, ⨆ i : Fin 2, u (![(aL : L), (bL : L)] i)) := by
          rw [hL_eq]; ring
    _ = (∏ w : InfinitePlace L, (⨆ i : Fin 2, w (![(aL : L), (bL : L)] i)) ^ w.mult) := by
          rw [hfinL, mul_one]
    _ = ((∏ v : InfinitePlace K, (⨆ i : Fin 2, v (![(a : K), (b : K)] i)) ^ v.mult) * 1) ^
          (Module.finrank K L) := by rw [hinf_pow, mul_one]
    _ = ((∏ v : InfinitePlace K, (⨆ i : Fin 2, v (![(a : K), (b : K)] i)) ^ v.mult) *
          (((Ideal.span (Set.range ![a, b])).absNorm : ℝ) *
            ∏ᶠ u : FinitePlace K, ⨆ i : Fin 2, u (![(a : K), (b : K)] i))) ^
          (Module.finrank K L) := by rw [hfinK]
    _ = ((Ideal.span (Set.range ![a, b])).absNorm : ℝ) ^ (Module.finrank K L) *
          (Height.mulHeight₁ x) ^ (Module.finrank K L) := by
          rw [hK_eq, ← mul_pow]; congr 1; ring
    _ = ((Ideal.span (Set.range ![aL, bL])).absNorm : ℝ) *
          (Height.mulHeight₁ x) ^ (Module.finrank K L) := by
          rw [hnorm_pow]; push_cast; rfl

/-- **Exact Base-Change Scaling of Logarithmic Weil Height (`K ⊆ L`)**:
For every extension of algebraic number fields `K ⊆ L` and every `x : K`,
`Height.logHeight₁ (algebraMap K L x) = (Module.finrank K L : ℝ) * Height.logHeight₁ x`. -/
theorem logHeight₁_algebraMap {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (x : K) :
    Height.logHeight₁ (algebraMap K L x) = (Module.finrank K L : ℝ) * Height.logHeight₁ x := by
  rw [Height.logHeight₁_eq_log_mulHeight₁, mulHeight₁_algebraMap, Real.log_pow,
    Height.logHeight₁_eq_log_mulHeight₁]

/-- **Exact Base-Change Invariance of Absolute Logarithmic Weil Height (`K ⊆ L`)**:
For every extension of algebraic number fields `K ⊆ L` and every `x : K`,
`Height.logHeight₁ (algebraMap K L x) / [L : ℚ] = Height.logHeight₁ x / [K : ℚ]`. -/
theorem absoluteLogHeight_algebraMap {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (x : K) :
    Height.logHeight₁ (algebraMap K L x) / (Module.finrank ℚ L : ℝ) =
      Height.logHeight₁ x / (Module.finrank ℚ K : ℝ) := by
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have htower : (Module.finrank ℚ K : ℝ) * (Module.finrank K L : ℝ) = (Module.finrank ℚ L : ℝ) := by
    exact_mod_cast Module.finrank_mul_finrank ℚ K L
  have hdegK : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    have : 0 < Module.finrank ℚ K := Module.finrank_pos
    exact_mod_cast this
  have hdegKL : (0 : ℝ) < (Module.finrank K L : ℝ) := by
    have : 0 < Module.finrank K L := Module.finrank_pos
    exact_mod_cast this
  rw [logHeight₁_algebraMap, ← htower]
  field_simp [ne_of_gt hdegK, ne_of_gt hdegKL]

/-! ## Section 2: All-Genus Simultaneous Laurent / Point-Character Extraction -/

/-- Even/odd Laurent pole-order uniqueness: if `xL.order = -2` and `yL.order = -(2g + 1)`, then
`aeval xL P + aeval xL Q * yL = 0` in `E⸨X⸩` forces `P = 0` and `Q = 0`. -/
lemma even_odd_laurent_aeval_unique {E : Type*} [Field E] {g : ℕ}
    {xL yL : E⸨X⸩} (hx_ord : xL.order = -2)
    (hy_ne : yL ≠ 0) (hy_ord : yL.order = -((2 * g + 1 : ℕ) : ℤ))
    {P Q : E[X]} (hzero : Polynomial.aeval xL P + Polynomial.aeval xL Q * yL = 0) :
    P = 0 ∧ Q = 0 := by
  have hQ0 : Q = 0 := by
    by_contra hQ
    obtain ⟨hQe_ne, hQe_ord, _⟩ := aeval_order_neg_two hx_ord hQ
    have hQy_ne : Polynomial.aeval xL Q * yL ≠ 0 := mul_ne_zero hQe_ne hy_ne
    have hQy_ord : (Polynomial.aeval xL Q * yL).order =
        -(2 * (Q.natDegree : ℤ)) - ((2 * g + 1 : ℕ) : ℤ) := by
      rw [HahnSeries.order_mul_of_ne_zero
          (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hQe_ne)
            (HahnSeries.leadingCoeff_ne_zero.mpr hy_ne)),
        hQe_ord, hy_ord]
      ring
    by_cases hP0 : P = 0
    · rw [hP0, map_zero, zero_add] at hzero
      exact hQy_ne hzero
    · obtain ⟨_, hPe_ord, _⟩ := aeval_order_neg_two hx_ord hP0
      have heq : Polynomial.aeval xL P = -(Polynomial.aeval xL Q * yL) :=
        eq_neg_of_add_eq_zero_left hzero
      have hord_eq := congrArg HahnSeries.order heq
      rw [HahnSeries.order_neg, hPe_ord, hQy_ord] at hord_eq
      omega
  rw [hQ0, map_zero, zero_mul, add_zero] at hzero
  refine ⟨?_, hQ0⟩
  by_contra hP
  exact (aeval_order_neg_two hx_ord hP).1 hzero

/-- Every finitely supported combination `c : hyperellipticSubalgebra g a →₀ E` lifts to a single
polynomial pair `(P_c, Q_c) ∈ E[X] × E[X]` simultaneously representing `c.sum (fun u e => e • ι u)`
at `(ι xA, ι yA)` in `E⸨X⸩` and `c.sum (fun u e => e * algebraMap F E (φ u))` at
`(algebraMap F E x₀, algebraMap F E y₀)` in `E`. -/
lemma finsupp_hyperelliptic_simultaneous_representation
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    {g : ℕ} {a : Fin (2 * g + 1) → F}
    {x₀ y₀ : F} (hpt : y₀ ^ 2 = Polynomial.aeval x₀ (hyperellipticPoly g a))
    (ι : hyperellipticSubalgebra g a →ₐ[F] E⸨X⸩)
    (c : hyperellipticSubalgebra g a →₀ E) :
    let xA : hyperellipticSubalgebra g a := ⟨hyperellipticX g a, hyperellipticX_mem g a⟩
    let yA : hyperellipticSubalgebra g a := ⟨hyperellipticY g a, hyperellipticY_mem g a⟩
    ∃ P_c Q_c : E[X],
      (c.sum fun u e => e • ι u) =
        Polynomial.aeval (ι xA) P_c + Polynomial.aeval (ι xA) Q_c * ι yA ∧
      (c.sum fun u e => e * algebraMap F E (hyperellipticPointAlgHom hpt u)) =
        Polynomial.aeval (algebraMap F E x₀) P_c +
          Polynomial.aeval (algebraMap F E x₀) Q_c * algebraMap F E y₀ := by
  intro xA yA
  have halg_FE : ∀ r : F, algebraMap F E⸨X⸩ r = algebraMap E E⸨X⸩ (algebraMap F E r) := by
    intro r; ext m
    rw [algebraMap_laurent_coeff, algebraMap_laurent_self_coeff]
  have haeval_sub : ∀ R : F[X],
      (Polynomial.aeval xA R).1 = Polynomial.aeval (hyperellipticX g a) R := by
    intro R
    induction R using Polynomial.induction_on' with
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | monomial n r =>
        rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
        have hpow : (xA ^ n).1 = (hyperellipticX g a) ^ n := by
          induction n with
          | zero => rfl
          | succ m ih => change (xA ^ m).1 * xA.1 = _; rw [ih]; rfl
        change (algebraMap F F⸨X⸩ r) * (xA ^ n).1 = _
        rw [hpow]
  have hι_map : ∀ R : F[X],
      ι (Polynomial.aeval xA R) = Polynomial.aeval (ι xA) (R.map (algebraMap F E)) := by
    intro R
    induction R using Polynomial.induction_on' with
    | add p q ihp ihq => simp [Polynomial.map_add, map_add, ihp, ihq]
    | monomial n r =>
        rw [Polynomial.aeval_monomial, Polynomial.map_monomial, Polynomial.aeval_monomial,
          map_mul, AlgHom.commutes, map_pow, halg_FE r]
  have hφ_map : ∀ R : F[X],
      algebraMap F E (Polynomial.aeval x₀ R) =
        Polynomial.aeval (algebraMap F E x₀) (R.map (algebraMap F E)) := by
    intro R
    rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algebraMap_apply]
  induction c using Finsupp.induction with
  | zero =>
      exact ⟨0, 0, by simp, by simp⟩
  | @single_add u e c' hu he ih =>
      obtain ⟨P', Q', hL', hP_eval'⟩ := ih
      obtain ⟨Pu, Qu, hu_eq⟩ := u.2
      have hu_sub : u = Polynomial.aeval xA Pu + Polynomial.aeval xA Qu * yA := by
        apply Subtype.ext
        change u.1 = (Polynomial.aeval xA Pu).1 + (Polynomial.aeval xA Qu).1 * yA.1
        rw [haeval_sub Pu, haeval_sub Qu]
        exact hu_eq
      have hι_u :
          ι u = Polynomial.aeval (ι xA) (Pu.map (algebraMap F E)) +
            Polynomial.aeval (ι xA) (Qu.map (algebraMap F E)) * ι yA := by
        rw [hu_sub, map_add, map_mul, hι_map Pu, hι_map Qu]
      have hφ_u :
          algebraMap F E (hyperellipticPointAlgHom hpt u) =
            Polynomial.aeval (algebraMap F E x₀) (Pu.map (algebraMap F E)) +
              Polynomial.aeval (algebraMap F E x₀) (Qu.map (algebraMap F E)) * algebraMap F E y₀ := by
        rw [hyperellipticPointAlgHom_apply_aeval hpt Pu Qu u hu_eq, map_add, map_mul,
          hφ_map Pu, hφ_map Qu]
      refine ⟨Polynomial.C e * Pu.map (algebraMap F E) + P',
        Polynomial.C e * Qu.map (algebraMap F E) + Q', ?_, ?_⟩
      · rw [Finsupp.sum_add_index' (fun u => zero_smul E (ι u))
            (fun u b₁ b₂ => add_smul b₁ b₂ (ι u)),
          Finsupp.sum_single_index (zero_smul E (ι u)), hL',
          laurent_smul_eq_algebraMap_mul, hι_u]
        simp only [map_add, map_mul, Polynomial.aeval_C]
        ring
      · rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ b₁ b₂ => add_mul b₁ b₂ _),
          Finsupp.sum_single_index (zero_mul _), hP_eval', hφ_u]
        simp only [map_add, map_mul, Polynomial.aeval_C, Algebra.algebraMap_self_apply]
        ring

private lemma abv_natCast_le_self {E : Type*} [Field E] (v : AbsoluteValue E ℝ) (n : ℕ) :
    v (n : E) ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
      push_cast
      refine (v.add_le (m : E) 1).trans ?_
      rw [v.map_one]
      linarith

private lemma nonarchimedean_abv_natCast_le_one {E : Type*} [Field E] {v : AbsoluteValue E ℝ}
    (hna : IsNonarchimedean v) (n : ℕ) :
    v (n : E) ≤ 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
      push_cast
      refine (hna (m : E) 1).trans (max_le ih ?_)
      rw [v.map_one]

private lemma finsupp_sum_mem_span_range_local {F E : Type*} [Field F] [Field E] [Algebra F E]
    {A : Subalgebra F F⸨X⸩} (ι : A →ₐ[F] E⸨X⸩) (c : A →₀ E) :
    (c.sum fun a e => e • ι a) ∈ Submodule.span E (Set.range ι) := by
  rw [Finsupp.sum]
  exact Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

universe u₁ u₂ in
/-- **Genus-Uniform Hyperelliptic Marked-Point Valuation Theorem**:
For every genus `g ≥ 1`, there exist a positive integer `M_pt ≥ 1` and a constant `C_pt ≥ 1`
depending **only on `g`** such that for every char-0 extension `E / F`, every `a : Fin (2g + 1) → F`,
every affine point `(x₀, y₀) ∈ F × F` satisfying `hpt : y₀ ^ 2 = aeval x₀ (hyperellipticPoly g a)`,
every absolute value `v` on `E`, and every `FormalIsMarkedDisc g ![hyperellipticPointAlgHom hpt] v ι μ`
witness on `hyperellipticSubalgebra g a`,
`v ((M_pt : E) * algebraMap F E (x₀ + hypTranslationShift g a)) * (v μ)^2` is bounded by `1` at
every nonarchimedean place and by `C_pt` at every place. -/
theorem exists_genus_uniform_hyperelliptic_marked_point_bounds {g : ℕ} (hg : 1 ≤ g) :
    ∃ (M_pt : ℕ) (_hM : 1 ≤ M_pt) (C_pt : ℝ),
      1 ≤ C_pt ∧
      ∀ {F : Type u₁} {E : Type u₂} [Field F] [CharZero F] [Field E] [CharZero E] [Algebra F E]
        (a : Fin (2 * g + 1) → F) {x₀ y₀ : F}
        (hpt : y₀ ^ 2 = Polynomial.aeval x₀ (hyperellipticPoly g a))
        (v : AbsoluteValue E ℝ)
        (ι : hyperellipticSubalgebra g a →ₐ[F] E⸨X⸩) (μ : E),
        FormalIsMarkedDisc g ![hyperellipticPointAlgHom hpt] v ι μ →
        (IsNonarchimedean v →
          v ((M_pt : E) * algebraMap F E (x₀ + hypTranslationShift g a)) * v μ ^ 2 ≤ 1) ∧
        v ((M_pt : E) * algebraMap F E (x₀ + hypTranslationShift g a)) * v μ ^ 2 ≤ C_pt := by
  have hr_bound : ∀ k : Fin g,
      ∃ (M : ℕ) (_hM : 1 ≤ M) (C : ℝ),
        1 ≤ C ∧
        ∀ (E' : Type u₂) [Field E'] [Algebra ℚ E'] (abv : AbsoluteValue E' ℝ)
          (v_pt : HypParam g → E'),
          (IsNonarchimedean abv →
            (∀ idx : HypCoeffIdx g, abv (MvPolynomial.aeval v_pt (hypCharCoeff g idx)) ≤ 1) →
            abv ((M : E') * v_pt (Sum.inr (Sum.inl k))) ≤ 1) ∧
          ((∀ idx : HypCoeffIdx g,
              abv (MvPolynomial.aeval v_pt (hypCharCoeff g idx)) ≤ hypCharArchBound g) →
            abv ((M : E') * v_pt (Sum.inr (Sum.inl k))) ≤ C) := by
    intro k
    obtain ⟨M, hM, archCap, harch_ge1, hmaster⟩ :=
      exists_nat_mul_and_archCap_of_posWeight_zeroLocus_origin
        (hypParamWeight g) (hypParamWeight_pos g)
        (hypCharCoeffWeight g) (hypCharCoeffWeight_pos g)
        (hypCharCoeff g) (hypCharCoeff_isWeightedHomogeneous hg)
        (hypCharCoeff_zeroLocus_eq_zero hg)
        (MvPolynomial.X (Sum.inr (Sum.inl k)))
    refine ⟨M, hM, archCap (hypCharArchBound g), harch_ge1 _, ?_⟩
    intro E' _ _ abv v_pt
    obtain ⟨hna, harch⟩ := hmaster (E := E') abv v_pt
    rw [MvPolynomial.aeval_X] at hna harch
    exact ⟨hna, harch (hypCharArchBound g)⟩
  let M_k : Fin g → ℕ := fun k => Classical.choose (hr_bound k)
  have hMk_pos : ∀ k : Fin g, 1 ≤ M_k k :=
    fun k => Classical.choose (Classical.choose_spec (hr_bound k))
  let C_k : Fin g → ℝ :=
    fun k => Classical.choose (Classical.choose_spec (Classical.choose_spec (hr_bound k)))
  have hCk_spec : ∀ k : Fin g,
      1 ≤ C_k k ∧
      ∀ (E' : Type u₂) [Field E'] [Algebra ℚ E'] (abv : AbsoluteValue E' ℝ)
        (v_pt : HypParam g → E'),
        (IsNonarchimedean abv →
          (∀ idx : HypCoeffIdx g, abv (MvPolynomial.aeval v_pt (hypCharCoeff g idx)) ≤ 1) →
          abv ((M_k k : E') * v_pt (Sum.inr (Sum.inl k))) ≤ 1) ∧
        ((∀ idx : HypCoeffIdx g,
            abv (MvPolynomial.aeval v_pt (hypCharCoeff g idx)) ≤ hypCharArchBound g) →
          abv ((M_k k : E') * v_pt (Sum.inr (Sum.inl k))) ≤ C_k k) :=
    fun k => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hr_bound k)))
  let M_pt : ℕ := ∏ k : Fin g, M_k k
  have hM_pt_pos : 1 ≤ M_pt := Finset.one_le_prod fun k _ => hMk_pos k
  let Q_k : Fin g → ℕ := fun k =>
    M_pt ^ (g - (k : ℕ) - 1) * ∏ j ∈ Finset.univ.erase k, M_k j
  have hQ_mul : ∀ k : Fin g, M_pt ^ (g - (k : ℕ)) = Q_k k * M_k k := by
    intro k
    have hk_lt : (k : ℕ) < g := k.2
    have hexp : g - (k : ℕ) = (g - (k : ℕ) - 1) + 1 := by omega
    rw [hexp, pow_succ]
    dsimp [Q_k, M_pt]
    rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
  let C_pt : ℝ := 1 + ∑ k : Fin g, ((Q_k k : ℝ) * C_k k + ((M_pt ^ g : ℕ) : ℝ))
  have hC_pt_ge1 : 1 ≤ C_pt := by
    dsimp [C_pt]
    have hsum_nn : 0 ≤ ∑ k : Fin g, ((Q_k k : ℝ) * C_k k + ((M_pt ^ g : ℕ) : ℝ)) :=
      Finset.sum_nonneg fun k _ =>
        add_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one (hCk_spec k).1))
          (Nat.cast_nonneg _)
    linarith
  refine ⟨M_pt, hM_pt_pos, C_pt, hC_pt_ge1, ?_⟩
  intro F E _ _ _ _ _ a x₀ y₀ hpt v ι μ hM
  have hk2g : 2 * g ∈ Set.Icc (2 * g) (4 * g) := ⟨le_rfl, by omega⟩
  have hk2g1 : 2 * g + 1 ∈ Set.Icc (2 * g) (4 * g) := ⟨by omega, by omega⟩
  obtain ⟨c₂g, f₂g, hf₂g_sum, hf₂g_ord, hf₂g_lc, hf₂g_le, hval₀_le⟩ := hM.2.2 (2 * g) hk2g
  obtain ⟨c₂g1, f₂g1, hf₂g1_sum, hf₂g1_ord, hf₂g1_lc, hf₂g1_le, _⟩ := hM.2.2 (2 * g + 1) hk2g1
  have hf₂g_mem : f₂g ∈ Submodule.span E (Set.range ι) := by
    rw [hf₂g_sum]; exact finsupp_sum_mem_span_range_local ι c₂g
  have hf₂g1_mem : f₂g1 ∈ Submodule.span E (Set.range ι) := by
    rw [hf₂g1_sum]; exact finsupp_sum_mem_span_range_local ι c₂g1
  obtain ⟨rT, sT, hf₂g_aeval, hna_char, harch_char⟩ :=
    formalIsDisc_hyperelliptic_local_extraction hg a v ι hM.1 hM.2.1
      hf₂g_mem hf₂g_ord hf₂g_lc hf₂g_le hf₂g1_mem hf₂g1_ord hf₂g1_lc hf₂g1_le
  -- Identify `val₀ = c₂g.sum (fun u e => e * algebraMap F E (φ u))` via simultaneous evaluation.
  let xA : hyperellipticSubalgebra g a := ⟨hyperellipticX g a, hyperellipticX_mem g a⟩
  let yA : hyperellipticSubalgebra g a := ⟨hyperellipticY g a, hyperellipticY_mem g a⟩
  obtain ⟨P_c, Q_c, hL_c, hP_c⟩ :=
    finsupp_hyperelliptic_simultaneous_representation hpt ι c₂g
  let shiftE : E := μ ^ 2 * algebraMap F E (hypTranslationShift g a)
  let L_tr : E[X] := Polynomial.C (μ ^ 2) * Polynomial.X + Polynomial.C shiftE
  have hLtr_laurent : Polynomial.aeval (ι xA) L_tr = hypTranslatedLaurentU g a ι μ := by
    dsimp [L_tr, hypTranslatedLaurentU, shiftE]
    rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C]
  have hf₂g_comp : f₂g = Polynomial.aeval (ι xA) ((monicAPolyR g rT).comp L_tr) := by
    rw [hf₂g_aeval, Polynomial.aeval_comp, hLtr_laurent]
  obtain ⟨_, hx_ord, _⟩ := hyperellipticX_order_and_leadingCoeff g a
  obtain ⟨_, hy_ord, hy_lc⟩ := hyperellipticY_order_and_leadingCoeff g a
  have hιx_ord : (ι xA).order = -2 := (hM.2.1 xA).1.trans hx_ord
  have hιy_ord : (ι yA).order = -((2 * g + 1 : ℕ) : ℤ) := (hM.2.1 yA).1.trans hy_ord
  have hιy_lc : (ι yA).leadingCoeff ≠ 0 := by
    rw [(hM.2.1 yA).2, hy_lc, map_one, mul_one]
    exact zpow_ne_zero _ hM.1
  have hιy_ne : ι yA ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mp hιy_lc
  have hdiff_zero :
      Polynomial.aeval (ι xA) (P_c - (monicAPolyR g rT).comp L_tr) +
        Polynomial.aeval (ι xA) Q_c * ι yA = 0 := by
    rw [map_sub]
    have heq_f : Polynomial.aeval (ι xA) P_c + Polynomial.aeval (ι xA) Q_c * ι yA =
        Polynomial.aeval (ι xA) ((monicAPolyR g rT).comp L_tr) := by
      rw [← hL_c, ← hf₂g_sum, hf₂g_comp]
    linear_combination heq_f
  obtain ⟨hP_sub, hQ_zero⟩ :=
    even_odd_laurent_aeval_unique hιx_ord hιy_ne hιy_ord hdiff_zero
  have hPc_eq : P_c = (monicAPolyR g rT).comp L_tr := sub_eq_zero.mp hP_sub
  let val₀ : E := c₂g.sum fun u e => e * algebraMap F E (hyperellipticPointAlgHom hpt u)
  have hv_val₀ : v val₀ ≤ 1 := by
    simpa [val₀] using hval₀_le 0
  let ξ₀ : F := x₀ + hypTranslationShift g a
  let w_pt : E := μ ^ 2 * algebraMap F E ξ₀
  have hval₀_eq : val₀ = Polynomial.aeval w_pt (monicAPolyR g rT) := by
    change c₂g.sum (fun u e => e * algebraMap F E (hyperellipticPointAlgHom hpt u)) = _
    rw [hP_c, hQ_zero, map_zero, zero_mul, add_zero, hPc_eq, Polynomial.aeval_comp]
    congr 2
    change Polynomial.aeval (algebraMap F E x₀)
        (Polynomial.C (μ ^ 2) * Polynomial.X + Polynomial.C shiftE) =
      μ ^ 2 * algebraMap F E (x₀ + hypTranslationShift g a)
    rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_self_apply, Algebra.algebraMap_self_apply]
    dsimp [shiftE]
    rw [map_add]
    ring
  have hval₀_expand : val₀ = w_pt ^ g + ∑ k : Fin g, rT k * w_pt ^ (k : ℕ) := by
    rw [hval₀_eq]
    unfold monicAPolyR
    rw [map_add, map_pow, Polynomial.aeval_X, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.algebraMap_self_apply]
  -- Monic degree-`g` relation for `z_pt = (M_pt : E) * w_pt`:
  let z_pt : E := (M_pt : E) * w_pt
  let k₀ : Fin g := ⟨0, hg⟩
  let b : Fin g → E := fun k =>
    (M_pt : E) ^ (g - (k : ℕ)) * rT k - if k = k₀ then (M_pt : E) ^ g * val₀ else 0
  have hz_rel : z_pt ^ g + ∑ k : Fin g, b k * z_pt ^ (k : ℕ) = 0 := by
    have hsum_b :
        (∑ k : Fin g, b k * z_pt ^ (k : ℕ)) =
          (∑ k : Fin g, ((M_pt : E) ^ (g - (k : ℕ)) * rT k) * z_pt ^ (k : ℕ)) -
            ∑ k : Fin g, (if k = k₀ then (M_pt : E) ^ g * val₀ else 0) * z_pt ^ (k : ℕ) := by
      simp only [b, sub_mul, Finset.sum_sub_distrib]
    have hterm1 :
        (∑ k : Fin g, ((M_pt : E) ^ (g - (k : ℕ)) * rT k) * z_pt ^ (k : ℕ)) =
          (M_pt : E) ^ g * ∑ k : Fin g, rT k * w_pt ^ (k : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [z_pt]
      rw [mul_pow]
      have hexp : g - (k : ℕ) + (k : ℕ) = g := Nat.sub_add_cancel (le_of_lt k.2)
      calc
        ((M_pt : E) ^ (g - (k : ℕ)) * rT k) * ((M_pt : E) ^ (k : ℕ) * w_pt ^ (k : ℕ))
            = ((M_pt : E) ^ (g - (k : ℕ)) * (M_pt : E) ^ (k : ℕ)) * (rT k * w_pt ^ (k : ℕ)) := by
              ring
        _ = (M_pt : E) ^ g * (rT k * w_pt ^ (k : ℕ)) := by rw [← pow_add, hexp]
    have hterm2 :
        (∑ k : Fin g, (if k = k₀ then (M_pt : E) ^ g * val₀ else 0) * z_pt ^ (k : ℕ)) =
          (M_pt : E) ^ g * val₀ := by
      rw [Finset.sum_eq_single k₀]
      · simp [k₀]
      · intro k _ hk; simp [hk]
      · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
    rw [hsum_b, hterm1, hterm2]
    dsimp [z_pt]
    rw [mul_pow, hval₀_expand]
    ring
  obtain ⟨hroot_na, hroot_arch⟩ := abv_root_of_monic_relation_le v hg hz_rel
  let v_pt := hypParamPack (hypScaledDepressedCoeffs g a μ) rT sT
  have hv_pt_r : ∀ k : Fin g, v_pt (Sum.inr (Sum.inl k)) = rT k := fun _ => rfl
  have hbk_factor : ∀ k : Fin g,
      (M_pt : E) ^ (g - (k : ℕ)) * rT k = (Q_k k : E) * ((M_k k : E) * rT k) := by
    intro k
    have hcast : ((M_pt ^ (g - (k : ℕ)) : ℕ) : E) = ((Q_k k * M_k k : ℕ) : E) :=
      congrArg Nat.cast (hQ_mul k)
    push_cast at hcast
    rw [hcast, mul_assoc]
  have hz_abv_eq :
      v z_pt = v ((M_pt : E) * algebraMap F E (x₀ + hypTranslationShift g a)) * v μ ^ 2 := by
    have hz_eq : z_pt = ((M_pt : E) * algebraMap F E (x₀ + hypTranslationShift g a)) * μ ^ 2 := by
      dsimp [z_pt, w_pt, ξ₀]; ring
    rw [hz_eq, v.map_mul, map_pow]
  rw [← hz_abv_eq]
  refine ⟨fun hna => hroot_na hna fun k => ?_, hroot_arch.trans ?_⟩
  · -- Nonarchimedean bound `v (b k) ≤ 1` for every `k : Fin g`:
    have hna_sub : ∀ x y : E, v (x - y) ≤ max (v x) (v y) := fun x y => by
      rw [sub_eq_add_neg, ← v.map_neg y]; exact hna x (-y)
    dsimp [b]
    refine (hna_sub _ _).trans (max_le ?_ ?_)
    · rw [hbk_factor k, v.map_mul]
      have h1 : v (Q_k k : E) ≤ 1 := nonarchimedean_abv_natCast_le_one hna (Q_k k)
      have h2 : v ((M_k k : E) * rT k) ≤ 1 := by
        rw [← hv_pt_r k]
        exact ((hCk_spec k).2 E v v_pt).1 hna (hna_char hna)
      exact (mul_le_mul h1 h2 (v.nonneg _) zero_le_one).trans (by norm_num)
    · split_ifs
      · rw [v.map_mul]
        have h1 : v ((M_pt : E) ^ g) ≤ 1 := by
          rw [← Nat.cast_pow]; exact nonarchimedean_abv_natCast_le_one hna (M_pt ^ g)
        exact (mul_le_mul h1 hv_val₀ (v.nonneg _) zero_le_one).trans (by norm_num)
      · rw [v.map_zero]; exact zero_le_one
  · -- General / archimedean bound `1 + ∑ k, v (b k) ≤ C_pt`:
    dsimp [C_pt]
    refine add_le_add_right (Finset.sum_le_sum fun k _ => ?_) 1
    have habv_sub : ∀ x y : E, v (x - y) ≤ v x + v y := fun x y => by
      rw [sub_eq_add_neg, ← v.map_neg y]; exact v.add_le x (-y)
    dsimp [b]
    refine (habv_sub _ _).trans (add_le_add ?_ ?_)
    · rw [hbk_factor k, v.map_mul]
      have h1 : v (Q_k k : E) ≤ (Q_k k : ℝ) := abv_natCast_le_self v (Q_k k)
      have h2 : v ((M_k k : E) * rT k) ≤ C_k k := by
        rw [← hv_pt_r k]
        exact ((hCk_spec k).2 E v v_pt).2 harch_char
      exact mul_le_mul h1 h2 (v.nonneg _) (Nat.cast_nonneg _)
    · split_ifs
      · rw [v.map_mul, ← Nat.cast_pow]
        have h1 : v ((M_pt ^ g : ℕ) : E) ≤ ((M_pt ^ g : ℕ) : ℝ) :=
          abv_natCast_le_self v (M_pt ^ g)
        calc
          v ((M_pt ^ g : ℕ) : E) * v val₀
              ≤ ((M_pt ^ g : ℕ) : ℝ) * 1 :=
                mul_le_mul h1 hv_val₀ (v.nonneg _) (Nat.cast_nonneg _)
          _ = ((M_pt ^ g : ℕ) : ℝ) := mul_one _
      · rw [v.map_zero]; exact Nat.cast_nonneg _

/-! ## Section 3: All-Genus Smooth-Point Restoration Without `Squarefree` (`g ≥ 1`) -/

private lemma hyperellipticSubalgebra_nonconst {F : Type*} [Field F]
    (g : ℕ) (a : Fin (2 * g + 1) → F) :
    ∃ u ∈ hyperellipticSubalgebra g a, u.order < 0 := by
  refine ⟨hyperellipticX g a, hyperellipticX_mem g a, ?_⟩
  rw [(hyperellipticX_order_and_leadingCoeff g a).2.1]
  norm_num

/-- **All-Genus Shifted-Nonzero Point Lower Bound Without `Squarefree`**:
For every genus `g ≥ 1`, there exists an explicit nonnegative constant `C_pt_g ≥ 0` depending
**only on `g`** such that on **any** odd-degree Weierstrass curve `hyperellipticPoly g a` over any
number field `F` — including singular models where `hyperellipticPoly g a` is not squarefree — at
every `F`-rational affine point `(x₀, y₀)` with `x₀ + hypTranslationShift g a ≠ 0`, every `h : ℝ`
satisfying `FormalDivisorHeightLe g (characterIdeal (hyperellipticPointAlgHom hpt)) h` obeys
`-(Module.finrank ℚ F : ℝ) * C_pt_g ≤ h`. -/
theorem allGenus_hyperelliptic_shiftedNonzero_formalDivisorHeightLe_lower_bound
    {g : ℕ} (hg : 1 ≤ g) :
    ∃ C_pt_g : ℝ, 0 ≤ C_pt_g ∧
      ∀ {F : Type} [Field F] [NumberField F]
        (a : Fin (2 * g + 1) → F) {x₀ y₀ : F}
        (hpt : y₀ ^ 2 = Polynomial.aeval x₀ (hyperellipticPoly g a)),
        x₀ + hypTranslationShift g a ≠ 0 →
        ∀ h : ℝ,
          FormalDivisorHeightLe g (characterIdeal (hyperellipticPointAlgHom hpt)) h →
          -(Module.finrank ℚ F : ℝ) * C_pt_g ≤ h := by
  obtain ⟨M_pt, hM_pos, C_pt, hC_ge1, hpt_bounds⟩ :=
    exists_genus_uniform_hyperelliptic_marked_point_bounds hg
  refine ⟨Real.log C_pt / 2, div_nonneg (Real.log_nonneg hC_ge1) (by norm_num), ?_⟩
  intro F _ _ a x₀ y₀ hpt hξ_ne h hD
  have hMarked : FormalMarkedHeightLe g ![hyperellipticPointAlgHom hpt] h :=
    (formalDivisorHeightLe_characterIdeal_iff_formalMarkedHeightLe g
      (hyperellipticPointAlgHom hpt) (hyperellipticSubalgebra_nonconst g a) h).mp hD
  rcases hMarked with ⟨E, hFE, hNFE, hAlg, μ, ν, harch, hnonarch, hfin_ν, hsum_le⟩
  let : Field E := hFE
  have : NumberField E := hNFE
  let : Algebra F E := hAlg
  let zE : E := (M_pt : E) * algebraMap F E (x₀ + hypTranslationShift g a)
  have hzE_ne : zE ≠ 0 := by
    refine mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) ?_
    exact fun h0 => hξ_ne ((algebraMap F E).injective (h0.trans (map_zero _).symm))
  have harch_pt : ∀ v : InfinitePlace E,
      Real.log (v zE) + 2 * Real.log (v (μ v)) ≤ Real.log C_pt := by
    intro v
    obtain ⟨ι, hM⟩ := harch v
    have hle := (hpt_bounds a hpt v.1 ι (μ v) hM).2
    change v zE * v (μ v) ^ 2 ≤ C_pt at hle
    have hvz : 0 < v zE := InfinitePlace.pos_iff.mpr hzE_ne
    have hvμ : 0 < v (μ v) := InfinitePlace.pos_iff.mpr hM.1
    have hlog := Real.log_le_log (mul_pos hvz (pow_pos hvμ 2)) hle
    rw [Real.log_mul (ne_of_gt hvz) (ne_of_gt (pow_pos hvμ 2)), Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hnonarch_pt : ∀ w : FinitePlace E,
      Real.log (w zE) + 2 * Real.log (w (ν w)) ≤ 0 := by
    intro w
    obtain ⟨ι, hM⟩ := hnonarch w
    have hle := (hpt_bounds a hpt w.1 ι (ν w) hM).1 (FinitePlace.add_le w)
    change w zE * w (ν w) ^ 2 ≤ 1 at hle
    have hwz : 0 < w zE := w.1.pos hzE_ne
    have hwν : 0 < w (ν w) := w.1.pos hM.1
    have hlog := Real.log_le_log (mul_pos hwz (pow_pos hwν 2)) hle
    rw [Real.log_one, Real.log_mul (ne_of_gt hwz) (ne_of_gt (pow_pos hwν 2)),
      Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have harch_sum :
      (∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v zE)) +
        2 * (∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v (μ v))) ≤
      (Module.finrank ℚ E : ℝ) * Real.log C_pt := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun (v : InfinitePlace E) _ =>
      mul_le_mul_of_nonneg_left (harch_pt v) (Nat.cast_nonneg v.mult)
    have hmult : (∑ v : InfinitePlace E, (v.mult : ℝ)) = (Module.finrank ℚ E : ℝ) := by
      exact_mod_cast NumberField.InfinitePlace.sum_mult_eq (K := E)
    simp only [mul_add, mul_left_comm _ (2 : ℝ), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, hmult] at hsum
    exact hsum
  have hsupp_z : (Function.support fun w : FinitePlace E => Real.log (w zE)).Finite := by
    refine (FinitePlace.hasFiniteMulSupport hzE_ne).subset fun w hw => ?_
    rw [Function.mem_support] at hw
    rw [Function.mem_mulSupport]
    exact fun h1 => hw (by rw [h1, Real.log_one])
  have hsupp_ν : (Function.support fun w : FinitePlace E => Real.log (w (ν w))).Finite := by
    refine hfin_ν.subset fun w hw => ?_
    rw [Function.mem_support] at hw
    simp only [Set.mem_ofPred_eq]
    exact fun h1 => hw (by rw [h1, Real.log_one])
  let U : Finset (FinitePlace E) := hsupp_z.toFinset ∪ hsupp_ν.toFinset
  have hfinsum_z : (∑ᶠ w : FinitePlace E, Real.log (w zE)) = ∑ w ∈ U, Real.log (w zE) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by
      simp only [U, Finset.coe_union, Set.mem_union]
      exact Or.inl ((hsupp_z.mem_toFinset).mpr hw)
  have hfinsum_ν : (∑ᶠ w : FinitePlace E, Real.log (w (ν w))) = ∑ w ∈ U, Real.log (w (ν w)) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by
      simp only [U, Finset.coe_union, Set.mem_union]
      exact Or.inr ((hsupp_ν.mem_toFinset).mpr hw)
  have hnonarch_sum :
      (∑ᶠ w : FinitePlace E, Real.log (w zE)) +
        2 * (∑ᶠ w : FinitePlace E, Real.log (w (ν w))) ≤ 0 := by
    rw [hfinsum_z, hfinsum_ν, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_nonpos fun w _ => hnonarch_pt w
  have hpf_z := log_product_formula_sum_eq_zero hzE_ne
  have htot :
      -(Module.finrank ℚ E : ℝ) * Real.log C_pt ≤ 2 * ((Module.finrank F E : ℝ) * h) := by
    linarith
  have htower : (Module.finrank ℚ F : ℝ) * (Module.finrank F E : ℝ) = (Module.finrank ℚ E : ℝ) := by
    exact_mod_cast Module.finrank_mul_finrank ℚ F E
  have hdegFE_pos : (0 : ℝ) < (Module.finrank F E : ℝ) := by
    have : 0 < Module.finrank F E := Module.finrank_pos
    exact_mod_cast this
  rw [← htower] at htot
  have hcancel : -(Module.finrank ℚ F : ℝ) * Real.log C_pt ≤ 2 * h := by
    nlinarith
  linarith

/-- **All-Genus Smooth-Point Restoration on the Singular `(2, 2g + 1)` Curve `y^2 = x^(2g + 1)`**:
For **every** genus `g ≥ 1`, **every** number field `F`, and **every** non-singular affine point
`(x₀, y₀)` (`x₀ ≠ 0`) on `hyperellipticSubalgebra g 0` (`y^2 = x^(2g + 1)`),
`{h : ℝ | FormalDivisorHeightLe g (characterIdeal (hyperellipticPointAlgHom hpt)) h}` is bounded
below (`BddBelow`), establishing the point-by-point smooth-vs.-singular dichotomy across **all**
genera `g ≥ 1` (contrasting with `hyperellipticZero_singularOrigin_not_bddBelow` at `(0, 0)`). -/
theorem hyperellipticZero_smoothPoint_bddBelow
    {F : Type} [Field F] [NumberField F] {g : ℕ} (hg : 1 ≤ g)
    {x₀ y₀ : F}
    (hpt : y₀ ^ 2 = Polynomial.aeval x₀ (hyperellipticPoly g (0 : Fin (2 * g + 1) → F)))
    (hx₀ : x₀ ≠ 0) :
    BddBelow
      {h : ℝ | FormalDivisorHeightLe g (characterIdeal (hyperellipticPointAlgHom hpt)) h} := by
  obtain ⟨C_pt_g, _, hbound⟩ :=
    allGenus_hyperelliptic_shiftedNonzero_formalDivisorHeightLe_lower_bound hg
  have hshift0 : hypTranslationShift g (0 : Fin (2 * g + 1) → F) = 0 := by
    simp [hypTranslationShift]
  refine ⟨-(Module.finrank ℚ F : ℝ) * C_pt_g, fun h hh => hbound 0 hpt ?_ h hh⟩
  rwa [hshift0, add_zero]

/-! ## Section 4: Extension-Free All-Genus `WeilOfDiscs` and Northcott Finiteness -/

private lemma posLog_eq_log_max_one_local {x : ℝ} (hx : 0 ≤ x) :
    Real.posLog x = Real.log (max 1 x) := by
  rw [Real.posLog_def]
  change max (0 : ℝ) (Real.log x) = Real.log (max 1 x)
  by_cases hx1 : 1 ≤ x
  · rw [max_eq_right hx1, max_eq_right (Real.log_nonneg hx1)]
  · push Not at hx1
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      rw [max_eq_left (le_of_lt hx1), Real.log_one, max_eq_left (le_of_lt (Real.log_neg hpos hx1))]

/-- **Extension-Free All-Genus Smooth Hyperelliptic `WeilOfDiscs` Point-Height Inequality over
Arbitrary Number Fields `F`**:
For every genus `g ≥ 1`, every algebraic number field `F`, and every coefficient tuple
`a : Fin (2 * g + 1) → F` with `Squarefree (hyperellipticPoly g a)`, there exists a curve-dependent
constant `c : ℝ` (depending only on `g`, `F`, and `a`, and completely independent of any formal-disc
witness extension `E / F`) such that for every `F`-rational affine point `(x₀, y₀) ∈ F × F`
satisfying `hpt : y₀ ^ 2 = Polynomial.aeval x₀ (hyperellipticPoly g a)` and every `h : ℝ`:
`FormalDivisorHeightLe g (characterIdeal (hyperellipticPointAlgHom hpt)) h → (1 / 2 : ℝ) * Height.logHeight₁ x₀ ≤ h + c`. -/
theorem allGenus_smooth_hyperelliptic_weilOfDiscs_numberField
    {F : Type} [Field F] [NumberField F] {g : ℕ} (hg : 1 ≤ g)
    (a : Fin (2 * g + 1) → F) (hsq : Squarefree (hyperellipticPoly g a)) :
    ∃ c : ℝ, ∀ (x₀ y₀ : F)
      (hpt : y₀ ^ 2 = Polynomial.aeval x₀ (hyperellipticPoly g a)) (h : ℝ),
      FormalDivisorHeightLe g (characterIdeal (hyperellipticPointAlgHom hpt)) h →
        (1 / 2 : ℝ) * Height.logHeight₁ x₀ ≤ h + c := by
  obtain ⟨M_Δ, hMΔ_pos, C_Δ, hCΔ_ge1, hres_bounds⟩ :=
    exists_genus_uniform_hyperelliptic_resultant_bounds hg
  obtain ⟨M_pt, hMpt_pos, C_pt, hCpt_ge1, hpt_bounds⟩ :=
    exists_genus_uniform_hyperelliptic_marked_point_bounds hg
  let K_exp : ℕ := 2 * g * (2 * g + 1)
  let N_exp : ℕ := 4 * g * (2 * g + 1)
  have hN_eq : N_exp = 2 * K_exp := by dsimp [N_exp, K_exp]; ring
  have hK_pos : (0 : ℝ) < (K_exp : ℝ) := by
    have : 0 < 2 * g * (2 * g + 1) := by positivity
    exact_mod_cast this
  have hN_pos : (0 : ℝ) < (N_exp : ℝ) := by
    have : 0 < 4 * g * (2 * g + 1) := by positivity
    exact_mod_cast this
  let C_all : ℝ := max C_Δ (C_pt ^ K_exp)
  have hCall_ge1 : 1 ≤ C_all := le_trans hCΔ_ge1 (le_max_left _ _)
  let ηF : F :=
    (M_Δ : F) * ((hyperellipticPoly g a).resultant (hyperellipticPoly g a).derivative)
  have hΔ_ne : (hyperellipticPoly g a).resultant (hyperellipticPoly g a).derivative ≠ 0 :=
    hyperellipticPoly_resultant_deriv_ne_zero hsq
  have hηF_ne : ηF ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hΔ_ne
  let c : ℝ :=
    (Height.logHeight₁ ηF + (Module.finrank ℚ F : ℝ) * Real.log C_all) / (N_exp : ℝ) +
      (1 / 2 : ℝ) * (Height.logHeight₁ (M_pt : F) +
        (Module.finrank ℚ F : ℝ) * Real.log 2 +
        Height.logHeight₁ (hypTranslationShift g a))
  refine ⟨c, ?_⟩
  intro x₀ y₀ hpt h hD
  have hMarked : FormalMarkedHeightLe g ![hyperellipticPointAlgHom hpt] h :=
    (formalDivisorHeightLe_characterIdeal_iff_formalMarkedHeightLe g
      (hyperellipticPointAlgHom hpt) (hyperellipticSubalgebra_nonconst g a) h).mp hD
  rcases hMarked with ⟨E, hFE, hNFE, hAlg, μ, ν, harch, hnonarch, hfin_ν, hsum_le⟩
  let : Field E := hFE
  have : NumberField E := hNFE
  let : Algebra F E := hAlg
  let ξ₀ : F := x₀ + hypTranslationShift g a
  let zF : F := (M_pt : F) * ξ₀
  let qF : F := zF ^ K_exp / ηF
  let ηE : E := algebraMap F E ηF
  let uE : E := algebraMap F E (zF ^ K_exp)
  let qE : E := algebraMap F E qF
  have hηE_ne : ηE ≠ 0 :=
    fun h0 => hηF_ne ((algebraMap F E).injective (h0.trans (map_zero _).symm))
  have hηE_def : ηE =
      (M_Δ : E) * algebraMap F E
        ((hyperellipticPoly g a).resultant (hyperellipticPoly g a).derivative) := by
    dsimp [ηE, ηF]; rw [map_mul, map_natCast]
  have huE_def : uE = ((M_pt : E) * algebraMap F E ξ₀) ^ K_exp := by
    dsimp [uE, zF]; rw [map_pow, map_mul, map_natCast]
  have hqE_div : qE = uE / ηE := by
    dsimp [qE, qF, uE, ηE]; rw [map_div₀]
  have harch_pt : ∀ v : InfinitePlace E,
      Real.posLog (v qE) + Real.log (v ηE) + (N_exp : ℝ) * Real.log (v (μ v)) ≤
        Real.log C_all := by
    intro v
    obtain ⟨ι, hM⟩ := harch v
    have hdisc : FormalIsDisc g v.1 ι (μ v) := formalIsMarkedDisc_imp_formalIsDisc hM
    have hη_le : v ηE * v (μ v) ^ N_exp ≤ C_all := by
      rw [hηE_def]
      exact ((hres_bounds a v.1 ι (μ v) hdisc).2).trans (le_max_left _ _)
    have hz_le := (hpt_bounds a hpt v.1 ι (μ v) hM).2
    have hu_le : v uE * v (μ v) ^ N_exp ≤ C_all := by
      have hpow := pow_le_pow_left₀
        (mul_nonneg (v.1.nonneg _) (pow_nonneg (v.1.nonneg _) 2)) hz_le K_exp
      rw [mul_pow, ← pow_mul, ← hN_eq, ← map_pow (v.1) _ K_exp, ← huE_def] at hpow
      exact hpow.trans (le_max_right _ _)
    have hvμ : 0 < v (μ v) := InfinitePlace.pos_iff.mpr hM.1
    have hvη : 0 < v ηE := InfinitePlace.pos_iff.mpr hηE_ne
    have hmax_le : max (v ηE) (v uE) * v (μ v) ^ N_exp ≤ C_all := by
      rw [max_mul_of_nonneg _ _ (pow_nonneg hvμ.le N_exp)]
      exact max_le hη_le hu_le
    have hprod_eq : max (v ηE) (v uE) = v ηE * max 1 (v qE) := by
      rw [hqE_div, map_div₀, mul_max_of_nonneg _ _ hvη.le, mul_one,
        mul_div_cancel₀ _ (ne_of_gt hvη)]
    rw [hprod_eq] at hmax_le
    have hmax1_pos : 0 < max 1 (v qE) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hlog := Real.log_le_log
      (mul_pos (mul_pos hvη hmax1_pos) (pow_pos hvμ N_exp)) hmax_le
    have hpos_v : Real.posLog (v qE) = Real.log (max 1 (v qE)) :=
      posLog_eq_log_max_one_local (v.1.nonneg qE)
    rw [Real.log_mul (ne_of_gt (mul_pos hvη hmax1_pos)) (ne_of_gt (pow_pos hvμ N_exp)),
      Real.log_mul (ne_of_gt hvη) (ne_of_gt hmax1_pos),
      Real.log_pow, ← hpos_v] at hlog
    linarith
  have hnonarch_pt : ∀ w : FinitePlace E,
      Real.posLog (w qE) + Real.log (w ηE) + (N_exp : ℝ) * Real.log (w (ν w)) ≤ 0 := by
    intro w
    obtain ⟨ι, hM⟩ := hnonarch w
    have hna : IsNonarchimedean w.1 := FinitePlace.add_le w
    have hdisc : FormalIsDisc g w.1 ι (ν w) := formalIsMarkedDisc_imp_formalIsDisc hM
    have hη_le : w ηE * w (ν w) ^ N_exp ≤ 1 := by
      rw [hηE_def]
      exact (hres_bounds a w.1 ι (ν w) hdisc).1 hna
    have hz_le := (hpt_bounds a hpt w.1 ι (ν w) hM).1 hna
    have hu_le : w uE * w (ν w) ^ N_exp ≤ 1 := by
      have hpow := pow_le_one₀
        (mul_nonneg (w.1.nonneg _) (pow_nonneg (w.1.nonneg _) 2)) hz_le (n := K_exp)
      rwa [mul_pow, ← pow_mul, ← hN_eq, ← map_pow (w.1) _ K_exp, ← huE_def] at hpow
    have hwν : 0 < w (ν w) := w.1.pos hM.1
    have hwη : 0 < w ηE := w.1.pos hηE_ne
    have hmax_le : max (w ηE) (w uE) * w (ν w) ^ N_exp ≤ 1 := by
      rw [max_mul_of_nonneg _ _ (pow_nonneg hwν.le N_exp)]
      exact max_le hη_le hu_le
    have hprod_eq : max (w ηE) (w uE) = w ηE * max 1 (w qE) := by
      rw [hqE_div, map_div₀, mul_max_of_nonneg _ _ hwη.le, mul_one,
        mul_div_cancel₀ _ (ne_of_gt hwη)]
    rw [hprod_eq] at hmax_le
    have hmax1_pos : 0 < max 1 (w qE) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hlog := Real.log_le_log
      (mul_pos (mul_pos hwη hmax1_pos) (pow_pos hwν N_exp)) hmax_le
    have hpos_w : Real.posLog (w qE) = Real.log (max 1 (w qE)) :=
      posLog_eq_log_max_one_local (w.1.nonneg qE)
    rw [Real.log_one,
      Real.log_mul (ne_of_gt (mul_pos hwη hmax1_pos)) (ne_of_gt (pow_pos hwν N_exp)),
      Real.log_mul (ne_of_gt hwη) (ne_of_gt hmax1_pos),
      Real.log_pow, ← hpos_w] at hlog
    linarith
  have harch_sum :
      (∑ v : InfinitePlace E, (v.mult : ℝ) * Real.posLog (v qE)) +
        (∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v ηE)) +
        (N_exp : ℝ) * (∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v (μ v))) ≤
      (Module.finrank ℚ E : ℝ) * Real.log C_all := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun (v : InfinitePlace E) _ =>
      mul_le_mul_of_nonneg_left (harch_pt v) (Nat.cast_nonneg v.mult)
    have hmult : (∑ v : InfinitePlace E, (v.mult : ℝ)) = (Module.finrank ℚ E : ℝ) := by
      exact_mod_cast NumberField.InfinitePlace.sum_mult_eq (K := E)
    simp only [mul_add, mul_left_comm _ (N_exp : ℝ), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, hmult] at hsum
    exact hsum
  have hsupp_q : (Function.support fun w : FinitePlace E => Real.posLog (w qE)).Finite := by
    by_cases hq0 : qE = 0
    · simp [hq0]
    · refine (FinitePlace.hasFiniteMulSupport hq0).subset fun w hw => ?_
      rw [Function.mem_support] at hw
      rw [Function.mem_mulSupport]
      exact fun h1 => hw (by rw [h1, Real.posLog_one])
  have hsupp_η : (Function.support fun w : FinitePlace E => Real.log (w ηE)).Finite := by
    refine (FinitePlace.hasFiniteMulSupport hηE_ne).subset fun w hw => ?_
    rw [Function.mem_support] at hw
    rw [Function.mem_mulSupport]
    exact fun h1 => hw (by rw [h1, Real.log_one])
  have hsupp_ν : (Function.support fun w : FinitePlace E => Real.log (w (ν w))).Finite := by
    refine hfin_ν.subset fun w hw => ?_
    rw [Function.mem_support] at hw
    simp only [Set.mem_ofPred_eq]
    exact fun h1 => hw (by rw [h1, Real.log_one])
  let U : Finset (FinitePlace E) :=
    hsupp_q.toFinset ∪ hsupp_η.toFinset ∪ hsupp_ν.toFinset
  have hfinsum_q : (∑ᶠ w : FinitePlace E, Real.posLog (w qE)) = ∑ w ∈ U, Real.posLog (w qE) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by
      simp only [U, Finset.coe_union, Set.mem_union]
      exact Or.inl (Or.inl ((hsupp_q.mem_toFinset).mpr hw))
  have hfinsum_η : (∑ᶠ w : FinitePlace E, Real.log (w ηE)) = ∑ w ∈ U, Real.log (w ηE) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by
      simp only [U, Finset.coe_union, Set.mem_union]
      exact Or.inl (Or.inr ((hsupp_η.mem_toFinset).mpr hw))
  have hfinsum_ν : (∑ᶠ w : FinitePlace E, Real.log (w (ν w))) = ∑ w ∈ U, Real.log (w (ν w)) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by
      simp only [U, Finset.coe_union, Set.mem_union]
      exact Or.inr ((hsupp_ν.mem_toFinset).mpr hw)
  have hnonarch_sum :
      (∑ᶠ w : FinitePlace E, Real.posLog (w qE)) +
        (∑ᶠ w : FinitePlace E, Real.log (w ηE)) +
        (N_exp : ℝ) * (∑ᶠ w : FinitePlace E, Real.log (w (ν w))) ≤ 0 := by
    rw [hfinsum_q, hfinsum_η, hfinsum_ν, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_nonpos fun w _ => hnonarch_pt w
  have hpf_η := log_product_formula_sum_eq_zero hηE_ne
  have hq_height : Height.logHeight₁ qE =
      (∑ v : InfinitePlace E, (v.mult : ℝ) * Real.posLog (v qE)) +
        (∑ᶠ w : FinitePlace E, Real.posLog (w qE)) := by
    simpa using NumberField.logHeight₁_eq qE
  have htotE :
      Height.logHeight₁ qE - (Module.finrank ℚ E : ℝ) * Real.log C_all ≤
        (N_exp : ℝ) * ((Module.finrank F E : ℝ) * h) := by
    have hμν_upper :
        (N_exp : ℝ) * ((∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v (μ v))) +
          (∑ᶠ w : FinitePlace E, Real.log (w (ν w)))) ≤
        (Module.finrank ℚ E : ℝ) * Real.log C_all - Height.logHeight₁ qE := by
      linarith
    have hμν_lower :
        (N_exp : ℝ) * (-((∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v (μ v))) +
          (∑ᶠ w : FinitePlace E, Real.log (w (ν w))))) ≤
        (N_exp : ℝ) * ((Module.finrank F E : ℝ) * h) :=
      mul_le_mul_of_nonneg_left hsum_le hN_pos.le
    linarith
  -- Cancel `[E : F]` identically via `logHeight₁_algebraMap`!
  have hq_base : Height.logHeight₁ qE = (Module.finrank F E : ℝ) * Height.logHeight₁ qF :=
    logHeight₁_algebraMap qF
  have htower : (Module.finrank ℚ F : ℝ) * (Module.finrank F E : ℝ) = (Module.finrank ℚ E : ℝ) := by
    exact_mod_cast Module.finrank_mul_finrank ℚ F E
  have hdegFE_pos : (0 : ℝ) < (Module.finrank F E : ℝ) := by
    have : 0 < Module.finrank F E := Module.finrank_pos
    exact_mod_cast this
  rw [hq_base, ← htower] at htotE
  have htotF :
      Height.logHeight₁ qF - (Module.finrank ℚ F : ℝ) * Real.log C_all ≤ (N_exp : ℝ) * h := by
    have hmul :
        (Module.finrank F E : ℝ) *
            (Height.logHeight₁ qF - (Module.finrank ℚ F : ℝ) * Real.log C_all) ≤
          (Module.finrank F E : ℝ) * ((N_exp : ℝ) * h) := by
      linarith
    exact le_of_mul_le_mul_left hmul hdegFE_pos
  -- Unpack `qF` entirely inside `F`:
  have hMpt_ne : (M_pt : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hξ_pow : ξ₀ ^ K_exp = (qF * ηF) * (((M_pt : F)⁻¹) ^ K_exp) := by
    have hqη : qF * ηF = ((M_pt : F) * ξ₀) ^ K_exp := div_mul_cancel₀ _ hηF_ne
    rw [hqη, ← mul_pow]
    congr 1
    rw [mul_right_comm, mul_inv_cancel₀ hMpt_ne, one_mul]
  have hh_ξK : (K_exp : ℝ) * Height.logHeight₁ ξ₀ ≤
      Height.logHeight₁ qF + Height.logHeight₁ ηF + (K_exp : ℝ) * Height.logHeight₁ (M_pt : F) := by
    have h1 : (K_exp : ℝ) * Height.logHeight₁ ξ₀ = Height.logHeight₁ (ξ₀ ^ K_exp) :=
      (Height.logHeight₁_pow ξ₀ K_exp).symm
    have h2 : Height.logHeight₁ (ξ₀ ^ K_exp) ≤
        Height.logHeight₁ (qF * ηF) + Height.logHeight₁ (((M_pt : F)⁻¹) ^ K_exp) := by
      rw [hξ_pow]; exact Height.logHeight₁_mul_le _ _
    have h3 : Height.logHeight₁ (qF * ηF) ≤ Height.logHeight₁ qF + Height.logHeight₁ ηF :=
      Height.logHeight₁_mul_le qF ηF
    have h4 : Height.logHeight₁ (((M_pt : F)⁻¹) ^ K_exp) =
        (K_exp : ℝ) * Height.logHeight₁ (M_pt : F) := by
      rw [Height.logHeight₁_pow, Height.logHeight₁_inv]
    linarith
  have hh_x₀ : Height.logHeight₁ x₀ ≤
      (Module.finrank ℚ F : ℝ) * Real.log 2 +
        Height.logHeight₁ ξ₀ + Height.logHeight₁ (hypTranslationShift g a) := by
    have hx_eq : x₀ = ξ₀ + (-hypTranslationShift g a) := by dsimp [ξ₀]; ring
    have hadd := Height.logHeight₁_add_le ξ₀ (-hypTranslationShift g a)
    rw [← hx_eq, Height.logHeight₁_neg, NumberField.totalWeight_eq_finrank F] at hadd
    linarith
  -- Combine `hh_x₀`, `hh_ξK`, and `htotF` and divide by `N_exp = 2 * K_exp`:
  have hN_cast : (N_exp : ℝ) = 2 * (K_exp : ℝ) := by exact_mod_cast hN_eq
  have hξ_half :
      (1 / 2 : ℝ) * Height.logHeight₁ ξ₀ ≤
        h + (Height.logHeight₁ ηF + (Module.finrank ℚ F : ℝ) * Real.log C_all) / (N_exp : ℝ) +
          (1 / 2 : ℝ) * Height.logHeight₁ (M_pt : F) := by
    have hcomb :
        (K_exp : ℝ) * Height.logHeight₁ ξ₀ ≤
          (N_exp : ℝ) * h + (Height.logHeight₁ ηF + (Module.finrank ℚ F : ℝ) * Real.log C_all) +
            (K_exp : ℝ) * Height.logHeight₁ (M_pt : F) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hcomb hN_pos.le
    have hL : (K_exp : ℝ) * Height.logHeight₁ ξ₀ / (N_exp : ℝ) =
        (1 / 2 : ℝ) * Height.logHeight₁ ξ₀ := by
      rw [hN_cast]; field_simp [ne_of_gt hK_pos]
    have hR :
        ((N_exp : ℝ) * h + (Height.logHeight₁ ηF + (Module.finrank ℚ F : ℝ) * Real.log C_all) +
            (K_exp : ℝ) * Height.logHeight₁ (M_pt : F)) / (N_exp : ℝ) =
        h + (Height.logHeight₁ ηF + (Module.finrank ℚ F : ℝ) * Real.log C_all) / (N_exp : ℝ) +
          (1 / 2 : ℝ) * Height.logHeight₁ (M_pt : F) := by
      rw [add_div, add_div, mul_div_cancel_left₀ _ (ne_of_gt hN_pos)]
      congr 1
      rw [hN_cast]; field_simp [ne_of_gt hK_pos]
    rwa [hL, hR] at hdiv
  dsimp [c]
  linarith

/-- **Unconditional Resolution of `HigherGenusHyperellipticWeilOfDiscsBound`**:
Settles the open frontier question `TruthMines.DivisorDiscWeilHyperelliptic.HigherGenusHyperellipticWeilOfDiscsBound`
in the affirmative for all genera `g ≥ 2`. -/
theorem higherGenusHyperellipticWeilOfDiscsBound_proved :
    TruthMines.DivisorDiscWeilHyperelliptic.HigherGenusHyperellipticWeilOfDiscsBound := by
  intro g hg a hsq
  exact allGenus_smooth_hyperelliptic_weilOfDiscs_numberField (F := ℚ) (by omega) a hsq

/-- **All-Genus Number-Field Northcott Finiteness of Points of Bounded `FormalDivisorHeightLe g`**:
For every genus `g ≥ 1`, every algebraic number field `F`, every coefficient tuple
`a : Fin (2 * g + 1) → F` with `Squarefree (hyperellipticPoly g a)`, and every height budget
`H : ℝ`, the set of `F`-rational affine points `(x₀, y₀) ∈ F × F` on the smooth hyperelliptic curve
`y^2 = hyperellipticPoly g a (x)` satisfying
`FormalDivisorHeightLe g (characterIdeal (hyperellipticPointAlgHom hpt)) H` is finite. -/
theorem allGenus_smooth_hyperelliptic_finite_points_of_formalDivisorHeightLe_le
    {F : Type} [Field F] [NumberField F] {g : ℕ} (hg : 1 ≤ g)
    (a : Fin (2 * g + 1) → F) (hsq : Squarefree (hyperellipticPoly g a)) (H : ℝ) :
    {p : F × F | ∃ hpt : p.2 ^ 2 = Polynomial.aeval p.1 (hyperellipticPoly g a),
      FormalDivisorHeightLe g (characterIdeal (hyperellipticPointAlgHom hpt)) H}.Finite := by
  obtain ⟨c, hweil⟩ := allGenus_smooth_hyperelliptic_weilOfDiscs_numberField hg a hsq
  let B : ℝ := 2 * (H + c)
  let X_fin : Set F := {x : F | Height.logHeight₁ x ≤ B}
  have hX_fin : X_fin.Finite := NumberField.finite_setOfPred_logHeight₁_le F B
  let yChoice : F → F := fun x =>
    if hex : ∃ y : F, y ^ 2 = Polynomial.aeval x (hyperellipticPoly g a) then
      Classical.choose hex
    else 0
  refine (((hX_fin.image fun x : F => (x, yChoice x)).union
    (hX_fin.image fun x : F => (x, -yChoice x)))).subset ?_
  rintro ⟨x₀, y₀⟩ ⟨hpt, hD⟩
  have hx_bound := hweil x₀ y₀ hpt H hD
  have hx_mem : x₀ ∈ X_fin := by
    dsimp [X_fin, B]
    linarith
  have hex : ∃ y : F, y ^ 2 = Polynomial.aeval x₀ (hyperellipticPoly g a) := ⟨y₀, hpt⟩
  have hy_sq : (yChoice x₀) ^ 2 = Polynomial.aeval x₀ (hyperellipticPoly g a) := by
    change (if hex' : ∃ y : F, y ^ 2 = Polynomial.aeval x₀ (hyperellipticPoly g a) then
      Classical.choose hex' else 0) ^ 2 = _
    split_ifs
    exact Classical.choose_spec hex
  have hmul_zero : (y₀ - yChoice x₀) * (y₀ + yChoice x₀) = 0 := by
    linear_combination hpt.trans hy_sq.symm
  rcases mul_eq_zero.mp hmul_zero with hsub | hadd
  · exact Or.inl ⟨x₀, hx_mem, Prod.ext rfl (sub_eq_zero.mp hsub).symm⟩
  · exact Or.inr ⟨x₀, hx_mem, Prod.ext rfl (eq_neg_of_add_eq_zero_left hadd).symm⟩

end

end TruthMines.AllGenusHyperellipticWeilOfDiscs
