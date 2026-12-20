module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import TruthMines.Core.NumberTheory.Arith.Prime.PrimeIdeal
public import TruthMines.NormFormCampanaManin.SphericalGrossenchar
public import TruthMines.QuinticDelPezzoOneThreeManin.PadicDensity

/-!
# Cubic Number Field `K_c`, Ordered Tamagawa Euler Product, and Sieve Weight Asymptotics

For every non-split `(1, 3)` smooth quintic del Pezzo surface `S_c` (`NoRatRoot c`), this module
associates the degree-`3` number field `K_c = ℚ[X] / (X³ + a₁ X² + a₂ X + a₃)` (valid uniformly
for both cyclic `Gal(f_c) = C₃` and non-abelian `Gal(f_c) = S₃` splitting fields) and establishes:

1. **Direct ring-homomorphism Kummer–Dedekind correspondence
   (`exists_bad_index_nuCubic_eq_card_ones`)**:
   Outside a finite set of primes dividing a nonzero integer index `N_bad`, the cubic congruence
   root count `nuCubic c p` equals `#(PIT.ones K_c ⟨p, hp⟩)`.
2. **Rectangular Newman contour Tauberian theorem and ordered prime-cutoff Euler product
   convergence (`tendsto_eulerProductAdic`, `eulerProductAdic_pos`)**:
   Combining de la Vallée Poussin boundary nonvanishing (`PIT.Analytic.nonvanishing`) with the
   entire pole-removed Dedekind zeta ratio `poleRemovedL1 K_c / poleRemovedL1 ℚ` and a rectangular
   Newman contour integral proves convergence of `∑_{p ≤ N} (nuCubic c p - 1) / p`, and hence
   `Tendsto` of `∏_{p ≤ N} tauAdic c p` to `eulerProductAdic c > 0`.
3. **Simple-pole smoothed Perron engine and torsor sieve weight summatory asymptotic
   (`sum_sieveWeight_div_asymptotic`)**:
   Applying `SphericalGrossenchar.poleRemovedL1_vertical_strip_convexity` (`ε = 1 / 20`) with
   two-fold smoothed Perron integration and Abel's theorem at `s = 1⁺` proves
   `∑_{1 ≤ m ≤ W} sieveWeight c m / m = eulerProductAdic c · log W + O_c(1)`, together with the
   Half-A and Half-B finite Möbius truncation bridges for the two-chamber hyperbola lattice sieve.
-/

open Finset Filter MeasureTheory Set Polynomial
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Prime
open TruthMines.NormFormCampanaManin
open scoped Topology Classical BigOperators NumberField Interval

@[expose] public section

noncomputable section

namespace QuinticDelPezzoOneThreeManin

/-! ### Section 1: Associated Cubic Number Field `K_c` and Kummer–Dedekind Bijection -/

/-- Monic integer cubic polynomial `X³ + a₁ X² + a₂ X + a₃ ∈ ℤ[X]`. -/
def cubicPolyInt (c : CubicCoeffs) : ℤ[X] :=
  X ^ 3 + C c.a1 * X ^ 2 + C c.a2 * X + C c.a3

/-- Monic rational cubic polynomial `X³ + a₁ X² + a₂ X + a₃ ∈ ℚ[X]`. -/
def cubicPolyRat (c : CubicCoeffs) : ℚ[X] :=
  (cubicPolyInt c).map (Int.castRingHom ℚ)

lemma cubicPolyRat_eq (c : CubicCoeffs) :
    cubicPolyRat c =
      X ^ 3 + C (c.a1 : ℚ) * X ^ 2 + C (c.a2 : ℚ) * X + C (c.a3 : ℚ) := by
  simp [cubicPolyRat, cubicPolyInt]

lemma monic_cubicPolyInt (c : CubicCoeffs) : (cubicPolyInt c).Monic := by
  unfold cubicPolyInt
  have hd : (C c.a1 * X ^ 2 + C c.a2 * X + C c.a3 : ℤ[X]).degree < (3 : ℕ) := by
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (degree_C_mul_X_pow_le 2 c.a1).trans_lt (by decide)
      · simpa using (degree_C_mul_X_pow_le 1 c.a2).trans_lt (by decide)
    · exact degree_C_le.trans_lt (by decide)
  have hrew :
      X ^ 3 + C c.a1 * X ^ 2 + C c.a2 * X + C c.a3 =
        X ^ 3 + (C c.a1 * X ^ 2 + C c.a2 * X + C c.a3) := by ring
  rw [hrew]
  exact monic_X_pow_add hd

lemma natDegree_cubicPolyInt (c : CubicCoeffs) : (cubicPolyInt c).natDegree = 3 := by
  unfold cubicPolyInt
  have hd : (C c.a1 * X ^ 2 + C c.a2 * X + C c.a3 : ℤ[X]).degree < (X ^ 3 : ℤ[X]).degree := by
    rw [degree_X_pow]
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (degree_C_mul_X_pow_le 2 c.a1).trans_lt (by decide)
      · simpa using (degree_C_mul_X_pow_le 1 c.a2).trans_lt (by decide)
    · exact degree_C_le.trans_lt (by decide)
  have hrew :
      X ^ 3 + C c.a1 * X ^ 2 + C c.a2 * X + C c.a3 =
        X ^ 3 + (C c.a1 * X ^ 2 + C c.a2 * X + C c.a3) := by ring
  rw [hrew, natDegree_add_eq_left_of_degree_lt hd, natDegree_X_pow]

lemma monic_cubicPolyRat (c : CubicCoeffs) : (cubicPolyRat c).Monic :=
  (monic_cubicPolyInt c).map (Int.castRingHom ℚ)

lemma natDegree_cubicPolyRat (c : CubicCoeffs) : (cubicPolyRat c).natDegree = 3 := by
  rw [cubicPolyRat, (monic_cubicPolyInt c).natDegree_map, natDegree_cubicPolyInt]

lemma eval_cubicPolyRat_ne_zero {c : CubicCoeffs} (hc : NoRatRoot c) (r : ℚ) :
    (cubicPolyRat c).eval r ≠ 0 := by
  intro hev
  rw [cubicPolyRat_eq] at hev
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hev
  have hden_pos : 0 < r.den := r.pos
  have hden_ne : ((r.den : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hden_pos.ne'
  have hr_eq : r = (r.num : ℚ) / ((r.den : ℤ) : ℚ) := by
    simpa using (Rat.num_div_den r).symm
  rw [hr_eq] at hev
  have hmul :
      (((r.num : ℚ) / ((r.den : ℤ) : ℚ)) ^ 3 +
        (c.a1 : ℚ) * ((r.num : ℚ) / ((r.den : ℤ) : ℚ)) ^ 2 +
        (c.a2 : ℚ) * ((r.num : ℚ) / ((r.den : ℤ) : ℚ)) + (c.a3 : ℚ)) *
        ((r.den : ℤ) : ℚ) ^ 3 =
      ((evalCubic c r.num (r.den : ℤ) : ℤ) : ℚ) := by
    unfold evalCubic
    push_cast
    field_simp [hden_ne]
  rw [hev, zero_mul] at hmul
  have hint : evalCubic c r.num (r.den : ℤ) = 0 := by exact_mod_cast hmul.symm
  exact hc r.num (r.den : ℤ) (Or.inr (by omega)) hint

/-- Under `NoRatRoot c`, `cubicPolyRat c` is irreducible in `ℚ[X]`. -/
theorem irreducible_cubicPolyRat {c : CubicCoeffs} (hc : NoRatRoot c) :
    Irreducible (cubicPolyRat c) := by
  have hne : cubicPolyRat c ≠ 0 := (monic_cubicPolyRat c).ne_zero
  have hnu : ¬ IsUnit (cubicPolyRat c) := by
    rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hne,
      natDegree_cubicPolyRat]
    decide
  refine Irreducible.mk hnu fun a b hab => ?_
  by_contra! hnot
  rcases hnot with ⟨hau, hbu⟩
  have ha0 : a ≠ 0 := fun h0 => hne (by rw [hab, h0, zero_mul])
  have hb0 : b ≠ 0 := fun h0 => hne (by rw [hab, h0, mul_zero])
  have had_pos : 1 ≤ a.natDegree := by
    by_contra hlt
    have hd0 : a.natDegree = 0 := by omega
    exact hau (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree ha0, hd0]; rfl))
  have hbd_pos : 1 ≤ b.natDegree := by
    by_contra hlt
    have hd0 : b.natDegree = 0 := by omega
    exact hbu (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hb0, hd0]; rfl))
  have hsum : a.natDegree + b.natDegree = 3 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, natDegree_cubicPolyRat]
  have deg1_has_root : ∀ {q : ℚ[X]}, q ≠ 0 → q.natDegree = 1 → ∃ r : ℚ, q.eval r = 0 := by
    intro q hq0 hqd
    have hlc : q.coeff 1 ≠ 0 := by
      rw [← hqd]; exact Polynomial.leadingCoeff_ne_zero.mpr hq0
    set r0 : ℚ := -q.coeff 0 / q.coeff 1
    refine ⟨r0, ?_⟩
    have hq_ev := congrArg (fun p : ℚ[X] => p.eval r0)
      (Polynomial.eq_X_add_C_of_natDegree_le_one hqd.le)
    rw [hq_ev]
    simp only [eval_add, eval_mul, eval_C, eval_X, r0]
    field_simp [hlc]
    ring
  rcases (by omega : a.natDegree = 1 ∨ b.natDegree = 1) with ha1 | hb1
  · obtain ⟨r, hr⟩ := deg1_has_root ha0 ha1
    refine eval_cubicPolyRat_ne_zero hc r ?_
    rw [hab, eval_mul, hr, zero_mul]
  · obtain ⟨r, hr⟩ := deg1_has_root hb0 hb1
    refine eval_cubicPolyRat_ne_zero hc r ?_
    rw [hab, eval_mul, hr, mul_zero]

/-- Associated degree-`3` number field `K_c = ℚ[X] / (cubicPolyRat c)`. -/
abbrev CubicField (c : CubicCoeffs) : Type :=
  AdjoinRoot (cubicPolyRat c)

/-- `NumberField` proof on `CubicField c` whenever `cubicPolyRat c` is irreducible. -/
theorem cubicNumberField (c : CubicCoeffs) [Fact (Irreducible (cubicPolyRat c))] :
    NumberField (CubicField c) := by
  let pb := AdjoinRoot.powerBasis (monic_cubicPolyRat c).ne_zero
  have : Module.Finite ℚ (CubicField c) := pb.finite
  exact NumberField.mk

lemma finrank_cubicField (c : CubicCoeffs) [Fact (Irreducible (cubicPolyRat c))] :
    Module.finrank ℚ (CubicField c) = 3 := by
  let pb := AdjoinRoot.powerBasis (monic_cubicPolyRat c).ne_zero
  rw [pb.finrank, AdjoinRoot.powerBasis_dim, natDegree_cubicPolyRat]

private lemma aeval_int_eq_aeval_map_rat {A : Type*} [CommRing A] [Algebra ℚ A]
    (x : A) (P : ℤ[X]) :
    Polynomial.aeval x P = Polynomial.aeval x (P.map (Int.castRingHom ℚ)) := by
  have halg : (Int.castRingHom A) = (algebraMap ℚ A).comp (Int.castRingHom ℚ) := by
    ext n; simp
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
  congr 1

lemma aeval_root_cubicPolyInt (c : CubicCoeffs) :
    Polynomial.aeval (AdjoinRoot.root (cubicPolyRat c)) (cubicPolyInt c) = 0 := by
  refine (aeval_int_eq_aeval_map_rat (AdjoinRoot.root (cubicPolyRat c)) (cubicPolyInt c)).trans ?_
  rw [← cubicPolyRat]
  exact AdjoinRoot.aeval_eq (cubicPolyRat c) ▸ AdjoinRoot.mk_self

lemma isIntegral_cubicRoot (c : CubicCoeffs) :
    IsIntegral ℤ (AdjoinRoot.root (cubicPolyRat c)) :=
  ⟨cubicPolyInt c, monic_cubicPolyInt c, aeval_root_cubicPolyInt c⟩

/-- Canonical integral root `θ_c ∈ 𝓞 (CubicField c)` of `cubicPolyInt c`. -/
def cubicThetaInt (c : CubicCoeffs) [Fact (Irreducible (cubicPolyRat c))] :
    haveI : NumberField (CubicField c) := cubicNumberField c
    𝓞 (CubicField c) :=
  haveI : NumberField (CubicField c) := cubicNumberField c
  ⟨AdjoinRoot.root (cubicPolyRat c), isIntegral_cubicRoot c⟩

private lemma cubicPolyInt_dvd_of_aeval_thetaInt_eq_zero (c : CubicCoeffs)
    [Fact (Irreducible (cubicPolyRat c))] (P : ℤ[X])
    (hP :
      have : NumberField (CubicField c) := cubicNumberField c
      Polynomial.aeval (cubicThetaInt c) P = 0) :
    cubicPolyInt c ∣ P := by
  have : NumberField (CubicField c) := cubicNumberField c
  have hK : Polynomial.aeval (AdjoinRoot.root (cubicPolyRat c)) P = 0 := by
    have h1 := congrArg (algebraMap (𝓞 (CubicField c)) (CubicField c)) hP
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply] at h1
    exact h1
  have hQ : Polynomial.aeval (AdjoinRoot.root (cubicPolyRat c))
      (P.map (Int.castRingHom ℚ)) = 0 := by
    rwa [← aeval_int_eq_aeval_map_rat]
  have hmk : AdjoinRoot.mk (cubicPolyRat c) (P.map (Int.castRingHom ℚ)) = 0 := by
    rwa [← AdjoinRoot.aeval_eq]
  have hdvdQ : cubicPolyRat c ∣ P.map (Int.castRingHom ℚ) :=
    AdjoinRoot.mk_eq_zero.mp hmk
  have hmodQ : (P.map (Int.castRingHom ℚ)) %ₘ cubicPolyRat c = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd (monic_cubicPolyRat c)).mpr hdvdQ
  have hmap_mod : ((P %ₘ cubicPolyInt c).map (Int.castRingHom ℚ)) = 0 := by
    rw [Polynomial.map_modByMonic _ (monic_cubicPolyInt c)]
    exact hmodQ
  have hmodZ : P %ₘ cubicPolyInt c = 0 :=
    Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      (by simpa using hmap_mod)
  exact (Polynomial.modByMonic_eq_zero_iff_dvd (monic_cubicPolyInt c)).mp hmodZ

private lemma eval_cubicPolyInt_zmod (c : CubicCoeffs) (m : ℕ) (t : ZMod m) :
    Polynomial.eval₂ (Int.castRingHom (ZMod m)) t (cubicPolyInt c) =
      evalCubicRing (ZMod m) c t := by
  unfold cubicPolyInt evalCubicRing
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Int.coe_castRingHom]

private lemma ringHom_to_zmod_eq_of_ker_eq {R : Type*} [Ring R] {p : ℕ} [NeZero p]
    (φ₁ φ₂ : R →+* ZMod p) (hker : RingHom.ker φ₁ = RingHom.ker φ₂) :
    φ₁ = φ₂ := by
  ext x
  set m : ℕ := (φ₁ x).val
  have hm1 : ((m : ℕ) : ZMod p) = φ₁ x := ZMod.natCast_zmod_val (φ₁ x)
  have hmem1 : x - (m : R) ∈ RingHom.ker φ₁ := by
    rw [RingHom.mem_ker, map_sub, map_natCast, hm1, sub_self]
  rw [hker, RingHom.mem_ker, map_sub, map_natCast] at hmem1
  exact hm1.symm.trans (sub_eq_zero.mp hmem1).symm

/-- Direct ring-homomorphism Kummer–Dedekind correspondence for `CubicField c`:
there exists a positive integer `N_bad` such that for every prime `p ∤ N_bad`,
`nuCubic c p = #(PIT.ones (CubicField c) ⟨p, hp⟩)`. -/
theorem exists_bad_index_nuCubic_eq_card_ones {c : CubicCoeffs} (hc : NoRatRoot c) :
    have : Fact (Irreducible (cubicPolyRat c)) := ⟨irreducible_cubicPolyRat hc⟩
    have : NumberField (CubicField c) := cubicNumberField c
    ∃ N_bad : ℕ, 0 < N_bad ∧
      ∀ {p : ℕ} (hp : p.Prime), ¬ (p ∣ N_bad) →
        nuCubic c p = (PIT.ones (CubicField c) ⟨p, hp⟩).card := by
  have : Fact (Irreducible (cubicPolyRat c)) := ⟨irreducible_cubicPolyRat hc⟩
  have : NumberField (CubicField c) := cubicNumberField c
  let K := CubicField c
  let θO : 𝓞 K := cubicThetaInt c
  let pb := AdjoinRoot.powerBasis (monic_cubicPolyRat c).ne_zero
  let bO := Module.Free.chooseBasis ℤ (𝓞 K)
  let qCoeff (i : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) (j : Fin pb.dim) : ℚ :=
    pb.basis.repr (bO i : K) j
  let N_bad : ℕ := ∏ i : Module.Free.ChooseBasisIndex ℤ (𝓞 K), ∏ j : Fin pb.dim, (qCoeff i j).den
  have hN_pos : 0 < N_bad :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (qCoeff i j).pos
  let mCoeff (i : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) (j : Fin pb.dim) : ℤ :=
    (qCoeff i j).num * ((N_bad / (qCoeff i j).den : ℕ) : ℤ)
  have hmCoeff_eq : ∀ i j, (mCoeff i j : ℚ) = (N_bad : ℚ) * qCoeff i j := by
    intro i j
    have hdvd_i : (∏ j' : Fin pb.dim, (qCoeff i j').den) ∣ N_bad :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hdvd : (qCoeff i j).den ∣ N_bad :=
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans hdvd_i
    have hden_ne : ((qCoeff i j).den : ℚ) ≠ 0 := by exact_mod_cast (qCoeff i j).pos.ne'
    set k : ℕ := N_bad / (qCoeff i j).den
    dsimp only [mCoeff]
    change ((((qCoeff i j).num * (k : ℤ) : ℤ)) : ℚ) = (N_bad : ℚ) * qCoeff i j
    apply mul_left_cancel₀ hden_ne
    have hmul_nat : (qCoeff i j).den * k = N_bad := Nat.mul_div_cancel' hdvd
    have hmul_q : ((qCoeff i j).den : ℚ) * (k : ℚ) = (N_bad : ℚ) := by exact_mod_cast hmul_nat
    calc ((qCoeff i j).den : ℚ) * (((qCoeff i j).num * (k : ℤ) : ℤ) : ℚ)
        = ((qCoeff i j).num : ℚ) * (((qCoeff i j).den : ℚ) * (k : ℚ)) := by push_cast; ring
      _ = ((qCoeff i j).num : ℚ) * (N_bad : ℚ) := by rw [hmul_q]
      _ = ((qCoeff i j).den : ℚ) * ((N_bad : ℚ) * ((qCoeff i j).num / (qCoeff i j).den)) := by
          field_simp [hden_ne]
      _ = ((qCoeff i j).den : ℚ) * ((N_bad : ℚ) * qCoeff i j) := by rw [Rat.num_div_den]
  have hbO_eq : ∀ i : Module.Free.ChooseBasisIndex ℤ (𝓞 K),
      (N_bad : 𝓞 K) * bO i = ∑ j : Fin pb.dim, (mCoeff i j : 𝓞 K) * θO ^ (j : ℕ) := by
    intro i
    apply IsFractionRing.injective (𝓞 K) K
    simp only [map_mul, map_sum, map_pow, map_natCast, map_intCast]
    have hrepr := (pb.basis.sum_repr (algebraMap (𝓞 K) K (bO i))).symm
    have hmul := congrArg (fun z : K => (N_bad : K) * z) hrepr
    rw [hmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hgen : (pb.basis j : K) = (AdjoinRoot.root (cubicPolyRat c)) ^ (j : ℕ) := by
      rw [PowerBasis.coe_basis]; rfl
    have hθ : algebraMap (𝓞 K) K θO = AdjoinRoot.root (cubicPolyRat c) := rfl
    rw [hgen, hθ, Algebra.smul_def]
    have hq_eq : (mCoeff i j : K) = (N_bad : K) * algebraMap ℚ K (qCoeff i j) := by
      have h1 := congrArg (algebraMap ℚ K) (hmCoeff_eq i j)
      simpa using h1
    rw [hq_eq]
    change (N_bad : K) * (algebraMap ℚ K (qCoeff i j) *
      (AdjoinRoot.root (cubicPolyRat c)) ^ (j : ℕ)) = _
    ring
  let polyBasis (i : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) : ℤ[X] :=
    ∑ j : Fin pb.dim, C (mCoeff i j) * X ^ (j : ℕ)
  let polyOf (x : 𝓞 K) : ℤ[X] :=
    ∑ i : Module.Free.ChooseBasisIndex ℤ (𝓞 K), C (bO.repr x i) * polyBasis i
  have haeval_polyOf : ∀ x : 𝓞 K, Polynomial.aeval θO (polyOf x) = (N_bad : 𝓞 K) * x := by
    intro x
    have hx := (bO.sum_repr x).symm
    conv_rhs => rw [hx, Finset.mul_sum]
    dsimp only [polyOf, polyBasis]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, Polynomial.aeval_C, map_sum, zsmul_eq_mul,
      show (algebraMap ℤ (𝓞 K)) (bO.repr x i) = ((bO.repr x i : ℤ) : 𝓞 K) from rfl]
    have hsum_j :
        (∑ j : Fin pb.dim, (Polynomial.aeval θO) (C (mCoeff i j) * X ^ (j : ℕ))) =
          ∑ j : Fin pb.dim, (mCoeff i j : 𝓞 K) * θO ^ (j : ℕ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp
    rw [hsum_j, ← hbO_eq i]
    ring
  refine ⟨N_bad, hN_pos, fun {p} hp hndvd => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [nuCubic_eq_card]
  have hNp_ne : (N_bad : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  -- Construct ψ_t : 𝓞 K →+* ZMod p for every root t : ZMod p
  let mkHom (t : ZMod p) (ht : evalCubicRing (ZMod p) c t = 0) : 𝓞 K →+* ZMod p :=
    let ev : ℤ[X] →+* ZMod p := Polynomial.eval₂RingHom (Int.castRingHom (ZMod p)) t
    have hev_zero : ∀ {P₁ P₂ : ℤ[X]},
        Polynomial.aeval θO P₁ = Polynomial.aeval θO P₂ → ev P₁ = ev P₂ := by
      intro P₁ P₂ hEq
      have hdvd : cubicPolyInt c ∣ (P₁ - P₂) :=
        cubicPolyInt_dvd_of_aeval_thetaInt_eq_zero c (P₁ - P₂) (by rw [map_sub, hEq, sub_self])
      rcases hdvd with ⟨Q, hQ⟩
      have hsub : ev (P₁ - P₂) = 0 := by
        rw [hQ, map_mul]
        have hc0 : ev (cubicPolyInt c) = 0 := by
          dsimp only [ev]
          rw [Polynomial.coe_eval₂RingHom, eval_cubicPolyInt_zmod, ht]
        rw [hc0, zero_mul]
      rwa [map_sub, sub_eq_zero] at hsub
    { toFun := fun x => (N_bad : ZMod p)⁻¹ * ev (polyOf x)
      map_zero' := by
        have h0 : ev (polyOf 0) = ev 0 :=
          hev_zero (by rw [haeval_polyOf, mul_zero, map_zero])
        rw [h0, map_zero, mul_zero]
      map_one' := by
        have h1 : ev (polyOf 1) = ev (C (N_bad : ℤ)) :=
          hev_zero (by rw [haeval_polyOf, mul_one, Polynomial.aeval_C]; simp)
        rw [h1]
        have hcN : ev (C (N_bad : ℤ)) = (N_bad : ZMod p) := by
          dsimp only [ev]; simp
        rw [hcN, inv_mul_cancel₀ hNp_ne]
      map_add' := fun x y => by
        have ha : ev (polyOf (x + y)) = ev (polyOf x + polyOf y) :=
          hev_zero (by rw [map_add, haeval_polyOf, haeval_polyOf, haeval_polyOf, mul_add])
        rw [ha, map_add, mul_add]
      map_mul' := fun x y => by
        have hm : ev (C (N_bad : ℤ) * polyOf (x * y)) = ev (polyOf x * polyOf y) :=
          hev_zero (by
            rw [map_mul, map_mul, Polynomial.aeval_C, haeval_polyOf, haeval_polyOf, haeval_polyOf]
            simp; ring)
        rw [map_mul, map_mul] at hm
        have hcN : ev (C (N_bad : ℤ)) = (N_bad : ZMod p) := by dsimp only [ev]; simp
        rw [hcN] at hm
        field_simp [hNp_ne]
        linear_combination hm }
  have mkHom_theta : ∀ (t : ZMod p) (ht : evalCubicRing (ZMod p) c t = 0),
      mkHom t ht θO = t := by
    intro t ht
    let ev : ℤ[X] →+* ZMod p := Polynomial.eval₂RingHom (Int.castRingHom (ZMod p)) t
    have hdvd : cubicPolyInt c ∣ (polyOf θO - C (N_bad : ℤ) * X) :=
      cubicPolyInt_dvd_of_aeval_thetaInt_eq_zero c _ (by
        rw [map_sub, haeval_polyOf, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        change (N_bad : 𝓞 K) * θO - ((algebraMap ℤ (𝓞 K)) (N_bad : ℤ)) * θO = 0
        simp)
    rcases hdvd with ⟨Q, hQ⟩
    have hev_diff : ev (polyOf θO - C (N_bad : ℤ) * X) = 0 := by
      rw [hQ, map_mul]
      have hc0 : ev (cubicPolyInt c) = 0 := by
        dsimp only [ev]; rw [Polynomial.coe_eval₂RingHom, eval_cubicPolyInt_zmod, ht]
      rw [hc0, zero_mul]
    have hev_eq : ev (polyOf θO) = (N_bad : ZMod p) * t := by
      rw [map_sub, sub_eq_zero] at hev_diff
      rw [hev_diff]
      dsimp only [ev]; simp
    change (N_bad : ZMod p)⁻¹ * ev (polyOf θO) = t
    rw [hev_eq, ← mul_assoc, inv_mul_cancel₀ hNp_ne, one_mul]
  have mkHom_surj : ∀ (t : ZMod p) (ht : evalCubicRing (ZMod p) c t = 0),
      Function.Surjective (mkHom t ht) := by
    intro t ht z
    refine ⟨(z.val : 𝓞 K), ?_⟩
    rw [map_natCast, ZMod.natCast_zmod_val]
  -- Map each root t to a degree-1 FinPlace above p
  let toPlace (t : ZMod p) (ht : evalCubicRing (ZMod p) c t = 0) : FinPlace K :=
    { asIdeal := RingHom.ker (mkHom t ht)
      isPrime := RingHom.ker_isPrime (mkHom t ht)
      ne_bot := by
        intro hbot
        have hp_mem : (p : 𝓞 K) ∈ RingHom.ker (mkHom t ht) := by
          rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
        rw [hbot, Ideal.mem_bot] at hp_mem
        have hp_zero : (p : ℕ) = 0 := Nat.cast_eq_zero.mp hp_mem
        exact hp.ne_zero hp_zero }
  have toPlace_mem_ones : ∀ (t : ZMod p) (ht : evalCubicRing (ZMod p) c t = 0),
      toPlace t ht ∈ PIT.ones K ⟨p, hp⟩ := by
    intro t ht
    let v := toPlace t ht
    have hv_res : v.resPrime.val = p := by
      rw [← v.prime_mem_iff p hp]
      change (p : 𝓞 K) ∈ RingHom.ker (mkHom t ht)
      rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
    have hv_norm : v.asIdeal.absNorm = p := by
      have heq := RingHom.quotientKerEquivOfSurjective (mkHom_surj t ht)
      calc v.asIdeal.absNorm
          = Nat.card (𝓞 K ⧸ RingHom.ker (mkHom t ht)) := rfl
        _ = Nat.card (ZMod p) := Nat.card_congr heq.toEquiv
        _ = p := Nat.card_zmod p
    have hvf : v.f = 1 := by
      have hpow : p ^ v.f = p ^ 1 :=
        calc p ^ v.f = v.resPrime.val ^ v.f := by rw [hv_res]
          _ = v.asIdeal.absNorm := v.absNorm_eq.symm
          _ = p ^ 1 := by rw [hv_norm, pow_one]
      exact Nat.pow_right_injective hp.two_le hpow
    change v ∈ (pPlaces K p).filter (fun w => w.f = 1)
    rw [Finset.mem_filter, mem_pPlaces]
    exact ⟨hv_res, hvf⟩
  refine Finset.card_bij (fun t ht => toPlace t (Finset.mem_filter.mp ht).2)
    (fun t ht => toPlace_mem_ones t (Finset.mem_filter.mp ht).2)
    (fun t₁ ht₁ t₂ ht₂ heq => ?_)
    (fun v hv => ?_)
  · have hker : RingHom.ker (mkHom t₁ (Finset.mem_filter.mp ht₁).2) =
        RingHom.ker (mkHom t₂ (Finset.mem_filter.mp ht₂).2) :=
      congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal heq
    have hhom := ringHom_to_zmod_eq_of_ker_eq _ _ hker
    have hθ_eq := congrArg (fun φ : 𝓞 K →+* ZMod p => φ θO) hhom
    rwa [mkHom_theta t₁ (Finset.mem_filter.mp ht₁).2,
      mkHom_theta t₂ (Finset.mem_filter.mp ht₂).2] at hθ_eq
  · change v ∈ (pPlaces K p).filter (fun w => w.f = 1) at hv
    rw [Finset.mem_filter, mem_pPlaces] at hv
    rcases hv with ⟨hv_res, hvf⟩
    have hp_mem : (p : 𝓞 K) ∈ v.asIdeal := (v.prime_mem_iff p hp).mpr hv_res
    have hp_quot : ((p : ℕ) : 𝓞 K ⧸ v.asIdeal) = 0 := by
      change Ideal.Quotient.mk v.asIdeal (p : 𝓞 K) = 0
      rwa [Ideal.Quotient.eq_zero_iff_mem]
    have hv_card : Nat.card (𝓞 K ⧸ v.asIdeal) = p := by
      change v.asIdeal.absNorm = p
      rw [v.absNorm_eq, hv_res, hvf, pow_one]
    have : Finite (𝓞 K ⧸ v.asIdeal) := Nat.finite_of_card_ne_zero (by rw [hv_card]; exact hp.ne_zero)
    have : Nontrivial (𝓞 K ⧸ v.asIdeal) :=
      Finite.one_lt_card_iff_nontrivial.mp (by rw [hv_card]; exact hp.one_lt)
    let ι : ZMod p →+* (𝓞 K ⧸ v.asIdeal) :=
      { toFun := fun z => ((z.val : ℕ) : 𝓞 K ⧸ v.asIdeal)
        map_zero' := by simp
        map_one' := by rw [ZMod.val_one p, Nat.cast_one]
        map_add' := fun a b => by
          rw [ZMod.val_add]
          have hdiv := (Nat.mod_add_div (a.val + b.val) p).symm
          have hcast := congrArg (fun n : ℕ => (n : 𝓞 K ⧸ v.asIdeal)) hdiv
          push_cast at hcast
          rw [hp_quot, zero_mul, add_zero] at hcast
          exact hcast.symm
        map_mul' := fun a b => by
          rw [ZMod.val_mul]
          have hdiv := (Nat.mod_add_div (a.val * b.val) p).symm
          have hcast := congrArg (fun n : ℕ => (n : 𝓞 K ⧸ v.asIdeal)) hdiv
          push_cast at hcast
          rw [hp_quot, zero_mul, add_zero] at hcast
          exact hcast.symm }
    have hι_bij : Function.Bijective ι := by
      let _ := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
      exact (Fintype.bijective_iff_injective_and_card ι).mpr
        ⟨ι.injective, by
          rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_zmod, hv_card]⟩
    let e : ZMod p ≃+* (𝓞 K ⧸ v.asIdeal) := RingEquiv.ofBijective ι hι_bij
    let φ_v : 𝓞 K →+* ZMod p := e.symm.toRingHom.comp (Ideal.Quotient.mk v.asIdeal)
    let t : ZMod p := φ_v θO
    have ht_root : evalCubicRing (ZMod p) c t = 0 := by
      have hθ0 : evalCubicRing (𝓞 K) c θO = 0 := by
        apply IsFractionRing.injective (𝓞 K) K
        unfold evalCubicRing
        simp only [map_add, map_mul, map_pow, map_intCast, map_zero]
        have hr := aeval_root_cubicPolyInt c
        unfold cubicPolyInt at hr
        simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at hr
        have hθ : algebraMap (𝓞 K) K θO = AdjoinRoot.root (cubicPolyRat c) := rfl
        rw [hθ]
        simpa using hr
      have hmap := map_evalCubicRing φ_v c θO
      rw [hθ0, map_zero] at hmap
      exact hmap.symm
    have hker_φ : RingHom.ker φ_v = v.asIdeal := by
      ext x
      simp only [RingHom.mem_ker, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem, φ_v]
    have hφ_eq_mk : φ_v = mkHom t ht_root := by
      ext x
      have hx_eq := congrArg φ_v (haeval_polyOf x)
      rw [map_mul, map_natCast] at hx_eq
      -- Evaluate φ_v (aeval θO (polyOf x)) = eval₂ _ t (polyOf x)
      have haev : φ_v (Polynomial.aeval θO (polyOf x)) =
          Polynomial.eval₂ (Int.castRingHom (ZMod p)) t (polyOf x) := by
        rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
        congr 1
        ext n; simp
      rw [haev] at hx_eq
      change φ_v x = (N_bad : ZMod p)⁻¹ * Polynomial.eval₂ (Int.castRingHom (ZMod p)) t (polyOf x)
      rw [hx_eq, ← mul_assoc, inv_mul_cancel₀ hNp_ne, one_mul]
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht_root⟩, ?_⟩
    apply IsDedekindDomain.HeightOneSpectrum.ext
    change RingHom.ker (mkHom t ht_root) = v.asIdeal
    rw [← hφ_eq_mk, hker_φ]

/-! ### Section 2: Rectangular Newman Contour Tauberian Theorem and `eulerProductAdic` -/

private def rectBoundary (f : ℂ → ℂ) (a b T : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
    (∫ x : ℝ in a..b, f ((x : ℂ) + (T : ℂ) * Complex.I)) +
    Complex.I • (∫ y : ℝ in (-T)..T, f ((b : ℂ) + (y : ℂ) * Complex.I)) -
    Complex.I • (∫ y : ℝ in (-T)..T, f ((a : ℂ) + (y : ℂ) * Complex.I))

private def rectBorder (a b T : ℝ) : Set ℂ :=
  {z : ℂ | (z.re ∈ uIcc a b ∧ (z.im = -T ∨ z.im = T)) ∨
    ((z.re = a ∨ z.re = b) ∧ z.im ∈ uIcc (-T) T)}

private lemma rectBorder_subset_uIcc {a b T : ℝ} :
    rectBorder a b T ⊆ Set.uIcc a b ×ℂ Set.uIcc (-T) T := by
  intro z hz
  rcases hz with ⟨hre, him | him⟩ | ⟨hre | hre, him⟩
  · exact ⟨hre, him ▸ Set.left_mem_uIcc⟩
  · exact ⟨hre, him ▸ Set.right_mem_uIcc⟩
  · exact ⟨hre ▸ Set.left_mem_uIcc, him⟩
  · exact ⟨hre ▸ Set.right_mem_uIcc, him⟩

private lemma zero_not_mem_rectBorder {a b T : ℝ} (ha : a < 0) (hb : 0 < b) (hT : 0 < T) :
    (0 : ℂ) ∉ rectBorder a b T := by
  intro hmem
  rcases hmem with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> simp at * <;> linarith

private lemma continuousOn_horiz_of_rectBorder {f : ℂ → ℂ} {a b T : ℝ}
    (hf : ContinuousOn f (rectBorder a b T)) :
    ContinuousOn (fun x : ℝ => f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) (uIcc a b) ∧
      ContinuousOn (fun x : ℝ => f ((x : ℂ) + (T : ℂ) * Complex.I)) (uIcc a b) := by
  have h1 : Continuous (fun x : ℝ => (x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have h2 : Continuous (fun x : ℝ => (x : ℂ) + (T : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  refine ⟨hf.comp h1.continuousOn (fun x hx => Or.inl ⟨by simpa using hx, Or.inl (by simp)⟩),
    hf.comp h2.continuousOn (fun x hx => Or.inl ⟨by simpa using hx, Or.inr (by simp)⟩)⟩

private lemma continuousOn_vert_of_rectBorder {f : ℂ → ℂ} {a b T : ℝ}
    (hf : ContinuousOn f (rectBorder a b T)) :
    ContinuousOn (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * Complex.I)) (uIcc (-T) T) ∧
      ContinuousOn (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * Complex.I)) (uIcc (-T) T) := by
  have h1 : Continuous (fun y : ℝ => (a : ℂ) + (y : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have h2 : Continuous (fun y : ℝ => (b : ℂ) + (y : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  refine ⟨hf.comp h1.continuousOn (fun y hy => Or.inr ⟨Or.inl (by simp), by simpa using hy⟩),
    hf.comp h2.continuousOn (fun y hy => Or.inr ⟨Or.inr (by simp), by simpa using hy⟩)⟩

private lemma rectBoundary_congr {f g : ℂ → ℂ} {a b T : ℝ}
    (heq : ∀ z ∈ rectBorder a b T, f z = g z) :
    rectBoundary f a b T = rectBoundary g a b T := by
  unfold rectBoundary
  rw [intervalIntegral.integral_congr
      (fun x hx => heq _ (Or.inl ⟨by simpa using hx, Or.inl (by simp)⟩)),
    intervalIntegral.integral_congr
      (fun x hx => heq _ (Or.inl ⟨by simpa using hx, Or.inr (by simp)⟩)),
    intervalIntegral.integral_congr
      (fun y hy => heq _ (Or.inr ⟨Or.inr (by simp), by simpa using hy⟩)),
    intervalIntegral.integral_congr
      (fun y hy => heq _ (Or.inr ⟨Or.inl (by simp), by simpa using hy⟩))]

private lemma rectBoundary_add {f g : ℂ → ℂ} {a b T : ℝ}
    (hf : ContinuousOn f (rectBorder a b T)) (hg : ContinuousOn g (rectBorder a b T)) :
    rectBoundary (fun z => f z + g z) a b T = rectBoundary f a b T + rectBoundary g a b T := by
  obtain ⟨hfh1, hfh2⟩ := continuousOn_horiz_of_rectBorder hf
  obtain ⟨hgh1, hgh2⟩ := continuousOn_horiz_of_rectBorder hg
  obtain ⟨hfv1, hfv2⟩ := continuousOn_vert_of_rectBorder hf
  obtain ⟨hgv1, hgv2⟩ := continuousOn_vert_of_rectBorder hg
  unfold rectBoundary
  rw [intervalIntegral.integral_add hfh1.intervalIntegrable hgh1.intervalIntegrable,
    intervalIntegral.integral_add hfh2.intervalIntegrable hgh2.intervalIntegrable,
    intervalIntegral.integral_add hfv2.intervalIntegrable hgv2.intervalIntegrable,
    intervalIntegral.integral_add hfv1.intervalIntegrable hgv1.intervalIntegrable]
  simp only [smul_eq_mul]
  ring

private lemma rectBoundary_const_mul (d : ℂ) (f : ℂ → ℂ) (a b T : ℝ) :
    rectBoundary (fun z => d * f z) a b T = d * rectBoundary f a b T := by
  unfold rectBoundary
  simp only [intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

private lemma rectBoundary_eq_zero_of_differentiableOn {f : ℂ → ℂ} {U : Set ℂ}
    {a b T : ℝ}
    (hsub : uIcc a b ×ℂ uIcc (-T) T ⊆ U) (hf : DifferentiableOn ℂ f U) :
    rectBoundary f a b T = 0 := by
  let z : ℂ := (a : ℂ) + ((-T : ℝ) : ℂ) * Complex.I
  let w : ℂ := (b : ℂ) + (T : ℂ) * Complex.I
  have hz_re : z.re = a := by simp [z]
  have hz_im : z.im = -T := by simp [z]
  have hw_re : w.re = b := by simp [w]
  have hw_im : w.im = T := by simp [w]
  have hrect : DifferentiableOn ℂ f ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) := by
    rw [hz_re, hw_re, hz_im, hw_im]
    exact hf.mono hsub
  have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z w hrect
  simpa only [rectBoundary, hz_re, hz_im, hw_re, hw_im] using h0

private lemma vertical_inv_integral {δ : ℝ} (hδ : δ ≠ 0) (T : ℝ) :
    (∫ y : ℝ in (-T)..T, ((δ : ℂ) + (y : ℂ) * Complex.I)⁻¹) =
      ((2 * Real.arctan (T / δ) : ℝ) : ℂ) := by
  have hden_pos : ∀ y : ℝ, 0 < δ ^ 2 + y ^ 2 := fun y =>
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hδ) (sq_nonneg y)
  have hinv_eq : ∀ y : ℝ,
      ((δ : ℂ) + (y : ℂ) * Complex.I)⁻¹ =
        ((δ / (δ ^ 2 + y ^ 2) : ℝ) : ℂ) -
          Complex.I * ((y / (δ ^ 2 + y ^ 2) : ℝ) : ℂ) := by
    intro y
    have hden_ne_c : ((δ ^ 2 + y ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hden_pos y).ne'
    have hmul :
        ((δ : ℂ) + (y : ℂ) * Complex.I) *
          (((δ / (δ ^ 2 + y ^ 2) : ℝ) : ℂ) -
            Complex.I * ((y / (δ ^ 2 + y ^ 2) : ℝ) : ℂ)) = 1 := by
      push_cast
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc ((δ : ℂ) + (y : ℂ) * Complex.I) *
            ((δ : ℂ) / ((δ ^ 2 : ℂ) + (y ^ 2 : ℂ)) -
              Complex.I * ((y : ℂ) / ((δ ^ 2 : ℂ) + (y ^ 2 : ℂ))))
          = ((δ : ℂ) ^ 2 - (y : ℂ) ^ 2 * (Complex.I * Complex.I)) /
              ((δ ^ 2 : ℂ) + (y ^ 2 : ℂ)) := by ring
        _ = ((δ : ℂ) ^ 2 + (y : ℂ) ^ 2) / ((δ ^ 2 : ℂ) + (y ^ 2 : ℂ)) := by rw [hI2]; ring
        _ = 1 := div_self (by simpa using hden_ne_c)
    have hne_z : (δ : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
    apply mul_left_cancel₀ hne_z
    rw [mul_inv_cancel₀ hne_z, hmul]
  simp_rw [hinv_eq]
  have hc1 : Continuous (fun y : ℝ => ((δ / (δ ^ 2 + y ^ 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (continuous_const.div (continuous_const.add (continuous_pow 2)) fun y => (hden_pos y).ne')
  have hc2 : Continuous (fun y : ℝ => Complex.I * ((y / (δ ^ 2 + y ^ 2) : ℝ) : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_id.div (continuous_const.add (continuous_pow 2)) fun y => (hden_pos y).ne'))
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  have hint_re :
      (∫ y : ℝ in (-T)..T, ((δ / (δ ^ 2 + y ^ 2) : ℝ) : ℂ)) =
        ((2 * Real.arctan (T / δ) : ℝ) : ℂ) := by
    have hreal : (∫ y : ℝ in (-T)..T, δ / (δ ^ 2 + y ^ 2)) = 2 * Real.arctan (T / δ) := by
      have hInt : IntervalIntegrable (fun y : ℝ => δ / (δ ^ 2 + y ^ 2)) volume (-T) T :=
        (continuous_const.div (continuous_const.add (continuous_pow 2))
          fun y => (hden_pos y).ne').intervalIntegrable _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ => Real.arctan (y / δ))
        (f' := fun y : ℝ => δ / (δ ^ 2 + y ^ 2))
        (fun y _ => by
          have hd := ((hasDerivAt_id' y).div_const δ).arctan
          refine hd.congr_deriv ?_
          field_simp [hδ, (hden_pos y).ne'])
        hInt
      rw [hftc, neg_div, Real.arctan_neg]; ring
    rw [intervalIntegral.integral_ofReal, hreal]
  have hint_im : (∫ y : ℝ in (-T)..T, ((y / (δ ^ 2 + y ^ 2) : ℝ) : ℂ)) = 0 := by
    have hreal : (∫ y : ℝ in (-T)..T, y / (δ ^ 2 + y ^ 2)) = 0 := by
      have hInt : IntervalIntegrable (fun y : ℝ => y / (δ ^ 2 + y ^ 2)) volume (-T) T :=
        (continuous_id.div (continuous_const.add (continuous_pow 2))
          fun y => (hden_pos y).ne').intervalIntegrable _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ => (1 / 2 : ℝ) * Real.log (δ ^ 2 + y ^ 2))
        (f' := fun y : ℝ => y / (δ ^ 2 + y ^ 2))
        (fun y _ => by
          have hpoly : HasDerivAt (fun u : ℝ => δ ^ 2 + u ^ 2) (2 * y) y := by
            simpa using ((hasDerivAt_pow 2 y).const_add (δ ^ 2))
          have hd := (hpoly.log (hden_pos y).ne').const_mul (1 / 2 : ℝ)
          refine hd.congr_deriv ?_
          field_simp [(hden_pos y).ne'])
        hInt
      rw [hftc, neg_sq, sub_self]
    rw [intervalIntegral.integral_ofReal, hreal, Complex.ofReal_zero]
  rw [hint_re, hint_im, mul_zero, sub_zero]

private lemma horiz_inv_diff_integral (a b : ℝ) {T : ℝ} (hT : T ≠ 0) :
    (∫ x : ℝ in a..b, ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)⁻¹) -
      (∫ x : ℝ in a..b, ((x : ℂ) + (T : ℂ) * Complex.I)⁻¹) =
      Complex.I * ((2 * (Real.arctan (b / T) - Real.arctan (a / T)) : ℝ) : ℂ) := by
  have hden_pos : ∀ x : ℝ, 0 < x ^ 2 + T ^ 2 := fun x =>
    add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hT)
  have hdiff_pt : ∀ x : ℝ,
      ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)⁻¹ - ((x : ℂ) + (T : ℂ) * Complex.I)⁻¹ =
        Complex.I * ((2 * T / (x ^ 2 + T ^ 2) : ℝ) : ℂ) := by
    intro x
    have hden_ne_c : ((x ^ 2 + T ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hden_pos x).ne'
    have hz1 : (x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I ≠ 0 := fun h0 => by
      have him := congrArg Complex.im h0; simp at him; exact hT him
    have hz2 : (x : ℂ) + (T : ℂ) * Complex.I ≠ 0 := fun h0 => by
      have him := congrArg Complex.im h0; simp at him; exact hT him
    apply mul_left_cancel₀ (mul_ne_zero hz1 hz2)
    have hprod : ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) * ((x : ℂ) + (T : ℂ) * Complex.I) =
        ((x ^ 2 + T ^ 2 : ℝ) : ℂ) := by
      push_cast
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc ((x : ℂ) + -(T : ℂ) * Complex.I) * ((x : ℂ) + (T : ℂ) * Complex.I)
          = (x : ℂ) ^ 2 - (T : ℂ) ^ 2 * (Complex.I * Complex.I) := by ring
        _ = (x : ℂ) ^ 2 + (T : ℂ) ^ 2 := by rw [hI2]; ring
    calc (((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) * ((x : ℂ) + (T : ℂ) * Complex.I)) *
          (((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)⁻¹ - ((x : ℂ) + (T : ℂ) * Complex.I)⁻¹)
        = (((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) * ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)⁻¹) *
            ((x : ℂ) + (T : ℂ) * Complex.I) -
          ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) *
            (((x : ℂ) + (T : ℂ) * Complex.I) * ((x : ℂ) + (T : ℂ) * Complex.I)⁻¹) := by ring
      _ = ((x : ℂ) + (T : ℂ) * Complex.I) - ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) := by
          rw [mul_inv_cancel₀ hz1, mul_inv_cancel₀ hz2, one_mul, mul_one]
      _ = Complex.I * ((2 * T : ℝ) : ℂ) := by push_cast; ring
      _ = (((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) * ((x : ℂ) + (T : ℂ) * Complex.I)) *
            (Complex.I * ((2 * T / (x ^ 2 + T ^ 2) : ℝ) : ℂ)) := by
          rw [hprod]
          push_cast at hden_ne_c ⊢
          field_simp [hden_ne_c]
  have hc1 : Continuous (fun x : ℝ => ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)⁻¹) := by
    refine (Complex.continuous_ofReal.add continuous_const).inv₀ fun x h0 => hT ?_
    have him := congrArg Complex.im h0; simp at him; exact him
  have hc2 : Continuous (fun x : ℝ => ((x : ℂ) + (T : ℂ) * Complex.I)⁻¹) := by
    refine (Complex.continuous_ofReal.add continuous_const).inv₀ fun x h0 => hT ?_
    have him := congrArg Complex.im h0; simp at him; exact him
  rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable a b) (hc2.intervalIntegrable a b)]
  simp_rw [hdiff_pt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  congr 2
  have hInt : IntervalIntegrable (fun x : ℝ => 2 * T / (x ^ 2 + T ^ 2)) volume a b :=
    (continuous_const.div ((continuous_pow 2).add continuous_const)
      fun x => (hden_pos x).ne').intervalIntegrable a b
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => 2 * Real.arctan (x / T))
    (f' := fun x : ℝ => 2 * T / (x ^ 2 + T ^ 2))
    (fun x _ => by
      have hd := (((hasDerivAt_id' x).div_const T).arctan).const_mul 2
      refine hd.congr_deriv ?_
      field_simp [hT, (hden_pos x).ne']
      ring)
    hInt
  linarith [hftc]

private lemma rectBoundary_inv_zero {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    rectBoundary (fun z : ℂ => z⁻¹) (-δ) R R = (2 * Real.pi : ℂ) * Complex.I := by
  unfold rectBoundary
  rw [horiz_inv_diff_integral (-δ) R hR.ne',
    vertical_inv_integral hR.ne' R,
    vertical_inv_integral (neg_ne_zero.mpr hδ.ne') R]
  simp only [smul_eq_mul, div_self hR.ne', neg_div, div_neg, Real.arctan_neg, Real.arctan_one]
  have hinv_arc : Real.arctan (R / δ) = Real.pi / 2 - Real.arctan (δ / R) := by
    have h1 := Real.arctan_inv_of_pos (div_pos hδ hR)
    rwa [inv_div] at h1
  rw [hinv_arc]
  push_cast
  ring

private lemma rectBoundary_newman_residue {U : Set ℂ} {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hU : IsOpen U) (hsub : Set.uIcc (-δ) R ×ℂ Set.uIcc (-R) R ⊆ U)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F U) :
    rectBoundary (fun z : ℂ => F z * (z⁻¹ + z / (R : ℂ) ^ 2)) (-δ) R R =
      (2 * Real.pi : ℂ) * Complex.I * F 0 := by
  have h0_mem : (0 : ℂ) ∈ U := by
    apply hsub
    have hre : (0 : ℝ) ∈ Set.uIcc (-δ) R := by
      rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, hR.le⟩
    have him : (0 : ℝ) ∈ Set.uIcc (-R) R := by
      rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, hR.le⟩
    exact ⟨by simpa using hre, by simpa using him⟩
  have hdslope : DifferentiableOn ℂ (dslope F 0) U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds h0_mem)).mpr hF
  let R_hol (z : ℂ) : ℂ := dslope F 0 z + F z * (z / (R : ℂ) ^ 2)
  have hR_diff : DifferentiableOn ℂ R_hol U :=
    hdslope.add (hF.mul (differentiableOn_id.div_const ((R : ℂ) ^ 2)))
  have hnot := zero_not_mem_rectBorder (by linarith : -δ < 0) hR hR
  have hcongr : rectBoundary (fun z : ℂ => F z * (z⁻¹ + z / (R : ℂ) ^ 2)) (-δ) R R =
      rectBoundary (fun z : ℂ => F 0 * z⁻¹ + R_hol z) (-δ) R R := by
    refine rectBoundary_congr fun z hz => ?_
    have hz0 : z ≠ 0 := fun h0 => hnot (h0 ▸ hz)
    have hds := sub_smul_dslope F 0 z
    simp only [sub_zero, smul_eq_mul] at hds
    have hFz : F z = F 0 + z * dslope F 0 z := by linear_combination -hds
    dsimp only [R_hol]
    calc F z * (z⁻¹ + z / (R : ℂ) ^ 2)
        = F z * z⁻¹ + F z * (z / (R : ℂ) ^ 2) := mul_add _ _ _
      _ = (F 0 + z * dslope F 0 z) * z⁻¹ + F z * (z / (R : ℂ) ^ 2) := by rw [← hFz]
      _ = F 0 * z⁻¹ + (dslope F 0 z + F z * (z / (R : ℂ) ^ 2)) := by
          rw [add_mul, mul_comm z (dslope F 0 z), mul_assoc, mul_inv_cancel₀ hz0, mul_one,
            add_assoc]
  have hcont1 : ContinuousOn (fun z : ℂ => F 0 * z⁻¹) (rectBorder (-δ) R R) :=
    continuousOn_const.mul (continuousOn_id.inv₀ fun z hz h0 => hnot (h0 ▸ hz))
  have hcont2 : ContinuousOn R_hol (rectBorder (-δ) R R) :=
    hR_diff.continuousOn.mono (rectBorder_subset_uIcc.trans hsub)
  rw [hcongr, rectBoundary_add hcont1 hcont2,
    rectBoundary_eq_zero_of_differentiableOn hsub hR_diff, add_zero,
    rectBoundary_const_mul, rectBoundary_inv_zero hδ hR]
  ring

private lemma norm_newmanKernel_horiz {R x sgn : ℝ} (hR : 1 ≤ R) (hx : |x| ≤ R)
    (hsgn : |sgn| = 1) :
    let z : ℂ := (x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I
    ‖z⁻¹ + z / (R : ℂ) ^ 2‖ ≤ 3 * |x| / R ^ 2 := by
  intro z
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hsgn_sq : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn, one_pow]
  have him_z : |z.im| = R := by
    dsimp [z]; simp [abs_mul, hsgn, abs_of_pos hR_pos]
  have hR_le_z : R ≤ ‖z‖ := him_z ▸ Complex.abs_im_le_norm z
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (hR_pos.trans_le hR_le_z)
  have hRc_ne : (R : ℂ) ≠ 0 := by exact_mod_cast hR_pos.ne'
  have hid : z⁻¹ + z / (R : ℂ) ^ 2 =
      ((x : ℂ) * ((x : ℂ) + ((2 * sgn * R : ℝ) : ℂ) * Complex.I)) / ((R : ℂ) ^ 2 * z) := by
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hsgn_c : (sgn : ℂ) ^ 2 = 1 := by exact_mod_cast hsgn_sq
    have hnum_eq : (R : ℂ) ^ 2 + z ^ 2 =
        (x : ℂ) * ((x : ℂ) + ((2 * sgn * R : ℝ) : ℂ) * Complex.I) := by
      dsimp only [z]; push_cast
      calc (R : ℂ) ^ 2 + ((x : ℂ) + (sgn : ℂ) * (R : ℂ) * Complex.I) ^ 2
          = (x : ℂ) ^ 2 + 2 * (x : ℂ) * (sgn : ℂ) * (R : ℂ) * Complex.I +
              (R : ℂ) ^ 2 * (1 + (sgn : ℂ) ^ 2 * (Complex.I * Complex.I)) := by ring
        _ = (x : ℂ) * ((x : ℂ) + 2 * (sgn : ℂ) * (R : ℂ) * Complex.I) := by
            rw [hI2, hsgn_c]; ring
    rw [← hnum_eq]
    field_simp [hz_ne, hRc_ne]
  rw [hid, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_of_nonneg hR_pos.le]
  have hnum_le : ‖(x : ℂ) + ((2 * sgn * R : ℝ) : ℂ) * Complex.I‖ ≤ 3 * R := by
    calc ‖(x : ℂ) + ((2 * sgn * R : ℝ) : ℂ) * Complex.I‖
        ≤ ‖(x : ℂ)‖ + ‖((2 * sgn * R : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |x| + 2 * R := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs]
          have : |2 * sgn * R| = 2 * R := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hsgn, mul_one,
              abs_of_pos hR_pos]
          rw [this]
      _ ≤ 3 * R := by linarith
  calc |x| * ‖(x : ℂ) + ((2 * sgn * R : ℝ) : ℂ) * Complex.I‖ / (R ^ 2 * ‖z‖)
      ≤ |x| * (3 * R) / (R ^ 2 * R) := by
        refine div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hnum_le (abs_nonneg x)) (by positivity)
          (mul_le_mul_of_nonneg_left hR_le_z (sq_nonneg R))
    _ = 3 * |x| / R ^ 2 := by field_simp [hR_pos.ne']

private lemma norm_newmanKernel_vert_R {R y sgn : ℝ} (hR : 1 ≤ R) (hy : |y| ≤ R)
    (hsgn : |sgn| = 1) :
    let z : ℂ := ((sgn * R : ℝ) : ℂ) + (y : ℂ) * Complex.I
    ‖z⁻¹ + z / (R : ℂ) ^ 2‖ ≤ 3 / R := by
  intro z
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hre_z : |z.re| = R := by
    dsimp [z]; simp [abs_mul, hsgn, abs_of_pos hR_pos]
  have hR_le_z : R ≤ ‖z‖ := hre_z ▸ Complex.abs_re_le_norm z
  have hz_le_2R : ‖z‖ ≤ 2 * R := by
    dsimp [z]
    calc ‖((sgn * R : ℝ) : ℂ) + (y : ℂ) * Complex.I‖
        ≤ ‖((sgn * R : ℝ) : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = R + |y| := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hsgn, one_mul, abs_of_pos hR_pos,
            norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 2 * R := by linarith
  calc ‖z⁻¹ + z / (R : ℂ) ^ 2‖
      ≤ ‖z⁻¹‖ + ‖z / (R : ℂ) ^ 2‖ := norm_add_le _ _
    _ = ‖z‖⁻¹ + ‖z‖ / R ^ 2 := by
        rw [norm_inv, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
    _ ≤ R⁻¹ + (2 * R) / R ^ 2 :=
        add_le_add (inv_anti₀ hR_pos hR_le_z)
          (div_le_div_of_nonneg_right hz_le_2R (sq_nonneg R))
    _ = 3 / R := by field_simp [hR_pos.ne']; ring

private lemma norm_newmanKernel_vert_delta {δ R y : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hR : 1 ≤ R) (hy : |y| ≤ R) :
    let z : ℂ := ((-δ : ℝ) : ℂ) + (y : ℂ) * Complex.I
    ‖z⁻¹ + z / (R : ℂ) ^ 2‖ ≤ 1 / δ + 2 / R := by
  intro z
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hδ_le_z : δ ≤ ‖z‖ := by
    have : |z.re| = δ := by dsimp [z]; simp [abs_of_pos hδ]
    exact this ▸ Complex.abs_re_le_norm z
  have hz_le : ‖z‖ ≤ 2 * R := by
    dsimp [z]
    calc ‖((-δ : ℝ) : ℂ) + (y : ℂ) * Complex.I‖
        ≤ ‖((-δ : ℝ) : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = δ + |y| := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hδ,
            norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 2 * R := by linarith
  calc ‖z⁻¹ + z / (R : ℂ) ^ 2‖
      ≤ ‖z‖⁻¹ + ‖z‖ / R ^ 2 := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_inv, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
    _ ≤ 1 / δ + (2 * R) / R ^ 2 := by
        rw [one_div]
        exact add_le_add (inv_anti₀ hδ hδ_le_z)
          (div_le_div_of_nonneg_right hz_le (sq_nonneg R))
    _ = 1 / δ + 2 / R := by congr 1; field_simp [hR_pos.ne']

private lemma sum_tail_newman_le {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun k : ℕ => ((N : ℝ) / ((N + 1 + k : ℕ) : ℝ)) ^ σ / ((N + 1 + k : ℕ) : ℝ)) ∧
      (∑' k : ℕ, ((N : ℝ) / ((N + 1 + k : ℕ) : ℝ)) ^ σ / ((N + 1 + k : ℕ) : ℝ)) ≤ 1 / σ := by
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN)
  have hterm_le : ∀ k : ℕ,
      ((N : ℝ) / ((N + 1 + k : ℕ) : ℝ)) ^ σ / ((N + 1 + k : ℕ) : ℝ) ≤
        ((N : ℝ) ^ σ / σ) * (((N + k : ℕ) : ℝ) ^ (-σ) - ((N + k + 1 : ℕ) : ℝ) ^ (-σ)) := by
    intro k
    set a : ℝ := ((N + k : ℕ) : ℝ)
    have ha_pos : 0 < a := by dsimp [a]; positivity
    have hab : a < a + 1 := lt_add_one a
    have hcont : ContinuousOn (fun u : ℝ => -(u ^ (-σ) / σ)) (Icc a (a + 1)) := by
      refine ContinuousOn.neg (ContinuousOn.div_const ?_ σ)
      exact (continuousOn_id.rpow_const fun u hu => Or.inl (ne_of_gt (lt_of_lt_of_le ha_pos hu.1)))
    have hderiv : ∀ u ∈ Ioo a (a + 1),
        HasDerivAt (fun t : ℝ => -(t ^ (-σ) / σ)) (u ^ (-(1 + σ))) u := by
      intro u hu
      have hu_pos : 0 < u := lt_trans ha_pos hu.1
      have hd := ((Real.hasDerivAt_rpow_const (p := -σ) (Or.inl hu_pos.ne')).div_const σ).neg
      refine hd.congr_deriv ?_
      have : -σ - 1 = -(1 + σ) := by ring
      rw [this]
      field_simp [hσ.ne']
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => -(t ^ (-σ) / σ))
      (fun u => u ^ (-(1 + σ))) hab hcont hderiv
    have hξ_pos : 0 < ξ := lt_trans ha_pos hξ_mem.1
    have hslope : (-( (a + 1) ^ (-σ) / σ ) - -(a ^ (-σ) / σ)) / ((a + 1) - a) =
        (a ^ (-σ) - (a + 1) ^ (-σ)) / σ := by ring
    rw [hslope] at hξ_eq
    have hmono : (a + 1) ^ (-(1 + σ)) ≤ ξ ^ (-(1 + σ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hξ_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hξ_pos _)
        (Real.rpow_le_rpow hξ_pos.le hξ_mem.2.le (by linarith))
    have h1 : ((N + 1 + k : ℕ) : ℝ) = a + 1 := by dsimp [a]; push_cast; ring
    have h2 : ((N + k + 1 : ℕ) : ℝ) = a + 1 := by dsimp [a]; push_cast; ring
    rw [h1, h2]
    have hrew : ((N : ℝ) / (a + 1)) ^ σ / (a + 1) = (N : ℝ) ^ σ * (a + 1) ^ (-(1 + σ)) := by
      have ha1_pos : 0 < a + 1 := by linarith
      rw [Real.div_rpow hN_pos.le ha1_pos.le, div_div, ← Real.rpow_add_one ha1_pos.ne',
        div_eq_mul_inv, ← Real.rpow_neg ha1_pos.le]
      congr 2; ring
    rw [hξ_eq] at hmono
    rw [hrew]
    calc (N : ℝ) ^ σ * (a + 1) ^ (-(1 + σ))
        ≤ (N : ℝ) ^ σ * ((a ^ (-σ) - (a + 1) ^ (-σ)) / σ) :=
          mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hN_pos.le σ)
      _ = ((N : ℝ) ^ σ / σ) * (a ^ (-σ) - (a + 1) ^ (-σ)) := by ring
  have hpart : ∀ M : ℕ,
      (∑ k ∈ Finset.range M,
        ((N : ℝ) / ((N + 1 + k : ℕ) : ℝ)) ^ σ / ((N + 1 + k : ℕ) : ℝ)) ≤ 1 / σ := by
    intro M
    calc (∑ k ∈ Finset.range M,
          ((N : ℝ) / ((N + 1 + k : ℕ) : ℝ)) ^ σ / ((N + 1 + k : ℕ) : ℝ))
        ≤ ∑ k ∈ Finset.range M,
            ((N : ℝ) ^ σ / σ) * (((N + k : ℕ) : ℝ) ^ (-σ) - ((N + (k + 1) : ℕ) : ℝ) ^ (-σ)) :=
          Finset.sum_le_sum fun k _ => by simpa [Nat.add_assoc] using hterm_le k
      _ = ((N : ℝ) ^ σ / σ) * (((N : ℝ) ^ (-σ)) - ((N + M : ℕ) : ℝ) ^ (-σ)) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k : ℕ => ((N + k : ℕ) : ℝ) ^ (-σ))]
          simp
      _ ≤ ((N : ℝ) ^ σ / σ) * (N : ℝ) ^ (-σ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ ((N + M : ℕ) : ℝ)) (-σ)]
      _ = 1 / σ := by
          rw [div_mul_eq_mul_div, ← Real.rpow_add hN_pos, add_neg_cancel, Real.rpow_zero]
  have hnn : ∀ k : ℕ, 0 ≤ ((N : ℝ) / ((N + 1 + k : ℕ) : ℝ)) ^ σ / ((N + 1 + k : ℕ) : ℝ) :=
    fun k => by positivity
  have hsum : Summable (fun k : ℕ =>
      ((N : ℝ) / ((N + 1 + k : ℕ) : ℝ)) ^ σ / ((N + 1 + k : ℕ) : ℝ)) :=
    summable_of_sum_range_le hnn hpart
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart⟩

private lemma sum_head_newman_le {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : 0 < σ) :
    (N : ℝ) ^ (-σ) * (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (σ - 1)) ≤
      (N : ℝ) ^ (-σ) + 1 / σ + 1 / (N : ℝ) := by
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN)
  have hmvt_step : ∀ m : ℕ, 1 ≤ m →
      ∃ ξ ∈ Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
        ξ ^ (σ - 1) = (((m + 1 : ℕ) : ℝ) ^ σ - (m : ℝ) ^ σ) / σ := by
    intro m hm
    have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hm)
    have hlt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hcont : ContinuousOn (fun t : ℝ => t ^ σ / σ) (Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :=
      (continuousOn_id.rpow_const fun u hu => Or.inl (ne_of_gt (lt_of_lt_of_le hm_pos hu.1))).div_const σ
    have hderiv : ∀ u ∈ Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ => t ^ σ / σ) (u ^ (σ - 1)) u := by
      intro u hu
      have hu_pos : 0 < u := lt_trans hm_pos hu.1
      refine ((Real.hasDerivAt_rpow_const (p := σ) (Or.inl hu_pos.ne')).div_const σ).congr_deriv ?_
      field_simp [hσ.ne']
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ σ / σ)
      (fun u => u ^ (σ - 1)) hlt hcont hderiv
    refine ⟨ξ, hξ_mem, ?_⟩
    rw [hξ_eq]
    have hdiff1 : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
    rw [hdiff1, div_one, sub_div]
  rcases le_or_gt σ 1 with hσ1 | hσ1
  · -- Case 0 < σ ≤ 1: separate n = 1
    have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
    have hrest : (∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ (σ - 1)) ≤ (N : ℝ) ^ σ / σ := by
      have hbij : (∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ (σ - 1)) =
          ∑ k ∈ Finset.range (N - 1), ((k + 2 : ℕ) : ℝ) ^ (σ - 1) := by
        refine Finset.sum_bij (fun n _ => n - 2)
          (fun n hn => by rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega)
          (fun n₁ hn₁ n₂ hn₂ h => by
            rw [Finset.mem_Icc] at hn₁ hn₂; omega)
          (fun k hk => ⟨k + 2, by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega, by omega⟩)
          (fun n hn => by rw [Finset.mem_Icc] at hn; congr 2; omega)
      rw [hbij]
      calc (∑ k ∈ Finset.range (N - 1), ((k + 2 : ℕ) : ℝ) ^ (σ - 1))
          ≤ ∑ k ∈ Finset.range (N - 1),
              ((((k + 1 + 1 : ℕ) : ℝ) ^ σ - ((k + 1 : ℕ) : ℝ) ^ σ) / σ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            obtain ⟨ξ, hξ_mem, hξ_eq⟩ := hmvt_step (k + 1) (by omega)
            rw [← hξ_eq]
            have hξ_pos : 0 < ξ := lt_trans (by positivity) hξ_mem.1
            have hexp_neg : σ - 1 ≤ 0 := by linarith
            have hk2 : ((k + 2 : ℕ) : ℝ) = ((k + 1 + 1 : ℕ) : ℝ) := rfl
            rw [hk2]
            exact Real.rpow_le_rpow_of_nonpos hξ_pos hξ_mem.2.le hexp_neg
        _ = (((N : ℝ) ^ σ - (1 : ℝ) ^ σ) / σ) := by
            rw [← Finset.sum_div, Finset.sum_range_sub (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ σ)]
            have hN1 : N - 1 + 1 = N := by omega
            simp [hN1]
        _ ≤ (N : ℝ) ^ σ / σ := by
            rw [Real.one_rpow, sub_div]
            linarith [div_pos zero_lt_one hσ]
    have hmul : (N : ℝ) ^ (-σ) * (1 + ∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ (σ - 1)) ≤
        (N : ℝ) ^ (-σ) + 1 / σ := by
      calc (N : ℝ) ^ (-σ) * (1 + ∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ (σ - 1))
          ≤ (N : ℝ) ^ (-σ) * (1 + (N : ℝ) ^ σ / σ) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hN_pos.le _)
        _ = (N : ℝ) ^ (-σ) + ((N : ℝ) ^ (-σ) * (N : ℝ) ^ σ) / σ := by ring
        _ = (N : ℝ) ^ (-σ) + 1 / σ := by
            rw [← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero]
    linarith [one_div_nonneg.mpr hN_pos.le]
  · -- Case 1 < σ: separate n = N
    have hsplit : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega)]
    have hrest : (∑ n ∈ Finset.Icc 1 (N - 1), (n : ℝ) ^ (σ - 1)) ≤ (N : ℝ) ^ σ / σ := by
      have hbij : (∑ n ∈ Finset.Icc 1 (N - 1), (n : ℝ) ^ (σ - 1)) =
          ∑ k ∈ Finset.range (N - 1), ((k + 1 : ℕ) : ℝ) ^ (σ - 1) := by
        refine Finset.sum_bij (fun n _ => n - 1)
          (fun n hn => by rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega)
          (fun n₁ hn₁ n₂ hn₂ h => by rw [Finset.mem_Icc] at hn₁ hn₂; omega)
          (fun k hk => ⟨k + 1, by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega, by omega⟩)
          (fun n hn => by rw [Finset.mem_Icc] at hn; congr 2; omega)
      rw [hbij]
      calc (∑ k ∈ Finset.range (N - 1), ((k + 1 : ℕ) : ℝ) ^ (σ - 1))
          ≤ ∑ k ∈ Finset.range (N - 1),
              ((((k + 1 + 1 : ℕ) : ℝ) ^ σ - ((k + 1 : ℕ) : ℝ) ^ σ) / σ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            obtain ⟨ξ, hξ_mem, hξ_eq⟩ := hmvt_step (k + 1) (by omega)
            rw [← hξ_eq]
            exact Real.rpow_le_rpow (by positivity) hξ_mem.1.le (by linarith)
        _ = (((N : ℝ) ^ σ - (1 : ℝ) ^ σ) / σ) := by
            rw [← Finset.sum_div, Finset.sum_range_sub (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ σ)]
            have hN1 : N - 1 + 1 = N := by omega
            simp [hN1]
        _ ≤ (N : ℝ) ^ σ / σ := by
            rw [Real.one_rpow, sub_div]; linarith [div_pos zero_lt_one hσ]
    have hN_term : (N : ℝ) ^ (-σ) * (N : ℝ) ^ (σ - 1) = 1 / (N : ℝ) := by
      rw [← Real.rpow_add hN_pos, show -σ + (σ - 1) = (-1 : ℝ) by ring,
        Real.rpow_neg_one, one_div]
    have hmul : (N : ℝ) ^ (-σ) * ((N : ℝ) ^ (σ - 1) + ∑ n ∈ Finset.Icc 1 (N - 1), (n : ℝ) ^ (σ - 1)) ≤
        1 / (N : ℝ) + 1 / σ := by
      calc (N : ℝ) ^ (-σ) * ((N : ℝ) ^ (σ - 1) + ∑ n ∈ Finset.Icc 1 (N - 1), (n : ℝ) ^ (σ - 1))
          ≤ (N : ℝ) ^ (-σ) * ((N : ℝ) ^ (σ - 1) + (N : ℝ) ^ σ / σ) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hN_pos.le _)
        _ = (N : ℝ) ^ (-σ) * (N : ℝ) ^ (σ - 1) + ((N : ℝ) ^ (-σ) * (N : ℝ) ^ σ) / σ := by ring
        _ = 1 / (N : ℝ) + 1 / σ := by
            rw [hN_term, ← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero]
    linarith [Real.rpow_nonneg hN_pos.le (-σ)]

set_option maxHeartbeats 1200000 in
/-- **Rectangular Newman Contour Tauberian Theorem at `z = 0`**:
Let `b : ℕ → ℝ` satisfy `b 0 = 0` and `|b n| ≤ C_b / n` for all `n ≥ 1`, with Dirichlet series
`g(z) = ∑'_{n ≥ 1} b_n n^{-z}` on `{z : ℂ | 0 < z.re}`. Suppose there exists `L₀ : ℝ` such that for
every `R ≥ 2`, `g` admits a holomorphic extension `G` to an open rectangle
`(-2δ, R + 1) ×ℂ (-R - 1, R + 1)` (`0 < δ ≤ 1/2`) satisfying `G 0 = L₀`. Then
`∑_{n = 1}^N b_n → L₀` as `N → ∞`. -/
theorem newman_dirichlet_zero_tendsto {b : ℕ → ℝ} {C_b : ℝ} (hC : 0 < C_b)
    (hb : ∀ n : ℕ, 1 ≤ n → |b n| ≤ C_b / (n : ℝ))
    {g : ℂ → ℂ}
    (hg_sum : ∀ {z : ℂ}, 0 < z.re →
      HasSum (fun n : ℕ => if n = 0 then (0 : ℂ) else (b n : ℂ) * (n : ℂ) ^ (-z)) (g z))
    {L₀ : ℝ}
    (hExt : ∀ R : ℝ, 2 ≤ R →
      ∃ (δ : ℝ) (G : ℂ → ℂ),
        0 < δ ∧ δ ≤ 1 / 2 ∧
        DifferentiableOn ℂ G (Ioo (-2 * δ) (R + 1) ×ℂ Ioo (-R - 1) (R + 1)) ∧
        (∀ z ∈ Ioo (-2 * δ) (R + 1) ×ℂ Ioo (-R - 1) (R + 1), 0 < z.re → G z = g z) ∧
        G 0 = (L₀ : ℂ)) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, b n) atTop (𝓝 L₀) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let R : ℝ := max 2 ((60 * C_b + 20) / ε)
  have hR2 : 2 ≤ R := le_max_left _ _
  have hR1 : 1 ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  obtain ⟨δ₀, G, hδ₀_pos, hδ₀_half, hG_diff, hG_eq, hG0⟩ := hExt R hR2
  let V : Set ℂ := Ioo (-2 * δ₀) (R + 1) ×ℂ Ioo (-R - 1) (R + 1)
  have hV_open : IsOpen V := isOpen_Ioo.reProdIm isOpen_Ioo
  -- Bound ‖G‖ on the compact strip [-δ₀, 0] ×ℂ [-R, R] ⊆ V
  let K_strip : Set ℂ := Icc (-δ₀) 0 ×ℂ Icc (-R) R
  have hK_comp : IsCompact K_strip := isCompact_Icc.reProdIm isCompact_Icc
  have hK_nonempty : K_strip.Nonempty :=
    ⟨0, ⟨⟨by simp [hδ₀_pos.le], by simp⟩, ⟨by simp [hR_pos.le], by simp [hR_pos.le]⟩⟩⟩
  have hK_sub_V : K_strip ⊆ V := by
    intro z hz
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  have hG_cont_K : ContinuousOn (fun z : ℂ => ‖G z‖) K_strip :=
    continuous_norm.comp_continuousOn (hG_diff.continuousOn.mono hK_sub_V)
  obtain ⟨z_max, hz_max_mem, hz_max_ge⟩ := hK_comp.exists_isMaxOn hK_nonempty hG_cont_K
  let M_G : ℝ := max 1 ‖G z_max‖
  have hMG_pos : 0 < M_G := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hG_le_MG : ∀ z ∈ K_strip, ‖G z‖ ≤ M_G := fun z hz =>
    (hz_max_ge hz).trans (le_max_right _ _)
  -- Shrink δ so that δ * M_G ≤ 1
  let δ : ℝ := min δ₀ (1 / (M_G + 1))
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by positivity)
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
  have hδ_half : δ ≤ 1 / 2 := hδ_le_δ₀.trans hδ₀_half
  have hδ_MG : δ * M_G ≤ 1 := by
    calc δ * M_G ≤ (1 / (M_G + 1)) * M_G :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hMG_pos.le
      _ ≤ 1 := by rw [one_div, inv_mul_le_iff₀ (by linarith)]; linarith
  let S (N : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 N, b n
  -- Logarithmic growth bound |S N| ≤ C_b * (N : ℝ) ^ (δ / 2) eventually? Even simpler:
  -- |S N| ≤ C_b * (1 + Real.log N), and N ^ (-δ) * (1 + Real.log N) → 0!
  have hS_bound : ∀ N : ℕ, 1 ≤ N → |S N| ≤ C_b * (1 + Real.log (N : ℝ)) := by
    intro N hN
    dsimp only [S]
    have h1 := sum_head_newman_le hN (show (0 : ℝ) < δ / 2 by positivity)
    -- Simpler direct harmonic bound: ∑_{n=1}^N 1/n ≤ 1 + log N
    have hharm : (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
      have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, div_one]
      have hrest : (∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / (n : ℝ)) ≤ Real.log (N : ℝ) := by
        have hbij : (∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / (n : ℝ)) =
            ∑ k ∈ Finset.range (N - 1), (1 : ℝ) / ((k + 2 : ℕ) : ℝ) := by
          refine Finset.sum_bij (fun n _ => n - 2)
            (fun n hn => by rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega)
            (fun n₁ hn₁ n₂ hn₂ h => by rw [Finset.mem_Icc] at hn₁ hn₂; omega)
            (fun k hk => ⟨k + 2, by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega, by omega⟩)
            (fun n hn => by rw [Finset.mem_Icc] at hn; congr 2; omega)
        rw [hbij]
        calc (∑ k ∈ Finset.range (N - 1), (1 : ℝ) / ((k + 2 : ℕ) : ℝ))
            ≤ ∑ k ∈ Finset.range (N - 1),
                (Real.log ((k + 1 + 1 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
              have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
              have hlt : ((k + 1 : ℕ) : ℝ) < ((k + 1 + 1 : ℕ) : ℝ) := by push_cast; linarith
              obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope Real.log (fun u => u⁻¹) hlt
                (Real.continuousOn_log.mono fun u hu => ne_of_gt (lt_of_lt_of_le hk1_pos hu.1))
                (fun u hu => Real.hasDerivAt_log (ne_of_gt (lt_trans hk1_pos hu.1)))
              have hdiff1 : ((k + 1 + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
              rw [hdiff1, div_one] at hξ_eq
              rw [← hξ_eq, one_div]
              exact inv_anti₀ (lt_trans hk1_pos hξ_mem.1) hξ_mem.2.le
          _ = Real.log (N : ℝ) - Real.log 1 := by
              rw [Finset.sum_range_sub (fun k : ℕ => Real.log ((k + 1 : ℕ) : ℝ))]
              have hN1 : N - 1 + 1 = N := by omega
              simp [hN1]
          _ = Real.log (N : ℝ) := by rw [Real.log_one, sub_zero]
      linarith
    calc |∑ n ∈ Finset.Icc 1 N, b n|
        ≤ ∑ n ∈ Finset.Icc 1 N, |b n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, C_b * ((1 : ℝ) / (n : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [mul_one_div]; exact hb n (Finset.mem_Icc.mp hn).1
      _ = C_b * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ C_b * (1 + Real.log (N : ℝ)) := mul_le_mul_of_nonneg_left hharm hC.le
  -- N^(-δ) * (1 + log N) → 0 and 1 / N → 0 as N → ∞
  have htend_N_inv : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have htend_N_rpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (-δ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_rpow_neg_atTop hδ_pos).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have htend_S_decay : Tendsto (fun N : ℕ => (1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ))
      atTop (𝓝 0) := by
    have hlog_le : ∀ᶠ N : ℕ in atTop,
        0 ≤ (1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ) ∧
          (1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ) ≤ (1 + 2 / δ) * (N : ℝ) ^ (-(δ / 2)) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN1
      refine ⟨by positivity, ?_⟩
      have hlog_bd : Real.log (N : ℝ) ≤ (2 / δ) * (N : ℝ) ^ (δ / 2) := by
        have h1 : (δ / 2) * Real.log (N : ℝ) ≤ (N : ℝ) ^ (δ / 2) := by
          calc (δ / 2) * Real.log (N : ℝ)
              ≤ Real.exp ((δ / 2) * Real.log (N : ℝ)) :=
                (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
            _ = (N : ℝ) ^ (δ / 2) := by rw [Real.rpow_def_of_pos hN_pos, mul_comm]
        have hmul2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 / δ by positivity)
        have hcancel : (2 / δ) * ((δ / 2) * Real.log (N : ℝ)) = Real.log (N : ℝ) := by
          field_simp [hδ_pos.ne']
        linarith
      have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ (δ / 2) :=
        Real.one_le_rpow hN1 (half_pos hδ_pos).le
      calc (1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)
          ≤ ((1 + 2 / δ) * (N : ℝ) ^ (δ / 2)) * (N : ℝ) ^ (-δ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hN_pos.le _)
        _ = (1 + 2 / δ) * ((N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (-δ)) := by ring
        _ = (1 + 2 / δ) * (N : ℝ) ^ (-(δ / 2)) := by
            rw [← Real.rpow_add hN_pos]; congr 2; ring
    have hupper : Tendsto (fun N : ℕ => (1 + 2 / δ) * (N : ℝ) ^ (-(δ / 2))) atTop (𝓝 0) := by
      have hcomp : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(δ / 2))) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          (tendsto_rpow_neg_atTop (half_pos hδ_pos)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa only [mul_zero] using hcomp.const_mul (1 + 2 / δ)
    exact squeeze_zero' (hlog_le.mono fun _ h => h.1) (hlog_le.mono fun _ h => h.2) hupper
  -- Main contour estimate for all N ≥ 2
  have hmain_bd : ∀ N : ℕ, 2 ≤ N →
      2 * Real.pi * |S N - L₀| ≤
        (42 * C_b + 6) / R +
          12 * C_b * ((N : ℝ) ^ (-δ) + 1 / (N : ℝ)) +
          12 * C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)) +
          2 * R * (1 / δ + 2 / R) *
            (M_G * (N : ℝ) ^ (-δ) + C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ))) := by
    intro N hN2
    have hN1 : 1 ≤ N := by omega
    have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN1)
    have hNc_ne : (N : ℂ) ≠ 0 := by exact_mod_cast hN_pos.ne'
    let K_R (z : ℂ) : ℂ := z⁻¹ + z / (R : ℂ) ^ 2
    let F_N (z : ℂ) : ℂ := (G z - (S N : ℂ)) * (N : ℂ) ^ z
    have hFN_diff : DifferentiableOn ℂ F_N V := by
      have hNz_diff : Differentiable ℂ (fun z : ℂ => (N : ℂ) ^ z) := by
        have hfn : (fun z : ℂ => (N : ℂ) ^ z) =
            fun z : ℂ => Complex.exp (z * (Real.log (N : ℝ) : ℂ)) := by
          ext z
          rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (by exact_mod_cast hN_pos.ne'),
            ← Complex.ofReal_log hN_pos.le, mul_comm]
        rw [hfn]
        exact ((differentiable_id.mul_const _).cexp)
      exact (hG_diff.sub (differentiableOn_const _)).mul hNz_diff.differentiableOn
    have hsub_rect : Set.uIcc (-δ) R ×ℂ Set.uIcc (-R) R ⊆ V := by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
      intro z hz
      exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
        ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
    have hres := rectBoundary_newman_residue hδ_pos hR_pos hV_open hsub_rect hFN_diff
    have hFN0 : F_N 0 = ((L₀ - S N : ℝ) : ℂ) := by
      dsimp only [F_N]; rw [hG0, Complex.cpow_zero, mul_one]; push_cast; ring
    rw [hFN0] at hres
    -- Construct entire H_N for the finite head sum
    let φ_N (z : ℂ) : ℂ :=
      -(∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (1 - (n : ℂ) ^ (-z))) * (N : ℂ) ^ z
    have hφ_diff : Differentiable ℂ φ_N := by
      have hNz : Differentiable ℂ (fun z : ℂ => (N : ℂ) ^ z) := by
        have hfn : (fun z : ℂ => (N : ℂ) ^ z) =
            fun z : ℂ => Complex.exp (z * (Real.log (N : ℝ) : ℂ)) := by
          ext z
          rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (by exact_mod_cast hN_pos.ne'),
            ← Complex.ofReal_log hN_pos.le, mul_comm]
        rw [hfn]; exact (differentiable_id.mul_const _).cexp
      have hsum_diff : Differentiable ℂ
          (fun z : ℂ => ∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (1 - (n : ℂ) ^ (-z))) := by
        refine Differentiable.fun_sum fun n hn => ?_
        have hn_pos : 0 < (n : ℝ) := by
          exact_mod_cast (lt_of_lt_of_le zero_lt_one (Finset.mem_Icc.mp hn).1)
        have hfn : (fun z : ℂ => (b n : ℂ) * (1 - (n : ℂ) ^ (-z))) =
            fun z : ℂ => (b n : ℂ) * (1 - Complex.exp ((-z) * (Real.log (n : ℝ) : ℂ))) := by
          ext z
          congr 2
          rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_pos.ne'),
            ← Complex.ofReal_log hn_pos.le, mul_comm]
        rw [hfn]
        exact (((differentiable_id.neg.mul_const _).cexp).const_sub 1).const_mul _
      exact hsum_diff.neg.mul hNz
    have hφ0 : φ_N 0 = 0 := by dsimp [φ_N]; simp
    let H_N (z : ℂ) : ℂ := dslope φ_N 0 z + φ_N z * (z / (R : ℂ) ^ 2)
    have hH_diff : Differentiable ℂ H_N := by
      have hds : DifferentiableOn ℂ (dslope φ_N 0) univ :=
        (Complex.differentiableOn_dslope Filter.univ_mem).mpr hφ_diff.differentiableOn
      exact (differentiableOn_univ.mp hds).add
        (hφ_diff.mul (differentiable_id.div_const ((R : ℂ) ^ 2)))
    have hH_zero_rect : rectBoundary H_N (-R) R R = 0 :=
      rectBoundary_eq_zero_of_differentiableOn (Set.subset_univ _) hH_diff.differentiableOn
    have hH_eq_ne : ∀ {z : ℂ}, z ≠ 0 → H_N z = φ_N z * K_R z := by
      intro z hz
      have hds := sub_smul_dslope φ_N 0 z
      rw [hφ0] at hds; simp only [sub_zero, smul_eq_mul] at hds
      have hd_eq : dslope φ_N 0 z = φ_N z * z⁻¹ := by
        apply mul_left_cancel₀ hz
        rw [← mul_assoc, mul_comm z (φ_N z), mul_assoc, mul_inv_cancel₀ hz, mul_one]
        linear_combination hds
      dsimp only [H_N, K_R]
      rw [hd_eq, mul_add]
    have hφ_alt : ∀ z : ℂ,
        φ_N z = ((∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z)) - (S N : ℂ)) * (N : ℂ) ^ z := by
      intro z
      dsimp only [φ_N, S]
      push_cast
      have : ∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (1 - (n : ℂ) ^ (-z)) =
          (∑ n ∈ Finset.Icc 1 N, (b n : ℂ)) -
            ∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => by ring
      rw [this]; ring
    -- Norm bounds for N^z and n^(-z) * N^z
    have hnorm_cpow : ∀ {y : ℝ}, 0 < y → ∀ z : ℂ, ‖(y : ℂ) ^ z‖ = y ^ z.re := by
      intro y hy z
      have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
      rw [Complex.cpow_def_of_ne_zero hyc, ← Complex.ofReal_log hy.le, Complex.norm_exp]
      have : ((Real.log y : ℂ) * z).re = z.re * Real.log y := by simp [mul_comm]
      rw [this, Real.rpow_def_of_pos hy, mul_comm]
    have hnorm_nat_cpow : ∀ {m : ℕ}, 1 ≤ m → ∀ z : ℂ, ‖(m : ℂ) ^ z‖ = (m : ℝ) ^ z.re := by
      intro m hm z
      rw [← Complex.ofReal_natCast]
      exact hnorm_cpow (by exact_mod_cast (lt_of_lt_of_le zero_lt_one hm)) z
    -- Pointwise tail bound on Re(z) > 0 in V
    have hdiff_pos_le : ∀ {z : ℂ}, z ∈ V → 0 < z.re →
        ‖F_N z * K_R z - H_N z‖ ≤ (C_b / z.re) * ‖K_R z‖ := by
      intro z hzV hz_re
      have hz0 : z ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hz_re; exact lt_irrefl 0 hz_re
      rw [hH_eq_ne hz0, hφ_alt z]
      have hsub_F : F_N z * K_R z -
          (((∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z)) - (S N : ℂ)) * (N : ℂ) ^ z) * K_R z =
          ((g z - ∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z)) * (N : ℂ) ^ z) * K_R z := by
        dsimp only [F_N]; rw [hG_eq z hzV hz_re]; ring
      rw [hsub_F, norm_mul, norm_mul, hnorm_nat_cpow hN1 z]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      -- Tail of HasSum hg_sum hz_re
      let f_term (n : ℕ) : ℂ := if n = 0 then 0 else (b n : ℂ) * (n : ℂ) ^ (-z)
      have hsum_f := hg_sum hz_re
      have hhead : ∑ n ∈ Finset.range (N + 1), f_term n =
          ∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z) := by
        have hr : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hr, Finset.sum_insert (by simp)]
        have hf0 : f_term 0 = 0 := rfl
        rw [hf0, zero_add]
        exact Finset.sum_congr rfl fun n hn => ite_eq_right (by have := (Finset.mem_Icc.mp hn).1; omega)
      have hshift_sum : HasSum (fun k : ℕ => f_term (k + (N + 1)))
          (g z - ∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z)) := by
        rw [← hhead]
        have hsum_f' : HasSum f_term
            ((g z - ∑ n ∈ Finset.range (N + 1), f_term n) +
              ∑ n ∈ Finset.range (N + 1), f_term n) := by
          simpa only [sub_add_cancel] using hsum_f
        exact (hasSum_nat_add_iff (f := f_term) (N + 1)).mpr hsum_f'
      obtain ⟨htail_summable, htail_le⟩ := sum_tail_newman_le hN1 hz_re
      have hnorm_tail :
          ‖g z - ∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z)‖ * (N : ℝ) ^ z.re ≤
            C_b * ∑' k : ℕ, ((N : ℝ) / ((N + 1 + k : ℕ) : ℝ)) ^ z.re / ((N + 1 + k : ℕ) : ℝ) := by
        have h1 : ‖g z - ∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z)‖ ≤
            ∑' k : ℕ, (C_b / ((N + 1 + k : ℕ) : ℝ)) * ((N + 1 + k : ℕ) : ℝ) ^ (-z.re) := by
          rw [← hshift_sum.tsum_eq]
          have hmaj : Summable (fun k : ℕ =>
              (C_b / ((N + 1 + k : ℕ) : ℝ)) * ((N + 1 + k : ℕ) : ℝ) ^ (-z.re)) := by
            have heq_fn : (fun k : ℕ =>
                (C_b / ((N + 1 + k : ℕ) : ℝ)) * ((N + 1 + k : ℕ) : ℝ) ^ (-z.re)) =
                fun k : ℕ => (C_b * (N : ℝ) ^ (-z.re)) *
                  (((N : ℝ) / ((N + 1 + k : ℕ) : ℝ)) ^ z.re / ((N + 1 + k : ℕ) : ℝ)) := by
              ext k
              have hm_pos : (0 : ℝ) < ((N + 1 + k : ℕ) : ℝ) := by positivity
              rw [Real.div_rpow hN_pos.le hm_pos.le, Real.rpow_neg hm_pos.le,
                Real.rpow_neg hN_pos.le]
              field_simp [hN_pos.ne', hm_pos.ne', (Real.rpow_pos_of_pos hN_pos z.re).ne',
                (Real.rpow_pos_of_pos hm_pos z.re).ne']
            rw [heq_fn]
            exact htail_summable.mul_left _
          refine norm_tsum_le_tsum_norm ?_ |>.trans (Summable.tsum_le_tsum (fun k => ?_) ?_ hmaj)
          · refine hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
            have hk_ne : k + (N + 1) ≠ 0 := by omega
            dsimp only [f_term]
            rw [ite_eq_right hk_ne, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              show ((k + (N + 1) : ℕ) : ℂ) = (((N + 1 + k : ℕ) : ℝ) : ℂ) by push_cast; ring,
              hnorm_cpow (by positivity : (0 : ℝ) < ((N + 1 + k : ℕ) : ℝ)), Complex.neg_re,
              show k + (N + 1) = N + 1 + k by omega]
            exact mul_le_mul_of_nonneg_right (hb (N + 1 + k) (by omega))
              (Real.rpow_nonneg (by positivity) _)
          · have hk_ne : k + (N + 1) ≠ 0 := by omega
            dsimp only [f_term]
            rw [ite_eq_right hk_ne, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              show ((k + (N + 1) : ℕ) : ℂ) = (((N + 1 + k : ℕ) : ℝ) : ℂ) by push_cast; ring,
              hnorm_cpow (by positivity : (0 : ℝ) < ((N + 1 + k : ℕ) : ℝ)), Complex.neg_re,
              show k + (N + 1) = N + 1 + k by omega]
            exact mul_le_mul_of_nonneg_right (hb (N + 1 + k) (by omega))
              (Real.rpow_nonneg (by positivity) _)
          · refine hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
            have hk_ne : k + (N + 1) ≠ 0 := by omega
            dsimp only [f_term]
            rw [ite_eq_right hk_ne, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              show ((k + (N + 1) : ℕ) : ℂ) = (((N + 1 + k : ℕ) : ℝ) : ℂ) by push_cast; ring,
              hnorm_cpow (by positivity : (0 : ℝ) < ((N + 1 + k : ℕ) : ℝ)), Complex.neg_re,
              show k + (N + 1) = N + 1 + k by omega]
            exact mul_le_mul_of_nonneg_right (hb (N + 1 + k) (by omega))
              (Real.rpow_nonneg (by positivity) _)
        calc ‖g z - ∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z)‖ * (N : ℝ) ^ z.re
            ≤ (∑' k : ℕ, (C_b / ((N + 1 + k : ℕ) : ℝ)) * ((N + 1 + k : ℕ) : ℝ) ^ (-z.re)) *
                (N : ℝ) ^ z.re :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hN_pos.le _)
          _ = ∑' k : ℕ, C_b * (((N : ℝ) / ((N + 1 + k : ℕ) : ℝ)) ^ z.re / ((N + 1 + k : ℕ) : ℝ)) := by
              rw [← tsum_mul_right]
              refine tsum_congr fun k => ?_
              have hm_pos : (0 : ℝ) < ((N + 1 + k : ℕ) : ℝ) := by positivity
              rw [Real.div_rpow hN_pos.le hm_pos.le, Real.rpow_neg hm_pos.le]
              field_simp [hm_pos.ne', (Real.rpow_pos_of_pos hm_pos z.re).ne']
          _ = C_b * ∑' k : ℕ, ((N : ℝ) / ((N + 1 + k : ℕ) : ℝ)) ^ z.re / ((N + 1 + k : ℕ) : ℝ) :=
              tsum_mul_left
      exact hnorm_tail.trans (by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left htail_le hC.le)
    -- Pointwise head sum bound on Re(z) = -σ < 0
    have hhead_neg_le : ∀ {z : ℂ}, z.re < 0 →
        ‖(∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z)) * (N : ℂ) ^ z‖ ≤
          C_b * ((N : ℝ) ^ z.re + 1 / (-z.re) + 1 / (N : ℝ)) := by
      intro z hz_neg
      set σ : ℝ := -z.re
      have hσ_pos : 0 < σ := by dsimp [σ]; linarith
      rw [norm_mul, hnorm_nat_cpow hN1 z]
      have hsum_le : ‖∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z)‖ ≤
          C_b * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (σ - 1) := by
        calc ‖∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z)‖
            ≤ ∑ n ∈ Finset.Icc 1 N, ‖(b n : ℂ) * (n : ℂ) ^ (-z)‖ := norm_sum_le _ _
          _ ≤ ∑ n ∈ Finset.Icc 1 N, C_b * (n : ℝ) ^ (σ - 1) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
              have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn1)
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_nat_cpow hn1 (-z),
                Complex.neg_re]
              calc |b n| * (n : ℝ) ^ σ
                  ≤ (C_b / (n : ℝ)) * (n : ℝ) ^ σ :=
                    mul_le_mul_of_nonneg_right (hb n hn1) (Real.rpow_nonneg hn_pos.le _)
                _ = C_b * (n : ℝ) ^ (σ - 1) := by
                    rw [div_mul_eq_mul_div, mul_div_assoc, Real.rpow_sub hn_pos, Real.rpow_one]
          _ = C_b * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (σ - 1) := (Finset.mul_sum _ _ _).symm
      have hz_re_eq : z.re = -σ := by dsimp [σ]; ring
      calc ‖∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z)‖ * (N : ℝ) ^ z.re
          ≤ (C_b * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (σ - 1)) * (N : ℝ) ^ (-σ) := by
            rw [hz_re_eq]
            exact mul_le_mul_of_nonneg_right hsum_le (Real.rpow_nonneg hN_pos.le _)
        _ = C_b * ((N : ℝ) ^ (-σ) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (σ - 1)) := by ring
        _ ≤ C_b * ((N : ℝ) ^ (-σ) + 1 / σ + 1 / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_head_newman_le hN1 hσ_pos) hC.le
        _ = C_b * ((N : ℝ) ^ z.re + 1 / (-z.re) + 1 / (N : ℝ)) := by dsimp [σ]; rw [neg_neg]
    -- Decompose 2πi(L₀ - S N) = rectBoundary (F_N * K_R) (-δ) R R - rectBoundary H_N (-R) R R
    have h2pi_eq : (2 * Real.pi : ℂ) * Complex.I * ((L₀ - S N : ℝ) : ℂ) =
        rectBoundary (fun z => F_N z * K_R z) (-δ) R R - rectBoundary H_N (-R) R R := by
      rw [hres, hH_zero_rect, sub_zero]
    -- Split horizontal integrals of F_N * K_R on [-δ, R] and H_N on [-R, R]
    have hcont_FK : ∀ sgn : ℝ, |sgn| = 1 →
        ContinuousOn (fun x : ℝ =>
          F_N ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I) *
            K_R ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)) (Icc (-δ) R) := by
      intro sgn hsgn
      have hL : Continuous (fun x : ℝ => (x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I) :=
        Complex.continuous_ofReal.add continuous_const
      refine (hFN_diff.continuousOn.comp hL.continuousOn fun x hx => ?_).mul ?_
      · exact ⟨⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩,
          ⟨by simp; rcases eq_or_eq_neg_of_abs_eq hsgn with rfl | rfl <;> linarith,
           by simp; rcases eq_or_eq_neg_of_abs_eq hsgn with rfl | rfl <;> linarith⟩⟩
      · refine ((hL.continuousOn.inv₀ fun x _ h0 => ?_).add
          (hL.continuousOn.div_const ((R : ℂ) ^ 2)))
        have him := congrArg Complex.im h0
        simp at him
        rcases him with h0s | h0R
        · rw [h0s, abs_zero] at hsgn; norm_num at hsgn
        · exact hR_pos.ne' h0R
    have hhoriz_bd : ∀ sgn : ℝ, |sgn| = 1 →
        ‖(∫ x : ℝ in (-δ)..R,
            F_N ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I) *
              K_R ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)) -
          (∫ x : ℝ in (-R)..R,
            H_N ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I))‖ ≤
          (15 * C_b + 3) / R +
            3 * C_b * ((N : ℝ) ^ (-δ) + 1 / (N : ℝ)) +
            3 * C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)) := by
      intro sgn hsgn
      let g1 (x : ℝ) : ℂ :=
        F_N ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I) *
          K_R ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)
      let g2 (x : ℝ) : ℂ := H_N ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)
      have hc_g1 : ContinuousOn g1 (Icc (-δ) R) := hcont_FK sgn hsgn
      have hc_g2 : Continuous g2 :=
        hH_diff.continuous.comp (Complex.continuous_ofReal.add continuous_const)
      have hi_g1_neg : IntervalIntegrable g1 volume (-δ) 0 :=
        (hc_g1.mono (by
          rw [Set.uIcc_of_le (by linarith)]
          exact Icc_subset_Icc_right hR_pos.le)).intervalIntegrable
      have hi_g1_pos : IntervalIntegrable g1 volume 0 R :=
        (hc_g1.mono (by
          rw [Set.uIcc_of_le hR_pos.le]
          exact Icc_subset_Icc_left (by linarith))).intervalIntegrable
      have hsp1 : (∫ x : ℝ in (-δ)..R, g1 x) =
          (∫ x : ℝ in (-δ)..0, g1 x) + (∫ x : ℝ in (0 : ℝ)..R, g1 x) :=
        (intervalIntegral.integral_add_adjacent_intervals hi_g1_neg hi_g1_pos).symm
      have hsp2 : (∫ x : ℝ in (-R)..R, g2 x) =
          ((∫ x : ℝ in (-R)..(-δ), g2 x) + (∫ x : ℝ in (-δ)..0, g2 x)) +
            (∫ x : ℝ in (0 : ℝ)..R, g2 x) := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hc_g2.intervalIntegrable (-R) (-δ))
          (hc_g2.intervalIntegrable (-δ) 0),
          intervalIntegral.integral_add_adjacent_intervals (hc_g2.intervalIntegrable (-R) 0)
            (hc_g2.intervalIntegrable 0 R)]
      have hdiff_sp : (∫ x : ℝ in (-δ)..R, g1 x) - (∫ x : ℝ in (-R)..R, g2 x) =
          (∫ x : ℝ in (0 : ℝ)..R, (g1 x - g2 x)) +
            (∫ x : ℝ in (-δ)..0, (g1 x - g2 x)) -
            (∫ x : ℝ in (-R)..(-δ), g2 x) := by
        rw [hsp1, hsp2,
          intervalIntegral.integral_sub hi_g1_pos (hc_g2.intervalIntegrable 0 R),
          intervalIntegral.integral_sub hi_g1_neg (hc_g2.intervalIntegrable (-δ) 0)]
        ring
      rw [hdiff_sp]
      -- Bound piece A: [0, R]
      have hA : ‖∫ x : ℝ in (0 : ℝ)..R, (g1 x - g2 x)‖ ≤ 3 * C_b / R := by
        have hpt : ∀ x ∈ Ι (0 : ℝ) R, ‖g1 x - g2 x‖ ≤ 3 * C_b / R ^ 2 := by
          intro x hx_ioc
          rw [Set.uIoc_of_le hR_pos.le] at hx_ioc
          set z : ℂ := (x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I
          have hzV : z ∈ V := ⟨⟨by simp [z]; linarith [hx_ioc.1], by simp [z]; linarith [hx_ioc.2]⟩,
            ⟨by simp [z]; rcases eq_or_eq_neg_of_abs_eq hsgn with rfl | rfl <;> linarith,
             by simp [z]; rcases eq_or_eq_neg_of_abs_eq hsgn with rfl | rfl <;> linarith⟩⟩
          have hz_re : z.re = x := by simp [z]
          have h1 := hdiff_pos_le hzV (by rw [hz_re]; exact hx_ioc.1)
          have h2 := norm_newmanKernel_horiz hR1 (by rw [abs_of_pos hx_ioc.1]; exact hx_ioc.2) hsgn
          calc ‖g1 x - g2 x‖
              ≤ (C_b / x) * (3 * |x| / R ^ 2) := by
                rw [hz_re] at h1
                exact h1.trans (mul_le_mul_of_nonneg_left h2 (div_nonneg hC.le hx_ioc.1.le))
            _ = 3 * C_b / R ^ 2 := by
                rw [abs_of_pos hx_ioc.1]; field_simp [hx_ioc.1.ne', hR_pos.ne']
        refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans ?_
        rw [sub_zero, abs_of_pos hR_pos]
        exact le_of_eq (by field_simp [hR_pos.ne'])
      -- Bound piece B: [-δ, 0]
      have hB : ‖∫ x : ℝ in (-δ)..0, (g1 x - g2 x)‖ ≤ (3 + 9 * C_b) / R := by
        have hpt : ∀ x ∈ Ι (-δ) (0 : ℝ), ‖g1 x - g2 x‖ ≤ (3 * M_G + 9 * C_b / δ) * (δ / R ^ 2) := by
          intro x hx_ioc
          rw [Set.uIoc_of_le (by linarith)] at hx_ioc
          -- Note x ∈ (-δ, 0]; wait: Ι (-δ) 0 = Ioc (-δ) 0, handle x = 0 separately!
          set z : ℂ := (x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I
          have hz0 : z ≠ 0 := by
            intro h0
            have him := congrArg Complex.im h0; simp [z] at him
            rcases him with hs0 | hR0
            · rw [hs0, abs_zero] at hsgn; norm_num at hsgn
            · exact hR_pos.ne' hR0
          have hg12 : g1 x - g2 x =
              (G z * (N : ℂ) ^ z - (∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z)) * (N : ℂ) ^ z) *
                K_R z := by
            dsimp only [g1, g2, F_N]
            rw [hH_eq_ne hz0, hφ_alt z]
            ring
          rw [hg12, norm_mul]
          have hzK : z ∈ K_strip := ⟨⟨by simp [z]; linarith [hx_ioc.1], by simp [z]; exact hx_ioc.2⟩,
            ⟨by simp [z]; rcases eq_or_eq_neg_of_abs_eq hsgn with rfl | rfl <;> linarith,
             by simp [z]; rcases eq_or_eq_neg_of_abs_eq hsgn with rfl | rfl <;> linarith⟩⟩
          have hGz : ‖G z * (N : ℂ) ^ z‖ ≤ M_G := by
            rw [norm_mul, hnorm_nat_cpow hN1 z]
            have hre_le : z.re ≤ 0 := by simpa [z] using hx_ioc.2
            have hNr : (N : ℝ) ^ z.re ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN1) hre_le
            exact (mul_le_of_le_one_right (norm_nonneg _) hNr).trans (hG_le_MG z hzK)
          have hx_abs : |x| ≤ δ := by rw [abs_of_nonpos hx_ioc.2]; linarith [hx_ioc.1]
          have hKR := norm_newmanKernel_horiz hR1 (hx_abs.trans (by linarith)) hsgn
          rcases eq_or_lt_of_le hx_ioc.2 with rfl | hx_neg
          · -- At x = 0, K_R(0 + sgn*R*I) = 0!
            have hKR0 : ‖K_R z‖ ≤ 0 := by
              dsimp only [K_R]
              exact hKR.trans_eq (by simp)
            have hKR_eq0 : ‖K_R z‖ = 0 := le_antisymm hKR0 (norm_nonneg _)
            rw [hKR_eq0, mul_zero]
            positivity
          · have hz_neg : z.re < 0 := by simpa [z] using hx_neg
            have hnx_pos : 0 < -x := neg_pos.mpr hx_neg
            have hhd := hhead_neg_le hz_neg
            have hz_re : z.re = x := by simp [z]
            rw [hz_re] at hhd
            have habs_x : |x| = -x := abs_of_neg hx_neg
            calc ‖G z * (N : ℂ) ^ z - (∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z)) * (N : ℂ) ^ z‖ *
                  ‖K_R z‖
                ≤ (M_G + C_b * ((N : ℝ) ^ x + 1 / (-x) + 1 / (N : ℝ))) * (3 * (-x) / R ^ 2) := by
                  refine mul_le_mul ((norm_sub_le _ _).trans (add_le_add hGz hhd))
                    (by rwa [habs_x] at hKR) (norm_nonneg _) (by positivity)
              _ = 3 * M_G * (-x) / R ^ 2 +
                    3 * C_b * ((-x) * (N : ℝ) ^ x + 1 + (-x) / (N : ℝ)) / R ^ 2 := by
                  have hx_ne : x ≠ 0 := hx_neg.ne
                  field_simp [hx_ne, hnx_pos.ne', hR_pos.ne']; ring
              _ ≤ 3 * M_G * δ / R ^ 2 + 3 * C_b * (1 + 1 + 1) / R ^ 2 := by
                  have hNx1 : (N : ℝ) ^ x ≤ 1 :=
                    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN1) hx_neg.le
                  have h1 : (-x) * (N : ℝ) ^ x ≤ 1 := by nlinarith
                  have h2 : (-x) / (N : ℝ) ≤ 1 := by
                    rw [div_le_one hN_pos]; linarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN1]
                  have h3 : 3 * M_G * (-x) / R ^ 2 ≤ 3 * M_G * δ / R ^ 2 := by
                    gcongr; linarith [hx_ioc.1]
                  have h4 : 3 * C_b * ((-x) * (N : ℝ) ^ x + 1 + (-x) / (N : ℝ)) / R ^ 2 ≤
                      3 * C_b * (1 + 1 + 1) / R ^ 2 := by
                    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
                      (sq_nonneg R)
                  linarith
              _ = (3 * M_G + 9 * C_b / δ) * (δ / R ^ 2) := by field_simp [hδ_pos.ne']; ring
        refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans ?_
        have hlen : |(0 : ℝ) - (-δ)| = δ := by rw [zero_sub, neg_neg, abs_of_pos hδ_pos]
        rw [hlen]
        have hcalc : (3 * M_G + 9 * C_b / δ) * (δ / R ^ 2) * δ =
            (3 * (δ * M_G) * δ + 9 * C_b * δ) / R ^ 2 := by field_simp [hδ_pos.ne']
        rw [hcalc]
        have hnum_le : 3 * (δ * M_G) * δ + 9 * C_b * δ ≤ 3 + 9 * C_b := by nlinarith
        calc (3 * (δ * M_G) * δ + 9 * C_b * δ) / R ^ 2
            ≤ (3 + 9 * C_b) / R ^ 2 := div_le_div_of_nonneg_right hnum_le (sq_nonneg R)
          _ ≤ (3 + 9 * C_b) / R := by
              refine div_le_div_of_nonneg_left (by positivity) hR_pos ?_
              nlinarith
      -- Bound piece C: [-R, -δ]
      have hC_seg : ‖∫ x : ℝ in (-R)..(-δ), g2 x‖ ≤
          3 * C_b / R + 3 * C_b * ((N : ℝ) ^ (-δ) + 1 / (N : ℝ)) +
            3 * C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)) := by
        have hpt : ∀ x ∈ Ι (-R) (-δ),
            ‖g2 x‖ ≤
              (3 * C_b / R ^ 2) +
                (3 * C_b / R) * ((N : ℝ) ^ (-δ) + 1 / (N : ℝ)) +
                (3 * C_b / R) * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)) := by
          intro x hx_ioc
          rw [Set.uIoc_of_le (by linarith)] at hx_ioc
          set z : ℂ := (x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I
          have hz0 : z ≠ 0 := by
            intro h0; have hre := congrArg Complex.re h0; simp [z] at hre; linarith [hx_ioc.2]
          dsimp only [g2]
          rw [hH_eq_ne hz0, hφ_alt z]
          have hz_re : z.re = x := by simp [z]
          have hz_neg : z.re < 0 := by rw [hz_re]; linarith [hx_ioc.2]
          have hhd := hhead_neg_le hz_neg
          rw [hz_re] at hhd
          have hSN_le : ‖(S N : ℂ) * (N : ℂ) ^ z‖ ≤ C_b * (1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ) := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_nat_cpow hN1 z, hz_re]
            have hNr : (N : ℝ) ^ x ≤ (N : ℝ) ^ (-δ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) hx_ioc.2
            exact mul_le_mul (hS_bound N hN1) hNr (Real.rpow_nonneg hN_pos.le _) (by positivity)
          have hx_abs_le : |x| ≤ R := by rw [abs_of_neg (by linarith [hx_ioc.2])]; linarith [hx_ioc.1]
          have hKR := norm_newmanKernel_horiz hR1 hx_abs_le hsgn
          rw [abs_of_neg (by linarith [hx_ioc.2])] at hKR
          have hNr : (N : ℝ) ^ x ≤ (N : ℝ) ^ (-δ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) hx_ioc.2
          have hnx_le_R : -x ≤ R := by linarith [hx_ioc.1]
          have hnx_pos : 0 < -x := by linarith [hx_ioc.2]
          rw [norm_mul]
          have hsum_φ : ‖((∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z)) - (S N : ℂ)) * (N : ℂ) ^ z‖ ≤
              C_b * ((N : ℝ) ^ (-δ) + 1 / (-x) + 1 / (N : ℝ)) +
                C_b * (1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ) := by
            rw [sub_mul]
            refine (norm_sub_le _ _).trans (add_le_add ?_ hSN_le)
            exact hhd.trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)
          calc ‖((∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z)) - (S N : ℂ)) * (N : ℂ) ^ z‖ * ‖K_R z‖
              ≤ (C_b * ((N : ℝ) ^ (-δ) + 1 / (-x) + 1 / (N : ℝ)) +
                  C_b * (1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)) * (3 * (-x) / R ^ 2) :=
                mul_le_mul hsum_φ hKR (norm_nonneg _) (by positivity)
            _ = (3 * C_b / R ^ 2) +
                  (3 * C_b * (-x) / R ^ 2) * ((N : ℝ) ^ (-δ) + 1 / (N : ℝ)) +
                  (3 * C_b * (-x) / R ^ 2) * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)) := by
                have hx_ne : x ≠ 0 := by linarith
                field_simp [hx_ne, hnx_pos.ne', hR_pos.ne']; ring
            _ ≤ (3 * C_b / R ^ 2) +
                  (3 * C_b / R) * ((N : ℝ) ^ (-δ) + 1 / (N : ℝ)) +
                  (3 * C_b / R) * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)) := by
                have hdiv_le : 3 * C_b * (-x) / R ^ 2 ≤ 3 * C_b / R := by
                  calc 3 * C_b * (-x) / R ^ 2
                      ≤ 3 * C_b * R / R ^ 2 :=
                        div_le_div_of_nonneg_right
                          (mul_le_mul_of_nonneg_left hnx_le_R (by positivity)) (sq_nonneg R)
                    _ = 3 * C_b / R := by field_simp [hR_pos.ne']
                refine add_le_add (add_le_add le_rfl
                  (mul_le_mul_of_nonneg_right hdiv_le (by positivity)))
                  (mul_le_mul_of_nonneg_right hdiv_le (by positivity))
        refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans ?_
        have hlen_le : |-δ - (-R)| ≤ R := by
          rw [abs_of_pos (by linarith)]; linarith
        calc ((3 * C_b / R ^ 2) +
              (3 * C_b / R) * ((N : ℝ) ^ (-δ) + 1 / (N : ℝ)) +
              (3 * C_b / R) * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ))) * |-δ - (-R)|
            ≤ ((3 * C_b / R ^ 2) +
                (3 * C_b / R) * ((N : ℝ) ^ (-δ) + 1 / (N : ℝ)) +
                (3 * C_b / R) * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ))) * R :=
              mul_le_mul_of_nonneg_left hlen_le (by positivity)
          _ = 3 * C_b / R + 3 * C_b * ((N : ℝ) ^ (-δ) + 1 / (N : ℝ)) +
                3 * C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)) := by
              field_simp [hR_pos.ne']
      calc ‖(∫ x : ℝ in (0 : ℝ)..R, (g1 x - g2 x)) +
              (∫ x : ℝ in (-δ)..0, (g1 x - g2 x)) -
              (∫ x : ℝ in (-R)..(-δ), g2 x)‖
          ≤ ‖∫ x : ℝ in (0 : ℝ)..R, (g1 x - g2 x)‖ +
              ‖∫ x : ℝ in (-δ)..0, (g1 x - g2 x)‖ +
              ‖∫ x : ℝ in (-R)..(-δ), g2 x‖ := by
            refine (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
        _ ≤ 3 * C_b / R + (3 + 9 * C_b) / R +
              (3 * C_b / R + 3 * C_b * ((N : ℝ) ^ (-δ) + 1 / (N : ℝ)) +
                3 * C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ))) :=
            add_le_add (add_le_add hA hB) hC_seg
        _ = (15 * C_b + 3) / R +
              3 * C_b * ((N : ℝ) ^ (-δ) + 1 / (N : ℝ)) +
              3 * C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)) := by ring
    -- Right vertical side x = R: F_N * K_R - H_N
    have hvert_R :
        ‖∫ y : ℝ in (-R)..R,
          (F_N ((R : ℂ) + (y : ℂ) * Complex.I) * K_R ((R : ℂ) + (y : ℂ) * Complex.I) -
            H_N ((R : ℂ) + (y : ℂ) * Complex.I))‖ ≤ 6 * C_b / R := by
      have hpt : ∀ y ∈ Ι (-R) R,
          ‖F_N ((R : ℂ) + (y : ℂ) * Complex.I) * K_R ((R : ℂ) + (y : ℂ) * Complex.I) -
            H_N ((R : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 3 * C_b / R ^ 2 := by
        intro y hy_ioc
        rw [Set.uIoc_of_le (by linarith)] at hy_ioc
        set z : ℂ := (R : ℂ) + (y : ℂ) * Complex.I
        have hzV : z ∈ V := ⟨⟨by simp [z]; linarith, by simp [z]⟩,
          ⟨by simp [z]; linarith [hy_ioc.1], by simp [z]; linarith [hy_ioc.2]⟩⟩
        have h1 := hdiff_pos_le hzV (by simp [z]; exact hR_pos)
        have hy_abs : |y| ≤ R := abs_le.mpr ⟨hy_ioc.1.le, hy_ioc.2⟩
        have h2 := norm_newmanKernel_vert_R hR1 hy_abs (sgn := 1) (by norm_num)
        simp only [one_mul] at h2
        have hz_re : z.re = R := by simp [z]
        rw [hz_re] at h1
        calc ‖F_N z * K_R z - H_N z‖
            ≤ (C_b / R) * (3 / R) := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
          _ = 3 * C_b / R ^ 2 := by field_simp [hR_pos.ne']
      refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans ?_
      have : |R - (-R)| = 2 * R := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
      rw [this]
      exact le_of_eq (by field_simp [hR_pos.ne']; ring)
    -- Left vertical side x = -R of H_N
    have hvert_negR :
        ‖∫ y : ℝ in (-R)..R, H_N (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          6 * C_b / R + 6 * C_b * ((N : ℝ) ^ (-δ) + 1 / (N : ℝ)) +
            6 * C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)) := by
      have hpt : ∀ y ∈ Ι (-R) R,
          ‖H_N (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
            (3 / R) * (C_b * ((N : ℝ) ^ (-δ) + 1 / R + 1 / (N : ℝ)) +
              C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ))) := by
        intro y hy_ioc
        rw [Set.uIoc_of_le (by linarith)] at hy_ioc
        set z : ℂ := ((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I
        have hz0 : z ≠ 0 := by
          intro h0; have hre := congrArg Complex.re h0; simp [z] at hre; linarith
        rw [hH_eq_ne hz0, hφ_alt z, norm_mul]
        have hz_re : z.re = -R := by simp [z]
        have hhd := hhead_neg_le (z := z) (by rw [hz_re]; linarith)
        rw [hz_re, neg_neg] at hhd
        have hNr : (N : ℝ) ^ (-R) ≤ (N : ℝ) ^ (-δ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith)
        have hSN_le : ‖(S N : ℂ) * (N : ℂ) ^ z‖ ≤
            C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_nat_cpow hN1 z, hz_re]
          calc |S N| * (N : ℝ) ^ (-R)
              ≤ (C_b * (1 + Real.log (N : ℝ))) * (N : ℝ) ^ (-δ) :=
                mul_le_mul (hS_bound N hN1) hNr (Real.rpow_nonneg hN_pos.le _) (by positivity)
            _ = C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)) := by ring
        have hy_abs : |y| ≤ R := abs_le.mpr ⟨hy_ioc.1.le, hy_ioc.2⟩
        have hKR := norm_newmanKernel_vert_R hR1 hy_abs (sgn := -1) (by norm_num)
        simp only [neg_one_mul] at hKR
        have hsum_φ : ‖((∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z)) - (S N : ℂ)) * (N : ℂ) ^ z‖ ≤
            C_b * ((N : ℝ) ^ (-δ) + 1 / R + 1 / (N : ℝ)) +
              C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)) := by
          rw [sub_mul]
          refine (norm_sub_le _ _).trans (add_le_add ?_ hSN_le)
          exact hhd.trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)
        calc ‖((∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z)) - (S N : ℂ)) * (N : ℂ) ^ z‖ * ‖K_R z‖
            ≤ (C_b * ((N : ℝ) ^ (-δ) + 1 / R + 1 / (N : ℝ)) +
                C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ))) * (3 / R) :=
              mul_le_mul hsum_φ hKR (norm_nonneg _) (by positivity)
          _ = (3 / R) * (C_b * ((N : ℝ) ^ (-δ) + 1 / R + 1 / (N : ℝ)) +
                C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ))) := by ring
      refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans ?_
      have : |R - (-R)| = 2 * R := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
      rw [this]
      exact le_of_eq (by field_simp [hR_pos.ne']; ring)
    -- Left vertical side x = -δ of F_N * K_R
    have hvert_delta :
        ‖∫ y : ℝ in (-R)..R,
          F_N (((-δ : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
            K_R (((-δ : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          2 * R * (1 / δ + 2 / R) *
            (M_G * (N : ℝ) ^ (-δ) + C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ))) := by
      have hpt : ∀ y ∈ Ι (-R) R,
          ‖F_N (((-δ : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
            K_R (((-δ : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
            (1 / δ + 2 / R) *
              (M_G * (N : ℝ) ^ (-δ) + C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ))) := by
        intro y hy_ioc
        rw [Set.uIoc_of_le (by linarith)] at hy_ioc
        set z : ℂ := ((-δ : ℝ) : ℂ) + (y : ℂ) * Complex.I
        have hy_abs : |y| ≤ R := abs_le.mpr ⟨hy_ioc.1.le, hy_ioc.2⟩
        have hzK : z ∈ K_strip := ⟨⟨by simp [z]; exact hδ_le_δ₀, by simp [z]; linarith⟩,
          ⟨by simp [z]; exact hy_ioc.1.le, by simp [z]; exact hy_ioc.2⟩⟩
        have hKR := norm_newmanKernel_vert_delta hδ_pos (by linarith) hR1 hy_abs
        dsimp only [F_N]
        rw [norm_mul, norm_mul, hnorm_nat_cpow hN1 z, show z.re = -δ by simp [z] ]
        have hF_le : ‖G z - (S N : ℂ)‖ * (N : ℝ) ^ (-δ) ≤
            M_G * (N : ℝ) ^ (-δ) + C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)) := by
          calc ‖G z - (S N : ℂ)‖ * (N : ℝ) ^ (-δ)
              ≤ (‖G z‖ + |S N|) * (N : ℝ) ^ (-δ) := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hN_pos.le _)
                simpa [Complex.norm_real] using norm_sub_le (G z) (S N : ℂ)
            _ ≤ (M_G + C_b * (1 + Real.log (N : ℝ))) * (N : ℝ) ^ (-δ) :=
                mul_le_mul_of_nonneg_right (add_le_add (hG_le_MG z hzK) (hS_bound N hN1))
                  (Real.rpow_nonneg hN_pos.le _)
            _ = M_G * (N : ℝ) ^ (-δ) + C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)) := by ring
        calc (‖G z - (S N : ℂ)‖ * (N : ℝ) ^ (-δ)) * ‖K_R z‖
            ≤ (M_G * (N : ℝ) ^ (-δ) + C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ))) *
                (1 / δ + 2 / R) :=
              mul_le_mul hF_le hKR (norm_nonneg _) (by positivity)
          _ = (1 / δ + 2 / R) *
                (M_G * (N : ℝ) ^ (-δ) + C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ))) := by ring
      refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans ?_
      have : |R - (-R)| = 2 * R := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
      rw [this]; ring_nf; exact le_rfl
    -- Assemble all 5 pieces of rectBoundary (F_N * K_R) (-δ) R R - rectBoundary H_N (-R) R R
    have hnorm_lhs : ‖(2 * Real.pi : ℂ) * Complex.I * ((L₀ - S N : ℝ) : ℂ)‖ =
        2 * Real.pi * |S N - L₀| := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_sub_comm]
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      have hnorm_2pi : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
        rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg h2pi_pos.le]
      rw [hnorm_2pi]
    have hrect_diff :
        rectBoundary (fun z => F_N z * K_R z) (-δ) R R - rectBoundary H_N (-R) R R =
          ((∫ x : ℝ in (-δ)..R,
              F_N ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) *
                K_R ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
            (∫ x : ℝ in (-R)..R, H_N ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))) -
          ((∫ x : ℝ in (-δ)..R,
              F_N ((x : ℂ) + (R : ℂ) * Complex.I) *
                K_R ((x : ℂ) + (R : ℂ) * Complex.I)) -
            (∫ x : ℝ in (-R)..R, H_N ((x : ℂ) + (R : ℂ) * Complex.I))) +
          Complex.I * (∫ y : ℝ in (-R)..R,
            (F_N ((R : ℂ) + (y : ℂ) * Complex.I) * K_R ((R : ℂ) + (y : ℂ) * Complex.I) -
              H_N ((R : ℂ) + (y : ℂ) * Complex.I))) +
          Complex.I * (∫ y : ℝ in (-R)..R, H_N (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I * (∫ y : ℝ in (-R)..R,
            F_N (((-δ : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
              K_R (((-δ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
      unfold rectBoundary
      have hcR1 : ContinuousOn
          (fun y : ℝ => F_N ((R : ℂ) + (y : ℂ) * Complex.I) * K_R ((R : ℂ) + (y : ℂ) * Complex.I))
          (uIcc (-R) R) := by
        have hL : Continuous (fun y : ℝ => (R : ℂ) + (y : ℂ) * Complex.I) :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        refine (hFN_diff.continuousOn.comp hL.continuousOn fun y hy => ?_).mul ?_
        · rw [Set.uIcc_of_le (by linarith)] at hy
          exact ⟨⟨by simp; linarith, by simp⟩,
            ⟨by simp; linarith [hy.1], by simp; linarith [hy.2]⟩⟩
        · refine (hL.continuousOn.inv₀ fun y _ h0 => ?_).add
            (hL.continuousOn.div_const ((R : ℂ) ^ 2))
          have hre := congrArg Complex.re h0; simp at hre; linarith
      have hcR2 : Continuous (fun y : ℝ => H_N ((R : ℂ) + (y : ℂ) * Complex.I)) :=
        hH_diff.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      rw [intervalIntegral.integral_sub hcR1.intervalIntegrable (hcR2.intervalIntegrable (-R) R)]
      simp only [smul_eq_mul]
      ring
    have hb_bot := hhoriz_bd (-1) (by norm_num)
    simp only [neg_one_mul] at hb_bot
    have hb_top := hhoriz_bd 1 (by norm_num)
    simp only [one_mul] at hb_top
    have hn_eq := congrArg norm h2pi_eq
    rw [hnorm_lhs, hrect_diff] at hn_eq
    rw [hn_eq]
    have htri1 := norm_sub_le
      (((∫ x : ℝ in (-δ)..R,
            F_N ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) *
              K_R ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
          (∫ x : ℝ in (-R)..R, H_N ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))) -
        ((∫ x : ℝ in (-δ)..R,
            F_N ((x : ℂ) + (R : ℂ) * Complex.I) *
              K_R ((x : ℂ) + (R : ℂ) * Complex.I)) -
          (∫ x : ℝ in (-R)..R, H_N ((x : ℂ) + (R : ℂ) * Complex.I))) +
        Complex.I * (∫ y : ℝ in (-R)..R,
          (F_N ((R : ℂ) + (y : ℂ) * Complex.I) * K_R ((R : ℂ) + (y : ℂ) * Complex.I) -
            H_N ((R : ℂ) + (y : ℂ) * Complex.I))) +
        Complex.I * (∫ y : ℝ in (-R)..R, H_N (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
      (Complex.I * (∫ y : ℝ in (-R)..R,
        F_N (((-δ : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          K_R (((-δ : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
    have htri2 := norm_add_le
      (((∫ x : ℝ in (-δ)..R,
            F_N ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) *
              K_R ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
          (∫ x : ℝ in (-R)..R, H_N ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))) -
        ((∫ x : ℝ in (-δ)..R,
            F_N ((x : ℂ) + (R : ℂ) * Complex.I) *
              K_R ((x : ℂ) + (R : ℂ) * Complex.I)) -
          (∫ x : ℝ in (-R)..R, H_N ((x : ℂ) + (R : ℂ) * Complex.I))) +
        Complex.I * (∫ y : ℝ in (-R)..R,
          (F_N ((R : ℂ) + (y : ℂ) * Complex.I) * K_R ((R : ℂ) + (y : ℂ) * Complex.I) -
            H_N ((R : ℂ) + (y : ℂ) * Complex.I))))
      (Complex.I * (∫ y : ℝ in (-R)..R, H_N (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
    have htri3 := norm_add_le
      (((∫ x : ℝ in (-δ)..R,
            F_N ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) *
              K_R ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
          (∫ x : ℝ in (-R)..R, H_N ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))) -
        ((∫ x : ℝ in (-δ)..R,
            F_N ((x : ℂ) + (R : ℂ) * Complex.I) *
              K_R ((x : ℂ) + (R : ℂ) * Complex.I)) -
          (∫ x : ℝ in (-R)..R, H_N ((x : ℂ) + (R : ℂ) * Complex.I))))
      (Complex.I * (∫ y : ℝ in (-R)..R,
        (F_N ((R : ℂ) + (y : ℂ) * Complex.I) * K_R ((R : ℂ) + (y : ℂ) * Complex.I) -
          H_N ((R : ℂ) + (y : ℂ) * Complex.I))))
    have htri4 := norm_sub_le
      ((∫ x : ℝ in (-δ)..R,
          F_N ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) *
            K_R ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
        (∫ x : ℝ in (-R)..R, H_N ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)))
      ((∫ x : ℝ in (-δ)..R,
          F_N ((x : ℂ) + (R : ℂ) * Complex.I) *
            K_R ((x : ℂ) + (R : ℂ) * Complex.I)) -
        (∫ x : ℝ in (-R)..R, H_N ((x : ℂ) + (R : ℂ) * Complex.I)))
    simp only [norm_mul, Complex.norm_I, one_mul] at htri1 htri2 htri3
    have hR_sum : (15 * C_b + 3) / R + (15 * C_b + 3) / R + 6 * C_b / R + 6 * C_b / R =
        (42 * C_b + 6) / R := by ring
    linarith [htri1, htri2, htri3, htri4, hb_bot, hb_top, hvert_R, hvert_negR, hvert_delta, hR_sum]
  -- Conclude |S N - L₀| < ε eventually as N → ∞
  have hR_small : (42 * C_b + 6) / R < Real.pi * ε := by
    have hR_ge : (60 * C_b + 20) / ε ≤ R := le_max_right _ _
    have hdiv : (42 * C_b + 6) / R ≤ (42 * C_b + 6) / ((60 * C_b + 20) / ε) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hR_ge
    have hsimp : (42 * C_b + 6) / ((60 * C_b + 20) / ε) =
        ((42 * C_b + 6) / (60 * C_b + 20)) * ε := by
      field_simp [hε.ne', (show (0 : ℝ) < 60 * C_b + 20 by positivity).ne']
    have hlt1 : (42 * C_b + 6) / (60 * C_b + 20) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have hpi1 : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    nlinarith
  let rem (N : ℕ) : ℝ :=
    12 * C_b * ((N : ℝ) ^ (-δ) + 1 / (N : ℝ)) +
      12 * C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)) +
      2 * R * (1 / δ + 2 / R) *
        (M_G * (N : ℝ) ^ (-δ) + C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)))
  have htend_rem : Tendsto rem atTop (𝓝 0) := by
    have h1 := (htend_N_rpow.add htend_N_inv).const_mul (12 * C_b)
    have h2 := htend_S_decay.const_mul (12 * C_b)
    have h3 := ((htend_N_rpow.const_mul M_G).add (htend_S_decay.const_mul C_b)).const_mul
      (2 * R * (1 / δ + 2 / R))
    simpa [rem] using (h1.add h2).add h3
  filter_upwards [eventually_ge_atTop 2,
    (Metric.tendsto_nhds.mp htend_rem (Real.pi * ε) (by positivity))] with N hN2 hrem_lt
  rw [Real.dist_eq, sub_zero] at hrem_lt
  have hrem_nn : 0 ≤ rem N := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    dsimp only [rem]; positivity
  rw [abs_of_nonneg hrem_nn] at hrem_lt
  rw [Real.dist_eq]
  have h2pi_bd : 2 * Real.pi * |S N - L₀| < 2 * Real.pi * ε := by
    linarith [hmain_bd N hN2]
  exact lt_of_mul_lt_mul_left h2pi_bd (by positivity)

end QuinticDelPezzoOneThreeManin


