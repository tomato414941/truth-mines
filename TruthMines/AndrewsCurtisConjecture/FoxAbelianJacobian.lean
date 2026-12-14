import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TruthMines.AndrewsCurtisConjecture.FoxFreeDifferentialCalculus

/-!
# Abelianized Fox Jacobian Determinants and `TwoUniqueProds` Monomial-Unit `L¹` Norm

Projects the non-abelian Fox Jacobian matrix `foxJacobian P` over `ℤ[FreeGroup (Fin r)]` onto the
commutative Laurent group ring `AbGroupRing r = MonoidAlgebra ℤ (Multiplicative (Fin r → ℤ))`
(`≅ ℤ[t₁^{±1}, …, t_r^{±1}]`) and proves:

1. **Birman's Abelianized Determinant Unit Theorem
   (`exists_mul_eq_one_foxDetAb_applyAut_trivialPresentation`)**:
   For every rank `r : ℕ` and every `φ : MulAut (FreeGroup (Fin r))`,
   `foxDetAb (applyAut φ (trivialPresentation r))` is a unit of `AbGroupRing r`.
2. **`TwoUniqueProds` Monomial-Unit Classification & Basis `L¹`-Norm Theorem
   (`exists_single_of_mul_eq_one`, `l1Norm_foxDetAb_applyAut_trivialPresentation`)**:
   In `MonoidAlgebra ℤ G` for any `[Group G] [TwoUniqueProds G]` (automatically covering
   `AbGroup r`), every unit has the form `MonoidAlgebra.single m (±1)` with `l1Norm = 1`. Hence
   `l1Norm (foxDetAb (applyAut φ (trivialPresentation r))) = 1` for all `r : ℕ` and `φ ∈ Aut(F_r)`.
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

noncomputable section

/-- Free abelian group `ℤ^r` in multiplicative wrapper `Multiplicative (Fin r → ℤ)`. -/
abbrev AbGroup (r : ℕ) := Multiplicative (Fin r → ℤ)

/-- Commutative Laurent group ring `ℤ[ℤ^r] = MonoidAlgebra ℤ (Multiplicative (Fin r → ℤ))`. -/
abbrev AbGroupRing (r : ℕ) := MonoidAlgebra ℤ (AbGroup r)

/-- Basis element `e_i ∈ Multiplicative (Fin r → ℤ)`. -/
def abBasis {r : ℕ} (i : Fin r) : AbGroup r :=
  Multiplicative.ofAdd fun k : Fin r => if k = i then (1 : ℤ) else 0

/-- Abelianization homomorphism `ab_r : FreeGroup (Fin r) →* Multiplicative (Fin r → ℤ)`. -/
def abHom (r : ℕ) : FreeGroup (Fin r) →* AbGroup r :=
  FreeGroup.lift (@abBasis r)

/-- Induced ring homomorphism `ℤ[FreeGroup (Fin r)] →+* ℤ[ℤ^r]`. -/
def abRingHom (r : ℕ) : FreeGroupRing r →+* AbGroupRing r :=
  (MonoidAlgebra.mapDomainAlgHom ℤ ℤ (abHom r)).toRingHom

/-- Monomial embedding `w ↦ 1 · ab_r(w)` into `ℤ[ℤ^r]`. -/
def abOf {r : ℕ} (w : FreeGroup (Fin r)) : AbGroupRing r :=
  MonoidAlgebra.of ℤ (AbGroup r) (abHom r w)

@[simp] lemma abRingHom_fgOf {r : ℕ} (w : FreeGroup (Fin r)) :
    abRingHom r (fgOf w) = abOf w := by
  simp [abRingHom, fgOf, abOf]

@[simp] lemma abOf_eq_single {r : ℕ} (w : FreeGroup (Fin r)) :
    abOf w = MonoidAlgebra.single (abHom r w) 1 := rfl

@[simp] lemma abOf_one (r : ℕ) : abOf (1 : FreeGroup (Fin r)) = 1 := by
  simp [abOf, MonoidAlgebra.one_def]

@[simp] lemma abOf_mul {r : ℕ} (u v : FreeGroup (Fin r)) :
    abOf (u * v) = abOf u * abOf v := by
  simp [abOf, map_mul]

/-- Abelianized Fox partial derivative `∂^{ab}_j w ∈ ℤ[ℤ^r]`. -/
def foxDerivAb {r : ℕ} (j : Fin r) (w : FreeGroup (Fin r)) : AbGroupRing r :=
  abRingHom r (foxDeriv j w)

@[simp] lemma foxDerivAb_one {r : ℕ} (j : Fin r) :
    foxDerivAb j (1 : FreeGroup (Fin r)) = 0 := by
  simp [foxDerivAb]

@[simp] lemma foxDerivAb_of {r : ℕ} (j k : Fin r) :
    foxDerivAb j (FreeGroup.of k) = if k = j then 1 else 0 := by
  simp [foxDerivAb, apply_ite]

lemma foxDerivAb_mul {r : ℕ} (j : Fin r) (u v : FreeGroup (Fin r)) :
    foxDerivAb j (u * v) = foxDerivAb j u + abOf u * foxDerivAb j v := by
  simp [foxDerivAb, foxDeriv_mul]

lemma foxDerivAb_inv {r : ℕ} (j : Fin r) (u : FreeGroup (Fin r)) :
    foxDerivAb j u⁻¹ = -(abOf u⁻¹ * foxDerivAb j u) := by
  simp [foxDerivAb, foxDeriv_inv]

lemma foxDerivAb_conj {r : ℕ} (j : Fin r) (g u : FreeGroup (Fin r)) :
    foxDerivAb j (g * u * g⁻¹) =
      abOf g * foxDerivAb j u + (1 - abOf u) * foxDerivAb j g := by
  have hConjAb : abOf (g * u * g⁻¹) = abOf u := by
    unfold abOf
    congr 1
    rw [map_mul, map_mul, map_inv, mul_comm (abHom r g) (abHom r u), mul_assoc,
      mul_inv_cancel, mul_one]
  simp only [foxDerivAb, foxDeriv_conj, map_add, map_mul, map_sub, map_one, abRingHom_fgOf,
    hConjAb]

/-- The `r × r` abelianized Fox Jacobian matrix over the commutative ring `ℤ[ℤ^r]`. -/
def foxJacobianAb {r : ℕ} (P : BalancedPresentation r) :
    Matrix (Fin r) (Fin r) (AbGroupRing r) :=
  fun i j => foxDerivAb j (P i)

/-- The **Abelianized Fox Jacobian Determinant** `Δ_r(P) = det(J_{ab}(P)) ∈ ℤ[ℤ^r]`. -/
def foxDetAb {r : ℕ} (P : BalancedPresentation r) : AbGroupRing r :=
  (foxJacobianAb P).det

/-- **Birman's Abelianized Determinant Unit Theorem**:
For every rank `r : ℕ` and every `φ : MulAut (FreeGroup (Fin r))`,
`foxDetAb (applyAut φ (trivialPresentation r))` has a multiplicative inverse in `ℤ[ℤ^r]`. -/
theorem exists_mul_eq_one_foxDetAb_applyAut_trivialPresentation {r : ℕ}
    (φ : MulAut (FreeGroup (Fin r))) :
    ∃ v : AbGroupRing r, foxDetAb (applyAut φ (trivialPresentation r)) * v = 1 := by
  have hInv := foxJacobian_applyAut_mul_inv φ
  let f := (abRingHom r).mapMatrix (m := Fin r)
  have hMap := congrArg f hInv
  rw [map_mul, map_one] at hMap
  have hDet := congrArg Matrix.det hMap
  rw [Matrix.det_mul, Matrix.det_one] at hDet
  exact ⟨(f (mapFoxMatrix φ.toMonoidHom
    (foxJacobian (applyAut φ⁻¹ (trivialPresentation r))))).det, hDet⟩

/-- `L¹` norm `∑_{g ∈ supp(f)} |f_g|` on `MonoidAlgebra ℤ G`. -/
def l1Norm {G : Type*} (f : MonoidAlgebra ℤ G) : ℕ :=
  f.coeff.support.sum fun m => (f.coeff m).natAbs

@[simp] lemma l1Norm_zero {G : Type*} : l1Norm (0 : MonoidAlgebra ℤ G) = 0 := by
  simp [l1Norm]

lemma l1Norm_single {G : Type*} (g : G) (c : ℤ) :
    l1Norm (MonoidAlgebra.single g c) = c.natAbs := by
  classical
  unfold l1Norm
  by_cases hc : c = 0
  · subst hc; simp
  · have hSupp : (MonoidAlgebra.single g c).coeff.support = {g} := by
      ext x
      simp [MonoidAlgebra.coeff_single, hc, eq_comm]
    rw [hSupp, Finset.sum_singleton]
    simp [MonoidAlgebra.coeff_single]

@[simp] lemma l1Norm_one {G : Type*} [One G] : l1Norm (1 : MonoidAlgebra ℤ G) = 1 := by
  rw [MonoidAlgebra.one_def, l1Norm_single]
  rfl

@[simp] lemma l1Norm_neg {G : Type*} (f : MonoidAlgebra ℤ G) :
    l1Norm (-f) = l1Norm f := by
  unfold l1Norm
  have hSupp : (-f).coeff.support = f.coeff.support := by
    ext x; simp [Finsupp.mem_support_iff]
  rw [hSupp]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp

lemma l1Norm_add_le {G : Type*} (f₁ f₂ : MonoidAlgebra ℤ G) :
    l1Norm (f₁ + f₂) ≤ l1Norm f₁ + l1Norm f₂ := by
  classical
  unfold l1Norm
  have hSub : (f₁ + f₂).coeff.support ⊆ f₁.coeff.support ∪ f₂.coeff.support :=
    Finsupp.support_add
  calc
    ∑ m ∈ (f₁ + f₂).coeff.support, ((f₁ + f₂).coeff m).natAbs
      ≤ ∑ m ∈ f₁.coeff.support ∪ f₂.coeff.support, ((f₁ + f₂).coeff m).natAbs :=
        Finset.sum_le_sum_of_subset hSub
    _ ≤ ∑ m ∈ f₁.coeff.support ∪ f₂.coeff.support,
          ((f₁.coeff m).natAbs + (f₂.coeff m).natAbs) := by
        refine Finset.sum_le_sum fun m _ => Int.natAbs_add_le (f₁.coeff m) (f₂.coeff m)
    _ = (∑ m ∈ f₁.coeff.support ∪ f₂.coeff.support, (f₁.coeff m).natAbs) +
        (∑ m ∈ f₁.coeff.support ∪ f₂.coeff.support, (f₂.coeff m).natAbs) :=
        Finset.sum_add_distrib
    _ = (∑ m ∈ f₁.coeff.support, (f₁.coeff m).natAbs) +
        (∑ m ∈ f₂.coeff.support, (f₂.coeff m).natAbs) := by
        congr 1
        · exact (Finset.sum_subset Finset.subset_union_left fun x _ hx => by
            rw [Finsupp.notMem_support_iff.mp hx]; rfl).symm
        · exact (Finset.sum_subset Finset.subset_union_right fun x _ hx => by
            rw [Finsupp.notMem_support_iff.mp hx]; rfl).symm

lemma l1Norm_sub_le {G : Type*} (f₁ f₂ : MonoidAlgebra ℤ G) :
    l1Norm (f₁ - f₂) ≤ l1Norm f₁ + l1Norm f₂ := by
  rw [sub_eq_add_neg, ← l1Norm_neg f₂]
  exact l1Norm_add_le f₁ (-f₂)

lemma coeff_single_mul_group {G : Type*} [Group G] (g y : G) (ε : ℤ) (f : MonoidAlgebra ℤ G) :
    (MonoidAlgebra.single g ε * f).coeff y = ε * f.coeff (g⁻¹ * y) := by
  refine MonoidAlgebra.coeff_single_mul_eq_mul_coeff (g⁻¹ * y) fun m' _ => ?_
  constructor
  · intro h; rw [← h, inv_mul_cancel_left]
  · intro h; rw [h, mul_inv_cancel_left]

/-- Multiplication on the left by a signed monomial `single g (±1)` preserves `l1Norm` identically. -/
lemma l1Norm_single_unit_mul {G : Type*} [Group G] (g : G) {ε : ℤ} (hε : ε.natAbs = 1)
    (f : MonoidAlgebra ℤ G) :
    l1Norm (MonoidAlgebra.single g ε * f) = l1Norm f := by
  classical
  have hεNe : ε ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  unfold l1Norm
  have hSupp :
      (MonoidAlgebra.single g ε * f).coeff.support =
        f.coeff.support.map ⟨fun x => g * x, mul_right_injective g⟩ := by
    ext y
    simp only [Finsupp.mem_support_iff, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hy
      refine ⟨g⁻¹ * y, ?_, mul_inv_cancel_left g y⟩
      intro hZero
      apply hy
      rw [coeff_single_mul_group, hZero, mul_zero]
    · rintro ⟨x, hx, rfl⟩
      rw [coeff_single_mul_group, inv_mul_cancel_left]
      exact mul_ne_zero hεNe hx
  rw [hSupp, Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only [Function.Embedding.coeFn_mk]
  rw [coeff_single_mul_group, inv_mul_cancel_left, Int.natAbs_mul, hε, one_mul]

/-- Injection `ϕ : H →* G` preserves `l1Norm` isometrically under `mapDomainAlgHom`. -/
lemma l1Norm_mapDomain_of_injective {H G : Type*} [Monoid H] [Monoid G]
    (ϕ : H →* G) (hInj : Function.Injective ϕ) (f : MonoidAlgebra ℤ H) :
    l1Norm (MonoidAlgebra.mapDomainAlgHom ℤ ℤ ϕ f) = l1Norm f := by
  classical
  unfold l1Norm
  change (Finsupp.mapDomain ϕ f.coeff).support.sum (fun m => ((Finsupp.mapDomain ϕ f.coeff) m).natAbs) = _
  rw [Finsupp.mapDomain_support_of_injective hInj,
    Finset.sum_image fun a _ b _ h => hInj h]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  exact Finsupp.mapDomain_apply_of_injective hInj f.coeff x

/-- **Monomial-Unit Theorem for `TwoUniqueProds` Groups**:
In `MonoidAlgebra ℤ G` (`[Group G] [TwoUniqueProds G]`), every unit `u` (`u * v = 1`) is a single
signed monomial `MonoidAlgebra.single m ε` with `ε.natAbs = 1`. -/
theorem exists_single_of_mul_eq_one {G : Type*} [Group G] [TwoUniqueProds G]
    {u v : MonoidAlgebra ℤ G} (huv : u * v = 1) :
    ∃ (m : G) (ε : ℤ), ε.natAbs = 1 ∧ u = MonoidAlgebra.single m ε := by
  classical
  have huNe : u ≠ 0 := by rintro rfl; simp at huv
  have hvNe : v ≠ 0 := by rintro rfl; simp at huv
  have huNon : u.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h => huNe (MonoidAlgebra.ext h)
  have hvNon : v.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h => hvNe (MonoidAlgebra.ext h)
  have hCardLe : u.coeff.support.card ≤ 1 := by
    by_contra! hGt
    have hProdGt : 1 < u.coeff.support.card * v.coeff.support.card := by
      have hvPos : 1 ≤ v.coeff.support.card := Finset.card_pos.mpr hvNon
      nlinarith
    obtain ⟨p1, hp1, p2, hp2, hpNe, hU1, hU2⟩ :=
      TwoUniqueProds.uniqueMul_of_one_lt_card hProdGt
    rw [Finset.mem_product] at hp1 hp2
    have hCoeff1 : (u * v).coeff (p1.1 * p1.2) ≠ 0 := by
      rw [MonoidAlgebra.coeff_mul_mul_of_uniqueMul hU1]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp hp1.1) (Finsupp.mem_support_iff.mp hp1.2)
    have hCoeff2 : (u * v).coeff (p2.1 * p2.2) ≠ 0 := by
      rw [MonoidAlgebra.coeff_mul_mul_of_uniqueMul hU2]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp hp2.1) (Finsupp.mem_support_iff.mp hp2.2)
    rw [huv] at hCoeff1 hCoeff2
    have hEq1 : p1.1 * p1.2 = 1 := by
      by_contra h1
      apply hCoeff1
      simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Ne.symm h1]
    have hEq2 : p2.1 * p2.2 = 1 := by
      by_contra h2
      apply hCoeff2
      simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Ne.symm h2]
    have hSame := hU1 hp2.1 hp2.2 (hEq2.trans hEq1.symm)
    exact hpNe (Prod.ext hSame.1 hSame.2).symm
  have hCardEq : u.coeff.support.card = 1 := by
    have huPos : 1 ≤ u.coeff.support.card := Finset.card_pos.mpr huNon
    omega
  obtain ⟨m, hmSupp⟩ := Finset.card_eq_one.mp hCardEq
  have huEq : u = MonoidAlgebra.single m (u.coeff m) := by
    apply MonoidAlgebra.ext
    ext x
    by_cases hx : x = m
    · subst hx; simp [MonoidAlgebra.coeff_single]
    · have hxNot : x ∉ u.coeff.support := by rw [hmSupp]; simp [hx]
      rw [Finsupp.notMem_support_iff.mp hxNot]
      simp [MonoidAlgebra.coeff_single, Ne.symm hx]
  obtain ⟨n, hnMem, hUniq⟩ : ∃ n ∈ v.coeff.support, UniqueMul u.coeff.support v.coeff.support m n := by
    obtain ⟨a, ha, b, hb, hU⟩ := UniqueProds.uniqueMul_of_nonempty huNon hvNon
    have ham : a = m := Finset.mem_singleton.mp (hmSupp ▸ ha)
    subst ham
    exact ⟨b, hb, hU⟩
  have hProdCoeff := MonoidAlgebra.coeff_mul_mul_of_uniqueMul hUniq
  have hNeProd : u.coeff m * v.coeff n ≠ 0 := by
    have hmMem : m ∈ u.coeff.support := by rw [hmSupp]; simp
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hmMem) (Finsupp.mem_support_iff.mp hnMem)
  have hmn1 : m * n = 1 := by
    by_contra hmn
    apply hNeProd
    rw [← hProdCoeff, huv]
    simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Ne.symm hmn]
  rw [huv, hmn1] at hProdCoeff
  have hOneCoeff : (1 : MonoidAlgebra ℤ G).coeff 1 = 1 := by
    simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single]
  rw [hOneCoeff] at hProdCoeff
  have hAbs : (u.coeff m).natAbs = 1 := by
    have hMulAbs := congrArg Int.natAbs hProdCoeff.symm
    rw [Int.natAbs_mul] at hMulAbs
    exact Nat.eq_one_of_mul_eq_one_right hMulAbs
  exact ⟨m, u.coeff m, hAbs, huEq⟩

theorem l1Norm_eq_one_of_mul_eq_one {G : Type*} [Group G] [TwoUniqueProds G]
    {u v : MonoidAlgebra ℤ G} (huv : u * v = 1) :
    l1Norm u = 1 := by
  obtain ⟨m, ε, hε, rfl⟩ := exists_single_of_mul_eq_one huv
  rw [l1Norm_single, hε]

/-- **Birman Basis Determinant Norm Theorem**:
For every rank `r : ℕ` and every `φ : MulAut (FreeGroup (Fin r))`,
`l1Norm (foxDetAb (applyAut φ (trivialPresentation r))) = 1`. -/
theorem l1Norm_foxDetAb_applyAut_trivialPresentation {r : ℕ}
    (φ : MulAut (FreeGroup (Fin r))) :
    l1Norm (foxDetAb (applyAut φ (trivialPresentation r))) = 1 := by
  obtain ⟨v, hv⟩ := exists_mul_eq_one_foxDetAb_applyAut_trivialPresentation φ
  exact l1Norm_eq_one_of_mul_eq_one hv

end
end TruthMines.AndrewsCurtisConjecture
