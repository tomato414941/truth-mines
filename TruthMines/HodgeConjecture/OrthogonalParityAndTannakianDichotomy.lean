import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination

/-!
# Orthogonal Parity Splitting and Block-Permutation Symmetrizers

Pure-kernel linear-algebraic foundations for orthogonal vs. special-orthogonal invariant parity
and block-permutation symmetrization over characteristic-zero fields:

1. **Householder Reflections and Index-Two Orthogonal Determinant Law**:
   Every nonzero symmetric bilinear form `B` over a characteristic-zero field `K` admits an
   anisotropic vector `v` (`B v v ≠ 0`), whose Householder reflection `householderReflectionEquiv`
   is an orthogonal involution of determinant `-1`. For every nondegenerate symmetric bilinear space
   `(V, B)`, every orthogonal automorphism has determinant `+1` or `-1`.
2. **Canonical Parity Decomposition**:
   On any representation `ρ` of `OrthogonalSubgroup B`, the `SpecialOrthogonalSubgroup B`-fixed
   subspace splits canonically over `K` into `oFixedSubmodule B ρ` (`+1` under `det = -1`
   reflections) and `oDetEigenSubmodule B ρ` (`-1` under `det = -1` reflections).
3. **Block-Permutation Subgroups and Symmetrizers**:
   Defines `BlockPermSubgroup blockOf` and the normalized block-symmetrizer `blockSymmetrizer`
   for multilinear slot-permutation representations.
-/

set_option autoImplicit false

namespace TruthMines.HodgeConjecture

open scoped BigOperators

section OrthogonalReflections

variable {K : Type*} [Field K] [CharZero K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Every nonzero symmetric bilinear form over a characteristic-zero field admits an anisotropic
vector `v` (`B v v ≠ 0`). -/
theorem exists_anisotropic_of_isSymm_ne_zero
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hne : B ≠ 0) :
    ∃ v : V, B v v ≠ 0 := by
  by_contra hAllZero
  push Not at hAllZero
  apply hne
  ext x y
  have hSum : B (x + y) (x + y) = 0 := hAllZero (x + y)
  have hExpand : B (x + y) (x + y) = B x x + B x y + B y x + B y y := by
    simp only [map_add, LinearMap.add_apply]
    abel
  rw [hAllZero x, hAllZero y, hSymm.eq y x] at hExpand
  have hTwo : (2 : K) * B x y = 0 := by
    calc
      (2 : K) * B x y = B x y + B x y := two_mul (B x y)
      _ = 0 + B x y + B x y + 0 := by ring
      _ = B (x + y) (x + y) := hExpand.symm
      _ = 0 := hSum
  exact (mul_eq_zero.mp hTwo).resolve_left two_ne_zero

/-- Any nonzero space with a nondegenerate symmetric bilinear form in characteristic zero admits an
anisotropic vector. -/
theorem exists_anisotropic_of_nondegenerate
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm)
    (hNondegen : B.Nondegenerate) [Nontrivial V] :
    ∃ v : V, B v v ≠ 0 := by
  apply exists_anisotropic_of_isSymm_ne_zero B hSymm
  intro hZero
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hvZero : v = 0 := hNondegen.1 v (fun w => by simp [hZero])
  exact hv hvZero

/-- The Householder reflection linear map across the hyperplane orthogonal to an anisotropic vector
`v` (`B v v ≠ 0`), sending `x ↦ x - (2 * B x v / B v v) • v`. -/
noncomputable def householderReflectionMap
    (B : LinearMap.BilinForm K V) (v : V) : V →ₗ[K] V where
  toFun x := x - ((2 : K) * B x v / B v v) • v
  map_add' x y := by
    simp only [map_add, LinearMap.add_apply]
    have hCoeff :
        (2 : K) * (B x v + B y v) / B v v =
          (2 : K) * B x v / B v v + (2 : K) * B y v / B v v := by ring
    rw [hCoeff, add_smul]
    abel
  map_smul' c x := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, smul_sub]
    have hCoeff :
        (2 : K) * (c * B x v) / B v v = c * ((2 : K) * B x v / B v v) := by ring
    rw [hCoeff, mul_smul]

theorem householderReflectionMap_self
    (B : LinearMap.BilinForm K V) {v : V} (hv : B v v ≠ 0) :
    householderReflectionMap B v v = -v := by
  change v - ((2 : K) * B v v / B v v) • v = -v
  have hDiv : (2 : K) * B v v / B v v = 2 := mul_div_cancel_right₀ (2 : K) hv
  rw [hDiv, two_smul]
  abel

theorem householderReflectionMap_of_ortho
    (B : LinearMap.BilinForm K V) (v : V) {w : V} (hw : B w v = 0) :
    householderReflectionMap B v w = w := by
  change w - ((2 : K) * B w v / B v v) • v = w
  simp [hw]

theorem householderReflectionMap_involutive
    (B : LinearMap.BilinForm K V) {v : V} (hv : B v v ≠ 0) (x : V) :
    householderReflectionMap B v (householderReflectionMap B v x) = x := by
  set c : K := (2 : K) * B x v / B v v
  have hx : householderReflectionMap B v x = x - c • v := rfl
  rw [hx, map_sub, map_smul, householderReflectionMap_self B hv]
  change (x - c • v) - c • (-v) = x
  simp [smul_neg]

/-- Householder reflection across `v^\perp` packaged as a linear equivalence `V ≃ₗ[K] V`. -/
noncomputable def householderReflectionEquiv
    (B : LinearMap.BilinForm K V) {v : V} (hv : B v v ≠ 0) : V ≃ₗ[K] V :=
  LinearEquiv.ofInvolutive (householderReflectionMap B v)
    (householderReflectionMap_involutive B hv)

@[simp]
theorem householderReflectionEquiv_apply
    (B : LinearMap.BilinForm K V) {v : V} (hv : B v v ≠ 0) (x : V) :
    householderReflectionEquiv B hv x = householderReflectionMap B v x :=
  rfl

/-- Householder reflection preserves any symmetric bilinear form `B`. -/
theorem householderReflectionEquiv_preserves_bilin
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) {v : V} (hv : B v v ≠ 0) (x y : V) :
    B (householderReflectionEquiv B hv x) (householderReflectionEquiv B hv y) = B x y := by
  set cx : K := (2 : K) * B x v / B v v
  set cy : K := (2 : K) * B y v / B v v
  change B (x - cx • v) (y - cy • v) = B x y
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hSymm.eq v y]
  dsimp [cx, cy]
  field_simp [hv]
  ring

/-- Orthogonal direct-sum decomposition `(K × ker(B(·, v))) ≃ₗ[K] V` along an anisotropic vector
`v` (`B v v ≠ 0`). -/
noncomputable def anisotropicSplitEquiv
    (B : LinearMap.BilinForm K V) {v : V} (hv : B v v ≠ 0) :
    (K × LinearMap.ker (B.flip v)) ≃ₗ[K] V where
  toFun p := p.fst • v + (p.snd : V)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]
    abel
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Submodule.coe_smul_of_tower,
      RingHom.id_apply, smul_add, mul_smul]
  invFun x :=
    (B x v / B v v,
      ⟨x - (B x v / B v v) • v, by
        change B (x - (B x v / B v v) • v) v = 0
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [div_mul_cancel₀ _ hv, sub_self]⟩)
  left_inv p := by
    ext
    · dsimp
      have hp : B (p.snd : V) v = 0 := p.snd.property
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hp,
        add_zero]
      exact mul_div_cancel_right₀ p.fst hv
    · dsimp
      have hp : B (p.snd : V) v = 0 := p.snd.property
      have hCoord : B (p.fst • v + (p.snd : V)) v / B v v = p.fst := by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hp,
          add_zero]
        exact mul_div_cancel_right₀ p.fst hv
      rw [hCoord]
      abel
  right_inv x := by
    dsimp
    abel

/-- On any finite-dimensional space `V`, the Householder reflection across `v^\perp` has
determinant `-1`. -/
theorem det_householderReflectionMap_eq_neg_one
    [FiniteDimensional K V] (B : LinearMap.BilinForm K V) {v : V} (hv : B v v ≠ 0) :
    LinearMap.det (householderReflectionMap B v) = -1 := by
  let H := LinearMap.ker (B.flip v)
  let e : (K × H) ≃ₗ[K] V := anisotropicSplitEquiv B hv
  let bUnit : Module.Basis Unit K K := Module.Basis.singleton Unit K
  let bH : Module.Basis (Fin (Module.finrank K H)) K H := Module.finBasis K H
  let bProd : Module.Basis (Unit ⊕ Fin (Module.finrank K H)) K (K × H) := bUnit.prod bH
  let bV : Module.Basis (Unit ⊕ Fin (Module.finrank K H)) K V := bProd.map e
  rw [← LinearMap.det_toMatrix bV (householderReflectionMap B v)]
  let diagEntry : Unit ⊕ Fin (Module.finrank K H) → K :=
    Sum.elim (fun _ => (-1 : K)) (fun _ => (1 : K))
  have hMat :
      LinearMap.toMatrix bV bV (householderReflectionMap B v) = Matrix.diagonal diagEntry := by
    apply Matrix.ext
    intro i j
    rw [LinearMap.toMatrix_apply]
    cases j with
    | inl u =>
      have hu : u = () := Subsingleton.elim u ()
      subst hu
      have hb : bV (Sum.inl ()) = v := by
        dsimp [bV, bProd, bUnit, e, anisotropicSplitEquiv]
        simp
      rw [hb, householderReflectionMap_self B hv, ← hb, map_neg, bV.repr_self]
      cases i with
      | inl u' =>
        have hu' : u' = () := Subsingleton.elim u' ()
        subst hu'
        simp [diagEntry]
      | inr k =>
        simp [diagEntry]
    | inr m =>
      have hb : bV (Sum.inr m) = ((bH m : H) : V) := by
        dsimp [bV, bProd, e, anisotropicSplitEquiv]
        simp
      have hOrtho : B ((bH m : H) : V) v = 0 := (bH m).property
      rw [hb, householderReflectionMap_of_ortho B v hOrtho, ← hb, bV.repr_self]
      cases i with
      | inl u' =>
        simp [diagEntry]
      | inr k =>
        by_cases hkm : k = m
        · subst hkm
          simp [diagEntry]
        · simp [diagEntry, hkm]
  rw [hMat, Matrix.det_diagonal]
  simp [diagEntry, Fintype.prod_sum_type]

end OrthogonalReflections

section OrthogonalParityAndTannakian

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The subgroup `O(V, B) ≤ (V ≃ₗ[K] V)` of `K`-linear automorphisms preserving `B`. -/
def OrthogonalSubgroup (B : LinearMap.BilinForm K V) : Subgroup (V ≃ₗ[K] V) where
  carrier := {g : V ≃ₗ[K] V | ∀ x y : V, B (g x) (g y) = B x y}
  one_mem' _ _ := rfl
  mul_mem' {g h} hg hh x y := by
    change B (g (h x)) (g (h y)) = B x y
    rw [hg (h x) (h y), hh x y]
  inv_mem' {g} hg x y := by
    have hEq := hg (g.symm x) (g.symm y)
    change B (g (g.symm x)) (g (g.symm y)) = B (g.symm x) (g.symm y) at hEq
    simpa using hEq.symm

/-- The special orthogonal subgroup `SO(V, B) ≤ (V ≃ₗ[K] V)` of `B`-preserving automorphisms of
determinant `1`. -/
def SpecialOrthogonalSubgroup (B : LinearMap.BilinForm K V) : Subgroup (V ≃ₗ[K] V) where
  carrier :=
    {g : V ≃ₗ[K] V |
      g ∈ OrthogonalSubgroup B ∧ LinearMap.det (g : V →ₗ[K] V) = 1}
  one_mem' := ⟨(OrthogonalSubgroup B).one_mem, LinearMap.det_id⟩
  mul_mem' {g h} hg hh := by
    refine ⟨(OrthogonalSubgroup B).mul_mem hg.1 hh.1, ?_⟩
    change LinearMap.det ((g : V →ₗ[K] V) ∘ₗ (h : V →ₗ[K] V)) = 1
    rw [LinearMap.det_comp, hg.2, hh.2, mul_one]
  inv_mem' {g} hg := by
    refine ⟨(OrthogonalSubgroup B).inv_mem hg.1, ?_⟩
    have hComp : ((g.symm : V →ₗ[K] V) ∘ₗ (g : V →ₗ[K] V)) = LinearMap.id := by
      ext x
      exact g.symm_apply_apply x
    have hDetMul :
        LinearMap.det (g.symm : V →ₗ[K] V) * LinearMap.det (g : V →ₗ[K] V) = 1 := by
      rw [← LinearMap.det_comp, hComp, LinearMap.det_id]
    rw [hg.2, mul_one] at hDetMul
    exact hDetMul

theorem specialOrthogonal_le_orthogonal (B : LinearMap.BilinForm K V) :
    SpecialOrthogonalSubgroup B ≤ OrthogonalSubgroup B :=
  fun _ hg => hg.1

/-- Every orthogonal automorphism of a finite-dimensional nondegenerate bilinear space `(V, B)` has
determinant `1` or `-1`. -/
theorem orthogonal_det_eq_one_or_neg_one
    [FiniteDimensional K V] (B : LinearMap.BilinForm K V) (hNondegen : B.Nondegenerate)
    {g : V ≃ₗ[K] V} (hg : g ∈ OrthogonalSubgroup B) :
    LinearMap.det (g : V →ₗ[K] V) = 1 ∨ LinearMap.det (g : V →ₗ[K] V) = -1 := by
  let b := Module.finBasis K V
  have hComp : B.comp (g : V →ₗ[K] V) (g : V →ₗ[K] V) = B := by
    ext x y
    exact hg x y
  have hMat :
      (LinearMap.BilinForm.toMatrix b) (B.comp (g : V →ₗ[K] V) (g : V →ₗ[K] V)) =
        (LinearMap.BilinForm.toMatrix b) B :=
    congrArg (LinearMap.BilinForm.toMatrix b) hComp
  rw [LinearMap.BilinForm.toMatrix_comp b b] at hMat
  have hDetMat := congrArg Matrix.det hMat
  simp only [Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix] at hDetMat
  have hBdet : ((LinearMap.BilinForm.toMatrix b) B).det ≠ 0 :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hNondegen
  have hSq : LinearMap.det (g : V →ₗ[K] V) ^ 2 = 1 := by
    apply mul_right_cancel₀ hBdet
    calc
      LinearMap.det (g : V →ₗ[K] V) ^ 2 * ((LinearMap.BilinForm.toMatrix b) B).det =
          LinearMap.det (g : V →ₗ[K] V) * ((LinearMap.BilinForm.toMatrix b) B).det *
            LinearMap.det (g : V →ₗ[K] V) := by ring
      _ = ((LinearMap.BilinForm.toMatrix b) B).det := hDetMat
      _ = 1 * ((LinearMap.BilinForm.toMatrix b) B).det := (one_mul _).symm
  exact sq_eq_one_iff.mp hSq

/-- Determinant character `det : OrthogonalSubgroup B → K` evaluated on `g ∈ O(V, B)`. -/
noncomputable def orthDet (B : LinearMap.BilinForm K V) (g : OrthogonalSubgroup B) : K :=
  LinearMap.det ((g : V ≃ₗ[K] V) : V →ₗ[K] V)

theorem orthDet_one (B : LinearMap.BilinForm K V) :
    orthDet B 1 = 1 :=
  LinearMap.det_id

theorem orthDet_mul (B : LinearMap.BilinForm K V) (g h : OrthogonalSubgroup B) :
    orthDet B (g * h) = orthDet B g * orthDet B h :=
  LinearMap.det_comp _ _

theorem orthDet_inv (B : LinearMap.BilinForm K V) (g : OrthogonalSubgroup B) :
    orthDet B g⁻¹ * orthDet B g = 1 := by
  rw [← orthDet_mul, inv_mul_cancel, orthDet_one]

/-- Every finite-dimensional nonzero nondegenerate symmetric bilinear space in characteristic zero
admits an orthogonal reflection of determinant `-1`. -/
theorem exists_orthogonal_reflection_det_neg_one
    [CharZero K] [FiniteDimensional K V] [Nontrivial V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate) :
    ∃ s : OrthogonalSubgroup B, s * s = 1 ∧ orthDet B s = -1 := by
  obtain ⟨v, hv⟩ := exists_anisotropic_of_nondegenerate B hSymm hNondegen
  refine ⟨⟨householderReflectionEquiv B hv,
    householderReflectionEquiv_preserves_bilin B hSymm hv⟩, ?_, ?_⟩
  · ext x
    exact householderReflectionMap_involutive B hv x
  · exact det_householderReflectionMap_eq_neg_one B hv

/-- The `SO(V, B)`-invariant submodule of an `O(V, B)`-representation `ρ`. -/
def soFixedSubmodule (B : LinearMap.BilinForm K V)
    {W : Type*} [AddCommGroup W] [Module K W]
    (ρ : OrthogonalSubgroup B →* (W ≃ₗ[K] W)) : Submodule K W where
  carrier := {w : W | ∀ g : OrthogonalSubgroup B, (g : V ≃ₗ[K] V) ∈ SpecialOrthogonalSubgroup B →
    ρ g w = w}
  zero_mem' _ _ := map_zero _
  add_mem' {x y} hx hy g hg := by rw [map_add, hx g hg, hy g hg]
  smul_mem' c {x} hx g hg := by rw [map_smul, hx g hg]

/-- The `O(V, B)`-invariant submodule of an `O(V, B)`-representation `ρ`. -/
def oFixedSubmodule (B : LinearMap.BilinForm K V)
    {W : Type*} [AddCommGroup W] [Module K W]
    (ρ : OrthogonalSubgroup B →* (W ≃ₗ[K] W)) : Submodule K W where
  carrier := {w : W | ∀ g : OrthogonalSubgroup B, ρ g w = w}
  zero_mem' _ := map_zero _
  add_mem' {x y} hx hy g := by rw [map_add, hx g, hy g]
  smul_mem' c {x} hx g := by rw [map_smul, hx g]

/-- The `O(V, B)`-determinant semi-invariant submodule `{w | ∀ g ∈ O(V, B), ρ g w = det(g) • w}`. -/
noncomputable def oDetEigenSubmodule (B : LinearMap.BilinForm K V)
    {W : Type*} [AddCommGroup W] [Module K W]
    (ρ : OrthogonalSubgroup B →* (W ≃ₗ[K] W)) : Submodule K W where
  carrier := {w : W | ∀ g : OrthogonalSubgroup B, ρ g w = orthDet B g • w}
  zero_mem' g := by simp
  add_mem' {x y} hx hy g := by rw [map_add, hx g, hy g, smul_add]
  smul_mem' c {x} hx g := by rw [map_smul, hx g, smul_comm]

theorem oFixed_le_soFixed (B : LinearMap.BilinForm K V)
    {W : Type*} [AddCommGroup W] [Module K W]
    (ρ : OrthogonalSubgroup B →* (W ≃ₗ[K] W)) :
    oFixedSubmodule B ρ ≤ soFixedSubmodule B ρ :=
  fun _ hw g _ => hw g

theorem oDetEigen_le_soFixed (B : LinearMap.BilinForm K V)
    {W : Type*} [AddCommGroup W] [Module K W]
    (ρ : OrthogonalSubgroup B →* (W ≃ₗ[K] W)) :
    oDetEigenSubmodule B ρ ≤ soFixedSubmodule B ρ := by
  intro w hw g hg
  have hDet : orthDet B g = 1 := hg.2
  rw [hw g, hDet, one_smul]

/-- Given any reflection `s ∈ O(V, B)` with `det s = -1`, an `SO(V, B)`-fixed vector is
`O(V, B)`-fixed iff it is fixed by `s`, and is `det`-semi-invariant iff it is negated by `s`. -/
theorem soFixed_mem_oFixed_iff_reflection_eq
    [FiniteDimensional K V] (B : LinearMap.BilinForm K V) (hNondegen : B.Nondegenerate)
    {W : Type*} [AddCommGroup W] [Module K W]
    (ρ : OrthogonalSubgroup B →* (W ≃ₗ[K] W))
    {s : OrthogonalSubgroup B} (hsDet : orthDet B s = -1)
    {w : W} (hw : w ∈ soFixedSubmodule B ρ) :
    w ∈ oFixedSubmodule B ρ ↔ ρ s w = w := by
  constructor
  · intro hAll
    exact hAll s
  · intro hs g
    rcases orthogonal_det_eq_one_or_neg_one B hNondegen g.property with hPos | hNeg
    · exact hw g ⟨g.property, hPos⟩
    · have hInvDet : orthDet B s⁻¹ = -1 := by
        have hMul := orthDet_inv B s
        rw [hsDet] at hMul
        linear_combination -hMul
      have hProdSO : ((s⁻¹ * g : OrthogonalSubgroup B) : V ≃ₗ[K] V) ∈
          SpecialOrthogonalSubgroup B := by
        refine ⟨(s⁻¹ * g).property, ?_⟩
        change orthDet B (s⁻¹ * g) = 1
        rw [orthDet_mul, hInvDet]
        change (-1 : K) * LinearMap.det ((g : V ≃ₗ[K] V) : V →ₗ[K] V) = 1
        rw [hNeg]
        ring
      have hFix : ρ (s⁻¹ * g) w = w := hw (s⁻¹ * g) hProdSO
      have hApply : ρ g w = ρ s (ρ (s⁻¹ * g) w) := by
        rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel_left]
      rw [hApply, hFix, hs]

theorem soFixed_mem_oDetEigen_iff_reflection_neg
    [FiniteDimensional K V] (B : LinearMap.BilinForm K V) (hNondegen : B.Nondegenerate)
    {W : Type*} [AddCommGroup W] [Module K W]
    (ρ : OrthogonalSubgroup B →* (W ≃ₗ[K] W))
    {s : OrthogonalSubgroup B} (hsDet : orthDet B s = -1)
    {w : W} (hw : w ∈ soFixedSubmodule B ρ) :
    w ∈ oDetEigenSubmodule B ρ ↔ ρ s w = -w := by
  constructor
  · intro hAll
    have hEq := hAll s
    rw [hsDet, neg_one_smul] at hEq
    exact hEq
  · intro hs g
    rcases orthogonal_det_eq_one_or_neg_one B hNondegen g.property with hPos | hNeg
    · have hFix : ρ g w = w := hw g ⟨g.property, hPos⟩
      change ρ g w = LinearMap.det ((g : V ≃ₗ[K] V) : V →ₗ[K] V) • w
      rw [hPos, one_smul, hFix]
    · have hInvDet : orthDet B s⁻¹ = -1 := by
        have hMul := orthDet_inv B s
        rw [hsDet] at hMul
        linear_combination -hMul
      have hProdSO : ((s⁻¹ * g : OrthogonalSubgroup B) : V ≃ₗ[K] V) ∈
          SpecialOrthogonalSubgroup B := by
        refine ⟨(s⁻¹ * g).property, ?_⟩
        change orthDet B (s⁻¹ * g) = 1
        rw [orthDet_mul, hInvDet]
        change (-1 : K) * LinearMap.det ((g : V ≃ₗ[K] V) : V →ₗ[K] V) = 1
        rw [hNeg]
        ring
      have hFix : ρ (s⁻¹ * g) w = w := hw (s⁻¹ * g) hProdSO
      have hApply : ρ g w = ρ s (ρ (s⁻¹ * g) w) := by
        rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel_left]
      change ρ g w = LinearMap.det ((g : V ≃ₗ[K] V) : V →ₗ[K] V) • w
      rw [hApply, hFix, hs, hNeg, neg_one_smul]

/-- **Canonical Orthogonal Parity Decomposition**:
Whenever `(V, B)` is finite-dimensional, nonzero, symmetric, and nondegenerate in characteristic
zero, the `SO(V, B)`-invariant subspace decomposes canonically over `K` as the internal direct sum
`oFixedSubmodule B ρ ⊔ oDetEigenSubmodule B ρ` with trivial intersection. -/
theorem canonical_orthogonal_parity_decomposition
    [CharZero K] [FiniteDimensional K V] [Nontrivial V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate)
    {W : Type*} [AddCommGroup W] [Module K W]
    (ρ : OrthogonalSubgroup B →* (W ≃ₗ[K] W)) :
    oFixedSubmodule B ρ ⊓ oDetEigenSubmodule B ρ = ⊥ ∧
      oFixedSubmodule B ρ ⊔ oDetEigenSubmodule B ρ = soFixedSubmodule B ρ := by
  obtain ⟨s, hsSq, hsDet⟩ := exists_orthogonal_reflection_det_neg_one B hSymm hNondegen
  constructor
  · rw [eq_bot_iff]
    intro w hw
    rcases hw with ⟨hEven, hOdd⟩
    have hPos : ρ s w = w := hEven s
    have hNeg : ρ s w = -w := by
      have h : ρ s w = orthDet B s • w := hOdd s
      rw [hsDet, neg_one_smul] at h
      exact h
    have hTwo : (2 : K) • w = 0 := by
      rw [two_smul]
      calc
        w + w = w + ρ s w := by rw [hPos]
        _ = w + (-w) := by rw [hNeg]
        _ = 0 := add_neg_cancel w
    exact (smul_eq_zero.mp hTwo).resolve_left two_ne_zero
  · apply le_antisymm
    · exact sup_le (oFixed_le_soFixed B ρ) (oDetEigen_le_soFixed B ρ)
    · intro w hw
      have hInv : ρ s (ρ s w) = w := by
        rw [← LinearEquiv.mul_apply, ← map_mul, hsSq, map_one]
        rfl
      have hSwSO : ρ s w ∈ soFixedSubmodule B ρ := by
        intro g hg
        have hConjSO : ((s⁻¹ * g * s : OrthogonalSubgroup B) : V ≃ₗ[K] V) ∈
            SpecialOrthogonalSubgroup B := by
          refine ⟨(s⁻¹ * g * s).property, ?_⟩
          change orthDet B (s⁻¹ * g * s) = 1
          rw [orthDet_mul, orthDet_mul]
          have hG : orthDet B g = 1 := hg.2
          rw [hG, mul_one]
          exact orthDet_inv B s
        have hFixConj : ρ (s⁻¹ * g * s) w = w := hw (s⁻¹ * g * s) hConjSO
        calc
          ρ g (ρ s w) = ρ (g * s) w := by rw [map_mul, LinearEquiv.mul_apply]
          _ = ρ (s * (s⁻¹ * g * s)) w := by group
          _ = ρ s (ρ (s⁻¹ * g * s) w) := by rw [map_mul, LinearEquiv.mul_apply]
          _ = ρ s w := by rw [hFixConj]
      let wEven : W := (2 : K)⁻¹ • (w + ρ s w)
      let wOdd : W := (2 : K)⁻¹ • (w - ρ s w)
      have hwEvenSO : wEven ∈ soFixedSubmodule B ρ :=
        (soFixedSubmodule B ρ).smul_mem (2 : K)⁻¹ ((soFixedSubmodule B ρ).add_mem hw hSwSO)
      have hwOddSO : wOdd ∈ soFixedSubmodule B ρ :=
        (soFixedSubmodule B ρ).smul_mem (2 : K)⁻¹ ((soFixedSubmodule B ρ).sub_mem hw hSwSO)
      have hwEvenFix : wEven ∈ oFixedSubmodule B ρ := by
        rw [soFixed_mem_oFixed_iff_reflection_eq B hNondegen ρ hsDet hwEvenSO]
        dsimp [wEven]
        rw [map_smul, map_add, hInv, add_comm]
      have hwOddEigen : wOdd ∈ oDetEigenSubmodule B ρ := by
        rw [soFixed_mem_oDetEigen_iff_reflection_neg B hNondegen ρ hsDet hwOddSO]
        dsimp [wOdd]
        rw [map_smul, map_sub, hInv, ← smul_neg, neg_sub]
      have hSum : wEven + wOdd = w := by
        dsimp [wEven, wOdd]
        rw [← smul_add]
        have hAdd : (w + ρ s w) + (w - ρ s w) = (2 : K) • w := by
          rw [two_smul]
          abel
        rw [hAdd, inv_smul_smul₀ two_ne_zero]
      rw [← hSum]
      exact Submodule.add_mem_sup hwEvenFix hwOddEigen

/-- **Equivariant Reflection-Averaging Theorem**:
If `proj : Wsrc →ₗ[K] Wdst` is `O(V, B)`-equivariant and maps `SO(V, B)`-invariants onto
`SO(V, B)`-invariants, then `proj` maps `O(V, B)`-invariants onto `O(V, B)`-invariants and
`det`-semi-invariants onto `det`-semi-invariants. -/
theorem equivariant_surjection_maps_parity_components
    [CharZero K] [FiniteDimensional K V] [Nontrivial V]
    (B : LinearMap.BilinForm K V) (hSymm : B.IsSymm) (hNondegen : B.Nondegenerate)
    {Wsrc Wdst : Type*} [AddCommGroup Wsrc] [Module K Wsrc] [AddCommGroup Wdst] [Module K Wdst]
    (ρsrc : OrthogonalSubgroup B →* (Wsrc ≃ₗ[K] Wsrc))
    (ρdst : OrthogonalSubgroup B →* (Wdst ≃ₗ[K] Wdst))
    (proj : Wsrc →ₗ[K] Wdst)
    (hEquiv : ∀ (g : OrthogonalSubgroup B) (x : Wsrc), proj (ρsrc g x) = ρdst g (proj x))
    (hSurjSO : ∀ y ∈ soFixedSubmodule B ρdst, ∃ x ∈ soFixedSubmodule B ρsrc, proj x = y) :
    (Submodule.map proj (oFixedSubmodule B ρsrc) = oFixedSubmodule B ρdst) ∧
      (Submodule.map proj (oDetEigenSubmodule B ρsrc) = oDetEigenSubmodule B ρdst) := by
  obtain ⟨s, hsSq, hsDet⟩ := exists_orthogonal_reflection_det_neg_one B hSymm hNondegen
  constructor
  · apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩ g
      rw [← hEquiv, hx g]
    · intro y hy
      obtain ⟨x, hxSO, hProjX⟩ := hSurjSO y (oFixed_le_soFixed B ρdst hy)
      have hInv : ρsrc s (ρsrc s x) = x := by
        rw [← LinearEquiv.mul_apply, ← map_mul, hsSq, map_one]
        rfl
      have hSxSO : ρsrc s x ∈ soFixedSubmodule B ρsrc := by
        intro g hg
        have hConjSO : ((s⁻¹ * g * s : OrthogonalSubgroup B) : V ≃ₗ[K] V) ∈
            SpecialOrthogonalSubgroup B := by
          refine ⟨(s⁻¹ * g * s).property, ?_⟩
          change orthDet B (s⁻¹ * g * s) = 1
          rw [orthDet_mul, orthDet_mul]
          have hG : orthDet B g = 1 := hg.2
          rw [hG, mul_one]
          exact orthDet_inv B s
        calc
          ρsrc g (ρsrc s x) = ρsrc (g * s) x := by rw [map_mul, LinearEquiv.mul_apply]
          _ = ρsrc (s * (s⁻¹ * g * s)) x := by group
          _ = ρsrc s (ρsrc (s⁻¹ * g * s) x) := by rw [map_mul, LinearEquiv.mul_apply]
          _ = ρsrc s x := by rw [hxSO _ hConjSO]
      let xEven : Wsrc := (2 : K)⁻¹ • (x + ρsrc s x)
      have hxEvenSO : xEven ∈ soFixedSubmodule B ρsrc :=
        (soFixedSubmodule B ρsrc).smul_mem (2 : K)⁻¹ ((soFixedSubmodule B ρsrc).add_mem hxSO hSxSO)
      have hxEven : xEven ∈ oFixedSubmodule B ρsrc := by
        rw [soFixed_mem_oFixed_iff_reflection_eq B hNondegen ρsrc hsDet hxEvenSO]
        dsimp [xEven]
        rw [map_smul, map_add, hInv, add_comm]
      refine ⟨xEven, hxEven, ?_⟩
      dsimp [xEven]
      rw [map_smul, map_add, hEquiv, hProjX, hy s, ← two_smul K y, inv_smul_smul₀ two_ne_zero]
  · apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩ g
      rw [← hEquiv, hx g, map_smul]
    · intro y hy
      obtain ⟨x, hxSO, hProjX⟩ := hSurjSO y (oDetEigen_le_soFixed B ρdst hy)
      have hInv : ρsrc s (ρsrc s x) = x := by
        rw [← LinearEquiv.mul_apply, ← map_mul, hsSq, map_one]
        rfl
      have hSxSO : ρsrc s x ∈ soFixedSubmodule B ρsrc := by
        intro g hg
        have hConjSO : ((s⁻¹ * g * s : OrthogonalSubgroup B) : V ≃ₗ[K] V) ∈
            SpecialOrthogonalSubgroup B := by
          refine ⟨(s⁻¹ * g * s).property, ?_⟩
          change orthDet B (s⁻¹ * g * s) = 1
          rw [orthDet_mul, orthDet_mul]
          have hG : orthDet B g = 1 := hg.2
          rw [hG, mul_one]
          exact orthDet_inv B s
        calc
          ρsrc g (ρsrc s x) = ρsrc (g * s) x := by rw [map_mul, LinearEquiv.mul_apply]
          _ = ρsrc (s * (s⁻¹ * g * s)) x := by group
          _ = ρsrc s (ρsrc (s⁻¹ * g * s) x) := by rw [map_mul, LinearEquiv.mul_apply]
          _ = ρsrc s x := by rw [hxSO _ hConjSO]
      let xOdd : Wsrc := (2 : K)⁻¹ • (x - ρsrc s x)
      have hxOddSO : xOdd ∈ soFixedSubmodule B ρsrc :=
        (soFixedSubmodule B ρsrc).smul_mem (2 : K)⁻¹ ((soFixedSubmodule B ρsrc).sub_mem hxSO hSxSO)
      have hxOdd : xOdd ∈ oDetEigenSubmodule B ρsrc := by
        rw [soFixed_mem_oDetEigen_iff_reflection_neg B hNondegen ρsrc hsDet hxOddSO]
        dsimp [xOdd]
        rw [map_smul, map_sub, hInv, ← smul_neg, neg_sub]
      refine ⟨xOdd, hxOdd, ?_⟩
      have hyNeg : ρdst s y = -y := by
        have h : ρdst s y = orthDet B s • y := hy s
        rw [hsDet, neg_one_smul] at h
        exact h
      dsimp [xOdd]
      rw [map_smul, map_sub, hEquiv, hProjX, hyNeg, sub_neg_eq_add, ← two_smul K y,
        inv_smul_smul₀ two_ne_zero]

end OrthogonalParityAndTannakian

section BlockSymmetrizerAnnihilation

variable {K : Type*} [Field K] [CharZero K]

/-- The subgroup of permutations of `Fin N` preserving a level-block assignment `blockOf`. -/
def BlockPermSubgroup {N : ℕ} {L : Type*} (blockOf : Fin N → L) :
    Subgroup (Equiv.Perm (Fin N)) where
  carrier := {σ : Equiv.Perm (Fin N) | ∀ i : Fin N, blockOf (σ i) = blockOf i}
  one_mem' _ := rfl
  mul_mem' {σ τ} hσ hτ i := by
    change blockOf (σ (τ i)) = blockOf i
    rw [hσ (τ i), hτ i]
  inv_mem' {σ} hσ i := by
    have h := hσ (σ.symm i)
    simpa using h.symm

/-- Decidable membership in `BlockPermSubgroup` when `L` has decidable equality. -/
instance instDecidablePredBlockPerm {N : ℕ} {L : Type*} [DecidableEq L]
    (blockOf : Fin N → L) : DecidablePred (· ∈ BlockPermSubgroup blockOf) :=
  fun σ => Fintype.decidableForallFintype (α := Fin N) (p := fun i => blockOf (σ i) = blockOf i)

/-- The unnormalized block-symmetrization sum `∑_{σ ∈ BlockPerm} τ(σ)(w)` on a permutation
representation `τ`. -/
def blockSymmetrizerSum {N : ℕ} {L : Type*} [DecidableEq L]
    (blockOf : Fin N → L)
    {W : Type*} [AddCommGroup W] [Module K W]
    (τ : Equiv.Perm (Fin N) →* (W ≃ₗ[K] W)) (w : W) : W :=
  ∑ σ ∈ (Finset.univ.filter (· ∈ BlockPermSubgroup blockOf)), τ σ w

/-- The normalized block-symmetrizer idempotent `|BlockPerm|⁻¹ • ∑_{σ ∈ BlockPerm} τ(σ)(w)`. -/
noncomputable def blockSymmetrizer {N : ℕ} {L : Type*} [DecidableEq L]
    (blockOf : Fin N → L)
    {W : Type*} [AddCommGroup W] [Module K W]
    (τ : Equiv.Perm (Fin N) →* (W ≃ₗ[K] W)) (w : W) : W :=
  (((Finset.univ.filter (· ∈ BlockPermSubgroup blockOf)).card : K)⁻¹) •
    blockSymmetrizerSum (K := K) blockOf τ w

end BlockSymmetrizerAnnihilation

end TruthMines.HodgeConjecture
