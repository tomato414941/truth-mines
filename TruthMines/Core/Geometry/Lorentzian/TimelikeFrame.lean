module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Algebra.CharP.Invertible
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Timelike orthogonal complements and adapted Lorentz frames

A spacelike subspace of codimension one forces positivity on the complement
of every timelike vector. Conversely, an intrinsic normalized observer extends
to an orthogonal basis with positive remaining directions. This is the
linear-algebraic observer decomposition; no global time orientation is chosen.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace TruthMines.Core.Geometry.Lorentzian.Inertia
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

/-- In a finite-dimensional real symmetric form admitting a positive subspace of
codimension one, the orthogonal complement of every negative vector is positive definite. -/
theorem positive_on_timelike_orthogonal (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm)
    (S : W →ₗ[ℝ] V) (hdim : Module.finrank ℝ V = Module.finrank ℝ W + 1)
    (hS : ∀ w : W, w ≠ 0 → 0 < B (S w) (S w))
    {t : V} (ht : B t t < 0) (v : V) (hort : B t v = 0) (hv : v ≠ 0) : 0 < B v v := by
  let A : (W × ℝ) →ₗ[ℝ] V := S.coprod (LinearMap.toSpanSingleton ℝ V t)
  have An (w : W) (a : ℝ) : A (w,a) = S w + a • t := rfl
  have hpos (w : W) : 0 ≤ B (S w) (S w) := by
    by_cases hw : w = 0
    · simp [hw]
    · exact (hS w hw).le
  have hinj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).2
    rintro ⟨w,a⟩ h
    rw [An] at h
    have hs : S w = -(a • t) := by
      simpa using congrArg (fun z : V => z - a • t) h
    have q : B (S w) (S w) = a ^ 2 * B t t := by
      rw [hs]
      simp only [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    have ha : a = 0 := by
      by_contra ha
      exact (not_lt_of_ge (hpos w)) (q.trans_lt (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ha) ht))
    have hw : w = 0 := by
      by_contra hw
      have hp := hS w hw
      rw [q, ha] at hp
      simp at hp
    simp [hw,ha]
  have hd : Module.finrank ℝ (W × ℝ) = Module.finrank ℝ V := by simp [Module.finrank_prod,hdim]
  obtain ⟨⟨w,a⟩, hwa⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hinj v
  rw [An] at hwa
  subst v
  by_cases ha : a = 0
  · have hw : w ≠ 0 := by
      intro hw
      apply hv
      simp [ha,hw]
    simpa [ha] using hS w hw
  · have q : B (S w + a • t) (S w + a • t) = B (S w) (S w) - a ^ 2 * B t t := by
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hB.eq (S w) t]
      simp only [map_add, map_smul, smul_eq_mul] at hort
      linear_combination 2 * a * hort
    rw [q]
    linarith [hpos w, mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ha) ht]

/-- The codimension-one frame criterion yields the normalized intrinsic timelike
witness used by the smooth metric interface. No timelike orientation is chosen globally. -/
theorem normalized_timelike_of_spacelike_frame (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm)
    (S : W →ₗ[ℝ] V) (hdim : Module.finrank ℝ V = Module.finrank ℝ W + 1)
    (hS : ∀ w : W, w ≠ 0 → 0 < B (S w) (S w))
    {t : V} (ht : B t t < 0) :
    ∃ n : V, B n n = -1 ∧ ∀ v : V, B n v = 0 → v ≠ 0 → 0 < B v v := by
  let s := Real.sqrt (-(B t t))
  have hs : 0 < s := Real.sqrt_pos.2 (neg_pos.2 ht)
  have hsq : s ^ 2 = -(B t t) := Real.sq_sqrt (neg_nonneg.2 ht.le)
  refine ⟨s⁻¹ • t, ?_, ?_⟩
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    field_simp [hs.ne']
    nlinarith [hsq]
  · intro v orth hv
    have orth' : B t v = 0 := by
      simpa [map_smul, hs.ne', smul_eq_mul] using orth
    exact positive_on_timelike_orthogonal B hB S hdim hS ht v orth' hv


open Module

/-- An actual semi-orthogonal basis beginning with the specified timelike observer.
It is obtained from the orthogonal basis of the positive subspace in Mathlib. -/
theorem exists_adapted_timelike_basis (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm)
    {n : ℕ} (hd : Module.finrank ℝ V = n+1) {t : V} (ht : B t t = -1)
    (hp : ∀ v : V, B t v = 0 → v ≠ 0 → 0 < B v v) :
    ∃ b : Basis (Fin (n+1)) ℝ V, b 0 = t ∧ B.IsOrthoᵢ b ∧ ∀ i : Fin n, 0 < B (b i.succ) (b i.succ) := by
  let K := LinearMap.ker (B t)
  have hn : B t ≠ 0 := by
    intro h
    simp [h] at ht
  have hk : Module.finrank ℝ K = n := by
    have H := Module.Dual.finrank_ker_add_one_of_ne_zero hn
    rw [hd] at H
    exact Nat.succ.inj H
  let C := B.domRestrict₁₂ K K
  have hC : C.IsSymm := ⟨fun x y => hB.eq x.val y.val⟩
  have bk : ∃ e : Basis (Fin n) ℝ K, C.IsOrthoᵢ e := by
    rw [← hk]
    exact LinearMap.BilinForm.exists_orthogonal_basis hC
  obtain ⟨e,he⟩ := bk
  have hli (a : ℝ) (x : V) (hx : x ∈ K) (H : a • t + x = 0) : a = 0 := by
    change B t x = 0 at hx
    have hh := congrArg (B t) H
    simpa [ht,hx,smul_eq_mul] using hh
  have hspan (x : V) : ∃ a : ℝ, x + a • t ∈ K := by
    refine ⟨B t x,?_⟩
    change B t (x + (B t x) • t) = 0
    simp [ht,smul_eq_mul]
  let b := Basis.mkFinCons t e hli hspan
  have h0 : b 0 = t := by simp [b,Basis.coe_mkFinCons]
  have heval (i : Fin n) : b i.succ = (e i : V) := by simp [b,Basis.coe_mkFinCons]
  refine ⟨b,h0,?_,?_⟩
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro h; exact (h rfl).elim
      · intro _
        change B (b 0) (b j.succ) = 0
        rw [h0,heval]
        exact (e j).prop
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro _
        change B (b i.succ) (b 0) = 0
        rw [h0,heval,hB.eq]
        exact (e i).prop
      · intro hij
        change B (b i.succ) (b j.succ) = 0
        rw [heval,heval]
        exact he (ne_of_apply_ne Fin.succ hij)
  · intro i
    rw [heval]
    apply hp _ (e i).prop
    intro h
    exact e.ne_zero i (Subtype.ext h)


end TruthMines.Core.Geometry.Lorentzian.Inertia
