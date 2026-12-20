import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TruthMines.UnconditionalPrimeGaps.ProbedOrdinarySieve

/-! # Chebyshev profiles and half-line convolution -/

set_option autoImplicit false

open scoped BigOperators Interval
open MeasureTheory Set

namespace TruthMines.UnconditionalPrimeGaps

/-- Chebyshev polynomial of the first kind `T_k(z)` defined by the standard 3-term recurrence. -/
def chebT : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, z => z
  | k + 2, z => 2 * z * chebT (k + 1) z - chebT k z

@[simp] lemma chebT_zero (z : ℝ) : chebT 0 z = 1 := rfl
@[simp] lemma chebT_one_idx (z : ℝ) : chebT 1 z = z := rfl
lemma chebT_add_two (k : ℕ) (z : ℝ) :
    chebT (k + 2) z = 2 * z * chebT (k + 1) z - chebT k z := rfl

lemma continuous_chebT : ∀ k : ℕ, Continuous (chebT k)
  | 0 => continuous_const
  | 1 => continuous_id
  | k + 2 => ((continuous_const.mul continuous_id).mul (continuous_chebT (k + 1))).sub
      (continuous_chebT k)

/-! ## Section 2: `IsCoordPolynomial` and `IsPermSymmetric` Closure for Chebyshev Profiles -/

lemma IsCoordPolynomial.const {n : ℕ} (c : ℝ) :
    IsCoordPolynomial n (fun _ => c) :=
  ⟨MvPolynomial.C c, fun _ => by simp⟩

lemma IsCoordPolynomial.coord {n : ℕ} (i : Fin n) :
    IsCoordPolynomial n (fun t => t i) :=
  ⟨MvPolynomial.X i, fun _ => by simp⟩

lemma IsCoordPolynomial.sum {n : ℕ} {ι : Type*} (s : Finset ι) {F : ι → (Fin n → ℝ) → ℝ}
    (hF : ∀ i ∈ s, IsCoordPolynomial n (F i)) :
    IsCoordPolynomial n (fun t => ∑ i ∈ s, F i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsCoordPolynomial.const 0
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))

lemma IsCoordPolynomial.prod {n : ℕ} {ι : Type*} (s : Finset ι) {F : ι → (Fin n → ℝ) → ℝ}
    (hF : ∀ i ∈ s, IsCoordPolynomial n (F i)) :
    IsCoordPolynomial n (fun t => ∏ i ∈ s, F i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsCoordPolynomial.const 1
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))

private lemma isCoordPolynomial_chebT_pair {n : ℕ} {G : (Fin n → ℝ) → ℝ}
    (hG : IsCoordPolynomial n G) (k : ℕ) :
    IsCoordPolynomial n (fun t => chebT k (G t)) ∧
      IsCoordPolynomial n (fun t => chebT (k + 1) (G t)) := by
  induction k with
  | zero =>
    exact ⟨IsCoordPolynomial.const 1, hG⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    simp_rw [chebT_add_two]
    exact (((IsCoordPolynomial.const 2).mul hG).mul ih.2).sub ih.1

lemma IsCoordPolynomial.chebT_comp {n : ℕ} {G : (Fin n → ℝ) → ℝ}
    (hG : IsCoordPolynomial n G) (k : ℕ) :
    IsCoordPolynomial n (fun t => chebT k (G t)) :=
  (isCoordPolynomial_chebT_pair hG k).1

/-- Tail-indexed Chebyshev linear combination `∑_{i} c_i T_{k + i}(z)`. -/
def evalChebAux : ℕ → List ℤ → ℝ → ℝ
  | _, [], _ => 0
  | k, c :: cs, z => (c : ℝ) * chebT k z + evalChebAux (k + 1) cs z

/-- Integer Chebyshev series evaluation `∑_{k=0}^{L-1} c_k T_k(z)`. -/
def evalChebZ (cs : List ℤ) (z : ℝ) : ℝ :=
  evalChebAux 0 cs z

/-- Dyadic Chebyshev polynomial on `[0, γ]` mapped via `z = 2 * (x / γ) - 1`:
`2^{-S} * ∑_k c_k T_k(2 x / γ - 1)`. -/
noncomputable def evalChebScaled (S : ℕ) (γ : ℝ) (cs : List ℤ) (x : ℝ) : ℝ :=
  ((2 : ℝ)⁻¹ ^ S) * evalChebZ cs (2 * (x / γ) - 1)

lemma continuous_evalChebAux : ∀ (k : ℕ) (cs : List ℤ), Continuous (evalChebAux k cs)
  | _, [] => continuous_const
  | k, _ :: cs => (continuous_const.mul (continuous_chebT k)).add (continuous_evalChebAux (k + 1) cs)

lemma continuous_evalChebZ (cs : List ℤ) : Continuous (evalChebZ cs) :=
  continuous_evalChebAux 0 cs

lemma continuous_evalChebScaled (S : ℕ) (γ : ℝ) (cs : List ℤ) :
    Continuous (evalChebScaled S γ cs) :=
  continuous_const.mul ((continuous_evalChebZ cs).comp
    ((continuous_const.mul (continuous_id.div_const γ)).sub continuous_const))

private lemma isCoordPolynomial_evalChebAux {n : ℕ} {G : (Fin n → ℝ) → ℝ}
    (hG : IsCoordPolynomial n G) :
    ∀ (k : ℕ) (cs : List ℤ), IsCoordPolynomial n (fun t => evalChebAux k cs (G t))
  | _, [] => IsCoordPolynomial.const 0
  | k, c :: cs =>
      ((IsCoordPolynomial.const (c : ℝ)).mul (hG.chebT_comp k)).add
        (isCoordPolynomial_evalChebAux hG (k + 1) cs)

lemma IsCoordPolynomial.evalChebScaled_comp {n : ℕ} {G : (Fin n → ℝ) → ℝ}
    (hG : IsCoordPolynomial n G) (S : ℕ) (γ : ℝ) (cs : List ℤ) :
    IsCoordPolynomial n (fun t => evalChebScaled S γ cs (G t)) := by
  unfold evalChebScaled evalChebZ
  have hlin : IsCoordPolynomial n (fun t => 2 * (G t / γ) - 1) := by
    simp_rw [div_eq_mul_inv]
    exact ((IsCoordPolynomial.const 2).mul (hG.mul (IsCoordPolynomial.const γ⁻¹))).sub
      (IsCoordPolynomial.const 1)
  exact (IsCoordPolynomial.const ((2 : ℝ)⁻¹ ^ S)).mul
    (isCoordPolynomial_evalChebAux hlin 0 cs)

/-- Coordinate-symmetric tagged Chebyshev profile on `ℝ^n`:
`(∏_l g(t_l)) * (H_0(∑_l t_l) + (1 / n) ∑_{a < T_extra} H_{a+1}(∑_l t_l) * (∑_l φ_a(t_l)))`. -/
noncomputable def symChebProfile (n T_extra S : ℕ) (α γ : ℝ)
    (cg : List ℤ) (cphis : Fin T_extra → List ℤ)
    (cH0 : List ℤ) (cH : Fin T_extra → List ℤ) (t : Fin n → ℝ) : ℝ :=
  (∏ l : Fin n, evalChebScaled S α cg (t l)) *
    (evalChebScaled S γ cH0 (∑ l : Fin n, t l) +
      ((n : ℝ)⁻¹) * ∑ a : Fin T_extra,
        evalChebScaled S γ (cH a) (∑ l : Fin n, t l) *
          (∑ l : Fin n, evalChebScaled S α (cphis a) (t l)))

theorem isCoordPolynomial_symChebProfile (n T_extra S : ℕ) (α γ : ℝ)
    (cg : List ℤ) (cphis : Fin T_extra → List ℤ)
    (cH0 : List ℤ) (cH : Fin T_extra → List ℤ) :
    IsCoordPolynomial n (symChebProfile n T_extra S α γ cg cphis cH0 cH) := by
  have hsum : IsCoordPolynomial n (fun t : Fin n → ℝ => ∑ l : Fin n, t l) :=
    IsCoordPolynomial.sum Finset.univ (fun l _ => IsCoordPolynomial.coord l)
  have hprod : IsCoordPolynomial n (fun t : Fin n → ℝ =>
      ∏ l : Fin n, evalChebScaled S α cg (t l)) :=
    IsCoordPolynomial.prod Finset.univ
      (fun l _ => (IsCoordPolynomial.coord l).evalChebScaled_comp S α cg)
  have hH0 : IsCoordPolynomial n (fun t => evalChebScaled S γ cH0 (∑ l : Fin n, t l)) :=
    hsum.evalChebScaled_comp S γ cH0
  have hextra : IsCoordPolynomial n (fun t =>
      ∑ a : Fin T_extra,
        evalChebScaled S γ (cH a) (∑ l : Fin n, t l) *
          (∑ l : Fin n, evalChebScaled S α (cphis a) (t l))) :=
    IsCoordPolynomial.sum Finset.univ (fun a _ =>
      (hsum.evalChebScaled_comp S γ (cH a)).mul
        (IsCoordPolynomial.sum Finset.univ
          (fun l _ => (IsCoordPolynomial.coord l).evalChebScaled_comp S α (cphis a))))
  exact hprod.mul (hH0.add ((IsCoordPolynomial.const (n : ℝ)⁻¹).mul hextra))

theorem isPermSymmetric_symChebProfile (n T_extra S : ℕ) (α γ : ℝ)
    (cg : List ℤ) (cphis : Fin T_extra → List ℤ)
    (cH0 : List ℤ) (cH : Fin T_extra → List ℤ) :
    IsPermSymmetric n (symChebProfile n T_extra S α γ cg cphis cH0 cH) := by
  intro σ x
  unfold symChebProfile
  have hsum : (∑ l : Fin n, (x ∘ σ) l) = ∑ l : Fin n, x l := Equiv.sum_comp σ x
  have hprod : (∏ l : Fin n, evalChebScaled S α cg ((x ∘ σ) l)) =
      ∏ l : Fin n, evalChebScaled S α cg (x l) :=
    Equiv.prod_comp σ (fun l => evalChebScaled S α cg (x l))
  have hphi : ∀ a : Fin T_extra,
      (∑ l : Fin n, evalChebScaled S α (cphis a) ((x ∘ σ) l)) =
        ∑ l : Fin n, evalChebScaled S α (cphis a) (x l) :=
    fun a => Equiv.sum_comp σ (fun l => evalChebScaled S α (cphis a) (x l))
  simp_rw [hsum, hprod, hphi]

/-- Real half-line convolution `(f ⋆₀ g)(τ) = ∫_0^τ f(x) g(τ - x) dx`. -/
noncomputable def conv0 (f g : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..τ, f x * g (τ - x)

lemma conv0_comm (f g : ℝ → ℝ) (τ : ℝ) : conv0 f g τ = conv0 g f τ := by
  unfold conv0
  have h : (∫ x in (0 : ℝ)..τ, g (τ - x) * f (τ - (τ - x))) =
      ∫ x in (τ - τ)..(τ - (0 : ℝ)), g x * f (τ - x) :=
    intervalIntegral.integral_comp_sub_left (fun x => g x * f (τ - x)) τ
  simpa [sub_self, sub_zero, mul_comm] using h

end TruthMines.UnconditionalPrimeGaps
