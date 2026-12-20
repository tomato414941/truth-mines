module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import TruthMines.PositiveCharPowering.Defs
public import TruthMines.PositiveCharPowering.UnivariateABC

/-!
# Two-Stage Affine-Line Black-Box PIT Lifting for Sums of High Powers

Constructs an explicit polynomial-size hitting set for `Σ^r ∧^d C_Δ` (`PowerSumClass r d C`) from
any size-`A` hitting set for `Σ^2 C_Δ` (`Sigma2Class C`) while decoupling the field-characteristic
threshold from the base hitting-set size `A = |H|`.

In Theorem 3.1 of Kaplan, Shpilka, and Tal (`arXiv:2611.07106` / ECCC `TR26-029`), evaluating
`P ∈ Σ^r ∧^d C_Δ` directly along a degree-`(A - 1)` Lagrange interpolating curve `H(t)` through `H`
inflates the degree of each base polynomial `T_i ∘ H` to `Δ(A - 1)`, forcing
`p = 0` or `p > (r - 1) d Δ A`.

Instead, we evaluate along the polynomial-size family of affine lines
`L_{α, β}(t) = H(α) + t (H(β) - H(α))` (`α ∈ U₀`, `β ∈ V₀`, `t ∈ T₀`) connecting pairs of points
on the Lagrange curve `H`:
1. Stage 1 picks `(α, β) ∈ U₀ × V₀` (with `|U₀| > r Δ (A - 1)` and `|V₀| > C(r, 2) Δ (A - 1)`)
   so that every `T_i(H(α)) ≠ 0` and every `2 × 2` evaluation determinant
   `T_i(H(α)) T_j(H(β)) - T_j(H(α)) T_i(H(β)) ≠ 0` (`i < j`), using only the `Σ^2 C_Δ` hitting
   property on `H` (and zero characteristic restrictions).
2. Stage 2 restricts `P` to `L_{α, β}(t)`, where each `T_i ∘ L_{α, β}` is nonzero, pairwise
   non-associate, and has univariate degree at most `Δ` (independent of `A`!). Applying
   `linearIndependent_univariate_powers` shows `P ∘ L_{α, β} ≠ 0` of degree at most `d Δ`
   whenever `PowerSumAdmissible (ringChar F) r d Δ` holds (`r ≤ 2` unconditionally; `r = 3` and
   `3 ≤ charFreeExp p d` in arbitrary characteristic `p ≥ 0`; general `r` under
   `(r - 1)^2 ≤ charFreeExp p d + 1` and `p = 0 ∨ charFreeExp p d * Δ < p`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.PositiveCharPowering

open Polynomial

/-- Coordinatewise Lagrange interpolating curve `H : σ → E[X]` of degree at most `A - 1` passing
through `u k` (mapped into `E`) at node `a k` for each `k : Fin A`. -/
noncomputable def lagrangeCurve {σ F E : Type*} [Field F] [Field E] [Algebra F E]
    {A : ℕ} (u : Fin A → σ → F) (a : Fin A → E) (x : σ) : Polynomial E :=
  Lagrange.interpolate Finset.univ a (fun k => algebraMap F E (u k x))

/-- Point `H(α) + t (H(β) - H(α)) ∈ (σ → E)` on the affine line connecting `H(α)` and `H(β)`. -/
noncomputable def affineLineLiftPoint {σ F E : Type*} [Field F] [Field E] [Algebra F E]
    {A : ℕ} (u : Fin A → σ → F) (a : Fin A → E) (α β t : E) (x : σ) : E :=
  (lagrangeCurve u a x).eval α +
    t * ((lagrangeCurve u a x).eval β - (lagrangeCurve u a x).eval α)

/-- Explicit two-stage affine-line lifted hitting set
`{H(α) + t (H(β) - H(α)) : α ∈ U₀, β ∈ V₀, t ∈ T₀} ⊆ (σ → E)`. -/
noncomputable def affineLineLiftHittingSet {σ F E : Type*} [Field F] [Field E] [Algebra F E]
    [DecidableEq (σ → E)] {A : ℕ} (u : Fin A → σ → F) (a : Fin A → E)
    (U₀ V₀ T₀ : Finset E) : Finset (σ → E) :=
  ((U₀ ×ˢ V₀) ×ˢ T₀).image fun p => affineLineLiftPoint u a p.1.1 p.1.2 p.2

/-- The lifted hitting set has size at most `|U₀| · |V₀| · |T₀|`. -/
theorem card_affineLineLiftHittingSet_le {σ F E : Type*} [Field F] [Field E] [Algebra F E]
    [DecidableEq (σ → E)] {A : ℕ} (u : Fin A → σ → F) (a : Fin A → E)
    (U₀ V₀ T₀ : Finset E) :
    (affineLineLiftHittingSet u a U₀ V₀ T₀).card ≤ U₀.card * V₀.card * T₀.card := by
  calc
    (affineLineLiftHittingSet u a U₀ V₀ T₀).card
        ≤ ((U₀ ×ˢ V₀) ×ˢ T₀).card := Finset.card_image_le
    _ = U₀.card * V₀.card * T₀.card := by simp [Finset.card_product, mul_assoc]

/-! ## Internal Polynomial Degree, Base-Change, and Reduction Helpers -/

private theorem ringChar_eq_of_alg (F E : Type*) [Field F] [Field E] [Algebra F E] :
    ringChar E = ringChar F := by
  apply Nat.dvd_antisymm
  · rw [← ringChar.spec, ← map_natCast (algebraMap F E), ringChar.Nat.cast_ringChar, map_zero]
  · rw [← ringChar.spec]
    have h : (algebraMap F E) (ringChar E : F) = 0 := by
      rw [map_natCast, ringChar.Nat.cast_ringChar]
    exact (RingHom.injective (algebraMap F E)) (h.trans (map_zero _).symm)

private theorem exists_eval_ne_zero_of_natDegree_lt {E : Type*} [Field E]
    {P : Polynomial E} (hP : P ≠ 0) {S : Finset E} (hcard : P.natDegree < S.card) :
    ∃ x ∈ S, P.eval x ≠ 0 := by
  by_contra hall
  push Not at hall
  have hsub : S.val ⊆ P.roots := fun x hx =>
    (Polynomial.mem_roots hP).mpr (hall x hx)
  exact Nat.not_lt.mpr (Polynomial.card_le_degree_of_subset_roots hsub) hcard

private theorem natDegree_finset_prod_le {E ι : Type*} [CommRing E]
    (S : Finset ι) (f : ι → Polynomial E) (B : ℕ) (hf : ∀ i ∈ S, (f i).natDegree ≤ B) :
    (∏ i ∈ S, f i).natDegree ≤ S.card * B := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm _ B]
    refine le_trans Polynomial.natDegree_mul_le (Nat.add_le_add
      (hf a (Finset.mem_insert_self a S))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem natDegree_aeval_le {σ E : Type*} [CommRing E]
    (g : σ → Polynomial E) (B : ℕ) (hg : ∀ x, (g x).natDegree ≤ B)
    (P : MvPolynomial σ E) :
    (MvPolynomial.aeval g P).natDegree ≤ P.totalDegree * B := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    ← Polynomial.C_mul']
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  rw [Finsupp.prod]
  have hprod : ∀ (S : Finset σ),
      (∏ x ∈ S, (g x) ^ (m x)).natDegree ≤ (∑ x ∈ S, m x) * B := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x S hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx, add_mul]
      refine le_trans Polynomial.natDegree_mul_le (Nat.add_le_add ?_ ih)
      exact le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left (m x) (hg x))
  refine le_trans (hprod m.support) (Nat.mul_le_mul_right B ?_)
  exact MvPolynomial.le_totalDegree hm

private theorem eval_aeval_poly {σ E : Type*} [CommRing E]
    (g : σ → Polynomial E) (P : MvPolynomial σ E) (t : E) :
    (MvPolynomial.aeval g P).eval t = MvPolynomial.eval (fun x => (g x).eval t) P := by
  let evHom : Polynomial E →+* E := Polynomial.evalRingHom t
  have h1 : (MvPolynomial.aeval g P).eval t = evHom ((MvPolynomial.aeval g).toRingHom P) := rfl
  rw [h1]
  have hcomp : evHom.comp (MvPolynomial.aeval g).toRingHom =
      MvPolynomial.eval (fun x => (g x).eval t) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [evHom]
    · intro x
      simp [evHom]
  exact RingHom.congr_fun hcomp P

private theorem hitting_sigma2_baseChange {σ F E : Type*} [Field F] [Field E] [Algebra F E]
    {C : Set (MvPolynomial σ F)} {A : ℕ} (u : Fin A → σ → F)
    (hH : ∀ Q ∈ Sigma2Class C, Q ≠ 0 → ∃ k : Fin A, MvPolynomial.eval (u k) Q ≠ 0)
    {f₁ f₂ : MvPolynomial σ F} (hf₁ : f₁ ∈ C) (hf₂ : f₂ ∈ C)
    (hli : ∀ b₁ b₂ : F, b₁ • f₁ + b₂ • f₂ = 0 → b₁ = 0 ∧ b₂ = 0)
    {c₁ c₂ : E} (hc₁ : c₁ ≠ 0) :
    ∃ k : Fin A,
      c₁ * algebraMap F E (MvPolynomial.eval (u k) f₁) +
        c₂ * algebraMap F E (MvPolynomial.eval (u k) f₂) ≠ 0 := by
  have hinj : Function.Injective (algebraMap F E) := RingHom.injective _
  by_cases hrat : ∃ b : F, algebraMap F E b = c₁⁻¹ * c₂
  · rcases hrat with ⟨b, hb⟩
    have hc₂_eq : c₂ = c₁ * algebraMap F E b := by
      rw [hb, ← mul_assoc, mul_inv_cancel₀ hc₁, one_mul]
    let Q : MvPolynomial σ F := (1 : F) • f₁ + b • f₂
    have hQ_mem : Q ∈ Sigma2Class C := ⟨1, b, f₁, f₂, hf₁, hf₂, rfl⟩
    have hQ_ne : Q ≠ 0 := fun h0 => one_ne_zero (hli 1 b h0).1
    rcases hH Q hQ_mem hQ_ne with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hval : c₁ * algebraMap F E (MvPolynomial.eval (u k) f₁) +
        c₂ * algebraMap F E (MvPolynomial.eval (u k) f₂) =
        c₁ * algebraMap F E (MvPolynomial.eval (u k) Q) := by
      have hQ_ev : MvPolynomial.eval (u k) Q =
          MvPolynomial.eval (u k) f₁ + b * MvPolynomial.eval (u k) f₂ := by
        dsimp [Q]
        rw [one_smul, ← MvPolynomial.C_mul', map_add, map_mul, MvPolynomial.eval_C]
      rw [hQ_ev, map_add, map_mul, hc₂_eq]
      ring
    rw [hval]
    exact mul_ne_zero hc₁ fun h0 => hk (hinj (h0.trans (map_zero _).symm))
  · push Not at hrat
    have hf₂_ne : f₂ ≠ 0 := fun h0 =>
      one_ne_zero (hli 0 1 (by simp [h0])).2
    have hf₂_mem : (0 : F) • f₁ + (1 : F) • f₂ ∈ Sigma2Class C := ⟨0, 1, f₁, f₂, hf₁, hf₂, rfl⟩
    rcases hH _ hf₂_mem (by simpa using hf₂_ne) with ⟨k, hk⟩
    have hk' : MvPolynomial.eval (u k) f₂ ≠ 0 := by simpa using hk
    refine ⟨k, ?_⟩
    intro hsum0
    have hev2_ne : algebraMap F E (MvPolynomial.eval (u k) f₂) ≠ 0 :=
      fun h0 => hk' (hinj (h0.trans (map_zero _).symm))
    apply hrat (- (MvPolynomial.eval (u k) f₁ / MvPolynomial.eval (u k) f₂))
    rw [map_neg, map_div₀]
    apply mul_left_cancel₀ hc₁
    apply mul_right_cancel₀ hev2_ne
    calc
      c₁ * (-(algebraMap F E (MvPolynomial.eval (u k) f₁) /
          algebraMap F E (MvPolynomial.eval (u k) f₂))) *
          algebraMap F E (MvPolynomial.eval (u k) f₂)
          = - (c₁ * algebraMap F E (MvPolynomial.eval (u k) f₁)) := by
              rw [mul_neg, neg_mul, mul_assoc, div_mul_cancel₀ _ hev2_ne]
      _ = c₂ * algebraMap F E (MvPolynomial.eval (u k) f₂) := by
              linear_combination -hsum0
      _ = c₁ * (c₁⁻¹ * c₂) * algebraMap F E (MvPolynomial.eval (u k) f₂) := by
              rw [← mul_assoc, mul_inv_cancel₀ hc₁, one_mul]

private theorem exists_reduced_power_sum {σ F : Type*} [Field F]
    {C : Set (MvPolynomial σ F)} {d m : ℕ} (hd : 0 < d)
    (c : Fin m → F) (f : Fin m → MvPolynomial σ F) (hf : ∀ i, f i ∈ C) :
    ∃ (m' : ℕ) (_ : m' ≤ m) (c' : Fin m' → F) (G : Fin m' → MvPolynomial σ F),
      (∀ k, c' k ≠ 0) ∧
      (∀ k, G k ∈ C) ∧
      (∀ k, G k ≠ 0) ∧
      Pairwise (fun k₁ k₂ => ∀ b₁ b₂ : F, b₁ • G k₁ + b₂ • G k₂ = 0 → b₁ = 0 ∧ b₂ = 0) ∧
      (∑ i : Fin m, c i • (f i) ^ d) = ∑ k : Fin m', c' k • (G k) ^ d := by
  classical
  induction m with
  | zero =>
    refine ⟨0, le_refl 0, Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_, by simp⟩
    · intro k; exact k.elim0
    · intro k; exact k.elim0
    · intro k; exact k.elim0
    · intro k; exact k.elim0
  | succ m ih =>
    rcases ih (fun i => c i.castSucc) (fun i => f i.castSucc) (fun i => hf i.castSucc) with
      ⟨m', hm', c', G, hc'_ne, hG_mem, hG_ne, hG_li, hsum_ih⟩
    let cL : F := c (Fin.last m)
    let fL : MvPolynomial σ F := f (Fin.last m)
    have hfL_mem : fL ∈ C := hf (Fin.last m)
    rw [Fin.sum_univ_castSucc, hsum_ih]
    by_cases hzero : cL = 0 ∨ fL = 0
    · refine ⟨m', le_trans hm' (Nat.le_succ m), c', G, hc'_ne, hG_mem, hG_ne, hG_li, ?_⟩
      rcases hzero with hc0 | hf0
      · simp [cL, hc0]
      · simp [fL, hf0, zero_pow hd.ne']
    · push Not at hzero
      rcases hzero with ⟨hcL_ne, hfL_ne⟩
      by_cases hdep : ∃ (k₀ : Fin m') (b₁ b₂ : F),
          (b₁ ≠ 0 ∨ b₂ ≠ 0) ∧ b₁ • G k₀ + b₂ • fL = 0
      · rcases hdep with ⟨k₀, b₁, b₂, hb_ne, hrel⟩
        have hb₂_ne : b₂ ≠ 0 := by
          intro hb₂0
          rw [hb₂0, zero_smul, add_zero] at hrel
          have hb₁0 : b₁ = 0 := (smul_eq_zero.mp hrel).resolve_right (hG_ne k₀)
          rcases hb_ne with h1 | h2
          · exact h1 hb₁0
          · exact h2 hb₂0
        let lam : F := - (b₂⁻¹ * b₁)
        have hfL_eq : fL = lam • G k₀ := by
          have h1 : b₂ • fL = (-b₁) • G k₀ := by
            rw [neg_smul]
            exact eq_neg_of_add_eq_zero_right hrel
          have h2 := congr_arg (fun P => b₂⁻¹ • P) h1
          simpa [smul_smul, inv_mul_cancel₀ hb₂_ne, lam, mul_neg] using h2
        have hfL_pow : fL ^ d = (lam ^ d) • (G k₀) ^ d := by
          rw [hfL_eq, smul_pow]
        let γ : F := c' k₀ + cL * lam ^ d
        by_cases hγ : γ = 0
        · -- Cancel slot k₀ out completely
          have hm'_pos : 0 < m' := Fin.pos k₀
          rcases Nat.exists_eq_succ_of_ne_zero hm'_pos.ne' with ⟨m'', rfl⟩
          refine ⟨m'', by omega,
            (fun j => c' (k₀.succAbove j)),
            (fun j => G (k₀.succAbove j)),
            (fun j => hc'_ne _),
            (fun j => hG_mem _),
            (fun j => hG_ne _),
            (fun j₁ j₂ hne => hG_li ((Fin.succAbove_right_injective).ne hne)), ?_⟩
          rw [Fin.sum_univ_succAbove (fun k => c' k • (G k) ^ d) k₀]
          change (c' k₀ • (G k₀) ^ d + ∑ j : Fin m'', c' (k₀.succAbove j) • (G (k₀.succAbove j)) ^ d) +
            cL • fL ^ d = _
          rw [hfL_pow, smul_smul]
          have hcancel : c' k₀ • (G k₀) ^ d + (cL * lam ^ d) • (G k₀) ^ d = 0 := by
            rw [← add_smul]
            change γ • (G k₀) ^ d = 0
            rw [hγ, zero_smul]
          calc
            c' k₀ • (G k₀) ^ d + (∑ j : Fin m'', c' (k₀.succAbove j) • (G (k₀.succAbove j)) ^ d) +
                (cL * lam ^ d) • (G k₀) ^ d
                = (c' k₀ • (G k₀) ^ d + (cL * lam ^ d) • (G k₀) ^ d) +
                    ∑ j : Fin m'', c' (k₀.succAbove j) • (G (k₀.succAbove j)) ^ d := by abel
            _ = ∑ j : Fin m'', c' (k₀.succAbove j) • (G (k₀.succAbove j)) ^ d := by
                rw [hcancel, zero_add]
        · -- Merge into slot k₀ with nonzero updated scalar γ
          let c'' : Fin m' → F := Function.update c' k₀ γ
          refine ⟨m', le_trans hm' (Nat.le_succ m), c'', G, ?_, hG_mem, hG_ne, hG_li, ?_⟩
          · intro k
            by_cases hk : k = k₀
            · subst hk; simpa [c''] using hγ
            · simpa [c'', hk] using hc'_ne k
          · have hsplit1 := (Finset.add_sum_erase Finset.univ
              (fun k => c' k • (G k) ^ d) (Finset.mem_univ k₀)).symm
            have hsplit2 := (Finset.add_sum_erase Finset.univ
              (fun k => c'' k • (G k) ^ d) (Finset.mem_univ k₀)).symm
            rw [hsplit1, hsplit2]
            have hrest : ∑ k ∈ Finset.univ.erase k₀, c' k • (G k) ^ d =
                ∑ k ∈ Finset.univ.erase k₀, c'' k • (G k) ^ d := by
              refine Finset.sum_congr rfl fun k hk => ?_
              simp [c'', (Finset.mem_erase.mp hk).1]
            rw [hrest]
            change (c' k₀ • (G k₀) ^ d + _) + cL • fL ^ d = c'' k₀ • (G k₀) ^ d + _
            dsimp [c'', γ]
            rw [Function.update_self, hfL_pow, smul_smul, add_smul]
            abel
      · -- Append (cL, fL) as a new linearly independent slot
        have hli_new : ∀ (k : Fin m') (b₁ b₂ : F), b₁ • G k + b₂ • fL = 0 → b₁ = 0 ∧ b₂ = 0 := by
          intro k b₁ b₂ h0
          by_contra hnot
          apply hdep
          refine ⟨k, b₁, b₂, ?_, h0⟩
          by_contra hall0
          push Not at hall0
          exact hnot hall0
        let c'' : Fin (m' + 1) → F := Fin.snoc c' cL
        let G'' : Fin (m' + 1) → MvPolynomial σ F := Fin.snoc G fL
        refine ⟨m' + 1, Nat.succ_le_succ hm', c'', G'', ?_, ?_, ?_, ?_, ?_⟩
        · intro k
          refine Fin.lastCases ?_ ?_ k
          · simpa [c''] using hcL_ne
          · intro j; simpa [c''] using hc'_ne j
        · intro k
          refine Fin.lastCases ?_ ?_ k
          · simpa [G''] using hfL_mem
          · intro j; simpa [G''] using hG_mem j
        · intro k
          refine Fin.lastCases ?_ ?_ k
          · simpa [G''] using hfL_ne
          · intro j; simpa [G''] using hG_ne j
        · intro k₁ k₂ hne b₁ b₂
          revert hne
          refine Fin.lastCases ?_ (fun j₁ => ?_) k₁
          · refine Fin.lastCases ?_ (fun j₂ => ?_) k₂
            · intro hne; exact False.elim (hne rfl)
            · intro _ hrel
              simp only [G'', Fin.snoc_last, Fin.snoc_castSucc] at hrel
              rw [add_comm] at hrel
              exact (hli_new j₂ b₂ b₁ hrel).symm
          · refine Fin.lastCases ?_ (fun j₂ => ?_) k₂
            · intro _ hrel
              simp only [G'', Fin.snoc_last, Fin.snoc_castSucc] at hrel
              exact hli_new j₁ b₁ b₂ hrel
            · intro hne hrel
              simp only [G'', Fin.snoc_castSucc] at hrel
              have hjne : j₁ ≠ j₂ := fun h => hne (h ▸ rfl)
              exact hG_li hjne b₁ b₂ hrel
        · rw [Fin.sum_univ_castSucc]
          simp [c'', G'', cL, fL]

private theorem card_upperPairs_le_choose_two (m : ℕ) :
    ((Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 < p.2).card ≤ m.choose 2 := by
  let Pairs := (Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 < p.2
  let toPairSet : Fin m × Fin m → Finset (Fin m) := fun p => {p.1, p.2}
  have hmaps : ∀ p ∈ Pairs, toPairSet p ∈ (Finset.univ : Finset (Fin m)).powersetCard 2 := by
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    exact Finset.card_pair (ne_of_lt hlt)
  have hinj : Set.InjOn toPairSet Pairs := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hlt₁ : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
    have hlt₂ : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
    have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) := by
      change p₁.1 ∈ toPairSet p₂; rw [← heq]; simp [toPairSet]
    have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) := by
      change p₁.2 ∈ toPairSet p₂; rw [← heq]; simp [toPairSet]
    have hn1 : p₂.1 ∈ ({p₁.1, p₁.2} : Finset (Fin m)) := by
      change p₂.1 ∈ toPairSet p₁; rw [heq]; simp [toPairSet]
    have hn2 : p₂.2 ∈ ({p₁.1, p₁.2} : Finset (Fin m)) := by
      change p₂.2 ∈ toPairSet p₁; rw [heq]; simp [toPairSet]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hn1 hn2
    ext <;> omega
  calc
    Pairs.card ≤ ((Finset.univ : Finset (Fin m)).powersetCard 2).card :=
      Finset.card_le_card_of_injOn toPairSet hmaps hinj
    _ = m.choose 2 := by simp

/-! ## Main Theorem: Two-Stage Affine-Line Black-Box PIT Lifting -/

/-- **Two-Stage Affine-Line Black-Box PIT Lifting Theorem.**
Given any degree-`≤ Δ` polynomial class `C ⊆ F[X_σ]` and any size-`A` hitting set
`u : Fin A → (σ → F)` for `Σ^2 C` (`Sigma2Class C`), over any field extension `E / F` containing
`A` distinct interpolation nodes `a : Fin A → E` and grids `U₀, V₀, T₀ ⊆ E` with
`|U₀| > r Δ (A - 1)`, `|V₀| > C(r, 2) Δ (A - 1)`, and `|T₀| > d Δ`, the explicit polynomial-size
set `affineLineLiftHittingSet u a U₀ V₀ T₀ ⊆ (σ → E)` is a hitting set for `Σ^r ∧^d C`
(`PowerSumClass r d C`) whenever `PowerSumAdmissible (ringChar F) r d Δ` holds.

In particular, the characteristic requirement is completely independent of the base hitting-set
size `A`, improving Theorem 3.1 of Kaplan, Shpilka, and Tal (`arXiv:2611.07106`, which required
`p = 0` or `p > (r - 1) d Δ A`). -/
theorem isExtHittingSetFor_powerSumClass_affineLineLift
    {σ F E : Type*} [Field F] [Field E] [Algebra F E] [DecidableEq (σ → E)]
    {C : Set (MvPolynomial σ F)} {r d Δ A : ℕ}
    (hd : 0 < d)
    (hC_deg : ∀ f ∈ C, f.totalDegree ≤ Δ)
    (hadm : PowerSumAdmissible (ringChar F) r d Δ)
    (u : Fin A → σ → F)
    (hH : ∀ Q ∈ Sigma2Class C, Q ≠ 0 → ∃ k : Fin A, MvPolynomial.eval (u k) Q ≠ 0)
    (a : Fin A → E) (ha : Function.Injective a)
    (U₀ V₀ T₀ : Finset E)
    (hU₀ : r * Δ * (A - 1) < U₀.card)
    (hV₀ : r.choose 2 * Δ * (A - 1) < V₀.card)
    (hT₀ : d * Δ < T₀.card) :
    IsExtHittingSetFor (PowerSumClass r d C) (affineLineLiftHittingSet u a U₀ V₀ T₀) := by
  classical
  have hinj_alg : Function.Injective (algebraMap F E) := RingHom.injective _
  have hchar_eq : ringChar E = ringChar F := ringChar_eq_of_alg F E
  intro P hP_mem hP_ne
  rcases hP_mem with ⟨m, hm_le_r, c, f, hf_mem, rfl⟩
  -- Reduce to pairwise F-linearly independent nonzero generators G₀, ..., G_{m'-1} ∈ C
  rcases exists_reduced_power_sum hd c f hf_mem with
    ⟨m', hm'_le_m, c', G, hc'_ne, hG_mem, hG_ne, hG_li, hsum_eq⟩
  rw [hsum_eq] at hP_ne ⊢
  have hm'_pos : 0 < m' := by
    refine Nat.pos_of_ne_zero fun hm0 => ?_
    subst hm0
    simp at hP_ne
  have hm'_le_r : m' ≤ r := le_trans hm'_le_m hm_le_r
  -- Deduce A ≥ 1 since G 0 ∈ C ⊆ Σ^2 C is nonzero and hit by u
  have hA_pos : 0 < A := by
    let idx0 : Fin m' := ⟨0, hm'_pos⟩
    have hG0_sig : (1 : F) • G idx0 + (0 : F) • G idx0 ∈ Sigma2Class C :=
      ⟨1, 0, G idx0, G idx0, hG_mem idx0, hG_mem idx0, rfl⟩
    rcases hH _ hG0_sig (by simpa using hG_ne idx0) with ⟨k, _⟩
    exact Fin.pos k
  -- Lagrange curve H : σ → E[X] has natDegree ≤ A - 1 and interpolates u k at a k
  let H : σ → Polynomial E := lagrangeCurve u a
  have hH_eval : ∀ (k : Fin A) (x : σ), (H x).eval (a k) = algebraMap F E (u k x) := by
    intro k x
    exact Lagrange.eval_interpolate_at_node (fun j => algebraMap F E (u j x))
      ha.injOn (Finset.mem_univ k)
  have hH_deg : ∀ x : σ, (H x).natDegree ≤ A - 1 := by
    intro x
    by_cases h0 : H x = 0
    · simp [h0]
    · have hlt : (H x).degree < ((Finset.univ : Finset (Fin A)).card : WithBot ℕ) :=
        Lagrange.degree_interpolate_lt (s := Finset.univ)
          (fun j => algebraMap F E (u j x)) ha.injOn
      rw [Polynomial.degree_eq_natDegree h0, Finset.card_univ, Fintype.card_fin] at hlt
      have hlt_nat : (H x).natDegree < A := WithBot.coe_lt_coe.mp hlt
      omega
  -- Map each G k to E[X_σ] and compose with H
  let GE : Fin m' → MvPolynomial σ E := fun k => MvPolynomial.map (algebraMap F E) (G k)
  have hGE_deg : ∀ k : Fin m', (GE k).totalDegree ≤ Δ := by
    intro k
    have hmap_le : (GE k).totalDegree ≤ (G k).totalDegree := by
      dsimp [GE, MvPolynomial.totalDegree]
      exact Finset.sup_le fun s hs =>
        Finset.le_sup (f := fun t : σ →₀ ℕ => t.sum fun _ e => e)
          (MvPolynomial.support_map_subset (algebraMap F E) (G k) hs)
    exact le_trans hmap_le (hC_deg (G k) (hG_mem k))
  let gCurve : Fin m' → Polynomial E := fun k => MvPolynomial.aeval H (GE k)
  have hgCurve_deg : ∀ k : Fin m', (gCurve k).natDegree ≤ Δ * (A - 1) := fun k =>
    le_trans (natDegree_aeval_le H (A - 1) hH_deg (GE k))
      (Nat.mul_le_mul_right (A - 1) (hGE_deg k))
  have hgCurve_node : ∀ (k : Fin m') (j : Fin A),
      (gCurve k).eval (a j) = algebraMap F E (MvPolynomial.eval (u j) (G k)) := by
    intro k j
    dsimp [gCurve, GE]
    rw [eval_aeval_poly]
    have hpt : (fun x => (H x).eval (a j)) = fun x => algebraMap F E (u j x) := by
      funext x; exact hH_eval j x
    rw [hpt, MvPolynomial.eval_map]
    have hhom : MvPolynomial.eval₂Hom (algebraMap F E) (fun x => algebraMap F E (u j x)) =
        (algebraMap F E).comp (MvPolynomial.eval (u j)) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro x; simp
    exact RingHom.congr_fun hhom (G k)
  have hgCurve_ne : ∀ k : Fin m', gCurve k ≠ 0 := by
    intro k h0
    have hGk_sig : (1 : F) • G k + (0 : F) • G k ∈ Sigma2Class C :=
      ⟨1, 0, G k, G k, hG_mem k, hG_mem k, rfl⟩
    rcases hH _ hGk_sig (by simpa using hG_ne k) with ⟨j, hj⟩
    have hj' : MvPolynomial.eval (u j) (G k) ≠ 0 := by simpa using hj
    have hev := congr_arg (Polynomial.eval (a j)) h0
    rw [hgCurve_node k j, Polynomial.eval_zero] at hev
    exact hj' (hinj_alg (hev.trans (map_zero _).symm))
  -- Stage 1a: Pick α ∈ U₀ where gCurve k (α) ≠ 0 for all k
  let PU : Polynomial E := ∏ k : Fin m', gCurve k
  have hPU_ne : PU ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hgCurve_ne k
  have hPU_deg : PU.natDegree < U₀.card := by
    have h1 : PU.natDegree ≤ m' * (Δ * (A - 1)) := by
      simpa using natDegree_finset_prod_le Finset.univ gCurve (Δ * (A - 1))
        (fun k _ => hgCurve_deg k)
    have h2 : m' * (Δ * (A - 1)) ≤ r * Δ * (A - 1) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right (A - 1) (Nat.mul_le_mul_right Δ hm'_le_r)
    exact lt_of_le_of_lt (le_trans h1 h2) hU₀
  rcases exists_eval_ne_zero_of_natDegree_lt hPU_ne hPU_deg with ⟨α, hα_mem, hPU_α⟩
  have hα_ne : ∀ k : Fin m', (gCurve k).eval α ≠ 0 := by
    intro k hk0
    apply hPU_α
    dsimp [PU]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ k) hk0
  -- Stage 1b: Pick β ∈ V₀ where all 2 × 2 evaluation determinants D_{k₁, k₂}(β) ≠ 0
  let Pairs : Finset (Fin m' × Fin m') :=
    (Finset.univ : Finset (Fin m' × Fin m')).filter fun p => p.1 < p.2
  let detPoly : Fin m' × Fin m' → Polynomial E := fun p =>
    Polynomial.C ((gCurve p.1).eval α) * gCurve p.2 -
      Polynomial.C ((gCurve p.2).eval α) * gCurve p.1
  have hdet_ne : ∀ p ∈ Pairs, detPoly p ≠ 0 := by
    intro p hp h0
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hli_pair : ∀ b₁ b₂ : F, b₁ • G p.2 + b₂ • G p.1 = 0 → b₁ = 0 ∧ b₂ = 0 :=
      hG_li (ne_of_gt hlt)
    rcases hitting_sigma2_baseChange u hH (hG_mem p.2) (hG_mem p.1) hli_pair
      (hα_ne p.1) (c₂ := - (gCurve p.2).eval α) with ⟨j, hj_ne⟩
    apply hj_ne
    have hev := congr_arg (Polynomial.eval (a j)) h0
    simp only [detPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_zero, hgCurve_node] at hev
    linear_combination hev
  have hdet_deg : ∀ p ∈ Pairs, (detPoly p).natDegree ≤ Δ * (A - 1) := by
    intro p _
    dsimp [detPoly]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (hgCurve_deg p.2)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (hgCurve_deg p.1)
  let PV : Polynomial E := ∏ p ∈ Pairs, detPoly p
  have hPV_ne : PV ≠ 0 := Finset.prod_ne_zero_iff.mpr hdet_ne
  have hPV_deg : PV.natDegree < V₀.card := by
    have h1 : PV.natDegree ≤ Pairs.card * (Δ * (A - 1)) :=
      natDegree_finset_prod_le Pairs detPoly (Δ * (A - 1)) hdet_deg
    have h2 : Pairs.card ≤ r.choose 2 :=
      le_trans (card_upperPairs_le_choose_two m') (Nat.choose_le_choose 2 hm'_le_r)
    have h3 : Pairs.card * (Δ * (A - 1)) ≤ r.choose 2 * Δ * (A - 1) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right (A - 1) (Nat.mul_le_mul_right Δ h2)
    exact lt_of_le_of_lt (le_trans h1 h3) hV₀
  rcases exists_eval_ne_zero_of_natDegree_lt hPV_ne hPV_deg with ⟨β, hβ_mem, hPV_β⟩
  have hβ_det : ∀ (k₁ k₂ : Fin m'), k₁ < k₂ → (detPoly (k₁, k₂)).eval β ≠ 0 := by
    intro k₁ k₂ hlt hd0
    apply hPV_β
    dsimp [PV]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ (k₁, k₂), hlt⟩) hd0
  -- Stage 2: Restrict to the affine line L(t) = H(α) + t (H(β) - H(α))
  let L : σ → Polynomial E := fun x =>
    Polynomial.C ((H x).eval α) + Polynomial.C ((H x).eval β - (H x).eval α) * X
  have hL_deg : ∀ x : σ, (L x).natDegree ≤ 1 := by
    intro x
    dsimp [L]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · simp
    · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      simp
  have hL_eval : ∀ (t : E) (x : σ), (L x).eval t = affineLineLiftPoint u a α β t x := by
    intro t x
    dsimp [L, affineLineLiftPoint, H]
    simp [mul_comm]
  let q : Fin m' → Polynomial E := fun k => MvPolynomial.aeval L (GE k)
  have hq_deg : ∀ k : Fin m', (q k).natDegree ≤ Δ := by
    intro k
    have h1 := natDegree_aeval_le L 1 hL_deg (GE k)
    rw [mul_one] at h1
    exact le_trans h1 (hGE_deg k)
  have hq_eval0 : ∀ k : Fin m', (q k).eval 0 = (gCurve k).eval α := by
    intro k
    dsimp [q, gCurve]
    rw [eval_aeval_poly, eval_aeval_poly]
    congr 2
    funext x
    simp [L]
  have hq_eval1 : ∀ k : Fin m', (q k).eval 1 = (gCurve k).eval β := by
    intro k
    dsimp [q, gCurve]
    rw [eval_aeval_poly, eval_aeval_poly]
    congr 2
    funext x
    simp [L]
  have hq_ne : ∀ k : Fin m', q k ≠ 0 := by
    intro k h0
    have hev := congr_arg (Polynomial.eval 0) h0
    rw [hq_eval0 k, Polynomial.eval_zero] at hev
    exact hα_ne k hev
  have hq_na : Pairwise fun k₁ k₂ => ¬ Associated (q k₁) (q k₂) := by
    have hlt_case : ∀ (k₁ k₂ : Fin m'), k₁ < k₂ → ¬ Associated (q k₁) (q k₂) := by
      intro k₁ k₂ hlt ha
      rcases ha with ⟨u_poly, hu_eq⟩
      have hu_unit : IsUnit (u_poly : Polynomial E) := u_poly.isUnit
      rw [Polynomial.isUnit_iff] at hu_unit
      rcases hu_unit with ⟨lam, _, hlam_eq⟩
      rw [← hlam_eq] at hu_eq
      have hev0 := congr_arg (Polynomial.eval 0) hu_eq
      have hev1 := congr_arg (Polynomial.eval 1) hu_eq
      simp only [Polynomial.eval_mul, Polynomial.eval_C, hq_eval0, hq_eval1] at hev0 hev1
      apply hβ_det k₁ k₂ hlt
      simp only [detPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
      rw [← hev0, ← hev1]
      ring
    intro k₁ k₂ hne ha
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_case k₁ k₂ hlt ha
    · exact hlt_case k₂ k₁ hgt ha.symm
  -- Apply sharp positive-characteristic univariate power-sum linear independence over E
  have hadm_E : PowerSumAdmissible (ringChar E) r d Δ := hchar_eq ▸ hadm
  have hlin_E : LinearIndependent E (fun k : Fin m' => (q k) ^ d) :=
    linearIndependent_univariate_powers hd hm'_le_r hadm_E q hq_ne hq_deg hq_na
  let QT : Polynomial E := ∑ k : Fin m', (algebraMap F E (c' k)) • (q k) ^ d
  have hQT_ne : QT ≠ 0 := by
    intro h0
    rw [Fintype.linearIndependent_iff] at hlin_E
    have hc0 := hlin_E (fun k => algebraMap F E (c' k)) h0 ⟨0, hm'_pos⟩
    exact hc'_ne ⟨0, hm'_pos⟩ (hinj_alg (hc0.trans (map_zero _).symm))
  have hQT_deg : QT.natDegree < T₀.card := by
    have h1 : QT.natDegree ≤ d * Δ := by
      dsimp [QT]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
      rw [← Polynomial.C_mul']
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      rw [Polynomial.natDegree_pow]
      exact Nat.mul_le_mul_left d (hq_deg k)
    exact lt_of_le_of_lt h1 hT₀
  rcases exists_eval_ne_zero_of_natDegree_lt hQT_ne hQT_deg with ⟨t₀, ht₀_mem, hQT_t₀⟩
  refine ⟨affineLineLiftPoint u a α β t₀, ?_, ?_⟩
  · simp only [affineLineLiftHittingSet, Finset.mem_image, Finset.mem_product]
    exact ⟨((α, β), t₀), ⟨⟨hα_mem, hβ_mem⟩, ht₀_mem⟩, rfl⟩
  · have haeval_eq : MvPolynomial.aeval (affineLineLiftPoint u a α β t₀)
        (∑ k : Fin m', c' k • (G k) ^ d) = QT.eval t₀ := by
      dsimp [QT]
      rw [map_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, map_pow, Polynomial.eval_smul, Polynomial.eval_pow,
        Algebra.smul_def, Algebra.smul_def]
      congr 2
      dsimp [q, GE]
      rw [eval_aeval_poly]
      have hpt : (fun x => (L x).eval t₀) = affineLineLiftPoint u a α β t₀ := by
        funext x; exact hL_eval t₀ x
      rw [hpt, MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
    rw [haeval_eq]
    exact hQT_t₀

end TruthMines.PositiveCharPowering
