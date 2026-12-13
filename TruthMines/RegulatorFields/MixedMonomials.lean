module

public import TruthMines.RegulatorFields.Cosets

/-!
# Mixed monomials over a parameter field

Choose representatives of different cosets of the weight lattice and
vectors independent modulo the additive space. Their respective characters
and polynomial monomials have linearly independent pairwise products.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.Parameters

open IntermediateField Core.NumberTheory.Transcendence.FieldDerivation
open scoped Classical

variable {k K V ι ι' : Type} [Field k] [Field K] [CharZero K] [Algebra k K]
  [AddCommGroup V] [Module ℚ V] {Λ : Submodule ℤ V} {W : Submodule ℚ K}
  (C : Parameters k Λ W) {L : Submodule ℤ V} {U : Submodule ℚ K}

theorem independent_modulo (hL : L ≤ Λ) (hU : U ≤ W) {x : ι' → K}
    (hx : ∀ i, x i ∈ W) (hi : LinearIndependent ℚ (U.mkQ ∘ x)) :
    AlgebraicIndependent (C.field L U) (C.χ ∘ x) := by
  refine algebraicIndependent_iff_deriv.mpr fun y => ?_
  obtain ⟨h,hh⟩ := extend_assignment hi y
  obtain ⟨D,h₁,h₂⟩ := C.vary 0 (h.comp U.mkQ)
  have he : ∀ z ∈ C.η '' (L : Set V) ∪ C.χ '' (U : Set K), D z = 0 := by
    rintro _ (⟨v,hv,rfl⟩ | ⟨z,hz,rfl⟩)
    · rw [h₁ _ (hL hv), LinearMap.zero_apply, mul_zero]
    · rw [h₂ _ (hU hz), LinearMap.comp_apply, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero U).mpr hz, map_zero]
  obtain ⟨d,hd⟩ := deriv_over_adjoin D he
  exact ⟨d, fun i => (hd _).trans ((h₂ _ (hx i)).trans (hh i))⟩

omit [CharZero K] in
private lemma product_independent {A H : IntermediateField k K} (h : A ≤ H)
    {x : ι → K} {y : ι' → K} (hx : LinearIndependent H x) (hy : LinearIndependent A y)
    (hyH : ∀ j, y j ∈ H) :
    LinearIndependent A (fun ij : ι × ι' => x ij.1 * y ij.2) := by
  refine linearIndependent_iff'.mpr fun s c hc ⟨i,j⟩ hij => ?_
  obtain ⟨f,hf⟩ := extend_assignment hx fun l => if l = i then (1 : K) else 0
  obtain ⟨g,hg⟩ := extend_assignment hy fun m => if m = j then (1 : A) else 0
  have fm (a : A) (z : K) : f (a • z) = a • f z := map_smul f (⟨a,h a.property⟩ : H) z
  have fe (l : ι) (m : ι') :
      g (f (c (l,m) • (x l * y m))) = if (l,m) = (i,j) then c (l,m) else 0 := by
    have e : f (x l * y m) = y m * f (x l) := by
      rw [mul_comm]
      exact map_smul f (⟨y m,hyH m⟩ : H) _
    rw [fm, e, hf]
    by_cases hl : l = i
    · subst l
      simp [hg]
    · simp [hl]
  have hs := congrArg (fun z => g (f z)) hc
  simp only [map_sum, map_zero] at hs
  rw [Finset.sum_eq_single_of_mem (i,j) hij (fun ⟨l,m⟩ _ hn =>
    (fe l m).trans (ite_eq_right hn)), fe, ite_eq_left rfl] at hs
  exact hs

def powers (x : ι' → K) (m : ι' →₀ ℕ) : K := m.prod fun j n => C.χ (x j) ^ n

lemma powers_add (x : ι' → K) (a b : ι' →₀ ℕ) :
    C.powers x (a+b) = C.powers x a * C.powers x b :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)

lemma powers_zero (x : ι' → K) : C.powers x 0 = 1 := Finsupp.prod_zero_index

lemma powers_single (x : ι' → K) (j : ι') : C.powers x (Finsupp.single j 1) = C.χ (x j) := by
  rw [powers, Finsupp.prod_single_index (h := fun j n => C.χ (x j) ^ n) (pow_zero _), pow_one]

def mixed (r : ι → V) (x : ι' → K) (i : ι × (ι' →₀ ℕ)) : K :=
  C.η (r i.1) * C.powers x i.2

theorem mixed_independent (hL : L ≤ Λ) (hU : U ≤ W)
    {r : ι → V} (hr : ∀ i, r i ∈ Λ) (hs : ∀ i j, r i - r j ∈ L → i = j)
    {x : ι' → K} (hx : ∀ i, x i ∈ W) (hi : LinearIndependent ℚ (U.mkQ ∘ x)) :
    LinearIndependent (C.field L U) (C.mixed r x) := by
  refine product_independent (C.mono le_rfl hU) (C.cosets hL le_rfl hr hs)
    (y := C.powers x) ?_ ?_
  · let A := C.field L U
    have e : C.powers x = (MvPolynomial.aeval (R := A) (C.χ ∘ x)).toLinearMap ∘
        (MvPolynomial.basisMonomials ι' A) := by
      funext a
      simp [powers, MvPolynomial.coe_basisMonomials, MvPolynomial.aeval_monomial]
    rw [e]
    exact (MvPolynomial.basisMonomials ι' A).linearIndependent.map' _
      (LinearMap.ker_eq_bot.mpr (C.independent_modulo hL hU hx hi))
  · intro j
    exact (C.field L W).prod_mem fun l _ => pow_mem (C.chi_mem (hx l)) _

end TruthMines.RegulatorFields.Parameters
