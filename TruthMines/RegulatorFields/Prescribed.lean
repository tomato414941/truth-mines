module

public import TruthMines.RegulatorFields.QuadraticSign
public import TruthMines.RegulatorFields.ManySigns
public import TruthMines.RegulatorFields.RelativeDegree

/-!
# Every positive degree from one fixed quadratic field

Fix a rational prime and a quadratic field in which it splits.
There is, for each positive n, a finite family of split quadratic and
biquadratic fields such that every single cofactor z of the original
field has minimal polynomial X^n - z^n over their cofactor compositum.
The family works simultaneously for every choice of deleted primes,
principalizing exponents and generators in the source field.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

open Core.NumberTheory.Transcendence.PadicLogarithms NumberField IntermediateField
open Envelope Polynomial
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {E : IntermediateField ℚ ℂ_[p]} [NumberField E] [Normal ℚ E]

private lemma family (hF : normalClosure ℚ F ℂ_[p] ≤ E)
    (hd : Module.finrank ℚ F = 2) (hp : Nat.card (PrimeAbove F p) = 2) {n : ℕ}
    (hc : 2 ^ (n + 2) < Nat.card (signs (decomp E))) :
    ∃ (A : Type) (t : A → System p) (h : ∀ i, normalClosure ℚ (t i).F ℂ_[p] ≤ E),
      Finite A ∧ (∀ i, (t i).small) ∧
        ∀ m : ℕ, m • primeTrace hF ∈ System.lattice t h ↔ n ∣ m := by
  let : Fintype (signs (decomp E)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hc
  obtain ⟨u,hu,he⟩ := quadratic_sign hF hd hp
  obtain ⟨S,hS,hs,h⟩ := Signs.prescribed hu hc
  have : IsGalois ℚ E := .mk
  choose t ht hq using fun w : S => realize_elementary (hs w.property)
  refine ⟨S,t,ht,hS,fun w => (hq w).1,fun m => ?_⟩
  have hm : Set.range (fun w : S => primeTrace (ht w)) = S := by
    rw [show (fun w : S => primeTrace (ht w)) = Subtype.val from funext (fun w => (hq w).2)]
    exact Subtype.range_coe
  rw [System.lattice,hm,he]
  exact h m

theorem prescribed_degree (hd : Module.finrank ℚ F = 2) (hp : Nat.card (PrimeAbove F p) = 2)
    {n : ℕ} (hn : 0 < n) :
    ∃ (A : Type) (t : A → System p), Finite A ∧ (∀ i, (t i).small) ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (d : Deletion F p I) {m : I → ℕ},
        (∀ j, 0 < m j) → ∀ x ∈ d.generators m,
          let L := ⨆ i, (t i).field
          ∃ c : L, (c : ℂ_[p]) = d.value x ^ n ∧
            minpoly L (d.value x) = (X : Polynomial L) ^ n - Polynomial.C c := by
  obtain ⟨E,hE,hN,hF,hc⟩ := many F p (2 ^ (n + 2))
  obtain ⟨A,t,ht,hA,hs,hh⟩ := family hF hd hp hc
  refine ⟨A,t,hA,hs,?_⟩
  intro I _ _ d m hm x hx
  let a : Option A → System p
    | none => d.system hm ⟨x,hx⟩
    | some i => t i
  have ha : ∀ i, normalClosure ℚ (a i).F ℂ_[p] ≤ E := by
    rintro (_|i)
    · exact hF
    · exact ht i
  have hdvd (k : ℕ) : System.traceOrder a ha none some ∣ k ↔ n ∣ k :=
    (System.traceOrder_dvd a ha none some k).trans (hh k)
  have he : System.traceOrder a ha none some = n :=
    Nat.dvd_antisymm ((hdvd _).mpr (dvd_refl _)) ((hdvd _).mp (dvd_refl _))
  have h := System.value_minpoly a ha none some (x := x) hx (he.symm ▸ hn)
  dsimp only at h
  rw [he] at h
  exact h

theorem split_quadratic (p : ℕ) [Fact p.Prime] :
    ∃ s : System p, Module.finrank ℚ s.F = 2 ∧ Nat.card (PrimeAbove s.F p) = 2 := by
  obtain ⟨E,hE,hN,_,hc⟩ := many ℚ p 1
  let : Fintype (signs (decomp E)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hc
  have : Nontrivial (signs (decomp E)) := Fintype.one_lt_card_iff_nontrivial.mp hc
  obtain ⟨a,ha⟩ := exists_ne (1 : signs (decomp E)) (α := signs (decomp E))
  have : IsGalois ℚ E := .mk
  obtain ⟨s,h,hs,he⟩ := realize_elementary (E := E)
    (w := Signs.weight a) (Or.inl ⟨a,ha,rfl⟩)
  have hi := congrFun he 1
  rw [trace_identity,Signs.weight_one] at hi
  have hd : Nat.card (PrimeAbove s.F p) = 2 := by
    rw [primes_card]
    exact_mod_cast (show (Fintype.card (Core.NumberTheory.Arith.PPlace s.F p) : ℚ) = 2 by
      exact (sub_eq_iff_eq_add.mp hi).trans (by norm_num))
  exact ⟨s,hs.2.2.2.symm.trans hd,hd⟩

end TruthMines.RegulatorFields
