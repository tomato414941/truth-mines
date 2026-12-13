module

public import TruthMines.RegulatorFields.Detection
public import TruthMines.RegulatorFields.Binomial

/-!
# A single cofactor over a compositum of variation fields

The relative degree is the order of its prime trace modulo the
comparison lattice. Order zero denotes a transcendental cofactor.
For finite order the minimal polynomial is a binomial.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.System

open Core.NumberTheory.Transcendence.PadicLogarithms NumberField IntermediateField Polynomial
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {A B : Type} {d : A → System p}
  {E : IntermediateField ℚ ℂ_[p]} [NumberField E] [Normal ℚ E]
  {hE : ∀ a, normalClosure ℚ (d a).F ℂ_[p] ≤ E}

lemma value_ne (s : System p) {x : s.I → 𝓞 s.F} (hx : x ∈ s.d.generators s.n) :
    s.d.value x ≠ 0 := by
  rw [s.d.value_eq s.pos hx]
  exact Data.base_ne _

lemma Presents.value_ratio {C : Parameters (cpAlg p) (lattice d hE) (space d)}
    (hC : Presents d hE C) (a : A)
    {x : (d a).I → 𝓞 (d a).F} (hx : x ∈ (d a).d.generators (d a).n) :
    (d a).d.value x / C.η (primeTrace (hE a)) ∈ (d a).ratios := by
  let s := d a
  let y := s.principal.choose
  have hy : y ∈ s.d.generators s.n := s.principal.choose_spec
  have hm : s.d.value x / s.d.value y ∈ s.ratios :=
    subset_adjoin _ _ (Set.mem_image2_of_mem (Set.mem_image_of_mem _ hx)
      (Set.mem_image_of_mem _ hy))
  have hr : s.d.value y / C.η (primeTrace (hE a)) ∈ s.ratios := by
    rw [s.d.value_eq s.pos hy,hC.determinant,s.ratios_eq]
    exact s.data.base_ratio (hE a)
  have he := s.ratios.mul_mem hm hr
  rwa [div_mul_div_cancel₀ (s.value_ne hy)] at he

variable (d hE) (a : A) (g : B → A)

/-- Order in the quotient by the **integral** comparison lattice. -/
def traceOrder : ℕ :=
  addOrderOf ((lattice (d ∘ g) (fun i => hE (g i))).mkQ (primeTrace (hE a)))

omit [NumberField E] [Normal ℚ E] in
lemma traceOrder_dvd (n : ℕ) :
    traceOrder d hE a g ∣ n ↔ n • primeTrace (hE a) ∈ lattice (d ∘ g) (fun i => hE (g i)) := by
  rw [traceOrder,addOrderOf_dvd_iff_nsmul_eq_zero,← map_nsmul,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]

omit [NumberField E] [Normal ℚ E] in
lemma traceOrder_pos :
    0 < traceOrder d hE a g ↔ primeTrace (hE a) ∈ traceSpace (d ∘ g) (fun i => hE (g i)) := by
  constructor
  · intro hn
    have hm := (traceOrder_dvd d hE a g _).mp (dvd_refl _)
    let T := traceSpace (d ∘ g) (fun i => hE (g i))
    have ht : traceOrder d hE a g • primeTrace (hE a) ∈ T := lattice_le_traceSpace _ _ hm
    rw [← Nat.cast_smul_eq_nsmul ℚ] at ht
    simpa only [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne' : (traceOrder d hE a g : ℚ) ≠ 0),
      one_smul] using T.smul_mem (traceOrder d hE a g : ℚ)⁻¹ ht
  · intro hw
    obtain ⟨n,hn,hm⟩ := Parameters.clear_weights hw
    exact Nat.pos_of_dvd_of_pos ((traceOrder_dvd d hE a g n).mpr hm) hn

variable [Finite A] {x : (d a).I → 𝓞 (d a).F} (hx : x ∈ (d a).d.generators (d a).n)

include hx in
theorem value_minpoly (hn : 0 < traceOrder d hE a g) :
    let L := ⨆ i, (d (g i)).field
    let z := (d a).d.value x
    ∃ c : L, (c : ℂ_[p]) = z ^ traceOrder d hE a g ∧
      minpoly L z = X ^ traceOrder d hE a g - Polynomial.C c := by
  obtain ⟨C,hC⟩ := presentation d hE
  have hw := (traceOrder_pos d hE a g).mp hn
  have hu := unit_support (d ∘ g) (fun i => hE (g i)) (hE a) hw
  dsimp only
  rw [hC.compositum g]
  refine C.binomial_minpoly (lattice_mono g) (space_mono g)
    (Submodule.subset_span (Set.mem_range_self a)) ((d a).value_ne hx) ?_ rfl hn
  have hr : (d a).ratios ≤ C.field (lattice (d ∘ g) (fun i => hE (g i))) (space (d ∘ g)) :=
    (hC.ratios a _).mpr fun _ hz => C.chi_mem (hu hz)
  exact hr (hC.value_ratio a hx)

include hx in
theorem value_degree :
    let L := ⨆ i, (d (g i)).field
    (minpoly L ((d a).d.value x)).natDegree = traceOrder d hE a g := by
  dsimp only
  by_cases hn : 0 < traceOrder d hE a g
  · obtain ⟨_,_,he⟩ := value_minpoly d hE a g hx hn
    rw [he,natDegree_X_pow_sub_C]
  · have h : ¬ IsAlgebraic (⨆ i, (d (g i)).field : IntermediateField (cpAlg p) ℂ_[p])
        ((d a).d.value x) := by
      intro hi
      have ha := (value_algebraic_iff d a g hx).mp hi
      have hs := (compositum_algebraic d hE (fun _ : Unit => a) g).mp
        (by simpa only [iSup_const] using ha)
      exact hn ((traceOrder_pos d hE a g).mpr (hs (Submodule.subset_span (Set.mem_range_self ()))))
    rw [minpoly.eq_zero (fun hi => h hi.isAlgebraic), natDegree_zero, Nat.eq_zero_of_not_pos hn]

end TruthMines.RegulatorFields.System
