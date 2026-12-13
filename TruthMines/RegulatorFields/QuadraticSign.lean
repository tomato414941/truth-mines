module

public import TruthMines.RegulatorFields.SmallFields

/-!
# The sign of a split quadratic field

With any normal envelope the two embeddings give a nontrivial sign.
If the prime splits, the sign is trivial on its decomposition group,
so its weight is the prime trace itself.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

open Core.NumberTheory.Arith Core.NumberTheory.Transcendence.PadicLogarithms
open NumberField IntermediateField Envelope
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {E : IntermediateField ℚ ℂ_[p]} [NumberField E] [Normal ℚ E]

omit [NumberField E] [Normal ℚ E] in
private lemma split_fixes (hE : normalClosure ℚ F ℂ_[p] ≤ E)
    (hp : Nat.card (PrimeAbove F p) = Module.finrank ℚ F)
    (δ : decomp E) (σ : F →+* ℂ_[p]) : move hE δ.val σ = σ := by
  have he : Function.Bijective (PPlace.ofHom p : (F →+* ℂ_[p]) → PPlace F p) := by
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,?_⟩
    · intro v
      have hv : 0 < Nat.card (NormLog.Fiber v) := by
        rw [show Nat.card (NormLog.Fiber v) = v.val.deg from v.card_fiber ℂ_[p]]
        exact v.val.deg_pos
      obtain ⟨⟨τ,hτ⟩⟩ := (Nat.card_pos_iff.mp hv).1
      exact ⟨τ,hτ⟩
    · rw [Embeddings.card,← hp,primes_card]
  exact he.injective (move_decomp hE δ σ)

theorem quadratic_sign (hE : normalClosure ℚ F ℂ_[p] ≤ E)
    (hd : Module.finrank ℚ F = 2) (hp : Nat.card (PrimeAbove F p) = 2) :
    ∃ a : signs (decomp E), a ≠ 1 ∧ primeTrace hE = Signs.weight a := by
  have hc : (Finset.univ : Finset (F →+* ℂ_[p])).card = 2 := by
    rw [Finset.card_univ,Embeddings.card,hd]
  obtain ⟨σ,τ,hne,hst⟩ := Finset.card_eq_two.mp hc
  have allv (ρ : F →+* ℂ_[p]) : ρ = σ ∨ ρ = τ := by
    have hm := Finset.mem_univ ρ
    rwa [hst,Finset.mem_insert,Finset.mem_singleton] at hm
  have pair (g : E ≃ₐ[ℚ] E) : (move hE g σ = σ ∧ move hE g τ = τ) ∨
      (move hE g σ = τ ∧ move hE g τ = σ) := by
    have hn : move hE g σ ≠ move hE g τ := (moveEquiv hE g).injective.ne hne
    rcases allv (move hE g σ) with h|h
    · exact Or.inl ⟨h,(allv _).resolve_left (fun h' => hn (h.trans h'.symm))⟩
    · exact Or.inr ⟨h,(allv _).resolve_right (fun h' => hn (h.trans h'.symm))⟩
  let f (g : E ≃ₐ[ℚ] E) : ℤˣ := if move hE g σ = σ then 1 else -1
  let χ : (E ≃ₐ[ℚ] E) →* ℤˣ :=
    { toFun := f
      map_one' := ite_eq_left rfl
      map_mul' := by
        intro g k
        rcases pair g with ⟨h,h'⟩|⟨h,h'⟩ <;> rcases pair k with ⟨r,_⟩|⟨r,_⟩ <;>
          simp [f,move_mul,r,h,h',hne.symm] }
  have hf (δ : decomp E) : χ δ.val = 1 :=
    ite_eq_left (split_fixes hE (hp.trans hd.symm) δ σ)
  let a : signs (decomp E) := ⟨χ,fun δ hδ => hf ⟨δ,hδ⟩⟩
  refine ⟨a,?_,funext fun g => ?_⟩
  · obtain ⟨g,hg⟩ := conjugate hE σ τ
    have hs : move hE g σ = τ :=
      RingHom.ext fun x => congrArg (fun z : E => (z : ℂ_[p])) (hg x)
    intro he
    have hz : f g = 1 := DFunLike.congr_fun (congrArg Subtype.val he) g
    simp [f,hs,hne.symm] at hz
  · have he (δ : decomp E) : fixedCount hE (δ.val * g) = Signs.weight a g + 1 := by
      rw [fixedCount,hst,Finset.sum_pair hne]
      change _ = ((f g : ℤ) : ℚ) + 1
      rcases pair g with ⟨h,h'⟩|⟨h,h'⟩ <;>
        simp [f,move_mul,split_fixes hE (hp.trans hd.symm),h,h',hne,hne.symm]
    apply add_right_cancel (b := (1 : ℚ))
    rw [trace_average]
    simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      inv_mul_cancel_left₀ (show (Fintype.card (decomp E) : ℚ) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]

end TruthMines.RegulatorFields
