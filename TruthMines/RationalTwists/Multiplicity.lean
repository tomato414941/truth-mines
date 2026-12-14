import TruthMines.RationalTwists.Results
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

/-!
# From a joint polynomial relation to a uniform fibre bound

If a nonzero polynomial vanishes on the k-fold Cartesian power of
the cover values in each fibre, Schwartz–Zippel bounds the number
of such values by the total degree. This works for arbitrary k,
with no dependence on the height of the label.
-/

open Filter Polynomial Real Finset PolynomialPowerFree
open scoped Classical Topology

noncomputable section

namespace RationalTwists



variable {ι : Type} [Fintype ι]

private lemma cartesian {P : MvPolynomial ι ℚ} (hP : P ≠ 0) (s : Finset ℚ)
    (h : ∀ x : ι → ℚ, (∀ i, x i ∈ s) → MvPolynomial.aeval x P = 0) :
    #s ≤ P.totalDegree := by
  let e := Fintype.equivFin ι
  let Q := MvPolynomial.rename e P
  have hQ : Q ≠ 0 := (MvPolynomial.rename_injective _ e.injective).ne hP |>.trans_eq (map_zero _)
  let t := Fintype.piFinset (fun _ : Fin (Fintype.card ι) => s)
  have he : t.filter (fun f => MvPolynomial.eval f Q = 0) = t := by
    apply filter_true_of_mem
    intro f hf
    have hu := Fintype.mem_piFinset.mp hf
    have hz := h (f ∘ e) (fun i => hu (e i))
    rw [MvPolynomial.aeval_eq_eval] at hz
    rw [show Q = _ from rfl,MvPolynomial.eval_rename]
    exact hz
  rcases Nat.eq_zero_or_pos #s with h₀|hs
  · rw [h₀]; exact Nat.zero_le _
  have hz := MvPolynomial.schwartz_zippel_totalDegree hQ s
  rw [he,show #t = #s ^ Fintype.card ι from Fintype.card_piFinset_const s _,
    Nat.cast_pow,div_self (by positivity),le_div_iff₀ (by positivity),one_mul] at hz
  exact (show #s ≤ Q.totalDegree by exact_mod_cast hz).trans (MvPolynomial.totalDegree_rename_le _ _)

theorem uniform_fibres {F : ℤ[X]} (f : Pullback F) {α : Type} (R : α → Point → Prop)
    (hprim : ∀ d p, R d p → prim p)
    {P : MvPolynomial ι ℚ} (hP : P ≠ 0) {L : ℝ}
    (h : ∀ d (u : ι → Point), (∀ i, regular f (u i) ∧ L < ht (u i) ∧ R d (u i)) →
      MvPolynomial.aeval (coverValue f ∘ u) P = 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ d, Bound (R d) M := by
  obtain ⟨K,hK,hk⟩ := exceptions f
  have hl : Bound (fun p => ht p ≤ L) #(square L) :=
    Bound.of_subset (fun p hp => mem_square.mpr hp) le_rfl
  let A := (P.totalDegree : ℝ) * f.P.natDegree
  refine ⟨A+(#(square L)+K),by unfold A; positivity,?_⟩
  intro d
  have hr : Bound (fun p => regular f p ∧ L < ht p ∧ R d p) A := by
    intro s hs
    let V := s.image (coverValue f)
    have hv : #V ≤ P.totalDegree := by
      apply cartesian hP
      intro x hx
      choose u hu he using (fun i => mem_image.mp (hx i))
      rw [show x = coverValue f ∘ u from (funext he).symm]
      exact h d u (fun i => hs _ (hu i))
    have hc (z : ℚ) (_ : z ∈ V) :
        Bound (fun p => prim p ∧ coverValue f p = z) f.P.natDegree :=
      fun t ht => Nat.cast_le.mpr (cover_fibres f z t ht)
    apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hv)
      (Nat.cast_nonneg f.P.natDegree))
    exact Bound.uniform hc s fun p hp => ⟨_,mem_image_of_mem _ hp,(hs p hp).1.1,rfl⟩
  apply (hr.or (hl.or hk)).mono
  intro p hp
  rcases le_or_gt (ht p) L with h₀|h₀
  · exact Or.inr (Or.inl h₀)
  have ht := hprim d p hp
  by_cases hm : marked f p = 0
  · exact Or.inr (Or.inr ⟨ht,hm⟩)
  exact Or.inl ⟨⟨ht,hm⟩,h₀,hp⟩

end RationalTwists
