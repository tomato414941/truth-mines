import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TruthMines.ErdosGyarfasPowerTwoCycles.BinaryDefectDimension
import TruthMines.ErdosGyarfasPowerTwoCycles.PairingCompression

/-! Move the bound on binary degree defects from a vector space to length-two
compressions in a minimum counterexample. -/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

/-- A nonzero incidence selection in pairs on a small branch set has at
least two distinct vertices of positive degree below three. Isolated
branches do not count as defects. -/
theorem paired_incidence_has_two_defects {n : ℕ} {Gmin : SimpleGraph (Fin n)}
    [DecidableRel Gmin.Adj] (hG : IsMinimalErdosGyarfasCounterexample Gmin)
    {V : Type*} [DecidableEq V] {H : SimpleGraph V} (hno : ¬ HasPowerOfTwoCycle H)
    {S T : Finset V} (hout : ∀ v ∈ T, v ∉ S) (hsize : 2 * S.card < n)
    (P : ↥T → Finset ↥S) (hP : ∀ y, (P y).card = 0 ∨ (P y).card = 2)
    (hAdj : ∀ y x, x ∈ P y → H.Adj x.1 y.1) (hne : ∃ y x, x ∈ P y) :
    let w (x : ↥S) := (Finset.univ.filter fun y : ↥T => x ∈ P y).card
    ∃ a b : ↥S, a ≠ b ∧ (w a = 1 ∨ w a = 2) ∧ (w b = 1 ∨ w b = 2) := by
  classical
  obtain ⟨K, ik, hk, hd, _⟩ := exists_graph_of_optional_pairing_centres H hout P hP hAdj hno
  let _ : DecidableRel K.Adj := ik
  change ∃ a b, a ≠ b ∧ _ ∧ _
  simp only [← hd]
  let Q := K.induce K.support
  have hqd (v : ↥K.support) : Q.degree v = K.degree v.1 := K.degree_induce_support v
  have hle : Fintype.card ↥K.support ≤ S.card := by
    rw [← Fintype.card_coe S]
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  by_contra! h
  obtain ⟨x, hx, h_other⟩ : ∃ x : ↥K.support,
      0 < Q.degree x ∧ ∀ z : ↥K.support, z ≠ x → 3 ≤ Q.degree z := by
    by_cases hb : ∃ a : ↥S, 0 < K.degree a ∧ K.degree a < 3
    · obtain ⟨a, ha, ha'⟩ := hb
      refine ⟨⟨a, (K.degree_pos_iff_mem_support a).mp ha⟩, by rwa [hqd], ?_⟩
      intro z hz
      rw [hqd]
      by_contra! hlt
      have hz' := (K.degree_pos_iff_mem_support z.1).mpr z.2
      have hne' : a ≠ z.1 := fun e => hz (Subtype.ext e.symm)
      rcases h a z.1 hne' (by omega) with ⟨hh₁, hh₂⟩
      omega
    · obtain ⟨y, a, ha⟩ := hne
      have hpos : 0 < K.degree a := by
        rw [hd]
        exact Finset.card_pos.mpr ⟨y, by simp [ha]⟩
      refine ⟨⟨a, (K.degree_pos_iff_mem_support a).mp hpos⟩, by rwa [hqd], ?_⟩
      intro z _
      rw [hqd]
      by_contra! hlt
      exact hb ⟨z.1, (K.degree_pos_iff_mem_support z.1).mpr z.2, hlt⟩
  exact minimal_counterexample_no_small_one_defect_positive hG (K := Q)
    (by omega) x hx h_other (no_powerOfTwoCycle_induce hk)

/-- Rank plus kernel accounting over the binary field. The linear equations
have one coordinate for each element of `C`; all nonzero solutions must
exhibit at least two defective blocks. -/
theorem binary_domain_card_le_equations_add_twice_blocks
    {E C B : Type*} [Fintype E] [Fintype C] [Fintype B] [Nonempty B]
    {I : B → Type*} [∀ b, Fintype (I b)]
    (M : (E → ZMod 2) →ₗ[ZMod 2] (C → ZMod 2))
    (L : ∀ b, I b → (E → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (h : ∀ v ∈ M.ker, v ≠ 0 → ∃ a b, a ≠ b ∧
      ((Finset.univ.filter fun i => L a i v = 1).card = 1 ∨
        (Finset.univ.filter fun i => L a i v = 1).card = 2) ∧
      ((Finset.univ.filter fun i => L b i v = 1).card = 1 ∨
        (Finset.univ.filter fun i => L b i v = 1).card = 2)) :
    Fintype.card E ≤ Fintype.card C + 2 * (Fintype.card B - 1) := by
  classical
  let e := (Module.finBasis (ZMod 2) M.ker).equivFun.symm
  let L' b i := (L b i).comp (M.ker.subtype.comp e.toLinearMap)
  have hk := binary_dimension_le_of_two_deficient_blocks L' (by
    intro v hne
    have hv : ((e v : M.ker) : E → ZMod 2) ≠ 0 := by
      intro he
      apply hne
      apply e.injective
      apply Subtype.ext
      simpa using he
    have he (b : B) : binaryBlockWeight (L' b) v =
        (Finset.univ.filter fun i => L b i (e v).1 = 1).card := by
      rw [binaryBlockWeight]
      apply congrArg Finset.card
      exact Finset.filter_congr fun _ _ => Iff.rfl
    obtain ⟨a, b, hab, ha, hb⟩ := h (e v).1 (e v).2 hv
    exact ⟨a, b, hab, by simpa only [he] using ha, by simpa only [he] using hb⟩)
  have hr := Submodule.finrank_le M.range
  have hs := M.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hr hs
  omega

end TruthMines.ErdosGyarfasPowerTwoCycles
