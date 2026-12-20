import TruthMines.ErdosGyarfasPowerTwoCycles.BipartiteShoreTarget
import TruthMines.ErdosGyarfasPowerTwoCycles.ColourDeletionAccounting

/-!
# Three-colour deletion and degree accounting for bipartite compression
-/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open SimpleGraph
open scoped BigOperators

universe u

/-- The reverse incidence set of a row system. -/
def reverseIncidence {X Y : Type*} [Fintype X] [DecidableEq Y]
    (P : X → Finset Y) (y : Y) : Finset X :=
  Finset.univ.filter fun x => y ∈ P x

/-- Delete a colour and compress the centres that still see two branches.
The best deletion has the stated degree deficit, and has an edge as long as
one original centre had all three colours. -/
theorem exists_three_colour_compressed_shore {V : Type u} [DecidableEq V]
    {H : SimpleGraph V} (hH : ¬ HasPowerOfTwoCycle H)
    {X Y : Finset V} (hout : ∀ x ∈ X, x ∉ Y)
    (P : ↥X → Finset ↥Y) (hadj : ∀ x y, y ∈ P x → H.Adj y.1 x.1)
    (hshape : ∀ x, (P x).card = 2 ∨ (P x).card = 3)
    (hCubic : ∃ x, (P x).card = 3)
    (hval : ∀ y, (reverseIncidence P y).card = 2 ∨ (reverseIncidence P y).card = 3)
    (c : ↥Y → Fin 3)
    (hThree : ∀ x, (P x).card = 3 → ∀ i, ∃! y, y ∈ P x ∧ c y = i)
    (hTwo : ∀ x, (P x).card = 2 → Set.InjOn c ↑(P x))
    (k : ℕ) (hk : 2 * (((Finset.univ : Finset ↥X).filter fun x => (P x).card = 2).card +
      ((Finset.univ : Finset ↥Y).filter fun y => (reverseIncidence P y).card = 2).card) < 3 * (k + 1)) :
    ∃ (W : Type u) (_ : Fintype W) (J : SimpleGraph W) (_ : DecidableRel J.Adj)
      (d : W → Bool),
      Fintype.card W ≤ Y.card ∧ ¬ HasPowerOfTwoCycle J ∧
      (∀ a b, J.Adj a b → d a ≠ d b) ∧ (∀ v, J.degree v ≤ 3) ∧
      subcubicDeficit J ≤ k ∧ (∃ a b, J.Adj a b) ∧
      ((Finset.univ.filter fun x => (P x).card = 3).card ≤ J.edgeFinset.card) ∧
      ((∀ x, (P x).card = 3) → ∀ v, 2 ≤ J.degree v) := by
  classical
  let D : Finset ↥X := Finset.univ.filter fun x => (P x).card = 2
  let B : Finset ↥Y := Finset.univ.filter fun y => (reverseIncidence P y).card = 2
  have hD (a : ↥D) : (P a.1).card = 2 := (Finset.mem_filter.mp a.2).2
  have hImage (a : ↥D) : ((P a.1).image c).card = 2 := by
    rw [Finset.card_image_of_injOn (hTwo a.1 (hD a)), hD]
  have hnum : 2 * (B.card + Fintype.card ↥D) < 3 * (k + 1) := by
    rw [Fintype.card_coe, Nat.add_comm]
    exact hk
  obtain ⟨i, hi⟩ := exists_three_color_deletion_with_loss_le c B
    (fun a : ↥D => P a.1) hImage k hnum
  let E : Finset ↥Y := Finset.univ.filter fun y => c y ≠ i
  let R (x : ↥X) := (P x).filter fun y => c y ≠ i
  let usable (x : ↥X) : Prop := (R x).card = 2
  let Q (x : ↥X) : Finset ↥Y := if usable x then R x else ∅
  have hRows (x : ↥X) : (Q x).card = 0 ∨ (Q x).card = 2 := by
    by_cases hx : usable x
    · right
      simpa only [Q, ite_eq_left hx] using hx
    · left
      simp [Q, hx]
  have hQR (x : ↥X) : Q x ⊆ R x := by
    by_cases hx : usable x <;> simp [Q, hx]
  have hQP (x : ↥X) : Q x ⊆ P x := (hQR x).trans (Finset.filter_subset _ _)
  obtain ⟨K, iK, hKNo, hKd, hPath⟩ :=
    exists_graph_of_optional_pairing_centres H hout Q hRows (fun x y hy => hadj x y (hQP x hy)) hH
  let _ : DecidableRel K.Adj := iK
  let J := K.induce (E : Set ↥Y)
  have hOnE : K.support ⊆ (E : Set ↥Y) := by
    intro a ha
    obtain ⟨b, hb⟩ := (K.mem_support).mp ha
    obtain ⟨x, hx, _⟩ := hPath a b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hQR x hx)).2⟩
  have hE (v : ↥(E : Set ↥Y)) : c v.1 ≠ i := (Finset.mem_filter.mp v.2).2
  have hFull (v : ↥(E : Set ↥Y)) : J.degree v = K.degree v.1 :=
    degree_induce_eq_full_neighbors K v (fun w hw => hOnE (K.mem_support.mpr ⟨v.1, hw.symm⟩))
  have hDeg (v : ↥(E : Set ↥Y)) : J.degree v = ((reverseIncidence P v.1).filter usable).card := by
    rw [hFull, hKd]
    apply congrArg Finset.card
    ext x
    by_cases hx : usable x <;> simp [Q, R, hx, hE v, reverseIncidence]
  have hInject (x : ↥X) : Set.InjOn c ↑(P x) := by
    rcases hshape x with hh | hh
    · exact hTwo x hh
    · intro a ha b hb hab
      obtain ⟨z, _, hz⟩ := hThree x hh (c a)
      exact (hz a ⟨ha, rfl⟩).trans (hz b ⟨hb, hab.symm⟩).symm
  have hcolFinite : ∀ a b i : Fin 3, a ≠ i → b ≠ i → a ≠ b →
      decide (a = i + 1) ≠ decide (b = i + 1) := by decide
  let d (v : ↥(E : Set ↥Y)) : Bool := decide (c v.1 = i + 1)
  have hBip (v w : ↥(E : Set ↥Y)) (hvw : J.Adj v w) : d v ≠ d w := by
    obtain ⟨x, hx, hy⟩ := hPath v.1 w.1 hvw
    have hne : c v.1 ≠ c w.1 := fun he =>
      K.ne_of_adj hvw (hInject x (hQP x hx) (hQP x hy) he)
    exact hcolFinite (c v.1) (c w.1) i (hE v) (hE w) hne
  have hSize : Fintype.card ↥(E : Set ↥Y) ≤ Y.card := by
    rw [← Set.toFinset_card, Finset.toFinset_coe, ← Fintype.card_coe Y]
    exact Finset.card_le_univ _
  have hDef : subcubicDeficit J = threeColorDeletionLoss c B (fun a : ↥D => P a.1) i := by
    have hSum : subcubicDeficit J = ∑ y ∈ E, (3 - ((reverseIncidence P y).filter usable).card) := by
      unfold subcubicDeficit
      simp only [hDeg]
      exact Finset.sum_attach E (fun y => 3 - ((reverseIncidence P y).filter usable).card)
    rw [hSum, sum_compression_deficit_eq (reverseIncidence P) E usable (fun y _ => hval y)]
    have hBcard : (E.filter fun y => (reverseIncidence P y).card = 2).card =
        (B.filter fun y => c y ≠ i).card := by
      apply congrArg Finset.card
      ext y
      simp [E, B, and_comm]
    rw [hBcard, threeColorDeletionLoss]
    congr 1
    have hCost (x : ↥X) : (if usable x then 0 else (E.filter fun y => x ∈ reverseIncidence P y).card) =
        if x ∈ D then (if i ∈ (P x).image c then 1 else 0) else 0 := by
      have he : (E.filter fun y => x ∈ reverseIncidence P y) = R x := by
        ext y
        simp [E, R, reverseIncidence, and_comm]
      rw [he]
      rcases hshape x with h2 | h3
      · have hr := retained_count_of_two_colours (P x) c h2 (hTwo x h2) i
        change (R x).card = _ at hr
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, h2]
        by_cases hp : i ∈ (P x).image c <;> simp [usable, hp] at hr ⊢ <;> simp [hr]
      · have hr := retained_count_of_three_colours (P x) c h3 (hThree x h3) i
        have hu : usable x := hr
        simp [hu, D, h3]
    calc
      _ = ∑ x : ↥X, if x ∈ D then (if i ∈ (P x).image c then 1 else 0) else 0 :=
        Finset.sum_congr rfl fun x _ => hCost x
      _ = ∑ x ∈ D, if i ∈ (P x).image c then 1 else 0 := by
        rw [← Finset.sum_filter, Finset.filter_univ_mem]
      _ = _ := (Finset.sum_attach D _).symm
  have hUpper (v : ↥(E : Set ↥Y)) : J.degree v ≤ 3 := by
    rw [hDeg]
    have h := hval v.1
    have hl := Finset.card_filter_le (reverseIncidence P v.1) usable
    omega
  have hEdge : ∃ a b, J.Adj a b := by
    obtain ⟨x, hx⟩ := hCubic
    have hr : usable x := retained_count_of_three_colours (P x) c hx (hThree x hx) i
    obtain ⟨y, hy⟩ : (R x).Nonempty := Finset.card_pos.mp (by change (R x).card = 2 at hr; omega)
    let y' : ↥(E : Set ↥Y) := ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩⟩
    have hPos : 0 < J.degree y' := by
      rw [hDeg]
      exact Finset.card_pos.mpr ⟨x, by simp [reverseIncidence, hr, y', (Finset.mem_filter.mp hy).1]⟩
    obtain ⟨z, hz⟩ := (J.degree_pos_iff_exists_adj y').mp hPos
    exact ⟨y', z, hz⟩
  have hCount : ((Finset.univ.filter fun x => (P x).card = 3).card) ≤ J.edgeFinset.card := by
    have hSumRet : (∑ y, J.degree y) = ∑ y, K.degree y := by
      simp only [hFull]
      calc
        _ = ∑ y ∈ E, K.degree y := Finset.sum_attach E (fun y => K.degree y)
        _ = _ := Finset.sum_subset (Finset.subset_univ E) (by
          intro y _ hy
          by_contra hpos
          exact hy (hOnE ((K.degree_pos_iff_mem_support y).mp (Nat.pos_of_ne_zero hpos))))
    have hSumRows : (∑ y, K.degree y) = ∑ x : ↥X, (Q x).card := by
      simp only [hKd, Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.card_filter, Finset.filter_univ_mem]
    have hCubicLower : 2 * ((Finset.univ.filter fun x => (P x).card = 3).card) ≤
        ∑ x : ↥X, (Q x).card := by
      rw [Finset.card_filter, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : (P x).card = 3
      · have hr : usable x := retained_count_of_three_colours (P x) c hx (hThree x hx) i
        simpa [Q, hx, hr] using hr.ge
      · simp [hx]
    rw [← hSumRows, ← hSumRet, J.sum_degrees_eq_twice_card_edges] at hCubicLower
    omega
  refine ⟨↥(E : Set ↥Y), inferInstance, J, inferInstance, d,
    hSize, no_powerOfTwoCycle_induce hKNo, hBip, hUpper, hDef.trans_le hi, hEdge, hCount, ?_⟩
  intro hAll v
  have hUse (x : ↥X) : usable x :=
    retained_count_of_three_colours (P x) c (hAll x) (hThree x (hAll x)) i
  rw [hDeg, Finset.filter_true_of_mem (fun x _ => hUse x)]
  rcases hval v.1 with h | h <;> omega

end TruthMines.ErdosGyarfasPowerTwoCycles
