module

public import TruthMines.MixedCut.Combine
public import TruthMines.ModularCorrelation.Main
public import Mathlib.Data.Nat.Choose.Sum

/-!
# A size bound for mixed covers of majority
-/

@[expose] public section

noncomputable section

namespace TruthMines.MixedCut

open Finset

/-- The fully proved input bound specialized to the three-element field. -/
theorem ternary_bound : TernaryBound := by
  intro n m d _ hm hunit hd P hP f u hf hu hz
  have h := ModularCorrelation.modular_correlation hm hunit hd P hP f u hf hu hz
  simpa only [ModularCorrelation.phaseSum, ModularCorrelation.value, value,
    ModularCorrelation.decay, ModularCorrelation.width, ZMod.card,
    show (3:ℕ)-1 = 2 by decide] using h

variable {n r b t h s w : ℕ}

/-- A single term with no false positives below a cut has exponentially
small mass on the cut. There is no assumption on values above the cut. -/
theorem boundary (ht : 1 ≤ t)
    (hs : s * 2^(2*b+2) ≤ 3^t) (hp : Regime n r ((2*t)^h) b)
    {E : Point n → Prop} [DecidablePred E] (he : Mixed n h s r E)
    (u : ℕ) (hz : ∀ x, E x → u ≤ x.card) :
    2^b * (univ.filter fun x : Point n => E x ∧ x.card = u).card ≤ 2^n := by
  obtain ⟨ω, hw⟩ := exists_fifth
  have hbound := mixed_pairs ternary_bound hw ht hs hp he u
  rw [boundary_mass hw E u hz] at hbound
  exact mass_to_card hbound

theorem middle (n : ℕ) :
    2^n ≤ (n+1)*((univ : Point n).powersetCard (n-n/2)).card := by
  rw [card_powersetCard, card_univ, Fintype.card_fin, Nat.choose_symm (by omega)]
  calc
    _ = ∑ i ∈ range (n+1), n.choose i := (Nat.sum_range_choose n).symm
    _ ≤ ∑ _i ∈ range (n+1), n.choose (n/2) := sum_le_sum fun i _ => Nat.choose_le_middle i n
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]

/-- If w terms cover majority exactly then w is at least 2^b/(n+1).
The binary systems have no size bound, even within a single term. -/
theorem mixed_majority (ht : 1 ≤ t)
    (hs : s * 2^(2*b+2) ≤ 3^t) (hp : Regime n r ((2*t)^h) b)
    {E : Fin w → Point n → Prop} (he : Covers n h s r w E) :
    2^b ≤ (n+1)*w := by
  classical
  let u := n - n/2
  let S := (univ : Point n).powersetCard u
  let V := fun i => univ.filter fun x : Point n => E i x ∧ x.card = u
  have sub : S ⊆ univ.biUnion V := by
    intro x hx
    have hx' : x.card = u := (mem_powersetCard.mp hx).2
    obtain ⟨i, hi⟩ := (he.2 x).mpr (by unfold u at hx'; omega)
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hi, hx'⟩⟩
  have bound (i : Fin w) : 2^b * (V i).card ≤ 2^n := by
    apply boundary ht hs hp (he.1 i) u
    intro x hx
    have hh := (he.2 x).mp ⟨i, hx⟩
    unfold u
    omega
  have mass : 2^b * S.card ≤ w * 2^n := by
    calc
      _ ≤ 2^b * ∑ i, (V i).card :=
        Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
      _ = ∑ i, 2^b * (V i).card := mul_sum _ _ _
      _ ≤ ∑ _i : Fin w, 2^n := sum_le_sum fun i _ => bound i
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^n)
  calc
    _ ≤ 2^b * ((n+1)*S.card) := Nat.mul_le_mul_left _ (middle n)
    _ = (n+1)*(2^b * S.card) := by ring
    _ ≤ (n+1)*(w * 2^n) := Nat.mul_le_mul_left _ mass
    _ = _ := by ring


end TruthMines.MixedCut
