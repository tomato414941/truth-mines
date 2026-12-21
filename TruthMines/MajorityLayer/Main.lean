module

public import TruthMines.MajorityLayer.Layer
public import TruthMines.MajorityLayer.Six

/-!
# Exponential lower bound for mixed modular majority

The planar tensor inequalities in Prices.lean are an explicit hypothesis.
The outer AND case uses the first strict-majority layer after complementing
the inputs. This handles the tie layer for even input lengths.
-/

@[expose] public section

namespace TruthMines.MajorityLayer

open TruthMines.TorusPolynomialBounds
  (canonPoint hammingWeight_canonPoint hammingWeight onesFinset)

variable {n s w : ℕ}

private lemma layer_positive (hw : w ≤ n) : 0 < (layer n w).card := by
  let i : Fin (n+1) := ⟨w,by omega⟩
  let x : Bits n := fun j => if canonPoint n i j then 1 else 0
  have h : weight x = hammingWeight (canonPoint n i) := by
    simp [weight,hammingWeight,onesFinset,x]
  exact Finset.card_pos.mpr ⟨x,(layer_mem x).mpr (h.trans (hammingWeight_canonPoint n i))⟩

private lemma cover_hits (f : Fin s → Bits n → ZMod 3)
    (hc : ∀ x, weight x = w → ∃ i, f i x ≠ 0) :
    (layer n w).card ≤ ∑ i, hits w (f i) := by
  classical
  simp only [hits,Finset.card_filter]
  rw [Finset.sum_comm]
  have hl (x) (hx : x ∈ layer n w) : 1 ≤ ∑ i, if f i x ≠ 0 then (1 : ℕ) else 0 := by
    obtain ⟨i,hi⟩ := hc x ((layer_mem x).mp hx)
    have h := Finset.single_le_sum (f := fun i => if f i x ≠ 0 then (1 : ℕ) else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simpa only [ite_eq_left hi] using h
  have hh := Finset.sum_le_sum hl
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hh
  refine hh.trans_eq (Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun i _ => ?_)))
  by_cases hi : f i x = 0 <;> simp [hi]

private lemma cover_bound (prices : HasPlanarPrices (ZMod 3))
    (hw : n ≤ 3*w) (hw' : 3*w ≤ 2*n)
    (f : Fin s → Bits n → ZMod 3) (hf : ∀ i, PhaseSum (modularCost s) (f i))
    (hc : ∀ x, (∃ i, f i x ≠ 0) ↔ w ≤ weight x) :
    2 ^ (n / 247296) ≤ (s + 2) ^ 32 := by
  have : NeZero (2 : ZMod 3) := ⟨by decide⟩
  have hlo := cover_hits f (w := w) (fun x hx => (hc x).mpr hx.ge)
  have hz (i) (x) (hx : weight x < w) : f i x = 0 := by
    by_contra hn
    exact (not_le.mpr hx) ((hc x).mp ⟨i,hn⟩)
  have hb (i) := quadratic_layer_bound prices hw hw' (hf i) (hz i)
  refine Nat.le_of_mul_le_mul_left ?_ (layer_positive (show w ≤ n by omega))
  calc
    _ ≤ (∑ i, hits w (f i)) * 2 ^ (n / 247296) := Nat.mul_le_mul_right _ hlo
    _ ≤ ∑ _i : Fin s, ((modularCost s)^2 + 1) * (layer n w).card := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum (fun i _ => hb i)
    _ = (layer n w).card * (s * ((modularCost s)^2 + 1)) := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ (circuit_cost s)

private def flip (x : Bits n) : Bits n := fun i => 1 + x i

private lemma flip_weight (x : Bits n) : weight (flip x) + weight x = n := by
  rw [weight_sum, weight_sum, ← Finset.sum_add_distrib]
  have h (i : Fin n) :
      (if flip x i = 1 then 1 else 0) + (if x i = 1 then 1 else 0) = (1 : ℕ) := by
    rcases bit_cases (x i) with he | he <;> simp [flip,he,CharTwo.add_self_eq_zero]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

private lemma flip_affine (n : ℕ) : BinaryAffine (flip (n := n)) := by
  intro x y
  funext i
  simp only [flip,Pi.add_apply,Pi.zero_apply]
  grind

/-- An exponential lower bound in the mixed model, including an arbitrary
unbounded outer AND or OR. Majority accepts ties. -/
theorem mixed_majority_lower (prices : HasPlanarPrices (ZMod 3))
    {n s : ℕ} (h : ComputesMajority n s) :
    2 ^ (n / 247296) ≤ (s + 2) ^ 32 := by
  by_cases hsmall : n < 247296
  · rw [Nat.div_eq_of_lt hsmall, pow_zero]
    exact Nat.one_le_pow _ _ (by omega)
  obtain ⟨upper,f,hf,hc⟩ := h
  cases upper
  · refine cover_bound prices (w := n/2+1) (by omega) (by omega)
      (fun i => f i ∘ flip) (fun i => (flip_affine n).sum (hf i).phases) ?_
    intro x
    have hh := hc (flip x)
    simp only [Bool.false_eq_true, ↓reduceIte] at hh
    refine hh.trans ?_
    have he := flip_weight x
    omega
  · refine cover_bound prices (w := (n+1)/2) (by omega) (by omega)
      f (fun i => (hf i).phases) ?_
    intro x
    have hh := hc x
    simp only [↓reduceIte] at hh
    exact hh.trans (by omega)

/-- Specialization showing the actual integer wire counts and the two
modular reductions in the circuit. Each of the s outer tests reads the
modulo-three sum of s outputs of modulus-six gates. Padding is allowed.
Each middle gate has at most s bottom ANDs of pairs of affine bits. -/
theorem mod_three_six_majority_lower (prices : HasPlanarPrices (ZMod 3))
    (middle : Fin s → Fin s → SixGate (Bits n) s) (top : Fin s → ZMod 3 → ZMod 3)
    (upper : Bool) (computes : ∀ x,
      (∃ i, top i (∑ j, (middle i j).eval x) ≠ 0) ↔
        if upper then n ≤ 2 * weight x else 2 * weight x < n) :
    2 ^ (n / 247296) ≤ (s + 2) ^ 32 := by
  refine mixed_majority_lower prices (n := n)
    ⟨upper, fun i x => top i (∑ j, (middle i j).eval x), ?_, computes⟩
  exact fun i => ⟨fun j => (middle i j).eval,top i,fun j => (middle i j).mixed,fun _ => rfl⟩

end TruthMines.MajorityLayer
