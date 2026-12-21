module

public import TruthMines.MajorityLayer.Average

/-!
# From controlled swaps to a central Hamming layer
-/

@[expose] public section

namespace TruthMines.MajorityLayer

variable {K : Type} [Field K] [NeZero (2 : K)] {n w s r k t : ℕ}

private lemma at_scale (prices : HasPlanarPrices K) {c : Code r k}
    (hc : Separated c) (hr : r = 322 * t) (hk : k = 64 * r)
    (hw : 4*k ≤ w) (hn : w + k ≤ n)
    {f : Bits n → K} (hf : PhaseSum s f) (hz : ∀ x, weight x < w → f x = 0) :
    hits w f * 2 ^ t ≤ (s ^ 2 + 1) * (layer n w).card := by
  classical
  obtain ⟨u,hu,hu₁,hu₂⟩ := encoding_exists c hw hn
  have he (i : GraphIndex r k) : weight (u (onGraph c i)) = w :=
    (hu₂ _).mpr rfl
  rw [hits, Finset.card_filter]
  refine average_layer (fun i => u (onGraph c i)) he
    (fun x => if f x ≠ 0 then 1 else 0) (fun p => ?_)
  let v (x : GraphVars r k) := u x ∘ p
  have hv : BinaryAffine v := by
    intro x y
    funext i
    exact congrFun (hu x y) (p i)
  have hs (x : GraphVars r k) (h : (f ∘ v) x ≠ 0) : valid c x := by
    apply (hu₂ x).mp
    refine (hu₁ x).eq_or_lt.resolve_right fun he' => h (hz (v x) ?_)
    exact (weight_perm p (u x)).trans_lt he'
  let S := Finset.univ.filter (fun i : GraphIndex r k => (f ∘ v) (onGraph c i) ≠ 0)
  have hS (i) (hi : i ∈ S) : (f ∘ v) (onGraph c i) ≠ 0 := (Finset.mem_filter.mp hi).2
  have hgraph := swaps_bound prices hc hr hk (hv.sum hf) hs S hS
  unfold S at hgraph
  rw [Finset.card_filter] at hgraph
  exact hgraph

/-- At most a fraction (s²+1) / 2^⌊n/247296⌋ of a central layer can be
nonzero for a length-s sum of supported quadratic phases vanishing below it. -/
theorem quadratic_layer_bound {K : Type} [Field K] [NeZero (2 : K)]
    (prices : HasPlanarPrices K) {n w s : ℕ} (hw : n ≤ 3 * w) (hw' : 3 * w ≤ 2 * n)
    {f : Bits n → K} (hf : PhaseSum s f) (hz : ∀ x, weight x < w → f x = 0) :
    hits w f * 2 ^ (n / 247296) ≤ (s ^ 2 + 1) * (layer n w).card := by
  let t := n / 247296
  have ht : 247296 * t ≤ n := Nat.mul_div_le n 247296
  obtain ⟨c,hc⟩ := separated_exists (322 * t)
  exact at_scale (t := t) prices hc rfl rfl (by omega) (by omega) hf hz

end TruthMines.MajorityLayer
