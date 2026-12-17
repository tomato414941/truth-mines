import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import TruthMines.ShannonCapacityComputability.MatchingSplitFactor

/-!
# Auxiliary-Factor Shannon Capacity of Generalized Petersen Graphs, Petersen Graph, and Flower Snarks

This file applies the general Matching-Split Two-2-Factor Theorem (`MatchingSplitFactor.lean`)
strictly beyond the circular-coloring threshold `χ_c < 3`:

1. **All triangle-free Generalized Petersen graphs `GP(n, s)`** (`n ≥ 4`, `0 < s < n`,
   `2s ≠ n`, `3s ≠ n`, `3s ≠ 2n`):
   `auxiliaryFactor (generalizedPetersen n s) = n` (`= α_f(GP(n, s))`).
2. **Petersen graph `KG(5, 2) = GP(5, 2)`** (`χ_c = 3`):
   - `petersen_auxiliaryFactor_eq_five`: `Λ(KG(5, 2)) = 5`,
   - `petersen_shannonCapacity_eq_four`: `Θ(KG(5, 2)) = 4` (via an exact rational weighted
     Lovász orthonormal representation of `4I + 2A - J` in `ℚ⁶`),
   - `petersen_not_universal`: `Θ(KG(5, 2)) < Λ(KG(5, 2))` (`4 < 5`),
   - `petersen_orPower_limit`: `lim_{n → ∞} Θ((KG(5, 2)^{⊠ n})ᶜ)^{1/n} = 2`.
3. **All Flower snarks `J_{2k+1}` (`k ≥ 2`)** (an infinite family of non-Hamiltonian snarks):
   via an explicit graph homomorphism `J_{2k+1} →g KG(5, 2)` and a perfect matching,
   `auxiliaryFactor (flowerSnark k) = 2 * (2 * k + 1)` (`= α_f(J_{2k+1})`).
-/

namespace TruthMines.ShannonCapacityComputability

open SimpleGraph BigOperators
open TruthMines.ShannonCapacitySevenCycle

section StepGraphSlopeOrder

/-- Step-`s` Cayley graph on `Fin n`: `i ~ j` iff `(i + s) % n = j` or `(j + s) % n = i`. -/
def stepGraph (n s : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((i.1 + s) % n = j.1 ∨ (j.1 + s) % n = i.1)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Every triangle-free step-`s` 2-factor on `Fin n` (`n ≥ 4`, `0 < s < n`, `2s ≠ n`,
`3s ≠ n`, `3s ≠ 2n`) admits a `SlopeOrder`. -/
noncomputable def stepGraph_slopeOrder (n s : ℕ) (hn : 4 ≤ n) (hs0 : 0 < s) (hsn : s < n)
    (h2s : 2 * s ≠ n) (h3s1 : 3 * s ≠ n) (h3s2 : 3 * s ≠ 2 * n) :
    SlopeOrder (stepGraph n s) := by
  let g := Nat.gcd n s
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left s (by omega)
  have hg_dvd_n : g ∣ n := Nat.gcd_dvd_left n s
  have hg_dvd_s : g ∣ s := Nat.gcd_dvd_right n s
  let L := n / g
  let s' := s / g
  have hLg : L * g = n := Nat.div_mul_cancel hg_dvd_n
  have hs'g : s' * g = s := Nat.div_mul_cancel hg_dvd_s
  have hL_ge4 : 4 ≤ L := by
    by_contra hlt
    have hs'_pos : 0 < s' := Nat.div_pos (Nat.le_of_dvd hs0 hg_dvd_s) hg_pos
    have hs'_lt : s' < L := by
      by_contra hge
      have : L * g ≤ s' * g := Nat.mul_le_mul_right g (by omega)
      omega
    have hL0 : L ≠ 0 := by omega
    have hL1 : L ≠ 1 := by omega
    have hL2 : L ≠ 2 := by
      intro h2
      have hs1 : s' = 1 := by omega
      have : 2 * s = n := by
        calc 2 * s = 2 * (s' * g) := by rw [hs'g]
          _ = 2 * (1 * g) := by rw [hs1]
          _ = L * g := by rw [h2]; ring
          _ = n := hLg
      exact h2s this
    have hL3 : L ≠ 3 := by
      intro h3
      have : s' = 1 ∨ s' = 2 := by omega
      rcases this with hs1 | hs2
      · have : 3 * s = n := by
          calc 3 * s = 3 * (s' * g) := by rw [hs'g]
            _ = L * g := by rw [hs1, h3]; ring
            _ = n := hLg
        exact h3s1 this
      · have : 3 * s = 2 * n := by
          calc 3 * s = 3 * (s' * g) := by rw [hs'g]
            _ = 2 * (L * g) := by rw [hs2, h3]; ring
            _ = 2 * n := by rw [hLg]
        exact h3s2 this
    omega
  have hcop : Nat.Coprime s' L := by
    have h := Nat.coprime_div_gcd_div_gcd hg_pos
    exact h.symm
  haveI : NeZero L := ⟨by omega⟩
  -- Multiplicative inverse of s' in ZMod L
  let u : ZMod L := (s' : ZMod L)⁻¹
  have hu_mul : (s' : ZMod L) * u = 1 := ZMod.mul_inv_of_unit _ (ZMod.isUnit_iff_coprime s' L |>.mpr hcop)
  -- Position along the cycle component: pos v ∈ ZMod L
  let posZ : Fin n → ZMod L := fun v => ((v.1 / g : ℕ) : ZMod L) * u
  -- Key step identity: posZ ((v + s) % n) = posZ v + 1
  have hstep : ∀ v w : Fin n, (v.1 + s) % n = w.1 → posZ w = posZ v + 1 := by
    intro v w hvw
    have hv_lt : v.1 < n := v.2
    have hq_lt : v.1 / g < L := by
      rw [Nat.div_lt_iff_lt_mul hg_pos, hLg]
      exact hv_lt
    have hs'_lt : s' < L := by
      by_contra hge
      have : L * g ≤ s' * g := Nat.mul_le_mul_right g (by omega)
      omega
    have hdiv_step : ((v.1 + s) % n) / g ≡ v.1 / g + s' [MOD L] := by
      by_cases hsum : v.1 + s < n
      · rw [Nat.mod_eq_of_lt hsum]
        have hadd : (v.1 + s) / g = v.1 / g + s' := by
          have h := Nat.add_mul_div_right v.1 s' hg_pos
          rwa [hs'g] at h
        rw [hadd]
      · have hmod : (v.1 + s) % n = v.1 + s - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have hsub : (v.1 + s - n) / g + L = v.1 / g + s' := by
          have h1 := Nat.add_mul_div_right (v.1 + s - n) L hg_pos
          rw [hLg, Nat.sub_add_cancel (by omega)] at h1
          have h2 := Nat.add_mul_div_right v.1 s' hg_pos
          rw [hs'g] at h2
          omega
        rw [Nat.ModEq, ← hsub, Nat.add_mod_right]
    have hcast : ((w.1 / g : ℕ) : ZMod L) = ((v.1 / g : ℕ) : ZMod L) + (s' : ZMod L) := by
      rw [← hvw]
      have hZ := (ZMod.natCast_eq_natCast_iff _ _ L).mpr hdiv_step
      simpa [Nat.cast_add] using hZ
    simp only [posZ, hcast, add_mul, hu_mul]
  let pos : Fin n → Fin L := fun v => ⟨(posZ v).val, ZMod.val_lt _⟩
  have hpos_step : ∀ v w : Fin n, (v.1 + s) % n = w.1 →
      (pos w).1 = ((pos v).1 + 1) % L := by
    intro v w hvw
    have h := hstep v w hvw
    have : Fact (1 < L) := ⟨by omega⟩
    simp only [pos, h, ZMod.val_add, ZMod.val_one]
  exact
    { bound := L - 1
      ord := fun v => ⟨(pos v).1, by have := (pos v).2; omega⟩
      slope := fun v => if (pos v).1 = L - 2 then 0 else ((pos v).1 : ℚ)
      ord_ne := by
        intro v w ⟨_, h⟩ heq
        have hval : (pos v).1 = (pos w).1 := by simpa using congrArg Fin.val heq
        rcases h with h1 | h2
        · have hst := hpos_step v w h1
          have hv := (pos v).2
          rw [← hval] at hst
          by_cases hlast : (pos v).1 + 1 < L
          · rw [Nat.mod_eq_of_lt hlast] at hst; omega
          · have : (pos v).1 = L - 1 := by omega
            rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self] at hst
            omega
        · have hst := hpos_step w v h2
          have hw := (pos w).2
          rw [hval] at hst
          by_cases hlast : (pos w).1 + 1 < L
          · rw [Nat.mod_eq_of_lt hlast] at hst; omega
          · have : (pos w).1 = L - 1 := by omega
            rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self] at hst
            omega
      deg_le_two := by
        intro i
        refine ⟨⟨(i.1 + s) % n, Nat.mod_lt _ (by omega)⟩,
                ⟨(i.1 + (n - s)) % n, Nat.mod_lt _ (by omega)⟩, ?_⟩
        intro u ⟨_, h⟩
        rcases h with h1 | h2
        · left; exact Fin.ext h1.symm
        · right
          apply Fin.ext
          dsimp
          have hu_lt := u.2
          have hi_lt := i.2
          have hmod : (u.1 + s + (n - s)) % n = (i.1 + (n - s)) % n := by
            calc (u.1 + s + (n - s)) % n = ((u.1 + s) % n + (n - s)) % n :=
                  (Nat.mod_add_mod _ _ _).symm
              _ = (i.1 + (n - s)) % n := by rw [h2]
          have hsimp : (u.1 + s + (n - s)) % n = u.1 := by
            have : u.1 + s + (n - s) = u.1 + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hu_lt]
          omega
      proper := by
        intro v w ⟨_, h⟩ heq
        have hpair : (pos w).1 = ((pos v).1 + 1) % L ∨ (pos v).1 = ((pos w).1 + 1) % L := by
          rcases h with h1 | h2
          · exact Or.inl (hpos_step v w h1)
          · exact Or.inr (hpos_step w v h2)
        have hv := (pos v).2
        have hw := (pos w).2
        by_cases h1 : (pos v).1 = L - 2 <;> by_cases h2 : (pos w).1 = L - 2 <;>
          simp only [h1, h2, ↓reduceIte] at heq
        · rcases hpair with hp | hp <;> {
            rw [h1, h2] at hp
            have hlt : L - 2 + 1 < L := by omega
            rw [Nat.mod_eq_of_lt hlt] at hp
            omega }
        · have hw0 : (pos w).1 = 0 := by exact_mod_cast heq.symm
          rcases hpair with hp | hp
          · rw [h1, hw0] at hp
            have hlt : L - 2 + 1 < L := by omega
            rw [Nat.mod_eq_of_lt hlt] at hp
            omega
          · rw [h1, hw0] at hp
            have hlt : 0 + 1 < L := by omega
            rw [Nat.mod_eq_of_lt hlt] at hp
            omega
        · have hv0 : (pos v).1 = 0 := by exact_mod_cast heq
          rcases hpair with hp | hp
          · rw [h2, hv0] at hp
            have hlt : 0 + 1 < L := by omega
            rw [Nat.mod_eq_of_lt hlt] at hp
            omega
          · rw [h2, hv0] at hp
            have hlt : L - 2 + 1 < L := by omega
            rw [Nat.mod_eq_of_lt hlt] at hp
            omega
        · have hveq : (pos v).1 = (pos w).1 := by exact_mod_cast heq
          rcases hpair with hp | hp
          · rw [← hveq] at hp
            by_cases hlt : (pos v).1 + 1 < L
            · rw [Nat.mod_eq_of_lt hlt] at hp; omega
            · have : (pos v).1 = L - 1 := by omega
              rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self] at hp; omega
          · rw [hveq] at hp
            by_cases hlt : (pos w).1 + 1 < L
            · rw [Nat.mod_eq_of_lt hlt] at hp; omega
            · have : (pos w).1 = L - 1 := by omega
              rw [this, Nat.sub_add_cancel (by omega), Nat.mod_self] at hp; omega
      merge := by
        intro i u w ⟨_, hu⟩ ⟨_, hw⟩ hord_u hord_w
        dsimp only at hord_u hord_w
        have hpu : (pos u).1 = ((pos i).1 + 1) % L ∨ (pos i).1 = ((pos u).1 + 1) % L := by
          rcases hu with h1 | h2
          · exact Or.inl (hpos_step i u h1)
          · exact Or.inr (hpos_step u i h2)
        have hpw : (pos w).1 = ((pos i).1 + 1) % L ∨ (pos i).1 = ((pos w).1 + 1) % L := by
          rcases hw with h1 | h2
          · exact Or.inl (hpos_step i w h1)
          · exact Or.inr (hpos_step w i h2)
        have hi := (pos i).2
        have hu' := (pos u).2
        have hw' := (pos w).2
        -- Any earlier neighbor `x` of `i` has either `pos x = pos i - 1` or (`pos i = L - 1` and `pos x = 0`).
        have hearlier : ∀ x : Fin n, (pos x).1 < (pos i).1 →
            ((pos x).1 = ((pos i).1 + 1) % L ∨ (pos i).1 = ((pos x).1 + 1) % L) →
            ((pos x).1 = 0 ∧ (pos i).1 = L - 1) ∨ (pos x).1 + 1 = (pos i).1 := by
          intro x hx hpx
          have hx_lt := (pos x).2
          rcases hpx with h1 | h2
          · by_cases hlt : (pos i).1 + 1 < L
            · rw [Nat.mod_eq_of_lt hlt] at h1; omega
            · have hi_last : (pos i).1 = L - 1 := by omega
              rw [hi_last, Nat.sub_add_cancel (by omega), Nat.mod_self] at h1
              exact Or.inl ⟨h1, hi_last⟩
          · have hlt : (pos x).1 + 1 < L := by omega
            rw [Nat.mod_eq_of_lt hlt] at h2
            exact Or.inr h2.symm
        rcases hearlier u hord_u hpu with ⟨hu0, hi_last⟩ | hu_prev
        · rcases hearlier w hord_w hpw with ⟨hw0, _⟩ | hw_prev
          · simp [hu0, hw0]
          · have hw_l2 : (pos w).1 = L - 2 := by omega
            have h0_ne : ¬ ((0 : ℕ) = L - 2) := by omega
            simp [hu0, hw_l2, h0_ne]
        · rcases hearlier w hord_w hpw with ⟨hw0, hi_last⟩ | hw_prev
          · have hu_l2 : (pos u).1 = L - 2 := by omega
            have h0_ne : ¬ ((0 : ℕ) = L - 2) := by omega
            simp [hw0, hu_l2, h0_ne]
          · have hsame : (pos u).1 = (pos w).1 := by omega
            simp [hsame] }

end StepGraphSlopeOrder

section GeneralizedPetersen

/-- The Generalized Petersen graph `GP(n, s)` on `Fin n ⊕ Fin n`:
- Outer cycle (`Sum.inl`): `stepGraph n 1`;
- Inner star/cycles (`Sum.inr`): `stepGraph n s`;
- Spokes: `Sum.inl i` adjacent to `Sum.inr i` for every `i : Fin n`. -/
def generalizedPetersen (n s : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj x y := match x, y with
    | Sum.inl i, Sum.inl j => (stepGraph n 1).Adj i j
    | Sum.inr i, Sum.inr j => (stepGraph n s).Adj i j
    | Sum.inl i, Sum.inr j => i = j
    | Sum.inr i, Sum.inl j => i = j
  symm := ⟨by
    rintro (i | i) (j | j) h
    · exact (stepGraph n 1).adj_symm h
    · exact h.symm
    · exact h.symm
    · exact (stepGraph n s).adj_symm h⟩
  loopless := ⟨by
    rintro (i | i) h
    · exact (stepGraph n 1).ne_of_adj h rfl
    · exact (stepGraph n s).ne_of_adj h rfl⟩

/-- Every triangle-free Generalized Petersen graph `GP(n, s)` carries a `MatchingSplitCert`. -/
noncomputable def generalizedPetersen_matchingSplitCert (n s : ℕ) (hn : 4 ≤ n)
    (hs0 : 0 < s) (hsn : s < n) (h2s : 2 * s ≠ n) (h3s1 : 3 * s ≠ n) (h3s2 : 3 * s ≠ 2 * n) :
    MatchingSplitCert (generalizedPetersen n s) where
  slopeA := stepGraph_slopeOrder n 1 hn (by omega) (by omega) (by omega) (by omega) (by omega)
  slopeB := stepGraph_slopeOrder n s hn hs0 hsn h2s h3s1 h3s2
  cross_right_unique := fun _ _ _ h1 h2 => h1.symm.trans h2
  cross_left_unique := fun _ _ _ h1 h2 => h1.trans h2.symm

/-- **Theorem (All Triangle-Free Generalized Petersen Graphs)**:
For every `n ≥ 4` and `0 < s < n` with `2s ≠ n`, `3s ≠ n`, `3s ≠ 2n`,
the optimal auxiliary-channel multiplicative factor of `GP(n, s)` equals `n` (`= α_f(GP(n, s))`). -/
theorem generalizedPetersen_auxiliaryFactor_eq (n s : ℕ) (hn : 4 ≤ n)
    (hs0 : 0 < s) (hsn : s < n) (h2s : 2 * s ≠ n) (h3s1 : 3 * s ≠ n) (h3s2 : 3 * s ≠ 2 * n) :
    auxiliaryFactor (generalizedPetersen n s) = (n : ℝ) := by
  have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, by omega⟩⟩
  have h := auxiliaryFactor_eq_half_of_hom_matchingSplit_perfectMatching
    (SimpleGraph.Hom.id (G := generalizedPetersen n s))
    (generalizedPetersen_matchingSplitCert n s hn hs0 hsn h2s h3s1 h3s2)
    Sum.swap
    (fun x => by cases x <;> rfl)
    (by rintro (i | i) <;> rfl)
  rw [h]
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  ring

end GeneralizedPetersen

section PetersenGraph

/-- The Petersen graph `KG(5, 2) = GP(5, 2)` on `Fin 5 ⊕ Fin 5`. -/
abbrev petersenGraph : SimpleGraph (Fin 5 ⊕ Fin 5) := generalizedPetersen 5 2

/-- **Petersen Auxiliary-Factor Exact Value**: `Λ(KG(5, 2)) = 5` (`= α_f(KG(5, 2))`),
strictly beyond the circular-coloring threshold `χ_c < 3`. -/
theorem petersen_auxiliaryFactor_eq_five :
    auxiliaryFactor petersenGraph = 5 := by
  simpa using generalizedPetersen_auxiliaryFactor_eq 5 2 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

/-- Weighted Lovász orthonormal representation bound (zero square roots):
if `w : ι → ℝ` (`w k ≥ 0`), `u : V → ι → ℝ`, and `c : ι → ℝ` satisfy:
- `∑ k, w k * (u v k)^2 = 1` for all `v`,
- `∑ k, w k * u v k * u x k = 0` for all distinct non-adjacent `v ≠ x`,
- `∑ k, w k * (c k)^2 = 1 / t` and `∑ k, w k * c k * u v k = 1 / t` for all `v` (with `t > 0`),
then `shannonCapacity G ≤ t`. -/
theorem lovasz_weighted_shannonCapacity_le {V ι : Type*} [Fintype V] [Fintype ι]
    (G : SimpleGraph V) (t : ℝ) (ht : 0 < t)
    (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k)
    (u : V → ι → ℝ) (c : ι → ℝ)
    (hnorm : ∀ v, ∑ k : ι, w k * (u v k) ^ 2 = 1)
    (horth : ∀ v x, v ≠ x → ¬ G.Adj v x → ∑ k : ι, w k * u v k * u x k = 0)
    (hc_norm : ∑ k : ι, w k * (c k) ^ 2 = 1 / t)
    (hc_proj : ∀ v, ∑ k : ι, w k * c k * u v k = 1 / t) :
    shannonCapacity G ≤ t := by
  apply shannonCapacity_le_of_pow_bound G (le_of_lt ht)
  intro n _
  classical
  obtain ⟨S, hS_ind, hS_card⟩ := (strongPower G n).exists_isNIndepSet_indepNum
  -- Tensor-power weighted inner product on Fin n → ι
  let wn : (Fin n → ι) → ℝ := fun f => ∏ i : Fin n, w (f i)
  let un : (Fin n → V) → (Fin n → ι) → ℝ := fun x f => ∏ i : Fin n, u (x i) (f i)
  let cn : (Fin n → ι) → ℝ := fun f => ∏ i : Fin n, c (f i)
  have hwn_nonneg : ∀ f, 0 ≤ wn f := fun f => Finset.prod_nonneg fun i _ => hw (f i)
  have hdot_tensor : ∀ (a b : Fin n → ι → ℝ),
      ∑ f : Fin n → ι, wn f * (∏ i : Fin n, a i (f i)) * (∏ i : Fin n, b i (f i)) =
        ∏ i : Fin n, (∑ k : ι, w k * a i k * b i k) := by
    intro a b
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [wn, ← Finset.prod_mul_distrib]
  have hun_norm : ∀ x : Fin n → V, ∑ f : Fin n → ι, wn f * un x f * un x f = 1 := by
    intro x
    simpa [un, sq] using (hdot_tensor (fun i => u (x i)) (fun i => u (x i))).trans
      (Finset.prod_eq_one fun i _ => by simpa [sq, mul_assoc] using hnorm (x i))
  have hun_orth : ∀ x y : Fin n → V, x ≠ y → ¬ (strongPower G n).Adj x y →
      ∑ f : Fin n → ι, wn f * un x f * un y f = 0 := by
    intro x y hne hnadj
    have hsep : ∃ i, x i ≠ y i ∧ ¬ G.Adj (x i) (y i) := by
      by_contra hall
      push Not at hall
      apply hnadj
      refine ⟨hne, fun i => ?_⟩
      by_cases hi : x i = y i
      · exact Or.inl hi
      · exact Or.inr (hall i hi)
    rcases hsep with ⟨i, hi_ne, hi_nadj⟩
    rw [show (∑ f : Fin n → ι, wn f * un x f * un y f) =
        ∏ j : Fin n, (∑ k : ι, w k * u (x j) k * u (y j) k) from
      hdot_tensor (fun j => u (x j)) (fun j => u (y j))]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (horth (x i) (y i) hi_ne hi_nadj)
  have hcn_norm : ∑ f : Fin n → ι, wn f * cn f * cn f = (1 / t) ^ n := by
    simpa [cn, sq] using (hdot_tensor (fun _ => c) (fun _ => c)).trans
      (by simp [← sq, mul_assoc, hc_norm])
  have hcn_proj : ∀ x : Fin n → V, ∑ f : Fin n → ι, wn f * cn f * un x f = (1 / t) ^ n := by
    intro x
    simpa [cn, un] using (hdot_tensor (fun _ => c) (fun i => u (x i))).trans
      (by simp [hc_proj])
  -- Weighted Bessel inequality: 0 ≤ ∑_f wn f * (cn f - ∑_{x ∈ S} (1/t)^n * un x f)^2
  have hbessel : 0 ≤ ∑ f : Fin n → ι,
      wn f * (cn f - ∑ x ∈ S, (1 / t) ^ n * un x f) ^ 2 :=
    Finset.sum_nonneg fun f _ => mul_nonneg (hwn_nonneg f) (sq_nonneg _)
  -- Expand the square
  have hexpand : ∑ f : Fin n → ι, wn f * (cn f - ∑ x ∈ S, (1 / t) ^ n * un x f) ^ 2 =
      (1 / t) ^ n - (S.card : ℝ) * ((1 / t) ^ n) ^ 2 := by
    have h1 : ∀ f : Fin n → ι,
        wn f * (cn f - ∑ x ∈ S, (1 / t) ^ n * un x f) ^ 2 =
          wn f * cn f * cn f
          - 2 * ∑ x ∈ S, (1 / t) ^ n * (wn f * cn f * un x f)
          + ∑ x ∈ S, ∑ y ∈ S, (1 / t) ^ n * (1 / t) ^ n * (wn f * un x f * un y f) := by
      intro f
      have hsq : (cn f - ∑ x ∈ S, (1 / t) ^ n * un x f) ^ 2 =
          cn f * cn f - 2 * cn f * (∑ x ∈ S, (1 / t) ^ n * un x f) +
            (∑ x ∈ S, (1 / t) ^ n * un x f) * (∑ y ∈ S, (1 / t) ^ n * un y f) := by ring
      rw [hsq, mul_add, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · congr 1
        · ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, hcn_norm]
    have hmid : ∑ f : Fin n → ι, 2 * ∑ x ∈ S, (1 / t) ^ n * (wn f * cn f * un x f) =
        2 * (S.card : ℝ) * ((1 / t) ^ n) ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have : ∀ x ∈ S, ∑ f : Fin n → ι, (1 / t) ^ n * (wn f * cn f * un x f) = ((1 / t) ^ n) ^ 2 := by
        intro x _
        rw [← Finset.mul_sum, hcn_proj x, sq]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
      ring
    have hlast : ∑ f : Fin n → ι, ∑ x ∈ S, ∑ y ∈ S,
          (1 / t) ^ n * (1 / t) ^ n * (wn f * un x f * un y f) =
        (S.card : ℝ) * ((1 / t) ^ n) ^ 2 := by
      rw [Finset.sum_comm]
      have hinner : ∀ x ∈ S,
          ∑ f : Fin n → ι, ∑ y ∈ S, (1 / t) ^ n * (1 / t) ^ n * (wn f * un x f * un y f) =
            ((1 / t) ^ n) ^ 2 := by
        intro x hx
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single x]
        · rw [← Finset.mul_sum, hun_norm x, mul_one, sq]
        · intro y hy hyx
          rw [← Finset.mul_sum, hun_orth x y hyx.symm (hS_ind hx hy hyx.symm), mul_zero]
        · intro hnx; exact absurd hx hnx
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    rw [hmid, hlast]
    ring
  rw [hexpand] at hbessel
  have hpos : (0 : ℝ) < (1 / t) ^ n := by positivity
  have hle : (S.card : ℝ) * (1 / t) ^ n ≤ 1 := by nlinarith
  rw [← hS_card]
  have hmul : ((S.card : ℝ) * (1 / t) ^ n) * t ^ n ≤ 1 * t ^ n :=
    mul_le_mul_of_nonneg_right hle (by positivity)
  have hcancel : (1 / t) ^ n * t ^ n = 1 := by
    rw [← mul_pow, one_div_mul_cancel ht.ne', one_pow]
  linarith [show (S.card : ℝ) * ((1 / t) ^ n * t ^ n) = (S.card : ℝ) by rw [hcancel, mul_one]]

/-- Explicit rational weighted Lovász representation of `KG(5, 2)` with `t = 4`
(from the exact rational `L D Lᵀ` factorization of `4I + 2A - J`). -/
private def petersenW : Fin 6 → ℚ
  | ⟨0, _⟩ => 3 / 4
  | ⟨1, _⟩ => 2 / 3
  | ⟨2, _⟩ => 1 / 2
  | ⟨3, _⟩ => 1 / 2
  | ⟨4, _⟩ => 3 / 8
  | ⟨5, _⟩ => 1 / 4

private def petersenU : Fin 5 ⊕ Fin 5 → Fin 6 → ℚ
  | Sum.inl ⟨0, _⟩ => ![1, 0, 0, 0, 0, 1]
  | Sum.inl ⟨1, _⟩ => ![1/3, 1, 0, 0, 0, 1]
  | Sum.inl ⟨2, _⟩ => ![-1/3, 1/2, 1, 0, 0, 1]
  | Sum.inl ⟨3, _⟩ => ![-1/3, -1/4, 1/2, 1, 0, 1]
  | Sum.inl ⟨4, _⟩ => ![1/3, -1/2, 0, 1/2, 1, 1]
  | Sum.inr ⟨0, _⟩ => ![1/3, -1/2, 0, -1/2, -1, 1]
  | Sum.inr ⟨1, _⟩ => ![-1/3, 1/2, -1, 0, 0, 1]
  | Sum.inr ⟨2, _⟩ => ![-1/3, -1/4, 1/2, -1, 0, 1]
  | Sum.inr ⟨3, _⟩ => ![-1/3, -1/4, -1/2, 1/2, -1, 1]
  | Sum.inr ⟨4, _⟩ => ![-1/3, -1/4, -1/2, -1/2, 1, 1]

private def petersenC : Fin 6 → ℚ := ![0, 0, 0, 0, 0, 1]

private lemma petersenW_nonneg : ∀ k : Fin 6, (0 : ℚ) ≤ petersenW k := by
  intro k; fin_cases k <;> norm_num [petersenW]

private lemma petersenU_norm : ∀ v : Fin 5 ⊕ Fin 5,
    ∑ k : Fin 6, petersenW k * (petersenU v k) ^ 2 = 1 := by
  rintro (i | i) <;> fin_cases i <;> norm_num [Fin.sum_univ_six, petersenW, petersenU]

private lemma petersenU_orth : ∀ v x : Fin 5 ⊕ Fin 5,
    v ≠ x → ¬ petersenGraph.Adj v x →
    ∑ k : Fin 6, petersenW k * petersenU v k * petersenU x k = 0 := by
  rintro (i | i) (j | j) hne hnadj <;> fin_cases i <;> fin_cases j <;>
    simp_all [petersenGraph, generalizedPetersen, stepGraph, Fin.sum_univ_six, petersenW, petersenU] <;>
    norm_num

private lemma petersenC_norm : ∑ k : Fin 6, petersenW k * (petersenC k) ^ 2 = 1 / 4 := by
  norm_num [Fin.sum_univ_six, petersenW, petersenC]

private lemma petersenC_proj : ∀ v : Fin 5 ⊕ Fin 5,
    ∑ k : Fin 6, petersenW k * petersenC k * petersenU v k = 1 / 4 := by
  rintro (i | i) <;> fin_cases i <;> norm_num [Fin.sum_univ_six, petersenW, petersenC, petersenU]

/-- **Petersen Shannon Capacity Exact Value**: `Θ(KG(5, 2)) = 4`. -/
theorem petersen_shannonCapacity_eq_four :
    shannonCapacity petersenGraph = 4 := by
  apply le_antisymm
  · -- Upper bound Θ(KG(5, 2)) ≤ 4 via rational weighted Lovász representation
    refine lovasz_weighted_shannonCapacity_le petersenGraph 4 (by norm_num)
      (fun k => (petersenW k : ℝ))
      (fun k => by exact_mod_cast petersenW_nonneg k)
      (fun v k => (petersenU v k : ℝ))
      (fun k => (petersenC k : ℝ))
      (fun v => by exact_mod_cast petersenU_norm v)
      (fun v x hne hnadj => by exact_mod_cast petersenU_orth v x hne hnadj)
      (by simpa using congrArg ((↑) : ℚ → ℝ) petersenC_norm)
      (fun v => by simpa using congrArg ((↑) : ℚ → ℝ) (petersenC_proj v))
  · -- Lower bound 4 ≤ Θ(KG(5, 2)) via explicit 4-element independent set {a0, a2, b3, b4}
    let S : Finset (Fin 5 ⊕ Fin 5) := {Sum.inl 0, Sum.inl 2, Sum.inr 3, Sum.inr 4}
    have hS_ind : petersenGraph.IsIndepSet (S : Set (Fin 5 ⊕ Fin 5)) := by
      intro x hx y hy hne
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        simp [petersenGraph, generalizedPetersen, stepGraph]
    have hS_card : S.card = 4 := by decide
    have hle4 : 4 ≤ petersenGraph.indepNum := by
      rw [← hS_card]; exact hS_ind.card_le_indepNum
    have hpow1 : 4 ≤ (strongPower petersenGraph 1).indepNum := by
      rwa [indepNum_eq_of_iso (strongPowerOneIso petersenGraph)]
    have hcast : (4 : ℝ) ≤ ((strongPower petersenGraph 1).indepNum : ℝ) := by exact_mod_cast hpow1
    calc
      (4 : ℝ) = (4 : ℝ) ^ ((1 : ℝ) / ((1 : ℕ) : ℝ)) := by simp
      _ ≤ ((strongPower petersenGraph 1).indepNum : ℝ) ^ ((1 : ℝ) / ((1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (by norm_num) hcast (by positivity)
      _ ≤ shannonCapacity petersenGraph :=
          le_ciSup (bddAbove_shannonCapacity_range petersenGraph) ⟨1, Nat.one_pos⟩

/-- **Strict Non-Universality of the Petersen Graph**:
`Θ(KG(5, 2)) = 4 < 5 = Λ(KG(5, 2))`. -/
theorem petersen_not_universal :
    shannonCapacity petersenGraph < auxiliaryFactor petersenGraph := by
  rw [petersen_shannonCapacity_eq_four, petersen_auxiliaryFactor_eq_five]
  norm_num

/-- **Asymptotic OR-Power Shannon Capacity of the Complement of the Petersen Graph**:
`lim_{n → ∞} Θ((KG(5, 2)^{⊠ n})ᶜ)^{1/n} = 2` (`= α(KG(5, 2)ᶜ)`). -/
theorem petersen_orPower_limit :
    Filter.Tendsto
      (fun n : ℕ => shannonCapacity (strongPower petersenGraph n)ᶜ ^ ((1 : ℝ) / (n : ℝ)))
      Filter.atTop (nhds 2) := by
  -- Lower bound for every n ≥ 1: 2 ≤ Θ((P^{⊠ n})ᶜ)^{1/n}
  have hlower : ∀ n : ℕ, 0 < n →
      (2 : ℝ) ≤ shannonCapacity (strongPower petersenGraph n)ᶜ ^ ((1 : ℝ) / (n : ℝ)) := by
    intro n hn
    let D := (strongPower petersenGraph n)ᶜ
    have hdiag_ind : (strongProd (strongPower petersenGraph n) D).IsIndepSet
        ((Finset.univ.image (fun x : Fin n → Fin 5 ⊕ Fin 5 => (x, x)) : Finset _) : Set _) := by
      intro p hp q hq hne hadj
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and] at hp hq
      rcases hp with ⟨x, rfl⟩
      rcases hq with ⟨y, rfl⟩
      have hxy : x ≠ y := fun h => hne (by subst h; rfl)
      rcases hadj.2.1 with heq | h1
      · exact hxy heq
      · rcases hadj.2.2 with heq | h2
        · exact hxy heq
        · exact h2.2 h1
    have hcard_diag : 10 ^ n ≤ (strongProd (strongPower petersenGraph n) D).indepNum := by
      have hinj : Function.Injective (fun x : Fin n → Fin 5 ⊕ Fin 5 => (x, x)) :=
        fun _ _ h => (Prod.mk.inj h).1
      calc
        10 ^ n = Fintype.card (Fin n → Fin 5 ⊕ Fin 5) := by simp
        _ = (Finset.univ.image (fun x : Fin n → Fin 5 ⊕ Fin 5 => (x, x))).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
        _ ≤ (strongProd (strongPower petersenGraph n) D).indepNum := hdiag_ind.card_le_indepNum
    have hTheta_ge : (10 : ℝ) ^ n ≤ shannonCapacity (strongProd (strongPower petersenGraph n) D) := by
      have h1 : (strongProd (strongPower petersenGraph n) D).indepNum ≤
          (strongPower (strongProd (strongPower petersenGraph n) D) 1).indepNum := by
        rw [indepNum_eq_of_iso (strongPowerOneIso _)]
      have hcast : (10 : ℝ) ^ n ≤
          ((strongPower (strongProd (strongPower petersenGraph n) D) 1).indepNum : ℝ) := by
        exact_mod_cast le_trans hcard_diag h1
      calc
        (10 : ℝ) ^ n = ((10 : ℝ) ^ n) ^ ((1 : ℝ) / ((1 : ℕ) : ℝ)) := by simp
        _ ≤ ((strongPower (strongProd (strongPower petersenGraph n) D) 1).indepNum : ℝ) ^
              ((1 : ℝ) / ((1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hcast (by positivity)
        _ ≤ shannonCapacity (strongProd (strongPower petersenGraph n) D) :=
            le_ciSup (bddAbove_shannonCapacity_range _) ⟨1, Nat.one_pos⟩
    have hprod_le : shannonCapacity (strongProd (strongPower petersenGraph n) D) ≤
        5 ^ n * shannonCapacity D := by
      have h := shannonCapacity_strongProd_strongPower_le petersenGraph D n
      rwa [petersen_auxiliaryFactor_eq_five] at h
    have h2n : (2 : ℝ) ^ n ≤ shannonCapacity D := by
      have hcomb := le_trans hTheta_ge hprod_le
      have h10 : (10 : ℝ) ^ n = 5 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
      have h5pos : (0 : ℝ) < 5 ^ n := by positivity
      nlinarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hroot := Real.rpow_le_rpow (by positivity) h2n (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num),
        mul_one_div_cancel hn_pos.ne', Real.rpow_one] at hroot
    exact hroot
  -- Upper bound for every m ≥ 1 and n ≥ 1:
  -- Θ((P^{⊠ n})ᶜ) ≤ (n * B_m + 1) * (2 + 2 / m)^n
  have hupper_m : ∀ m : ℕ, 0 < m → ∃ B : ℕ, ∀ n : ℕ, 0 < n →
      shannonCapacity (strongPower petersenGraph n)ᶜ ^ ((1 : ℝ) / (n : ℝ)) ≤
        ((n * B + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (n : ℝ)) * (2 + 2 / (m : ℝ)) := by
    intro m hm
    let mcert := generalizedPetersen_matchingSplitCert 5 2 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    let cert := mcert.orderedFit_lexProd m hm
    refine ⟨m * (mcert.slopeA.bound + 1) + m * (mcert.slopeB.bound + 1) + 1, fun n hn => ?_⟩
    -- First, compare Θ((P^{⊠ n})ᶜ) with Θ(((P ∘ K_m)^{⊠ n})ᶜ) / m^n:
    -- For any independent set S of ((P^{⊠ n})ᶜ)^{⊠ k}, S × (Fin k → Fin n → Fin m) embeds
    -- as an independent set of (((P ∘ K_m)^{⊠ n})ᶜ)^{⊠ k} of size |S| * m^{n * k}.
    have hblow : ((m : ℝ) ^ n) * shannonCapacity (strongPower petersenGraph n)ᶜ ≤
        shannonCapacity (strongPower (lexProd petersenGraph m) n)ᶜ := by
      have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      have hm_pos : (0 : ℝ) < (m : ℝ) ^ n := by positivity
      rw [mul_comm, ← le_div_iff₀ hm_pos]
      apply shannonCapacity_le_of_pow_bound (strongPower petersenGraph n)ᶜ (by
        exact div_nonneg (le_of_lt (shannonCapacity_pos _)) (le_of_lt hm_pos))
      intro k hk
      classical
      obtain ⟨S, hS_ind, hS_card⟩ := (strongPower (strongPower petersenGraph n)ᶜ k).exists_isNIndepSet_indepNum
      let emb : (Fin k → Fin n → Fin 5 ⊕ Fin 5) × (Fin k → Fin n → Fin m) →
          (Fin k → Fin n → (Fin 5 ⊕ Fin 5) × Fin m) :=
        fun p j i => (p.1 j i, p.2 j i)
      have hemb_inj : Function.Injective emb := by
        intro p q h
        ext j i
        · exact congrArg Prod.fst (congrFun (congrFun h j) i)
        · exact congrArg Fin.val (congrArg Prod.snd (congrFun (congrFun h j) i))
      let T : Finset (Fin k → Fin n → (Fin 5 ⊕ Fin 5) × Fin m) :=
        (S ×ˢ (Finset.univ : Finset (Fin k → Fin n → Fin m))).image emb
      have hT_ind : (strongPower (strongPower (lexProd petersenGraph m) n)ᶜ k).IsIndepSet (T : Set _) := by
        intro a ha b hb hne hadj
        simp only [T, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
          Finset.mem_univ, and_true] at ha hb
        rcases ha with ⟨⟨x, cx⟩, hxS, rfl⟩
        rcases hb with ⟨⟨y, cy⟩, hyS, rfl⟩
        by_cases hxy : x = y
        · -- Same base coordinates x = y, so cx ≠ cy; pick (j, i) with cx j i ≠ cy j i
          subst hxy
          have hcx_ne : cx ≠ cy := fun h => hne (by subst h; rfl)
          have hex : ∃ j i, cx j i ≠ cy j i := by
            by_contra hall
            push Not at hall
            exact hcx_ne (funext fun j => funext fun i => hall j i)
          rcases hex with ⟨j, i, hci⟩
          rcases hadj.2 j with heq | hcomp
          · exact hci (congrArg Prod.snd (congrFun heq i))
          · -- hcomp : ¬ (strongPower (lexProd petersenGraph m) n).Adj (emb (x, cx) j) (emb (x, cy) j)
            apply hcomp.2
            refine ⟨fun heq => hci (congrArg Prod.snd (congrFun heq i)), fun i' => ?_⟩
            by_cases hi' : cx j i' = cy j i'
            · exact Or.inl (Prod.ext rfl hi')
            · exact Or.inr (Or.inr ⟨rfl, hi'⟩)
        · -- Different base coordinates x ≠ y: must contradict hS_ind hxS hyS hxy
          apply hS_ind hxS hyS hxy
          refine ⟨hxy, fun j => ?_⟩
          by_cases hj : x j = y j
          · exact Or.inl hj
          · right
            refine ⟨hj, fun hpow => ?_⟩
            rcases hadj.2 j with heq | hcomp
            · exact hj (funext fun i => congrArg Prod.fst (congrFun heq i))
            · apply hcomp.2
              refine ⟨fun heq => hj (funext fun i => congrArg Prod.fst (congrFun heq i)), fun i => ?_⟩
              rcases hpow.2 i with hxi | hG
              · by_cases hci : cx j i = cy j i
                · exact Or.inl (Prod.ext hxi hci)
                · exact Or.inr (Or.inr ⟨hxi, hci⟩)
              · exact Or.inr (Or.inl hG)
      have hcard_T : S.card * m ^ (n * k) ≤ (strongPower (strongPower (lexProd petersenGraph m) n)ᶜ k).indepNum := by
        calc
          S.card * m ^ (n * k) = S.card * (m ^ n) ^ k := by rw [pow_mul]
          _ = (S ×ˢ (Finset.univ : Finset (Fin k → Fin n → Fin m))).card := by
              simp [Finset.card_product]
          _ = T.card := (Finset.card_image_of_injective _ hemb_inj).symm
          _ ≤ (strongPower (strongPower (lexProd petersenGraph m) n)ᶜ k).indepNum :=
              hT_ind.card_le_indepNum
      have hsup : ((strongPower (strongPower (lexProd petersenGraph m) n)ᶜ k).indepNum : ℝ) ≤
          (shannonCapacity (strongPower (lexProd petersenGraph m) n)ᶜ) ^ k := by
        have h := le_ciSup (bddAbove_shannonCapacity_range (strongPower (lexProd petersenGraph m) n)ᶜ) ⟨k, hk⟩
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
        have hpow := pow_le_pow_left₀ (by positivity) h k
        rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (Nat.cast_nonneg _),
            one_div_mul_cancel hk_pos.ne', Real.rpow_one] at hpow
        exact hpow
      have hreal : (S.card : ℝ) * ((m : ℝ) ^ n) ^ k ≤
          (shannonCapacity (strongPower (lexProd petersenGraph m) n)ᶜ) ^ k := by
        have hcast : (S.card : ℝ) * ((m : ℝ) ^ n) ^ k ≤
            ((strongPower (strongPower (lexProd petersenGraph m) n)ᶜ k).indepNum : ℝ) := by
          rw [← pow_mul]
          exact_mod_cast hcard_T
        exact le_trans hcast hsup
      rw [← hS_card, div_pow, le_div_iff₀ (by positivity)]
      exact hreal
    -- Now bound Θ(((P ∘ K_m)^{⊠ n})ᶜ) ≤ (n * B + 1) * (2(m+1))^n via OrderedFit
    have hcert_bound : shannonCapacity (strongPower (lexProd petersenGraph m) n)ᶜ ≤
        ((n * ((m * (4 + 1)) + (m * (4 + 1)) + 1) + 1 : ℕ) : ℝ) * ((2 * (m + 1) : ℕ) : ℝ) ^ n := by
      -- Reuse the same Haemers rank bound on equal total-score blocks as in OrderedFit.auxiliaryFactor_ge
      let B := (m * (4 + 1)) + (m * (4 + 1)) + 1
      let totScore : (Fin n → (Fin 5 ⊕ Fin 5) × Fin m) → Fin (n * B + 1) := fun x =>
        ⟨∑ i : Fin n, (cert.score (x i)).1, by
          have hle : ∑ i : Fin n, (cert.score (x i)).1 ≤ ∑ _i : Fin n, B :=
            Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (cert.score (x i)).2
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
          omega⟩
      let U_n : (Fin n → (Fin 5 ⊕ Fin 5) × Fin m) → Fin (n * B + 1) × (Fin n → Fin (2 * (m + 1))) → ℚ :=
        fun x p => if totScore x = p.1 then ∏ i : Fin n, cert.U (x i) (p.2 i) else 0
      let V_n : (Fin n → (Fin 5 ⊕ Fin 5) × Fin m) → Fin (n * B + 1) × (Fin n → Fin (2 * (m + 1))) → ℚ :=
        fun x p => if totScore x = p.1 then ∏ i : Fin n, cert.V_vec (x i) (p.2 i) else 0
      have hdot_same : ∀ x y : Fin n → (Fin 5 ⊕ Fin 5) × Fin m,
          dotProd (U_n x) (V_n y) =
            if totScore x = totScore y then
              ∏ i : Fin n, dotProd (cert.U (x i)) (cert.V_vec (y i))
            else 0 := by
        intro x y
        unfold dotProd
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (totScore x)]
        · by_cases hxy : totScore x = totScore y
          · simp only [hxy, ↓reduceIte]
            have hinner : ∀ f : Fin n → Fin (2 * (m + 1)),
                U_n x (totScore y, f) * V_n y (totScore y, f) =
                  ∏ i : Fin n, (cert.U (x i) (f i) * cert.V_vec (y i) (f i)) := by
              intro f
              simp only [U_n, V_n, ↓reduceIte, hxy, Finset.prod_mul_distrib]
            rw [Finset.sum_congr rfl fun f _ => hinner f, Fintype.prod_sum]
          · simp [hxy]
            refine Finset.sum_eq_zero fun f _ => ?_
            simp [V_n, Ne.symm hxy]
        · intro b _ hb
          refine Finset.sum_eq_zero fun f _ => ?_
          simp [U_n, Ne.symm hb]
        · simp
      have hle := haemers_shannonCapacity_le (strongPower (lexProd petersenGraph m) n)ᶜ U_n V_n
        (by
          intro x
          rw [hdot_same x x]
          simp only [↓reduceIte]
          exact Finset.prod_ne_zero_iff.mpr fun i _ => cert.diag (x i))
        (by
          intro x y hne hnadj
          rw [hdot_same x y]
          split_ifs with hsc
          · have hadj : (strongPower (lexProd petersenGraph m) n).Adj x y := by
              by_contra h
              exact hnadj ⟨hne, h⟩
            have hex : ∃ i, (lexProd petersenGraph m).Adj (x i) (y i) ∧
                (cert.score (y i)).1 ≤ (cert.score (x i)).1 := by
              by_contra hall
              push Not at hall
              have hle_all : ∀ i, (cert.score (x i)).1 ≤ (cert.score (y i)).1 := by
                intro i
                rcases hadj.2 i with heq | hG
                · rw [heq]
                · exact le_of_lt (hall i hG)
              have hex_ne : ∃ i, x i ≠ y i := by
                by_contra h
                push Not at h
                exact hne (funext h)
              rcases hex_ne with ⟨i₀, hi₀⟩
              have hi₀_adj := (hadj.2 i₀).resolve_left hi₀
              have hlt : ∑ i : Fin n, (cert.score (x i)).1 < ∑ i : Fin n, (cert.score (y i)).1 :=
                Finset.sum_lt_sum (fun i _ => hle_all i) ⟨i₀, Finset.mem_univ i₀, hall i₀ hi₀_adj⟩
              have hsc_val : ∑ i : Fin n, (cert.score (x i)).1 = ∑ i : Fin n, (cert.score (y i)).1 :=
                congrArg Fin.val hsc
              omega
            rcases hex with ⟨i, hG, hsc_i⟩
            exact Finset.prod_eq_zero (Finset.mem_univ i) (cert.adj_zero (x i) (y i) hG hsc_i)
          · rfl)
      simpa [B, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using hle
    -- Combine hblow and hcert_bound, divide by m^n, and take n-th root
    have hcomb := le_trans hblow hcert_bound
    have hdiv : shannonCapacity (strongPower petersenGraph n)ᶜ ≤
        ((n * ((m * (4 + 1)) + (m * (4 + 1)) + 1) + 1 : ℕ) : ℝ) * (2 + 2 / (m : ℝ)) ^ n := by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
      have hfrac : ((2 * (m + 1) : ℕ) : ℝ) / (m : ℝ) = 2 + 2 / (m : ℝ) := by
        push_cast; field_simp [hm_ne]
      rw [← hfrac, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hroot := Real.rpow_le_rpow (le_of_lt (shannonCapacity_pos _)) hdiv (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (2 + 2 / (m : ℝ)) n,
        ← Real.rpow_mul (by positivity), mul_one_div_cancel hn_pos.ne', Real.rpow_one] at hroot
    exact hroot
  -- Finish via Metric.tendsto_atTop
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick m large enough that 2 / m < ε / 2
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (4 / ε)
  have hm_pos : 0 < m := by
    by_contra h0
    have : m = 0 := by omega
    subst this
    have : (0 : ℝ) < 4 / ε := by positivity
    linarith
  obtain ⟨B, hB⟩ := hupper_m m hm_pos
  have h2m : 2 / (m : ℝ) < ε / 2 := by
    have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    rw [div_lt_iff₀ hm_r]
    have h1 : 4 < (m : ℝ) * ε := by
      have := (div_lt_iff₀ hε).mp hm_gt
      linarith
    linarith
  -- Let ((n * B + 1)^{1/n}) → 1, so eventually ((n * B + 1)^{1/n}) * (2 + 2/m) < 2 + ε
  have htend_B : Filter.Tendsto (fun n : ℕ => ((n * B + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (n : ℝ)))
      Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) * (B + 1 : ℝ)) ^ ((1 : ℝ) / (n : ℝ)))
        Filter.atTop (nhds 1) := by
      have hBp : (0 : ℝ) < (B + 1 : ℝ) := by positivity
      have ha : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) Filter.atTop (nhds 1) :=
        tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
      have hb : Filter.Tendsto (fun n : ℕ => ((B + 1 : ℝ)) ^ ((1 : ℝ) / (n : ℝ))) Filter.atTop (nhds 1) := by
        have hzero : Filter.Tendsto (fun n : ℕ => Real.log (B + 1 : ℝ) * ((1 : ℝ) / (n : ℝ)))
            Filter.atTop (nhds 0) := by
          have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
          simpa using hinv.const_mul (Real.log (B + 1 : ℝ))
        have hexp : Filter.Tendsto (fun n : ℕ => Real.exp (Real.log (B + 1 : ℝ) * ((1 : ℝ) / (n : ℝ))))
            Filter.atTop (nhds 1) := by
          have := Real.continuous_exp.continuousAt.tendsto.comp hzero
          simpa [Function.comp_def, Real.exp_zero] using this
        refine hexp.congr fun n => ?_
        rw [Real.rpow_def_of_pos hBp]
      have hmul := ha.mul hb
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with n hn
      rw [Real.mul_rpow (Nat.cast_nonneg n) (le_of_lt hBp)]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop 0] with n hn
      exact Real.one_le_rpow (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)) (by positivity)
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hle : ((n * B + 1 : ℕ) : ℝ) ≤ (n : ℝ) * (B + 1 : ℝ) := by
        push_cast
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      exact Real.rpow_le_rpow (by positivity) hle (by positivity)
  have htend_prod : Filter.Tendsto
      (fun n : ℕ => ((n * B + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (n : ℝ)) * (2 + 2 / (m : ℝ)))
      Filter.atTop (nhds (2 + 2 / (m : ℝ))) := by
    simpa using htend_B.mul_const (2 + 2 / (m : ℝ))
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ((n * B + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (n : ℝ)) * (2 + 2 / (m : ℝ)) < 2 + ε :=
    htend_prod.eventually (Iio_mem_nhds (by linarith))
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 0 < n := by omega
  have hlo := hlower n hn1
  have hhi := lt_of_le_of_lt (hB n hn1) (hN n (le_trans (le_max_left N 1) hn))
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end PetersenGraph

section FlowerSnarks

/-- The Flower snark `J_{2k+1}` on `Fin (2 * k + 1) × Fin 4`:
- `(i, 0) = a_i`, `(i, 1) = b_i`, `(i, 2) = c_i`, `(i, 3) = d_i`;
- Star at `b_i`: `(i, 1)` adjacent to `(i, 0)`, `(i, 2)`, `(i, 3)`;
- Outer cycle on `a_i`: `(i, 0)` adjacent to `((i + 1) % (2k + 1), 0)`;
- Twisted `(4k + 2)`-cycle on `c_i, d_i`: for `i < 2k`, `(i, 2) ~ (i + 1, 2)` and
  `(i, 3) ~ (i + 1, 3)`; at the wrap `2k → 0`, `(2k, 2) ~ (0, 3)` and `(2k, 3) ~ (0, 2)`. -/
def flowerSnark (k : ℕ) : SimpleGraph (Fin (2 * k + 1) × Fin 4) where
  Adj x y :=
    -- Star edges at b_i
    (x.1 = y.1 ∧ ((x.2 = 1 ∧ y.2 ≠ 1) ∨ (y.2 = 1 ∧ x.2 ≠ 1))) ∨
    -- a-cycle edges
    (x.2 = 0 ∧ y.2 = 0 ∧ x.1 ≠ y.1 ∧
      ((x.1.1 + 1) % (2 * k + 1) = y.1.1 ∨ (y.1.1 + 1) % (2 * k + 1) = x.1.1)) ∨
    -- Non-wrap c-edges and d-edges
    ((x.2 = 2 ∨ x.2 = 3) ∧ y.2 = x.2 ∧
      ((x.1.1 + 1 = y.1.1) ∨ (y.1.1 + 1 = x.1.1))) ∨
    -- Twisted wrap edges (2k, 2) ~ (0, 3) and (2k, 3) ~ (0, 2)
    ((x.1.1 = 2 * k ∧ y.1.1 = 0 ∧ ((x.2 = 2 ∧ y.2 = 3) ∨ (x.2 = 3 ∧ y.2 = 2))) ∨
     (y.1.1 = 2 * k ∧ x.1.1 = 0 ∧ ((y.2 = 2 ∧ x.2 = 3) ∨ (y.2 = 3 ∧ x.2 = 2))))
  symm := ⟨by
    intro x y h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ | (h | h)
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr (Or.inl ⟨h2, h1, h3.symm, h4.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by rw [h2]; exact h1, h2.symm, h3.symm⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
  loopless := ⟨by
    intro x h
    rcases h with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, _, hne, _⟩ | ⟨_, _, h1 | h1⟩ | (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩)
    · exact h2 h1
    · exact h2 h1
    · exact hne rfl
    · omega
    · omega
    · omega
    · omega⟩

/-- Helper index in `Fin 5` for the outer 5-cycle walk used in `flowerSnarkHomPetersen`:
`0 ↦ 0, 1 ↦ 1, 2 ↦ 2, (≥3 odd) ↦ 3, (≥4 even) ↦ 4`. -/
private def flowerWalkIdx (i : ℕ) : Fin 5 :=
  if i = 0 then 0
  else if i = 1 then 1
  else if i = 2 then 2
  else if i % 2 = 1 then 3
  else 4

private lemma flowerWalkIdx_step (k : ℕ) (hk : 2 ≤ k) (i j : ℕ) (hi : i < 2 * k + 1)
    (hj : j < 2 * k + 1) (h : (i + 1) % (2 * k + 1) = j) :
    (stepGraph 5 1).Adj (flowerWalkIdx i) (flowerWalkIdx j) := by
  by_cases hlt : i + 1 < 2 * k + 1
  · rw [Nat.mod_eq_of_lt hlt] at h
    subst h
    have hcase : i = 0 ∨ i = 1 ∨ i = 2 ∨ (3 ≤ i ∧ i % 2 = 1) ∨ (4 ≤ i ∧ i % 2 = 0) := by omega
    rcases hcase with rfl | rfl | rfl | ⟨hi3, hi_odd⟩ | ⟨hi4, hi_even⟩
    · simp [flowerWalkIdx, stepGraph]
    · simp [flowerWalkIdx, stepGraph]
    · simp [flowerWalkIdx, stepGraph]
    · have h1 : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i + 1 ≠ 2 ∧ (i + 1) % 2 ≠ 1 := by omega
      simp [flowerWalkIdx, stepGraph, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, hi_odd]
    · have h1 : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i % 2 ≠ 1 ∧ i + 1 ≠ 2 ∧ (i + 1) % 2 = 1 := by omega
      simp [flowerWalkIdx, stepGraph, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2]
  · have hi2k : i = 2 * k := by omega
    rw [hi2k, Nat.mod_self] at h
    subst hi2k; subst h
    have h1 : 2 * k ≠ 0 ∧ 2 * k ≠ 1 ∧ 2 * k ≠ 2 := by omega
    simp [flowerWalkIdx, stepGraph, h1.1, h1.2.1, h1.2.2]

/-- Explicit graph homomorphism `J_{2k+1} →g KG(5, 2)` for every `k ≥ 2`:
maps `a_i, c_i, d_i` to `Sum.inl (flowerWalkIdx i)` on the outer 5-cycle and
`b_i` to its spoke neighbor `Sum.inr (flowerWalkIdx i)`. -/
def flowerSnarkHomPetersen (k : ℕ) (hk : 2 ≤ k) :
    flowerSnark k →g petersenGraph where
  toFun p :=
    if p.2 = 1 then Sum.inr (flowerWalkIdx p.1.1)
    else Sum.inl (flowerWalkIdx p.1.1)
  map_rel' := by
    rintro ⟨⟨i, hi⟩, r⟩ ⟨⟨j, hj⟩, s⟩ hadj
    rcases hadj with ⟨heq, hstar⟩ | ⟨hr0, hs0, _, hcyc⟩ | ⟨hr23, hrs, hstep⟩ | (hwrap | hwrap)
    · have hij : i = j := congrArg Fin.val heq
      subst hij
      rcases hstar with ⟨hr1, hs1⟩ | ⟨hs1, hr1⟩
      · dsimp only at hr1 hs1
        simp [hr1, hs1, petersenGraph, generalizedPetersen]
      · dsimp only at hr1 hs1
        simp [hr1, hs1, petersenGraph, generalizedPetersen]
    · dsimp only at hr0 hs0 hcyc
      have hr1 : r ≠ 1 := by rw [hr0]; decide
      have hs1 : s ≠ 1 := by rw [hs0]; decide
      simp only [hr1, hs1, ↓reduceIte, petersenGraph, generalizedPetersen]
      rcases hcyc with h1 | h2
      · exact flowerWalkIdx_step k hk i j hi hj h1
      · exact (stepGraph 5 1).adj_symm (flowerWalkIdx_step k hk j i hj hi h2)
    · dsimp only at hr23 hrs hstep
      have hr1 : r ≠ 1 := by rcases hr23 with h | h <;> rw [h] <;> decide
      have hs1 : s ≠ 1 := by rw [hrs]; exact hr1
      simp only [hr1, hs1, ↓reduceIte, petersenGraph, generalizedPetersen]
      rcases hstep with h1 | h2
      · exact flowerWalkIdx_step k hk i j hi hj (by rw [Nat.mod_eq_of_lt (by omega)]; exact h1)
      · exact (stepGraph 5 1).adj_symm
          (flowerWalkIdx_step k hk j i hj hi (by rw [Nat.mod_eq_of_lt (by omega)]; exact h2))
    · rcases hwrap with ⟨hi2k, hj0, h23⟩
      dsimp only at hi2k hj0 h23
      have hr1 : r ≠ 1 := by rcases h23 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> decide
      have hs1 : s ≠ 1 := by rcases h23 with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> decide
      simp only [hr1, hs1, ↓reduceIte, petersenGraph, generalizedPetersen]
      exact flowerWalkIdx_step k hk i j hi hj (by rw [hi2k, hj0, Nat.mod_self])
    · rcases hwrap with ⟨hj2k, hi0, h23⟩
      dsimp only at hj2k hi0 h23
      have hr1 : r ≠ 1 := by rcases h23 with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> decide
      have hs1 : s ≠ 1 := by rcases h23 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> decide
      simp only [hr1, hs1, ↓reduceIte, petersenGraph, generalizedPetersen]
      exact (stepGraph 5 1).adj_symm
        (flowerWalkIdx_step k hk j i hj hi (by rw [hj2k, hi0, Nat.mod_self]))

/-- Explicit perfect matching on the Flower snark `J_{2k+1}` (`k ≥ 1`). -/
def flowerSnarkMatching (k : ℕ) (p : Fin (2 * k + 1) × Fin 4) : Fin (2 * k + 1) × Fin 4 :=
  match p.2 with
  | ⟨0, _⟩ => (p.1, 1)
  | ⟨1, _⟩ => (p.1, 0)
  | ⟨2, _⟩ =>
    if h : p.1.1 = 2 * k then (⟨0, by omega⟩, 3)
    else if p.1.1 % 2 = 0 then (⟨p.1.1 + 1, by have := p.1.2; omega⟩, 2)
    else (⟨p.1.1 - 1, by have := p.1.2; omega⟩, 2)
  | ⟨3, _⟩ =>
    if p.1.1 = 0 then (⟨2 * k, by omega⟩, 2)
    else if hodd : p.1.1 % 2 = 1 then (⟨p.1.1 + 1, by have := p.1.2; omega⟩, 3)
    else (⟨p.1.1 - 1, by have := p.1.2; omega⟩, 3)

theorem flowerSnarkMatching_involutive (k : ℕ) (hk : 1 ≤ k) :
    Function.Involutive (flowerSnarkMatching k) := by
  rintro ⟨⟨i, hi⟩, r⟩
  fin_cases r
  · rfl
  · rfl
  · dsimp [flowerSnarkMatching]
    by_cases h2k : i = 2 * k
    · simp [h2k]
    · by_cases hev : i % 2 = 0
      · have h1 : i + 1 ≠ 2 * k := by omega
        have h2 : (i + 1) % 2 ≠ 0 := by omega
        simp [h2k, hev, h1, h2]
      · have h1 : i - 1 ≠ 2 * k := by omega
        have h2 : (i - 1) % 2 = 0 := by omega
        have h3 : i - 1 + 1 = i := by omega
        simp [h2k, hev, h1, h2, h3]
  · dsimp [flowerSnarkMatching]
    by_cases h0 : i = 0
    · simp [h0]
    · by_cases hodd : i % 2 = 1
      · have h2 : (i + 1) % 2 ≠ 1 := by omega
        simp [h0, hodd, h2]
      · have h1 : i - 1 ≠ 0 := by omega
        have h2 : (i - 1) % 2 = 1 := by omega
        have h3 : i - 1 + 1 = i := by omega
        simp [h0, hodd, h1, h2, h3]

theorem flowerSnarkMatching_adj (k : ℕ) (_hk : 1 ≤ k) (p : Fin (2 * k + 1) × Fin 4) :
    (flowerSnark k).Adj p (flowerSnarkMatching k p) := by
  rcases p with ⟨⟨i, hi⟩, r⟩
  fin_cases r
  · exact Or.inl ⟨rfl, Or.inr ⟨rfl, by simp⟩⟩
  · exact Or.inl ⟨rfl, Or.inl ⟨rfl, by simp [flowerSnarkMatching]⟩⟩
  · dsimp [flowerSnarkMatching]
    by_cases h2k : i = 2 * k
    · simp only [h2k, ↓reduceDIte]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩)))
    · by_cases hev : i % 2 = 0
      · simp only [h2k, hev, ↓reduceDIte, ↓reduceIte]
        exact Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, rfl, Or.inl rfl⟩))
      · simp only [h2k, hev, ↓reduceDIte, ↓reduceIte]
        exact Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, rfl, Or.inr (by dsimp; omega)⟩))
  · dsimp [flowerSnarkMatching]
    by_cases h0 : i = 0
    · simp only [h0, ↓reduceIte]
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩)))
    · by_cases hodd : i % 2 = 1
      · simp only [h0, hodd, ↓reduceIte, ↓reduceDIte]
        exact Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, rfl, Or.inl rfl⟩))
      · simp only [h0, hodd, ↓reduceIte, ↓reduceDIte]
        exact Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, rfl, Or.inr (by dsimp; omega)⟩))

/-- **Theorem (All Flower Snarks `J_{2k+1}`, `k ≥ 2`)**:
Every Flower snark `J_{2k+1}` (`k ≥ 2`) satisfies
`Λ(J_{2k+1}) = 2 * (2 * k + 1) = α_f(J_{2k+1})`. -/
theorem flowerSnark_auxiliaryFactor_eq (k : ℕ) (hk : 2 ≤ k) :
    auxiliaryFactor (flowerSnark k) = 2 * (2 * (k : ℝ) + 1) := by
  have : Nonempty (Fin (2 * k + 1) × Fin 4) := ⟨(⟨0, by omega⟩, 0)⟩
  have h := auxiliaryFactor_eq_half_of_hom_matchingSplit_perfectMatching
    (flowerSnarkHomPetersen k hk)
    (generalizedPetersen_matchingSplitCert 5 2 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega))
    (flowerSnarkMatching k)
    (flowerSnarkMatching_involutive k (by omega))
    (flowerSnarkMatching_adj k (by omega))
  rw [h]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat]
  ring

end FlowerSnarks

end TruthMines.ShannonCapacityComputability
