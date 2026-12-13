/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.NonOverlappingCodes.Basic

/-!
# Exact Half-Horizon Bilinear Duality and Backward Dynamic Programming

In any `FeasibleProfile q n` (`n ≥ 4`), let `h = ⌊n / 2⌋`. Because every convolution sum
`∑_{i = 1}^{m - 1} l_i r_{m - i}` at levels `m ≤ n` satisfies `m ≤ 2h + 1`, no product `l_i * r_j`
with `i + j ≤ n` can ever have both `i > h` and `j > h`. Consequently, once the half-horizon prefix
`(l_1, …, l_h, r_1, …, r_h)` is fixed, all post-horizon decisions `(l_{h+1}, …, l_{n-1})` enter the
code size `F.size` purely linearly and decouple backwards from level `n - 1` down to level `h + 1`.

This module proves:

1. **Exact Half-Horizon Upper Bound (`profile_size_le_halfHorizonDP`)**:
   every `F : FeasibleProfile q n` (`n ≥ 4`) satisfies
   `F.size ≤ halfHorizonDP n F.l F.r`.
2. **Exact Half-Horizon Realization (`exists_profile_eq_halfHorizonDP`)**:
   every valid half-horizon prefix `(l, r)` (`ValidHalfPrefix q n l r`, `n ≥ 4`) admits an explicit
   greedy completion `completeHalfPrefix n l r` into a full `FeasibleProfile q n` whose `.size`
   equals `halfHorizonDP n l r`.
3. **Pure-Kernel Soundness of Concave Quadratic & Adaptive Bisection Verifiers (`n = 9, 10`)**:
   sound integer concave-quadratic maximizer `maxQuadRange` and adaptive box upper-bound verifiers
   certifying `F.size ≤ M` for all profiles at block lengths `n = 9` and `n = 10`.
-/

namespace TruthMines.NonOverlappingCodes

open scoped BigOperators

/-! ### 1. Half-Horizon Backward Dynamic Programming Table and Duality Identity -/

/-- Primitive-recursive table computing backward dynamic programming weights `W(0), …, W(s)`. -/
def halfHorizonTable (l r : ℕ → ℕ) : ℕ → (ℕ → ℕ)
  | 0 => fun _ => 1
  | s + 1 =>
      let prev := halfHorizonTable l r s
      let cl := ∑ d ∈ Finset.Icc 1 (s + 1), prev (s + 1 - d) * r d
      let cr := ∑ d ∈ Finset.Icc 1 (s + 1), prev (s + 1 - d) * l d
      fun u => if u = s + 1 then max cl cr else prev u

/-- Backward sensitivity weight `W(u)` at distance `u = n - m` from the top level `n`. -/
def halfHorizonWeight (l r : ℕ → ℕ) (u : ℕ) : ℕ :=
  halfHorizonTable l r u u

private lemma halfHorizonTable_eq_of_le (l r : ℕ → ℕ) :
    ∀ {s u : ℕ}, u ≤ s → halfHorizonTable l r s u = halfHorizonWeight l r u
  | 0, u, hu => by
      have hu0 : u = 0 := by omega
      subst hu0; rfl
  | s + 1, u, hu => by
      by_cases heq : u = s + 1
      · subst heq; rfl
      · have hle : u ≤ s := by omega
        dsimp [halfHorizonTable]
        simp only [heq, ↓reduceIte]
        exact halfHorizonTable_eq_of_le l r hle

@[simp]
lemma halfHorizonWeight_zero (l r : ℕ → ℕ) : halfHorizonWeight l r 0 = 1 := rfl

/-- Left branch weight `C_L(u) = ∑_{d = 1}^u W(u - d) r_d` for `u ≥ 1`. -/
def halfHorizonBranchL (l r : ℕ → ℕ) (u : ℕ) : ℕ :=
  ∑ d ∈ Finset.Icc 1 u, halfHorizonWeight l r (u - d) * r d

/-- Right branch weight `C_R(u) = ∑_{d = 1}^u W(u - d) l_d` for `u ≥ 1`. -/
def halfHorizonBranchR (l r : ℕ → ℕ) (u : ℕ) : ℕ :=
  ∑ d ∈ Finset.Icc 1 u, halfHorizonWeight l r (u - d) * l d

lemma halfHorizonWeight_succ (l r : ℕ → ℕ) (s : ℕ) :
    halfHorizonWeight l r (s + 1) =
      max (halfHorizonBranchL l r (s + 1)) (halfHorizonBranchR l r (s + 1)) := by
  unfold halfHorizonWeight halfHorizonTable halfHorizonBranchL halfHorizonBranchR
  dsimp only
  simp only [↓reduceIte]
  congr 1
  · apply Finset.sum_congr rfl
    intro d hd
    rcases Finset.mem_Icc.mp hd with ⟨hd1, _⟩
    rw [halfHorizonTable_eq_of_le l r (by omega)]
  · apply Finset.sum_congr rfl
    intro d hd
    rcases Finset.mem_Icc.mp hd with ⟨hd1, _⟩
    rw [halfHorizonTable_eq_of_le l r (by omega)]

lemma halfHorizonWeight_pos (l r : ℕ → ℕ) (hq : 1 ≤ l 1) :
    ∀ u : ℕ, 1 ≤ halfHorizonWeight l r u
  | 0 => le_refl 1
  | s + 1 => by
      rw [halfHorizonWeight_succ]
      refine le_trans ?_ (Nat.le_max_right _ _)
      unfold halfHorizonBranchR
      have hmem : 1 ∈ Finset.Icc 1 (s + 1) := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
      have hprev := halfHorizonWeight_pos l r hq s
      have hterm : 1 ≤ halfHorizonWeight l r (s + 1 - 1) * l 1 := by
        rw [Nat.add_sub_cancel]
        simpa using Nat.mul_le_mul hprev hq
      exact hterm.trans (Finset.single_le_sum
        (f := fun d => halfHorizonWeight l r (s + 1 - d) * l d)
        (fun _ _ => Nat.zero_le _) hmem)

/-- Base convolution input at level `m > ⌊n / 2⌋` coming purely from pairs `(i, m - i)` with
both `i ≤ ⌊n / 2⌋` and `m - i ≤ ⌊n / 2⌋`. -/
def halfHorizonBase (n : ℕ) (l r : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc (m - n / 2) (min (n / 2) (m - 1)), l i * r (m - i)

/-- Exact Half-Horizon Backward Dynamic Programming functional `halfHorizonDP n l r`, depending
only on the half-horizon prefix `(l_1, …, l_{⌊n/2⌋}, r_1, …, r_{⌊n/2⌋})`. -/
def halfHorizonDP (n : ℕ) (l r : ℕ → ℕ) : ℕ :=
  ∑ m ∈ Finset.Icc (n / 2 + 1) n, halfHorizonWeight l r (n - m) * halfHorizonBase n l r m

private lemma conv_split_halfHorizon {n m : ℕ} (hn : 4 ≤ n)
    (hm_lo : n / 2 + 1 ≤ m) (hm_hi : m ≤ n) (l r : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 1 (m - 1), l i * r (m - i) =
      halfHorizonBase n l r m +
      (∑ j ∈ Finset.Icc (n / 2 + 1) (m - 1), l j * r (m - j)) +
      (∑ j ∈ Finset.Icc (n / 2 + 1) (m - 1), l (m - j) * r j) := by
  set h : ℕ := n / 2
  let S1 : Finset ℕ := Finset.Icc 1 (m - (h + 1))
  let S2 : Finset ℕ := Finset.Icc (m - h) (min h (m - 1))
  let S3 : Finset ℕ := Finset.Icc (h + 1) (m - 1)
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    rcases Finset.mem_Icc.mp hi1 with ⟨_, h1⟩
    rcases Finset.mem_Icc.mp hi2 with ⟨h2, _⟩
    omega
  have hd12_3 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]; intro i hi12 hi3
    rcases Finset.mem_Icc.mp hi3 with ⟨h3, _⟩
    rcases Finset.mem_union.mp hi12 with hi1 | hi2
    · rcases Finset.mem_Icc.mp hi1 with ⟨_, h1⟩; dsimp [h] at *; omega
    · rcases Finset.mem_Icc.mp hi2 with ⟨_, h2⟩; omega
  have hunion : (S1 ∪ S2) ∪ S3 = Finset.Icc 1 (m - 1) := by
    ext i
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_Icc]
    dsimp [h] at *
    omega
  rw [← hunion, Finset.sum_union hd12_3, Finset.sum_union hd12]
  have hS1_eq : ∑ i ∈ S1, l i * r (m - i) =
      ∑ j ∈ S3, l (m - j) * r j := by
    refine Finset.sum_bij (fun i _ => m - i) ?_ ?_ ?_ ?_
    · intro i hi; rcases Finset.mem_Icc.mp hi with ⟨h1, h2⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i1 hi1 i2 hi2 heq
      rcases Finset.mem_Icc.mp hi1 with ⟨_, h1⟩
      rcases Finset.mem_Icc.mp hi2 with ⟨_, h2⟩
      omega
    · intro j hj; rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
      exact ⟨m - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi; rcases Finset.mem_Icc.mp hi with ⟨_, h1⟩
      rw [show m - (m - i) = i by omega]
  rw [hS1_eq]
  unfold halfHorizonBase
  dsimp [S2, S3, h]
  ring

/-- **Exact Half-Horizon Bilinear Duality Identity**:
for every `F : FeasibleProfile q n` (`n ≥ 4`), `halfHorizonDP n F.l F.r` equals `F.size` plus the
sum of post-horizon complementary-slackness deficits at levels `⌊n/2⌋ + 1 ≤ j ≤ n - 1`. -/
theorem halfHorizon_duality_identity {q n : ℕ} (hn : 4 ≤ n) (F : FeasibleProfile q n) :
    F.size +
      ∑ j ∈ Finset.Icc (n / 2 + 1) (n - 1),
        ((halfHorizonWeight F.l F.r (n - j) - halfHorizonBranchL F.l F.r (n - j)) * F.l j +
         (halfHorizonWeight F.l F.r (n - j) - halfHorizonBranchR F.l F.r (n - j)) * F.r j) =
    halfHorizonDP n F.l F.r := by
  set h : ℕ := n / 2
  set W : ℕ → ℕ := halfHorizonWeight F.l F.r
  -- Evaluate `∑_{m = h+1}^n W(n - m) * conv_m` in two ways:
  let conv (m : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 (m - 1), F.l i * F.r (m - i)
  have hLHS : ∑ m ∈ Finset.Icc (h + 1) n, W (n - m) * conv m =
      F.size + ∑ j ∈ Finset.Icc (h + 1) (n - 1), W (n - j) * (F.l j + F.r j) := by
    have hsplit : Finset.Icc (h + 1) n = insert n (Finset.Icc (h + 1) (n - 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; dsimp [h]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega)]
    have htop : W (n - n) * conv n = F.size := by
      rw [Nat.sub_self]
      change halfHorizonWeight F.l F.r 0 * F.size = F.size
      rw [halfHorizonWeight_zero, Nat.one_mul]
    rw [htop]; congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj_lo, hj_hi⟩
    dsimp [conv]
    rw [← F.level_step j (by dsimp [h] at hj_lo; omega) hj_hi]
  have hRHS : ∑ m ∈ Finset.Icc (h + 1) n, W (n - m) * conv m =
      halfHorizonDP n F.l F.r +
      ∑ j ∈ Finset.Icc (h + 1) (n - 1),
        (halfHorizonBranchL F.l F.r (n - j) * F.l j +
         halfHorizonBranchR F.l F.r (n - j) * F.r j) := by
    have hpt : ∑ m ∈ Finset.Icc (h + 1) n, W (n - m) * conv m =
        (∑ m ∈ Finset.Icc (h + 1) n, W (n - m) * halfHorizonBase n F.l F.r m) +
        (∑ m ∈ Finset.Icc (h + 1) n,
          ∑ j ∈ Finset.Icc (h + 1) (m - 1),
            W (n - m) * (F.l j * F.r (m - j) + F.l (m - j) * F.r j)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨hm_lo, hm_hi⟩
      dsimp [conv]
      rw [conv_split_halfHorizon hn (by dsimp [h] at hm_lo; exact hm_lo) hm_hi F.l F.r]
      rw [Nat.mul_add, Nat.mul_add, Finset.mul_sum, Finset.mul_sum, add_assoc,
        ← Finset.sum_add_distrib]
      apply congrArg (W (n - m) * halfHorizonBase n F.l F.r m + ·)
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← Nat.mul_add]
    rw [hpt]
    change halfHorizonDP n F.l F.r + _ = _
    congr 1
    -- Swap outer sum `m ∈ [h+1, n]` and inner sum `j ∈ [h+1, m-1]` to `j ∈ [h+1, n-1]`, `m ∈ [j+1, n]`
    let f (m j : ℕ) : ℕ := W (n - m) * (F.l j * F.r (m - j) + F.l (m - j) * F.r j)
    have hswap : ∑ m ∈ Finset.Icc (h + 1) n, ∑ j ∈ Finset.Icc (h + 1) (m - 1), f m j =
        ∑ j ∈ Finset.Icc (h + 1) (n - 1), ∑ m ∈ Finset.Icc (j + 1) n, f m j := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · rintro ⟨m, j⟩ hp
        rcases Finset.mem_sigma.mp hp with ⟨hm, hj⟩
        dsimp only at hm hj
        rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
        rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
        have h1 : j ≤ n - 1 := by omega
        have h2 : j + 1 ≤ m := by omega
        rw [Finset.mem_sigma]
        exact ⟨Finset.mem_Icc.mpr ⟨hj1, h1⟩, Finset.mem_Icc.mpr ⟨h2, hm2⟩⟩
      · rintro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq ⊢
        exact ⟨heq.2, heq.1⟩
      · rintro ⟨j, m⟩ hq_p
        rcases Finset.mem_sigma.mp hq_p with ⟨hj, hm⟩
        dsimp only at hj hm
        rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
        rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
        have h1 : h + 1 ≤ m := by omega
        have h2 : j ≤ m - 1 := by omega
        refine ⟨⟨m, j⟩, ?_, rfl⟩
        rw [Finset.mem_sigma]
        exact ⟨Finset.mem_Icc.mpr ⟨h1, hm2⟩, Finset.mem_Icc.mpr ⟨hj1, h2⟩⟩
      · intro _ _; rfl
    rw [hswap]
    apply Finset.sum_congr rfl
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj_lo, hj_hi⟩
    -- Reindex `m ∈ [j+1, n]` via `d = m - j ∈ [1, n - j]`
    have hreidx : ∑ m ∈ Finset.Icc (j + 1) n, f m j =
        ∑ d ∈ Finset.Icc 1 (n - j),
          (W (n - j - d) * F.r d * F.l j + W (n - j - d) * F.l d * F.r j) := by
      refine Finset.sum_bij (fun m _ => m - j) ?_ ?_ ?_ ?_
      · intro m hm; rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro m1 hm1 m2 hm2 heq
        rcases Finset.mem_Icc.mp hm1 with ⟨h1, _⟩
        rcases Finset.mem_Icc.mp hm2 with ⟨h2, _⟩
        omega
      · intro d hd; rcases Finset.mem_Icc.mp hd with ⟨h1, h2⟩
        exact ⟨j + d, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm; rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
        dsimp [f]
        have hsub : n - m = n - j - (m - j) := by omega
        rw [hsub]; ring
    rw [hreidx, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    rfl
  -- Combine `hLHS` and `hRHS`:
  have hcomb : F.size + ∑ j ∈ Finset.Icc (h + 1) (n - 1), W (n - j) * (F.l j + F.r j) =
      halfHorizonDP n F.l F.r +
      ∑ j ∈ Finset.Icc (h + 1) (n - 1),
        (halfHorizonBranchL F.l F.r (n - j) * F.l j +
         halfHorizonBranchR F.l F.r (n - j) * F.r j) := hLHS.symm.trans hRHS
  -- Show each `W(n - j) * (l_j + r_j)` splits into `(W - cL)*l_j + (W - cR)*r_j + (cL*l_j + cR*r_j)`:
  have hsplit_def : ∑ j ∈ Finset.Icc (h + 1) (n - 1), W (n - j) * (F.l j + F.r j) =
      (∑ j ∈ Finset.Icc (h + 1) (n - 1),
        ((W (n - j) - halfHorizonBranchL F.l F.r (n - j)) * F.l j +
         (W (n - j) - halfHorizonBranchR F.l F.r (n - j)) * F.r j)) +
      (∑ j ∈ Finset.Icc (h + 1) (n - 1),
        (halfHorizonBranchL F.l F.r (n - j) * F.l j +
         halfHorizonBranchR F.l F.r (n - j) * F.r j)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨_, hj_hi⟩
    obtain ⟨s, hs⟩ : ∃ s, n - j = s + 1 := ⟨n - j - 1, by omega⟩
    have hW_max : W (n - j) =
        max (halfHorizonBranchL F.l F.r (n - j)) (halfHorizonBranchR F.l F.r (n - j)) := by
      dsimp [W]; rw [hs, halfHorizonWeight_succ]
    have hleL : halfHorizonBranchL F.l F.r (n - j) ≤ W (n - j) := by
      rw [hW_max]; exact Nat.le_max_left _ _
    have hleR : halfHorizonBranchR F.l F.r (n - j) ≤ W (n - j) := by
      rw [hW_max]; exact Nat.le_max_right _ _
    calc
      W (n - j) * (F.l j + F.r j)
        = W (n - j) * F.l j + W (n - j) * F.r j := Nat.mul_add _ _ _
      _ = ((W (n - j) - halfHorizonBranchL F.l F.r (n - j)) +
            halfHorizonBranchL F.l F.r (n - j)) * F.l j +
          ((W (n - j) - halfHorizonBranchR F.l F.r (n - j)) +
            halfHorizonBranchR F.l F.r (n - j)) * F.r j := by
            rw [Nat.sub_add_cancel hleL, Nat.sub_add_cancel hleR]
      _ = ((W (n - j) - halfHorizonBranchL F.l F.r (n - j)) * F.l j +
           (W (n - j) - halfHorizonBranchR F.l F.r (n - j)) * F.r j) +
          (halfHorizonBranchL F.l F.r (n - j) * F.l j +
           halfHorizonBranchR F.l F.r (n - j) * F.r j) := by ring
  rw [hsplit_def] at hcomb
  omega

/-- **Exact Half-Horizon Upper Bound**:
every `F : FeasibleProfile q n` (`n ≥ 4`) satisfies `F.size ≤ halfHorizonDP n F.l F.r`. -/
theorem profile_size_le_halfHorizonDP {q n : ℕ} (hn : 4 ≤ n) (F : FeasibleProfile q n) :
    F.size ≤ halfHorizonDP n F.l F.r := by
  have hid := halfHorizon_duality_identity hn F
  omega

/-! ### 2. Exact Half-Horizon Greedy Completion (`exists_profile_eq_halfHorizonDP`) -/

/-- A pair `(l, r : ℕ → ℕ)` satisfying the feasible-profile equations up to the half-horizon
`⌊n / 2⌋`. -/
structure ValidHalfPrefix (q n : ℕ) (l r : ℕ → ℕ) : Prop where
  level1_sum : l 1 + r 1 = q
  l1_pos : 0 < l 1
  r1_pos : 0 < r 1
  half_step : ∀ m : ℕ, 2 ≤ m → m ≤ n / 2 →
    l m + r m = ∑ i ∈ Finset.Icc 1 (m - 1), l i * r (m - i)

private lemma halfHorizonTable_congr {l1 r1 l2 r2 : ℕ → ℕ} :
    ∀ {s : ℕ}, (∀ d : ℕ, 1 ≤ d → d ≤ s → l1 d = l2 d ∧ r1 d = r2 d) →
      ∀ {u : ℕ}, u ≤ s → halfHorizonTable l1 r1 s u = halfHorizonTable l2 r2 s u
  | 0, _, u, hu => by
      have hu0 : u = 0 := by omega
      subst hu0; rfl
  | s + 1, hEq, u, hu => by
      have hprev : ∀ v ≤ s, halfHorizonTable l1 r1 s v = halfHorizonTable l2 r2 s v :=
        fun v hv => halfHorizonTable_congr (fun d hd1 hds => hEq d hd1 (by omega)) hv
      dsimp [halfHorizonTable]
      by_cases hus : u = s + 1
      · simp only [hus, ↓reduceIte]
        congr 1
        · apply Finset.sum_congr rfl
          intro d hd; rcases Finset.mem_Icc.mp hd with ⟨hd1, hds1⟩
          rw [hprev _ (by omega), (hEq d hd1 hds1).2]
        · apply Finset.sum_congr rfl
          intro d hd; rcases Finset.mem_Icc.mp hd with ⟨hd1, hds1⟩
          rw [hprev _ (by omega), (hEq d hd1 hds1).1]
      · simp only [hus, ↓reduceIte]
        exact hprev u (by omega)

private lemma halfHorizonWeight_congr {l1 r1 l2 r2 : ℕ → ℕ} {u : ℕ}
    (hEq : ∀ d : ℕ, 1 ≤ d → d ≤ u → l1 d = l2 d ∧ r1 d = r2 d) :
    halfHorizonWeight l1 r1 u = halfHorizonWeight l2 r2 u :=
  halfHorizonTable_congr hEq (le_refl u)

private lemma halfHorizonBranchL_congr {l1 r1 l2 r2 : ℕ → ℕ} {u : ℕ}
    (hEq : ∀ d : ℕ, 1 ≤ d → d ≤ u → l1 d = l2 d ∧ r1 d = r2 d) :
    halfHorizonBranchL l1 r1 u = halfHorizonBranchL l2 r2 u := by
  unfold halfHorizonBranchL
  apply Finset.sum_congr rfl
  intro d hd; rcases Finset.mem_Icc.mp hd with ⟨hd1, hdu⟩
  rw [halfHorizonWeight_congr (fun k hk1 hku => hEq k hk1 (by omega)), (hEq d hd1 hdu).2]

private lemma halfHorizonBranchR_congr {l1 r1 l2 r2 : ℕ → ℕ} {u : ℕ}
    (hEq : ∀ d : ℕ, 1 ≤ d → d ≤ u → l1 d = l2 d ∧ r1 d = r2 d) :
    halfHorizonBranchR l1 r1 u = halfHorizonBranchR l2 r2 u := by
  unfold halfHorizonBranchR
  apply Finset.sum_congr rfl
  intro d hd; rcases Finset.mem_Icc.mp hd with ⟨hd1, hdu⟩
  rw [halfHorizonWeight_congr (fun k hk1 hku => hEq k hk1 (by omega)), (hEq d hd1 hdu).1]

private lemma halfHorizonDP_congr {n : ℕ} (_hn : 4 ≤ n) {l1 r1 l2 r2 : ℕ → ℕ}
    (hEq : ∀ d : ℕ, 1 ≤ d → d ≤ n / 2 → l1 d = l2 d ∧ r1 d = r2 d) :
    halfHorizonDP n l1 r1 = halfHorizonDP n l2 r2 := by
  unfold halfHorizonDP
  apply Finset.sum_congr rfl
  intro m hm; rcases Finset.mem_Icc.mp hm with ⟨hm_lo, hm_hi⟩
  have hnm : n - m ≤ n / 2 := by omega
  rw [halfHorizonWeight_congr (fun d hd1 hdu => hEq d hd1 (hdu.trans hnm))]
  congr 1
  unfold halfHorizonBase
  apply Finset.sum_congr rfl
  intro i hi; rcases Finset.mem_Icc.mp hi with ⟨hi_lo, hi_hi⟩
  have hi1 : 1 ≤ i := by omega
  have hi_half : i ≤ n / 2 := le_trans hi_hi (Nat.min_le_left _ _)
  have hmi1 : 1 ≤ m - i := by
    have : i ≤ m - 1 := le_trans hi_hi (Nat.min_le_right _ _)
    omega
  have hmi_half : m - i ≤ n / 2 := by omega
  rw [(hEq i hi1 hi_half).1, (hEq (m - i) hmi1 hmi_half).2]

/-- Forward greedy post-horizon completion table extending `(l, r)` across levels `> ⌊n / 2⌋`. -/
def completeHalfStep (n : ℕ) (l r : ℕ → ℕ) : ℕ → (ℕ → ℕ) × (ℕ → ℕ)
  | 0 => (l, r)
  | t + 1 =>
      let prev := completeHalfStep n l r t
      let j := n / 2 + 1 + t
      let wj := ∑ i ∈ Finset.Icc 1 (j - 1), prev.1 i * prev.2 (j - i)
      let chooseL := decide (halfHorizonBranchR l r (n - j) ≤ halfHorizonBranchL l r (n - j))
      (fun k => if k = j then (if chooseL then wj else 0) else prev.1 k,
       fun k => if k = j then (if chooseL then 0 else wj) else prev.2 k)

private lemma completeHalfStep_preserve (n : ℕ) (l r : ℕ → ℕ) :
    ∀ {t k : ℕ}, k ≤ n / 2 + t →
      ∀ s : ℕ, t ≤ s →
        (completeHalfStep n l r s).1 k = (completeHalfStep n l r t).1 k ∧
        (completeHalfStep n l r s).2 k = (completeHalfStep n l r t).2 k := by
  intro t k hk s hts
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hts
  induction d with
  | zero => simp
  | succ d ih =>
      have hne : k ≠ n / 2 + 1 + (t + d) := by omega
      dsimp [completeHalfStep]
      simp only [hne, ↓reduceIte]
      exact ih (by omega)

/-- **Exact Half-Horizon Realization**:
every `ValidHalfPrefix q n l r` (`n ≥ 4`) admits an explicit `F : FeasibleProfile q n` agreeing with
`(l, r)` on `1, …, ⌊n / 2⌋` and attaining `F.size = halfHorizonDP n l r`. -/
theorem exists_profile_eq_halfHorizonDP {q n : ℕ} (hn : 4 ≤ n) {l r : ℕ → ℕ}
    (hP : ValidHalfPrefix q n l r) :
    ∃ F : FeasibleProfile q n,
      (∀ i : ℕ, 1 ≤ i → i ≤ n / 2 → F.l i = l i ∧ F.r i = r i) ∧
      F.size = halfHorizonDP n l r := by
  set T : ℕ := n - 1 - n / 2
  set fin := completeHalfStep n l r T
  have hagree_half : ∀ i : ℕ, 1 ≤ i → i ≤ n / 2 → fin.1 i = l i ∧ fin.2 i = r i := by
    intro i _ hi_half
    have h0 := completeHalfStep_preserve n l r (t := 0) (k := i) (by omega) T (Nat.zero_le T)
    simpa [fin, completeHalfStep] using h0
  let F : FeasibleProfile q n :=
    { l := fin.1
      r := fin.2
      level1_sum := by
        rw [(hagree_half 1 (le_refl 1) (by omega)).1, (hagree_half 1 (le_refl 1) (by omega)).2]
        exact hP.level1_sum
      l1_pos := by
        rw [(hagree_half 1 (le_refl 1) (by omega)).1]; exact hP.l1_pos
      r1_pos := by
        rw [(hagree_half 1 (le_refl 1) (by omega)).2]; exact hP.r1_pos
      level_step := by
        intro m hm2 hmn
        by_cases hm_half : m ≤ n / 2
        · rw [(hagree_half m (by omega) hm_half).1, (hagree_half m (by omega) hm_half).2,
            hP.half_step m hm2 hm_half]
          apply Finset.sum_congr rfl
          intro i hi; rcases Finset.mem_Icc.mp hi with ⟨hi1, him⟩
          rw [(hagree_half i hi1 (by omega)).1, (hagree_half (m - i) (by omega) (by omega)).2]
        · set t : ℕ := m - (n / 2 + 1)
          have hm_eq : n / 2 + 1 + t = m := by dsimp [t]; omega
          have ht1_le : t + 1 ≤ T := by dsimp [t, T]; omega
          have hpres_m := completeHalfStep_preserve n l r (t := t + 1) (k := m)
            (by dsimp [t]; omega) T ht1_le
          dsimp [fin]
          rw [hpres_m.1, hpres_m.2]
          dsimp [completeHalfStep]
          rw [hm_eq]; simp only [↓reduceIte]
          have hsum_eq : (∑ i ∈ Finset.Icc 1 (m - 1),
              (completeHalfStep n l r t).1 i * (completeHalfStep n l r t).2 (m - i)) =
              ∑ i ∈ Finset.Icc 1 (m - 1),
                (completeHalfStep n l r T).1 i * (completeHalfStep n l r T).2 (m - i) := by
            apply Finset.sum_congr rfl
            intro i hi; rcases Finset.mem_Icc.mp hi with ⟨hi1, him⟩
            have hp1 := completeHalfStep_preserve n l r (t := t) (k := i)
              (by dsimp [t]; omega) T (by omega)
            have hp2 := completeHalfStep_preserve n l r (t := t) (k := m - i)
              (by dsimp [t]; omega) T (by omega)
            rw [hp1.1, hp2.2]
          rw [hsum_eq]
          by_cases hch :
              decide (halfHorizonBranchR l r (n - m) ≤ halfHorizonBranchL l r (n - m)) = true
          · rw [hch]; simp
          · have hchf :
                decide (halfHorizonBranchR l r (n - m) ≤ halfHorizonBranchL l r (n - m)) = false := by
              cases h : decide (halfHorizonBranchR l r (n - m) ≤ halfHorizonBranchL l r (n - m))
              · rfl
              · exact False.elim (hch h)
            rw [hchf]; simp }
  refine ⟨F, hagree_half, ?_⟩
  have hid := halfHorizon_duality_identity hn F
  have hdp_eq : halfHorizonDP n F.l F.r = halfHorizonDP n l r :=
    halfHorizonDP_congr hn hagree_half
  rw [hdp_eq] at hid
  suffices hdef0 : ∑ j ∈ Finset.Icc (n / 2 + 1) (n - 1),
      ((halfHorizonWeight F.l F.r (n - j) - halfHorizonBranchL F.l F.r (n - j)) * F.l j +
       (halfHorizonWeight F.l F.r (n - j) - halfHorizonBranchR F.l F.r (n - j)) * F.r j) = 0 by
    omega
  apply Finset.sum_eq_zero
  intro j hj
  rcases Finset.mem_Icc.mp hj with ⟨hj_lo, hj_hi⟩
  have hnj_half : n - j ≤ n / 2 := by omega
  have hWL := halfHorizonBranchL_congr (u := n - j)
    (fun d hd1 hdu => hagree_half d hd1 (hdu.trans hnj_half))
  have hWR := halfHorizonBranchR_congr (u := n - j)
    (fun d hd1 hdu => hagree_half d hd1 (hdu.trans hnj_half))
  have hWW : halfHorizonWeight F.l F.r (n - j) =
      max (halfHorizonBranchL l r (n - j)) (halfHorizonBranchR l r (n - j)) := by
    obtain ⟨s, hs⟩ : ∃ s, n - j = s + 1 := ⟨n - j - 1, by omega⟩
    rw [halfHorizonWeight_congr (fun d hd1 hdu => hagree_half d hd1 (hdu.trans hnj_half)),
      hs, halfHorizonWeight_succ, ← hs]
  -- Inspect `F.l j` and `F.r j` from `completeHalfStep`:
  set t : ℕ := j - (n / 2 + 1)
  have hj_eq : n / 2 + 1 + t = j := by dsimp [t]; omega
  have ht1_le : t + 1 ≤ T := by dsimp [t, T]; omega
  have hpres_j := completeHalfStep_preserve n l r (t := t + 1) (k := j)
    (by dsimp [t]; omega) T ht1_le
  have hFlj : F.l j = (completeHalfStep n l r (t + 1)).1 j := hpres_j.1
  have hFrj : F.r j = (completeHalfStep n l r (t + 1)).2 j := hpres_j.2
  rw [hWL, hWR, hWW, hFlj, hFrj]
  dsimp [completeHalfStep]
  rw [hj_eq]; simp only [↓reduceIte]
  by_cases hcmp : halfHorizonBranchR l r (n - j) ≤ halfHorizonBranchL l r (n - j)
  · have hdec : decide (halfHorizonBranchR l r (n - j) ≤ halfHorizonBranchL l r (n - j)) = true :=
      decide_eq_true hcmp
    rw [hdec]; simp [Nat.max_eq_left hcmp]
  · have hcmp' : halfHorizonBranchL l r (n - j) ≤ halfHorizonBranchR l r (n - j) := by omega
    have hdec : decide (halfHorizonBranchR l r (n - j) ≤ halfHorizonBranchL l r (n - j)) = false :=
      decide_eq_false hcmp
    rw [hdec]; simp [Nat.max_eq_right hcmp']

/-! ### 3. Exact Integer Concave-Quadratic Maximizer on `[lo, hi]` -/

/-- Integer quadratic evaluation `A_2 x^2 + A_1 x + A_0`. -/
def evalQuadInt (A2 A1 A0 x : ℤ) : ℤ :=
  A2 * x * x + A1 * x + A0

/-- Exact maximum of a strictly concave integer quadratic `A_2 x^2 + A_1 x + A_0` (`A_2 < 0`)
over all integers `x ∈ [lo, hi]` (`lo ≤ hi`). -/
def maxQuadRange (A2 A1 A0 lo hi : ℤ) : ℤ :=
  let K := -A2
  let x0 := A1 / (2 * K)
  let base := max (evalQuadInt A2 A1 A0 lo) (evalQuadInt A2 A1 A0 hi)
  let b1 := if lo ≤ x0 ∧ x0 ≤ hi then max base (evalQuadInt A2 A1 A0 x0) else base
  if lo ≤ x0 + 1 ∧ x0 + 1 ≤ hi then max b1 (evalQuadInt A2 A1 A0 (x0 + 1)) else b1

lemma le_maxQuadRange {A2 A1 A0 lo hi x : ℤ} (hA2 : A2 < 0) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    evalQuadInt A2 A1 A0 x ≤ maxQuadRange A2 A1 A0 lo hi := by
  unfold maxQuadRange
  dsimp only
  set K : ℤ := -A2
  have hK_pos : 0 < K := by dsimp [K]; omega
  have h2K_pos : 0 < 2 * K := by omega
  set x0 : ℤ := A1 / (2 * K)
  have hdiv := Int.mul_ediv_add_emod A1 (2 * K)
  have hmod0 : 0 ≤ A1 % (2 * K) := Int.emod_nonneg A1 (by omega)
  have hmod1 : A1 % (2 * K) < 2 * K := Int.emod_lt_of_pos A1 h2K_pos
  have hx0_lo : 2 * K * x0 ≤ A1 := by dsimp [x0]; linarith
  have hx0_hi : A1 < 2 * K * (x0 + 1) := by dsimp [x0]; linarith
  set base : ℤ := max (evalQuadInt A2 A1 A0 lo) (evalQuadInt A2 A1 A0 hi)
  set b1 : ℤ := if lo ≤ x0 ∧ x0 ≤ hi then max base (evalQuadInt A2 A1 A0 x0) else base
  set b2 : ℤ :=
    if lo ≤ x0 + 1 ∧ x0 + 1 ≤ hi then max b1 (evalQuadInt A2 A1 A0 (x0 + 1)) else b1
  change evalQuadInt A2 A1 A0 x ≤ b2
  have hbase_le_b1 : base ≤ b1 := by
    dsimp [b1]; split_ifs
    · exact le_max_left _ _
    · exact le_refl _
  have hb1_le_b2 : b1 ≤ b2 := by
    dsimp [b2]; split_ifs
    · exact le_max_left _ _
    · exact le_refl _
  have hlo_le : evalQuadInt A2 A1 A0 lo ≤ b2 :=
    (le_max_left _ _).trans (hbase_le_b1.trans hb1_le_b2)
  have hhi_le : evalQuadInt A2 A1 A0 hi ≤ b2 :=
    (le_max_right _ _).trans (hbase_le_b1.trans hb1_le_b2)
  have hA2_eq : A2 = -K := by dsimp [K]; ring
  by_cases hx_le_x0 : x ≤ x0
  · by_cases hhi_le_x0 : hi ≤ x0
    · -- Concave function increasing up to `x0`, so `f(x) ≤ f(hi)`
      refine le_trans ?_ hhi_le
      unfold evalQuadInt; rw [hA2_eq]
      have hid : (-K * hi * hi + A1 * hi + A0) - (-K * x * x + A1 * x + A0) =
          (hi - x) * (A1 - K * (hi + x)) := by ring
      have hfac_nn : 0 ≤ (hi - x) * (A1 - K * (hi + x)) :=
        mul_nonneg (by linarith) (by nlinarith)
      linarith
    · -- `lo ≤ x ≤ x0 < hi`, so `lo ≤ x0 ≤ hi`
      have hx0_in : lo ≤ x0 ∧ x0 ≤ hi := ⟨by omega, by omega⟩
      have hx0_le_b1 : evalQuadInt A2 A1 A0 x0 ≤ b1 := by
        dsimp [b1]; simp only [hx0_in]; exact le_max_right _ _
      refine le_trans ?_ (hx0_le_b1.trans hb1_le_b2)
      unfold evalQuadInt; rw [hA2_eq]
      have hid : (-K * x0 * x0 + A1 * x0 + A0) - (-K * x * x + A1 * x + A0) =
          (x0 - x) * (A1 - K * (x0 + x)) := by ring
      have hfac_nn : 0 ≤ (x0 - x) * (A1 - K * (x0 + x)) :=
        mul_nonneg (by linarith) (by nlinarith)
      linarith
  · -- `x ≥ x0 + 1`
    have hx_ge : x0 + 1 ≤ x := by omega
    by_cases hx01_le_lo : x0 + 1 ≤ lo
    · -- Concave function decreasing from `x0 + 1` onward, so `f(x) ≤ f(lo)`
      refine le_trans ?_ hlo_le
      unfold evalQuadInt; rw [hA2_eq]
      have hid : (-K * lo * lo + A1 * lo + A0) - (-K * x * x + A1 * x + A0) =
          (x - lo) * (K * (x + lo) - A1) := by ring
      have hfac_nn : 0 ≤ (x - lo) * (K * (x + lo) - A1) :=
        mul_nonneg (by linarith) (by nlinarith)
      linarith
    · -- `lo > x0 + 1` is false, so `lo ≤ x0` and `x0 + 1 ≤ x ≤ hi`
      have hx01_in : lo ≤ x0 + 1 ∧ x0 + 1 ≤ hi := ⟨by omega, by omega⟩
      have hx01_le_b2 : evalQuadInt A2 A1 A0 (x0 + 1) ≤ b2 := by
        dsimp [b2]; simp only [hx01_in]; exact le_max_right _ _
      refine le_trans ?_ hx01_le_b2
      unfold evalQuadInt; rw [hA2_eq]
      have hid : (-K * (x0 + 1) * (x0 + 1) + A1 * (x0 + 1) + A0) - (-K * x * x + A1 * x + A0) =
          (x - (x0 + 1)) * (K * (x + (x0 + 1)) - A1) := by ring
      have hfac_nn : 0 ≤ (x - (x0 + 1)) * (K * (x + (x0 + 1)) - A1) :=
        mul_nonneg (by linarith) (by nlinarith)
      linarith

/-! ### 4. Soundness of the 2D Adaptive Bisection Verifier at `n = 9` -/

/-- Upper bound on `halfHorizonDP 9 F.l F.r` over all feasible profiles `F` with `F.l 1 = a`,
`F.r 1 = b` (`1 ≤ b ≤ a`), `F.l 2 ∈ [lo2, hi2]`, and `F.l 3 ∈ [lo3, hi3]`. -/
def ubBox9 (a b lo2 hi2 lo3 hi3 : ℤ) : ℤ :=
  let w2 := a * b
  let r2_hi := w2 - lo2
  let w3_hi := a * w2 - (a - b) * lo2
  let r3_hi := w3_hi - lo3
  let l2r2_hi := maxQuadRange (-1) w2 0 lo2 hi2
  let w4_hi := a * w3_hi - (a - b) * lo3 + l2r2_hi
  let dp7_hi := max (a * b + r2_hi) (a * a + hi2)
  let dp6_hi := max (dp7_hi * b + a * r2_hi + r3_hi) (dp7_hi * a + a * hi2 + hi3)
  let CR_hi := dp6_hi * b + dp7_hi * r2_hi + a * r3_hi + w4_hi
  let CL_hi := dp6_hi * a + dp7_hi * hi2 + a * hi3
  let B5_0 := a * w4_hi + hi2 * r3_hi + hi3 * r2_hi
  let B5_1 := b - a
  let l3r3_hi := maxQuadRange (-1) w3_hi 0 lo3 hi3
  let R0 := dp6_hi * (hi2 * w4_hi + l3r3_hi) + dp7_hi * (hi3 * w4_hi)
  let R1 := dp6_hi * (r2_hi - hi2) + dp7_hi * (r3_hi - hi3) + a * w4_hi
  let R2 := -a
  let vR := maxQuadRange (R2 - B5_1) (R1 + CR_hi * B5_1 - B5_0) (R0 + CR_hi * B5_0) 0 w4_hi
  let vL := maxQuadRange (R2 + B5_1) (R1 + CL_hi * B5_1 + B5_0) (R0 + CL_hi * B5_0) 0 w4_hi
  max vR vL

private lemma sum_Icc_expand_1_1 (f : ℕ → ℕ) : ∑ i ∈ Finset.Icc 1 1, f i = f 1 := by simp

private lemma sum_Icc_expand_1_2 (f : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 1 2, f i = f 1 + f 2 := by
  have : Finset.Icc 1 2 = {1, 2} := by decide
  rw [this]; simp

private lemma sum_Icc_expand_1_3 (f : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 1 3, f i = f 1 + f 2 + f 3 := by
  have : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [this]; simp; omega

private lemma sum_Icc_expand_1_4 (f : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 1 4, f i = f 1 + f 2 + f 3 + f 4 := by
  have : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [this]; simp; omega

private lemma halfHorizonDP_9_eq (l r : ℕ → ℕ) (hba : r 1 ≤ l 1) :
    let dp7 := max (l 1 * r 1 + r 2) (l 1 * l 1 + l 2)
    let dp6 := max (dp7 * r 1 + l 1 * r 2 + r 3) (dp7 * l 1 + l 1 * l 2 + l 3)
    let dp5 := max (dp6 * r 1 + dp7 * r 2 + l 1 * r 3 + r 4)
                   (dp6 * l 1 + dp7 * l 2 + l 1 * l 3 + l 4)
    halfHorizonDP 9 l r =
      dp5 * (l 1 * r 4 + l 2 * r 3 + l 3 * r 2 + l 4 * r 1) +
      dp6 * (l 2 * r 4 + l 3 * r 3 + l 4 * r 2) +
      dp7 * (l 3 * r 4 + l 4 * r 3) +
      l 1 * (l 4 * r 4) := by
  intro dp7 dp6 dp5
  have hW0 : halfHorizonWeight l r 0 = 1 := rfl
  have hW1 : halfHorizonWeight l r 1 = l 1 := by
    rw [halfHorizonWeight_succ l r 0]
    unfold halfHorizonBranchL halfHorizonBranchR
    rw [sum_Icc_expand_1_1, sum_Icc_expand_1_1]
    simp only [Nat.sub_self, hW0, Nat.one_mul]
    exact Nat.max_eq_right hba
  have hW2 : halfHorizonWeight l r 2 = dp7 := by
    rw [halfHorizonWeight_succ l r 1]
    unfold halfHorizonBranchL halfHorizonBranchR
    rw [sum_Icc_expand_1_2, sum_Icc_expand_1_2]
    simp only [show 2 - 1 = 1 by rfl, Nat.sub_self, hW1, hW0, Nat.one_mul]
    rfl
  have hW3 : halfHorizonWeight l r 3 = dp6 := by
    rw [halfHorizonWeight_succ l r 2]
    unfold halfHorizonBranchL halfHorizonBranchR
    rw [sum_Icc_expand_1_3, sum_Icc_expand_1_3]
    simp only [show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, Nat.sub_self, hW2, hW1, hW0,
      Nat.one_mul]
    rfl
  have hW4 : halfHorizonWeight l r 4 = dp5 := by
    rw [halfHorizonWeight_succ l r 3]
    unfold halfHorizonBranchL halfHorizonBranchR
    rw [sum_Icc_expand_1_4, sum_Icc_expand_1_4]
    simp only [show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl, show 4 - 3 = 1 by rfl,
      Nat.sub_self, hW3, hW2, hW1, hW0, Nat.one_mul]
    rfl
  unfold halfHorizonDP
  have hset : Finset.Icc (9 / 2 + 1) 9 = {5, 6, 7, 8, 9} := by decide
  rw [hset]
  simp only [Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6, 7, 8, 9} : Finset ℕ)),
    Finset.sum_insert (by decide : (6 : ℕ) ∉ ({7, 8, 9} : Finset ℕ)),
    Finset.sum_insert (by decide : (7 : ℕ) ∉ ({8, 9} : Finset ℕ)),
    Finset.sum_insert (by decide : (8 : ℕ) ∉ ({9} : Finset ℕ)),
    Finset.sum_singleton]
  simp only [show 9 - 5 = 4 by rfl, show 9 - 6 = 3 by rfl, show 9 - 7 = 2 by rfl,
    show 9 - 8 = 1 by rfl, Nat.sub_self, hW4, hW3, hW2, hW1, hW0]
  have hb5 : halfHorizonBase 9 l r 5 = l 1 * r 4 + l 2 * r 3 + l 3 * r 2 + l 4 * r 1 := by
    unfold halfHorizonBase
    have : Finset.Icc (5 - 9 / 2) (min (9 / 2) (5 - 1)) = {1, 2, 3, 4} := by decide
    rw [this]; simp; ring
  have hb6 : halfHorizonBase 9 l r 6 = l 2 * r 4 + l 3 * r 3 + l 4 * r 2 := by
    unfold halfHorizonBase
    have : Finset.Icc (6 - 9 / 2) (min (9 / 2) (6 - 1)) = {2, 3, 4} := by decide
    rw [this]; simp; ring
  have hb7 : halfHorizonBase 9 l r 7 = l 3 * r 4 + l 4 * r 3 := by
    unfold halfHorizonBase
    have : Finset.Icc (7 - 9 / 2) (min (9 / 2) (7 - 1)) = {3, 4} := by decide
    rw [this]; simp
  have hb8 : halfHorizonBase 9 l r 8 = l 4 * r 4 := by
    unfold halfHorizonBase
    have : Finset.Icc (8 - 9 / 2) (min (9 / 2) (8 - 1)) = {4} := by decide
    rw [this]; simp
  have hb9 : halfHorizonBase 9 l r 9 = 0 := by
    unfold halfHorizonBase
    have : Finset.Icc (9 - 9 / 2) (min (9 / 2) (9 - 1)) = ∅ := by decide
    rw [this]; simp
  rw [hb5, hb6, hb7, hb8, hb9]
  ring

lemma ubBox9_sound {q : ℕ} (F : FeasibleProfile q 9) (hrl : F.r 1 ≤ F.l 1)
    {lo2 hi2 lo3 hi3 : ℤ}
    (hlo2 : lo2 ≤ (F.l 2 : ℤ)) (hhi2 : (F.l 2 : ℤ) ≤ hi2)
    (hlo3 : lo3 ≤ (F.l 3 : ℤ)) (hhi3 : (F.l 3 : ℤ) ≤ hi3) :
    (F.size : ℤ) ≤ ubBox9 (F.l 1 : ℤ) (F.r 1 : ℤ) lo2 hi2 lo3 hi3 := by
  have hdp := profile_size_le_halfHorizonDP (by decide : 4 ≤ 9) F
  refine le_trans (Int.ofNat_le.mpr hdp) ?_
  rw [halfHorizonDP_9_eq F.l F.r hrl]
  set a : ℤ := (F.l 1 : ℤ)
  set b : ℤ := (F.r 1 : ℤ)
  set l2 : ℤ := (F.l 2 : ℤ)
  set r2 : ℤ := (F.r 2 : ℤ)
  set l3 : ℤ := (F.l 3 : ℤ)
  set r3 : ℤ := (F.r 3 : ℤ)
  set l4 : ℤ := (F.l 4 : ℤ)
  set r4 : ℤ := (F.r 4 : ℤ)
  have hb_pos : 1 ≤ b := by dsimp [b]; exact_mod_cast F.r1_pos
  have hba_Z : b ≤ a := by dsimp [a, b]; exact_mod_cast hrl
  have hl2_nn : 0 ≤ l2 := Nat.cast_nonneg _
  have hr2_nn : 0 ≤ r2 := Nat.cast_nonneg _
  have hl3_nn : 0 ≤ l3 := Nat.cast_nonneg _
  have hr3_nn : 0 ≤ r3 := Nat.cast_nonneg _
  have hl4_nn : 0 ≤ l4 := Nat.cast_nonneg _
  have hr4_nn : 0 ≤ r4 := Nat.cast_nonneg _
  have ha_nn : 0 ≤ a := by linarith
  have hb_nn : 0 ≤ b := by linarith
  have hi2_nn : 0 ≤ hi2 := le_trans hl2_nn hhi2
  have hi3_nn : 0 ≤ hi3 := le_trans hl3_nn hhi3
  have hw2_eq : l2 + r2 = a * b := by
    have h2 := F.level_step 2 (by decide) (by decide)
    rw [sum_Icc_expand_1_1] at h2
    change F.l 2 + F.r 2 = F.l 1 * F.r 1 at h2
    dsimp only [a, b, l2, r2]; exact_mod_cast h2
  have hw3_eq : l3 + r3 = a * r2 + l2 * b := by
    have h3 := F.level_step 3 (by decide) (by decide)
    rw [sum_Icc_expand_1_2] at h3
    change F.l 3 + F.r 3 = F.l 1 * F.r 2 + F.l 2 * F.r 1 at h3
    dsimp only [a, b, l2, r2, l3, r3]; exact_mod_cast h3
  have hw4_eq : l4 + r4 = a * r3 + l2 * r2 + l3 * b := by
    have h4 := F.level_step 4 (by decide) (by decide)
    rw [sum_Icc_expand_1_3] at h4
    change F.l 4 + F.r 4 = F.l 1 * F.r 3 + F.l 2 * F.r 2 + F.l 3 * F.r 1 at h4
    dsimp only [a, b, l2, r2, l3, r3, l4, r4]; exact_mod_cast h4
  unfold ubBox9
  dsimp only
  set w2 : ℤ := a * b
  set r2_hi : ℤ := w2 - lo2
  set w3_hi : ℤ := a * w2 - (a - b) * lo2
  set r3_hi : ℤ := w3_hi - lo3
  set l2r2_hi : ℤ := maxQuadRange (-1) w2 0 lo2 hi2
  set w4_hi : ℤ := a * w3_hi - (a - b) * lo3 + l2r2_hi
  have hr2_le : r2 ≤ r2_hi := by dsimp [r2_hi, w2]; linarith
  have hw3_le : l3 + r3 ≤ w3_hi := by
    dsimp [w3_hi, w2]
    have hsub : a * r2 + l2 * b = a * (a * b) - (a - b) * l2 := by
      have hr2_def : r2 = a * b - l2 := by linarith
      rw [hr2_def]; ring
    rw [hw3_eq, hsub]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hlo2 (by linarith)) _
  have hr3_le : r3 ≤ r3_hi := by dsimp [r3_hi]; linarith
  have hl2r2_le : l2 * r2 ≤ l2r2_hi := by
    have heq : l2 * r2 = evalQuadInt (-1) w2 0 l2 := by
      unfold evalQuadInt; have : r2 = w2 - l2 := by dsimp [w2]; linarith
      rw [this]; ring
    rw [heq]; exact le_maxQuadRange (by omega) hlo2 hhi2
  have hw4_le : l4 + r4 ≤ w4_hi := by
    have h1 : a * (l3 + r3) ≤ a * w3_hi := mul_le_mul_of_nonneg_left hw3_le ha_nn
    have h2 : (a - b) * lo3 ≤ (a - b) * l3 := mul_le_mul_of_nonneg_left hlo3 (by linarith)
    calc
      l4 + r4 = a * (l3 + r3) - (a - b) * l3 + l2 * r2 := by rw [hw4_eq]; ring
      _ ≤ a * w3_hi - (a - b) * lo3 + l2r2_hi :=
          add_le_add (sub_le_sub h1 h2) hl2r2_le
      _ = w4_hi := rfl
  have hl4_le_w4 : l4 ≤ w4_hi := by linarith
  have hr4_le_sub : r4 ≤ w4_hi - l4 := by linarith
  set l3r3_hi : ℤ := maxQuadRange (-1) w3_hi 0 lo3 hi3
  have hl3r3_le : l3 * r3 ≤ l3r3_hi := by
    have h1 : l3 * r3 ≤ l3 * (w3_hi - l3) :=
      mul_le_mul_of_nonneg_left (by linarith) hl3_nn
    have h2 : l3 * (w3_hi - l3) = evalQuadInt (-1) w3_hi 0 l3 := by unfold evalQuadInt; ring
    exact h1.trans (h2 ▸ le_maxQuadRange (by omega) hlo3 hhi3)
  set dp7_nat : ℕ := max (F.l 1 * F.r 1 + F.r 2) (F.l 1 * F.l 1 + F.l 2)
  set dp6_nat : ℕ := max (dp7_nat * F.r 1 + F.l 1 * F.r 2 + F.r 3)
                         (dp7_nat * F.l 1 + F.l 1 * F.l 2 + F.l 3)
  set dp5_nat : ℕ := max (dp6_nat * F.r 1 + dp7_nat * F.r 2 + F.l 1 * F.r 3 + F.r 4)
                         (dp6_nat * F.l 1 + dp7_nat * F.l 2 + F.l 1 * F.l 3 + F.l 4)
  set dp7_hi : ℤ := max (a * b + r2_hi) (a * a + hi2)
  set dp6_hi : ℤ := max (dp7_hi * b + a * r2_hi + r3_hi) (dp7_hi * a + a * hi2 + hi3)
  set CR_hi : ℤ := dp6_hi * b + dp7_hi * r2_hi + a * r3_hi + w4_hi
  set CL_hi : ℤ := dp6_hi * a + dp7_hi * hi2 + a * hi3
  have hdp7_le : (dp7_nat : ℤ) ≤ dp7_hi := by
    dsimp [dp7_nat, dp7_hi]; push_cast
    exact max_le_max (add_le_add (le_refl _) hr2_le) (add_le_add (le_refl _) hhi2)
  have hdp7_nn : 0 ≤ dp7_hi := le_trans (Nat.cast_nonneg dp7_nat) hdp7_le
  have hdp6_le : (dp6_nat : ℤ) ≤ dp6_hi := by
    dsimp [dp6_nat, dp6_hi]; push_cast
    exact max_le_max
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hdp7_le hb_nn)
        (mul_le_mul_of_nonneg_left hr2_le ha_nn)) hr3_le)
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hdp7_le ha_nn)
        (mul_le_mul_of_nonneg_left hhi2 ha_nn)) hhi3)
  have hdp6_nn : 0 ≤ dp6_hi := le_trans (Nat.cast_nonneg dp6_nat) hdp6_le
  have hdp5_le : (dp5_nat : ℤ) ≤ max (CR_hi - l4) (CL_hi + l4) := by
    rw [Nat.cast_max]; push_cast
    refine max_le_max ?_ ?_
    · calc
        (dp6_nat : ℤ) * b + (dp7_nat : ℤ) * r2 + a * r3 + r4
          ≤ dp6_hi * b + dp7_hi * r2_hi + a * r3_hi + (w4_hi - l4) :=
            add_le_add
              (add_le_add
                (add_le_add (mul_le_mul_of_nonneg_right hdp6_le hb_nn)
                  (mul_le_mul hdp7_le hr2_le hr2_nn hdp7_nn))
                (mul_le_mul_of_nonneg_left hr3_le ha_nn))
              hr4_le_sub
        _ = CR_hi - l4 := by dsimp [CR_hi]; ring
    · exact add_le_add
        (add_le_add
          (add_le_add (mul_le_mul_of_nonneg_right hdp6_le ha_nn)
            (mul_le_mul hdp7_le hhi2 hl2_nn hdp7_nn))
          (mul_le_mul_of_nonneg_left hhi3 ha_nn))
        (le_refl l4)
  -- Bound each of the four terms in `halfHorizonDP_9_eq`:
  set B5_0 : ℤ := a * w4_hi + hi2 * r3_hi + hi3 * r2_hi
  set B5_1 : ℤ := b - a
  have hbase5_le : ((F.l 1 * F.r 4 + F.l 2 * F.r 3 + F.l 3 * F.r 2 + F.l 4 * F.r 1 : ℕ) : ℤ) ≤
      B5_0 + B5_1 * l4 := by
    push_cast
    calc
      a * r4 + l2 * r3 + l3 * r2 + l4 * b
        ≤ a * (w4_hi - l4) + hi2 * r3_hi + hi3 * r2_hi + l4 * b :=
          add_le_add
            (add_le_add
              (add_le_add (mul_le_mul_of_nonneg_left hr4_le_sub ha_nn)
                (mul_le_mul hhi2 hr3_le hr3_nn hi2_nn))
              (mul_le_mul hhi3 hr2_le hr2_nn hi3_nn))
            (le_refl _)
      _ = B5_0 + B5_1 * l4 := by dsimp [B5_0, B5_1]; ring
  have hCL_nn : 0 ≤ CL_hi + l4 := by
    dsimp [CL_hi]
    positivity
  have hterm5 : ((dp5_nat * (F.l 1 * F.r 4 + F.l 2 * F.r 3 + F.l 3 * F.r 2 + F.l 4 * F.r 1) : ℕ) : ℤ) ≤
      max (CR_hi - l4) (CL_hi + l4) * (B5_0 + B5_1 * l4) := by
    push_cast
    exact mul_le_mul hdp5_le hbase5_le (by positivity) (le_trans hCL_nn (le_max_right _ _))
  set R0 : ℤ := dp6_hi * (hi2 * w4_hi + l3r3_hi) + dp7_hi * (hi3 * w4_hi)
  set R1 : ℤ := dp6_hi * (r2_hi - hi2) + dp7_hi * (r3_hi - hi3) + a * w4_hi
  set R2 : ℤ := -a
  have hrest_le : ((dp6_nat * (F.l 2 * F.r 4 + F.l 3 * F.r 3 + F.l 4 * F.r 2) +
      dp7_nat * (F.l 3 * F.r 4 + F.l 4 * F.r 3) + F.l 1 * (F.l 4 * F.r 4) : ℕ) : ℤ) ≤
      R0 + R1 * l4 + R2 * l4 * l4 := by
    push_cast
    have hb6 : l2 * r4 + l3 * r3 + l4 * r2 ≤ hi2 * (w4_hi - l4) + l3r3_hi + l4 * r2_hi :=
      add_le_add (add_le_add (mul_le_mul hhi2 hr4_le_sub hr4_nn hi2_nn) hl3r3_le)
        (mul_le_mul_of_nonneg_left hr2_le hl4_nn)
    have hb7 : l3 * r4 + l4 * r3 ≤ hi3 * (w4_hi - l4) + l4 * r3_hi :=
      add_le_add (mul_le_mul hhi3 hr4_le_sub hr4_nn hi3_nn)
        (mul_le_mul_of_nonneg_left hr3_le hl4_nn)
    have hb8 : l4 * r4 ≤ l4 * (w4_hi - l4) :=
      mul_le_mul_of_nonneg_left hr4_le_sub hl4_nn
    have hm6 : (dp6_nat : ℤ) * (l2 * r4 + l3 * r3 + l4 * r2) ≤
        dp6_hi * (hi2 * (w4_hi - l4) + l3r3_hi + l4 * r2_hi) :=
      mul_le_mul hdp6_le hb6 (by positivity) hdp6_nn
    have hm7 : (dp7_nat : ℤ) * (l3 * r4 + l4 * r3) ≤
        dp7_hi * (hi3 * (w4_hi - l4) + l4 * r3_hi) :=
      mul_le_mul hdp7_le hb7 (by positivity) hdp7_nn
    have hm8 : a * (l4 * r4) ≤ a * (l4 * (w4_hi - l4)) :=
      mul_le_mul_of_nonneg_left hb8 ha_nn
    calc
      (dp6_nat : ℤ) * (l2 * r4 + l3 * r3 + l4 * r2) +
          (dp7_nat : ℤ) * (l3 * r4 + l4 * r3) + a * (l4 * r4)
        ≤ dp6_hi * (hi2 * (w4_hi - l4) + l3r3_hi + l4 * r2_hi) +
            dp7_hi * (hi3 * (w4_hi - l4) + l4 * r3_hi) +
            a * (l4 * (w4_hi - l4)) := add_le_add (add_le_add hm6 hm7) hm8
      _ = R0 + R1 * l4 + R2 * l4 * l4 := by dsimp [R0, R1, R2]; ring
  have htot : ((dp5_nat * (F.l 1 * F.r 4 + F.l 2 * F.r 3 + F.l 3 * F.r 2 + F.l 4 * F.r 1) +
      dp6_nat * (F.l 2 * F.r 4 + F.l 3 * F.r 3 + F.l 4 * F.r 2) +
      dp7_nat * (F.l 3 * F.r 4 + F.l 4 * F.r 3) +
      F.l 1 * (F.l 4 * F.r 4) : ℕ) : ℤ) ≤
      max (CR_hi - l4) (CL_hi + l4) * (B5_0 + B5_1 * l4) + (R0 + R1 * l4 + R2 * l4 * l4) := by
    have hadd := add_le_add hterm5 hrest_le
    simpa [Nat.cast_add, add_assoc] using hadd
  refine htot.trans ?_
  by_cases hbr : CL_hi + l4 ≤ CR_hi - l4
  · rw [max_eq_left hbr]
    refine le_trans ?_ (le_max_left _ _)
    have hid : (CR_hi - l4) * (B5_0 + B5_1 * l4) + (R0 + R1 * l4 + R2 * l4 * l4) =
        evalQuadInt (R2 - B5_1) (R1 + CR_hi * B5_1 - B5_0) (R0 + CR_hi * B5_0) l4 := by
      unfold evalQuadInt; ring
    rw [hid]
    exact le_maxQuadRange (by dsimp [R2, B5_1]; omega) hl4_nn hl4_le_w4
  · rw [max_eq_right (by omega)]
    refine le_trans ?_ (le_max_right _ _)
    have hid : (CL_hi + l4) * (B5_0 + B5_1 * l4) + (R0 + R1 * l4 + R2 * l4 * l4) =
        evalQuadInt (R2 + B5_1) (R1 + CL_hi * B5_1 + B5_0) (R0 + CL_hi * B5_0) l4 := by
      unfold evalQuadInt; ring
    rw [hid]
    exact le_maxQuadRange (by dsimp [R2, B5_1]; omega) hl4_nn hl4_le_w4

/-- Fuel-bounded tail-recursive 2D adaptive bisection stack verifier for `n = 9`. -/
def checkStack9 : ℕ → ℤ → ℤ → ℤ → List (ℤ × ℤ × ℤ × ℤ) → Bool
  | _, _, _, _, [] => true
  | 0, _, _, _, _ :: _ => false
  | fuel + 1, a, b, target, (lo2, hi2_in, lo3, hi3_in) :: rest =>
      let w2 := a * b
      if w2 < lo2 then checkStack9 fuel a b target rest
      else
        let hi2 := min hi2_in w2
        if hi2 < lo2 then checkStack9 fuel a b target rest
        else
          let w3_hi := a * w2 - (a - b) * lo2
          if w3_hi < lo3 then checkStack9 fuel a b target rest
          else
            let hi3 := min hi3_in w3_hi
            if hi3 < lo3 then checkStack9 fuel a b target rest
            else
              if ubBox9 a b lo2 hi2 lo3 hi3 ≤ target then
                checkStack9 fuel a b target rest
              else
                let d2 := hi2 - lo2
                let d3 := hi3 - lo3
                if 0 < d2 ∧ d3 * max 1 w2 ≤ d2 * max 1 w3_hi then
                  let mid := (lo2 + hi2) / 2
                  checkStack9 fuel a b target
                    ((lo2, mid, lo3, hi3) :: (mid + 1, hi2, lo3, hi3) :: rest)
                else if 0 < d3 then
                  let mid := (lo3 + hi3) / 2
                  checkStack9 fuel a b target
                    ((lo2, hi2, lo3, mid) :: (lo2, hi2, mid + 1, hi3) :: rest)
                else
                  false

lemma checkStack9_sound {q : ℕ} (F : FeasibleProfile q 9) (hrl : F.r 1 ≤ F.l 1) :
    ∀ {fuel : ℕ} {target : ℤ} {stack : List (ℤ × ℤ × ℤ × ℤ)},
      checkStack9 fuel (F.l 1 : ℤ) (F.r 1 : ℤ) target stack = true →
      (∃ box ∈ stack,
        box.1 ≤ (F.l 2 : ℤ) ∧ (F.l 2 : ℤ) ≤ box.2.1 ∧
        box.2.2.1 ≤ (F.l 3 : ℤ) ∧ (F.l 3 : ℤ) ≤ box.2.2.2) →
      (F.size : ℤ) ≤ target
  | 0, _, [], _, ⟨_, hmem, _⟩ => by simp at hmem
  | 0, _, _ :: _, hchk, _ => by simp [checkStack9] at hchk
  | fuel + 1, target, (lo2, hi2_in, lo3, hi3_in) :: rest, hchk, ⟨box, hmem, hbox⟩ => by
      set a : ℤ := (F.l 1 : ℤ)
      set b : ℤ := (F.r 1 : ℤ)
      have hba : b ≤ a := by dsimp [a, b]; exact_mod_cast hrl
      have h2_eq : (F.l 2 : ℤ) + (F.r 2 : ℤ) = a * b := by
        have h2 := F.level_step 2 (by decide) (by decide)
        rw [sum_Icc_expand_1_1] at h2
        change F.l 2 + F.r 2 = F.l 1 * F.r 1 at h2
        dsimp only [a, b]; exact_mod_cast h2
      have hw2_ge : (F.l 2 : ℤ) ≤ a * b := by
        have : (0 : ℤ) ≤ (F.r 2 : ℤ) := Nat.cast_nonneg _
        linarith
      have hw3_eq : (F.l 3 : ℤ) + (F.r 3 : ℤ) = a * (a * b) - (a - b) * (F.l 2 : ℤ) := by
        have h3 := F.level_step 3 (by decide) (by decide)
        rw [sum_Icc_expand_1_2] at h3
        change F.l 3 + F.r 3 = F.l 1 * F.r 2 + F.l 2 * F.r 1 at h3
        have h3Z : (F.l 3 : ℤ) + (F.r 3 : ℤ) = a * (F.r 2 : ℤ) + (F.l 2 : ℤ) * b := by
          dsimp only [a, b]; exact_mod_cast h3
        have hr2 : (F.r 2 : ℤ) = a * b - (F.l 2 : ℤ) := by linarith
        rw [hr2] at h3Z; ring_nf at h3Z ⊢; exact h3Z
      -- Helper when the witness box is already in `rest`:
      have pass_rest : ∀ {extra : List (ℤ × ℤ × ℤ × ℤ)},
          checkStack9 fuel a b target (extra ++ rest) = true →
          box ∈ rest → (F.size : ℤ) ≤ target := by
        intro extra hchk' hmem_rest
        exact checkStack9_sound F hrl hchk'
          ⟨box, List.mem_append_right extra hmem_rest, hbox⟩
      dsimp [checkStack9] at hchk
      rcases List.mem_cons.mp hmem with hbox_eq | hmem_rest
      · subst hbox_eq
        dsimp only at hbox
        rcases hbox with ⟨hlo2, hhi2_in, hlo3, hhi3_in⟩
        have hnot1 : ¬ (a * b < lo2) := by linarith
        simp only [hnot1, ↓reduceIte] at hchk
        have hhi2 : (F.l 2 : ℤ) ≤ min hi2_in (a * b) := le_min hhi2_in hw2_ge
        have hnot2 : ¬ (min hi2_in (a * b) < lo2) := by linarith
        simp only [hnot2, ↓reduceIte] at hchk
        have hw3_le : (F.l 3 : ℤ) ≤ a * (a * b) - (a - b) * lo2 := by
          have hr3_nn : (0 : ℤ) ≤ (F.r 3 : ℤ) := Nat.cast_nonneg _
          nlinarith
        have hnot3 : ¬ (a * (a * b) - (a - b) * lo2 < lo3) := by linarith
        simp only [hnot3, ↓reduceIte] at hchk
        have hhi3 : (F.l 3 : ℤ) ≤ min hi3_in (a * (a * b) - (a - b) * lo2) :=
          le_min hhi3_in hw3_le
        have hnot4 : ¬ (min hi3_in (a * (a * b) - (a - b) * lo2) < lo3) := by linarith
        simp only [hnot4, ↓reduceIte] at hchk
        by_cases hub : ubBox9 a b lo2 (min hi2_in (a * b)) lo3
            (min hi3_in (a * (a * b) - (a - b) * lo2)) ≤ target
        · exact (ubBox9_sound F hrl hlo2 hhi2 hlo3 hhi3).trans hub
        · simp only [hub, ↓reduceIte] at hchk
          by_cases hsp2 : 0 < min hi2_in (a * b) - lo2 ∧
              (min hi3_in (a * (a * b) - (a - b) * lo2) - lo3) * max 1 (a * b) ≤
                (min hi2_in (a * b) - lo2) * max 1 (a * (a * b) - (a - b) * lo2)
          · simp only [hsp2] at hchk
            set mid := (lo2 + min hi2_in (a * b)) / 2
            by_cases hmid : (F.l 2 : ℤ) ≤ mid
            · exact checkStack9_sound F hrl hchk
                ⟨(lo2, mid, lo3, min hi3_in (a * (a * b) - (a - b) * lo2)),
                 List.mem_cons_self, hlo2, hmid, hlo3, hhi3⟩
            · have hmid' : mid + 1 ≤ (F.l 2 : ℤ) := by
                have : mid < (F.l 2 : ℤ) := lt_of_not_ge hmid; linarith
              exact checkStack9_sound F hrl hchk
                ⟨(mid + 1, min hi2_in (a * b), lo3,
                  min hi3_in (a * (a * b) - (a - b) * lo2)),
                 List.mem_cons_of_mem _ List.mem_cons_self,
                 hmid', hhi2, hlo3, hhi3⟩
          · simp only [hsp2, ↓reduceIte] at hchk
            by_cases hsp3 : 0 < min hi3_in (a * (a * b) - (a - b) * lo2) - lo3
            · simp only [hsp3, ↓reduceIte] at hchk
              set mid := (lo3 + min hi3_in (a * (a * b) - (a - b) * lo2)) / 2
              by_cases hmid : (F.l 3 : ℤ) ≤ mid
              · exact checkStack9_sound F hrl hchk
                  ⟨(lo2, min hi2_in (a * b), lo3, mid),
                   List.mem_cons_self, hlo2, hhi2, hlo3, hmid⟩
              · have hmid' : mid + 1 ≤ (F.l 3 : ℤ) := by
                  have : mid < (F.l 3 : ℤ) := lt_of_not_ge hmid; linarith
                exact checkStack9_sound F hrl hchk
                  ⟨(lo2, min hi2_in (a * b), mid + 1,
                    min hi3_in (a * (a * b) - (a - b) * lo2)),
                   List.mem_cons_of_mem _ List.mem_cons_self,
                   hlo2, hhi2, hmid', hhi3⟩
            · simp only [hsp3, ↓reduceIte] at hchk
              exact False.elim (Bool.false_ne_true hchk)
      · -- `box ∈ rest`: step sequentially through the `if` guards
        by_cases c1 : a * b < lo2
        · simp only [c1, ↓reduceIte] at hchk; exact pass_rest (extra := []) hchk hmem_rest
        · simp only [c1, ↓reduceIte] at hchk
          by_cases c2 : min hi2_in (a * b) < lo2
          · simp only [c2, ↓reduceIte] at hchk; exact pass_rest (extra := []) hchk hmem_rest
          · simp only [c2, ↓reduceIte] at hchk
            by_cases c3 : a * (a * b) - (a - b) * lo2 < lo3
            · simp only [c3, ↓reduceIte] at hchk; exact pass_rest (extra := []) hchk hmem_rest
            · simp only [c3, ↓reduceIte] at hchk
              by_cases c4 : min hi3_in (a * (a * b) - (a - b) * lo2) < lo3
              · simp only [c4, ↓reduceIte] at hchk; exact pass_rest (extra := []) hchk hmem_rest
              · simp only [c4, ↓reduceIte] at hchk
                by_cases c5 : ubBox9 a b lo2 (min hi2_in (a * b)) lo3
                    (min hi3_in (a * (a * b) - (a - b) * lo2)) ≤ target
                · simp only [c5, ↓reduceIte] at hchk; exact pass_rest (extra := []) hchk hmem_rest
                · simp only [c5, ↓reduceIte] at hchk
                  by_cases c6 : 0 < min hi2_in (a * b) - lo2 ∧
                      (min hi3_in (a * (a * b) - (a - b) * lo2) - lo3) * max 1 (a * b) ≤
                        (min hi2_in (a * b) - lo2) * max 1 (a * (a * b) - (a - b) * lo2)
                  · simp only [c6] at hchk
                    exact pass_rest (extra := [_, _]) hchk hmem_rest
                  · simp only [c6, ↓reduceIte] at hchk
                    by_cases c7 : 0 < min hi3_in (a * (a * b) - (a - b) * lo2) - lo3
                    · simp only [c7, ↓reduceIte] at hchk
                      exact pass_rest (extra := [_, _]) hchk hmem_rest
                    · simp only [c7, ↓reduceIte] at hchk
                      exact False.elim (Bool.false_ne_true hchk)

/-! ### 5. Soundness of the 3D Adaptive Bisection Verifier at `n = 10` -/

/-- Upper bound on `halfHorizonDP 10 F.l F.r` over all feasible profiles `F` with `F.l 1 = a`,
`F.r 1 = b` (`1 ≤ b ≤ a`), `F.l 2 ∈ [lo2, hi2]`, `F.l 3 ∈ [lo3, hi3]`, and `F.l 4 ∈ [lo4, hi4]`. -/
def ubBox10 (a b lo2 hi2 lo3 hi3 lo4 hi4 : ℤ) : ℤ :=
  let w2 := a * b
  let r2_hi := w2 - lo2
  let w3_hi := a * w2 - (a - b) * lo2
  let r3_hi := w3_hi - lo3
  let l2r2_hi := maxQuadRange (-1) w2 0 lo2 hi2
  let w4_hi := a * w3_hi - (a - b) * lo3 + l2r2_hi
  let r4_hi := w4_hi - lo4
  let w5_hi := a * w4_hi - (a - b) * lo4 + hi2 * r3_hi + hi3 * r2_hi
  let dp9 := a
  let dp8_hi := max (a * b + r2_hi) (a * a + hi2)
  let dp7_hi := max (dp8_hi * b + a * r2_hi + r3_hi) (dp8_hi * a + a * hi2 + hi3)
  let dp6_hi := max (dp7_hi * b + dp8_hi * r2_hi + a * r3_hi + r4_hi)
                    (dp7_hi * a + dp8_hi * hi2 + a * hi3 + hi4)
  let l3r3_hi := maxQuadRange (-1) w3_hi 0 lo3 hi3
  let l4r4_hi := maxQuadRange (-1) w4_hi 0 lo4 hi4
  let C0 := dp6_hi * (a * w5_hi + hi2 * r4_hi + l3r3_hi + hi4 * r2_hi) +
            dp7_hi * (hi2 * w5_hi + hi3 * r4_hi + hi4 * r3_hi) +
            dp8_hi * (hi3 * w5_hi + l4r4_hi) +
            dp9 * (hi4 * w5_hi)
  let C1 := dp6_hi * (b - a) + dp7_hi * (r2_hi - hi2) + dp8_hi * (r3_hi - hi3) +
            dp9 * (r4_hi - hi4) + w5_hi
  maxQuadRange (-1) C1 C0 0 w5_hi

private lemma halfHorizonDP_10_eq (l r : ℕ → ℕ) (hba : r 1 ≤ l 1) :
    let dp8 := max (l 1 * r 1 + r 2) (l 1 * l 1 + l 2)
    let dp7 := max (dp8 * r 1 + l 1 * r 2 + r 3) (dp8 * l 1 + l 1 * l 2 + l 3)
    let dp6 := max (dp7 * r 1 + dp8 * r 2 + l 1 * r 3 + r 4)
                   (dp7 * l 1 + dp8 * l 2 + l 1 * l 3 + l 4)
    halfHorizonDP 10 l r =
      dp6 * (l 1 * r 5 + l 2 * r 4 + l 3 * r 3 + l 4 * r 2 + l 5 * r 1) +
      dp7 * (l 2 * r 5 + l 3 * r 4 + l 4 * r 3 + l 5 * r 2) +
      dp8 * (l 3 * r 5 + l 4 * r 4 + l 5 * r 3) +
      l 1 * (l 4 * r 5 + l 5 * r 4) +
      l 5 * r 5 := by
  intro dp8 dp7 dp6
  have hW0 : halfHorizonWeight l r 0 = 1 := rfl
  have hW1 : halfHorizonWeight l r 1 = l 1 := by
    rw [halfHorizonWeight_succ l r 0]
    unfold halfHorizonBranchL halfHorizonBranchR
    rw [sum_Icc_expand_1_1, sum_Icc_expand_1_1]
    simp only [Nat.sub_self, hW0, Nat.one_mul]
    exact Nat.max_eq_right hba
  have hW2 : halfHorizonWeight l r 2 = dp8 := by
    rw [halfHorizonWeight_succ l r 1]
    unfold halfHorizonBranchL halfHorizonBranchR
    rw [sum_Icc_expand_1_2, sum_Icc_expand_1_2]
    simp only [show 2 - 1 = 1 by rfl, Nat.sub_self, hW1, hW0, Nat.one_mul]
    rfl
  have hW3 : halfHorizonWeight l r 3 = dp7 := by
    rw [halfHorizonWeight_succ l r 2]
    unfold halfHorizonBranchL halfHorizonBranchR
    rw [sum_Icc_expand_1_3, sum_Icc_expand_1_3]
    simp only [show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, Nat.sub_self, hW2, hW1, hW0,
      Nat.one_mul]
    rfl
  have hW4 : halfHorizonWeight l r 4 = dp6 := by
    rw [halfHorizonWeight_succ l r 3]
    unfold halfHorizonBranchL halfHorizonBranchR
    rw [sum_Icc_expand_1_4, sum_Icc_expand_1_4]
    simp only [show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl, show 4 - 3 = 1 by rfl,
      Nat.sub_self, hW3, hW2, hW1, hW0, Nat.one_mul]
    rfl
  unfold halfHorizonDP
  have hset : Finset.Icc (10 / 2 + 1) 10 = {6, 7, 8, 9, 10} := by decide
  rw [hset]
  simp only [Finset.sum_insert (by decide : (6 : ℕ) ∉ ({7, 8, 9, 10} : Finset ℕ)),
    Finset.sum_insert (by decide : (7 : ℕ) ∉ ({8, 9, 10} : Finset ℕ)),
    Finset.sum_insert (by decide : (8 : ℕ) ∉ ({9, 10} : Finset ℕ)),
    Finset.sum_insert (by decide : (9 : ℕ) ∉ ({10} : Finset ℕ)),
    Finset.sum_singleton]
  simp only [show 10 - 6 = 4 by rfl, show 10 - 7 = 3 by rfl, show 10 - 8 = 2 by rfl,
    show 10 - 9 = 1 by rfl, Nat.sub_self, hW4, hW3, hW2, hW1, hW0]
  have hb6 : halfHorizonBase 10 l r 6 =
      l 1 * r 5 + l 2 * r 4 + l 3 * r 3 + l 4 * r 2 + l 5 * r 1 := by
    unfold halfHorizonBase
    have : Finset.Icc (6 - 10 / 2) (min (10 / 2) (6 - 1)) = {1, 2, 3, 4, 5} := by decide
    rw [this]; simp; ring
  have hb7 : halfHorizonBase 10 l r 7 = l 2 * r 5 + l 3 * r 4 + l 4 * r 3 + l 5 * r 2 := by
    unfold halfHorizonBase
    have : Finset.Icc (7 - 10 / 2) (min (10 / 2) (7 - 1)) = {2, 3, 4, 5} := by decide
    rw [this]; simp; ring
  have hb8 : halfHorizonBase 10 l r 8 = l 3 * r 5 + l 4 * r 4 + l 5 * r 3 := by
    unfold halfHorizonBase
    have : Finset.Icc (8 - 10 / 2) (min (10 / 2) (8 - 1)) = {3, 4, 5} := by decide
    rw [this]; simp; ring
  have hb9 : halfHorizonBase 10 l r 9 = l 4 * r 5 + l 5 * r 4 := by
    unfold halfHorizonBase
    have : Finset.Icc (9 - 10 / 2) (min (10 / 2) (9 - 1)) = {4, 5} := by decide
    rw [this]; simp
  have hb10 : halfHorizonBase 10 l r 10 = l 5 * r 5 := by
    unfold halfHorizonBase
    have : Finset.Icc (10 - 10 / 2) (min (10 / 2) (10 - 1)) = {5} := by decide
    rw [this]; simp
  rw [hb6, hb7, hb8, hb9, hb10]
  ring

lemma ubBox10_sound {q : ℕ} (F : FeasibleProfile q 10) (hrl : F.r 1 ≤ F.l 1)
    {lo2 hi2 lo3 hi3 lo4 hi4 : ℤ}
    (hlo2 : lo2 ≤ (F.l 2 : ℤ)) (hhi2 : (F.l 2 : ℤ) ≤ hi2)
    (hlo3 : lo3 ≤ (F.l 3 : ℤ)) (hhi3 : (F.l 3 : ℤ) ≤ hi3)
    (hlo4 : lo4 ≤ (F.l 4 : ℤ)) (hhi4 : (F.l 4 : ℤ) ≤ hi4) :
    (F.size : ℤ) ≤ ubBox10 (F.l 1 : ℤ) (F.r 1 : ℤ) lo2 hi2 lo3 hi3 lo4 hi4 := by
  have hdp := profile_size_le_halfHorizonDP (by decide : 4 ≤ 10) F
  refine le_trans (Int.ofNat_le.mpr hdp) ?_
  rw [halfHorizonDP_10_eq F.l F.r hrl]
  set a : ℤ := (F.l 1 : ℤ)
  set b : ℤ := (F.r 1 : ℤ)
  set l2 : ℤ := (F.l 2 : ℤ)
  set r2 : ℤ := (F.r 2 : ℤ)
  set l3 : ℤ := (F.l 3 : ℤ)
  set r3 : ℤ := (F.r 3 : ℤ)
  set l4 : ℤ := (F.l 4 : ℤ)
  set r4 : ℤ := (F.r 4 : ℤ)
  set l5 : ℤ := (F.l 5 : ℤ)
  set r5 : ℤ := (F.r 5 : ℤ)
  have hb_pos : 1 ≤ b := by dsimp [b]; exact_mod_cast F.r1_pos
  have hba_Z : b ≤ a := by dsimp [a, b]; exact_mod_cast hrl
  have hl2_nn : 0 ≤ l2 := Nat.cast_nonneg _
  have hr2_nn : 0 ≤ r2 := Nat.cast_nonneg _
  have hl3_nn : 0 ≤ l3 := Nat.cast_nonneg _
  have hr3_nn : 0 ≤ r3 := Nat.cast_nonneg _
  have hl4_nn : 0 ≤ l4 := Nat.cast_nonneg _
  have hr4_nn : 0 ≤ r4 := Nat.cast_nonneg _
  have hl5_nn : 0 ≤ l5 := Nat.cast_nonneg _
  have hr5_nn : 0 ≤ r5 := Nat.cast_nonneg _
  have ha_nn : 0 ≤ a := by linarith
  have hb_nn : 0 ≤ b := by linarith
  have hw2_eq : l2 + r2 = a * b := by
    have h2 := F.level_step 2 (by decide) (by decide)
    rw [sum_Icc_expand_1_1] at h2
    change F.l 2 + F.r 2 = F.l 1 * F.r 1 at h2
    dsimp only [a, b, l2, r2]; exact_mod_cast h2
  have hw3_eq : l3 + r3 = a * r2 + l2 * b := by
    have h3 := F.level_step 3 (by decide) (by decide)
    rw [sum_Icc_expand_1_2] at h3
    change F.l 3 + F.r 3 = F.l 1 * F.r 2 + F.l 2 * F.r 1 at h3
    dsimp only [a, b, l2, r2, l3, r3]; exact_mod_cast h3
  have hw4_eq : l4 + r4 = a * r3 + l2 * r2 + l3 * b := by
    have h4 := F.level_step 4 (by decide) (by decide)
    rw [sum_Icc_expand_1_3] at h4
    change F.l 4 + F.r 4 = F.l 1 * F.r 3 + F.l 2 * F.r 2 + F.l 3 * F.r 1 at h4
    dsimp only [a, b, l2, r2, l3, r3, l4, r4]; exact_mod_cast h4
  have hw5_eq : l5 + r5 = a * r4 + l2 * r3 + l3 * r2 + l4 * b := by
    have h5 := F.level_step 5 (by decide) (by decide)
    rw [sum_Icc_expand_1_4] at h5
    change F.l 5 + F.r 5 = F.l 1 * F.r 4 + F.l 2 * F.r 3 + F.l 3 * F.r 2 + F.l 4 * F.r 1 at h5
    dsimp only [a, b, l2, r2, l3, r3, l4, r4, l5, r5]; exact_mod_cast h5
  unfold ubBox10
  dsimp only
  set w2 : ℤ := a * b
  set r2_hi : ℤ := w2 - lo2
  set w3_hi : ℤ := a * w2 - (a - b) * lo2
  set r3_hi : ℤ := w3_hi - lo3
  set l2r2_hi : ℤ := maxQuadRange (-1) w2 0 lo2 hi2
  set w4_hi : ℤ := a * w3_hi - (a - b) * lo3 + l2r2_hi
  set r4_hi : ℤ := w4_hi - lo4
  set w5_hi : ℤ := a * w4_hi - (a - b) * lo4 + hi2 * r3_hi + hi3 * r2_hi
  have hr2_le : r2 ≤ r2_hi := by dsimp [r2_hi, w2]; linarith
  have hw3_le : l3 + r3 ≤ w3_hi := by
    dsimp [w3_hi, w2]
    have hsub : a * r2 + l2 * b = a * (a * b) - (a - b) * l2 := by
      have hr2_def : r2 = a * b - l2 := by linarith
      rw [hr2_def]; ring
    rw [hw3_eq, hsub]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hlo2 (by linarith)) _
  have hr3_le : r3 ≤ r3_hi := by dsimp [r3_hi]; linarith
  have hl2r2_le : l2 * r2 ≤ l2r2_hi := by
    have heq : l2 * r2 = evalQuadInt (-1) w2 0 l2 := by
      unfold evalQuadInt; have : r2 = w2 - l2 := by dsimp [w2]; linarith
      rw [this]; ring
    rw [heq]; exact le_maxQuadRange (by omega) hlo2 hhi2
  have hw4_le : l4 + r4 ≤ w4_hi := by
    have h1 : a * (l3 + r3) ≤ a * w3_hi := mul_le_mul_of_nonneg_left hw3_le ha_nn
    have h2 : (a - b) * lo3 ≤ (a - b) * l3 := mul_le_mul_of_nonneg_left hlo3 (by linarith)
    calc
      l4 + r4 = a * (l3 + r3) - (a - b) * l3 + l2 * r2 := by rw [hw4_eq]; ring
      _ ≤ a * w3_hi - (a - b) * lo3 + l2r2_hi :=
          add_le_add (sub_le_sub h1 h2) hl2r2_le
      _ = w4_hi := rfl
  have hr4_le : r4 ≤ r4_hi := by dsimp [r4_hi]; linarith
  have hi2_nn : 0 ≤ hi2 := le_trans hl2_nn hhi2
  have hi3_nn : 0 ≤ hi3 := le_trans hl3_nn hhi3
  have hi4_nn : 0 ≤ hi4 := le_trans hl4_nn hhi4
  have hw5_le : l5 + r5 ≤ w5_hi := by
    have h1 : a * (l4 + r4) ≤ a * w4_hi := mul_le_mul_of_nonneg_left hw4_le ha_nn
    have h2 : (a - b) * lo4 ≤ (a - b) * l4 := mul_le_mul_of_nonneg_left hlo4 (by linarith)
    have h3 : l2 * r3 ≤ hi2 * r3_hi := mul_le_mul hhi2 hr3_le hr3_nn hi2_nn
    have h4 : l3 * r2 ≤ hi3 * r2_hi := mul_le_mul hhi3 hr2_le hr2_nn hi3_nn
    calc
      l5 + r5 = a * (l4 + r4) - (a - b) * l4 + l2 * r3 + l3 * r2 := by rw [hw5_eq]; ring
      _ ≤ a * w4_hi - (a - b) * lo4 + hi2 * r3_hi + hi3 * r2_hi :=
          add_le_add (add_le_add (sub_le_sub h1 h2) h3) h4
      _ = w5_hi := rfl
  have hl5_le_w5 : l5 ≤ w5_hi := by linarith
  have hr5_le_sub : r5 ≤ w5_hi - l5 := by linarith
  set l3r3_hi : ℤ := maxQuadRange (-1) w3_hi 0 lo3 hi3
  set l4r4_hi : ℤ := maxQuadRange (-1) w4_hi 0 lo4 hi4
  have hl3r3_le : l3 * r3 ≤ l3r3_hi := by
    have h1 : l3 * r3 ≤ l3 * (w3_hi - l3) := mul_le_mul_of_nonneg_left (by linarith) hl3_nn
    have h2 : l3 * (w3_hi - l3) = evalQuadInt (-1) w3_hi 0 l3 := by unfold evalQuadInt; ring
    exact h1.trans (h2 ▸ le_maxQuadRange (by omega) hlo3 hhi3)
  have hl4r4_le : l4 * r4 ≤ l4r4_hi := by
    have h1 : l4 * r4 ≤ l4 * (w4_hi - l4) := mul_le_mul_of_nonneg_left (by linarith) hl4_nn
    have h2 : l4 * (w4_hi - l4) = evalQuadInt (-1) w4_hi 0 l4 := by unfold evalQuadInt; ring
    exact h1.trans (h2 ▸ le_maxQuadRange (by omega) hlo4 hhi4)
  set dp8_nat : ℕ := max (F.l 1 * F.r 1 + F.r 2) (F.l 1 * F.l 1 + F.l 2)
  set dp7_nat : ℕ := max (dp8_nat * F.r 1 + F.l 1 * F.r 2 + F.r 3)
                         (dp8_nat * F.l 1 + F.l 1 * F.l 2 + F.l 3)
  set dp6_nat : ℕ := max (dp7_nat * F.r 1 + dp8_nat * F.r 2 + F.l 1 * F.r 3 + F.r 4)
                         (dp7_nat * F.l 1 + dp8_nat * F.l 2 + F.l 1 * F.l 3 + F.l 4)
  set dp8_hi : ℤ := max (a * b + r2_hi) (a * a + hi2)
  set dp7_hi : ℤ := max (dp8_hi * b + a * r2_hi + r3_hi) (dp8_hi * a + a * hi2 + hi3)
  set dp6_hi : ℤ := max (dp7_hi * b + dp8_hi * r2_hi + a * r3_hi + r4_hi)
                        (dp7_hi * a + dp8_hi * hi2 + a * hi3 + hi4)
  have hdp8_le : (dp8_nat : ℤ) ≤ dp8_hi := by
    dsimp [dp8_nat, dp8_hi]; push_cast
    exact max_le_max (add_le_add (le_refl _) hr2_le) (add_le_add (le_refl _) hhi2)
  have hdp8_nn : 0 ≤ dp8_hi := le_trans (Nat.cast_nonneg dp8_nat) hdp8_le
  have hdp7_le : (dp7_nat : ℤ) ≤ dp7_hi := by
    dsimp [dp7_nat, dp7_hi]; push_cast
    exact max_le_max
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hdp8_le hb_nn)
        (mul_le_mul_of_nonneg_left hr2_le ha_nn)) hr3_le)
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hdp8_le ha_nn)
        (mul_le_mul_of_nonneg_left hhi2 ha_nn)) hhi3)
  have hdp7_nn : 0 ≤ dp7_hi := le_trans (Nat.cast_nonneg dp7_nat) hdp7_le
  have hdp6_le : (dp6_nat : ℤ) ≤ dp6_hi := by
    rw [Nat.cast_max]; push_cast
    exact max_le_max
      (add_le_add
        (add_le_add
          (add_le_add (mul_le_mul_of_nonneg_right hdp7_le hb_nn)
            (mul_le_mul hdp8_le hr2_le hr2_nn hdp8_nn))
          (mul_le_mul_of_nonneg_left hr3_le ha_nn))
        hr4_le)
      (add_le_add
        (add_le_add
          (add_le_add (mul_le_mul_of_nonneg_right hdp7_le ha_nn)
            (mul_le_mul hdp8_le hhi2 hl2_nn hdp8_nn))
          (mul_le_mul_of_nonneg_left hhi3 ha_nn))
        hhi4)
  have hdp6_nn : 0 ≤ dp6_hi := le_trans (Nat.cast_nonneg dp6_nat) hdp6_le
  have hb6 : a * r5 + l2 * r4 + l3 * r3 + l4 * r2 + l5 * b ≤
      a * (w5_hi - l5) + hi2 * r4_hi + l3r3_hi + hi4 * r2_hi + l5 * b :=
    add_le_add
      (add_le_add
        (add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left hr5_le_sub ha_nn)
            (mul_le_mul hhi2 hr4_le hr4_nn hi2_nn))
          hl3r3_le)
        (mul_le_mul hhi4 hr2_le hr2_nn hi4_nn))
      (le_refl _)
  have hb7 : l2 * r5 + l3 * r4 + l4 * r3 + l5 * r2 ≤
      hi2 * (w5_hi - l5) + hi3 * r4_hi + hi4 * r3_hi + l5 * r2_hi :=
    add_le_add
      (add_le_add
        (add_le_add (mul_le_mul hhi2 hr5_le_sub hr5_nn hi2_nn)
          (mul_le_mul hhi3 hr4_le hr4_nn hi3_nn))
        (mul_le_mul hhi4 hr3_le hr3_nn hi4_nn))
      (mul_le_mul_of_nonneg_left hr2_le hl5_nn)
  have hb8 : l3 * r5 + l4 * r4 + l5 * r3 ≤
      hi3 * (w5_hi - l5) + l4r4_hi + l5 * r3_hi :=
    add_le_add
      (add_le_add (mul_le_mul hhi3 hr5_le_sub hr5_nn hi3_nn) hl4r4_le)
      (mul_le_mul_of_nonneg_left hr3_le hl5_nn)
  have hb9 : l4 * r5 + l5 * r4 ≤ hi4 * (w5_hi - l5) + l5 * r4_hi :=
    add_le_add (mul_le_mul hhi4 hr5_le_sub hr5_nn hi4_nn)
      (mul_le_mul_of_nonneg_left hr4_le hl5_nn)
  have hb10 : l5 * r5 ≤ l5 * (w5_hi - l5) :=
    mul_le_mul_of_nonneg_left hr5_le_sub hl5_nn
  have hm6 : (dp6_nat : ℤ) * (a * r5 + l2 * r4 + l3 * r3 + l4 * r2 + l5 * b) ≤
      dp6_hi * (a * (w5_hi - l5) + hi2 * r4_hi + l3r3_hi + hi4 * r2_hi + l5 * b) :=
    mul_le_mul hdp6_le hb6 (by positivity) hdp6_nn
  have hm7 : (dp7_nat : ℤ) * (l2 * r5 + l3 * r4 + l4 * r3 + l5 * r2) ≤
      dp7_hi * (hi2 * (w5_hi - l5) + hi3 * r4_hi + hi4 * r3_hi + l5 * r2_hi) :=
    mul_le_mul hdp7_le hb7 (by positivity) hdp7_nn
  have hm8 : (dp8_nat : ℤ) * (l3 * r5 + l4 * r4 + l5 * r3) ≤
      dp8_hi * (hi3 * (w5_hi - l5) + l4r4_hi + l5 * r3_hi) :=
    mul_le_mul hdp8_le hb8 (by positivity) hdp8_nn
  have hm9 : a * (l4 * r5 + l5 * r4) ≤ a * (hi4 * (w5_hi - l5) + l5 * r4_hi) :=
    mul_le_mul_of_nonneg_left hb9 ha_nn
  set C0 : ℤ := dp6_hi * (a * w5_hi + hi2 * r4_hi + l3r3_hi + hi4 * r2_hi) +
                dp7_hi * (hi2 * w5_hi + hi3 * r4_hi + hi4 * r3_hi) +
                dp8_hi * (hi3 * w5_hi + l4r4_hi) +
                a * (hi4 * w5_hi)
  set C1 : ℤ := dp6_hi * (b - a) + dp7_hi * (r2_hi - hi2) + dp8_hi * (r3_hi - hi3) +
                a * (r4_hi - hi4) + w5_hi
  have hquad : ((dp6_nat * (F.l 1 * F.r 5 + F.l 2 * F.r 4 + F.l 3 * F.r 3 + F.l 4 * F.r 2 + F.l 5 * F.r 1) +
      dp7_nat * (F.l 2 * F.r 5 + F.l 3 * F.r 4 + F.l 4 * F.r 3 + F.l 5 * F.r 2) +
      dp8_nat * (F.l 3 * F.r 5 + F.l 4 * F.r 4 + F.l 5 * F.r 3) +
      F.l 1 * (F.l 4 * F.r 5 + F.l 5 * F.r 4) +
      F.l 5 * F.r 5 : ℕ) : ℤ) ≤ evalQuadInt (-1) C1 C0 l5 := by
    push_cast
    calc
      (dp6_nat : ℤ) * (a * r5 + l2 * r4 + l3 * r3 + l4 * r2 + l5 * b) +
          (dp7_nat : ℤ) * (l2 * r5 + l3 * r4 + l4 * r3 + l5 * r2) +
          (dp8_nat : ℤ) * (l3 * r5 + l4 * r4 + l5 * r3) +
          a * (l4 * r5 + l5 * r4) + l5 * r5
        ≤ dp6_hi * (a * (w5_hi - l5) + hi2 * r4_hi + l3r3_hi + hi4 * r2_hi + l5 * b) +
            dp7_hi * (hi2 * (w5_hi - l5) + hi3 * r4_hi + hi4 * r3_hi + l5 * r2_hi) +
            dp8_hi * (hi3 * (w5_hi - l5) + l4r4_hi + l5 * r3_hi) +
            a * (hi4 * (w5_hi - l5) + l5 * r4_hi) +
            l5 * (w5_hi - l5) :=
          add_le_add (add_le_add (add_le_add (add_le_add hm6 hm7) hm8) hm9) hb10
      _ = evalQuadInt (-1) C1 C0 l5 := by unfold evalQuadInt; dsimp [C0, C1]; ring
  exact hquad.trans (le_maxQuadRange (by omega) hl5_nn hl5_le_w5)

/-- 6-tuple box `(lo2, hi2, lo3, hi3, lo4, hi4)` for `n = 10`. -/
structure Box10 where
  lo2 : ℤ
  hi2 : ℤ
  lo3 : ℤ
  hi3 : ℤ
  lo4 : ℤ
  hi4 : ℤ

/-- Fuel-bounded tail-recursive 3D adaptive bisection stack verifier for `n = 10`. -/
def checkStack10 : ℕ → ℤ → ℤ → ℤ → ℤ → List Box10 → Bool
  | _, _, _, _, _, [] => true
  | 0, _, _, _, _, _ :: _ => false
  | fuel + 1, q, a, b, target, bx :: rest =>
      let w2 := a * b
      if w2 < bx.lo2 then checkStack10 fuel q a b target rest
      else
        let hi2 := min bx.hi2 w2
        if hi2 < bx.lo2 then checkStack10 fuel q a b target rest
        else
          let w3_hi := a * w2 - (a - b) * bx.lo2
          if w3_hi < bx.lo3 then checkStack10 fuel q a b target rest
          else
            let hi3 := min bx.hi3 w3_hi
            if hi3 < bx.lo3 then checkStack10 fuel q a b target rest
            else
              let l2r2_hi := maxQuadRange (-1) w2 0 bx.lo2 hi2
              let w4_hi := a * w3_hi - (a - b) * bx.lo3 + l2r2_hi
              if w4_hi < bx.lo4 then checkStack10 fuel q a b target rest
              else
                let hi4 := min bx.hi4 w4_hi
                if hi4 < bx.lo4 then checkStack10 fuel q a b target rest
                else
                  if ubBox10 a b bx.lo2 hi2 bx.lo3 hi3 bx.lo4 hi4 ≤ target then
                    checkStack10 fuel q a b target rest
                  else
                    let d2 := hi2 - bx.lo2
                    let d3 := hi3 - bx.lo3
                    let d4 := hi4 - bx.lo4
                    if 0 < d2 ∧ d4 ≤ d2 * (q * q) ∧ d3 ≤ d2 * q then
                      let mid := (bx.lo2 + hi2) / 2
                      checkStack10 fuel q a b target
                        ({ lo2 := bx.lo2, hi2 := mid, lo3 := bx.lo3, hi3 := hi3,
                           lo4 := bx.lo4, hi4 := hi4 } ::
                         { lo2 := mid + 1, hi2 := hi2, lo3 := bx.lo3, hi3 := hi3,
                           lo4 := bx.lo4, hi4 := hi4 } :: rest)
                    else if 0 < d3 ∧ d4 ≤ d3 * q then
                      let mid := (bx.lo3 + hi3) / 2
                      checkStack10 fuel q a b target
                        ({ lo2 := bx.lo2, hi2 := hi2, lo3 := bx.lo3, hi3 := mid,
                           lo4 := bx.lo4, hi4 := hi4 } ::
                         { lo2 := bx.lo2, hi2 := hi2, lo3 := mid + 1, hi3 := hi3,
                           lo4 := bx.lo4, hi4 := hi4 } :: rest)
                    else if 0 < d4 then
                      let mid := (bx.lo4 + hi4) / 2
                      checkStack10 fuel q a b target
                        ({ lo2 := bx.lo2, hi2 := hi2, lo3 := bx.lo3, hi3 := hi3,
                           lo4 := bx.lo4, hi4 := mid } ::
                         { lo2 := bx.lo2, hi2 := hi2, lo3 := bx.lo3, hi3 := hi3,
                           lo4 := mid + 1, hi4 := hi4 } :: rest)
                    else
                      false

lemma checkStack10_sound {q : ℕ} (F : FeasibleProfile q 10) (hrl : F.r 1 ≤ F.l 1) :
    ∀ {fuel : ℕ} {qZ target : ℤ} {stack : List Box10},
      checkStack10 fuel qZ (F.l 1 : ℤ) (F.r 1 : ℤ) target stack = true →
      (∃ box ∈ stack,
        box.lo2 ≤ (F.l 2 : ℤ) ∧ (F.l 2 : ℤ) ≤ box.hi2 ∧
        box.lo3 ≤ (F.l 3 : ℤ) ∧ (F.l 3 : ℤ) ≤ box.hi3 ∧
        box.lo4 ≤ (F.l 4 : ℤ) ∧ (F.l 4 : ℤ) ≤ box.hi4) →
      (F.size : ℤ) ≤ target
  | 0, _, _, [], _, ⟨_, hmem, _⟩ => by simp at hmem
  | 0, _, _, _ :: _, hchk, _ => by simp [checkStack10] at hchk
  | fuel + 1, qZ, target, bx :: rest, hchk, ⟨box, hmem, hbox⟩ => by
      set a : ℤ := (F.l 1 : ℤ)
      set b : ℤ := (F.r 1 : ℤ)
      have hba : b ≤ a := by dsimp [a, b]; exact_mod_cast hrl
      have h2_eq : (F.l 2 : ℤ) + (F.r 2 : ℤ) = a * b := by
        have h2 := F.level_step 2 (by decide) (by decide)
        rw [sum_Icc_expand_1_1] at h2
        change F.l 2 + F.r 2 = F.l 1 * F.r 1 at h2
        dsimp only [a, b]; exact_mod_cast h2
      have h3_eq : (F.l 3 : ℤ) + (F.r 3 : ℤ) = a * (a * b) - (a - b) * (F.l 2 : ℤ) := by
        have h3 := F.level_step 3 (by decide) (by decide)
        rw [sum_Icc_expand_1_2] at h3
        change F.l 3 + F.r 3 = F.l 1 * F.r 2 + F.l 2 * F.r 1 at h3
        have h3Z : (F.l 3 : ℤ) + (F.r 3 : ℤ) = a * (F.r 2 : ℤ) + (F.l 2 : ℤ) * b := by
          dsimp only [a, b]; exact_mod_cast h3
        have hr2 : (F.r 2 : ℤ) = a * b - (F.l 2 : ℤ) := by linarith
        rw [hr2] at h3Z; ring_nf at h3Z ⊢; exact h3Z
      have h4_eq : (F.l 4 : ℤ) + (F.r 4 : ℤ) =
          a * ((F.l 3 : ℤ) + (F.r 3 : ℤ)) - (a - b) * (F.l 3 : ℤ) + (F.l 2 : ℤ) * (F.r 2 : ℤ) := by
        have h4 := F.level_step 4 (by decide) (by decide)
        rw [sum_Icc_expand_1_3] at h4
        change F.l 4 + F.r 4 = F.l 1 * F.r 3 + F.l 2 * F.r 2 + F.l 3 * F.r 1 at h4
        have h4Z : (F.l 4 : ℤ) + (F.r 4 : ℤ) =
            a * (F.r 3 : ℤ) + (F.l 2 : ℤ) * (F.r 2 : ℤ) + (F.l 3 : ℤ) * b := by
          dsimp only [a, b]; exact_mod_cast h4
        have hr3 : (F.r 3 : ℤ) = ((F.l 3 : ℤ) + (F.r 3 : ℤ)) - (F.l 3 : ℤ) := by ring
        rw [hr3] at h4Z; ring_nf at h4Z ⊢; exact h4Z
      have pass_rest : ∀ {extra : List Box10},
          checkStack10 fuel qZ a b target (extra ++ rest) = true →
          box ∈ rest → (F.size : ℤ) ≤ target := by
        intro extra hchk' hmem_rest
        exact checkStack10_sound F hrl hchk'
          ⟨box, List.mem_append_right extra hmem_rest, hbox⟩
      dsimp [checkStack10] at hchk
      rcases List.mem_cons.mp hmem with hbox_eq | hmem_rest
      · subst box
        rcases hbox with ⟨hlo2, hhi2_in, hlo3, hhi3_in, hlo4, hhi4_in⟩
        have hw2_ge : (F.l 2 : ℤ) ≤ a * b := by
          have : (0 : ℤ) ≤ (F.r 2 : ℤ) := Nat.cast_nonneg _
          linarith
        have hnot1 : ¬ (a * b < bx.lo2) := by linarith
        simp only [hnot1, ↓reduceIte] at hchk
        set hi2 : ℤ := min bx.hi2 (a * b)
        have hhi2 : (F.l 2 : ℤ) ≤ hi2 := le_min hhi2_in hw2_ge
        have hnot2 : ¬ (hi2 < bx.lo2) := by linarith
        simp only [hnot2, ↓reduceIte] at hchk
        set w3_hi : ℤ := a * (a * b) - (a - b) * bx.lo2
        have hw3_le_hi : (F.l 3 : ℤ) + (F.r 3 : ℤ) ≤ w3_hi := by
          dsimp [w3_hi]; nlinarith
        have hw3_ge : (F.l 3 : ℤ) ≤ w3_hi := by
          have : (0 : ℤ) ≤ (F.r 3 : ℤ) := Nat.cast_nonneg _
          linarith
        have hnot3 : ¬ (w3_hi < bx.lo3) := by linarith
        simp only [hnot3, ↓reduceIte] at hchk
        set hi3 : ℤ := min bx.hi3 w3_hi
        have hhi3 : (F.l 3 : ℤ) ≤ hi3 := le_min hhi3_in hw3_ge
        have hnot4 : ¬ (hi3 < bx.lo3) := by linarith
        simp only [hnot4, ↓reduceIte] at hchk
        set l2r2_hi : ℤ := maxQuadRange (-1) (a * b) 0 bx.lo2 hi2
        set w4_hi : ℤ := a * w3_hi - (a - b) * bx.lo3 + l2r2_hi
        have hl2r2_le : (F.l 2 : ℤ) * (F.r 2 : ℤ) ≤ l2r2_hi := by
          have heq : (F.l 2 : ℤ) * (F.r 2 : ℤ) = evalQuadInt (-1) (a * b) 0 (F.l 2 : ℤ) := by
            unfold evalQuadInt
            have : (F.r 2 : ℤ) = a * b - (F.l 2 : ℤ) := by linarith
            rw [this]; ring
          rw [heq]; exact le_maxQuadRange (by omega) hlo2 hhi2
        have hw4_ge : (F.l 4 : ℤ) ≤ w4_hi := by
          have hr4_nn : (0 : ℤ) ≤ (F.r 4 : ℤ) := Nat.cast_nonneg _
          have h1 : a * ((F.l 3 : ℤ) + (F.r 3 : ℤ)) ≤ a * w3_hi :=
            mul_le_mul_of_nonneg_left hw3_le_hi (by linarith)
          have h2 : (a - b) * bx.lo3 ≤ (a - b) * (F.l 3 : ℤ) :=
            mul_le_mul_of_nonneg_left hlo3 (by linarith)
          dsimp [w4_hi]; linarith
        have hnot5 : ¬ (w4_hi < bx.lo4) := by linarith
        simp only [hnot5, ↓reduceIte] at hchk
        set hi4 : ℤ := min bx.hi4 w4_hi
        have hhi4 : (F.l 4 : ℤ) ≤ hi4 := le_min hhi4_in hw4_ge
        have hnot6 : ¬ (hi4 < bx.lo4) := by linarith
        simp only [hnot6, ↓reduceIte] at hchk
        by_cases hub : ubBox10 a b bx.lo2 hi2 bx.lo3 hi3 bx.lo4 hi4 ≤ target
        · exact (ubBox10_sound F hrl hlo2 hhi2 hlo3 hhi3 hlo4 hhi4).trans hub
        · simp only [hub, ↓reduceIte] at hchk
          by_cases hsp2 : 0 < hi2 - bx.lo2 ∧
              hi4 - bx.lo4 ≤ (hi2 - bx.lo2) * (qZ * qZ) ∧
              hi3 - bx.lo3 ≤ (hi2 - bx.lo2) * qZ
          · simp only [hsp2] at hchk
            set mid := (bx.lo2 + hi2) / 2
            by_cases hmid : (F.l 2 : ℤ) ≤ mid
            · exact checkStack10_sound F hrl hchk
                ⟨{ lo2 := bx.lo2, hi2 := mid, lo3 := bx.lo3, hi3 := hi3,
                   lo4 := bx.lo4, hi4 := hi4 },
                 List.mem_cons_self, hlo2, hmid, hlo3, hhi3, hlo4, hhi4⟩
            · have hmid' : mid + 1 ≤ (F.l 2 : ℤ) := by
                have : mid < (F.l 2 : ℤ) := lt_of_not_ge hmid; linarith
              exact checkStack10_sound F hrl hchk
                ⟨{ lo2 := mid + 1, hi2 := hi2, lo3 := bx.lo3, hi3 := hi3,
                   lo4 := bx.lo4, hi4 := hi4 },
                 List.mem_cons_of_mem _ List.mem_cons_self,
                 hmid', hhi2, hlo3, hhi3, hlo4, hhi4⟩
          · simp only [hsp2, ↓reduceIte] at hchk
            by_cases hsp3 : 0 < hi3 - bx.lo3 ∧ hi4 - bx.lo4 ≤ (hi3 - bx.lo3) * qZ
            · simp only [hsp3] at hchk
              set mid := (bx.lo3 + hi3) / 2
              by_cases hmid : (F.l 3 : ℤ) ≤ mid
              · exact checkStack10_sound F hrl hchk
                  ⟨{ lo2 := bx.lo2, hi2 := hi2, lo3 := bx.lo3, hi3 := mid,
                     lo4 := bx.lo4, hi4 := hi4 },
                   List.mem_cons_self, hlo2, hhi2, hlo3, hmid, hlo4, hhi4⟩
              · have hmid' : mid + 1 ≤ (F.l 3 : ℤ) := by
                  have : mid < (F.l 3 : ℤ) := lt_of_not_ge hmid; linarith
                exact checkStack10_sound F hrl hchk
                  ⟨{ lo2 := bx.lo2, hi2 := hi2, lo3 := mid + 1, hi3 := hi3,
                     lo4 := bx.lo4, hi4 := hi4 },
                   List.mem_cons_of_mem _ List.mem_cons_self,
                   hlo2, hhi2, hmid', hhi3, hlo4, hhi4⟩
            · simp only [hsp3, ↓reduceIte] at hchk
              by_cases hsp4 : 0 < hi4 - bx.lo4
              · simp only [hsp4, ↓reduceIte] at hchk
                set mid := (bx.lo4 + hi4) / 2
                by_cases hmid : (F.l 4 : ℤ) ≤ mid
                · exact checkStack10_sound F hrl hchk
                    ⟨{ lo2 := bx.lo2, hi2 := hi2, lo3 := bx.lo3, hi3 := hi3,
                       lo4 := bx.lo4, hi4 := mid },
                     List.mem_cons_self, hlo2, hhi2, hlo3, hhi3, hlo4, hmid⟩
                · have hmid' : mid + 1 ≤ (F.l 4 : ℤ) := by
                    have : mid < (F.l 4 : ℤ) := lt_of_not_ge hmid; linarith
                  exact checkStack10_sound F hrl hchk
                    ⟨{ lo2 := bx.lo2, hi2 := hi2, lo3 := bx.lo3, hi3 := hi3,
                       lo4 := mid + 1, hi4 := hi4 },
                     List.mem_cons_of_mem _ List.mem_cons_self,
                     hlo2, hhi2, hlo3, hhi3, hmid', hhi4⟩
              · simp only [hsp4, ↓reduceIte] at hchk
                exact False.elim (Bool.false_ne_true hchk)
      · -- `box ∈ rest`: step sequentially through the 10 `if` guards
        set hi2 : ℤ := min bx.hi2 (a * b)
        set w3_hi : ℤ := a * (a * b) - (a - b) * bx.lo2
        set hi3 : ℤ := min bx.hi3 w3_hi
        set l2r2_hi : ℤ := maxQuadRange (-1) (a * b) 0 bx.lo2 hi2
        set w4_hi : ℤ := a * w3_hi - (a - b) * bx.lo3 + l2r2_hi
        set hi4 : ℤ := min bx.hi4 w4_hi
        by_cases c1 : a * b < bx.lo2
        · simp only [c1, ↓reduceIte] at hchk; exact pass_rest (extra := []) hchk hmem_rest
        · simp only [c1, ↓reduceIte] at hchk
          by_cases c2 : hi2 < bx.lo2
          · simp only [c2, ↓reduceIte] at hchk; exact pass_rest (extra := []) hchk hmem_rest
          · simp only [c2, ↓reduceIte] at hchk
            by_cases c3 : w3_hi < bx.lo3
            · simp only [c3, ↓reduceIte] at hchk; exact pass_rest (extra := []) hchk hmem_rest
            · simp only [c3, ↓reduceIte] at hchk
              by_cases c4 : hi3 < bx.lo3
              · simp only [c4, ↓reduceIte] at hchk; exact pass_rest (extra := []) hchk hmem_rest
              · simp only [c4, ↓reduceIte] at hchk
                by_cases c5 : w4_hi < bx.lo4
                · simp only [c5, ↓reduceIte] at hchk; exact pass_rest (extra := []) hchk hmem_rest
                · simp only [c5, ↓reduceIte] at hchk
                  by_cases c6 : hi4 < bx.lo4
                  · simp only [c6, ↓reduceIte] at hchk; exact pass_rest (extra := []) hchk hmem_rest
                  · simp only [c6, ↓reduceIte] at hchk
                    by_cases c7 : ubBox10 a b bx.lo2 hi2 bx.lo3 hi3 bx.lo4 hi4 ≤ target
                    · simp only [c7, ↓reduceIte] at hchk
                      exact pass_rest (extra := []) hchk hmem_rest
                    · simp only [c7, ↓reduceIte] at hchk
                      by_cases c8 : 0 < hi2 - bx.lo2 ∧
                          hi4 - bx.lo4 ≤ (hi2 - bx.lo2) * (qZ * qZ) ∧
                          hi3 - bx.lo3 ≤ (hi2 - bx.lo2) * qZ
                      · simp only [c8] at hchk
                        exact pass_rest (extra := [_, _]) hchk hmem_rest
                      · simp only [c8, ↓reduceIte] at hchk
                        by_cases c9 : 0 < hi3 - bx.lo3 ∧ hi4 - bx.lo4 ≤ (hi3 - bx.lo3) * qZ
                        · simp only [c9] at hchk
                          exact pass_rest (extra := [_, _]) hchk hmem_rest
                        · simp only [c9, ↓reduceIte] at hchk
                          by_cases c10 : 0 < hi4 - bx.lo4
                          · simp only [c10, ↓reduceIte] at hchk
                            exact pass_rest (extra := [_, _]) hchk hmem_rest
                          · simp only [c10, ↓reduceIte] at hchk
                            exact False.elim (Bool.false_ne_true hchk)

end TruthMines.NonOverlappingCodes
