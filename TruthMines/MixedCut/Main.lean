module

public import TruthMines.MixedCut.Gates
public import TruthMines.ModularCorrelation.Main
public import Mathlib.Data.Nat.Choose.Sum

/-!
# A size bound for mixed covers of majority
-/

@[expose] public section

noncomputable section

namespace TruthMines.MixedCut

open Finset

open scoped BigOperators

/-- The fully proved input bound specialized to the three-element field. -/
theorem ternary_bound : TernaryBound := by
  intro n m d _ hm hunit hd P hP f u hf hu hz
  have h := ModularCorrelation.modular_correlation hm hunit hd P hP f u hf hu hz
  simpa only [ModularCorrelation.phaseSum, ModularCorrelation.value, value,
    ModularCorrelation.decay, ModularCorrelation.width, ZMod.card,
    show (3:ℕ)-1 = 2 by decide] using h

variable {n r b t h s w : ℕ}

/-- The mixed exponential sum with no hypothesis: the sign of a binary
polynomial and the indicator of a simultaneous ternary system against a
nontrivial character of period five. -/
theorem mixed_sum {q d : ℕ} {ω : ℂ} (hd : 1 ≤ d) (hw : Fifth ω)
    {P : Poly n 2} (hP : P.totalDegree ≤ r)
    {Q : Fin q → Poly n 3} (hQ : ∀ i, (Q i).totalDegree ≤ d) :
    ‖𝔼 x, sign (value P x) * bit (vals Q x = 0) * ω^x.card‖ ≤ 16 * rate r d ^ n :=
  mixed_estimate ternary_bound hd r hw hP hQ

/-- The two prime components of a polynomial modulo six: a binary sign
and a ternary phase against a nontrivial character of period five. -/
theorem phase_sum {d : ℕ} {ω ζ : ℂ} (hd : 1 ≤ d) (hw : Fifth ω) (hζ : ζ^3 = 1)
    {P : Poly n 2} (hP : P.totalDegree ≤ r) {Q : Poly n 3} (hQ : Q.totalDegree ≤ d) :
    ‖𝔼 x, sign (value P x) * ζ^(value Q x).val * ω^x.card‖ ≤ 48 * rate r d ^ n := by
  have hn : ‖ζ‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : (3:ℕ) ≠ 0)).mp
    rw [← norm_pow, hζ, norm_one]
  let S (a : ZMod 3) : Fin 1 → Poly n 3 := fun _ => Q - MvPolynomial.C a
  have hS (a : ZMod 3) : ∀ i, (S a i).totalDegree ≤ d := by
    intro i
    refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    rw [MvPolynomial.totalDegree_C]
    exact max_le hQ (Nat.zero_le d)
  have hv (a : ZMod 3) (x : Point n) : vals (S a) x = 0 ↔ value Q x = a := by
    rw [vals_zero]
    constructor
    · intro h
      have h0 := h 0
      simpa [S, value, sub_eq_zero] using h0
    · intro h i
      simp [S, value, ← h]
  have hb (a : ZMod 3) (x : Point n) :
      bit (vals (S a) x = 0) = if value Q x = a then 1 else 0 := by
    unfold bit
    exact if_congr (hv a x) rfl rfl
  have he (x : Point n) : sign (value P x) * ζ^(value Q x).val * ω^x.card =
      ∑ a : ZMod 3, ζ^a.val * (sign (value P x) * bit (vals (S a) x = 0) * ω^x.card) := by
    simp only [hb]
    rw [sum_eq_single (value Q x)]
    · simp only [ite_true, mul_one]
      ring
    · intro a _ ha
      simp [Ne.symm ha]
    · intro hx
      exact (hx (mem_univ _)).elim
  simp only [he]
  rw [expect_sum_comm]
  calc
    _ ≤ ∑ a : ZMod 3, ‖𝔼 x, ζ^a.val *
          (sign (value P x) * bit (vals (S a) x = 0) * ω^x.card)‖ := norm_sum_le _ _
    _ ≤ ∑ _a : ZMod 3, 16 * rate r d ^ n := by
      apply sum_le_sum
      intro a _
      rw [← mul_expect, norm_mul, norm_pow, hn, one_pow, one_mul]
      exact mixed_sum hd hw hP (hS a)
    _ = 48 * rate r d ^ n := by
      rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      norm_num
      ring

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

/-- A cover of majority by sets, each with small mass on any layer below
which it is empty, has many members. -/
theorem cover_count {E : Fin w → Point n → Prop} [∀ i, DecidablePred (E i)]
    (hb : ∀ i (u : ℕ), (∀ x, E i x → u ≤ x.card) →
      2^b * (univ.filter fun x : Point n => E i x ∧ x.card = u).card ≤ 2^n)
    (hc : ∀ x : Point n, (∃ i, E i x) ↔ n ≤ 2*x.card) :
    2^b ≤ (n+1)*w := by
  let u := n - n/2
  let S := (univ : Point n).powersetCard u
  let V := fun i => univ.filter fun x : Point n => E i x ∧ x.card = u
  have sub : S ⊆ univ.biUnion V := by
    intro x hx
    have hx' : x.card = u := (mem_powersetCard.mp hx).2
    obtain ⟨i, hi⟩ := (hc x).mpr (by unfold u at hx'; omega)
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hi, hx'⟩⟩
  have bound (i : Fin w) : 2^b * (V i).card ≤ 2^n := by
    apply hb i u
    intro x hx
    have hh := (hc x).mp ⟨i, hx⟩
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

/-- If w terms cover majority exactly then w is at least 2^b/(n+1).
The binary systems have no size bound, even within a single term. -/
theorem mixed_majority (ht : 1 ≤ t)
    (hs : s * 2^(2*b+2) ≤ 3^t) (hp : Regime n r ((2*t)^h) b)
    {E : Fin w → Point n → Prop} (he : Covers n h s r w E) :
    2^b ≤ (n+1)*w := by
  classical
  exact cover_count (fun i u hz => boundary ht hs hp (he.1 i) u hz) he.2

/-- The single-term bound when the ternary part is a circuit of depth at
most h with at most s AND and OR gates. NOT and MOD 3 gates are free. -/
theorem circuit_boundary {l : ℕ} (hl : 1 ≤ l)
    (hs : s * 2^(2*b+2) ≤ 2^l) (hp : Regime n r ((2*l)^h) b)
    {E : Point n → Prop} [DecidablePred E] (he : CircuitTerm n h s r E)
    (u : ℕ) (hz : ∀ x, E x → u ≤ x.card) :
    2^b * (univ.filter fun x : Point n => E x ∧ x.card = u).card ≤ 2^n := by
  obtain ⟨ω, hw⟩ := exists_fifth
  have hbound := circuit_pairs ternary_bound hw hl hs hp he u
  rw [boundary_mass hw E u hz] at hbound
  exact mass_to_card hbound

/-- An OR of w terms, each a system of binary polynomial equations of degree
at most r together with a circuit over AND, OR, NOT and MOD 3 gates of depth
at most h with at most s AND and OR gates, needs w at least 2^b/(n+1) to
compute majority. -/
theorem circuit_majority {l : ℕ} (hl : 1 ≤ l)
    (hs : s * 2^(2*b+2) ≤ 2^l) (hp : Regime n r ((2*l)^h) b)
    {E : Fin w → Point n → Prop} (he : CircuitCovers n h s r w E) :
    2^b ≤ (n+1)*w := by
  classical
  exact cover_count (fun i u hz => circuit_boundary hl hs hp (he.1 i) u hz) he.2

/-- One explicit choice of the parameters in `circuit_majority`: linear
binary equations and ternary circuits of depth at most two with at most
2^54 AND and OR gates. At n = 5125 * 2^55 this is more than 6 * 10^9 terms. -/
theorem circuit_instance (hn : 5125 * 2^55 ≤ n)
    {E : Fin w → Point n → Prop} (he : CircuitCovers n 2 (2^54) 1 w E) :
    2^100 ≤ (n+1)*w :=
  circuit_majority (l := 256) (by norm_num) (by norm_num)
    ⟨by norm_num, le_trans (by norm_num [block]) hn⟩ he


/-- The linear binary equations that fix every coordinate of a set to one. -/
def pins (S : Point n) (j : Fin n) : Poly n 2 :=
  if j ∈ S then MvPolynomial.X j + 1 else 0

lemma pins_degree (S : Point n) (hr : 1 ≤ r) (j : Fin n) :
    (pins S j).totalDegree ≤ r := by
  unfold pins
  split_ifs
  · refine (MvPolynomial.totalDegree_add _ _).trans ?_
    rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_one]
    exact max_le hr (Nat.zero_le r)
  · simp

lemma pins_zero (S x : Point n) : (∀ j, value (pins S j) x = 0) ↔ S ⊆ x := by
  constructor
  · intro hall j hj
    have h := hall j
    simp only [pins, hj, ite_true, value, map_add, MvPolynomial.eval_X, map_one] at h
    by_contra hjx
    simp [hjx] at h
  · intro hsub j
    by_cases hj : j ∈ S
    · simp only [pins, hj, ite_true, value, map_add, MvPolynomial.eval_X, hsub hj, map_one]
      decide
    · simp [pins, hj, value]

/-- A point has majority weight exactly when it contains one of the sets
of n - n/2 coordinates. -/
lemma half_sets (hn : 1 ≤ n) :
    ∃ (w : ℕ) (S : Fin w → Point n), (∀ i, (S i).Nonempty) ∧
      ∀ x : Point n, (∃ i, S i ⊆ x) ↔ n ≤ 2*x.card := by
  classical
  let u := n - n/2
  let T := (univ : Point n).powersetCard u
  let e := T.equivFin
  have hcard (i : Fin T.card) : (e.symm i).1.card = u :=
    (mem_powersetCard.mp (e.symm i).2).2
  refine ⟨T.card, fun i => (e.symm i).1, fun i => ?_, fun x => ?_⟩
  · apply card_pos.mp
    rw [hcard i]
    unfold u
    omega
  · constructor
    · rintro ⟨i, hi⟩
      have h := card_le_card hi
      rw [hcard i] at h
      unfold u at h
      omega
    · intro hx
      obtain ⟨S, hSx, hSc⟩ := exists_subset_card_eq (show u ≤ x.card by unfold u; omega)
      have hST : S ∈ T := mem_powersetCard.mpr ⟨subset_univ _, hSc⟩
      exact ⟨e ⟨S, hST⟩, by simpa using hSx⟩

/-- Covers in the circuit model exist for every depth bound and every size
bound as soon as linear binary equations are allowed: one term for each set
of n - n/2 coordinates, with the equations fixing these coordinates to one
and a circuit that outputs one of them. So the hypotheses of
`circuit_majority` hold for actual covers whenever r is at least one. -/
theorem exists_circuit_cover (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ∃ (w : ℕ) (E : Fin w → Point n → Prop), CircuitCovers n h s r w E := by
  obtain ⟨w, S, hne, hcov⟩ := half_sets hn
  refine ⟨w, fun i x => S i ⊆ x, fun i => ?_, hcov⟩
  obtain ⟨i0, hi0⟩ := hne i
  refine ⟨n, pins (S i), ⟨0, .nil, .inl i0⟩, pins_degree (S i) hr, Nat.zero_le _,
    Nat.zero_le _, fun x => ?_⟩
  rw [pins_zero]
  constructor
  · intro hsub
    exact ⟨hsub, by simp [Core.Complexity.ACC.Circuit.eval, bits, hsub hi0]⟩
  · exact fun hx => hx.1

/-- Covers in the formula model exist for every depth bound, every size
bound at least one and every r at least one. The ternary part of each term
is the zero leaf. So the hypotheses of `mixed_majority` hold for actual
covers in this range. A formula has size at least one. -/
theorem exists_cover (hn : 1 ≤ n) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ∃ (w : ℕ) (E : Fin w → Point n → Prop), Covers n h s r w E := by
  obtain ⟨w, S, -, hcov⟩ := half_sets hn
  refine ⟨w, fun i x => S i ⊆ x, fun i => ?_, hcov⟩
  refine ⟨n, pins (S i), value (0 : Poly n 3), pins_degree (S i) hr,
    (Three.leaf 0 (by simp)).weaken (Nat.zero_le h) hs, fun x => ?_⟩
  rw [pins_zero]
  simp [value]


end TruthMines.MixedCut
