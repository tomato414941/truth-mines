module

public import TruthMines.ModularSwitch.Scale
public import TruthMines.ModularSwitch.Shift
public import TruthMines.ModularSwitch.Functional
public import TruthMines.ModularSwitch.Symmetric
public import TruthMines.ModularSwitch.Restrict
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Arbitrary accepting sets with a prime-power bottom and two primes at the top
-/

@[expose] public section

noncomputable section

namespace TruthMines.ModularSwitch

open Finset

/-- A finite exponential lower bound for every nonconstant weight test
modulo q. Here p and r are distinct primes, both coprime to q. The top
modulus is p^a r^b and the bottom modulus is p^c. -/
theorem modular_switch {p r a b c n N s q : ℕ} [Fact p.Prime] [Fact r.Prime]
    (hpr : p ≠ r) (hq : 2 ≤ q) (hcop : Nat.Coprime q (p*r))
    (hn : copies (p^a) (p^c) * (N+q) ≤ n)
    (C : Bank n s (p^c)) (A : ZMod (p^a * r^b) → Bool) (R : ZMod q → Bool)
    (hR : ∃ u v, R u ≠ R v) (h : Computes C A R) :
    (p^c)^N ≤ (1+s*p^c)^((r^b-1) * tests (p^a) (p^c)) * (p^c-1)^N := by
  have hp := (Fact.out : Nat.Prime p)
  have hr := (Fact.out : Nat.Prime r)
  have h₁ := (Nat.coprime_primes hp hr).mpr hpr
  obtain ⟨h₂, h₃⟩ := Nat.coprime_mul_iff_right.mp hcop
  let K := AlgebraicClosure (ZMod r)
  have hm : ((p^c:ℕ) : K) ≠ 0 :=
    mt (CharP.cast_eq_zero_iff K r _).mp
      (hr.coprime_iff_not_dvd.mp (h₁.symm.pow_right c))
  have hk : (q:K) ≠ 0 :=
    mt (CharP.cast_eq_zero_iff K r _).mp (hr.coprime_iff_not_dvd.mp h₃.symm)
  have : NeZero q := ⟨by omega⟩
  have : NeZero ((p^c:ℕ) : K) := ⟨hm⟩
  have : NeZero (q:K) := ⟨hk⟩
  obtain ⟨ζ, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (p^c)
  obtain ⟨ξ, hx⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K q
  obtain ⟨e⟩ := exists_layout hn
  obtain ⟨S, hS, hs⟩ := shifted_list (g := fun y => R (y : ZMod q)) hz hm
    ((h₁.pow_left a).pow_right b) rfl e h
  have hJ : Nat.Coprime (p^a * p^c) q :=
    Nat.coprime_mul_iff_left.mpr ⟨h₂.symm.pow_left a, h₂.symm.pow_left c⟩
  have hs' (j : ZMod q) : InList (wave ζ) S
      (fun x : Point N => profile K (p^a*p^c) R ((x.card : ZMod q) + j)) := by
    have hj := hs j.val j.val_lt.le
    simpa only [profile, Nat.cast_mul, Nat.cast_add, ZMod.natCast_zmod_val] using hj
  obtain ⟨η, he, hne, hf⟩ := extract hx hk (profile_varies hJ hR) hs'
  exact (frequency_lower hz (h₂.symm.pow_left c) he hne hf).trans
    (Nat.mul_le_mul_right _ hS)

/-- For fixed moduli the needed length for s ≥ 2^k is linear in k. -/
theorem size_exponential {p r a b c n k s q : ℕ} [Fact p.Prime] [Fact r.Prime]
    (hpr : p ≠ r) (hb : 0 < b) (hc : 0 < c)
    (hq : 2 ≤ q) (hcop : Nat.Coprime q (p*r))
    (hn : copies (p^a) (p^c) *
      ((p^c-1)*((k+p^c)*((r^b-1)*tests (p^a) (p^c))) + q) ≤ n)
    (C : Bank n s (p^c)) (A : ZMod (p^a * r^b) → Bool) (R : ZMod q → Bool)
    (hR : ∃ u v, R u ≠ R v) (h : Computes C A R) : 2^k ≤ s := by
  have hm : 2 ≤ p^c := (Fact.out : Nat.Prime p).two_le.trans (Nat.le_self_pow hc.ne' p)
  have hr : 2 ≤ r^b := (Fact.out : Nat.Prime r).two_le.trans (Nat.le_self_pow hb.ne' r)
  have hB : 0 < (r^b-1)*tests (p^a) (p^c) :=
    Nat.mul_pos (by omega) (Nat.choose_pos (Nat.le_add_right _ _))
  have he := exponential (k := k+p^c) hm hB (modular_switch hpr hq hcop hn C A R hR h)
  rw [pow_add] at he
  have hlt : 2^k * p^c < 2^k * 2^(p^c) := Nat.mul_lt_mul_of_pos_left
    Nat.lt_two_pow_self (Nat.two_pow_pos _)
  exact Nat.le_of_mul_le_mul_right (by omega : 2^k * p^c ≤ s * p^c) (by omega)

/-- The modulus-six case includes the six cyclic intervals. -/
theorem six_over_three {n N s q : ℕ} (hq : 2 ≤ q) (hcop : Nat.Coprime q 6)
    (hn : 13*(N+q) ≤ n) (C : Bank n s 3) (A : ZMod 6 → Bool) (R : ZMod q → Bool)
    (hR : ∃ u v, R u ≠ R v) (h : Computes C A R) :
    3^N ≤ (1+s*3)^715 * 2^N := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have ht : tests 3 3 = 715 := by decide
  rw [← ht]
  exact modular_switch (p := 3) (r := 2) (a := 1) (b := 1) (c := 1) (N := N)
    (by decide) hq hcop hn C A R hR h

/-- An explicit specialization with no asymptotic notation. -/
theorem six_exponential {n k s q : ℕ} (hq : 2 ≤ q) (hcop : Nat.Coprime q 6)
    (hn : 18590*(k+2) + 13*q ≤ n) (C : Bank n s 3)
    (A : ZMod 6 → Bool) (R : ZMod q → Bool)
    (hR : ∃ u v, R u ≠ R v) (h : Computes C A R) : 2^k ≤ s := by
  have hh := six_over_three (N := 2*((k+2)*715)) hq hcop (by omega) C A R hR h
  have he := exponential (m := 3) (B := 715) (k := k+2) (by decide) (by decide) hh
  rw [pow_add] at he
  omega

/-- A symmetric target, read on inputs of which d are fixed to one. If
its e-th difference with step p^a p^c p^c at the weight d does not
vanish modulo r, then the circuit is exponentially large in e. The
target g is an arbitrary function of the weight. -/
theorem symmetric_switch {p r a b c n e d s : ℕ} [Fact p.Prime] [Fact r.Prime]
    (hpr : p ≠ r) (hn : copies (p^a) (p^c) * (e*p^c) + d ≤ n)
    (C : Bank n s (p^c)) (A : ZMod (p^a * r^b) → Bool) (g : ℕ → Bool)
    (h : ∀ x : Point n, A (C.total x : ZMod (p^a * r^b)) = g x.card)
    (hne : (∑ i ∈ range (e+1), (-1 : ZMod r)^i * (e.choose i : ZMod r) *
      (if g (p^a*p^c*(p^c*i) + d) then 1 else 0)) ≠ 0) :
    (p^c)^e ≤ (1+s*p^c)^((r^b-1) * tests (p^a) (p^c)) * (p^c-1)^e := by
  obtain ⟨n₀, rfl⟩ := Nat.exists_eq_add_of_le' ((Nat.le_add_left d _).trans hn)
  have hn₀ : copies (p^a) (p^c) * (e*p^c + 0) ≤ n₀ := Nat.le_of_add_le_add_right hn
  have hp := (Fact.out : Nat.Prime p)
  have hr := (Fact.out : Nat.Prime r)
  have h₁ := (Nat.coprime_primes hp hr).mpr hpr
  let K := AlgebraicClosure (ZMod r)
  have hm : ((p^c:ℕ) : K) ≠ 0 :=
    mt (CharP.cast_eq_zero_iff K r _).mp
      (hr.coprime_iff_not_dvd.mp (h₁.symm.pow_right c))
  have : NeZero ((p^c:ℕ) : K) := ⟨hm⟩
  obtain ⟨ζ, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (p^c)
  obtain ⟨lay⟩ := exists_layout hn₀
  obtain ⟨S, hS, hs⟩ := shifted_list (C := C.ones) (A := A) (g := fun y => g (y + d)) hz hm
    ((h₁.pow_left a).pow_right b) rfl lay
    (fun x => by rw [ones_total, h, withOnes_card])
  refine (cyclic_lower hz
    (φ := fun w => if g (p^a*p^c*(w + 0) + d) then (1:K) else 0) (hs 0 le_rfl) ?_).trans
    (Nat.mul_le_mul_right _ hS)
  intro hzero
  apply hne
  apply (algebraMap (ZMod r) K).injective
  rw [map_zero, ← hzero]
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_natCast,
    apply_ite (algebraMap (ZMod r) K), map_zero, Nat.add_zero]

/-- Periodicity. If the target takes different values at the weights d
and d + p^a p^c p^c r^k, then the circuit is exponentially large in r^k.
The weight d is arbitrary, up to the room that the switch needs. -/
theorem period_switch {p r a b c n k d s : ℕ} [Fact p.Prime] [Fact r.Prime]
    (hpr : p ≠ r) (hn : copies (p^a) (p^c) * (r^k*p^c) + d ≤ n)
    (C : Bank n s (p^c)) (A : ZMod (p^a * r^b) → Bool) (g : ℕ → Bool)
    (h : ∀ x : Point n, A (C.total x : ZMod (p^a * r^b)) = g x.card)
    (hne : g d ≠ g (p^a*p^c*(p^c*r^k) + d)) :
    (p^c)^(r^k) ≤ (1+s*p^c)^((r^b-1) * tests (p^a) (p^c)) * (p^c-1)^(r^k) := by
  have hr := (Fact.out : Nat.Prime r)
  refine symmetric_switch (e := r^k) hpr hn C A g h ?_
  rw [sum_range_succ, sum_eq_single 0]
  · simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_self,
      neg_one_pow_char_pow, mul_zero, zero_add]
    cases h0 : g d <;> cases h1 : g (p^a*p^c*(p^c*r^k) + d) <;> simp_all
  · intro i hi h0
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr
      (hr.dvd_choose_pow h0 (mem_range.mp hi).ne), mul_zero, zero_mul]
  · intro h0
    exact absurd (mem_range.mpr (Nat.pow_pos hr.pos)) h0

/-- From the counting inequality to an explicit power of two. -/
private theorem gates {m B k s : ℕ} (hm : 2 ≤ m) (hB : 0 < B)
    (h : m^((m-1)*((k+m)*B)) ≤ (1+s*m)^B * (m-1)^((m-1)*((k+m)*B))) : 2^k ≤ s := by
  have he := exponential (k := k+m) hm hB h
  rw [pow_add] at he
  have hlt : 2^k * m < 2^k * 2^m := Nat.mul_lt_mul_of_pos_left
    Nat.lt_two_pow_self (Nat.two_pow_pos _)
  exact Nat.le_of_mul_le_mul_right (by omega : 2^k * m ≤ s * m) (by omega)

/-- A threshold with room above it. Fixing θ - 1 inputs to one puts
the threshold between the first two of the weights that are compared. -/
private theorem threshold_low {p r a b c n e θ s : ℕ} [Fact p.Prime] [Fact r.Prime]
    (hpr : p ≠ r) (he : 0 < e) (hθ : 0 < θ)
    (hn : copies (p^a) (p^c) * (e*p^c) + θ ≤ n + 1)
    (C : Bank n s (p^c)) (A : ZMod (p^a * r^b) → Bool)
    (h : ∀ x : Point n, A (C.total x : ZMod (p^a * r^b)) = decide (θ ≤ x.card)) :
    (p^c)^e ≤ (1+s*p^c)^((r^b-1) * tests (p^a) (p^c)) * (p^c-1)^e := by
  have hp := (Fact.out : Nat.Prime p)
  have hm : 0 < p^c := Nat.pow_pos hp.pos
  have hJ : 0 < p^a*p^c := Nat.mul_pos (Nat.pow_pos hp.pos) hm
  have key : ∑ i ∈ range (e+1), (-1 : ZMod r)^i * (e.choose i : ZMod r) = 0 := by
    have hh := add_pow (-1 : ZMod r) 1 e
    rw [neg_add_cancel, zero_pow he.ne'] at hh
    simpa using hh.symm
  refine symmetric_switch (e := e) (d := θ - 1) hpr (by omega) C A
    (fun y => decide (θ ≤ y)) h ?_
  rw [sum_range_succ'] at key ⊢
  have ht (i : ℕ) : decide (θ ≤ p^a*p^c*(p^c*(i+1)) + (θ - 1)) = true := by
    have hpos : 0 < p^a*p^c*(p^c*(i+1)) := Nat.mul_pos hJ (Nat.mul_pos hm (Nat.succ_pos i))
    exact decide_eq_true (by omega)
  have hf : decide (θ ≤ p^a*p^c*(p^c*0) + (θ - 1)) = false :=
    decide_eq_false (by rw [Nat.mul_zero, Nat.mul_zero]; omega)
  rw [hf]
  simp only [ht, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero]
  intro hz
  rw [hz] at key
  simp at key

/-- Every nontrivial threshold on the weight, from OR at θ = 1 to AND
at θ = n. A threshold near the top is read on the complemented input. -/
theorem threshold_switch {p r a b c n e θ s : ℕ} [Fact p.Prime] [Fact r.Prime]
    (hpr : p ≠ r) (he : 0 < e) (hθ : 0 < θ) (hθn : θ ≤ n)
    (hn : 2*(copies (p^a) (p^c) * (e*p^c)) ≤ n + 1)
    (C : Bank n s (p^c)) (A : ZMod (p^a * r^b) → Bool)
    (h : ∀ x : Point n, A (C.total x : ZMod (p^a * r^b)) = decide (θ ≤ x.card)) :
    (p^c)^e ≤ (1+s*p^c)^((r^b-1) * tests (p^a) (p^c)) * (p^c-1)^e := by
  by_cases hlow : copies (p^a) (p^c) * (e*p^c) + θ ≤ n + 1
  · exact threshold_low hpr he hθ hlow C A h
  · refine threshold_low (θ := n + 1 - θ) hpr he (by omega) (by omega) C.flip
      (fun z => !A z) ?_
    intro x
    have hx := card_finset_fin_le x
    rw [flip_total, h, card_compl, Fintype.card_fin]
    by_cases hd : θ ≤ n - x.card
    · rw [decide_eq_true hd, decide_eq_false (by omega)]
      rfl
    · rw [decide_eq_false hd, decide_eq_true (by omega)]
      rfl

/-- For fixed moduli the length needed for s ≥ 2^k is linear in k,
uniformly in the threshold. -/
theorem threshold_exponential {p r a b c n k θ s : ℕ} [Fact p.Prime] [Fact r.Prime]
    (hpr : p ≠ r) (hb : 0 < b) (hc : 0 < c) (hθ : 0 < θ) (hθn : θ ≤ n)
    (hn : 2*(copies (p^a) (p^c) *
      ((p^c-1)*((k+p^c)*((r^b-1)*tests (p^a) (p^c)))*p^c)) ≤ n + 1)
    (C : Bank n s (p^c)) (A : ZMod (p^a * r^b) → Bool)
    (h : ∀ x : Point n, A (C.total x : ZMod (p^a * r^b)) = decide (θ ≤ x.card)) :
    2^k ≤ s := by
  have hp := (Fact.out : Nat.Prime p)
  have hm : 2 ≤ p^c := hp.two_le.trans (Nat.le_self_pow hc.ne' p)
  have hr : 2 ≤ r^b := (Fact.out : Nat.Prime r).two_le.trans (Nat.le_self_pow hb.ne' r)
  have hB : 0 < (r^b-1)*tests (p^a) (p^c) :=
    Nat.mul_pos (by omega) (Nat.choose_pos (Nat.le_add_right _ _))
  exact gates hm hB (threshold_switch hpr
    (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hB)) hθ hθn hn C A h)

/-- Majority, with ties accepted, is the threshold at half the length. -/
theorem majority_exponential {p r a b c n k s : ℕ} [Fact p.Prime] [Fact r.Prime]
    (hpr : p ≠ r) (hb : 0 < b) (hc : 0 < c)
    (hn : 2*(copies (p^a) (p^c) *
      ((p^c-1)*((k+p^c)*((r^b-1)*tests (p^a) (p^c)))*p^c)) ≤ n + 1)
    (C : Bank n s (p^c)) (A : ZMod (p^a * r^b) → Bool)
    (h : ∀ x : Point n, A (C.total x : ZMod (p^a * r^b)) = decide (n ≤ 2*x.card)) :
    2^k ≤ s := by
  have hp := (Fact.out : Nat.Prime p)
  have hm : 2 ≤ p^c := hp.two_le.trans (Nat.le_self_pow hc.ne' p)
  have hr : 2 ≤ r^b := (Fact.out : Nat.Prime r).two_le.trans (Nat.le_self_pow hb.ne' r)
  have hB : 0 < (r^b-1)*tests (p^a) (p^c) :=
    Nat.mul_pos (by omega) (Nat.choose_pos (Nat.le_add_right _ _))
  have hpos : 0 < copies (p^a) (p^c) *
      ((p^c-1)*((k+p^c)*((r^b-1)*tests (p^a) (p^c)))*p^c) :=
    Nat.mul_pos (Nat.add_pos_left (Nat.mul_pos (Nat.pow_pos hp.pos) (Nat.pow_pos hp.pos)) _)
      (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hB)) (by omega))
  exact threshold_exponential (θ := (n+1)/2) hpr hb hc (by omega) (by omega) hn C A
    (fun x => (h x).trans (decide_eq_decide.mpr (by omega)))

/-- Every threshold against modulus six over modulus two, for every
accepting set at the top and every table at the bottom. Majority is
the case θ = (n+1)/2, AND is θ = n and OR is θ = 1. -/
theorem threshold_six_two {n k θ s : ℕ} (hθ : 0 < θ) (hθn : θ ≤ n)
    (hn : 200*(k+2) ≤ n + 1) (C : Bank n s 2) (A : ZMod 6 → Bool)
    (h : ∀ x : Point n, A (C.total x : ZMod 6) = decide (θ ≤ x.card)) : 2^k ≤ s := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have ht : tests 2 2 = 5 := by decide
  have hcp : copies 2 2 = 5 := by decide
  refine threshold_exponential (p := 2) (r := 3) (a := 1) (b := 1) (c := 1)
    (by decide) (by decide) (by decide) hθ hθn ?_ C A h
  norm_num [hcp, ht]
  omega

/-- Every threshold against modulus six over modulus three. -/
theorem threshold_six_three {n k θ s : ℕ} (hθ : 0 < θ) (hθn : θ ≤ n)
    (hn : 111540*(k+3) ≤ n + 1) (C : Bank n s 3) (A : ZMod 6 → Bool)
    (h : ∀ x : Point n, A (C.total x : ZMod 6) = decide (θ ≤ x.card)) : 2^k ≤ s := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have ht : tests 3 3 = 715 := by decide
  have hcp : copies 3 3 = 13 := by decide
  refine threshold_exponential (p := 3) (r := 2) (a := 1) (b := 1) (c := 1)
    (by decide) (by decide) (by decide) hθ hθn ?_ C A h
  norm_num [hcp, ht]
  omega


end TruthMines.ModularSwitch
