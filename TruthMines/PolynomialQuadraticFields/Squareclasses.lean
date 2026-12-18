module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Signed squarefree parts, rational squareclasses, and quadratic subfields of `ℂ`

Canonical integer decomposition `z = sqfreePart z * (sqRootFactor z)^2` and exact Kummer
classification of the subfields `ℚ(√z) ≤ ℂ` (`quadraticSubfield z : IntermediateField ℚ ℂ`):

* `sqfreePart` and `sqRootFactor`: unique factorization of any nonzero integer `z` as a squarefree
  integer times a positive integer square, and rational squareclass characterization
  `sqfreePart_eq_iff`.
* `quadraticSubfield`: the subfield `IntermediateField.adjoin ℚ {complexSqrt z}` of `ℂ` generated
  by either complex square root of `z`, degree-`2` characterization
  `finrank_quadraticSubfield_eq_two_iff`, and injectivity on nontrivial signed squarefree parts
  `quadraticSubfield_eq_iff`.
-/

@[expose] public noncomputable section

open IntermediateField
open scoped Classical

namespace PolynomialQuadraticFields

/-! ## Canonical signed squarefree part and largest square-root factor -/

private lemma sq_mul_squarefree_unique {a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : Squarefree a₁) (ha₂ : Squarefree a₂) (hb₁ : 0 < b₁)
    (h : b₁ ^ 2 * a₁ = b₂ ^ 2 * a₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have ha₁_pos : 0 < a₁ := Nat.pos_of_ne_zero ha₁.ne_zero
  have hb₂ : 0 < b₂ := by
    by_contra hb₂0
    have h0 : b₂ = 0 := by omega
    rw [h0, zero_pow (by decide), zero_mul] at h
    exact (Nat.mul_pos (pow_pos hb₁ 2) ha₁_pos).ne' h
  set g := b₁.gcd b₂
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hb₁
  set u₁ := b₁ / g
  set u₂ := b₂ / g
  have hb₁_eq : g * u₁ = b₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left b₁ b₂)
  have hb₂_eq : g * u₂ = b₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right b₁ b₂)
  have hcop : u₁.Coprime u₂ := Nat.coprime_div_gcd_div_gcd hg
  have hcancel : u₁ ^ 2 * a₁ = u₂ ^ 2 * a₂ := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hg 2)
    calc g ^ 2 * (u₁ ^ 2 * a₁)
        = (g * u₁) ^ 2 * a₁ := by ring
      _ = b₁ ^ 2 * a₁ := by rw [hb₁_eq]
      _ = b₂ ^ 2 * a₂ := h
      _ = (g * u₂) ^ 2 * a₂ := by rw [hb₂_eq]
      _ = g ^ 2 * (u₂ ^ 2 * a₂) := by ring
  have hdvd₁ : u₁ ^ 2 ∣ a₂ :=
    (hcop.pow 2 2).dvd_of_dvd_mul_left ⟨a₁, hcancel.symm⟩
  have hu₁ : u₁ = 1 := Nat.isUnit_iff.mp (ha₂ u₁ (by simpa only [sq] using hdvd₁))
  have hdvd₂ : u₂ ^ 2 ∣ a₁ :=
    (hcop.symm.pow 2 2).dvd_of_dvd_mul_left ⟨a₂, hcancel⟩
  have hu₂ : u₂ = 1 := Nat.isUnit_iff.mp (ha₁ u₂ (by simpa only [sq] using hdvd₂))
  have hb_eq : b₁ = b₂ := by rw [← hb₁_eq, ← hb₂_eq, hu₁, hu₂]
  refine ⟨?_, hb_eq⟩
  rw [hu₁, hu₂, one_pow, one_mul, one_mul] at hcancel
  exact hcancel

/-- Largest non-negative integer `m` whose square divides `|z|` (`0` when `z = 0`). -/
def sqRootFactor (z : ℤ) : ℕ :=
  if z = 0 then 0 else Classical.choose (exists_sq_mul_squarefree z.natAbs)

/-- Signed squarefree part of an integer `z` (`0` when `z = 0`, otherwise the unique squarefree
integer `s` such that `z = s * (sqRootFactor z)^2`). -/
def sqfreePart (z : ℤ) : ℤ :=
  if z = 0 then 0
  else z.sign * ((Classical.choose (Classical.choose_spec (exists_sq_mul_squarefree z.natAbs)) : ℕ) : ℤ)

@[simp] lemma sqRootFactor_zero : sqRootFactor 0 = 0 := by simp [sqRootFactor]

@[simp] lemma sqfreePart_zero : sqfreePart 0 = 0 := by simp [sqfreePart]

private lemma natAbs_decomp {z : ℤ} (hz : z ≠ 0) :
    sqRootFactor z ^ 2 *
        Classical.choose (Classical.choose_spec (exists_sq_mul_squarefree z.natAbs)) =
      z.natAbs ∧
    Squarefree (Classical.choose (Classical.choose_spec (exists_sq_mul_squarefree z.natAbs))) := by
  have hspec := Classical.choose_spec (Classical.choose_spec (exists_sq_mul_squarefree z.natAbs))
  simpa only [sqRootFactor, ite_eq_right hz] using hspec

lemma sqRootFactor_pos {z : ℤ} (hz : z ≠ 0) : 0 < sqRootFactor z := by
  obtain ⟨heq, _⟩ := natAbs_decomp hz
  have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz
  rw [← heq] at hpos
  exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at hpos

lemma sqfreePart_mul_sq (z : ℤ) : sqfreePart z * (sqRootFactor z : ℤ) ^ 2 = z := by
  by_cases hz : z = 0
  · simp [hz]
  obtain ⟨heq, _⟩ := natAbs_decomp hz
  set a := Classical.choose (Classical.choose_spec (exists_sq_mul_squarefree z.natAbs))
  have hcast : (sqRootFactor z : ℤ) ^ 2 * (a : ℤ) = (z.natAbs : ℤ) := by exact_mod_cast heq
  calc sqfreePart z * (sqRootFactor z : ℤ) ^ 2
      = z.sign * ((sqRootFactor z : ℤ) ^ 2 * (a : ℤ)) := by
          simp only [sqfreePart, ite_eq_right hz]; ring
    _ = z.sign * (z.natAbs : ℤ) := by rw [hcast]
    _ = z := Int.sign_mul_natAbs z

lemma squarefree_sqfreePart {z : ℤ} (hz : z ≠ 0) : Squarefree (sqfreePart z) := by
  obtain ⟨_, hsa⟩ := natAbs_decomp hz
  set a := Classical.choose (Classical.choose_spec (exists_sq_mul_squarefree z.natAbs))
  have hsign_abs : z.sign.natAbs = 1 := by
    rcases lt_trichotomy z 0 with hlt | rfl | hgt
    · rw [Int.sign_eq_neg_one_of_neg hlt]; rfl
    · exact (hz rfl).elim
    · rw [Int.sign_eq_one_of_pos hgt]; rfl
  rw [← Int.squarefree_natAbs]
  have habs : (sqfreePart z).natAbs = a := by
    simp only [sqfreePart, ite_eq_right hz, Int.natAbs_mul, hsign_abs, one_mul, Int.natAbs_natCast]
    rfl
  rwa [habs]

lemma sqfreePart_ne_zero {z : ℤ} (hz : z ≠ 0) : sqfreePart z ≠ 0 :=
  (squarefree_sqfreePart hz).ne_zero

@[simp] lemma sqfreePart_eq_zero_iff (z : ℤ) : sqfreePart z = 0 ↔ z = 0 :=
  ⟨fun h => by by_contra hz; exact sqfreePart_ne_zero hz h, fun h => by simp [h]⟩

lemma sqRootFactor_dvd_of_sq_dvd {z : ℤ} {m : ℕ} (h : (m : ℤ) ^ 2 ∣ z) :
    m ∣ sqRootFactor z := by
  by_cases hz : z = 0
  · simp [hz]
  by_cases hm : m = 0
  · subst hm
    rcases h with ⟨k, hk⟩
    simp at hk
    exact (hz hk).elim
  obtain ⟨k, hk⟩ := h
  have hk0 : k ≠ 0 := fun h0 => hz (by simp [hk, h0])
  obtain ⟨hk_eq, hk_sf⟩ := natAbs_decomp hk0
  obtain ⟨hz_eq, hz_sf⟩ := natAbs_decomp hz
  set ak := Classical.choose (Classical.choose_spec (exists_sq_mul_squarefree k.natAbs))
  set az := Classical.choose (Classical.choose_spec (exists_sq_mul_squarefree z.natAbs))
  have hnat : (m * sqRootFactor k) ^ 2 * ak = sqRootFactor z ^ 2 * az := by
    have habs := congrArg Int.natAbs hk
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at habs
    calc (m * sqRootFactor k) ^ 2 * ak
        = m ^ 2 * (sqRootFactor k ^ 2 * ak) := by ring
      _ = m ^ 2 * k.natAbs := by rw [hk_eq]
      _ = z.natAbs := habs.symm
      _ = sqRootFactor z ^ 2 * az := hz_eq.symm
  have huniq := sq_mul_squarefree_unique hk_sf hz_sf
    (Nat.mul_pos (Nat.pos_of_ne_zero hm) (sqRootFactor_pos hk0)) hnat
  exact ⟨sqRootFactor k, huniq.2.symm⟩

lemma eq_sqfreePart_and_sqRootFactor {z s : ℤ} {m : ℕ}
    (hs : Squarefree s) (hm : 0 < m) (h : z = s * (m : ℤ) ^ 2) :
    sqfreePart z = s ∧ sqRootFactor z = m := by
  have hz : z ≠ 0 := by
    rw [h]
    exact mul_ne_zero hs.ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hm.ne'))
  have habs_z : sqRootFactor z ^ 2 * (sqfreePart z).natAbs = z.natAbs := by
    have := congrArg Int.natAbs (sqfreePart_mul_sq z)
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, mul_comm] using this
  have habs_s : m ^ 2 * s.natAbs = z.natAbs := by
    have := congrArg Int.natAbs h
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, mul_comm] using this.symm
  have huniq := sq_mul_squarefree_unique
    (Int.squarefree_natAbs.mpr (squarefree_sqfreePart hz))
    (Int.squarefree_natAbs.mpr hs) (sqRootFactor_pos hz) (habs_z.trans habs_s.symm)
  refine ⟨?_, huniq.2⟩
  have hmul : sqfreePart z * (m : ℤ) ^ 2 = s * (m : ℤ) ^ 2 := by
    calc sqfreePart z * (m : ℤ) ^ 2
        = sqfreePart z * (sqRootFactor z : ℤ) ^ 2 := by rw [huniq.2]
      _ = z := sqfreePart_mul_sq z
      _ = s * (m : ℤ) ^ 2 := h
  exact mul_right_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hm.ne')) hmul

lemma sqfreePart_neg (z : ℤ) : sqfreePart (-z) = -sqfreePart z := by
  by_cases hz : z = 0
  · simp [hz]
  have hsf : Squarefree (-sqfreePart z) := by
    rw [← Int.squarefree_natAbs, Int.natAbs_neg, Int.squarefree_natAbs]
    exact squarefree_sqfreePart hz
  have hdecomp : -z = (-sqfreePart z) * (sqRootFactor z : ℤ) ^ 2 := by
    rw [neg_mul, sqfreePart_mul_sq]
  exact (eq_sqfreePart_and_sqRootFactor hsf (sqRootFactor_pos hz) hdecomp).1

lemma sqfreePart_mul_nat_sq (z : ℤ) {m : ℕ} (hm : 0 < m) :
    sqfreePart (z * (m : ℤ) ^ 2) = sqfreePart z := by
  by_cases hz : z = 0
  · simp [hz]
  have hdecomp : z * (m : ℤ) ^ 2 = sqfreePart z * ((sqRootFactor z * m : ℕ) : ℤ) ^ 2 := by
    push_cast
    calc z * (m : ℤ) ^ 2
        = (sqfreePart z * (sqRootFactor z : ℤ) ^ 2) * (m : ℤ) ^ 2 := by rw [sqfreePart_mul_sq]
      _ = sqfreePart z * ((sqRootFactor z : ℤ) * (m : ℤ)) ^ 2 := by ring
  exact (eq_sqfreePart_and_sqRootFactor (squarefree_sqfreePart hz)
    (Nat.mul_pos (sqRootFactor_pos hz) hm) hdecomp).1

/-- Two nonzero integers have the same signed squarefree part if and only if they lie in the same
rational squareclass (`m₂² a = m₁² b` for some positive integers `m₁, m₂`). -/
theorem sqfreePart_eq_iff {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    sqfreePart a = sqfreePart b ↔
      ∃ m₁ m₂ : ℕ, 0 < m₁ ∧ 0 < m₂ ∧ (m₂ : ℤ) ^ 2 * a = (m₁ : ℤ) ^ 2 * b := by
  constructor
  · intro heq
    refine ⟨sqRootFactor a, sqRootFactor b, sqRootFactor_pos ha, sqRootFactor_pos hb, ?_⟩
    calc (sqRootFactor b : ℤ) ^ 2 * a
        = (sqRootFactor b : ℤ) ^ 2 * (sqfreePart a * (sqRootFactor a : ℤ) ^ 2) := by
            rw [sqfreePart_mul_sq]
      _ = (sqRootFactor a : ℤ) ^ 2 * (sqfreePart b * (sqRootFactor b : ℤ) ^ 2) := by
            rw [heq]; ring
      _ = (sqRootFactor a : ℤ) ^ 2 * b := by rw [sqfreePart_mul_sq]
  · rintro ⟨m₁, m₂, hm₁, hm₂, hrel⟩
    have h₁ : sqfreePart (a * (m₂ : ℤ) ^ 2) = sqfreePart a := sqfreePart_mul_nat_sq a hm₂
    have h₂ : sqfreePart (b * (m₁ : ℤ) ^ 2) = sqfreePart b := sqfreePart_mul_nat_sq b hm₁
    have hcomm : a * (m₂ : ℤ) ^ 2 = b * (m₁ : ℤ) ^ 2 := by linarith
    rw [← h₁, hcomm, h₂]

@[simp] lemma sqfreePart_one : sqfreePart 1 = 1 :=
  (eq_sqfreePart_and_sqRootFactor squarefree_one Nat.one_pos (by ring)).1

lemma isSquare_rat_iff_sqfreePart (z : ℤ) :
    IsSquare (z : ℚ) ↔ sqfreePart z = 0 ∨ sqfreePart z = 1 := by
  constructor
  · rintro ⟨r, hr⟩
    by_cases hz : z = 0
    · exact Or.inl (by simp [hz])
    refine Or.inr ?_
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hr
      exact hz (by exact_mod_cast hr)
    have hnum0 : r.num ≠ 0 := Rat.num_ne_zero.mpr hr0
    have hden_pos : 0 < r.den := r.den_pos
    have hrat : (z : ℚ) * (r.den : ℚ) ^ 2 = (r.num : ℚ) ^ 2 := by
      have hnum_den : r * (r.den : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
      calc (z : ℚ) * (r.den : ℚ) ^ 2
          = (r * r) * (r.den : ℚ) ^ 2 := by rw [hr]
        _ = (r * (r.den : ℚ)) ^ 2 := by ring
        _ = (r.num : ℚ) ^ 2 := by rw [hnum_den]
    have hint : (r.den : ℤ) ^ 2 * z = (r.num.natAbs : ℤ) ^ 2 * 1 := by
      have h1 : z * (r.den : ℤ) ^ 2 = r.num ^ 2 := by exact_mod_cast hrat
      have h2 : (r.num.natAbs : ℤ) ^ 2 = r.num ^ 2 := Int.natAbs_sq r.num
      rw [← h2] at h1
      linarith
    have heq := (sqfreePart_eq_iff hz one_ne_zero).mpr
      ⟨r.num.natAbs, r.den, Int.natAbs_pos.mpr hnum0, hden_pos, hint⟩
    simpa only [sqfreePart_one] using heq
  · rintro (h0 | h1)
    · rw [(sqfreePart_eq_zero_iff z).mp h0]
      exact ⟨0, by simp⟩
    · refine ⟨(sqRootFactor z : ℚ), ?_⟩
      have := congrArg (Int.cast : ℤ → ℚ) (sqfreePart_mul_sq z)
      rw [h1] at this
      push_cast at this
      linarith

/-! ## Quadratic subfields `ℚ(√z) ≤ ℂ` and Kummer classification -/

/-- Canonical complex square root of an integer `z`: `√z ∈ ℝ` for `z ≥ 0` and `i √(-z)` for `z < 0`. -/
def complexSqrt (z : ℤ) : ℂ :=
  if 0 ≤ z then ((Real.sqrt (z : ℝ) : ℝ) : ℂ)
  else Complex.I * ((Real.sqrt (-(z : ℝ)) : ℝ) : ℂ)

lemma complexSqrt_sq (z : ℤ) : (complexSqrt z) ^ 2 = (z : ℂ) := by
  unfold complexSqrt
  split_ifs with hz
  · have hnn : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    have hsq : (Real.sqrt (z : ℝ)) ^ 2 = (z : ℝ) := Real.sq_sqrt hnn
    exact_mod_cast hsq
  · push Not at hz
    have hnn : (0 : ℝ) ≤ -(z : ℝ) := by
      have : (z : ℝ) < 0 := by exact_mod_cast hz
      linarith
    have hsq : ((Real.sqrt (-(z : ℝ)) : ℝ) : ℂ) ^ 2 = -((z : ℝ) : ℂ) := by
      have := Real.sq_sqrt hnn
      exact_mod_cast this
    calc (Complex.I * ((Real.sqrt (-(z : ℝ)) : ℝ) : ℂ)) ^ 2
        = Complex.I ^ 2 * ((Real.sqrt (-(z : ℝ)) : ℝ) : ℂ) ^ 2 := by ring
      _ = (-1) * (-((z : ℝ) : ℂ)) := by rw [Complex.I_sq, hsq]
      _ = (z : ℂ) := by simp

/-- The subfield `ℚ(√z)` of `ℂ` generated over `ℚ` by the complex square roots of `z`. -/
def quadraticSubfield (z : ℤ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ({complexSqrt z} : Set ℂ)

lemma exists_sq_eq_in_quadraticSubfield (z : ℤ) :
    ∃ α ∈ quadraticSubfield z, α ^ 2 = (z : ℂ) :=
  ⟨complexSqrt z, subset_adjoin ℚ ({complexSqrt z} : Set ℂ) rfl, complexSqrt_sq z⟩

/-- Either complex square root of `z` generates the exact same subfield `quadraticSubfield z`. -/
lemma adjoin_eq_quadraticSubfield {z : ℤ} {α : ℂ} (hα : α ^ 2 = (z : ℂ)) :
    IntermediateField.adjoin ℚ ({α} : Set ℂ) = quadraticSubfield z := by
  have hdiff : (α - complexSqrt z) * (α + complexSqrt z) = 0 := by
    calc (α - complexSqrt z) * (α + complexSqrt z)
        = α ^ 2 - (complexSqrt z) ^ 2 := by ring
      _ = 0 := by rw [hα, complexSqrt_sq, sub_self]
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · rw [sub_eq_zero.mp h1]; rfl
  · have hneg : α = -complexSqrt z := eq_neg_of_add_eq_zero_left h2
    rw [hneg]
    apply le_antisymm
    · rw [adjoin_le_iff, Set.singleton_subset_iff]
      exact neg_mem (subset_adjoin ℚ ({complexSqrt z} : Set ℂ) rfl)
    · rw [quadraticSubfield, adjoin_le_iff, Set.singleton_subset_iff]
      have hm : -complexSqrt z ∈ IntermediateField.adjoin ℚ ({-complexSqrt z} : Set ℂ) :=
        subset_adjoin ℚ ({-complexSqrt z} : Set ℂ) rfl
      have hpos : complexSqrt z ∈ IntermediateField.adjoin ℚ ({-complexSqrt z} : Set ℂ) := by
        simpa only [neg_neg] using neg_mem hm
      exact hpos

lemma complexSqrt_mem_rat_iff (z : ℤ) :
    (∃ q : ℚ, (q : ℂ) = complexSqrt z) ↔ sqfreePart z = 0 ∨ sqfreePart z = 1 := by
  rw [← isSquare_rat_iff_sqfreePart]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hc : ((z : ℚ) : ℂ) = ((q * q : ℚ) : ℂ) := by
      push_cast
      rw [hq, ← sq, complexSqrt_sq]
    exact_mod_cast hc
  · rintro ⟨q, hq⟩
    have hsq : ((q : ℂ)) ^ 2 = (z : ℂ) := by
      have : ((q * q : ℚ) : ℂ) = ((z : ℚ) : ℂ) := by rw [← hq]
      simpa only [Rat.cast_mul, Rat.cast_intCast, sq] using this
    have hdiff : ((q : ℂ) - complexSqrt z) * ((q : ℂ) + complexSqrt z) = 0 := by
      calc ((q : ℂ) - complexSqrt z) * ((q : ℂ) + complexSqrt z)
          = (q : ℂ) ^ 2 - (complexSqrt z) ^ 2 := by ring
        _ = 0 := by rw [hsq, complexSqrt_sq, sub_self]
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · exact ⟨q, sub_eq_zero.mp h1⟩
    · exact ⟨-q, by push_cast; exact neg_eq_iff_add_eq_zero.mpr h2⟩

private lemma rat_linear_indep_complexSqrt {z : ℤ}
    (hz : sqfreePart z ≠ 0 ∧ sqfreePart z ≠ 1) {r u : ℚ}
    (h : (r : ℂ) + (u : ℂ) * complexSqrt z = 0) : r = 0 ∧ u = 0 := by
  by_cases hu : u = 0
  · subst hu
    simp at h
    exact ⟨h, rfl⟩
  exfalso
  apply (complexSqrt_mem_rat_iff z).not.mpr (by tauto)
  refine ⟨-r / u, ?_⟩
  have hu' : (u : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hu
  rw [neg_div, Rat.cast_neg, Rat.cast_div, neg_div', div_eq_iff hu']
  have hneg : -(r : ℂ) = (u : ℂ) * complexSqrt z := by
    calc -(r : ℂ) = -(r : ℂ) + ((r : ℂ) + (u : ℂ) * complexSqrt z) := by rw [h, add_zero]
      _ = (u : ℂ) * complexSqrt z := by ring
  rw [← neg_eq_iff_eq_neg.mpr hneg.symm, mul_comm]; ring

private lemma norm_ne_zero_of_not_square {z : ℤ}
    (hz : sqfreePart z ≠ 0 ∧ sqfreePart z ≠ 1) {r u : ℚ} (hru : r ≠ 0 ∨ u ≠ 0) :
    r ^ 2 - (z : ℚ) * u ^ 2 ≠ 0 := by
  intro heq
  by_cases hu : u = 0
  · rcases hru with hr | hu'
    · simp [hu] at heq
      exact hr heq
    · exact hu' hu
  apply (isSquare_rat_iff_sqfreePart z).not.mpr (by tauto)
  refine ⟨r / u, ?_⟩
  have : (z : ℚ) * u ^ 2 = r ^ 2 := by linarith
  field_simp [hu]
  linarith

/-- Explicit two-dimensional `ℚ`-span model `{r + u √z | r, u ∈ ℚ}` as an `IntermediateField ℚ ℂ`
whenever `z` is not a rational square. -/
private def explicitQuadraticField (z : ℤ) (hz : sqfreePart z ≠ 0 ∧ sqfreePart z ≠ 1) :
    IntermediateField ℚ ℂ where
  carrier := {w : ℂ | ∃ r u : ℚ, w = (r : ℂ) + (u : ℂ) * complexSqrt z}
  mul_mem' := by
    rintro _ _ ⟨r₁, u₁, rfl⟩ ⟨r₂, u₂, rfl⟩
    refine ⟨r₁ * r₂ + (z : ℚ) * (u₁ * u₂), r₁ * u₂ + u₁ * r₂, ?_⟩
    push_cast
    calc ((r₁ : ℂ) + (u₁ : ℂ) * complexSqrt z) * ((r₂ : ℂ) + (u₂ : ℂ) * complexSqrt z)
        = (r₁ : ℂ) * (r₂ : ℂ) + (u₁ : ℂ) * (u₂ : ℂ) * (complexSqrt z) ^ 2 +
            ((r₁ : ℂ) * (u₂ : ℂ) + (u₁ : ℂ) * (r₂ : ℂ)) * complexSqrt z := by ring
      _ = _ := by rw [complexSqrt_sq]; ring
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨r₁, u₁, rfl⟩ ⟨r₂, u₂, rfl⟩
    exact ⟨r₁ + r₂, u₁ + u₂, by push_cast; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  inv_mem' := by
    rintro w ⟨r, u, rfl⟩
    by_cases hru : r = 0 ∧ u = 0
    · rcases hru with ⟨rfl, rfl⟩
      exact ⟨0, 0, by simp⟩
    have hru' : r ≠ 0 ∨ u ≠ 0 := by tauto
    set d : ℚ := r ^ 2 - (z : ℚ) * u ^ 2
    have hd : d ≠ 0 := norm_ne_zero_of_not_square hz hru'
    have hd' : (d : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hd
    refine ⟨r / d, -u / d, ?_⟩
    have hprod : ((r : ℂ) + (u : ℂ) * complexSqrt z) *
        (((r / d : ℚ) : ℂ) + ((-u / d : ℚ) : ℂ) * complexSqrt z) = 1 := by
      push_cast
      have hnum : ((r : ℂ) + (u : ℂ) * complexSqrt z) * ((r : ℂ) - (u : ℂ) * complexSqrt z) =
          (d : ℂ) := by
        calc ((r : ℂ) + (u : ℂ) * complexSqrt z) * ((r : ℂ) - (u : ℂ) * complexSqrt z)
            = (r : ℂ) ^ 2 - (complexSqrt z) ^ 2 * (u : ℂ) ^ 2 := by ring
          _ = (r : ℂ) ^ 2 - (z : ℂ) * (u : ℂ) ^ 2 := by rw [complexSqrt_sq]
          _ = (d : ℂ) := by dsimp [d]; push_cast; ring
      calc ((r : ℂ) + (u : ℂ) * complexSqrt z) * ((r : ℂ) / (d : ℂ) + -(u : ℂ) / (d : ℂ) * complexSqrt z)
          = (((r : ℂ) + (u : ℂ) * complexSqrt z) * ((r : ℂ) - (u : ℂ) * complexSqrt z)) / (d : ℂ) := by
              ring
        _ = (d : ℂ) / (d : ℂ) := by rw [hnum]
        _ = 1 := div_self hd'
    have hw0 : (r : ℂ) + (u : ℂ) * complexSqrt z ≠ 0 :=
      fun h0 => by
        have := rat_linear_indep_complexSqrt hz h0
        exact hru ⟨this.1, this.2⟩
    exact inv_eq_of_mul_eq_one_right hprod
  algebraMap_mem' := fun q => ⟨q, 0, by simp⟩

private lemma quadraticSubfield_eq_explicit (z : ℤ)
    (hz : sqfreePart z ≠ 0 ∧ sqfreePart z ≠ 1) :
    quadraticSubfield z = explicitQuadraticField z hz := by
  apply le_antisymm
  · rw [quadraticSubfield, adjoin_le_iff, Set.singleton_subset_iff]
    exact ⟨0, 1, by simp⟩
  · rintro w ⟨r, u, rfl⟩
    have hr : (r : ℂ) ∈ quadraticSubfield z := (quadraticSubfield z).algebraMap_mem r
    have hu : (u : ℂ) ∈ quadraticSubfield z := (quadraticSubfield z).algebraMap_mem u
    have hs : complexSqrt z ∈ quadraticSubfield z :=
      subset_adjoin ℚ ({complexSqrt z} : Set ℂ) rfl
    exact add_mem hr (mul_mem hu hs)

private lemma mem_quadraticSubfield_iff {z : ℤ}
    (hz : sqfreePart z ≠ 0 ∧ sqfreePart z ≠ 1) (w : ℂ) :
    w ∈ quadraticSubfield z ↔ ∃ r u : ℚ, w = (r : ℂ) + (u : ℂ) * complexSqrt z := by
  rw [quadraticSubfield_eq_explicit z hz]
  rfl

lemma quadraticSubfield_eq_bot_iff (z : ℤ) :
    quadraticSubfield z = ⊥ ↔ sqfreePart z = 0 ∨ sqfreePart z = 1 := by
  constructor
  · intro hbot
    apply (complexSqrt_mem_rat_iff z).mp
    have hmem : complexSqrt z ∈ (⊥ : IntermediateField ℚ ℂ) := by
      rw [← hbot]
      exact subset_adjoin ℚ ({complexSqrt z} : Set ℂ) rfl
    obtain ⟨q, hq⟩ := mem_bot.mp hmem
    exact ⟨q, hq⟩
  · intro hsq
    obtain ⟨q, hq⟩ := (complexSqrt_mem_rat_iff z).mpr hsq
    apply le_antisymm
    · rw [quadraticSubfield, ← hq, adjoin_le_iff, Set.singleton_subset_iff]
      exact (⊥ : IntermediateField ℚ ℂ).algebraMap_mem q
    · exact bot_le

theorem finrank_quadraticSubfield_eq_two_iff (z : ℤ) :
    Module.finrank ℚ (quadraticSubfield z) = 2 ↔ sqfreePart z ≠ 0 ∧ sqfreePart z ≠ 1 := by
  constructor
  · intro hfin
    by_contra hnot
    have hor : sqfreePart z = 0 ∨ sqfreePart z = 1 := by tauto
    rw [(quadraticSubfield_eq_bot_iff z).mpr hor, IntermediateField.finrank_bot] at hfin
    omega
  · intro hz
    let e₀ : quadraticSubfield z := ⟨1, one_mem _⟩
    let e₁ : quadraticSubfield z :=
      ⟨complexSqrt z, subset_adjoin ℚ ({complexSqrt z} : Set ℂ) rfl⟩
    let v : Fin 2 → quadraticSubfield z := ![e₀, e₁]
    have hli : LinearIndependent ℚ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hc_val : (c 0 : ℂ) + (c 1 : ℂ) * complexSqrt z = 0 := by
        have := congrArg Subtype.val hc
        simpa [Fin.sum_univ_two, v, e₀, e₁, Algebra.smul_def] using this
      obtain ⟨h0, h1⟩ := rat_linear_indep_complexSqrt hz hc_val
      fin_cases i
      · exact h0
      · exact h1
    have hspan : ⊤ ≤ Submodule.span ℚ (Set.range v) := by
      rintro ⟨w, hw⟩ _
      obtain ⟨r, u, rfl⟩ := (mem_quadraticSubfield_iff hz w).mp hw
      have heq : (⟨(r : ℂ) + (u : ℂ) * complexSqrt z, hw⟩ : quadraticSubfield z) =
          r • v 0 + u • v 1 := by
        ext
        simp [v, e₀, e₁, Algebra.smul_def]
      rw [heq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ r (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ u (Submodule.subset_span ⟨1, rfl⟩))
    let B : Module.Basis (Fin 2) ℚ (quadraticSubfield z) := Module.Basis.mk hli hspan
    rw [Module.finrank_eq_card_basis B, Fintype.card_fin]

lemma quadraticSubfield_eq_quadraticSubfield_sqfreePart (z : ℤ) :
    quadraticSubfield z = quadraticSubfield (sqfreePart z) := by
  by_cases hz : z = 0
  · simp [hz]
  set m := sqRootFactor z
  have hm : 0 < m := sqRootFactor_pos hz
  have hm_c : ((m : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let α : ℂ := (m : ℂ) * complexSqrt (sqfreePart z)
  have hα_sq : α ^ 2 = (z : ℂ) := by
    calc α ^ 2
        = (complexSqrt (sqfreePart z)) ^ 2 * ((m : ℂ)) ^ 2 := by dsimp [α]; ring
      _ = ((sqfreePart z : ℤ) : ℂ) * (((m : ℕ) : ℤ) : ℂ) ^ 2 := by
            rw [complexSqrt_sq]; simp
      _ = (z : ℂ) := by exact_mod_cast sqfreePart_mul_sq z
  rw [← adjoin_eq_quadraticSubfield hα_sq]
  apply le_antisymm
  · rw [adjoin_le_iff, Set.singleton_subset_iff]
    exact mul_mem (IntermediateField.natCast_mem _ m)
      (subset_adjoin ℚ ({complexSqrt (sqfreePart z)} : Set ℂ) rfl)
  · rw [quadraticSubfield, adjoin_le_iff, Set.singleton_subset_iff]
    have hinv_mem : ((m : ℂ))⁻¹ ∈ IntermediateField.adjoin ℚ ({α} : Set ℂ) :=
      inv_mem (IntermediateField.natCast_mem _ m)
    have hα_mem : α ∈ IntermediateField.adjoin ℚ ({α} : Set ℂ) :=
      subset_adjoin ℚ ({α} : Set ℂ) rfl
    have hprod : ((m : ℂ))⁻¹ * α = complexSqrt (sqfreePart z) := by
      dsimp [α]
      field_simp [hm_c]
    rw [← hprod]
    exact mul_mem hinv_mem hα_mem

/-- **Kummer Classification of Quadratic Subfields `ℚ(√a) ≤ ℂ`**:
Whenever `ℚ(√a)` is a genuine quadratic extension of `ℚ` (`sqfreePart a ∉ {0, 1}`),
`ℚ(√a) = ℚ(√b)` holds if and only if `sqfreePart a = sqfreePart b`. -/
theorem quadraticSubfield_eq_iff {a b : ℤ}
    (ha : sqfreePart a ≠ 0 ∧ sqfreePart a ≠ 1) :
    quadraticSubfield a = quadraticSubfield b ↔ sqfreePart a = sqfreePart b := by
  constructor
  · intro heq
    have hb_fin : Module.finrank ℚ (quadraticSubfield b) = 2 := by
      rw [← heq]
      exact (finrank_quadraticSubfield_eq_two_iff a).mpr ha
    have hb : sqfreePart b ≠ 0 ∧ sqfreePart b ≠ 1 :=
      (finrank_quadraticSubfield_eq_two_iff b).mp hb_fin
    set s := sqfreePart a
    set t := sqfreePart b
    have hs_ne0 : s ≠ 0 := ha.1
    have ht_ne0 : t ≠ 0 := hb.1
    have ha0 : a ≠ 0 := fun h0 => hs_ne0 (by simp [s, h0])
    have hb0 : b ≠ 0 := fun h0 => ht_ne0 (by simp [t, h0])
    have hss : sqfreePart s = s :=
      (eq_sqfreePart_and_sqRootFactor (squarefree_sqfreePart ha0) Nat.one_pos (by ring)).1
    have htt : sqfreePart t = t :=
      (eq_sqfreePart_and_sqRootFactor (squarefree_sqfreePart hb0) Nat.one_pos (by ring)).1
    have hs_cond : sqfreePart s ≠ 0 ∧ sqfreePart s ≠ 1 := by rwa [hss]
    have ht_cond : sqfreePart t ≠ 0 ∧ sqfreePart t ≠ 1 := by rwa [htt]
    have hfield_eq : quadraticSubfield s = quadraticSubfield t := by
      rw [← quadraticSubfield_eq_quadraticSubfield_sqfreePart a, heq,
        quadraticSubfield_eq_quadraticSubfield_sqfreePart b]
    have hmem : complexSqrt s ∈ quadraticSubfield t := by
      rw [← hfield_eq]
      exact subset_adjoin ℚ ({complexSqrt s} : Set ℂ) rfl
    obtain ⟨r, u, hru⟩ := (mem_quadraticSubfield_iff ht_cond (complexSqrt s)).mp hmem
    have hsq_eq : ((s - (r ^ 2 + (t : ℚ) * u ^ 2) : ℚ) : ℂ) +
        ((- (2 * r * u) : ℚ) : ℂ) * complexSqrt t = 0 := by
      have h1 := congrArg (fun w : ℂ => w ^ 2) hru
      rw [complexSqrt_sq] at h1
      have h2 : ((r : ℂ) + (u : ℂ) * complexSqrt t) ^ 2 =
          ((r ^ 2 + (t : ℚ) * u ^ 2 : ℚ) : ℂ) + ((2 * r * u : ℚ) : ℂ) * complexSqrt t := by
        calc ((r : ℂ) + (u : ℂ) * complexSqrt t) ^ 2
            = (r : ℂ) ^ 2 + (complexSqrt t) ^ 2 * (u : ℂ) ^ 2 +
                2 * (r : ℂ) * (u : ℂ) * complexSqrt t := by ring
          _ = (r : ℂ) ^ 2 + (t : ℂ) * (u : ℂ) ^ 2 +
                2 * (r : ℂ) * (u : ℂ) * complexSqrt t := by rw [complexSqrt_sq]
          _ = _ := by push_cast; ring
      rw [h2] at h1
      calc ((s - (r ^ 2 + (t : ℚ) * u ^ 2) : ℚ) : ℂ) + ((-(2 * r * u) : ℚ) : ℂ) * complexSqrt t
          = (s : ℂ) - (((r ^ 2 + (t : ℚ) * u ^ 2 : ℚ) : ℂ) + ((2 * r * u : ℚ) : ℂ) * complexSqrt t) := by
              push_cast; ring
        _ = 0 := by rw [← h1, sub_self]
    obtain ⟨hreal, hcross⟩ := rat_linear_indep_complexSqrt ht_cond hsq_eq
    have hru0 : r = 0 ∨ u = 0 := by
      have : 2 * r * u = 0 := by linarith
      rcases mul_eq_zero.mp this with h2r | hu0
      · exact Or.inl (by linarith)
      · exact Or.inr hu0
    rcases hru0 with rfl | rfl
    · have hst : (s : ℚ) = (t : ℚ) * u ^ 2 := by linarith
      have hu_ne0 : u ≠ 0 := by
        intro hu0
        rw [hu0] at hst
        simp at hst
        exact hs_ne0 hst
      have hnum0 : u.num ≠ 0 := Rat.num_ne_zero.mpr hu_ne0
      have hrat : (s : ℚ) * (u.den : ℚ) ^ 2 = (t : ℚ) * (u.num : ℚ) ^ 2 := by
        have hnd : u * (u.den : ℚ) = (u.num : ℚ) := Rat.mul_den_eq_num u
        calc (s : ℚ) * (u.den : ℚ) ^ 2
            = (t : ℚ) * (u * (u.den : ℚ)) ^ 2 := by rw [hst]; ring
          _ = (t : ℚ) * (u.num : ℚ) ^ 2 := by rw [hnd]
      have hint : (u.den : ℤ) ^ 2 * s = (u.num.natAbs : ℤ) ^ 2 * t := by
        have h1 : s * (u.den : ℤ) ^ 2 = t * u.num ^ 2 := by exact_mod_cast hrat
        have h2 : (u.num.natAbs : ℤ) ^ 2 = u.num ^ 2 := Int.natAbs_sq u.num
        rw [← h2] at h1
        linarith
      have hsf_eq := (sqfreePart_eq_iff hs_ne0 ht_ne0).mpr
        ⟨u.num.natAbs, u.den, Int.natAbs_pos.mpr hnum0, u.den_pos, hint⟩
      rwa [hss, htt] at hsf_eq
    · exfalso
      have hs_sq : IsSquare (s : ℚ) := ⟨r, by linarith⟩
      have hor := (isSquare_rat_iff_sqfreePart s).mp hs_sq
      rcases hor with h0 | h1
      · exact hs_cond.1 h0
      · exact hs_cond.2 h1
  · intro heq
    rw [quadraticSubfield_eq_quadraticSubfield_sqfreePart a, heq,
      ← quadraticSubfield_eq_quadraticSubfield_sqfreePart b]

end PolynomialQuadraticFields
