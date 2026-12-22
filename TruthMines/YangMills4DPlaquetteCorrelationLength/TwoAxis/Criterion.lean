module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A single-scale mass gap criterion with two exchangeable axes

Let `Z a b` be the partition function of a reflection positive model on an `a × b` torus (times a
fixed compact fiber).  The transfer matrix across a circle of length `b` has nonnegative eigenvalues
`ev b j` and `Z a b = ∑' j, ev b j ^ a`.  If the two axes can be exchanged, `Z a b = Z b a`, then one
inequality at one size controls all larger circles:

`Z n (2 * n) ^ 2 ≤ (1 + 1 / 500) * Z (2 * n) (2 * n)` for one even `n > 0` implies that for every
`b ≥ 2 * n` the largest eigenvalue is simple and every other one is smaller by at least the factor
`exp (-(9 / 10) / n)`.

The proof doubles the size.  Log-convexity of `b ↦ Z a b` bounds the ground state energy of a longer
circle from below, and the moment inequality `∑ y ^ p ≤ (∑ y) ^ p` bounds the excited part.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis

open Filter Finset

/-- Partition functions of a torus with two exchangeable axes, as traces of powers of positive
transfer matrices. -/
structure TraceFamily (ι : ℕ → Type*) where
  /-- The eigenvalues of the transfer matrix across a circle of length `b`. -/
  ev : ∀ b, ι b → ℝ
  /-- The partition function on the `a × b` torus. -/
  Z : ℕ → ℕ → ℝ
  ev_nonneg : ∀ b j, 0 ≤ ev b j
  hasSum : ∀ {a b : ℕ}, 0 < a → 0 < b → HasSum (fun j => ev b j ^ a) (Z a b)
  Z_pos : ∀ {a b : ℕ}, 0 < a → 0 < b → 0 < Z a b
  symm : ∀ {a b : ℕ}, 0 < a → 0 < b → Z a b = Z b a

/-- For `p ≥ 1` the sum of `p`-th powers is at most the `p`-th power of the sum. -/
theorem hasSum_rpow_le {κ : Type*} {f : κ → ℝ} {X Y p : ℝ} (hf : ∀ j, 0 ≤ f j) (hX : HasSum f X)
    (hp : 1 ≤ p) (hY : HasSum (fun j => f j ^ p) Y) : Y ≤ X ^ p := by
  have hX0 : 0 ≤ X := hX.nonneg hf
  have hle : ∀ j, f j ^ p ≤ f j * X ^ (p - 1) := by
    intro j
    rcases (hf j).eq_or_lt with h | h
    · rw [← h, Real.zero_rpow (by linarith), zero_mul]
    · calc f j ^ p = f j ^ (1 + (p - 1)) := by ring_nf
        _ = f j * f j ^ (p - 1) := by rw [Real.rpow_add h, Real.rpow_one]
        _ ≤ f j * X ^ (p - 1) := by
          have hjX : f j ≤ X := le_hasSum hX j fun i _ => hf i
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow h.le hjX (by linarith)) h.le
  have h1 : Y ≤ X * X ^ (p - 1) := hasSum_le hle hY (hX.mul_right _)
  rcases hX0.eq_or_lt with h | h
  · rw [← h, zero_mul] at h1
    rwa [← h, Real.zero_rpow (by linarith)]
  · calc Y ≤ X * X ^ (p - 1) := h1
      _ = X ^ (1 + (p - 1)) := by rw [Real.rpow_add h, Real.rpow_one]
      _ = X ^ p := by ring_nf

/-- A linear inequality with a bounded error that holds for all large integers holds without the
error. -/
theorem le_of_forall_nat_mul_le {E G K : ℝ} (A : ℕ)
    (h : ∀ a : ℕ, A ≤ a → (a : ℝ) * E ≤ a * G + K) : E ≤ G := by
  by_contra hlt
  push Not at hlt
  obtain ⟨a, ha⟩ := exists_nat_gt (K / (E - G))
  have hEG : 0 < E - G := by linarith
  have h1 := h (max a A) (le_max_right _ _)
  have h2 : (a : ℝ) ≤ (max a A : ℕ) := by exact_mod_cast le_max_left a A
  have h3 : K < a * (E - G) := (div_lt_iff₀ hEG).mp ha
  nlinarith

namespace TraceFamily

variable {ι : ℕ → Type*} (F : TraceFamily ι)

/-- `j` is the index of a largest eigenvalue on the circle of length `b`, and it is positive. -/
def IsTop (b : ℕ) (j : ι b) : Prop := 0 < F.ev b j ∧ ∀ i, F.ev b i ≤ F.ev b j

theorem exists_isTop {b : ℕ} (hb : 0 < b) : ∃ j, F.IsTop b j := by
  have hs := F.hasSum one_pos hb
  obtain ⟨i, hi⟩ : ∃ i, 0 < F.ev b i := by
    by_contra hno
    push Not at hno
    have h0 : ∀ j, F.ev b j ^ 1 = 0 := fun j => by
      rw [pow_one]; exact le_antisymm (hno j) (F.ev_nonneg b j)
    have h1 : F.Z 1 b = 0 := by
      have := hs
      simp only [h0] at this
      exact this.unique hasSum_zero
    exact (F.Z_pos one_pos hb).ne' h1
  have hfin : {j | F.ev b i ≤ F.ev b j}.Finite := by
    have h1 := hs.summable.tendsto_cofinite_zero.eventually (gt_mem_nhds hi)
    rw [Filter.eventually_cofinite] at h1
    refine h1.subset fun j hj => ?_
    simpa using hj
  obtain ⟨j, hj, hmax⟩ := hfin.toFinset.exists_max_image (F.ev b) ⟨i, by simp⟩
  have hij : F.ev b i ≤ F.ev b j := by simpa using hj
  refine ⟨j, hi.trans_le hij, fun k => ?_⟩
  by_cases hk : F.ev b i ≤ F.ev b k
  · exact hmax k (by simpa using hk)
  · exact (not_le.mp hk).le.trans hij

variable {F}

theorem IsTop.pow_le {a b : ℕ} {j : ι b} (_h : F.IsTop b j) (ha : 0 < a) (hb : 0 < b) :
    F.ev b j ^ a ≤ F.Z a b :=
  le_hasSum (F.hasSum ha hb) j fun i _ => pow_nonneg (F.ev_nonneg b i) a

/-- The excited part of the trace, normalized by the largest eigenvalue. -/
theorem IsTop.hasSum_excited [∀ b, DecidableEq (ι b)] {a b : ℕ} {j : ι b} (h : F.IsTop b j)
    (ha : 0 < a) (hb : 0 < b) :
    HasSum (fun i => if i = j then 0 else (F.ev b i / F.ev b j) ^ a)
      (F.Z a b / F.ev b j ^ a - 1) := by
  have h1 := (F.hasSum ha hb).div_const (F.ev b j ^ a)
  have h2 : HasSum (fun i => if i = j then (1 : ℝ) else 0) 1 := hasSum_ite_eq j 1
  convert h1.sub h2 using 1
  funext i
  by_cases hi : i = j
  · subst hi
    simp [div_self (pow_pos h.1 a).ne']
  · simp [hi, div_pow]

/-- A bound on the excited part at time `n` improves at every later time. -/
theorem IsTop.Z_le_of_le {n a b : ℕ} {j : ι b} (h : F.IsTop b j) (hn : 0 < n) (hna : n ≤ a)
    (hb : 0 < b) {x : ℝ} (hx : F.Z n b ≤ F.ev b j ^ n * (1 + x)) :
    F.Z a b ≤ F.ev b j ^ a * (1 + x ^ ((a : ℝ) / n)) := by
  classical
  have ha : 0 < a := hn.trans_le hna
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 1 ≤ (a : ℝ) / n := by
    rw [le_div_iff₀ hn', one_mul]; exact_mod_cast hna
  have hr : ∀ i, 0 ≤ F.ev b i / F.ev b j := fun i => div_nonneg (F.ev_nonneg b i) h.1.le
  have hs := h.hasSum_excited hn hb
  have hnn : ∀ i, 0 ≤ (if i = j then 0 else (F.ev b i / F.ev b j) ^ n : ℝ) := fun i => by
    split_ifs
    · exact le_rfl
    · exact pow_nonneg (hr i) n
  have hsa : HasSum (fun i => (if i = j then 0 else (F.ev b i / F.ev b j) ^ n : ℝ) ^ ((a : ℝ) / n))
      (F.Z a b / F.ev b j ^ a - 1) := by
    convert h.hasSum_excited ha hb using 1
    funext i
    split_ifs
    · exact Real.zero_rpow (by linarith)
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (hr i), mul_div_cancel₀ _ hn'.ne',
        Real.rpow_natCast]
  have h1 := hasSum_rpow_le hnn hs hp hsa
  have h0 : 0 ≤ F.Z n b / F.ev b j ^ n - 1 := hs.nonneg hnn
  have hMn := pow_pos h.1 n
  have hMa := pow_pos h.1 a
  have h2 : F.Z n b / F.ev b j ^ n - 1 ≤ x := by
    rw [sub_le_iff_le_add, div_le_iff₀ hMn]; linarith
  have h3 := h1.trans (Real.rpow_le_rpow h0 h2 (by linarith))
  rw [sub_le_iff_le_add, div_le_iff₀ hMa] at h3
  linarith

/-- Moment bound without separating the largest eigenvalue. -/
theorem log_Z_le_mul {n a b : ℕ} (hn : 0 < n) (hna : n ≤ a) (hb : 0 < b) :
    Real.log (F.Z a b) ≤ (a : ℝ) / n * Real.log (F.Z n b) := by
  have ha : 0 < a := hn.trans_le hna
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 1 ≤ (a : ℝ) / n := by
    rw [le_div_iff₀ hn', one_mul]; exact_mod_cast hna
  have hsa : HasSum (fun i => (F.ev b i ^ n) ^ ((a : ℝ) / n)) (F.Z a b) := by
    convert F.hasSum ha hb using 1
    funext i
    rw [← Real.rpow_natCast, ← Real.rpow_mul (F.ev_nonneg b i), mul_div_cancel₀ _ hn'.ne',
      Real.rpow_natCast]
  have h1 := hasSum_rpow_le (fun i => pow_nonneg (F.ev_nonneg b i) n) (F.hasSum hn hb) hp hsa
  rw [← Real.log_rpow (F.Z_pos hn hb)]
  exact Real.log_le_log (F.Z_pos ha hb) h1

/-- Three-point form of log-convexity in the length of the circle. -/
theorem log_Z_convex {a b₀ m c : ℕ} (ha : 0 < a) (hb₀ : 0 < b₀) (h₁ : b₀ < m) (h₂ : m < c) :
    ((c : ℝ) - b₀) * Real.log (F.Z a m) ≤
      ((c : ℝ) - m) * Real.log (F.Z a b₀) + ((m : ℝ) - b₀) * Real.log (F.Z a c) := by
  have hm : 0 < m := hb₀.trans h₁
  have hc : 0 < c := hm.trans h₂
  have h₁' : (b₀ : ℝ) < m := by exact_mod_cast h₁
  have h₂' : (m : ℝ) < c := by exact_mod_cast h₂
  have hD : 0 < (c : ℝ) - b₀ := by linarith
  set w₁ : ℝ := ((c : ℝ) - m) / (c - b₀) with hw₁
  set w₂ : ℝ := ((m : ℝ) - b₀) / (c - b₀) with hw₂
  have hw₁0 : 0 ≤ w₁ := div_nonneg (by linarith) hD.le
  have hw₂0 : 0 ≤ w₂ := div_nonneg (by linarith) hD.le
  have hw : w₁ + w₂ = 1 := by rw [hw₁, hw₂]; field_simp; ring
  have hwm : (b₀ : ℝ) * w₁ + c * w₂ = m := by rw [hw₁, hw₂]; field_simp; ring
  rw [F.symm ha hm, F.symm ha hb₀, F.symm ha hc]
  have hA := F.Z_pos hb₀ ha
  have hC := F.Z_pos hc ha
  have hpt : ∀ i, F.ev a i ^ m ≤ F.Z b₀ a ^ w₁ * F.Z c a ^ w₂ *
      (w₁ * (F.ev a i ^ b₀ / F.Z b₀ a) + w₂ * (F.ev a i ^ c / F.Z c a)) := by
    intro i
    have he := F.ev_nonneg a i
    have h1 := Real.geom_mean_le_arith_mean2_weighted hw₁0 hw₂0
      (div_nonneg (pow_nonneg he b₀) hA.le) (div_nonneg (pow_nonneg he c) hC.le) hw
    have h2 : F.ev a i ^ m = F.Z b₀ a ^ w₁ * F.Z c a ^ w₂ *
        ((F.ev a i ^ b₀ / F.Z b₀ a) ^ w₁ * (F.ev a i ^ c / F.Z c a) ^ w₂) := by
      rw [Real.div_rpow (pow_nonneg he b₀) hA.le, Real.div_rpow (pow_nonneg he c) hC.le]
      have h3 : (F.ev a i ^ b₀) ^ w₁ * (F.ev a i ^ c) ^ w₂ = F.ev a i ^ m := by
        rw [← Real.rpow_natCast _ b₀, ← Real.rpow_natCast _ c, ← Real.rpow_mul he,
          ← Real.rpow_mul he, ← Real.rpow_natCast _ m, ← hwm]
        rcases he.eq_or_lt with h0 | h0
        · have hm0 : (m : ℝ) ≠ 0 := by positivity
          have hw₁p : 0 < w₁ := div_pos (by linarith) hD
          have hb0' : (0 : ℝ) < b₀ := by exact_mod_cast hb₀
          rw [← h0, Real.zero_rpow (mul_pos hb0' hw₁p).ne', zero_mul, hwm, Real.zero_rpow hm0]
        · rw [Real.rpow_add h0]
      have hAw := (Real.rpow_pos_of_pos hA w₁).ne'
      have hCw := (Real.rpow_pos_of_pos hC w₂).ne'
      rw [← h3]
      field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hsum : HasSum (fun i => F.Z b₀ a ^ w₁ * F.Z c a ^ w₂ *
      (w₁ * (F.ev a i ^ b₀ / F.Z b₀ a) + w₂ * (F.ev a i ^ c / F.Z c a)))
      (F.Z b₀ a ^ w₁ * F.Z c a ^ w₂ * (w₁ * (F.Z b₀ a / F.Z b₀ a) + w₂ * (F.Z c a / F.Z c a))) :=
    ((((F.hasSum hb₀ ha).div_const _).mul_left _).add
      (((F.hasSum hc ha).div_const _).mul_left _)).mul_left _
  have h4 := hasSum_le hpt (F.hasSum hm ha) hsum
  rw [div_self hA.ne', div_self hC.ne', mul_one, mul_one, hw, mul_one] at h4
  have h5 := Real.log_le_log (F.Z_pos hm ha) h4
  rw [Real.log_mul (Real.rpow_pos_of_pos hA _).ne' (Real.rpow_pos_of_pos hC _).ne',
    Real.log_rpow hA, Real.log_rpow hC] at h5
  have h6 := mul_le_mul_of_nonneg_left h5 hD.le
  calc ((c : ℝ) - b₀) * Real.log (F.Z m a)
      ≤ ((c : ℝ) - b₀) * (w₁ * Real.log (F.Z b₀ a) + w₂ * Real.log (F.Z c a)) := h6
    _ = _ := by rw [hw₁, hw₂]; field_simp

/-- **Doubling step.**  If the excited part at time `n` on the circle of length `2 * n` is at most
`x`, then on every circle of length `c` between `2 * n` and `4 * n` the excited part at time
`2 * n` is at most `exp (x ^ 2 + 2 * n / j * x ^ (2 - j / n)) - 1`, for every integer
`1 ≤ j ≤ n`. -/
theorem IsTop.log_Z_double_le {n c j : ℕ} {i₀ : ι (2 * n)} {k₀ : ι c} (h : F.IsTop (2 * n) i₀)
    (hk : F.IsTop c k₀) (hn : 0 < n) (hc₁ : 2 * n ≤ c) (hc₂ : c ≤ 4 * n) (hj : 0 < j) (hjn : j ≤ n)
    {x : ℝ} (hx₀ : 0 < x) (hx₁ : x ≤ 1)
    (hx : F.Z n (2 * n) ≤ F.ev (2 * n) i₀ ^ n * (1 + x)) :
    Real.log (F.Z (2 * n) c) ≤ (2 * n : ℕ) * Real.log (F.ev c k₀) +
      (x ^ (2 : ℝ) + 2 * n / j * x ^ ((2 : ℝ) - j / n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have h2n : 0 < 2 * n := by omega
  have hc : 0 < c := h2n.trans_le hc₁
  have hc₁' : 2 * (n : ℝ) ≤ c := by exact_mod_cast hc₁
  have hc₂' : (c : ℝ) ≤ 4 * n := by exact_mod_cast hc₂
  set M := Real.log (F.ev (2 * n) i₀) with hM
  set G := Real.log (F.ev c k₀) with hG
  -- the trace at a time `a ≥ n` on the circle of length `2 * n`
  have hlog : ∀ a : ℕ, n ≤ a → Real.log (F.Z a (2 * n)) ≤ a * M + x ^ ((a : ℝ) / n) := by
    intro a ha
    have h1 := h.Z_le_of_le hn ha h2n hx
    have hpos : 0 < 1 + x ^ ((a : ℝ) / n) := by positivity
    have h2 := Real.log_le_log (F.Z_pos (hn.trans_le ha) h2n) h1
    rw [Real.log_mul (pow_pos h.1 a).ne' hpos.ne', Real.log_pow] at h2
    linarith [Real.log_le_sub_one_of_pos hpos]
  -- upper bound at length `c`
  have hup : Real.log (F.Z (2 * n) c) ≤ c * M + x ^ (2 : ℝ) := by
    rw [F.symm h2n hc]
    refine (hlog c (by omega)).trans ?_
    have : x ^ ((c : ℝ) / n) ≤ x ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hx₀ hx₁ (by rw [le_div_iff₀ hn']; linarith)
    linarith
  set δ : ℝ := x ^ ((2 : ℝ) - j / n) with hδ
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hx₀ _
  -- lower bound for the ground state at length `c`
  have hlow : ((c : ℝ) / (2 * n)) * M - (c - 2 * n) / (2 * n * j) * δ ≤ G := by
    rcases hc₁.eq_or_lt with hceq | hclt
    · subst hceq
      have h1 : M ≤ G := Real.log_le_log h.1 (hk.2 i₀)
      have h2 : ((2 * n : ℕ) : ℝ) / (2 * n) = 1 := by
        push_cast; exact div_self (by positivity)
      have h3 : ((2 * n : ℕ) : ℝ) - 2 * n = 0 := by push_cast; ring
      rw [h2, h3, zero_div, zero_mul, one_mul, sub_zero]
      exact h1
    · obtain ⟨b₀, hb₀⟩ : ∃ b₀, b₀ + j = 2 * n := ⟨2 * n - j, by omega⟩
      have hb₀n : n ≤ b₀ := by omega
      have hb₀' : (b₀ : ℝ) = 2 * n - j := by
        have : (b₀ : ℝ) + j = 2 * n := by exact_mod_cast hb₀
        linarith
      have hclt' : 2 * (n : ℝ) < c := by exact_mod_cast hclt
      have hb0pos : 0 < b₀ := hn.trans_le hb₀n
      have hshort : Real.log (F.Z (2 * n) b₀) ≤ b₀ * M + δ := by
        rw [F.symm h2n hb0pos]
        refine (hlog b₀ hb₀n).trans (le_of_eq ?_)
        rw [hδ, hb₀']
        congr 2
        field_simp
      have hZ1 := F.Z_pos one_pos hc
      set K := Real.log (F.Z 1 c) - G with hK
      -- compare all large times
      have key : ((c : ℝ) - b₀) * M ≤
          (c - 2 * n) / (2 * n) * (b₀ * M + δ) + j * G := by
        refine le_of_forall_nat_mul_le (K := j * K) (2 * n) fun a ha => ?_
        have ha0 : 0 < a := h2n.trans_le ha
        have ha' : (0 : ℝ) < a := by exact_mod_cast ha0
        have hconv := F.log_Z_convex (a := a) ha0 hb0pos (m := 2 * n) (c := c) (by omega) hclt
        have h1 : (a : ℝ) * M ≤ Real.log (F.Z a (2 * n)) := by
          have := Real.log_le_log (pow_pos h.1 a) (h.pow_le ha0 h2n)
          rwa [Real.log_pow] at this
        have h2 : Real.log (F.Z a b₀) ≤ (a : ℝ) / (2 * n) * (b₀ * M + δ) := by
          have h3 := F.log_Z_le_mul (n := 2 * n) h2n ha hb0pos
          push_cast at h3
          exact h3.trans (mul_le_mul_of_nonneg_left hshort (by positivity))
        have h4 : Real.log (F.Z a c) ≤ a * G + K := by
          have hle : F.Z a c ≤ F.ev c k₀ ^ (a - 1) * F.Z 1 c := by
            refine hasSum_le (fun i => ?_) (F.hasSum ha0 hc) ((F.hasSum one_pos hc).mul_left _)
            calc F.ev c i ^ a = F.ev c i ^ (a - 1) * F.ev c i ^ 1 := by
                  rw [← pow_add]; congr 1; omega
              _ ≤ F.ev c k₀ ^ (a - 1) * F.ev c i ^ 1 :=
                  mul_le_mul_of_nonneg_right
                    (pow_le_pow_left₀ (F.ev_nonneg c i) (hk.2 i) _)
                    (pow_nonneg (F.ev_nonneg c i) 1)
          have h5 := Real.log_le_log (F.Z_pos ha0 hc) hle
          rw [Real.log_mul (pow_pos hk.1 _).ne' hZ1.ne', Real.log_pow,
            Nat.cast_sub (by omega : 1 ≤ a)] at h5
          rw [hK]
          push_cast at h5
          linarith
        have h2m : ((2 * n : ℕ) : ℝ) = 2 * n := by push_cast; ring
        rw [h2m] at hconv
        have e1 : (2 * (n : ℝ) - b₀) = j := by rw [hb₀']; ring
        rw [e1] at hconv
        have hcb : 0 ≤ (c : ℝ) - b₀ := by rw [hb₀']; linarith
        have h6 := mul_le_mul_of_nonneg_left h1 hcb
        have h7 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ (c : ℝ) - 2 * n)
        have h8 := mul_le_mul_of_nonneg_left h4 hj'.le
        calc (a : ℝ) * (((c : ℝ) - b₀) * M) = ((c : ℝ) - b₀) * (a * M) := by ring
          _ ≤ (c - 2 * n) * (a / (2 * n) * (b₀ * M + δ)) + j * (a * G + K) := by linarith
          _ = a * ((c - 2 * n) / (2 * n) * (b₀ * M + δ) + j * G) + j * K := by ring
      have h9 : (c : ℝ) / (2 * n) * M - (c - 2 * n) / (2 * n * j) * δ =
          ((((c : ℝ) - b₀) * M) - (c - 2 * n) / (2 * n) * (b₀ * M + δ)) / j := by
        rw [hb₀']
        field_simp
        ring
      rw [h9, div_le_iff₀ hj']
      linarith
  have h2m : ((2 * n : ℕ) : ℝ) = 2 * n := by push_cast; ring
  rw [h2m]
  have h10 := mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ 2 * n)
  have h11 : 2 * (n : ℝ) * ((c : ℝ) / (2 * n) * M - (c - 2 * n) / (2 * n * j) * δ) =
      c * M - (c - 2 * n) / j * δ := by
    field_simp
  have h12 : ((c : ℝ) - 2 * n) / j * δ ≤ 2 * n / j * δ :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hj'.le) hδ0.le
  linarith

/-- The exponent of the bound on the excited part after `k` doublings. -/
noncomputable def rate (k : ℕ) : ℝ := 9 / 10 * 2 ^ k + 53 / 10 + 7 / 10 * k

theorem rate_pos (k : ℕ) : 0 < rate k := by unfold rate; positivity

/-- The doubling step maps the bound `exp (-rate k)` to `exp (-rate (k + 1))`. -/
theorem rate_step (k : ℕ) :
    Real.exp (Real.exp (-rate k) ^ (2 : ℝ) +
      2 ^ (k + 2) * Real.exp (-rate k) ^ ((2 : ℝ) - 1 / 2 ^ (k + 1))) ≤
      1 + Real.exp (-rate (k + 1)) := by
  have hp : (1 : ℝ) + k ≤ 2 ^ k := by
    have := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) k
    norm_num at this
    linarith
  have hpk : (0 : ℝ) < 2 ^ k := by positivity
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  set q := Real.exp (-rate (k + 1)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  -- the quadratic term
  have h1 : Real.exp (-rate k) ^ (2 : ℝ) ≤ Real.exp (-(23 / 5)) * q := by
    rw [← Real.exp_mul, hq, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    unfold rate
    push_cast
    rw [pow_succ]
    nlinarith
  -- the main term
  have h2 : (2 : ℝ) ^ (k + 2) * Real.exp (-rate k) ^ ((2 : ℝ) - 1 / 2 ^ (k + 1)) ≤
      Real.exp (-(11 / 100)) * q := by
    have h3 : (2 : ℝ) ^ (k + 2) = Real.exp ((k + 2) * Real.log 2) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log two_pos, ← Real.rpow_natCast]
      push_cast; rfl
    rw [h3, ← Real.exp_mul, hq, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h4 : rate k * (1 / 2 ^ (k + 1)) ≤ 31 / 10 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      unfold rate
      rw [pow_succ]
      nlinarith
    have h5 : (k + 2 : ℝ) * Real.log 2 ≤ (k + 2) * 0.6931471808 :=
      mul_le_mul_of_nonneg_left hlog2.le (by positivity)
    have h6 : -rate k * (2 - 1 / 2 ^ (k + 1)) = -2 * rate k + rate k * (1 / 2 ^ (k + 1)) := by ring
    rw [h6]
    have h7 : rate (k + 1) = 2 * rate k - 53 / 10 - 7 / 10 * k + 7 / 10 := by
      unfold rate; push_cast; rw [pow_succ]; ring
    rw [h7]
    unfold rate at *
    nlinarith
  have h8 : Real.exp (-(23 / 5)) ≤ 1 / 50 := by
    have : Real.exp (-(23 / 5) : ℝ) ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by norm_num)
    have h9 : Real.exp (-4 : ℝ) = Real.exp (-1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h10 := Real.exp_neg_one_lt_d9
    have h11 : Real.exp (-1 : ℝ) ^ 4 ≤ 0.3678794412 ^ 4 :=
      pow_le_pow_left₀ (Real.exp_pos _).le h10.le 4
    calc _ ≤ _ := this
      _ = _ := h9
      _ ≤ _ := h11
      _ ≤ 1 / 50 := by norm_num
  have h9 : Real.exp (-(11 / 100)) ≤ 9 / 10 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp (11 / 100 : ℝ)
    have h10 := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 100)
    norm_num at h10 ⊢
    linarith
  have hqs : q ≤ 1 / 50 := by
    refine le_trans ?_ h8
    rw [hq]
    apply Real.exp_le_exp.mpr
    unfold rate
    push_cast
    have : (0 : ℝ) < 2 ^ (k + 1) := by positivity
    linarith
  set y := Real.exp (-rate k) ^ (2 : ℝ) +
      2 ^ (k + 2) * Real.exp (-rate k) ^ ((2 : ℝ) - 1 / 2 ^ (k + 1)) with hy
  have hy0 : 0 ≤ y := by positivity
  have hyq : y ≤ 23 / 25 * q := by nlinarith
  have hy1 : |y| ≤ 1 := by rw [abs_of_nonneg hy0]; linarith
  have h12 := Real.abs_exp_sub_one_sub_id_le hy1
  have h13 := (abs_le.mp h12).2
  nlinarith

/-- **Single-scale mass gap criterion with two exchangeable axes.**  One inequality between the
partition functions of the `n × 2n` and the `2n × 2n` torus, for one even `n > 0`, gives a simple
largest eigenvalue and a gap of at least `(9 / 10) / n` on every circle of length `b ≥ 2 * n`. -/
theorem exists_isTop_forall_ne_le {n : ℕ} (hn : 0 < n) (hev : Even n)
    (hcrit : F.Z n (2 * n) ^ 2 ≤ (1 + 1 / 500) * F.Z (2 * n) (2 * n)) {b : ℕ} (hb : 2 * n ≤ b) :
    ∃ j, F.IsTop b j ∧ ∀ i, i ≠ j → F.ev b i ≤ Real.exp (-(9 / 10) / n) * F.ev b j := by
  classical
  obtain ⟨m, hm⟩ := hev
  have hm0 : 0 < m := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  -- one doubling, for every length of the next circle
  have hstep : ∀ k N : ℕ, N = 2 ^ k * n →
      (∀ j : ι (2 * N), F.IsTop (2 * N) j →
        F.Z N (2 * N) ≤ F.ev (2 * N) j ^ N * (1 + Real.exp (-rate k))) →
      ∀ c, 2 * N ≤ c → c ≤ 4 * N → ∀ j : ι c, F.IsTop c j →
        F.Z (2 * N) c ≤ F.ev c j ^ (2 * N) * (1 + Real.exp (-rate (k + 1))) := by
    intro k N hN hyp c hc₁ hc₂ j hj
    have hNm : N = 2 ^ (k + 1) * m := by rw [hN, hm, pow_succ]; ring
    have hN0 : 0 < N := by rw [hNm]; positivity
    have hmN : m ≤ N := by
      rw [hNm]; exact Nat.le_mul_of_pos_left m (by positivity)
    obtain ⟨i₀, hi₀⟩ := F.exists_isTop (by omega : 0 < 2 * N)
    have h1 := hi₀.log_Z_double_le hj hN0 hc₁ hc₂ hm0 hmN (Real.exp_pos (-rate k))
      (Real.exp_le_one_iff.mpr (by linarith [rate_pos k])) (hyp i₀ hi₀)
    have hNr : (N : ℝ) = 2 ^ (k + 1) * m := by rw [hNm]; push_cast; ring
    have e1 : 2 * (N : ℝ) / m = 2 ^ (k + 2) := by
      rw [hNr, pow_succ _ (k + 1)]; field_simp
    have e2 : (m : ℝ) / N = 1 / 2 ^ (k + 1) := by rw [hNr]; field_simp
    rw [e1, e2] at h1
    have hZ := F.Z_pos (by omega : 0 < 2 * N) (by omega : 0 < c)
    calc F.Z (2 * N) c = Real.exp (Real.log (F.Z (2 * N) c)) := (Real.exp_log hZ).symm
      _ ≤ _ := Real.exp_le_exp.mpr h1
      _ = F.ev c j ^ (2 * N) * _ := by
        rw [Real.exp_add, ← Real.log_pow, Real.exp_log (pow_pos hj.1 _)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (rate_step k) (pow_nonneg hj.1.le _)
  -- the initial bound
  have hbase : ∀ j : ι (2 * n), F.IsTop (2 * n) j →
      F.Z n (2 * n) ≤ F.ev (2 * n) j ^ n * (1 + Real.exp (-rate 0)) := by
    intro j hj
    have h2n : 0 < 2 * n := by omega
    have hZ := F.Z_pos hn h2n
    have h1 : F.Z (2 * n) (2 * n) ≤ F.ev (2 * n) j ^ n * F.Z n (2 * n) := by
      refine hasSum_le (fun i => ?_) (F.hasSum h2n h2n) ((F.hasSum hn h2n).mul_left _)
      have e : F.ev (2 * n) i ^ (2 * n) = F.ev (2 * n) i ^ n * F.ev (2 * n) i ^ n := by
        rw [← pow_add]; congr 1; omega
      rw [e]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (F.ev_nonneg _ i) (hj.2 i) n)
        (pow_nonneg (F.ev_nonneg _ i) n)
    have h2 : F.Z n (2 * n) ≤ (1 + 1 / 500) * F.ev (2 * n) j ^ n := by
      refine le_of_mul_le_mul_right ?_ hZ
      nlinarith
    have h3 : (1 / 500 : ℝ) ≤ Real.exp (-rate 0) := by
      have e : rate 0 = 31 / 5 := by unfold rate; norm_num
      rw [e, Real.exp_neg, one_div]
      refine inv_anti₀ (Real.exp_pos _) ?_
      refine (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num : 5 ≠ 0)).mp ?_
      have e2 : Real.exp (31 / 5) ^ 5 = Real.exp 1 ^ 31 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
      rw [e2]
      calc Real.exp 1 ^ 31 ≤ 2.7182818286 ^ 31 :=
            pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 31
        _ ≤ 500 ^ 5 := by norm_num
    calc F.Z n (2 * n) ≤ (1 + 1 / 500) * F.ev (2 * n) j ^ n := h2
      _ ≤ (1 + Real.exp (-rate 0)) * F.ev (2 * n) j ^ n :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hj.1.le n)
      _ = _ := mul_comm _ _
  -- the bound after `k` doublings
  have hind : ∀ k N : ℕ, N = 2 ^ k * n → ∀ j : ι (2 * N), F.IsTop (2 * N) j →
      F.Z N (2 * N) ≤ F.ev (2 * N) j ^ N * (1 + Real.exp (-rate k)) := by
    intro k
    induction k with
    | zero =>
      intro N hN
      rw [pow_zero, one_mul] at hN
      subst hN
      exact hbase
    | succ k ih =>
      intro N hN
      obtain rfl : N = 2 * (2 ^ k * n) := by rw [hN, pow_succ]; ring
      exact hstep k _ rfl (ih _ rfl) _ (by omega) (by omega)
  -- choose the doubling step that reaches `b`
  have h2n : 0 < 2 * n := by omega
  have hb0 : 0 < b := h2n.trans_le hb
  set k := Nat.log 2 (b / (2 * n)) with hk
  have hq1 : 1 ≤ b / (2 * n) := (Nat.one_le_div_iff h2n).mpr hb
  have hk1 : 2 ^ k * (2 * n) ≤ b :=
    (Nat.le_div_iff_mul_le h2n).mp (Nat.pow_log_le_self 2 (by omega))
  have hk2 : b < 2 ^ (k + 1) * (2 * n) :=
    (Nat.div_lt_iff_lt_mul h2n).mp (Nat.lt_pow_succ_log_self (by norm_num) _)
  set N := 2 ^ k * n with hN
  have hN0 : 0 < N := by positivity
  have hb1 : 2 * N ≤ b := by rw [hN]; linarith [hk1]
  have hb2 : b ≤ 4 * N := by
    have : 2 ^ (k + 1) * (2 * n) = 4 * N := by rw [hN, pow_succ]; ring
    omega
  obtain ⟨j, hj⟩ := F.exists_isTop hb0
  refine ⟨j, hj, fun i hi => ?_⟩
  have h1 := hstep k N hN (hind k N hN) b hb1 hb2 j hj
  have h2 : F.ev b i ^ (2 * N) + F.ev b j ^ (2 * N) ≤ F.Z (2 * N) b := by
    have := sum_le_hasSum {i, j} (fun l _ => pow_nonneg (F.ev_nonneg b l) (2 * N))
      (F.hasSum (by omega : 0 < 2 * N) hb0)
    rwa [Finset.sum_pair hi] at this
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine (pow_le_pow_iff_left₀ (F.ev_nonneg b i)
    (mul_nonneg (Real.exp_pos _).le hj.1.le) (by omega : 2 * N ≠ 0)).mp ?_
  have h3 : Real.exp (-rate (k + 1)) ≤ Real.exp (-(9 / 10) / n) ^ (2 * N) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have e : ((2 * N : ℕ) : ℝ) * (-(9 / 10) / n) = -(9 / 10 * 2 ^ (k + 1)) := by
      rw [hN]; push_cast; rw [pow_succ]; field_simp
    rw [e]
    unfold rate
    have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  rw [mul_pow]
  have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hj.1.le (2 * N))
  linarith

end TraceFamily

end TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis
