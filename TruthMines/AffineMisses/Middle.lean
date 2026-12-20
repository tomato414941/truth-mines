module

public import Mathlib.RingTheory.Polynomial.Wronskian
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A middle coefficient survives polynomial multiplication
-/

@[expose] public section

namespace AffineMisses

open Finset Polynomial
noncomputable section

variable {p : ℕ} [Fact p.Prime]


private lemma constant_of_dzero (f : (ZMod p)[X]) (hf : f.natDegree < p)
    (hd : derivative f = 0) : f = C (f.coeff 0) := by
  ext i
  cases i with
  | zero => simp
  | succ i =>
    rw [coeff_C, ite_eq_right (Nat.succ_ne_zero _)]
    by_cases h : f.natDegree < i+1
    · exact coeff_eq_zero_of_natDegree_lt h
    have hh := congrArg (fun z : (ZMod p)[X] => z.coeff i) hd
    simp only [coeff_derivative, coeff_zero] at hh
    apply (mul_eq_zero.mp hh).resolve_right
    rw [← Nat.cast_add_one, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

private lemma proportional {g h : (ZMod p)[X]} (hg : g ≠ 0)
    (h₁ : g.natDegree < p) (h₂ : h.natDegree < p) (hw : wronskian g h = 0) :
    ∃ c : ZMod p, h = C c * g := by
  obtain ⟨a,b,ha,hb,hc⟩ := _root_.extract_gcd g h
  let z := GCDMonoid.gcd g h
  change g = z * a at ha
  change h = z * b at hb
  have hn := mul_ne_zero_iff.mp (show z * a ≠ 0 from ha ▸ hg)
  have hc' : IsCoprime a b := IsRelPrime.isCoprime
    (fun _ hx hy => isUnit_of_dvd_unit (dvd_gcd hx hy) hc)
  have hh : wronskian a b = 0 := by
    rw [ha,hb,wronskian,derivative_mul,derivative_mul] at hw
    apply (mul_eq_zero.mp (show z ^ 2 * wronskian a b = 0 by
      rw [wronskian]; linear_combination hw)).resolve_left (pow_ne_zero _ hn.1)
  obtain ⟨hda,hdb⟩ := hc'.wronskian_eq_zero_iff.mp hh
  by_cases hh' : h = 0
  · exact ⟨0, by simp [hh']⟩
  have ea := constant_of_dzero a ((natDegree_le_of_dvd (ha.symm ▸ dvd_mul_left a z : a ∣ g)
    hg).trans_lt h₁) hda
  have eb := constant_of_dzero b ((natDegree_le_of_dvd (hb.symm ▸ dvd_mul_left b z : b ∣ h)
    hh').trans_lt h₂) hdb
  have hu : a.coeff 0 ≠ 0 := fun hh => hn.2 (by rw [ea, hh, map_zero])
  refine ⟨b.coeff 0 / a.coeff 0, ?_⟩
  calc
    h = z * C (b.coeff 0) := hb.trans (congrArg (z * ·) eb)
    _ = C (b.coeff 0 / a.coeff 0) * (z * C (a.coeff 0)) := by
      rw [mul_left_comm, ← map_mul, div_mul_cancel₀ _ hu]
    _ = _ := by rw [← ea, ← ha]

def rootsPoly (A : Finset (ZMod p)) := ∏ a ∈ A, (X - C a)

lemma rootsPoly_ne (A : Finset (ZMod p)) : rootsPoly A ≠ 0 :=
  (monic_prod_X_sub_C id A).ne_zero

lemma rootsPoly_degree (A : Finset (ZMod p)) : (rootsPoly A).natDegree = A.card :=
  natDegree_finsetProd_X_sub_C_eq_card A id

private lemma no_full_root {A : Finset (ZMod p)} {m : ℕ} {q : (ZMod p)[X]}
    (hq : q ≠ 0) (hd : m + q.natDegree < p) (b : ZMod p) :
    ¬ (X - C b)^p ∣ rootsPoly A ^ m * q := by
  have h := mul_ne_zero (pow_ne_zero m (rootsPoly_ne A)) hq
  intro hdv
  have ht := (le_rootMultiplicity_iff h).mpr hdv
  rw [rootMultiplicity_mul h, ← count_roots, roots_pow, rootsPoly, roots_prod_X_sub_C,
    Multiset.count_nsmul] at ht
  have hh := natDegree_le_of_dvd (q.pow_rootMultiplicity_dvd b) hq
  rw [natDegree_pow, natDegree_X_sub_C, mul_one] at hh
  have hc := Nat.mul_le_mul_left m (Multiset.nodup_iff_count_le_one.mp A.nodup b)
  omega


/-- The extra factor q is the top homogeneous part of a putative relation
between evaluations on misses, dehomogenized at the first variable. -/
theorem middle {A : Finset (ZMod p)} {m d : ℕ} (hm : 1 ≤ m) (ha : 2 ≤ A.card)
    (hs : A.card * (m + 1) + 2*d + 2 ≤ 2*p)
    {q : (ZMod p)[X]} (hq : q ≠ 0) (hd : q.natDegree ≤ d) :
    ∃ i : ℕ, i < p ∧ A.card * m + d + 1 < p + i ∧ (rootsPoly A ^ m * q).coeff i ≠ 0 := by
  let f := rootsPoly A ^ m * q
  let n := A.card * m
  have hf : f ≠ 0 := mul_ne_zero (pow_ne_zero _ (rootsPoly_ne A)) hq
  have hn : f.natDegree = n + q.natDegree := by
    unfold f n
    rw [natDegree_mul (pow_ne_zero _ (rootsPoly_ne A)) hq, natDegree_pow,
      rootsPoly_degree, mul_comm m]
  rw [Nat.mul_add, Nat.mul_one] at hs
  have h2 : 2 * m ≤ n := Nat.mul_le_mul_right m ha
  have hmp : m + d < p := by unfold n at *; omega
  by_cases hlt : f.natDegree < p
  · exact ⟨f.natDegree, hlt, by unfold n at *; omega, leadingCoeff_ne_zero.mpr hf⟩
  let g := f /ₘ X ^ p
  let h := f %ₘ X ^ p
  have he : h + X ^ p * g = f := modByMonic_add_div f (X ^ p)
  have hg : g.natDegree = f.natDegree - p := by
    unfold g
    rw [natDegree_divByMonic f (monic_X_pow p), natDegree_X_pow]
  have h₁ : h.natDegree < p := by
    have hu : (X ^ p : (ZMod p)[X]) ≠ 1 := fun e => by
      have hh := congrArg natDegree e
      rw [natDegree_X_pow,natDegree_one] at hh
      omega
    simpa using natDegree_modByMonic_lt f (monic_X_pow p) hu
  have hg' : g ≠ 0 := fun ez => by
    rw [ez, mul_zero, add_zero] at he
    exact hlt (he ▸ h₁)
  by_contra! hgap
  have h₂ : h.natDegree ≤ n + d + 1 - p := by
    by_contra! hbad
    have hc := congrArg (fun w : (ZMod p)[X] => w.coeff h.natDegree) he
    simp only [coeff_add, coeff_X_pow_mul', ite_eq_right (not_le.mpr h₁), add_zero] at hc
    exact (leadingCoeff_ne_zero.mpr (show h ≠ 0 by
      intro ez; rw [ez,natDegree_zero] at hbad; omega))
      (hc.trans (hgap _ h₁ (by unfold n at *; omega)))
  have hw : rootsPoly A ^ (m-1) ∣ wronskian g h := by
    have hgd : derivative (X ^ p : (ZMod p)[X]) = 0 := by simp [derivative_pow]
    have hw' : wronskian g h = wronskian g f := by
      rw [← he, wronskian_add_right]
      simp only [wronskian,derivative_mul,hgd]
      ring
    have hf' : rootsPoly A ^ (m-1) ∣ f :=
      dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.sub_le m 1)) _
    rw [hw', wronskian]
    refine dvd_sub (dvd_mul_of_dvd_right ?_ _) (dvd_mul_of_dvd_right hf' _)
    unfold f
    rw [derivative_mul,derivative_pow]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.sub_le m 1)) _)
  have hz : wronskian g h = 0 := by
    by_contra hne
    have hh := (natDegree_le_of_dvd hw hne).trans_lt (natDegree_wronskian_lt_add hne)
    rw [natDegree_pow,rootsPoly_degree,mul_comm, Nat.mul_sub, Nat.mul_one] at hh
    unfold n at *
    omega
  obtain ⟨c,hc⟩ := proportional hg' (by unfold n at *; omega) h₁ hz
  apply no_full_root hq (by omega : m + q.natDegree < p) (-c) (A := A)
  refine ⟨g, ?_⟩
  change f = _
  rw [sub_pow_char, ← map_pow, ZMod.pow_card, map_neg, sub_neg_eq_add, add_mul, add_comm,
    ← hc, he]

end

end AffineMisses
