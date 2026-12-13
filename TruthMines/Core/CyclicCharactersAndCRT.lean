module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.Tactic.Ring

/-!
# Binary Modular Exponentiation, Primitive-Root Certification, and CRT Character Decompositions

Reusable pure-kernel arithmetic and cyclic-group character utilities:
* `modPowNat m u fuel e` — `O(log e)` binary modular exponentiation computing `u ^ e % m`
  for `e < 2 ^ fuel` without intermediate bignum blowup (`modPowNat_eq`),
* `orderOf_zmod_eq_of_modPowNat` — pure-kernel primitive-root certification for `(ZMod p)ˣ`
  using `modPowNat` on `(p - 1) / q` for prime factors `q ∣ (p - 1)`,
* `zmodProdRingEquiv` / `zmodProdAddEquiv` — CRT product decomposition `ZMod (m * n) ≃+* ZMod m × ZMod n`
  for coprime moduli `m, n`.
-/

@[expose] public section

namespace TruthMines.Core

/-- Fast `O(log e)` binary modular exponentiation `u ^ e % m` bounded by `fuel` bits. -/
def modPowNat (m u : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | n + 1, e =>
    let x := modPowNat m u n (e / 2)
    (x * x * (u ^ (e % 2))) % m

/-- Correctness of `modPowNat`: whenever `e < 2 ^ fuel`, `modPowNat m u fuel e = u ^ e % m`. -/
theorem modPowNat_eq (m u fuel e : ℕ) (h : e < 2 ^ fuel) :
    modPowNat m u fuel e = u ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    simp only [pow_zero] at h
    have he : e = 0 := by omega
    subst he
    simp [modPowNat]
  | succ n ih =>
    rw [Nat.pow_succ] at h
    have hdiv : e / 2 < 2 ^ n := by omega
    rw [modPowNat, ih (e / 2) hdiv]
    rw [← Nat.mod_mul_mod, ← Nat.mul_mod, Nat.mod_mul_mod, ← pow_add, ← pow_add]
    have hsplit : e / 2 + e / 2 + e % 2 = e := by omega
    rw [hsplit]

/-- Pure-kernel certification of primitive roots modulo a prime `p`:
if `u ^ (p - 1) ≡ 1 [MOD p]` and `u ^ ((p - 1) / q) ≢ 1 [MOD p]` for every prime factor `q`
of `p - 1`, then `orderOf (u : ZMod p) = p - 1`. -/
theorem orderOf_zmod_eq_of_pow_mod {p u : ℕ} [Fact p.Prime]
    (hfull : u ^ (p - 1) % p = 1)
    (hfactors : (p - 1).primeFactorsList.all (fun q => u ^ ((p - 1) / q) % p != 1) = true) :
    orderOf (u : ZMod p) = p - 1 := by
  have hp : p.Prime := Fact.out
  have h1 : (u : ZMod p) ^ (p - 1) = 1 := by
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, hfull, Nat.cast_one]
  have hdvd : orderOf (u : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one h1
  have hpos_ord : 0 < orderOf (u : ZMod p) := by
    refine orderOf_pos_iff.mpr ?_
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨p - 1, Nat.sub_pos_of_lt hp.one_lt, h1⟩
  by_contra hne
  have hlt : orderOf (u : ZMod p) < p - 1 := lt_of_le_of_ne (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hdvd) hne
  obtain ⟨k, hk⟩ := hdvd
  have hk_gt : 1 < k := by
    rcases k with _ | _ | k
    · simp at hk; omega
    · simp at hk; omega
    · omega
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hk_gt)
  have hq_mem : q ∈ (p - 1).primeFactorsList := by
    refine Nat.mem_primeFactorsList (Nat.sub_ne_zero_of_lt hp.one_lt) |>.mpr ⟨hq_prime, ?_⟩
    exact dvd_trans hq_dvd ⟨orderOf (u : ZMod p), by rw [mul_comm]; exact hk⟩
  have hcheck := List.all_eq_true.mp hfactors q hq_mem
  have hdiv_dvd : orderOf (u : ZMod p) ∣ (p - 1) / q := by
    obtain ⟨m, hm⟩ := hq_dvd
    refine ⟨m, ?_⟩
    have hmul : (p - 1) / q = orderOf (u : ZMod p) * m := by
      refine Nat.div_eq_of_eq_mul_left hq_prime.pos ?_
      calc
        p - 1 = orderOf (u : ZMod p) * k := hk
        _ = orderOf (u : ZMod p) * (q * m) := by rw [hm]
        _ = orderOf (u : ZMod p) * m * q := by ring
    exact hmul
  have hpow_one : (u : ZMod p) ^ ((p - 1) / q) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp hdiv_dvd
  have hmod_one : u ^ ((p - 1) / q) % p = 1 := by
    have hcast : (((u ^ ((p - 1) / q) % p : ℕ) : ZMod p)) = (1 : ZMod p) := by
      rw [ZMod.natCast_mod, Nat.cast_pow, hpow_one]
    have hlt_p : u ^ ((p - 1) / q) % p < p := Nat.mod_lt _ hp.pos
    have h1_lt : 1 < p := hp.one_lt
    have hval := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt hlt_p, ZMod.val_one] at hval
  simp [hmod_one] at hcheck

/-- Fast pure-kernel primitive-root certification using `modPowNat` with `fuel` bits
(`p < 2 ^ fuel`). -/
theorem orderOf_zmod_eq_of_modPowNat {p u fuel : ℕ} [Fact p.Prime]
    (hp_lt : p < 2 ^ fuel)
    (hfull : modPowNat p u fuel (p - 1) = 1)
    (hfactors : (p - 1).primeFactorsList.all
      (fun q => modPowNat p u fuel ((p - 1) / q) != 1) = true) :
    orderOf (u : ZMod p) = p - 1 := by
  refine orderOf_zmod_eq_of_pow_mod ?_ ?_
  · rwa [← modPowNat_eq p u fuel (p - 1) (by omega)]
  · refine List.all_eq_true.mpr fun q hq => ?_
    have hle : (p - 1) / q ≤ p - 1 := Nat.div_le_self (p - 1) q
    rw [← modPowNat_eq p u fuel ((p - 1) / q) (by omega)]
    exact List.all_eq_true.mp hfactors q hq

/-- Chinese Remainder Theorem ring isomorphism `ZMod (m * n) ≃+* ZMod m × ZMod n`
for coprime moduli `m, n`. -/
def zmodProdRingEquiv {m n : ℕ} (hcop : Nat.Coprime m n) :
    ZMod (m * n) ≃+* ZMod m × ZMod n :=
  ZMod.chineseRemainder hcop

/-- Chinese Remainder Theorem additive group isomorphism `ZMod (m * n) ≃+ ZMod m × ZMod n`
for coprime moduli `m, n`. -/
def zmodProdAddEquiv {m n : ℕ} (hcop : Nat.Coprime m n) :
    ZMod (m * n) ≃+ ZMod m × ZMod n :=
  (ZMod.chineseRemainder hcop).toAddEquiv

end TruthMines.Core
