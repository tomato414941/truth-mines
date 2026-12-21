import TruthMines.PlaneValueSemigroup.Defs
import Mathlib.Data.Nat.ModEq

/-!
# Residue blocks in the construction of a triangular basis

The indices in one block enumerate a subgroup of the residues modulo the content
of the first leading exponent. The order of a new residue gives the next radix.
-/

namespace TruthMines.PlaneValueSemigroup

/-- The radial exponents in a block. The index also records the outer degree. -/
structure Block (d g r : ℕ) (s : ℕ → ℕ) : Prop where
  gpos : 0 < g
  rpos : 0 < r
  size : r * g = d
  dvd : ∀ i < r, g ∣ s i
  sep : ∀ i < r, ∀ j < r, s i ≡ s j [MOD d] → i = j
  top : ∀ i < r, s i ≤ s (r-1)

namespace Block

variable {d g r : ℕ} {s : ℕ → ℕ}

theorem initial (hd : 0 < d) : Block d d 1 (fun _ => 0) where
  gpos := hd
  rpos := by decide
  size := one_mul _
  dvd _ _ := dvd_zero _
  sep _ _ _ _ _ := by omega
  top _ _ := le_rfl

theorem dpos (b : Block d g r s) : 0 < d :=
  b.size ▸ Nat.mul_pos b.rpos b.gpos

theorem lower (b : Block d g r s) {t : ℕ} (ht : g ∣ t) :
    ∃ i < r, s i ≡ t [MOD d] := by
  let f : Fin r → Fin r := fun i => ⟨s i / g % r, Nat.mod_lt _ b.rpos⟩
  have lift : ∀ {x y : ℕ}, g ∣ x → g ∣ y → x / g ≡ y / g [MOD r] → x ≡ y [MOD d] := by
    intro x y hx hy h
    simpa only [Nat.div_mul_cancel hx, Nat.div_mul_cancel hy, b.size] using h.mul_right' g
  have inj : Function.Injective f := by
    intro i j eq
    exact Fin.ext (b.sep _ i.isLt _ j.isLt
      (lift (b.dvd _ i.isLt) (b.dvd _ j.isLt) (congrArg Fin.val eq)))
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective inj ⟨t / g % r, Nat.mod_lt _ b.rpos⟩
  exact ⟨i, i.isLt, lift (b.dvd _ i.isLt) ht (congrArg Fin.val hi)⟩

/-- The strict inequality is the point where the bracket bound rules out a
negative power of the first generator. -/
theorem correction (b : Block d g r s) {t : ℕ} (ht : g ∣ t) (h : s (r-1) < t + d) :
    ∃ i < r, ∃ k : ℕ, t = s i + k * d := by
  obtain ⟨i, hi, he⟩ := b.lower ht
  have hle := he.le_of_lt_add (lt_of_le_of_lt (b.top i hi) h)
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_exists_eq_add hle).mp he
  exact ⟨i, hi, k, by rw [mul_comm k]; exact hk⟩

def join (r t : ℕ) (s : ℕ → ℕ) (i : ℕ) : ℕ := s (i % r) + i / r * t

theorem last_index {r k : ℕ} (hr : 0 < r) (hk : 0 < k) :
    (k*r-1) % r = r-1 ∧ (k*r-1) / r = k-1 := by
  have e : k*r-1 = (r-1) + (k-1)*r := by
    rw [Nat.sub_mul, one_mul]
    have := Nat.mul_le_mul_right r hk
    omega
  rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : r-1 < r)]
  rw [mul_comm (k-1), Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt (by omega : r-1 < r)]
  simp

theorem last_join {k : ℕ} (hr : 0 < r) (hk : 0 < k) (t : ℕ) (s : ℕ → ℕ) :
    join r t s (k*r-1) = s (r-1) + (k-1)*t := by
  rw [join, (last_index hr hk).1, (last_index hr hk).2]

theorem smaller (b : Block d g r s) {t : ℕ} (ht : ¬g ∣ t) : Nat.gcd g t < g :=
  lt_of_le_of_ne (Nat.le_of_dvd b.gpos (Nat.gcd_dvd_left g t))
    (mt Nat.gcd_eq_left_iff_dvd.mp ht)

theorem step_size (b : Block d g r s) {t : ℕ} (ht : ¬g ∣ t) :
    1 < g / Nat.gcd g t := by
  have eq := Nat.div_mul_cancel (Nat.gcd_dvd_left g t)
  by_contra! hl
  have h := Nat.mul_le_mul_right (g.gcd t) hl
  rw [eq, one_mul] at h
  exact (b.smaller ht).not_ge h

theorem return_dvd (g t : ℕ) : g ∣ (g / Nat.gcd g t) * t := by
  obtain ⟨u, hu⟩ := Nat.gcd_dvd_right g t
  refine ⟨u, ?_⟩
  calc
    _ = (g / Nat.gcd g t) * (Nat.gcd g t * u) := congrArg ((g / Nat.gcd g t) * ·) hu
    _ = g * u := by rw [← mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_left g t)]

theorem grow (b : Block d g r s) {t : ℕ} (ht : ¬g ∣ t) :
    Block d (g.gcd t) (g / g.gcd t * r) (join r t s) := by
  have hk := Nat.lt_trans Nat.zero_lt_one (b.step_size ht)
  have hq : ∀ i < g / g.gcd t * r, i / r < g / g.gcd t :=
    fun _ h => (Nat.div_lt_iff_lt_mul b.rpos).mpr h
  refine ⟨Nat.gcd_pos_of_pos_left _ b.gpos, Nat.mul_pos hk b.rpos, ?_, ?_, ?_, ?_⟩
  · rw [mul_comm _ r, mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_left g t), b.size]
  · intro i _
    exact dvd_add ((Nat.gcd_dvd_left _ _).trans (b.dvd _ (Nat.mod_lt i b.rpos)))
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _)
  · intro i hi j hj h
    unfold join at h
    have hi' := Nat.mod_lt i b.rpos
    have hj' := Nat.mod_lt j b.rpos
    have hm : s (i%r) ≡ s (j%r) [MOD g] :=
      (b.dvd _ hi').modEq_zero_nat.trans (b.dvd _ hj').zero_modEq_nat
    have hg : g ∣ d := ⟨r, by rw [mul_comm, b.size]⟩
    have hv := (Nat.ModEq.add_left_cancel hm (h.of_dvd hg)).cancel_right_div_gcd b.gpos
    have he := hv.eq_of_lt_of_lt (hq i hi) (hq j hj)
    rw [he] at h
    have hw := b.sep _ hi' _ hj' (Nat.ModEq.add_right_cancel' _ h)
    calc
      i = i % r + r * (i / r) := (Nat.mod_add_div i r).symm
      _ = j := by rw [he, hw, Nat.mod_add_div]
  · intro i hi
    rw [last_join b.rpos hk, join]
    exact Nat.add_le_add (b.top _ (Nat.mod_lt i b.rpos))
      (Nat.mul_le_mul_right t (Nat.le_sub_one_of_lt (hq i hi)))

end Block

end TruthMines.PlaneValueSemigroup
