module

public import TruthMines.ZetaMultiplicity.TorusReflection
import TruthMines.ZetaMultiplicity.SmallCentralizer

/-!
# Large subgroups with a self-centralizing involution

The odd-order subgroup has at least q/2 elements. Its index in the
ambient torus is odd and less than three, hence one.
-/

@[expose] public noncomputable section

open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2] {K : Subgroup SL(2,F)}

theorem small_cent_case (hq : Fintype.card F ≤ Nat.card K) (hk : 2 < Nat.card K)
    {j : K} (hj : j*j = 1) (hn : j ≠ 1)
    (hc : ∀ a : K, Commute j a → a = 1 ∨ a = j) : Reflected K := by
  obtain ⟨R,hR,ha,hr,hjR⟩ := small_centralizer hj hn hc
  have ht : 1 < Nat.card R := by omega
  have : Nontrivial R := Fintype.one_lt_card_iff_nontrivial.mp (by rwa [← Nat.card_eq_fintype_card])
  obtain ⟨x,hx⟩ := exists_ne (1 : R)
  have he : tr x.val.val ≠ 0 := by
    intro he
    have hu : x.val * x.val = 1 := Subtype.ext ((tr_zero _).mp he)
    have hv := hr x x.prop
    rw [← mul_eq_one_iff_eq_inv.mp hu] at hv
    rcases hc x hv with hs|hs
    · exact hx (Subtype.ext hs)
    · exact hjR (hs ▸ x.prop)
  let C := cent x.val.val
  have hle : R.map K.subtype ≤ C := by
    rintro _ ⟨y,hy,rfl⟩
    exact mem_cent.mpr ((ha x x.prop y hy).map K.subtype)
  have heq : R.map K.subtype = C := by
    apply Subgroup.eq_of_le_of_card_ge hle
    have hd := Subgroup.card_dvd_of_le hle
    rw [Subgroup.card_map_of_injective K.subtype_injective] at hd ⊢
    obtain ⟨d,hd⟩ := hd
    have hb : Nat.card C ≤ Fintype.card F + 1 := cent_size he
    have ho : ¬2 ∣ Nat.card C :=
      odd_size (fun _ h => tr_ne_of_comm he (mem_cent.mp h))
    have hh : d < 3 := by
      by_contra! h
      have := Nat.mul_le_mul_left (Nat.card R) h
      omega
    interval_cases d
    · omega
    · omega
    · omega
  refine reflected_normalizer he ?_ j.prop (congrArg Subtype.val (hr x x.prop))
  change C ≤ K
  rw [← heq]
  rintro _ ⟨a,_,rfl⟩
  exact a.prop

end TruthMines.ZetaMultiplicity.Split
