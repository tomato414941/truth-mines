module

public import TruthMines.Results.GenericCayleyOrderTwo.PrimaryTypes

/-! Realizability of a prescribed finite primary group, with the exact
factor-count padding and the constructive nongeneric correspondence. -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.GenericCayleyOrderTwo

variable {P : Type*} [AddCommGroup P] [Finite P]

theorem generic_type_necessary (d : ℕ) (w : Vertex (d+1) → ℕ) (hw : generic w)
    (hc : connected w) (e : TwoPrimary (CriticalGroup w) ≃+ P) :
    Nat.card (ModMultiple 2 P)=2^(2^d-1) ∧
      ∃ q : Vertex d → ℕ, ¬generic q ∧ connected q ∧
        Nonempty (TwoPrimary (CriticalGroup q) ≃+ Multiple 2 P) := by
  letI := critical_finite _ _ hc
  constructor
  · rw [← Nat.card_congr (modMultipleCongr 2 e).toEquiv]
    exact generic_binary_count d w hw hc
  · obtain ⟨k,hk⟩ := primary_uniform_exponent (A:=CriticalGroup w)
    obtain ⟨s,hs⟩ := exists_split d _ hw
    obtain ⟨⟨q,hqc,_,hq⟩,hall⟩ := forward_precision d (k+1) w s hs
    letI := critical_finite _ _ hqc
    obtain ⟨hqg,⟨E⟩⟩ := hall q hq
    let f := primary_forward k (killed_mono k (k+1) (by omega) hk) (precision_group_equiv (k+1) E)
    exact ⟨q,hqg,hqc,⟨f.symm.trans (multipleCongr 2 e)⟩⟩

theorem primitive_generic_type_sufficient (d : ℕ) (hP : ∀ p : P, ∃ k : ℕ, (2^k:ℕ) • p=0)
    (hcard : Nat.card (ModMultiple 2 P)=2^(2^d-1))
    (q : Vertex d → ℕ) (hq : ¬generic q) (hc : connected q)
    (e : TwoPrimary (CriticalGroup q) ≃+ Multiple 2 P) :
    ∃ w : Vertex (d+1) → ℕ, generic w ∧ connected w ∧ primitive w ∧ w 0=0 ∧
      Nonempty (TwoPrimary (CriticalGroup w) ≃+ P) := by
  letI := critical_finite _ _ hc
  obtain ⟨k,hk⟩ := primary_uniform_exponent (A:=CriticalGroup q)
  obtain ⟨w,_,_,hwc,hwp,hw0,hwg,_,⟨E⟩⟩ := reverse_precision d k q hq
  letI := critical_finite _ _ hwc
  let f := (primary_reverse k hk (precision_group_equiv (k+1) E)).trans e
  have hW (p : TwoPrimary (CriticalGroup w)) : ∃ k : ℕ, (2^k:ℕ) • p=0 := by
    obtain ⟨k,hk⟩ := p.property
    exact ⟨k,Subtype.ext hk⟩
  have hC : Nat.card (ModMultiple 2 (TwoPrimary (CriticalGroup w)))=Nat.card (ModMultiple 2 P) := by
    rw [generic_binary_count d w hwg hwc,hcard]
  obtain ⟨iso⟩ := primary_type_unique hW hP f hC
  exact ⟨w,hwg,hwc,hwp,hw0,⟨iso⟩⟩

end TruthMines.Results.GenericCayleyOrderTwo
