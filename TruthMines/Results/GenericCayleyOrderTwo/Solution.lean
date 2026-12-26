module

public import TruthMines.Results.GenericCayleyOrderTwo.Statement
public import TruthMines.Results.GenericCayleyOrderTwo.Primary
public import TruthMines.Results.GenericCayleyOrderTwo.FiniteCritical

/-! The complete two-way correspondence on actual critical groups. -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.GenericCayleyOrderTwo

/-- Every connected generic binary Cayley graph has a smaller connected
nongeneric graph whose entire 2-primary critical group is exactly the
image of doubling on the original graph's 2-primary critical group.
Conversely every connected nongeneric smaller graph occurs this way. -/
theorem full_generic_primary_correspondence : Claim.full_generic_primary_correspondence := by
  intro d
  constructor
  · intro w hw hc
    letI := critical_finite d.succ w hc
    obtain ⟨k,hk⟩ := primary_uniform_exponent (A := CriticalGroup w)
    obtain ⟨q,hqc,hq0,hqg,⟨e⟩⟩ := forward_precision d (k+1) w hw
    letI := critical_finite d q hqc
    refine ⟨q,hqg,hqc,hq0,⟨primary_forward k (killed_mono k (k+1) (by omega) hk)
      (precision_group_equiv (k+1) e)⟩⟩
  · intro q hq hc
    letI := critical_finite d q hc
    obtain ⟨k,hk⟩ := primary_uniform_exponent (A := CriticalGroup q)
    obtain ⟨w,hwc,hwp,hw0,hwg,⟨e⟩⟩ := reverse_precision d k q hq
    letI := critical_finite d.succ w hwc
    exact ⟨w,hwg,hwc,hwp,hw0,⟨primary_reverse k hk (precision_group_equiv (k+1) e)⟩⟩

end TruthMines.Results.GenericCayleyOrderTwo
