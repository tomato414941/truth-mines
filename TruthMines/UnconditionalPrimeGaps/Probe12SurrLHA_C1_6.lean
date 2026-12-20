import TruthMines.UnconditionalPrimeGaps.BitK2SurrogateFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def st_LHA_csc6 : List Int × Nat := ([], 0)
theorem cert_LHA_csc6 :
    bTube1DEq (fStageC1Chunk false 24 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs)
      st_LHA_csc6 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
