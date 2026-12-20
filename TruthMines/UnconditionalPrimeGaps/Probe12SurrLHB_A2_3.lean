import TruthMines.UnconditionalPrimeGaps.BitK2SurrogateFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def st_LHB_xyE3_M : List (List Int) := []
def st_LHB_xyE3 : List (List Int) × Nat := ([], 0)
theorem cert_LHB_xyE3 :
    bTube2DEq (fStageAXyEChunk false 24 8 raw_BH49_LHH_c (Nat.mul 3 raw_bandH49_LHH_c.length) raw_sep_bpL_H_a_a_uvs)
      st_LHB_xyE3 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
