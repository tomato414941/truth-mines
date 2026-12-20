import TruthMines.UnconditionalPrimeGaps.BitK2SurrogateFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def st_LL_xyE3_M : List (List Int) := []
def st_LL_xyE3 : List (List Int) × Nat := ([], 0)
theorem cert_LL_xyE3 :
    bTube2DEq (fStageAXyEChunk true 24 8 raw_BL49_LLL_c (Nat.mul 3 raw_bandL49_LLL_c.length) raw_sep_bpL_L_a_a_uvs)
      st_LL_xyE3 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
