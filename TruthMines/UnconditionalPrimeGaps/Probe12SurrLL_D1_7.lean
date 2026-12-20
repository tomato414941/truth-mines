import TruthMines.UnconditionalPrimeGaps.BitK2SurrogateFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def st_LL_btenc7_M : List (List Int) := []
def st_LL_btenc7 : List (List Int) × Nat := ([], 0)
theorem cert_LL_btenc7 :
    bTube2DEq (fStageBTenChunk true true 28 4 raw_sep_bL_cL_2a_uvs raw_sep_bL_cL_2a_uvs)
      st_LL_btenc7 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
