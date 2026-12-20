import TruthMines.UnconditionalPrimeGaps.BitK2ConvFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def st_LHA_bxc7_M : List (List Int) := []
def st_LHA_bxc7 : List (List Int) × Nat := ([], 0)
theorem cert_LHA_bxc7 :
    bTube2DEq (fStageBCxChunk false 28 4 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs)
      st_LHA_bxc7 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
