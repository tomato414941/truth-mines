import TruthMines.UnconditionalPrimeGaps.BitK2ConvFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def st_LHA_e1l3c7_M : List (List Int) := []
def st_LHA_e1l3c7 : List (List Int) × Nat := ([], 0)
theorem cert_LHA_e1l3c7 :
    bTube2DEq (fStageE1L3Chunk false 28 4 raw_sep_bpL_cH_2a_uvs raw_sep_bH_cH_2a_uvs)
      st_LHA_e1l3c7 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
