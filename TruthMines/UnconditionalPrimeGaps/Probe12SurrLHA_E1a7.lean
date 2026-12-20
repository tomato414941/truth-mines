import TruthMines.UnconditionalPrimeGaps.BitK2ConvFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def st_LHA_e1l2c7_fst_M : List (List Int) := []
def st_LHA_e1l2c7_fst : List (List Int) × Nat := ([], 0)

def st_LHA_e1l2c7_snd : List Int × Nat := ([], 0)

def st_LHA_e1l2c7 : (List (List Int) × Nat) × (List Int × Nat) := (st_LHA_e1l2c7_fst, st_LHA_e1l2c7_snd)
theorem cert_LHA_e1l2c7 :
    bTube2D1DEq (fStageE1L2GChunk false 28 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs)
      st_LHA_e1l2c7 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
