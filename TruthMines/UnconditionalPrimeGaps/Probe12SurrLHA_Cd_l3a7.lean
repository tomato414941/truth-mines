import TruthMines.UnconditionalPrimeGaps.BitK2SurrogateFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def cd_LHA_l3a_c7_fst_M : List (List Int) := []
def cd_LHA_l3a_c7_fst : List (List Int) × Nat := ([], 0)

def cd_LHA_l3a_c7_snd_M : List (List Int) := []
def cd_LHA_l3a_c7_snd : List (List Int) × Nat := ([], 0)

def cd_LHA_l3a_c7 : (List (List Int) × Nat) × (List (List Int) × Nat) := (cd_LHA_l3a_c7_fst, cd_LHA_l3a_c7_snd)
theorem cert_cd_LHA_l3a_c7 :
    bTube2DPairEq (fBuildCdChunk false false 28 4 raw_sep_bH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs)
      cd_LHA_l3a_c7 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
