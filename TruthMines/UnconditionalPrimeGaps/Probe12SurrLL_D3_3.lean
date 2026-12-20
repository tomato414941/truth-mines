import TruthMines.UnconditionalPrimeGaps.BitK2SurrogateFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def st_LL_da2c3_fst_M : List (List Int) := []
def st_LL_da2c3_fst : List (List Int) × Nat := ([], 0)

def st_LL_da2c3_snd_M : List (List Int) := []
def st_LL_da2c3_snd : List (List Int) × Nat := ([], 0)

def st_LL_da2c3 : (List (List Int) × Nat) × (List (List Int) × Nat) := (st_LL_da2c3_fst, st_LL_da2c3_snd)
theorem cert_LL_da2c3 :
    bTube2DPairEq (fStageDa2Chunk true true 24 8 raw_bandL49_LLL_c raw_sep_bpL_L_a_a_uvs raw_bandL49_LLL_c)
      st_LL_da2c3 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
