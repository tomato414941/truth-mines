import TruthMines.UnconditionalPrimeGaps.BitK2SurrogateFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def st_LHB_csc6 : List Int × Nat := (
[
  Int.negSucc 733585482617, Int.ofNat 6622089891576, Int.negSucc 10552471218599, Int.negSucc 1788531909685, Int.ofNat 20652792986198, Int.negSucc 19512682202213, Int.negSucc 7221839487445, Int.ofNat 30294540125224,
  Int.negSucc 19361606707991, Int.negSucc 16648234822157, Int.ofNat 36917858189124, Int.negSucc 16899626495891, Int.negSucc 21801033790925, Int.ofNat 36802961253062, Int.negSucc 13363608870173, Int.negSucc 21194886194857,
  Int.ofNat 30859326924954, Int.negSucc 9476239492831, Int.negSucc 17326270199527, Int.ofNat 23279674953250, Int.negSucc 7020174591285, Int.negSucc 11952134614521, Int.ofNat 16371977055686, Int.negSucc 6041909509055,
  Int.negSucc 6599086832427, Int.ofNat 10749785994276, Int.negSucc 5488903396527, Int.negSucc 2515329182539, Int.ofNat 6563123068730, Int.negSucc 4804489500313, Int.ofNat 87097785524, Int.ofNat 3490918684056,
  Int.negSucc 3733047389583, Int.ofNat 1312263986972, Int.ofNat 1450297327256, Int.negSucc 2600271711079, Int.ofNat 1736791542910, Int.ofNat 67012591898, Int.negSucc 1400921482587, Int.ofNat 1468982071642,
  Int.negSucc 536355562575, Int.negSucc 570036917473, Int.ofNat 1055853965548, Int.negSucc 749347677567, Int.ofNat 1096445712, Int.ofNat 595007133504, Int.negSucc 706014573569, Int.ofNat 365862487200,
  Int.ofNat 87270094104, Int.negSucc 334484742927, Int.ofNat 257303089888, Int.ofNat 16589170314, Int.negSucc 257249934857, Int.ofNat 313673673698, Int.negSucc 179464938517, Int.negSucc 11565099709,
  Int.ofNat 144330786038, Int.negSucc 147219995253, Int.ofNat 84930802588, Int.negSucc 9225131529, Int.negSucc 1275474095, Int.negSucc 17000972285, Int.ofNat 49949556620, Int.negSucc 46683468677,
  Int.ofNat 26592706060, Int.negSucc 19427263725, Int.ofNat 30536188924, Int.negSucc 73373000977, Int.ofNat 66219538822, Int.negSucc 34660413531, Int.negSucc 64158312633, Int.ofNat 124426313618,
  Int.negSucc 133293897707, Int.ofNat 60937089668, Int.ofNat 53178053322, Int.negSucc 97734232171, Int.ofNat 87256797068, Int.ofNat 36708108960, Int.negSucc 114057556741, Int.ofNat 129474165858,
  Int.negSucc 20828134925, Int.negSucc 144451178279, Int.ofNat 224796377342, Int.negSucc 162671412195, Int.negSucc 1724367507, Int.ofNat 108791658104, Int.negSucc 218892729913, Int.ofNat 181333309816,
  Int.negSucc 14456367449, Int.negSucc 105914166347, Int.ofNat 92224412160, Int.negSucc 14055332821, Int.negSucc 745092797, Int.ofNat 700976178, Int.negSucc 162102897, Int.ofNat 24760186,
  Int.negSucc 3114053, Int.ofNat 456820, Int.ofNat 36726, Int.negSucc 149101, Int.ofNat 35580, Int.ofNat 68066, Int.negSucc 42067, Int.negSucc 24123,
  Int.ofNat 27060, Int.ofNat 16930, Int.negSucc 37935, Int.ofNat 15820, Int.ofNat 15482, Int.negSucc 24705, Int.ofNat 12866, Int.ofNat 1844,
  Int.negSucc 7677, Int.ofNat 5472, Int.negSucc 1269, Int.negSucc 1033, Int.ofNat 1154, Int.negSucc 411, Int.negSucc 167, Int.ofNat 314,
  Int.negSucc 207, Int.ofNat 58, Int.ofNat 30, Int.negSucc 57, Int.ofNat 48, Int.negSucc 31, Int.ofNat 16, Int.negSucc 7
],
  314155477018761808
)
theorem cert_LHB_csc6 :
    bTube1DEq (fStageC1Chunk false 24 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs)
      st_LHB_csc6 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
