import TruthMines.UnconditionalPrimeGaps.Probe12SurrHH_C1_5

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def st_HH_csc6 : List Int × Nat := (
[
  Int.negSucc 22341395709627, Int.ofNat 25649957147834, Int.ofNat 14338779150640, Int.negSucc 39641386567745, Int.ofNat 28754774611414, Int.ofNat 6662512940606, Int.negSucc 33385264004951, Int.ofNat 27671816359192,
  Int.ofNat 3664886832478, Int.negSucc 30780592441997, Int.ofNat 29143321410178, Int.negSucc 1441863173175, Int.negSucc 26225426460155, Int.ofNat 29350759641274, Int.negSucc 6802190719329, Int.negSucc 19677353359627,
  Int.ofNat 26662145310364, Int.negSucc 9815551125855, Int.negSucc 13843322978883, Int.ofNat 23065134951466, Int.negSucc 11314185271087, Int.negSucc 8928543861839, Int.ofNat 19284242672480, Int.negSucc 12006143309105,
  Int.negSucc 4477538977037, Int.ofNat 15001106502462, Int.negSucc 11469924061843, Int.negSucc 1100963634107, Int.ofNat 10841982102872, Int.negSucc 10053150170447, Int.ofNat 1112350281356, Int.ofNat 7207921987162,
  Int.negSucc 8138850410983, Int.ofNat 2225442523018, Int.ofNat 4436110922368, Int.negSucc 6284258349789, Int.ofNat 2741999646324, Int.ofNat 2244669449814, Int.negSucc 4374328157109, Int.ofNat 2513971921036,
  Int.ofNat 998610984966, Int.negSucc 3007756149563, Int.ofNat 2211601522324, Int.ofNat 177437869434, Int.negSucc 1947223667591, Int.ofNat 1849528806456, Int.negSucc 362076597229, Int.negSucc 1036035734893,
  Int.ofNat 1245067325958, Int.negSucc 308761008513, Int.negSucc 834774787331, Int.ofNat 1227708850898, Int.negSucc 666261190887, Int.negSucc 321197495349, Int.ofNat 901349256146, Int.negSucc 715613028497,
  Int.negSucc 23271878527, Int.ofNat 641288581560, Int.negSucc 667082492803, Int.ofNat 107919749264, Int.ofNat 574810713390, Int.negSucc 803340425717, Int.ofNat 452538772342, Int.ofNat 262291371986,
  Int.negSucc 718529134305, Int.ofNat 643107669912, Int.negSucc 39757825969, Int.negSucc 602616228721, Int.ofNat 810077721416, Int.negSucc 465870664385, Int.negSucc 249288032235, Int.ofNat 720423283000,
  Int.negSucc 725422428773, Int.ofNat 162306021438, Int.ofNat 477138037006, Int.negSucc 764300092353, Int.ofNat 510900489700, Int.ofNat 176015334784, Int.negSucc 679120943347, Int.ofNat 760577512274,
  Int.negSucc 232351310235, Int.negSucc 480121510259, Int.ofNat 806747416776, Int.negSucc 567412592059, Int.negSucc 28290650155, Int.ofNat 896571786040, Int.negSucc 987911007473, Int.negSucc 221095922749,
  Int.ofNat 697210209206, Int.negSucc 271250312125, Int.negSucc 22565171527, Int.ofNat 115153506160, Int.negSucc 55480981739, Int.ofNat 14335489182, Int.negSucc 2140168683, Int.ofNat 82348888,
  Int.ofNat 119640682, Int.negSucc 103722961, Int.ofNat 10921876, Int.ofNat 49347670, Int.negSucc 19719931, Int.negSucc 28000627, Int.ofNat 23574344, Int.ofNat 11150692,
  Int.negSucc 22470935, Int.ofNat 3607550, Int.ofNat 13765854, Int.negSucc 10775393, Int.negSucc 2249623, Int.ofNat 8436422, Int.negSucc 4515805, Int.negSucc 1723115,
  Int.ofNat 3736560, Int.negSucc 1655293, Int.negSucc 951173, Int.ofNat 1737376, Int.negSucc 883819, Int.negSucc 296093, Int.ofNat 889408, Int.negSucc 806563,
  Int.ofNat 404714, Int.negSucc 29939, Int.negSucc 171565, Int.ofNat 215428, Int.negSucc 175559, Int.ofNat 114624, Int.negSucc 64115, Int.ofNat 31710
],
  405764743424590258
)
theorem cert_HH_csc6 :
    bTube1DEq (fStageC1Chunk false 24 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpH_cH_2a_uvs)
      st_HH_csc6 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
