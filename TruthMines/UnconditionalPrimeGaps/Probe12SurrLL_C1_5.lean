import TruthMines.UnconditionalPrimeGaps.BitK2SurrogateFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def st_LL_csc5 : List Int × Nat := (
[
  Int.ofNat 5938658616002, Int.ofNat 1951242531002, Int.negSucc 13595297550743, Int.negSucc 5601669966191, Int.ofNat 19111076279590, Int.ofNat 4203212235184, Int.negSucc 23766430603175, Int.negSucc 1282235651527,
  Int.ofNat 27816211203406, Int.negSucc 4042812661165, Int.negSucc 31917933189653, Int.ofNat 14437195939096, Int.ofNat 28660616699686, Int.negSucc 23109589931305, Int.negSucc 21492424146863, Int.ofNat 28054943837236,
  Int.ofNat 12789863563420, Int.negSucc 30448563369249, Int.negSucc 2533924626059, Int.ofNat 28633286066332, Int.negSucc 7039680094413, Int.negSucc 22622614020107, Int.ofNat 13723655074550, Int.ofNat 14977603984606,
  Int.negSucc 17169776145475, Int.negSucc 5828795234391, Int.ofNat 16626989028434, Int.negSucc 1548785121105, Int.negSucc 13191082978291, Int.ofNat 6956082376022, Int.ofNat 8107622604070, Int.negSucc 9872201246433,
  Int.negSucc 1925363398281, Int.ofNat 8618399601458, Int.negSucc 2260803364125, Int.negSucc 6773534913087, Int.ofNat 5426145224024, Int.ofNat 2923351798046, Int.negSucc 6355844465799, Int.ofNat 1247965402698,
  Int.ofNat 4500375915830, Int.negSucc 2772958848605, Int.negSucc 2660246159261, Int.ofNat 4223894621432, Int.ofNat 155404041526, Int.negSucc 4210171825417, Int.ofNat 2555038673742, Int.ofNat 1595184016630,
  Int.negSucc 3054618136079, Int.ofNat 148383416440, Int.ofNat 2375653756794, Int.negSucc 849108284891, Int.negSucc 1982003301069, Int.ofNat 2504133946706, Int.ofNat 456956944900, Int.negSucc 2970155085761,
  Int.ofNat 1720203702628, Int.ofNat 955285092848, Int.negSucc 2168185356147, Int.ofNat 675222129864, Int.ofNat 1262943865112, Int.negSucc 621539684603, Int.negSucc 808321101099, Int.ofNat 778818856198,
  Int.ofNat 558381091272, Int.negSucc 1768321569193, Int.ofNat 529304859828, Int.ofNat 1908925453182, Int.negSucc 1906181497259, Int.negSucc 292642553965, Int.ofNat 2097962671770, Int.negSucc 1802680697913,
  Int.negSucc 677831277109, Int.ofNat 2499465530138, Int.negSucc 1164381612849, Int.negSucc 1339765942681, Int.ofNat 1845209549806, Int.negSucc 367592877619, Int.negSucc 1034019106215, Int.ofNat 1053510010708,
  Int.negSucc 101618741815, Int.negSucc 568872682527, Int.ofNat 437833931172, Int.negSucc 13339854217, Int.negSucc 163798195507, Int.ofNat 84547875490, Int.negSucc 18490502293, Int.ofNat 16315766084,
  Int.ofNat 11579659496, Int.negSucc 16182574625, Int.ofNat 1308835300, Int.negSucc 1344517165, Int.ofNat 599025018, Int.negSucc 126344111, Int.ofNat 13353412, Int.negSucc 10545515,
  Int.ofNat 6456364, Int.ofNat 3785664, Int.negSucc 4037737, Int.negSucc 1919131, Int.ofNat 3272108, Int.ofNat 174318, Int.negSucc 2255515, Int.ofNat 965886,
  Int.ofNat 896318, Int.negSucc 1081705, Int.ofNat 123242, Int.ofNat 528182, Int.negSucc 409285, Int.negSucc 1171, Int.ofNat 208618, Int.negSucc 149375,
  Int.ofNat 11006, Int.ofNat 60698, Int.negSucc 52245, Int.ofNat 15358, Int.ofNat 9400, Int.negSucc 14047, Int.ofNat 8220, Int.negSucc 1783,
  Int.negSucc 1419, Int.ofNat 1870, Int.negSucc 1195, Int.ofNat 478, Int.negSucc 73, Int.negSucc 69, Int.ofNat 80, Int.negSucc 53
],
  468719347374532
)
theorem cert_LL_csc5 :
    bTube1DEq (fStageC1Chunk true 20 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs)
      st_LL_csc5 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
