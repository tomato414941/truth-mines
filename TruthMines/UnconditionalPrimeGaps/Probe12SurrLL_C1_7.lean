import TruthMines.UnconditionalPrimeGaps.BitK2SurrogateFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def st_LL_csc7 : List Int × Nat := (
[
  Int.ofNat 135411656596, Int.negSucc 68781287651, Int.negSucc 235329102237, Int.ofNat 136090452094, Int.ofNat 325554342060, Int.negSucc 385867935565, Int.negSucc 193239785867, Int.ofNat 513365471574,
  Int.negSucc 440402433, Int.negSucc 410509890439, Int.negSucc 81035183151, Int.ofNat 560097908946, Int.negSucc 38519585171, Int.negSucc 628833394213, Int.ofNat 238262282624, Int.ofNat 504137591688,
  Int.negSucc 306325101653, Int.negSucc 427367824055, Int.ofNat 361230401382, Int.ofNat 316057909960, Int.negSucc 423645388377, Int.negSucc 175495860063, Int.ofNat 402729869620, Int.ofNat 35866493936,
  Int.negSucc 365895230193, Int.ofNat 78838380472, Int.ofNat 273334118912, Int.negSucc 151151228019, Int.negSucc 183631844297, Int.ofNat 204919735480, Int.ofNat 73659233650, Int.negSucc 181778196419,
  Int.ofNat 9736752134, Int.ofNat 168142713006, Int.negSucc 75922696591, Int.negSucc 97393033083, Int.ofNat 109772328418, Int.ofNat 35180843136, Int.negSucc 105167736565, Int.ofNat 2229477614,
  Int.ofNat 96736557258, Int.negSucc 73901971441, Int.negSucc 36585131411, Int.ofNat 51501234924, Int.ofNat 25266569976, Int.negSucc 79611033157, Int.ofNat 35750151582, Int.ofNat 44332181962,
  Int.negSucc 41261084823, Int.negSucc 11165092677, Int.ofNat 39585224096, Int.ofNat 9329500108, Int.negSucc 58136603933, Int.ofNat 45134415260, Int.ofNat 243920340, Int.negSucc 21319035615,
  Int.negSucc 16472038973, Int.ofNat 33729780152, Int.negSucc 12406429787, Int.negSucc 27499280911, Int.ofNat 41755846722, Int.negSucc 3352072711, Int.negSucc 5775661717, Int.negSucc 6537515003,
  Int.ofNat 20448832248, Int.negSucc 23670705935, Int.negSucc 14104582049, Int.ofNat 19645994544, Int.ofNat 664597120, Int.negSucc 1911247363, Int.negSucc 519400303, Int.ofNat 15088924668,
  Int.negSucc 10433234407, Int.negSucc 585549839, Int.negSucc 2561809653, Int.negSucc 6206218689, Int.negSucc 12548992771, Int.ofNat 9229138052, Int.ofNat 21864958752, Int.ofNat 14609143172,
  Int.ofNat 18014004956, Int.negSucc 81841209691, Int.negSucc 34896860209, Int.ofNat 73977369940, Int.ofNat 36168563784, Int.negSucc 1085138331, Int.negSucc 31229242989, Int.negSucc 23108965949,
  Int.ofNat 6937878234, Int.ofNat 6795258748, Int.ofNat 3511737938, Int.ofNat 478388360, Int.negSucc 555020781, Int.ofNat 162275278, Int.negSucc 30127933, Int.ofNat 4213040,
  Int.negSucc 519551, Int.ofNat 88060, Int.ofNat 62008, Int.negSucc 179323, Int.ofNat 141674, Int.ofNat 33912, Int.negSucc 171091, Int.ofNat 147000,
  Int.negSucc 14267, Int.negSucc 90361, Int.ofNat 95558, Int.negSucc 34665, Int.negSucc 22227, Int.ofNat 38774, Int.negSucc 23967, Int.ofNat 3234,
  Int.ofNat 7730, Int.negSucc 8091, Int.ofNat 3902, Int.negSucc 263, Int.negSucc 1185, Int.ofNat 1054, Int.negSucc 429, Int.negSucc 41,
  Int.ofNat 206, Int.negSucc 175, Int.ofNat 78, Int.negSucc 1, Int.negSucc 35, Int.ofNat 42, Int.negSucc 33, Int.ofNat 20
],
  685021485084024
)
theorem cert_LL_csc7 :
    bTube1DEq (fStageC1Chunk true 28 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs)
      st_LL_csc7 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
