import TruthMines.UnconditionalPrimeGaps.BitK2SurrogateFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def st_LHA_csc4 : List Int × Nat := (
[
  Int.negSucc 759664405277, Int.ofNat 371307031732, Int.ofNat 1279481590988, Int.negSucc 947617658067, Int.negSucc 866330931809, Int.ofNat 1248222482194, Int.ofNat 411325265446, Int.negSucc 1599899088447,
  Int.ofNat 269643452140, Int.ofNat 1539582821570, Int.negSucc 1104922303521, Int.negSucc 1118142560569, Int.ofNat 1531132222546, Int.ofNat 438279848738, Int.negSucc 1933456381761, Int.ofNat 326285464610,
  Int.ofNat 1764518595042, Int.negSucc 1303961546461, Int.negSucc 1294795098443, Int.ofNat 1763547389144, Int.ofNat 376677486124, Int.negSucc 2010632866027, Int.ofNat 380775322052, Int.ofNat 1698657787762,
  Int.negSucc 1065957343533, Int.negSucc 1420120915217, Int.ofNat 1779067537814, Int.ofNat 621788559458, Int.negSucc 2134303846375, Int.ofNat 751018134666, Int.ofNat 1472620391792, Int.negSucc 1066905158013,
  Int.negSucc 650687890565, Int.ofNat 1053791205552, Int.ofNat 648629213272, Int.negSucc 1297792841003, Int.negSucc 162164390233, Int.ofNat 1657786026784, Int.negSucc 933072867847, Int.negSucc 1145198201223,
  Int.ofNat 1477175749066, Int.negSucc 179857302877, Int.negSucc 1062449283293, Int.ofNat 383814421864, Int.ofNat 593292825446, Int.negSucc 415631469139, Int.negSucc 455000687775, Int.ofNat 764921294732,
  Int.ofNat 207136788200, Int.negSucc 571084600489, Int.ofNat 99648553810, Int.ofNat 675894351688, Int.negSucc 508417583771, Int.negSucc 541941621227, Int.ofNat 782541889016, Int.negSucc 320744742659,
  Int.negSucc 500274720781, Int.ofNat 514653436458, Int.ofNat 92443580620, Int.negSucc 180865639637, Int.negSucc 25401713603, Int.ofNat 355459894686, Int.negSucc 133834992159, Int.negSucc 364506981659,
  Int.ofNat 364417735778, Int.negSucc 72064688683, Int.negSucc 154410109369, Int.ofNat 6636697926, Int.ofNat 120761867506, Int.ofNat 66130500576, Int.negSucc 434656040693, Int.ofNat 524634505668,
  Int.ofNat 97501900572, Int.negSucc 604801153897, Int.ofNat 433255628502, Int.negSucc 29421913483, Int.negSucc 232410035971, Int.ofNat 215613042248, Int.negSucc 68908282715, Int.negSucc 17607266317,
  Int.ofNat 33849504718, Int.negSucc 22442598121, Int.ofNat 9477827624, Int.negSucc 1302398863, Int.negSucc 892979269, Int.negSucc 243421705, Int.ofNat 1764818690, Int.negSucc 1627491471,
  Int.ofNat 33630506, Int.ofNat 1339472558, Int.negSucc 1287638989, Int.ofNat 104963824, Int.ofNat 955199500, Int.negSucc 959371189, Int.ofNat 97179514, Int.ofNat 664874288,
  Int.negSucc 643099055, Int.ofNat 49174390, Int.ofNat 418990210, Int.negSucc 378062981, Int.ofNat 29176514, Int.ofNat 221040548, Int.negSucc 200997533, Int.ofNat 33143904,
  Int.ofNat 91168388, Int.negSucc 98169939, Int.ofNat 35780912, Int.ofNat 21072912, Int.negSucc 38404021, Int.ofNat 25586316, Int.negSucc 5806835, Int.negSucc 6376583,
  Int.ofNat 8953246, Int.negSucc 6229783, Int.ofNat 2612130, Int.negSucc 210647, Int.negSucc 762871, Int.ofNat 857820, Int.negSucc 622799, Int.ofNat 363620,
  Int.negSucc 182669, Int.ofNat 81468, Int.negSucc 32835, Int.ofNat 12092, Int.negSucc 4103, Int.ofNat 1288, Int.negSucc 377, Int.ofNat 102
],
  685831535807716
)
theorem cert_LHA_csc4 :
    bTube1DEq (fStageC1Chunk false 16 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs)
      st_LHA_csc4 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
