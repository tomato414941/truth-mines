import TruthMines.UnconditionalPrimeGaps.BitK2SurrogateFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def st_LHA_csc5 : List Int × Nat := (
[
  Int.negSucc 139581881169, Int.ofNat 74460534022, Int.ofNat 243936252398, Int.negSucc 178354395123, Int.negSucc 148850450231, Int.ofNat 241300760238, Int.ofNat 61219788436, Int.negSucc 268430888735,
  Int.ofNat 51216044900, Int.ofNat 274728846680, Int.negSucc 178242799827, Int.negSucc 204288373649, Int.ofNat 284514620866, Int.ofNat 82862917806, Int.negSucc 328514350309, Int.ofNat 55365256938,
  Int.ofNat 313699299480, Int.negSucc 199978813653, Int.negSucc 242030441841, Int.ofNat 307729600318, Int.ofNat 90435031116, Int.negSucc 350902655831, Int.ofNat 48871830036, Int.ofNat 296635087444,
  Int.negSucc 156698747037, Int.negSucc 274699589177, Int.ofNat 276109308836, Int.ofNat 154283687238, Int.negSucc 400291714805, Int.ofNat 99280410464, Int.ofNat 266412743004, Int.negSucc 192653566765,
  Int.negSucc 98925960899, Int.ofNat 108212876766, Int.ofNat 182387674208, Int.negSucc 223894327585, Int.negSucc 88403649417, Int.ofNat 358988843258, Int.negSucc 171639332093, Int.negSucc 175811132773,
  Int.ofNat 234779027092, Int.ofNat 10830870032, Int.negSucc 169744084553, Int.ofNat 34733550374, Int.ofNat 107754508324, Int.negSucc 55166677413, Int.negSucc 102657763337, Int.ofNat 80715632218,
  Int.ofNat 80469409032, Int.negSucc 133689339041, Int.negSucc 5685084853, Int.ofNat 143405663310, Int.negSucc 86762323185, Int.negSucc 83402945277, Int.ofNat 138657394194, Int.negSucc 36020118583,
  Int.negSucc 63200667151, Int.ofNat 55376705042, Int.ofNat 39171660952, Int.negSucc 35181743775, Int.negSucc 26359225337, Int.ofNat 57550019416, Int.negSucc 30014628067, Int.negSucc 46014921851,
  Int.ofNat 9265453350, Int.ofNat 47070791806, Int.negSucc 51362620517, Int.ofNat 4820705178, Int.ofNat 58038142788, Int.negSucc 30358603807, Int.negSucc 18984978323, Int.ofNat 24366763912,
  Int.ofNat 44285915718, Int.negSucc 89613363253, Int.ofNat 20571811986, Int.ofNat 47278300548, Int.negSucc 57617752673, Int.ofNat 33916489506, Int.negSucc 1629452527, Int.negSucc 11935043279,
  Int.ofNat 10201582100, Int.negSucc 5513696813, Int.ofNat 2254223800, Int.negSucc 675705731, Int.ofNat 193979024, Int.negSucc 72000039, Int.ofNat 28249446, Int.ofNat 5946252,
  Int.negSucc 14787047, Int.ofNat 727238, Int.ofNat 8765398, Int.negSucc 101913, Int.negSucc 12967483, Int.ofNat 11411692, Int.ofNat 4430762, Int.negSucc 16403339,
  Int.ofNat 11586064, Int.ofNat 3173000, Int.negSucc 11709437, Int.ofNat 7636492, Int.ofNat 1497274, Int.negSucc 5762127, Int.ofNat 3186524, Int.ofNat 1280302,
  Int.negSucc 2951503, Int.ofNat 1438870, Int.ofNat 829584, Int.negSucc 1830185, Int.ofNat 1346202, Int.negSucc 289587, Int.negSucc 478677, Int.ofNat 686760,
  Int.negSucc 511709, Int.ofNat 233802, Int.negSucc 26469, Int.negSucc 69761, Int.ofNat 86322, Int.negSucc 67231, Int.ofNat 41828, Int.negSucc 22321,
  Int.ofNat 10550, Int.negSucc 4501, Int.ofNat 1752, Int.negSucc 627, Int.ofNat 208, Int.negSucc 65, Int.ofNat 18, Int.negSucc 5
],
  753465571572400
)
theorem cert_LHA_csc5 :
    bTube1DEq (fStageC1Chunk false 20 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs)
      st_LHA_csc5 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
