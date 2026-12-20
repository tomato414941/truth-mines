import TruthMines.UnconditionalPrimeGaps.BitK2SurrogateFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def st_LL_csc6 : List Int × Nat := (
[
  Int.ofNat 434282809146, Int.negSucc 726556498261, Int.negSucc 299280255969, Int.ofNat 1391543963530, Int.ofNat 49175618010, Int.negSucc 2080771063727, Int.ofNat 324115477368, Int.ofNat 2928156580612,
  Int.negSucc 1331987497273, Int.negSucc 2847271916413, Int.ofNat 1911172132980, Int.ofNat 2782099622866, Int.negSucc 2479611800915, Int.negSucc 2461047832387, Int.ofNat 3127574916130, Int.ofNat 1679927031466,
  Int.negSucc 3301112976889, Int.negSucc 806872334135, Int.ofNat 3198691252944, Int.negSucc 8107266041, Int.negSucc 2836229166203, Int.ofNat 768646209376, Int.ofNat 2213522366062, Int.negSucc 1270024028459,
  Int.negSucc 1497702475469, Int.ofNat 1539028524498, Int.ofNat 703172418732, Int.negSucc 1490716276315, Int.negSucc 85938943063, Int.ofNat 1268110422850, Int.negSucc 445864140945, Int.negSucc 864852779021,
  Int.ofNat 703000114576, Int.ofNat 410941219300, Int.negSucc 747983823431, Int.negSucc 51683572465, Int.ofNat 687630136344, Int.negSucc 313747326257, Int.negSucc 380390092197, Int.ofNat 396204807330,
  Int.ofNat 193816673386, Int.negSucc 457377928375, Int.ofNat 93337810764, Int.ofNat 354264204740, Int.negSucc 255305814869, Int.negSucc 144198721307, Int.ofNat 251506543380, Int.ofNat 42478548488,
  Int.negSucc 318307324341, Int.ofNat 159292202790, Int.ofNat 135163805690, Int.negSucc 212119935423, Int.negSucc 3007486945, Int.ofNat 172470165488, Int.negSucc 20174540755, Int.negSucc 160830176439,
  Int.ofNat 171836476430, Int.ofNat 46862564036, Int.negSucc 203746464815, Int.ofNat 68715572832, Int.ofNat 84709398192, Int.negSucc 124507676605, Int.negSucc 14740427289, Int.ofNat 139711150578,
  Int.negSucc 17530653255, Int.negSucc 105249793881, Int.ofNat 98419734100, Int.ofNat 35279619758, Int.negSucc 172212630325, Int.ofNat 66712574542, Int.ofNat 102447272294, Int.negSucc 97131269281,
  Int.negSucc 22080965283, Int.ofNat 65884142016, Int.ofNat 90557723146, Int.negSucc 158778646639, Int.negSucc 61373114227, Int.ofNat 237193528188, Int.negSucc 157388635911, Int.negSucc 77800608885,
  Int.ofNat 234206779350, Int.negSucc 70827118845, Int.negSucc 128153612331, Int.negSucc 3459751369, Int.ofNat 61001391884, Int.ofNat 95460189570, Int.negSucc 28529820165, Int.negSucc 63417495185,
  Int.negSucc 6433658459, Int.ofNat 6853203924, Int.ofNat 10948255978, Int.ofNat 3499874138, Int.negSucc 2433997047, Int.ofNat 652076492, Int.negSucc 116446403, Int.ofNat 13757186,
  Int.ofNat 961348, Int.negSucc 504741, Int.negSucc 1497483, Int.ofNat 1586774, Int.negSucc 183337, Int.negSucc 900965, Int.ofNat 814500, Int.negSucc 93173,
  Int.negSucc 404305, Int.ofNat 381412, Int.negSucc 90231, Int.negSucc 131247, Int.ofNat 159608, Int.negSucc 69249, Int.negSucc 21133, Int.ofNat 53140,
  Int.negSucc 36571, Int.ofNat 7134, Int.ofNat 10452, Int.negSucc 12305, Int.ofNat 6296, Int.negSucc 501, Int.negSucc 1905, Int.ofNat 1666,
  Int.negSucc 613, Int.negSucc 109, Int.ofNat 284, Int.negSucc 157, Int.negSucc 13, Int.ofNat 108, Int.negSucc 123, Int.ofNat 96
],
  1059170525103766
)
theorem cert_LL_csc6 :
    bTube1DEq (fStageC1Chunk true 24 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs)
      st_LL_csc6 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
