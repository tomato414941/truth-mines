import TruthMines.UnconditionalPrimeGaps.BitK2SurrogateFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def st_LHB_csc7 : List Int × Nat := (
[
  Int.negSucc 227504254615, Int.negSucc 69977649249, Int.ofNat 774326134198, Int.negSucc 362492068887, Int.negSucc 968869579299, Int.ofNat 1500145586430, Int.negSucc 265228326449, Int.negSucc 1545895303183,
  Int.ofNat 1796349883082, Int.negSucc 68620765953, Int.negSucc 1771013373255, Int.ofNat 1640412014460, Int.ofNat 287886484128, Int.negSucc 1882773197883, Int.ofNat 1433543383004, Int.ofNat 456132017146,
  Int.negSucc 1764895509855, Int.ofNat 1240219174490, Int.ofNat 368010133266, Int.negSucc 1407396351949, Int.ofNat 1012065011218, Int.ofNat 179984932076, Int.negSucc 984265554321, Int.ofNat 796222495694,
  Int.negSucc 12704429187, Int.negSucc 607947531667, Int.ofNat 616389904634, Int.negSucc 165098081733, Int.negSucc 307089105549, Int.ofNat 452224829546, Int.negSucc 244686180985, Int.negSucc 91423649251,
  Int.ofNat 299409579030, Int.negSucc 256232732483, Int.ofNat 49683293988, Int.ofNat 158704090276, Int.negSucc 213181980335, Int.ofNat 120099755738, Int.ofNat 49304727960, Int.negSucc 149312318755,
  Int.ofNat 144121882348, Int.negSucc 34107232835, Int.negSucc 70958024441, Int.ofNat 120086688638, Int.negSucc 71941688257, Int.negSucc 13151284091, Int.ofNat 83915726826, Int.negSucc 88208865839,
  Int.ofNat 34139428826, Int.ofNat 32518039170, Int.negSucc 73615244511, Int.ofNat 53225101292, Int.negSucc 9337298715, Int.negSucc 45669551087, Int.ofNat 50787877552, Int.negSucc 31650730039,
  Int.negSucc 20491802861, Int.ofNat 46140781860, Int.negSucc 49762792243, Int.ofNat 18410843772, Int.ofNat 16432329950, Int.negSucc 30794868873, Int.ofNat 25154687606, Int.ofNat 9887900492,
  Int.negSucc 26361237971, Int.ofNat 40753932270, Int.negSucc 14526190723, Int.negSucc 4028965805, Int.ofNat 28648982436, Int.negSucc 25242179383, Int.ofNat 8462970498, Int.ofNat 7235627536,
  Int.negSucc 23215315649, Int.ofNat 5519148900, Int.ofNat 1634818700, Int.negSucc 29187462697, Int.ofNat 23529832660, Int.negSucc 18842364421, Int.negSucc 61552363, Int.ofNat 16453245514,
  Int.negSucc 8622305373, Int.ofNat 10130266760, Int.ofNat 15536737192, Int.negSucc 13148206225, Int.ofNat 6997875750, Int.ofNat 9698167690, Int.negSucc 32289070907, Int.ofNat 16018086628,
  Int.ofNat 8877753470, Int.negSucc 7228870091, Int.ofNat 507739974, Int.negSucc 4307622963, Int.ofNat 1861993814, Int.negSucc 441667029, Int.ofNat 74088780, Int.negSucc 9639769,
  Int.ofNat 1020602, Int.negSucc 95297, Int.ofNat 6034, Int.ofNat 4560, Int.negSucc 1199, Int.negSucc 3723, Int.ofNat 3932, Int.negSucc 1311,
  Int.negSucc 465, Int.ofNat 872, Int.negSucc 997, Int.ofNat 1120, Int.negSucc 923, Int.ofNat 444, Int.negSucc 45, Int.negSucc 107,
  Int.ofNat 130, Int.negSucc 165, Int.ofNat 218, Int.negSucc 231, Int.ofNat 172, Int.negSucc 79, Int.negSucc 3, Int.ofNat 44,
  Int.negSucc 51, Int.ofNat 38, Int.negSucc 23, Int.ofNat 10, Int.negSucc 3, Int.ofNat 0, Int.ofNat 0, Int.negSucc 1
],
  30864349149824814
)
theorem cert_LHB_csc7 :
    bTube1DEq (fStageC1Chunk false 28 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs)
      st_LHB_csc7 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
