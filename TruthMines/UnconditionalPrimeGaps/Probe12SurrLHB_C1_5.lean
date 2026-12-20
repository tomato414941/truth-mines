import TruthMines.UnconditionalPrimeGaps.BitK2SurrogateFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def st_LHB_csc5 : List Int × Nat := (
[
  Int.negSucc 11294347881375, Int.ofNat 8222283757028, Int.ofNat 16740441214960, Int.negSucc 20464960407863, Int.negSucc 2688456326689, Int.ofNat 24524321728196, Int.negSucc 17252938218371, Int.negSucc 12102571049439,
  Int.ofNat 29447555033810, Int.negSucc 14050368541739, Int.negSucc 16857559845845, Int.ofNat 28523750232486, Int.negSucc 8729618288151, Int.negSucc 19367082211287, Int.ofNat 25063015831676, Int.negSucc 4006474585311,
  Int.negSucc 19497438083359, Int.ofNat 21349155199330, Int.negSucc 2327184898871, Int.negSucc 16219526641043, Int.ofNat 16996999475466, Int.negSucc 2455108437407, Int.negSucc 11399028863541, Int.ofNat 12773653789778,
  Int.negSucc 3266744478625, Int.negSucc 6777139559901, Int.ofNat 9320578291710, Int.negSucc 4162701216151, Int.negSucc 2971764216789, Int.ofNat 6445105678664, Int.negSucc 4539821441073, Int.negSucc 246641149199,
  Int.ofNat 3984572779962, Int.negSucc 4240470470465, Int.ofNat 1445129760656, Int.ofNat 1909575094104, Int.negSucc 3423856023635, Int.ofNat 2302517303014, Int.ofNat 218410738352, Int.negSucc 2242106215313,
  Int.ofNat 2385140650034, Int.negSucc 877087994915, Int.negSucc 1078999311003, Int.ofNat 2020959430020, Int.negSucc 1474766701501, Int.negSucc 39849374395, Int.ofNat 1358958007082, Int.negSucc 1614851036797,
  Int.ofNat 781432285050, Int.ofNat 483470151484, Int.negSucc 1216474948823, Int.ofNat 1040641585676, Int.negSucc 96751365611, Int.negSucc 816886731291, Int.ofNat 1142484385588, Int.negSucc 645089824245,
  Int.negSucc 242084404741, Int.ofNat 912100370450, Int.negSucc 962225032751, Int.ofNat 383783984168, Int.ofNat 304138837970, Int.negSucc 703236727493, Int.ofNat 482393009806, Int.ofNat 69383893134,
  Int.negSucc 599917427877, Int.ofNat 690026345166, Int.negSucc 285046852401, Int.negSucc 304583470339, Int.ofNat 756694622818, Int.negSucc 706869605455, Int.ofNat 320996314684, Int.ofNat 212002146746,
  Int.negSucc 480857880365, Int.ofNat 376588916496, Int.negSucc 43823923335, Int.negSucc 295763009259, Int.ofNat 296549575660, Int.negSucc 49328575391, Int.negSucc 355027659293, Int.ofNat 562699679826,
  Int.negSucc 426313509427, Int.ofNat 38663218020, Int.ofNat 440378095692, Int.negSucc 620999243871, Int.ofNat 510000276478, Int.negSucc 210168958949, Int.negSucc 313133355339, Int.ofNat 642988390454,
  Int.negSucc 287744053301, Int.negSucc 162801131823, Int.ofNat 163391989646, Int.negSucc 45689937265, Int.ofNat 7244214514, Int.negSucc 711154711, Int.ofNat 28948232, Int.ofNat 4465026,
  Int.negSucc 1263785, Int.negSucc 245647, Int.ofNat 555128, Int.negSucc 29831, Int.negSucc 633241, Int.ofNat 705328, Int.negSucc 196019, Int.negSucc 314481,
  Int.ofNat 420224, Int.negSucc 211351, Int.negSucc 13067, Int.ofNat 97492, Int.negSucc 78497, Int.ofNat 41312, Int.negSucc 21117, Int.ofNat 10386,
  Int.ofNat 908, Int.negSucc 10843, Int.ofNat 14130, Int.negSucc 10561, Int.ofNat 4338, Int.ofNat 478, Int.negSucc 2475, Int.ofNat 2362,
  Int.negSucc 1439, Int.ofNat 580, Int.negSucc 83, Int.negSucc 105, Int.ofNat 124, Int.negSucc 89, Int.ofNat 50, Int.negSucc 25
],
  186635373320187282
)
theorem cert_LHB_csc5 :
    bTube1DEq (fStageC1Chunk false 20 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs)
      st_LHB_csc5 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
