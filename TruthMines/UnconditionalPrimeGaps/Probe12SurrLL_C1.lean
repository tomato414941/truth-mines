import TruthMines.UnconditionalPrimeGaps.Probe12SurrLL_C1_0
import TruthMines.UnconditionalPrimeGaps.Probe12SurrLL_C1_1
import TruthMines.UnconditionalPrimeGaps.Probe12SurrLL_C1_2
import TruthMines.UnconditionalPrimeGaps.Probe12SurrLL_C1_3
import TruthMines.UnconditionalPrimeGaps.Probe12SurrLL_C1_4
import TruthMines.UnconditionalPrimeGaps.Probe12SurrLL_C1_5
import TruthMines.UnconditionalPrimeGaps.Probe12SurrLL_C1_6
import TruthMines.UnconditionalPrimeGaps.Probe12SurrLL_C1_7

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def st_LL_csAll : List Int × Nat := (
[
  Int.ofNat 179336598323355267596492, Int.negSucc 354546325059152505165979, Int.ofNat 302390317826320202844028, Int.negSucc 126927337417167508101837, Int.negSucc 180204794966028778510761, Int.ofNat 488374311088021029144032, Int.negSucc 585234673778743589009153, Int.ofNat 356785220822162365020954,
  Int.ofNat 70380418296726150004830, Int.negSucc 395973959705041654481913, Int.ofNat 394292459882379703920074, Int.negSucc 109983222734606449091617, Int.negSucc 195108766656521366989013, Int.ofNat 285456743375727161330116, Int.negSucc 140921204773729466599323, Int.negSucc 72600711735266031347367,
  Int.ofNat 182018704441394439989004, Int.negSucc 144029133084363745095631, Int.ofNat 35658789090588351722958, Int.ofNat 46688614369952448905968, Int.negSucc 64672869294573722191481, Int.ofNat 39479009020647907405776, Int.negSucc 8807100129260602676257, Int.negSucc 6993568363474739445053,
  Int.ofNat 8683055088660603630230, Int.negSucc 5015220496980265770381, Int.ofNat 1943117280943374474008, Int.negSucc 651640000933209096693, Int.ofNat 264110223089557557244, Int.negSucc 83437134854370589847, Int.negSucc 22802973657562662505, Int.ofNat 33104764563000046544,
  Int.ofNat 2346376355598047320, Int.negSucc 17928817232940054487, Int.ofNat 5591417256901756062, Int.ofNat 7029985745036557860, Int.negSucc 5630114616094601959, Int.negSucc 1431606365564234023, Int.ofNat 3526507471721139496, Int.negSucc 663505759512832633,
  Int.negSucc 1613033879810120945, Int.ofNat 1014967824114896400, Int.ofNat 458941296298020288, Int.negSucc 742780552662495705, Int.ofNat 53488909943257404, Int.ofNat 389073025764295616, Int.negSucc 189949036918172495, Int.negSucc 139456972439932727,
  Int.ofNat 163805365370526108, Int.ofNat 11486918971943668, Int.negSucc 97357165578266563, Int.ofNat 32780230299264050, Int.ofNat 42077606176635790, Int.negSucc 35115082293591159, Int.negSucc 9958755444474951, Int.ofNat 23717704845159380,
  Int.negSucc 3301389386436259, Int.negSucc 12174977947321773, Int.ofNat 5944547301788080, Int.ofNat 4669687215768356, Int.negSucc 4658062311532495, Int.negSucc 1131733820885539, Int.ofNat 2936313557875232, Int.ofNat 90835706681478,
  Int.negSucc 1802089666145015, Int.negSucc 765750467793, Int.ofNat 1217242440322154, Int.negSucc 79893674352027, Int.negSucc 929650074785887, Int.ofNat 378417829987208, Int.ofNat 711259023895426, Int.negSucc 741980211878323,
  Int.negSucc 423429860797715, Int.ofNat 982060106969482, Int.ofNat 62041288319278, Int.negSucc 1003896154465999, Int.ofNat 277499080496180, Int.ofNat 800527848508648, Int.negSucc 493427012065631, Int.negSucc 436963505022613,
  Int.ofNat 531711038038744, Int.ofNat 46974878042048, Int.negSucc 395667590388865, Int.ofNat 187030422026760, Int.ofNat 153608406491916, Int.negSucc 175530879353041, Int.ofNat 30561241864168, Int.ofNat 28782085134026,
  Int.negSucc 32174034286355, Int.ofNat 24761255885960, Int.negSucc 7291545840523, Int.ofNat 1174624361480, Int.negSucc 119503312753, Int.ofNat 6418057900, Int.ofNat 256409814, Int.negSucc 109220831,
  Int.ofNat 14338452, Int.ofNat 1183840, Int.ofNat 110486, Int.negSucc 1874749, Int.ofNat 103108, Int.ofNat 1363738, Int.negSucc 277163, Int.negSucc 935583,
  Int.ofNat 413362, Int.ofNat 573012, Int.negSucc 500465, Int.negSucc 220121, Int.ofNat 468252, Int.negSucc 89605, Int.negSucc 275783, Int.ofNat 234422,
  Int.ofNat 27644, Int.negSucc 175537, Int.ofNat 117678, Int.ofNat 15868, Int.negSucc 88329, Int.ofNat 72208, Int.negSucc 17517, Int.negSucc 23899,
  Int.ofNat 34672, Int.negSucc 24599, Int.ofNat 9456, Int.ofNat 1210, Int.negSucc 5611, Int.ofNat 5742, Int.negSucc 4197, Int.ofNat 2506
],
  108323103173839084
)
private theorem cert_LL_csAll_join :
    bTube1DEq (bsSum8IntTube1D st_LL_csc0 st_LL_csc1 st_LL_csc2 st_LL_csc3 st_LL_csc4 st_LL_csc5 st_LL_csc6 st_LL_csc7) st_LL_csAll = true := by decide +kernel

theorem cert_LL_csAll :
    bTube1DEq (fStageC1All true raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs) st_LL_csAll = true := by
  unfold fStageC1All
  with_reducible rw [eq_of_bTube1DEq cert_LL_csc0, eq_of_bTube1DEq cert_LL_csc1, eq_of_bTube1DEq cert_LL_csc2, eq_of_bTube1DEq cert_LL_csc3, eq_of_bTube1DEq cert_LL_csc4, eq_of_bTube1DEq cert_LL_csc5, eq_of_bTube1DEq cert_LL_csc6, eq_of_bTube1DEq cert_LL_csc7]
  exact cert_LL_csAll_join

end TruthMines.UnconditionalPrimeGaps
