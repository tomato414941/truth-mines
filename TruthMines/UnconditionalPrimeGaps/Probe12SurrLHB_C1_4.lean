import TruthMines.UnconditionalPrimeGaps.BitK2SurrogateFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def st_LHB_csc4 : List Int × Nat := (
[
  Int.negSucc 121116498668707, Int.ofNat 53651680439080, Int.ofNat 246397649743092, Int.negSucc 217236500492419, Int.negSucc 154902909391567, Int.ofNat 405407548801262, Int.negSucc 175083204830131, Int.negSucc 310492351413407,
  Int.ofNat 486146696187466, Int.negSucc 125300422941529, Int.negSucc 379315891775647, Int.ofNat 469807428453510, Int.negSucc 59281348627585, Int.negSucc 391959475883465, Int.ofNat 411649782091910, Int.negSucc 18021277820493,
  Int.negSucc 352478132027103, Int.ofNat 343195595207052, Int.negSucc 19667207934391, Int.negSucc 266719500492359, Int.ofNat 266360167392544, Int.negSucc 39809275866731, Int.negSucc 169401106664899, Int.ofNat 192881147482628,
  Int.negSucc 59016387122839, Int.negSucc 87067707811471, Int.ofNat 132109979860532, Int.negSucc 70436438058975, Int.negSucc 25984488166759, Int.ofNat 81280747872270, Int.negSucc 68089302540913, Int.ofNat 11366062684928,
  Int.ofNat 41148146873072, Int.negSucc 55457800037803, Int.ofNat 29829232900912, Int.ofNat 10850841836222, Int.negSucc 36919111372987, Int.ofNat 34037678343380, Int.negSucc 9370790926819, Int.negSucc 17085861608651,
  Int.ofNat 27879349418006, Int.negSucc 18520790234881, Int.negSucc 1546407636747, Int.ofNat 17707327611202, Int.negSucc 19934432372809, Int.ofNat 8926458110028, Int.ofNat 6414868854688, Int.negSucc 15517126934541,
  Int.ofNat 13399385164752, Int.negSucc 2865538297131, Int.negSucc 8287128914877, Int.ofNat 12793660287624, Int.negSucc 8708682676847, Int.negSucc 389563534669, Int.ofNat 7907223704606, Int.negSucc 9332573655543,
  Int.ofNat 4353705405858, Int.ofNat 2949501303670, Int.negSucc 7563823249311, Int.ofNat 6660377760700, Int.negSucc 1197282710091, Int.negSucc 4853691923877, Int.ofNat 7720609325006, Int.negSucc 5665879739107,
  Int.ofNat 513577945796, Int.ofNat 4436072716354, Int.negSucc 6137662931559, Int.ofNat 3970790864330, Int.ofNat 137701899182, Int.negSucc 3454737468815, Int.ofNat 3771451959248, Int.negSucc 1440735647147,
  Int.negSucc 1790408286557, Int.ofNat 3451838125474, Int.negSucc 2413608024133, Int.negSucc 466931032557, Int.ofNat 3333810189186, Int.negSucc 3974530517797, Int.ofNat 2097214510958, Int.ofNat 1286905189528,
  Int.negSucc 3992469071901, Int.ofNat 4247404246704, Int.negSucc 1984954798611, Int.negSucc 1370806038619, Int.ofNat 3798722767892, Int.negSucc 5956164916929, Int.ofNat 2985166236470, Int.ofNat 6026645085852,
  Int.negSucc 6383495647361, Int.negSucc 971661306041, Int.ofNat 2535688355568, Int.negSucc 602506802579, Int.ofNat 51181631914, Int.ofNat 5547437932, Int.negSucc 2572884115, Int.ofNat 482269650,
  Int.negSucc 88179463, Int.ofNat 44649520, Int.negSucc 17285679, Int.negSucc 17289495, Int.ofNat 29772066, Int.negSucc 14794627, Int.negSucc 6595767, Int.ofNat 15274254,
  Int.negSucc 9960405, Int.ofNat 477844, Int.ofNat 4994012, Int.negSucc 4961431, Int.ofNat 2153102, Int.ofNat 446162, Int.negSucc 1519225, Int.ofNat 1277996,
  Int.negSucc 530949, Int.negSucc 74539, Int.ofNat 314186, Int.negSucc 275559, Int.ofNat 137158, Int.negSucc 22573, Int.negSucc 30713, Int.ofNat 37648,
  Int.negSucc 25179, Int.ofNat 11390, Int.negSucc 2809, Int.negSucc 769, Int.ofNat 1502, Int.negSucc 1175, Int.ofNat 688, Int.negSucc 339
],
  1207609300784148318
)
theorem cert_LHB_csc4 :
    bTube1DEq (fStageC1Chunk false 16 4 raw_sep_bpH_cH_2a_uvs raw_sep_bpL_cH_2a_uvs)
      st_LHB_csc4 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
