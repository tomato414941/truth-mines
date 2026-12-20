import TruthMines.UnconditionalPrimeGaps.BitK2SurrogateFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def st_LL_csc4 : List Int × Nat := (
[
  Int.ofNat 59691328723076, Int.ofNat 100545591071758, Int.negSucc 208644244032273, Int.negSucc 220234695894553, Int.ofNat 393324700219706, Int.ofNat 192958349204802, Int.negSucc 539964473206265, Int.negSucc 101867779031865,
  Int.ofNat 670632500971152, Int.negSucc 82983973881859, Int.negSucc 725107306910667, Int.ofNat 351521161592438, Int.ofNat 599178481194640, Int.negSucc 540001644298325, Int.negSucc 382852904428133, Int.ofNat 617598093561464,
  Int.ofNat 150010969987938, Int.negSucc 602020717570059, Int.ofNat 71032225435626, Int.ofNat 497426334143912, Int.negSucc 239230133788325, Int.negSucc 324260152831827, Int.ofNat 311176403270162, Int.ofNat 151081641281404,
  Int.negSucc 312118848311521, Int.ofNat 3029972471738, Int.ofNat 250302325017852, Int.negSucc 113928099144191, Int.negSucc 142353136140635, Int.ofNat 146089354265818, Int.ofNat 54234899365404, Int.negSucc 149588651560219,
  Int.ofNat 31860339705040, Int.ofNat 107089440951688, Int.negSucc 86007522092113, Int.negSucc 34177079327461, Int.ofNat 79167079386920, Int.negSucc 5293912236467, Int.negSucc 66459344475077, Int.ofNat 38337907205786,
  Int.ofNat 43031946781212, Int.negSucc 67844955990029, Int.ofNat 11197628140004, Int.ofNat 46782427269320, Int.negSucc 39825816992013, Int.negSucc 8108978394099, Int.ofNat 27147694978532, Int.ofNat 765257266440,
  Int.negSucc 25727598639289, Int.ofNat 8104130042978, Int.ofNat 30526816080886, Int.negSucc 35768054809821, Int.negSucc 4293656794719, Int.ofNat 42169815094548, Int.negSucc 33845827807493, Int.negSucc 11541428527309,
  Int.ofNat 41375093142200, Int.negSucc 23594161216585, Int.negSucc 16190394140961, Int.ofNat 33414817386838, Int.negSucc 12572381505017, Int.negSucc 18810494802159, Int.ofNat 23797512608444, Int.negSucc 2498593563791,
  Int.negSucc 17174566189405, Int.ofNat 15416846205576, Int.ofNat 3369058953272, Int.negSucc 15279960337523, Int.ofNat 7280808463054, Int.ofNat 6563536335792, Int.negSucc 10169450889473, Int.ofNat 2879684419802,
  Int.ofNat 6664324654052, Int.negSucc 7656112050761, Int.negSucc 1107205531091, Int.ofNat 7090002334730, Int.negSucc 2752804590295, Int.negSucc 3703775688803, Int.ofNat 3598871602598, Int.ofNat 468147846392,
  Int.negSucc 2296342569429, Int.ofNat 994283974524, Int.ofNat 608573811846, Int.negSucc 824172065311, Int.ofNat 204598829938, Int.ofNat 203267606028, Int.negSucc 174247920153, Int.ofNat 45810000834,
  Int.ofNat 5636122968, Int.negSucc 19578686501, Int.ofNat 14262340380, Int.negSucc 2848069881, Int.ofNat 192897568, Int.ofNat 1454526, Int.ofNat 5313570, Int.ofNat 15504168,
  Int.negSucc 11255571, Int.negSucc 6271049, Int.ofNat 7208518, Int.ofNat 2393214, Int.negSucc 4664759, Int.negSucc 278429, Int.ofNat 2785666, Int.negSucc 717003,
  Int.negSucc 1347715, Int.ofNat 943102, Int.ofNat 347368, Int.negSucc 689863, Int.ofNat 166516, Int.ofNat 277682, Int.negSucc 251805, Int.ofNat 15270,
  Int.ofNat 116228, Int.negSucc 88211, Int.ofNat 8770, Int.ofNat 34114, Int.negSucc 30687, Int.ofNat 10130, Int.ofNat 4320, Int.negSucc 7733,
  Int.ofNat 5082, Int.negSucc 1681, Int.negSucc 253, Int.ofNat 778, Int.negSucc 627, Int.ofNat 340, Int.negSucc 139, Int.ofNat 40
],
  641837031431954
)
theorem cert_LL_csc4 :
    bTube1DEq (fStageC1Chunk true 16 4 raw_sep_bpL_cL_2a_uvs raw_sep_bpL_cL_2a_uvs)
      st_LL_csc4 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
