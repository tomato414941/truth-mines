import TruthMines.UnconditionalPrimeGaps.BitK2SurrogateFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

def st_LHA_csc3 : List Int × Nat := (
[
  Int.negSucc 19066792544069, Int.ofNat 10197906269730, Int.ofNat 31237535754182, Int.negSucc 24913016089793, Int.negSucc 18659371475511, Int.ofNat 30959134436994, Int.ofNat 7682225232718, Int.negSucc 37758168492513,
  Int.ofNat 9192392447090, Int.ofNat 37015902085508, Int.negSucc 29468381102309, Int.negSucc 23935934750541, Int.ofNat 42011808048420, Int.ofNat 5347667900186, Int.negSucc 47358109081039, Int.ofNat 17586106541484,
  Int.ofNat 41468811773210, Int.negSucc 39249735470553, Int.negSucc 23055194299669, Int.ofNat 52481971914698, Int.negSucc 3989040503973, Int.negSucc 47914441311519, Int.ofNat 25770126788894, Int.ofNat 34219395412446,
  Int.negSucc 35972437118153, Int.negSucc 23931860972985, Int.ofNat 52835777682302, Int.negSucc 1116718723267, Int.negSucc 59051419193677, Int.ofNat 43459897709584, Int.ofNat 22901869600244, Int.negSucc 48568613681175,
  Int.ofNat 10288068845494, Int.ofNat 22312937435924, Int.negSucc 3682187527251, Int.negSucc 25521443225161, Int.ofNat 7695082013732, Int.ofNat 34080270265490, Int.negSucc 35063842848245, Int.negSucc 12600166544269,
  Int.ofNat 45041586371902, Int.negSucc 18628678802559, Int.negSucc 27612436015467, Int.ofNat 34276013673658, Int.ofNat 1677160995392, Int.negSucc 26717050970011, Int.ofNat 12900050323898, Int.ofNat 11985324265256,
  Int.negSucc 13128385202699, Int.negSucc 5548367333595, Int.ofNat 10621445714786, Int.ofNat 3126534916126, Int.negSucc 12387188194273, Int.ofNat 1705722137080, Int.ofNat 14123681067728, Int.negSucc 8994440752129,
  Int.negSucc 9878021944303, Int.ofNat 16884563048864, Int.negSucc 1511818384545, Int.negSucc 18146151231629, Int.ofNat 14413001643126, Int.ofNat 6983811531918, Int.negSucc 19244577471061, Int.ofNat 9236719579616,
  Int.ofNat 12021451692546, Int.negSucc 17513029056657, Int.ofNat 1368101543708, Int.ofNat 13483356684806, Int.negSucc 11709419384451, Int.negSucc 2509803431895, Int.ofNat 13904145216916, Int.negSucc 7136620980197,
  Int.negSucc 8790088739149, Int.ofNat 9733902220732, Int.ofNat 1590863272242, Int.negSucc 5689515373137, Int.ofNat 1947233719924, Int.ofNat 872446225550, Int.negSucc 1198144939239, Int.ofNat 586970599926,
  Int.negSucc 41764148271, Int.negSucc 153896716337, Int.ofNat 128735875806, Int.negSucc 39006479293, Int.negSucc 6298837501, Int.ofNat 5997785472, Int.ofNat 6158617588, Int.negSucc 6607748183,
  Int.negSucc 399847587, Int.ofNat 3554489338, Int.negSucc 971031105, Int.negSucc 1923567173, Int.ofNat 1397239324, Int.ofNat 873213228, Int.negSucc 1539404539, Int.ofNat 156500836,
  Int.ofNat 1090486638, Int.negSucc 782013401, Int.negSucc 283956363, Int.ofNat 718860028, Int.negSucc 289751627, Int.negSucc 258370085, Int.ofNat 356808688, Int.negSucc 102856291,
  Int.negSucc 127704713, Int.ofNat 153423090, Int.negSucc 51655883, Int.negSucc 37440387, Int.ofNat 56547406, Int.negSucc 30097677, Int.ofNat 283662, Int.ofNat 12877044,
  Int.negSucc 11689235, Int.ofNat 5558506, Int.negSucc 742095, Int.negSucc 1270395, Int.ofNat 1420298, Int.negSucc 919193, Int.ofNat 436530, Int.negSucc 153939,
  Int.ofNat 33066, Int.ofNat 3602, Int.negSucc 8529, Int.ofNat 5670, Int.negSucc 2763, Int.ofNat 1126, Int.negSucc 403, Int.ofNat 128
],
  255913927884170
)
theorem cert_LHA_csc3 :
    bTube1DEq (fStageC1Chunk false 12 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs)
      st_LHA_csc3 = true := by decide +kernel

end TruthMines.UnconditionalPrimeGaps
