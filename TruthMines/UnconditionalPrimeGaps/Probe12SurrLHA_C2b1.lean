import TruthMines.UnconditionalPrimeGaps.BitK2ConvFast
import TruthMines.UnconditionalPrimeGaps.Probe12RawInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

private def st_LHA_ccc5_p0 : List (List Int) := [
  [
    Int.ofNat 55464886597, Int.negSucc 103133971936, Int.ofNat 82119299253, Int.negSucc 54034879611, Int.ofNat 26371361233, Int.negSucc 5214945980, Int.negSucc 6592647082, Int.ofNat 9727328783,
    Int.negSucc 7243469636, Int.ofNat 2799689356, Int.ofNat 847436728, Int.negSucc 2512839822, Int.ofNat 2386953633, Int.negSucc 1347411725, Int.ofNat 264849677, Int.ofNat 385873902,
    Int.negSucc 553616575, Int.ofNat 427721647, Int.negSucc 226040241, Int.ofNat 77794102, Int.negSucc 10133213, Int.negSucc 4553143, Int.ofNat 1258747, Int.ofNat 1438962,
    Int.negSucc 510310, Int.negSucc 1177756, Int.ofNat 1294189, Int.negSucc 482165, Int.negSucc 491728, Int.ofNat 608100, Int.negSucc 396554, Int.negSucc 5608,
    Int.ofNat 194107, Int.negSucc 136308, Int.ofNat 124389, Int.ofNat 73635, Int.negSucc 4903, Int.ofNat 75954, Int.negSucc 5768, Int.negSucc 45131,
    Int.negSucc 20887, Int.negSucc 70101, Int.negSucc 57700, Int.ofNat 5470, Int.negSucc 10550, Int.ofNat 40790, Int.ofNat 77487, Int.ofNat 16611,
    Int.ofNat 11203, Int.ofNat 6520, Int.negSucc 48468, Int.negSucc 61953, Int.ofNat 26456, Int.ofNat 79699, Int.negSucc 13284, Int.negSucc 119049,
    Int.negSucc 77754, Int.ofNat 53275, Int.ofNat 115278, Int.ofNat 74246, Int.ofNat 5964, Int.negSucc 45965, Int.negSucc 72363, Int.negSucc 54403,
    Int.negSucc 110, Int.ofNat 44203, Int.ofNat 46043, Int.ofNat 17571, Int.negSucc 8987, Int.negSucc 17461, Int.negSucc 12311, Int.negSucc 4153,
    Int.ofNat 684, Int.ofNat 1981, Int.ofNat 1572, Int.ofNat 839, Int.ofNat 360, Int.ofNat 124, Int.ofNat 37, Int.ofNat 9
],
  [
    Int.ofNat 45812972733, Int.negSucc 86389383833, Int.ofNat 72061353576, Int.negSucc 52281279698, Int.ofNat 31655496665, Int.negSucc 14239082082, Int.ofNat 2407390488, Int.ofNat 3501755031,
    Int.negSucc 4769126930, Int.ofNat 3423065626, Int.negSucc 1355396147, Int.negSucc 228760193, Int.ofNat 922248289, Int.negSucc 888097126, Int.ofNat 515488691, Int.negSucc 139384804,
    Int.negSucc 77995225, Int.ofNat 133556594, Int.negSucc 98536355, Int.ofNat 45864919, Int.negSucc 11725086, Int.ofNat 205842, Int.ofNat 213312, Int.ofNat 676516,
    Int.ofNat 234718, Int.negSucc 1857572, Int.ofNat 1905079, Int.negSucc 952062, Int.negSucc 660639, Int.ofNat 1080884, Int.negSucc 906104, Int.ofNat 119025,
    Int.ofNat 385726, Int.negSucc 340333, Int.ofNat 284033, Int.ofNat 167210, Int.negSucc 36429, Int.ofNat 146733, Int.ofNat 11671, Int.negSucc 102297,
    Int.negSucc 54727, Int.negSucc 119153, Int.negSucc 124690, Int.ofNat 5254, Int.negSucc 8212, Int.ofNat 75254, Int.ofNat 154557, Int.ofNat 35730,
    Int.ofNat 20394, Int.ofNat 12742, Int.negSucc 98939, Int.negSucc 120474, Int.ofNat 52784, Int.ofNat 157218, Int.negSucc 24474, Int.negSucc 241486,
    Int.negSucc 154622, Int.ofNat 111627, Int.ofNat 227811, Int.ofNat 147540, Int.ofNat 13246, Int.negSucc 94570, Int.negSucc 144708, Int.negSucc 107018,
    Int.negSucc 465, Int.ofNat 88863, Int.ofNat 92357, Int.ofNat 34294, Int.negSucc 18109, Int.negSucc 34834, Int.negSucc 24684, Int.negSucc 8121,
    Int.ofNat 1389, Int.ofNat 3954, Int.ofNat 3160, Int.ofNat 1653, Int.ofNat 726, Int.ofNat 242, Int.ofNat 76, Int.ofNat 18
],
  [
    Int.negSucc 66693902509, Int.ofNat 122464766225, Int.negSucc 93296869046, Int.ofNat 55139003232, Int.negSucc 19035402651, Int.negSucc 6453304640, Int.ofNat 17964141793, Int.negSucc 17478762660,
    Int.ofNat 10271031676, Int.negSucc 2003629981, Int.negSucc 3538588705, Int.ofNat 5244913225, Int.negSucc 4078155957, Int.ofNat 1807554859, Int.ofNat 116193644, Int.negSucc 1066886233,
    Int.ofNat 1147282169, Int.negSucc 787356104, Int.ofNat 380861201, Int.negSucc 117719664, Int.ofNat 9792906, Int.ofNat 10180410, Int.negSucc 3615237, Int.negSucc 1497094,
    Int.ofNat 1861630, Int.negSucc 1415984, Int.ofNat 1092855, Int.negSucc 901170, Int.negSucc 265120, Int.ofNat 881500, Int.negSucc 1019490, Int.ofNat 283549,
    Int.ofNat 367966, Int.negSucc 411971, Int.ofNat 325953, Int.ofNat 192160, Int.negSucc 73103, Int.ofNat 143465, Int.ofNat 37247, Int.negSucc 121405,
    Int.negSucc 64504, Int.negSucc 100618, Int.negSucc 130689, Int.ofNat 791, Int.ofNat 1808, Int.ofNat 76693, Int.ofNat 149543, Int.ofNat 35952,
    Int.ofNat 23355, Int.ofNat 6117, Int.negSucc 101012, Int.negSucc 113572, Int.ofNat 52418, Int.ofNat 156172, Int.negSucc 26208, Int.negSucc 246779,
    Int.negSucc 149841, Int.ofNat 119059, Int.ofNat 226662, Int.ofNat 144570, Int.ofNat 10744, Int.negSucc 96488, Int.negSucc 144757, Int.negSucc 105841,
    Int.ofNat 2300, Int.ofNat 90089, Int.ofNat 91087, Int.ofNat 33568, Int.negSucc 18928, Int.negSucc 35170, Int.negSucc 24078, Int.negSucc 8032,
    Int.ofNat 1552, Int.ofNat 4014, Int.ofNat 3077, Int.ofNat 1675, Int.ofNat 685, Int.ofNat 249, Int.ofNat 69, Int.ofNat 19
],
  [
    Int.negSucc 108876966377, Int.ofNat 203975325554, Int.negSucc 166611472789, Int.ofNat 116008210854, Int.negSucc 64921974270, Int.ofNat 24004782010, Int.ofNat 1310499474, Int.negSucc 11425485291,
    Int.ofNat 10887916311, Int.negSucc 5587493700, Int.ofNat 275683751, Int.ofNat 2658415382, Int.negSucc 3036942917, Int.ofNat 1917783310, Int.negSucc 524621179, Int.negSucc 396252502,
    Int.ofNat 692134037, Int.negSucc 573442518, Int.ofNat 324897707, Int.negSucc 126139429, Int.ofNat 26191588, Int.ofNat 3425114, Int.negSucc 3991183, Int.ofNat 106561,
    Int.ofNat 1466798, Int.negSucc 1813750, Int.ofNat 1389895, Int.negSucc 894748, Int.negSucc 344272, Int.ofNat 879543, Int.negSucc 972335, Int.ofNat 287543,
    Int.ofNat 327886, Int.negSucc 381356, Int.ofNat 343529, Int.ofNat 157375, Int.negSucc 61402, Int.ofNat 157169, Int.ofNat 8293, Int.negSucc 114376,
    Int.negSucc 57196, Int.negSucc 116288, Int.negSucc 119640, Int.ofNat 5137, Int.negSucc 286, Int.ofNat 84084, Int.ofNat 147529, Int.ofNat 33846,
    Int.ofNat 20263, Int.ofNat 3228, Int.negSucc 101567, Int.negSucc 113784, Int.ofNat 61598, Int.ofNat 155093, Int.negSucc 39425, Int.negSucc 246068,
    Int.negSucc 141840, Int.ofNat 125122, Int.ofNat 229429, Int.ofNat 138831, Int.ofNat 5292, Int.negSucc 98260, Int.negSucc 146101, Int.negSucc 102583,
    Int.ofNat 6700, Int.ofNat 90925, Int.ofNat 90438, Int.ofNat 31556, Int.negSucc 20478, Int.negSucc 34961, Int.negSucc 23729, Int.negSucc 7570,
    Int.ofNat 1803, Int.ofNat 3987, Int.ofNat 3071, Int.ofNat 1617, Int.ofNat 670, Int.ofNat 236, Int.ofNat 66, Int.ofNat 18
],
  [
    Int.negSucc 50337202712, Int.ofNat 98921320921, Int.negSucc 93414605044, Int.ofNat 83702056080, Int.negSucc 69792545080, Int.ofNat 52728814053, Int.negSucc 34639103230, Int.ofNat 18169523539,
    Int.negSucc 5575412582, Int.negSucc 2045181525, Int.ofNat 5001997090, Int.negSucc 4669295413, Int.ofNat 2795316528, Int.negSucc 828636797, Int.negSucc 444308351, Int.ofNat 892235175,
    Int.negSucc 777948374, Int.ofNat 457368855, Int.negSucc 177284928, Int.ofNat 26576582, Int.ofNat 17615384, Int.negSucc 12246074, Int.ofNat 267770, Int.ofNat 3237421,
    Int.negSucc 662165, Int.negSucc 2327676, Int.ofNat 2433829, Int.negSucc 1127977, Int.negSucc 632674, Int.ofNat 1047836, Int.negSucc 887995, Int.ofNat 208913,
    Int.ofNat 283434, Int.negSucc 285417, Int.ofNat 329043, Int.ofNat 97675, Int.negSucc 10819, Int.ofNat 155288, Int.negSucc 31549, Int.negSucc 98357,
    Int.negSucc 50892, Int.negSucc 134675, Int.negSucc 110883, Int.ofNat 19819, Int.negSucc 6385, Int.ofNat 89571, Int.ofNat 153462, Int.ofNat 22869,
    Int.ofNat 18017, Int.ofNat 3119, Int.negSucc 108007, Int.negSucc 108995, Int.ofNat 72376, Int.ofNat 151001, Int.negSucc 53827, Int.negSucc 247639,
    Int.negSucc 129038, Int.ofNat 134139, Int.ofNat 229878, Int.ofNat 134140, Int.negSucc 3203, Int.negSucc 103245, Int.negSucc 144326, Int.negSucc 98890,
    Int.ofNat 11140, Int.ofNat 94095, Int.ofNat 88559, Int.ofNat 28240, Int.negSucc 21678, Int.negSucc 35194, Int.negSucc 23112, Int.negSucc 6795,
    Int.ofNat 1972, Int.ofNat 4049, Int.ofNat 3020, Int.ofNat 1544, Int.ofNat 653, Int.ofNat 214, Int.ofNat 65, Int.ofNat 15
],
  [
    Int.ofNat 62720095302, Int.negSucc 112266379469, Int.ofNat 77253629721, Int.negSucc 31989558332, Int.negSucc 9702554501, Int.ofNat 37150484127, Int.negSucc 46295123028, Int.ofNat 39938004782,
    Int.negSucc 25173129745, Int.ofNat 9668361043, Int.ofNat 1332944275, Int.negSucc 6163182156, Int.ofNat 6062990804, Int.negSucc 3549738621, Int.ofNat 878267047, Int.ofNat 761782814,
    Int.negSucc 1233205370, Int.ofNat 981961431, Int.negSucc 527369347, Int.ofNat 182813309, Int.negSucc 21925248, Int.negSucc 14093065, Int.ofNat 5454159, Int.ofNat 2856912,
    Int.negSucc 2091549, Int.negSucc 1776665, Int.ofNat 2791665, Int.negSucc 1549575, Int.negSucc 519794, Int.ofNat 1120667, Int.negSucc 947677, Int.ofNat 244071,
    Int.ofNat 264887, Int.negSucc 261795, Int.ofNat 338494, Int.ofNat 65370, Int.ofNat 11211, Int.ofNat 150359, Int.negSucc 57948, Int.negSucc 86625,
    Int.negSucc 56035, Int.negSucc 142133, Int.negSucc 98552, Int.ofNat 23828, Int.negSucc 1838, Int.ofNat 96161, Int.ofNat 151730, Int.ofNat 17320,
    Int.ofNat 13545, Int.negSucc 880, Int.negSucc 112658, Int.negSucc 102722, Int.ofNat 85447, Int.ofNat 144543, Int.negSucc 71605, Int.negSucc 248614,
    Int.negSucc 113738, Int.ofNat 147620, Int.ofNat 229810, Int.ofNat 124770, Int.negSucc 11678, Int.negSucc 108410, Int.negSucc 144319, Int.negSucc 92663,
    Int.ofNat 17633, Int.ofNat 96370, Int.ofNat 86644, Int.ofNat 24279, Int.negSucc 23746, Int.negSucc 35000, Int.negSucc 22369, Int.negSucc 5917,
    Int.ofNat 2290, Int.ofNat 4043, Int.ofNat 2979, Int.ofNat 1447, Int.ofNat 629, Int.ofNat 191, Int.ofNat 62, Int.ofNat 12
],
  [
    Int.ofNat 121754562708, Int.negSucc 230033726735, Int.ofNat 192888668162, Int.negSucc 140823027399, Int.ofNat 85215114116, Int.negSucc 36604265640, Int.ofNat 1890043987, Int.ofNat 16894580746,
    Int.negSucc 22041055661, Int.ofNat 18376869370, Int.negSucc 11123670378, Int.ofNat 4251190879, Int.ofNat 232446063, Int.negSucc 2080507379, Int.ofNat 2086900844, Int.negSucc 1297337641,
    Int.ofNat 489766681, Int.negSucc 5335600, Int.negSucc 151990258, Int.ofNat 126821892, Int.negSucc 56610485, Int.ofNat 10522435, Int.ofNat 3420220, Int.negSucc 2036513,
    Int.negSucc 425238, Int.negSucc 412283, Int.ofNat 1650149, Int.negSucc 1807246, Int.ofNat 232390, Int.ofNat 845614, Int.negSucc 1164244, Int.ofNat 521755,
    Int.ofNat 220435, Int.negSucc 343659, Int.ofNat 397262, Int.ofNat 79709, Int.negSucc 19226, Int.ofNat 130760, Int.negSucc 35106, Int.negSucc 102026,
    Int.negSucc 79860, Int.negSucc 115839, Int.negSucc 97406, Int.ofNat 18789, Int.ofNat 17067, Int.ofNat 102035, Int.ofNat 142454, Int.ofNat 12166,
    Int.ofNat 15264, Int.negSucc 12915, Int.negSucc 119375, Int.negSucc 85137, Int.ofNat 93217, Int.ofNat 134253, Int.negSucc 85695, Int.negSucc 254172,
    Int.negSucc 94469, Int.ofNat 167436, Int.ofNat 225605, Int.ofNat 113049, Int.negSucc 21059, Int.negSucc 114802, Int.negSucc 143019, Int.negSucc 85749,
    Int.ofNat 25750, Int.ofNat 99450, Int.ofNat 82865, Int.ofNat 20132, Int.negSucc 25988, Int.negSucc 35193, Int.negSucc 20902, Int.negSucc 5133,
    Int.ofNat 2668, Int.ofNat 4114, Int.ofNat 2818, Int.ofNat 1407, Int.ofNat 559, Int.ofNat 183, Int.ofNat 51, Int.ofNat 12
],
  [
    Int.ofNat 63441300135, Int.negSucc 128176904656, Int.ofNat 130090780399, Int.negSucc 127907037830, Int.ofNat 117029053008, Int.negSucc 95844533851, Int.ofNat 66965534061, Int.negSucc 36221186133,
    Int.ofNat 10085064541, Int.ofNat 7003736497, Int.negSucc 14073727924, Int.ofNat 13317206137, Int.negSucc 8516551811, Int.ofNat 3221544487, Int.ofNat 438622580, Int.negSucc 1956641769,
    Int.ofNat 1912185197, Int.negSucc 1206282465, Int.ofNat 515381689, Int.negSucc 112769376, Int.negSucc 25256028, Int.ofNat 30483235, Int.negSucc 7571878, Int.negSucc 3104613,
    Int.ofNat 2296952, Int.negSucc 490910, Int.ofNat 580206, Int.negSucc 1509857, Int.ofNat 750641, Int.ofNat 394273, Int.negSucc 1168475, Int.ofNat 782882,
    Int.ofNat 79700, Int.negSucc 369688, Int.ofNat 483482, Int.ofNat 47008, Int.negSucc 48507, Int.ofNat 145555, Int.negSucc 45178, Int.negSucc 117786,
    Int.negSucc 80581, Int.negSucc 109914, Int.negSucc 88528, Int.ofNat 20022, Int.ofNat 30697, Int.ofNat 111890, Int.ofNat 128761, Int.ofNat 10546,
    Int.ofNat 12435, Int.negSucc 28125, Int.negSucc 118467, Int.negSucc 72148, Int.ofNat 104473, Int.ofNat 124669, Int.negSucc 110297, Int.negSucc 253101,
    Int.negSucc 69373, Int.ofNat 184781, Int.ofNat 222926, Int.ofNat 97234, Int.negSucc 32857, Int.negSucc 118984, Int.negSucc 143160, Int.negSucc 76716,
    Int.ofNat 36470, Int.ofNat 100655, Int.ofNat 78928, Int.ofNat 15522, Int.negSucc 29147, Int.negSucc 34615, Int.negSucc 19395, Int.negSucc 4266,
    Int.ofNat 3195, Int.ofNat 4059, Int.ofNat 2695, Int.ofNat 1328, Int.ofNat 493, Int.ofNat 172, Int.ofNat 40, Int.ofNat 12
]
]

private def st_LHA_ccc5_p1 : List (List Int) := [
  [
    Int.negSucc 47814210073, Int.ofNat 82194621736, Int.negSucc 46585668434, Int.ofNat 891302695, Int.ofNat 40397898896, Int.negSucc 66003718816, Int.ofNat 71571574503, Int.negSucc 60083754920,
    Int.ofNat 39295799246, Int.negSucc 17823082668, Int.ofNat 1832334270, Int.ofNat 6414171138, Int.negSucc 8040044050, Int.ofNat 5882033048, Int.negSucc 2745373617, Int.ofNat 368068112,
    Int.ofNat 741546528, Int.negSucc 877198476, Int.ofNat 577873049, Int.negSucc 248866531, Int.ofNat 55156502, Int.ofNat 10699207, Int.negSucc 13652070, Int.ofNat 3516119,
    Int.ofNat 1313702, Int.negSucc 1933246, Int.ofNat 1329136, Int.negSucc 1303456, Int.ofNat 531330, Int.ofNat 253962, Int.negSucc 926383, Int.ofNat 790117,
    Int.negSucc 97173, Int.negSucc 220072, Int.ofNat 497637, Int.negSucc 59374, Int.ofNat 13692, Int.ofNat 141729, Int.negSucc 97991, Int.negSucc 99822,
    Int.negSucc 78344, Int.negSucc 121289, Int.negSucc 73745, Int.ofNat 35976, Int.ofNat 34319, Int.ofNat 117720, Int.ofNat 127238, Int.negSucc 2785,
    Int.ofNat 6467, Int.negSucc 34275, Int.negSucc 123363, Int.negSucc 55882, Int.ofNat 119621, Int.ofNat 106781, Int.negSucc 136604, Int.negSucc 246990,
    Int.negSucc 39280, Int.ofNat 201427, Int.ofNat 216199, Int.ofNat 82270, Int.negSucc 46948, Int.negSucc 126254, Int.negSucc 138634, Int.negSucc 65967,
    Int.ofNat 45642, Int.ofNat 103536, Int.ofNat 73797, Int.ofNat 9041, Int.negSucc 31283, Int.negSucc 34099, Int.negSucc 17850, Int.negSucc 2957,
    Int.ofNat 3504, Int.ofNat 4047, Int.ofNat 2561, Int.ofNat 1205, Int.ofNat 450, Int.ofNat 144, Int.ofNat 36, Int.ofNat 9
],
  [
    Int.negSucc 106826207898, Int.ofNat 203121436698, Int.negSucc 173498877592, Int.ofNat 130286528316, Int.negSucc 81331538489, Int.ofNat 35058435645, Int.ofNat 1499280112, Int.negSucc 24303043852,
    Int.ofNat 33018843531, Int.negSucc 30568370962, Int.ofNat 21728244870, Int.negSucc 11356167178, Int.ofNat 2956875008, Int.ofNat 1946997313, Int.negSucc 3573961629, Int.ofNat 3111386312,
    Int.negSucc 1872825865, Int.ofNat 758470445, Int.negSucc 115722158, Int.negSucc 102938854, Int.ofNat 96572092, Int.negSucc 35024971, Int.negSucc 3120193, Int.ofNat 9795898,
    Int.negSucc 3514683, Int.negSucc 2107673, Int.ofNat 2873848, Int.negSucc 1764912, Int.ofNat 232015, Int.ofNat 388377, Int.negSucc 707321, Int.ofNat 657497,
    Int.negSucc 201548, Int.negSucc 23268, Int.ofNat 445830, Int.negSucc 159852, Int.ofNat 103095, Int.ofNat 121511, Int.negSucc 164219, Int.negSucc 65918,
    Int.negSucc 74809, Int.negSucc 142818, Int.negSucc 48106, Int.ofNat 53309, Int.ofNat 34324, Int.ofNat 125312, Int.ofNat 122837, Int.negSucc 15722,
    Int.negSucc 2329, Int.negSucc 41154, Int.negSucc 123622, Int.negSucc 39968, Int.ofNat 135181, Int.ofNat 85445, Int.negSucc 167772, Int.negSucc 233731,
    Int.negSucc 3809, Int.ofNat 215490, Int.ofNat 207684, Int.ofNat 64160, Int.negSucc 62702, Int.negSucc 131826, Int.negSucc 133347, Int.negSucc 53346,
    Int.ofNat 56174, Int.ofNat 104906, Int.ofNat 67813, Int.ofNat 2034, Int.negSucc 33608, Int.negSucc 32937, Int.negSucc 16239, Int.negSucc 1522,
    Int.ofNat 3819, Int.ofNat 3943, Int.ofNat 2456, Int.ofNat 1038, Int.ofNat 425, Int.ofNat 107, Int.ofNat 36, Int.ofNat 5
],
  [
    Int.negSucc 67821907444, Int.ofNat 138236955081, Int.negSucc 143343461592, Int.ofNat 144488528932, Int.negSucc 135127263273, Int.ofNat 112442346345, Int.negSucc 79110795870, Int.ofNat 42202445770,
    Int.negSucc 9984559129, Int.negSucc 11538452465, Int.ofNat 20630606490, Int.negSucc 19646652229, Int.ofNat 13188476029, Int.negSucc 5807141699, Int.ofNat 409352831, Int.ofNat 2145321399,
    Int.negSucc 2467167482, Int.ofNat 1703366013, Int.negSucc 799377836, Int.ofNat 209504706, Int.ofNat 26100833, Int.negSucc 53479315, Int.ofNat 18952017, Int.ofNat 4492652,
    Int.negSucc 6932740, Int.ofNat 806936, Int.ofNat 2717233, Int.negSucc 2706638, Int.ofNat 810833, Int.ofNat 366870, Int.negSucc 796837, Int.ofNat 708150,
    Int.negSucc 221123, Int.ofNat 50871, Int.ofNat 382526, Int.negSucc 177475, Int.ofNat 159896, Int.ofNat 48112, Int.negSucc 170467, Int.negSucc 36233,
    Int.negSucc 112515, Int.negSucc 123769, Int.negSucc 23047, Int.ofNat 50556, Int.ofNat 51170, Int.ofNat 131459, Int.ofNat 108898, Int.negSucc 28903,
    Int.negSucc 5659, Int.negSucc 51584, Int.negSucc 126941, Int.negSucc 11061, Int.ofNat 144223, Int.ofNat 52362, Int.negSucc 189447, Int.negSucc 217955,
    Int.ofNat 32507, Int.ofNat 233622, Int.ofNat 192080, Int.ofNat 42447, Int.negSucc 76617, Int.negSucc 137931, Int.negSucc 125556, Int.negSucc 38764,
    Int.ofNat 66489, Int.ofNat 105967, Int.ofNat 59825, Int.negSucc 5255, Int.negSucc 35310, Int.negSucc 31879, Int.negSucc 14026, Int.negSucc 186,
    Int.ofNat 4049, Int.ofNat 3896, Int.ofNat 2238, Int.ofNat 924, Int.ofNat 367, Int.ofNat 85, Int.ofNat 31, Int.ofNat 2
],
  [
    Int.ofNat 24034073301, Int.negSucc 37192074909, Int.ofNat 8318680269, Int.ofNat 28797247863, Int.negSucc 62231404697, Int.ofNat 82333203328, Int.negSucc 84881762811, Int.ofNat 71798887793,
    Int.negSucc 49439987709, Int.ofNat 25545284268, Int.negSucc 6312333763, Int.negSucc 5260979498, Int.ofNat 9421454417, Int.negSucc 8499136048, Int.ofNat 5366665633, Int.negSucc 2245715523,
    Int.ofNat 225256674, Int.ofNat 591852258, Int.negSucc 622680997, Int.ofNat 358278657, Int.negSucc 114423261, Int.negSucc 4952505, Int.ofNat 26344235, Int.negSucc 10842969,
    Int.negSucc 2646986, Int.ofNat 3987452, Int.negSucc 181739, Int.negSucc 2681394, Int.ofNat 2098475, Int.negSucc 355351, Int.negSucc 875539, Int.ofNat 1033491,
    Int.negSucc 322509, Int.ofNat 7291, Int.ofNat 397860, Int.negSucc 141510, Int.ofNat 114836, Int.ofNat 2654, Int.negSucc 131062, Int.negSucc 57593,
    Int.negSucc 137121, Int.negSucc 82546, Int.negSucc 9339, Int.ofNat 41752, Int.ofNat 78495, Int.ofNat 137963, Int.ofNat 76587, Int.negSucc 29352,
    Int.negSucc 6714, Int.negSucc 77071, Int.negSucc 114283, Int.ofNat 19711, Int.ofNat 140970, Int.ofNat 21673, Int.negSucc 211815, Int.negSucc 196734,
    Int.ofNat 75081, Int.ofNat 247116, Int.ofNat 173398, Int.ofNat 16233, Int.negSucc 91130, Int.negSucc 138409, Int.negSucc 118661, Int.negSucc 23250,
    Int.ofNat 80082, Int.ofNat 103117, Int.ofNat 50290, Int.negSucc 11169, Int.negSucc 37881, Int.negSucc 30007, Int.negSucc 11302, Int.ofNat 705,
    Int.ofNat 4481, Int.ofNat 3718, Int.ofNat 1986, Int.ofNat 848, Int.ofNat 280, Int.ofNat 81, Int.ofNat 18, Int.ofNat 3
],
  [
    Int.ofNat 78324119694, Int.negSucc 150130869583, Int.ofNat 131081114356, Int.negSucc 101285947984, Int.ofNat 64343097857, Int.negSucc 25710510977, Int.negSucc 8226562097, Int.ofNat 31939041968,
    Int.negSucc 42582576717, Int.ofNat 40920016335, Int.negSucc 30809094065, Int.ofNat 17520655620, Int.negSucc 5726646148, Int.negSucc 1899695162, Int.ofNat 4987637619, Int.negSucc 4792212296,
    Int.ofNat 3108907047, Int.negSucc 1371429812, Int.ofNat 268881389, Int.ofNat 156413960, Int.negSucc 176128972, Int.ofNat 73224297, Int.negSucc 181199, Int.negSucc 16739671,
    Int.ofNat 6402051, Int.ofNat 2296461, Int.negSucc 2581146, Int.negSucc 1066235, Int.ofNat 2461279, Int.negSucc 1308886, Int.negSucc 425335, Int.ofNat 1198545,
    Int.negSucc 590118, Int.ofNat 118949, Int.ofNat 417966, Int.negSucc 201147, Int.ofNat 119467, Int.negSucc 22716, Int.negSucc 133058, Int.negSucc 61110,
    Int.negSucc 148409, Int.negSucc 50933, Int.ofNat 3470, Int.ofNat 42862, Int.ofNat 103764, Int.ofNat 132028, Int.ofNat 52832, Int.negSucc 32489,
    Int.negSucc 17135, Int.negSucc 91059, Int.negSucc 100220, Int.ofNat 48665, Int.ofNat 137234, Int.negSucc 19243, Int.negSucc 229847, Int.negSucc 163232,
    Int.ofNat 118223, Int.ofNat 255287, Int.ofNat 148169, Int.negSucc 10302, Int.negSucc 103278, Int.negSucc 140152, Int.negSucc 107800, Int.negSucc 4305,
    Int.ofNat 90379, Int.ofNat 99256, Int.ofNat 40299, Int.negSucc 18334, Int.negSucc 39143, Int.negSucc 27629, Int.negSucc 8729, Int.ofNat 1801,
    Int.ofNat 4701, Int.ofNat 3511, Int.ofNat 1737, Int.ofNat 751, Int.ofNat 207, Int.ofNat 74, Int.ofNat 9, Int.ofNat 4
],
  [
    Int.ofNat 58921947026, Int.negSucc 120477749232, Int.ofNat 125868028535, Int.negSucc 127888325286, Int.ofNat 120237598140, Int.negSucc 99992167367, Int.ofNat 69371073687, Int.negSucc 34863000127,
    Int.ofNat 4347576588, Int.ofNat 16190290792, Int.negSucc 24714947237, Int.ofNat 23197723777, Int.negSucc 16004711085, Int.ofNat 7704715242, Int.negSucc 1398217247, Int.negSucc 1840737520,
    Int.ofNat 2524749895, Int.negSucc 1845662439, Int.ofNat 879336490, Int.negSucc 204385289, Int.negSucc 73999803, Int.ofNat 98395304, Int.negSucc 41982583, Int.ofNat 149053,
    Int.ofNat 8852474, Int.negSucc 3363829, Int.negSucc 1179367, Int.ofNat 473799, Int.ofNat 1349306, Int.negSucc 1615028, Int.ofNat 428607, Int.ofNat 853924,
    Int.negSucc 802183, Int.ofNat 446311, Int.ofNat 298142, Int.negSucc 299055, Int.ofNat 198555, Int.negSucc 57543, Int.negSucc 170673, Int.negSucc 47786,
    Int.negSucc 132263, Int.negSucc 43496, Int.ofNat 16602, Int.ofNat 65687, Int.ofNat 112256, Int.ofNat 118960, Int.ofNat 37164, Int.negSucc 39562,
    Int.negSucc 31936, Int.negSucc 99304, Int.negSucc 77708, Int.ofNat 72149, Int.ofNat 125139, Int.negSucc 59506, Int.negSucc 245635, Int.negSucc 119147,
    Int.ofNat 165753, Int.ofNat 250832, Int.ofNat 118583, Int.negSucc 34007, Int.negSucc 117373, Int.negSucc 139132, Int.negSucc 92150, Int.ofNat 14643,
    Int.ofNat 99170, Int.ofNat 93571, Int.ofNat 29177, Int.negSucc 25486, Int.negSucc 39488, Int.negSucc 24548, Int.negSucc 6391, Int.ofNat 3009,
    Int.ofNat 4761, Int.ofNat 3202, Int.ofNat 1564, Int.ofNat 589, Int.ofNat 181, Int.ofNat 48, Int.ofNat 9, Int.ofNat 2
],
  [
    Int.negSucc 1943428858, Int.negSucc 3535103129, Int.ofNat 23229884737, Int.negSucc 48437791168, Int.ofNat 70698784043, Int.negSucc 82869801921, Int.ofNat 81500696402, Int.negSucc 67680673656,
    Int.ofNat 46158540281, Int.negSucc 23237252821, Int.ofNat 4421581557, Int.ofNat 7237219690, Int.negSucc 11561273241, Int.ofNat 10523985184, Int.negSucc 6927448084, Int.ofNat 3174456379,
    Int.negSucc 597729757, Int.negSucc 552053013, Int.ofNat 692270796, Int.negSucc 406206507, Int.ofNat 109828704, Int.ofNat 37693571, Int.negSucc 57614638, Int.ofNat 27062174,
    Int.negSucc 1664886, Int.negSucc 5513983, Int.ofNat 2544078, Int.negSucc 37692, Int.ofNat 173635, Int.negSucc 1054444, Int.ofNat 959716, Int.ofNat 220956,
    Int.negSucc 700689, Int.ofNat 745481, Int.ofNat 33606, Int.negSucc 321300, Int.ofNat 314703, Int.negSucc 152190, Int.negSucc 204350, Int.ofNat 11738,
    Int.negSucc 142923, Int.negSucc 40833, Int.ofNat 55511, Int.ofNat 74301, Int.ofNat 114239, Int.ofNat 108215, Int.ofNat 20264, Int.negSucc 50409,
    Int.negSucc 47842, Int.negSucc 95978, Int.negSucc 56785, Int.ofNat 92445, Int.ofNat 110854, Int.negSucc 110488, Int.negSucc 249130, Int.negSucc 59969,
    Int.ofNat 204291, Int.ofNat 239124, Int.ofNat 86169, Int.negSucc 60134, Int.negSucc 127611, Int.negSucc 135221, Int.negSucc 74080, Int.ofNat 35250,
    Int.ofNat 104973, Int.ofNat 85743, Int.ofNat 17358, Int.negSucc 32465, Int.negSucc 38434, Int.negSucc 21239, Int.negSucc 4022, Int.ofNat 4141,
    Int.ofNat 4603, Int.ofNat 2924, Int.ofNat 1346, Int.ofNat 452, Int.ofNat 154, Int.ofNat 26, Int.ofNat 9, Int.ofNat 0
],
  [
    Int.negSucc 52904051944, Int.ofNat 101868812318, Int.negSucc 89737394038, Int.ofNat 69140410761, Int.negSucc 41295392045, Int.ofNat 9938174533, Int.ofNat 19095494152, Int.negSucc 39773184831,
    Int.ofNat 48290711007, Int.negSucc 44639301780, Int.ofNat 32452600088, Int.negSucc 17258435138, Int.ofNat 4144022627, Int.ofNat 3984496863, Int.negSucc 6842846727, Int.ofNat 6014654087,
    Int.negSucc 3663134023, Int.ofNat 1463071119, Int.negSucc 160312722, Int.negSucc 277189410, Int.ofNat 233404379, Int.negSucc 72691676, Int.negSucc 25075998, Int.ofNat 39743693,
    Int.negSucc 18767399, Int.ofNat 540557, Int.ofNat 4023237, Int.negSucc 2089230, Int.ofNat 405383, Int.negSucc 456315, Int.ofNat 871790, Int.negSucc 182595,
    Int.negSucc 374268, Int.ofNat 794893, Int.negSucc 244459, Int.negSucc 178763, Int.ofNat 331138, Int.negSucc 296358, Int.negSucc 123097, Int.ofNat 18220,
    Int.negSucc 178120, Int.ofNat 25503, Int.ofNat 60415, Int.ofNat 75534, Int.ofNat 133227, Int.ofNat 81515, Int.negSucc 21, Int.negSucc 58443,
    Int.negSucc 55874, Int.negSucc 95948, Int.negSucc 32131, Int.ofNat 119682, Int.ofNat 71360, Int.negSucc 157984, Int.negSucc 227955, Int.negSucc 4938,
    Int.ofNat 240191, Int.ofNat 221974, Int.ofNat 42854, Int.negSucc 80751, Int.negSucc 134360, Int.negSucc 130779, Int.negSucc 50098, Int.ofNat 54804,
    Int.ofNat 107015, Int.ofNat 76626, Int.ofNat 4349, Int.negSucc 38464, Int.negSucc 36022, Int.negSucc 17734, Int.negSucc 1726, Int.ofNat 5134,
    Int.ofNat 4277, Int.ofNat 2620, Int.ofNat 1149, Int.ofNat 302, Int.ofNat 149, Int.negSucc 3, Int.ofNat 15, Int.negSucc 3
]
]

private def st_LHA_ccc5_p2 : List (List Int) := [
  [
    Int.negSucc 43743053225, Int.ofNat 91201883446, Int.negSucc 99661696013, Int.ofNat 106237923208, Int.negSucc 103874240793, Int.ofNat 88795176728, Int.negSucc 62475158945, Int.ofNat 30971550348,
    Int.negSucc 2138120390, Int.negSucc 17712579822, Int.ofNat 26058899496, Int.negSucc 24444714188, Int.ofNat 17019396661, Int.negSucc 8353447962, Int.ofNat 1676145535, Int.ofNat 1813754328,
    Int.negSucc 2585290506, Int.ofNat 1874843519, Int.negSucc 840098342, Int.ofNat 123451383, Int.ofNat 149804817, Int.negSucc 139913017, Int.ofNat 46631480, Int.ofNat 15394947,
    Int.negSucc 27427364, Int.ofNat 14155708, Int.negSucc 1286385, Int.negSucc 3247441, Int.ofNat 2432321, Int.negSucc 834517, Int.ofNat 462221, Int.negSucc 127638,
    Int.ofNat 23808, Int.ofNat 491888, Int.negSucc 369843, Int.ofNat 91283, Int.ofNat 143873, Int.negSucc 345599, Int.negSucc 21444, Int.negSucc 15237,
    Int.negSucc 176991, Int.ofNat 66487, Int.ofNat 101096, Int.ofNat 45395, Int.ofNat 140924, Int.ofNat 84526, Int.negSucc 59783, Int.negSucc 41971,
    Int.negSucc 57553, Int.negSucc 110131, Int.ofNat 15909, Int.ofNat 123760, Int.ofNat 26040, Int.negSucc 191969, Int.negSucc 205589, Int.ofNat 68555,
    Int.ofNat 260134, Int.ofNat 188602, Int.ofNat 13499, Int.negSucc 112768, Int.negSucc 139679, Int.negSucc 106622, Int.negSucc 34986, Int.ofNat 70789,
    Int.ofNat 115389, Int.ofNat 58897, Int.negSucc 9955, Int.negSucc 38554, Int.negSucc 35465, Int.negSucc 13884, Int.ofNat 1801, Int.ofNat 4567,
    Int.ofNat 4424, Int.ofNat 2287, Int.ofNat 737, Int.ofNat 388, Int.ofNat 9, Int.ofNat 42, Int.negSucc 7, Int.ofNat 3
],
  [
    Int.ofNat 4857143466, Int.negSucc 6073784829, Int.negSucc 4162706174, Int.ofNat 18927070810, Int.negSucc 34877513487, Int.ofNat 47955760535, Int.negSucc 54483533208, Int.ofNat 52474349936,
    Int.negSucc 42497804592, Int.ofNat 27557899754, Int.negSucc 11927727545, Int.negSucc 511716550, Int.ofNat 7625439419, Int.negSucc 9458132069, Int.ofNat 7686710326, Int.negSucc 4527696592,
    Int.ofNat 1731055029, Int.negSucc 96420225, Int.negSucc 430579575, Int.ofNat 329082069, Int.negSucc 77010008, Int.negSucc 72200895, Int.ofNat 84870268, Int.negSucc 34768215,
    Int.negSucc 8495196, Int.ofNat 20195374, Int.negSucc 11807252, Int.ofNat 1119336, Int.ofNat 3348115, Int.negSucc 2488152, Int.ofNat 848824, Int.ofNat 228744,
    Int.negSucc 111909, Int.ofNat 252049, Int.negSucc 226906, Int.ofNat 149672, Int.negSucc 32347, Int.negSucc 336769, Int.ofNat 109055, Int.negSucc 110282,
    Int.negSucc 171211, Int.ofNat 199301, Int.ofNat 24704, Int.ofNat 55748, Int.ofNat 191275, Int.ofNat 630, Int.negSucc 60706, Int.negSucc 34191,
    Int.negSucc 81136, Int.negSucc 86807, Int.ofNat 43969, Int.ofNat 133583, Int.negSucc 38541, Int.negSucc 226595, Int.negSucc 138642, Int.ofNat 119460,
    Int.ofNat 274328, Int.ofNat 160107, Int.negSucc 47596, Int.negSucc 121559, Int.negSucc 127695, Int.negSucc 106671, Int.negSucc 4520, Int.ofNat 94677,
    Int.ofNat 102765, Int.ofNat 45502, Int.negSucc 18768, Int.negSucc 44484, Int.negSucc 30334, Int.negSucc 9026, Int.ofNat 2556, Int.ofNat 5560,
    Int.ofNat 3859, Int.ofNat 1795, Int.ofNat 713, Int.ofNat 184, Int.ofNat 50, Int.ofNat 9, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 22588713398, Int.negSucc 44113207630, Int.ofNat 40509106360, Int.negSucc 33529126811, Int.ofNat 22840854925, Int.negSucc 9413560904, Int.negSucc 4390450392, Int.ofNat 15582641391,
    Int.negSucc 21768145230, Int.ofNat 22154687675, Int.negSucc 17806032819, Int.ofNat 11057277228, Int.negSucc 4450929097, Int.negSucc 232476809, Int.ofNat 2422313241, Int.negSucc 2592515598,
    Int.ofNat 1715382523, Int.negSucc 692754711, Int.ofNat 27070832, Int.ofNat 198934520, Int.negSucc 149860811, Int.ofNat 28444630, Int.ofNat 44403925, Int.negSucc 49536581,
    Int.ofNat 20494950, Int.ofNat 5342696, Int.negSucc 13536260, Int.ofNat 8679647, Int.negSucc 1056861, Int.negSucc 2613317, Int.ofNat 2671864, Int.negSucc 802719,
    Int.negSucc 204572, Int.ofNat 583248, Int.negSucc 329201, Int.ofNat 37754, Int.negSucc 78659, Int.negSucc 160916, Int.negSucc 22992, Int.negSucc 133820,
    Int.ofNat 27155, Int.ofNat 83215, Int.ofNat 56007, Int.ofNat 125847, Int.ofNat 104188, Int.negSucc 9432, Int.negSucc 69368, Int.negSucc 36076,
    Int.negSucc 92058, Int.negSucc 61467, Int.ofNat 95521, Int.ofNat 81987, Int.negSucc 85096, Int.negSucc 217476, Int.negSucc 106314, Int.ofNat 201041,
    Int.ofNat 275207, Int.ofNat 84746, Int.negSucc 66083, Int.negSucc 132302, Int.negSucc 138462, Int.negSucc 72168, Int.ofNat 21765, Int.ofNat 99090,
    Int.ofNat 101221, Int.ofNat 27611, Int.negSucc 32565, Int.negSucc 42168, Int.negSucc 26191, Int.negSucc 5602, Int.ofNat 4891, Int.ofNat 5181,
    Int.ofNat 3421, Int.ofNat 1525, Int.ofNat 447, Int.ofNat 171, Int.ofNat 12, Int.ofNat 10, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 25253098233, Int.negSucc 51465486466, Int.ofNat 53059145116, Int.negSucc 52234881210, Int.ofNat 46097332452, Int.negSucc 33796946508, Int.ofNat 17287651192, Int.negSucc 545381535,
    Int.negSucc 12245972751, Int.ofNat 18513233472, Int.negSucc 18180559683, Int.ofNat 13312026440, Int.negSucc 6883323853, Int.ofNat 1435738989, Int.ofNat 1739973788, Int.negSucc 2658606310,
    Int.ofNat 2134997899, Int.negSucc 1133496243, Int.ofNat 313742663, Int.ofNat 92579315, Int.negSucc 163445132, Int.ofNat 82752814, Int.ofNat 3514466, Int.negSucc 38912681,
    Int.ofNat 30843149, Int.negSucc 8991427, Int.negSucc 5989380, Int.ofNat 9257156, Int.negSucc 5207413, Int.ofNat 607866, Int.ofNat 2052815, Int.negSucc 1833377,
    Int.ofNat 840618, Int.ofNat 235114, Int.negSucc 582922, Int.ofNat 268943, Int.negSucc 112853, Int.negSucc 274832, Int.ofNat 46516, Int.negSucc 33168,
    Int.negSucc 58299, Int.ofNat 151110, Int.ofNat 106049, Int.ofNat 40720, Int.ofNat 125660, Int.negSucc 39516, Int.negSucc 99537, Int.negSucc 20586,
    Int.negSucc 92696, Int.negSucc 22789, Int.ofNat 98280, Int.ofNat 62590, Int.negSucc 135241, Int.negSucc 233551, Int.negSucc 3482, Int.ofNat 249984,
    Int.ofNat 231489, Int.ofNat 51731, Int.negSucc 108880, Int.negSucc 149606, Int.negSucc 108542, Int.negSucc 54059, Int.ofNat 39947, Int.ofNat 117200,
    Int.ofNat 86015, Int.ofNat 5599, Int.negSucc 37674, Int.negSucc 40919, Int.negSucc 22060, Int.negSucc 671, Int.ofNat 5792, Int.ofNat 4591,
    Int.ofNat 3263, Int.ofNat 1006, Int.ofNat 316, Int.ofNat 170, Int.negSucc 50, Int.ofNat 40, Int.negSucc 16, Int.ofNat 6
],
  [
    Int.ofNat 17515853267, Int.negSucc 38322889139, Int.ofNat 46953366885, Int.negSucc 57579089863, Int.ofNat 65830987120, Int.negSucc 67796334216, Int.ofNat 61441818459, Int.negSucc 47421198140,
    Int.ofNat 28883827951, Int.negSucc 10295980993, Int.negSucc 4233020567, Int.ofNat 12376814819, Int.negSucc 14152252715, Int.ofNat 11456604331, Int.negSucc 6939248723, Int.ofNat 2833952519,
    Int.negSucc 286651490, Int.negSucc 656372835, Int.ofNat 590414813, Int.negSucc 204163008, Int.negSucc 74095398, Int.ofNat 136441562, Int.negSucc 70189662, Int.negSucc 7408119,
    Int.ofNat 37683098, Int.negSucc 26458527, Int.ofNat 4206072, Int.ofNat 8278500, Int.negSucc 7920552, Int.ofNat 2857962, Int.ofNat 1151818, Int.negSucc 1689947,
    Int.ofNat 928751, Int.negSucc 76978, Int.negSucc 305007, Int.ofNat 162546, Int.negSucc 288475, Int.negSucc 46191, Int.ofNat 42827, Int.negSucc 196105,
    Int.ofNat 177861, Int.ofNat 125085, Int.negSucc 24096, Int.ofNat 190549, Int.ofNat 41165, Int.negSucc 131051, Int.negSucc 20630, Int.negSucc 50569,
    Int.negSucc 102649, Int.ofNat 45650, Int.ofNat 106005, Int.negSucc 1649, Int.negSucc 190685, Int.negSucc 174533, Int.ofNat 71624, Int.ofNat 272540,
    Int.ofNat 216892, Int.negSucc 30162, Int.negSucc 148111, Int.negSucc 111435, Int.negSucc 107649, Int.negSucc 46021, Int.ofNat 89640, Int.ofNat 116615,
    Int.ofNat 53600, Int.negSucc 220, Int.negSucc 43095, Int.negSucc 44829, Int.negSucc 10483, Int.ofNat 2078, Int.ofNat 3967, Int.ofNat 6608,
    Int.ofNat 1528, Int.ofNat 787, Int.ofNat 574, Int.negSucc 259, Int.ofNat 199, Int.negSucc 91, Int.ofNat 37, Int.negSucc 13
],
  [
    Int.negSucc 29069839960, Int.ofNat 58076303615, Int.negSucc 56270010039, Int.ofNat 49089017883, Int.negSucc 33728912409, Int.ofNat 10808139817, Int.ofNat 15007389361, Int.negSucc 36808321513,
    Int.ofNat 48627531112, Int.negSucc 48165514473, Int.ofNat 37589766030, Int.negSucc 22150482303, Int.ofNat 7577343681, Int.ofNat 2262641732, Int.negSucc 6368870172, Int.ofNat 6099167473,
    Int.negSucc 3799044094, Int.ofNat 1467403756, Int.negSucc 85817800, Int.negSucc 319152781, Int.ofNat 194051273, Int.ofNat 15753652, Int.negSucc 100722045, Int.ofNat 66159365,
    Int.negSucc 1367526, Int.negSucc 30644310, Int.ofNat 24045629, Int.negSucc 3588347, Int.negSucc 8202449, Int.ofNat 7784086, Int.negSucc 1632175, Int.negSucc 2166870,
    Int.ofNat 2292181, Int.negSucc 622449, Int.negSucc 634237, Int.ofNat 484820, Int.negSucc 307039, Int.negSucc 96203, Int.negSucc 69034, Int.ofNat 78290,
    Int.ofNat 137152, Int.negSucc 63261, Int.ofNat 279309, Int.ofNat 9362, Int.negSucc 83674, Int.ofNat 34120, Int.negSucc 148126, Int.negSucc 33861,
    Int.negSucc 10341, Int.ofNat 35094, Int.ofNat 86163, Int.negSucc 57725, Int.negSucc 196377, Int.negSucc 130268, Int.ofNat 152236, Int.ofNat 314068,
    Int.ofNat 111650, Int.negSucc 80161, Int.negSucc 114333, Int.negSucc 152612, Int.negSucc 94544, Int.ofNat 32777, Int.ofNat 81747, Int.ofNat 96496,
    Int.ofNat 63370, Int.negSucc 28752, Int.negSucc 56083, Int.negSucc 24244, Int.negSucc 11159, Int.ofNat 2337, Int.ofNat 9507, Int.ofNat 2186,
    Int.ofNat 2191, Int.ofNat 919, Int.negSucc 329, Int.ofNat 362, Int.negSucc 173, Int.ofNat 75, Int.negSucc 26, Int.ofNat 8
],
  [
    Int.negSucc 28227445916, Int.ofNat 58506431480, Int.negSucc 63818353258, Int.ofNat 70047688265, Int.negSucc 73944349426, Int.ofNat 72363563746, Int.negSucc 63484849079, Int.ofNat 47750459280,
    Int.negSucc 27985842516, Int.ofNat 8482632989, Int.ofNat 6618210454, Int.negSucc 14883124662, Int.ofNat 16318838456, Int.negSucc 12984795900, Int.ofNat 7792012238, Int.negSucc 3196273687,
    Int.ofNat 418383082, Int.ofNat 562463782, Int.negSucc 472085345, Int.ofNat 92392577, Int.ofNat 129104074, Int.negSucc 123900831, Int.ofNat 21176195, Int.ofNat 48849126,
    Int.negSucc 47908356, Int.ofNat 10629816, Int.ofNat 17620832, Int.negSucc 19120265, Int.ofNat 5662050, Int.ofNat 5906599, Int.negSucc 7175240, Int.ofNat 2415566,
    Int.ofNat 1922330, Int.negSucc 2642782, Int.ofNat 713255, Int.ofNat 622072, Int.negSucc 1002595, Int.ofNat 147192, Int.ofNat 319276, Int.negSucc 244018,
    Int.ofNat 111042, Int.ofNat 274847, Int.negSucc 3555, Int.negSucc 40020, Int.ofNat 86005, Int.negSucc 150227, Int.negSucc 116399, Int.ofNat 54936,
    Int.negSucc 52045, Int.ofNat 68813, Int.ofNat 75231, Int.negSucc 103761, Int.negSucc 234577, Int.negSucc 36225, Int.ofNat 259516, Int.ofNat 239441,
    Int.ofNat 68353, Int.negSucc 95467, Int.negSucc 188355, Int.negSucc 108579, Int.negSucc 27283, Int.ofNat 7770, Int.ofNat 104411, Int.ofNat 118826,
    Int.ofNat 11043, Int.negSucc 42932, Int.negSucc 37838, Int.negSucc 30852, Int.negSucc 4132, Int.ofNat 9787, Int.ofNat 3629, Int.ofNat 3992,
    Int.ofNat 1661, Int.negSucc 188, Int.ofNat 455, Int.negSucc 159, Int.ofNat 56, Int.negSucc 9, Int.negSucc 1, Int.ofNat 2
],
  [
    Int.ofNat 13886877181, Int.negSucc 27235651895, Int.ofNat 25024834943, Int.negSucc 19856465489, Int.ofNat 10927414187, Int.ofNat 1043577916, Int.negSucc 13637473441, Int.ofNat 23600333515,
    Int.negSucc 28286462109, Int.ofNat 26857161439, Int.negSucc 20587680883, Int.ofNat 12164516287, Int.negSucc 4429517643, Int.negSucc 745349782, Int.ofNat 2926529545, Int.negSucc 2855416311,
    Int.ofNat 1750406478, Int.negSucc 636178573, Int.ofNat 1841104, Int.ofNat 154308496, Int.negSucc 71486804, Int.negSucc 27266036, Int.ofNat 50014021, Int.negSucc 17167051,
    Int.negSucc 16825462, Int.ofNat 23229069, Int.negSucc 8025028, Int.negSucc 7327699, Int.ofNat 11198318, Int.negSucc 4890019, Int.negSucc 2161349, Int.ofNat 4506937,
    Int.negSucc 2372228, Int.negSucc 750726, Int.ofNat 1637838, Int.negSucc 963808, Int.negSucc 544776, Int.ofNat 900219, Int.negSucc 462685, Int.negSucc 141898,
    Int.ofNat 676439, Int.negSucc 291556, Int.ofNat 109746, Int.ofNat 195469, Int.negSucc 280604, Int.negSucc 41774, Int.negSucc 26041, Int.negSucc 49153,
    Int.ofNat 30289, Int.ofNat 128409, Int.negSucc 5078, Int.negSucc 196567, Int.negSucc 161337, Int.ofNat 79262, Int.ofNat 256056, Int.ofNat 237252,
    Int.negSucc 7694, Int.negSucc 194044, Int.negSucc 121240, Int.negSucc 71879, Int.negSucc 64621, Int.ofNat 70698, Int.ofNat 137850, Int.ofNat 58962,
    Int.negSucc 997, Int.negSucc 35751, Int.negSucc 53245, Int.negSucc 17702, Int.ofNat 6313, Int.ofNat 3592, Int.ofNat 6472, Int.ofNat 3197,
    Int.negSucc 23, Int.ofNat 762, Int.negSucc 150, Int.ofNat 13, Int.ofNat 36, Int.negSucc 30, Int.ofNat 15, Int.negSucc 6
]
]

private def st_LHA_ccc5_p3 : List (List Int) := [
  [
    Int.ofNat 7267067831, Int.negSucc 15248118951, Int.ofNat 16859860013, Int.negSucc 18074700204, Int.ofNat 17547327620, Int.negSucc 14619409249, Int.ofNat 9676487402, Int.negSucc 3963472797,
    Int.negSucc 1010987085, Int.ofNat 4132725435, Int.negSucc 5079295020, Int.ofNat 4298526641, Int.negSucc 2664746301, Int.ofNat 1032772988, Int.ofNat 72527234, Int.negSucc 537030506,
    Int.ofNat 534227390, Int.negSucc 331527643, Int.ofNat 133000059, Int.negSucc 23966967, Int.negSucc 5242335, Int.negSucc 432480, Int.ofNat 6070265, Int.negSucc 1606847,
    Int.negSucc 6059400, Int.ofNat 9252728, Int.negSucc 5643310, Int.negSucc 113373, Int.ofNat 4063838, Int.negSucc 3914921, Int.ofNat 1593325, Int.ofNat 694818,
    Int.negSucc 1547827, Int.ofNat 783666, Int.negSucc 23843, Int.negSucc 668224, Int.ofNat 298096, Int.ofNat 117022, Int.negSucc 396042, Int.ofNat 493818,
    Int.ofNat 95241, Int.negSucc 201590, Int.ofNat 428287, Int.negSucc 280775, Int.negSucc 148742, Int.ofNat 89224, Int.negSucc 214667, Int.ofNat 91425,
    Int.ofNat 94461, Int.ofNat 45164, Int.negSucc 63650, Int.negSucc 182756, Int.negSucc 98989, Int.ofNat 142633, Int.ofNat 315159, Int.ofNat 141610,
    Int.negSucc 121071, Int.negSucc 137260, Int.negSucc 124402, Int.negSucc 107380, Int.ofNat 30846, Int.ofNat 100567, Int.ofNat 83633, Int.ofNat 67554,
    Int.negSucc 11476, Int.negSucc 69570, Int.negSucc 31901, Int.negSucc 5277, Int.negSucc 877, Int.ofNat 10437, Int.ofNat 4794, Int.ofNat 471,
    Int.ofNat 1611, Int.negSucc 332, Int.ofNat 61, Int.ofNat 83, Int.negSucc 79, Int.ofNat 45, Int.negSucc 20, Int.ofNat 7
],
  [
    Int.ofNat 6022665655, Int.negSucc 12522987786, Int.ofNat 13552648977, Int.negSucc 14129049989, Int.ofNat 13155918821, Int.negSucc 10030984790, Int.ofNat 5013209170, Int.ofNat 807137563,
    Int.negSucc 5941041792, Int.ofNat 9119822300, Int.negSucc 9805661406, Int.ofNat 8340501591, Int.negSucc 5696837424, Int.ofNat 2983787988, Int.negSucc 990015645, Int.negSucc 32532413,
    Int.ofNat 284883585, Int.negSucc 163490887, Int.ofNat 1642183, Int.ofNat 53408667, Int.negSucc 17129428, Int.negSucc 33394332, Int.ofNat 46686717, Int.negSucc 23023791,
    Int.negSucc 7344379, Int.ofNat 20874768, Int.negSucc 14441807, Int.ofNat 1304829, Int.ofNat 6834491, Int.negSucc 6275972, Int.ofNat 1659370, Int.ofNat 1669690,
    Int.negSucc 2088555, Int.ofNat 465774, Int.ofNat 391075, Int.negSucc 538714, Int.negSucc 136770, Int.ofNat 424510, Int.negSucc 122159, Int.negSucc 24464,
    Int.ofNat 413286, Int.negSucc 132823, Int.ofNat 17233, Int.negSucc 4508, Int.negSucc 190862, Int.negSucc 72382, Int.negSucc 17644, Int.ofNat 59910,
    Int.ofNat 57374, Int.ofNat 93751, Int.negSucc 122916, Int.negSucc 211167, Int.negSucc 9075, Int.ofNat 262557, Int.ofNat 256970, Int.ofNat 41372,
    Int.negSucc 117299, Int.negSucc 197073, Int.negSucc 122046, Int.ofNat 7286, Int.ofNat 19997, Int.ofNat 75005, Int.ofNat 135405, Int.ofNat 26967,
    Int.negSucc 62880, Int.negSucc 37942, Int.negSucc 27240, Int.negSucc 11544, Int.ofNat 14413, Int.ofNat 5823, Int.ofNat 1579, Int.ofNat 3289,
    Int.negSucc 725, Int.ofNat 212, Int.ofNat 176, Int.negSucc 194, Int.ofNat 119, Int.negSucc 54, Int.ofNat 20, Int.negSucc 6
],
  [
    Int.ofNat 12233133750, Int.negSucc 24674784768, Int.ofNat 25478395060, Int.negSucc 27143161284, Int.ofNat 29449780425, Int.negSucc 31358599383, Int.ofNat 31290961138, Int.negSucc 27958360395,
    Int.ofNat 21210459422, Int.negSucc 12328917437, Int.ofNat 3522805914, Int.ofNat 3078748264, Int.negSucc 6354007455, Int.ofNat 6520759439, Int.negSucc 4780142590, Int.ofNat 2568753617,
    Int.negSucc 897188339, Int.ofNat 86369983, Int.ofNat 75427012, Int.ofNat 20019054, Int.negSucc 91384534, Int.ofNat 62707226, Int.ofNat 8758366, Int.negSucc 49113598,
    Int.ofNat 38384033, Int.negSucc 3403518, Int.negSucc 19949598, Int.ofNat 19362176, Int.negSucc 4823409, Int.negSucc 7027652, Int.ofNat 8561223, Int.negSucc 3329708,
    Int.negSucc 2012869, Int.ofNat 3013920, Int.negSucc 1339947, Int.negSucc 714116, Int.ofNat 970732, Int.negSucc 43039, Int.negSucc 597408, Int.ofNat 742019,
    Int.ofNat 141174, Int.negSucc 543986, Int.ofNat 569284, Int.negSucc 307663, Int.negSucc 373823, Int.ofNat 283121, Int.negSucc 183290, Int.ofNat 45443,
    Int.ofNat 233548, Int.negSucc 33033, Int.negSucc 231311, Int.negSucc 107236, Int.ofNat 124332, Int.ofNat 260489, Int.ofNat 219471, Int.negSucc 28322,
    Int.negSucc 234705, Int.negSucc 137212, Int.negSucc 26279, Int.negSucc 53085, Int.ofNat 51441, Int.ofNat 157460, Int.ofNat 64061, Int.negSucc 18973,
    Int.negSucc 31335, Int.negSucc 54211, Int.negSucc 26104, Int.ofNat 12563, Int.ofNat 5832, Int.ofNat 4328, Int.ofNat 4879, Int.negSucc 549,
    Int.ofNat 351, Int.ofNat 213, Int.negSucc 209, Int.ofNat 106, Int.negSucc 33, Int.ofNat 4, Int.ofNat 2, Int.negSucc 2
],
  [
    Int.negSucc 9728408242, Int.ofNat 19897029627, Int.negSucc 20337189236, Int.ofNat 18733804615, Int.negSucc 13309966280, Int.ofNat 3911364720, Int.ofNat 7545249671, Int.negSucc 17824946248,
    Int.ofNat 23879357037, Int.negSucc 24255477952, Int.ofNat 19645584691, Int.negSucc 12373463013, Int.ofNat 5192351552, Int.negSucc 101580377, Int.negSucc 2251814977, Int.ofNat 2419825361,
    Int.negSucc 1516068560, Int.ofNat 536466848, Int.ofNat 16954101, Int.negSucc 128430075, Int.ofNat 27657305, Int.ofNat 67134449, Int.negSucc 71381118, Int.ofNat 18056322,
    Int.ofNat 28527833, Int.negSucc 35172989, Int.ofNat 13159917, Int.ofNat 9761084, Int.negSucc 16142303, Int.ofNat 8002706, Int.ofNat 2531682, Int.negSucc 6954429,
    Int.ofNat 4245634, Int.ofNat 163131, Int.negSucc 2654132, Int.ofNat 1923650, Int.negSucc 116709, Int.negSucc 819140, Int.ofNat 799733, Int.ofNat 162643,
    Int.negSucc 376218, Int.ofNat 254698, Int.ofNat 83897, Int.negSucc 509221, Int.ofNat 100563, Int.ofNat 49811, Int.negSucc 199305, Int.ofNat 257193,
    Int.ofNat 91616, Int.negSucc 149029, Int.negSucc 132664, Int.negSucc 28197, Int.ofNat 162428, Int.ofNat 314790, Int.ofNat 117599, Int.negSucc 179872,
    Int.negSucc 164824, Int.negSucc 92177, Int.negSucc 90923, Int.ofNat 33650, Int.ofNat 122581, Int.ofNat 80197, Int.ofNat 51260, Int.negSucc 6103,
    Int.negSucc 74009, Int.negSucc 41644, Int.ofNat 1361, Int.ofNat 2562, Int.ofNat 8624, Int.ofNat 6515, Int.ofNat 211, Int.ofNat 765,
    Int.ofNat 121, Int.negSucc 136, Int.ofNat 56, Int.negSucc 2, Int.negSucc 12, Int.ofNat 10, Int.negSucc 4, Int.ofNat 1
],
  [
    Int.negSucc 15675860742, Int.ofNat 32029659161, Int.negSucc 33767829485, Int.ofNat 35693574272, Int.negSucc 36486048818, Int.ofNat 34737015114, Int.negSucc 29542021512, Int.ofNat 21062605619,
    Int.negSucc 10707742642, Int.ofNat 714358200, Int.ofNat 6725238807, Int.negSucc 10356070425, Int.ofNat 10290811132, Int.negSucc 7780573183, Int.ofNat 4503667535, Int.negSucc 1805231630,
    Int.ofNat 273993618, Int.ofNat 214615887, Int.negSucc 142565612, Int.negSucc 35307020, Int.ofNat 98889907, Int.negSucc 48513674, Int.negSucc 22375532, Int.ofNat 47965746,
    Int.negSucc 26291946, Int.negSucc 6319819, Int.ofNat 20774842, Int.negSucc 13602068, Int.negSucc 792444, Int.ofNat 8352581, Int.negSucc 6559745, Int.ofNat 338187,
    Int.ofNat 3368511, Int.negSucc 3236446, Int.ofNat 700703, Int.ofNat 1266308, Int.negSucc 1482865, Int.ofNat 834005, Int.ofNat 230029, Int.negSucc 425924,
    Int.ofNat 430495, Int.negSucc 219620, Int.negSucc 80108, Int.negSucc 73280, Int.negSucc 160995, Int.ofNat 77070, Int.negSucc 12970, Int.ofNat 101134,
    Int.ofNat 80661, Int.negSucc 115189, Int.negSucc 157750, Int.ofNat 44912, Int.ofNat 299267, Int.ofNat 239749, Int.negSucc 31584, Int.negSucc 162491,
    Int.negSucc 192340, Int.negSucc 106987, Int.ofNat 39516, Int.ofNat 43284, Int.ofNat 65781, Int.ofNat 131812, Int.ofNat 26169, Int.negSucc 77047,
    Int.negSucc 41971, Int.negSucc 23258, Int.negSucc 10304, Int.ofNat 17754, Int.ofNat 6427, Int.ofNat 646, Int.ofNat 3553, Int.negSucc 1276,
    Int.ofNat 312, Int.ofNat 190, Int.negSucc 281, Int.ofNat 204, Int.negSucc 111, Int.ofNat 51, Int.negSucc 19, Int.ofNat 6
],
  [
    Int.ofNat 610492992, Int.negSucc 1612017651, Int.ofNat 1975930070, Int.negSucc 507527940, Int.negSucc 4165624764, Int.ofNat 11726943466, Int.negSucc 19967356815, Int.ofNat 25794260891,
    Int.negSucc 26837241796, Int.ofNat 22663879680, Int.negSucc 14923653222, Int.ofNat 6417506481, Int.ofNat 279082754, Int.negSucc 3854036730, Int.ofNat 4486955924, Int.negSucc 3333490035,
    Int.ofNat 1716550845, Int.negSucc 510180984, Int.negSucc 36176892, Int.ofNat 109071135, Int.negSucc 12125772, Int.negSucc 53764537, Int.ofNat 44462570, Int.negSucc 3388756,
    Int.negSucc 21068843, Int.ofNat 17518098, Int.negSucc 1921422, Int.negSucc 7847232, Int.ofNat 6571738, Int.negSucc 713677, Int.negSucc 3266437, Int.ofNat 2667887,
    Int.negSucc 369562, Int.negSucc 1315668, Int.ofNat 1277175, Int.negSucc 365548, Int.negSucc 143320, Int.ofNat 452625, Int.negSucc 176767, Int.ofNat 232213,
    Int.negSucc 169451, Int.negSucc 31700, Int.ofNat 6744, Int.negSucc 344132, Int.ofNat 124013, Int.ofNat 47068, Int.negSucc 63027, Int.ofNat 184055,
    Int.negSucc 9251, Int.negSucc 217823, Int.negSucc 42546, Int.ofNat 214458, Int.ofNat 271738, Int.ofNat 136581, Int.negSucc 91388, Int.negSucc 264494,
    Int.negSucc 129158, Int.ofNat 25951, Int.negSucc 34356, Int.ofNat 53454, Int.ofNat 174849, Int.ofNat 45681, Int.negSucc 40700, Int.negSucc 25123,
    Int.negSucc 60551, Int.negSucc 27298, Int.ofNat 24876, Int.ofNat 3702, Int.ofNat 3102, Int.ofNat 7090, Int.negSucc 2960, Int.ofNat 976,
    Int.ofNat 313, Int.negSucc 595, Int.ofNat 431, Int.negSucc 222, Int.ofNat 91, Int.negSucc 30, Int.ofNat 8, Int.negSucc 1
],
  [
    Int.ofNat 10846728645, Int.negSucc 22324006539, Int.ofNat 23730589167, Int.negSucc 24675095848, Int.ofNat 23729096912, Int.negSucc 19959686761, Int.ofNat 13437065454, Int.negSucc 5322216714,
    Int.negSucc 2537156127, Int.ofNat 8331423467, Int.negSucc 10996952580, Int.ofNat 10569120073, Int.negSucc 8031248265, Int.ofNat 4779475772, Int.negSucc 2005923998, Int.ofNat 309290194,
    Int.ofNat 336771702, Int.negSucc 329940122, Int.ofNat 114182359, Int.ofNat 38884072, Int.negSucc 65154949, Int.ofNat 23610355, Int.ofNat 14448769, Int.negSucc 20599763,
    Int.ofNat 7296764, Int.ofNat 4092589, Int.negSucc 4920553, Int.negSucc 98245, Int.ofNat 2842605, Int.negSucc 1597515, Int.negSucc 1374633, Int.ofNat 2144732,
    Int.negSucc 956437, Int.negSucc 734935, Int.ofNat 1212640, Int.negSucc 318604, Int.negSucc 293494, Int.ofNat 591422, Int.ofNat 46137, Int.negSucc 409082,
    Int.ofNat 220272, Int.negSucc 13935, Int.negSucc 500478, Int.ofNat 260122, Int.ofNat 29781, Int.negSucc 159811, Int.ofNat 266185, Int.negSucc 44290,
    Int.negSucc 155178, Int.negSucc 56177, Int.ofNat 74387, Int.ofNat 213740, Int.ofNat 265452, Int.ofNat 37471, Int.negSucc 254631, Int.negSucc 169816,
    Int.negSucc 34938, Int.negSucc 80487, Int.ofNat 59508, Int.ofNat 165440, Int.ofNat 41967, Int.ofNat 25244, Int.ofNat 11455, Int.negSucc 95667,
    Int.negSucc 48098, Int.ofNat 24806, Int.negSucc 1107, Int.ofNat 6094, Int.ofNat 11782, Int.negSucc 3972, Int.ofNat 971, Int.ofNat 987,
    Int.negSucc 1082, Int.ofNat 553, Int.negSucc 149, Int.negSucc 16, Int.ofNat 44, Int.negSucc 30, Int.ofNat 14, Int.negSucc 5
],
  [
    Int.ofNat 3238934148, Int.negSucc 6370716025, Int.ofNat 6408518351, Int.negSucc 7352452246, Int.ofNat 9652945366, Int.negSucc 12881015218, Int.ofNat 15748106826, Int.negSucc 16744269801,
    Int.ofNat 14991585356, Int.negSucc 10765320478, Int.ofNat 5367559177, Int.negSucc 458479590, Int.negSucc 2726666074, Int.ofNat 3836323330, Int.negSucc 3345886149, Int.ofNat 2127809686,
    Int.negSucc 957225038, Int.ofNat 228503406, Int.ofNat 47489821, Int.negSucc 59728192, Int.ofNat 2815515, Int.ofNat 25842826, Int.negSucc 18283539, Int.ofNat 2514924,
    Int.ofNat 3361665, Int.negSucc 724230, Int.negSucc 1783867, Int.negSucc 92078, Int.ofNat 2870885, Int.negSucc 3377428, Int.ofNat 551558, Int.ofNat 2147259,
    Int.negSucc 2695182, Int.ofNat 1008322, Int.ofNat 1213490, Int.negSucc 1715345, Int.ofNat 1123410, Int.ofNat 300938, Int.negSucc 905333, Int.ofNat 642980,
    Int.negSucc 243193, Int.negSucc 356115, Int.ofNat 157933, Int.negSucc 16890, Int.negSucc 51338, Int.ofNat 142406, Int.ofNat 89597, Int.negSucc 156527,
    Int.negSucc 32615, Int.negSucc 88212, Int.ofNat 121538, Int.ofNat 330770, Int.ofNat 171151, Int.negSucc 163712, Int.negSucc 200990, Int.negSucc 136190,
    Int.negSucc 104268, Int.ofNat 89946, Int.ofNat 111053, Int.ofNat 11715, Int.ofNat 111268, Int.ofNat 53813, Int.negSucc 121128, Int.negSucc 53796,
    Int.ofNat 11166, Int.negSucc 16436, Int.ofNat 15547, Int.ofNat 15792, Int.negSucc 5958, Int.ofNat 3099, Int.ofNat 682, Int.negSucc 1473,
    Int.ofNat 910, Int.negSucc 313, Int.ofNat 20, Int.ofNat 52, Int.negSucc 41, Int.ofNat 20, Int.negSucc 7, Int.ofNat 2
]
]

private def st_LHA_ccc5_p4 : List (List Int) := [
  [
    Int.negSucc 3073375369, Int.ofNat 6564715033, Int.negSucc 7457840376, Int.ofNat 7955952963, Int.negSucc 7190990415, Int.ofNat 4817238106, Int.negSucc 1245549366, Int.negSucc 2527101029,
    Int.ofNat 5387668244, Int.negSucc 6607902880, Int.ofNat 6121575890, Int.negSucc 4460140904, Int.ofNat 2432762166, Int.negSucc 743733407, Int.negSucc 250967781, Int.ofNat 572669712,
    Int.negSucc 472262009, Int.ofNat 236853927, Int.negSucc 52178005, Int.negSucc 26602262, Int.ofNat 30886682, Int.negSucc 11427641, Int.negSucc 1349657, Int.ofNat 3307520,
    Int.negSucc 2011043, Int.ofNat 2243420, Int.negSucc 3581664, Int.ofNat 2839760, Int.negSucc 260822, Int.negSucc 2497357, Int.ofNat 2766106, Int.negSucc 931934,
    Int.negSucc 1372090, Int.ofNat 2355504, Int.negSucc 1289055, Int.negSucc 246161, Int.ofNat 1652348, Int.negSucc 1545262, Int.ofNat 691464, Int.ofNat 242410,
    Int.negSucc 1078148, Int.ofNat 793638, Int.negSucc 529050, Int.ofNat 16482, Int.ofNat 489931, Int.negSucc 290059, Int.ofNat 218432, Int.negSucc 124307,
    Int.negSucc 246795, Int.ofNat 26191, Int.ofNat 339457, Int.ofNat 257696, Int.negSucc 51380, Int.negSucc 175814, Int.negSucc 223644, Int.negSucc 134230,
    Int.ofNat 103338, Int.ofNat 42663, Int.negSucc 5112, Int.ofNat 179786, Int.ofNat 70923, Int.negSucc 109856, Int.negSucc 34336, Int.negSucc 25314,
    Int.negSucc 37948, Int.ofNat 30041, Int.ofNat 15103, Int.negSucc 6009, Int.ofNat 7178, Int.negSucc 1207, Int.negSucc 1128, Int.ofNat 1150,
    Int.negSucc 611, Int.ofNat 217, Int.negSucc 55, Int.ofNat 14, Int.negSucc 8, Int.ofNat 6, Int.negSucc 3, Int.ofNat 1
],
  [
    Int.negSucc 809104274, Int.ofNat 1584059071, Int.negSucc 1534082220, Int.ofNat 1575932474, Int.negSucc 1757627476, Int.ofNat 1990908073, Int.negSucc 2074773680, Int.ofNat 1818524956,
    Int.negSucc 1172238996, Int.ofNat 280187501, Int.ofNat 587910179, Int.negSucc 1173508296, Int.ofNat 1354211569, Int.negSucc 1178478983, Int.ofNat 811587664, Int.negSucc 433548084,
    Int.ofNat 160678556, Int.negSucc 20386153, Int.negSucc 21306396, Int.ofNat 16221333, Int.negSucc 1886253, Int.negSucc 6514792, Int.ofNat 8157959, Int.negSucc 6509761,
    Int.ofNat 3533348, Int.negSucc 382703, Int.negSucc 2288940, Int.ofNat 3147826, Int.negSucc 2368376, Int.ofNat 418945, Int.ofNat 937786, Int.negSucc 1278190,
    Int.ofNat 639193, Int.ofNat 338585, Int.negSucc 565609, Int.ofNat 625346, Int.ofNat 77398, Int.negSucc 444179, Int.ofNat 538630, Int.negSucc 577980,
    Int.negSucc 139862, Int.ofNat 329559, Int.negSucc 592494, Int.ofNat 615807, Int.ofNat 60890, Int.negSucc 239685, Int.ofNat 357286, Int.negSucc 418142,
    Int.negSucc 122999, Int.ofNat 265005, Int.ofNat 256919, Int.ofNat 83362, Int.negSucc 97437, Int.negSucc 263376, Int.negSucc 172120, Int.ofNat 53922,
    Int.negSucc 6133, Int.ofNat 23889, Int.ofNat 193933, Int.ofNat 55104, Int.negSucc 52958, Int.ofNat 2314, Int.negSucc 71939, Int.negSucc 60473,
    Int.ofNat 38250, Int.ofNat 12443, Int.negSucc 2933, Int.ofNat 10693, Int.negSucc 2265, Int.negSucc 886, Int.ofNat 953, Int.negSucc 386,
    Int.ofNat 85, Int.negSucc 70, Int.ofNat 113, Int.negSucc 110, Int.ofNat 75, Int.negSucc 40, Int.ofNat 17, Int.negSucc 6
],
  [
    Int.negSucc 1951054850, Int.ofNat 4143639965, Int.negSucc 4690038240, Int.ofNat 5102867302, Int.negSucc 4914654616, Int.ofNat 3881445766, Int.negSucc 2119736165, Int.ofNat 67145467,
    Int.ofNat 1714258305, Int.negSucc 2780330559, Int.ofNat 2977867849, Int.negSucc 2466010402, Int.ofNat 1600620466, Int.negSucc 752497000, Int.ofNat 161969880, Int.ofNat 113799071,
    Int.negSucc 156110758, Int.ofNat 94893273, Int.negSucc 30111010, Int.ofNat 1090225, Int.negSucc 299335, Int.ofNat 5506074, Int.negSucc 4132510, Int.negSucc 2537748,
    Int.ofNat 6951236, Int.negSucc 5667687, Int.ofNat 588441, Int.ofNat 3227101, Int.negSucc 3693773, Int.ofNat 1489061, Int.ofNat 581562, Int.negSucc 985727,
    Int.ofNat 278886, Int.ofNat 658841, Int.negSucc 370442, Int.negSucc 234663, Int.ofNat 940064, Int.negSucc 923460, Int.ofNat 176518, Int.ofNat 261857,
    Int.negSucc 765199, Int.ofNat 518966, Int.negSucc 159946, Int.ofNat 82010, Int.ofNat 283844, Int.negSucc 151883, Int.ofNat 75562, Int.negSucc 213752,
    Int.negSucc 31637, Int.ofNat 170394, Int.ofNat 246705, Int.ofNat 5936, Int.negSucc 259661, Int.negSucc 207132, Int.negSucc 51511, Int.negSucc 26957,
    Int.ofNat 85654, Int.ofNat 159418, Int.ofNat 18996, Int.ofNat 24781, Int.ofNat 49091, Int.negSucc 107531, Int.negSucc 83095, Int.ofNat 34106,
    Int.ofNat 9345, Int.ofNat 1118, Int.ofNat 13643, Int.negSucc 551, Int.negSucc 2000, Int.ofNat 427, Int.ofNat 893, Int.negSucc 898,
    Int.ofNat 238, Int.ofNat 257, Int.negSucc 374, Int.ofNat 280, Int.negSucc 153, Int.ofNat 67, Int.negSucc 24, Int.ofNat 7
],
  [
    Int.negSucc 3327717771, Int.ofNat 6122327091, Int.negSucc 5018997206, Int.ofNat 4467907694, Int.negSucc 5372926569, Int.ofNat 7698927556, Int.negSucc 10372506977, Int.ofNat 11880039557,
    Int.negSucc 11153324394, Int.ofNat 8178901979, Int.negSucc 3968252607, Int.negSucc 28448580, Int.ofNat 2667373734, Int.negSucc 3569751955, Int.ofNat 3105511844, Int.negSucc 2015024639,
    Int.ofNat 966948256, Int.negSucc 300179965, Int.ofNat 23213667, Int.ofNat 24725090, Int.negSucc 4744831, Int.negSucc 5204742, Int.negSucc 1275848, Int.ofNat 5599469,
    Int.negSucc 725333, Int.negSucc 6722519, Int.ofNat 7888715, Int.negSucc 2388720, Int.negSucc 3801945, Int.ofNat 5547546, Int.negSucc 2604148, Int.negSucc 1043737,
    Int.ofNat 2472688, Int.negSucc 1090087, Int.negSucc 739999, Int.ofNat 1454878, Int.negSucc 539343, Int.negSucc 826039, Int.ofNat 1270877, Int.negSucc 937673,
    Int.negSucc 245355, Int.ofNat 887654, Int.negSucc 816689, Int.ofNat 522637, Int.ofNat 321974, Int.negSucc 485624, Int.ofNat 289195, Int.negSucc 203319,
    Int.negSucc 129275, Int.ofNat 376713, Int.ofNat 129504, Int.negSucc 250633, Int.negSucc 229967, Int.negSucc 142916, Int.negSucc 49121, Int.ofNat 138436,
    Int.ofNat 108230, Int.negSucc 17362, Int.ofNat 103847, Int.ofNat 85699, Int.negSucc 125179, Int.negSucc 85749, Int.ofNat 13887, Int.negSucc 5070,
    Int.ofNat 11719, Int.ofNat 16697, Int.ofNat 148, Int.negSucc 1134, Int.negSucc 1043, Int.ofNat 2048, Int.negSucc 1326, Int.ofNat 40,
    Int.ofNat 655, Int.negSucc 664, Int.ofNat 400, Int.negSucc 169, Int.ofNat 49, Int.negSucc 6, Int.negSucc 2, Int.ofNat 2
],
  [
    Int.ofNat 4314404379, Int.negSucc 8683544403, Int.ofNat 8777932988, Int.negSucc 8690483474, Int.ofNat 8063851692, Int.negSucc 6517388405, Int.ofNat 3870300291, Int.negSucc 352490552,
    Int.negSucc 3356988299, Int.ofNat 6353538354, Int.negSucc 7896202703, Int.ofNat 7747540046, Int.negSucc 6258980644, Int.ofNat 4162054474, Int.negSucc 2203663235, Int.ofNat 842434184,
    Int.negSucc 155287989, Int.negSucc 51414837, Int.ofNat 41305690, Int.ofNat 1092748, Int.negSucc 12377455, Int.ofNat 3521134, Int.ofNat 1089277, Int.ofNat 3118030,
    Int.negSucc 6738578, Int.ofNat 2837267, Int.ofNat 5055093, Int.negSucc 8903581, Int.ofNat 5501586, Int.ofNat 1495185, Int.negSucc 5743812, Int.ofNat 4817016,
    Int.negSucc 582253, Int.negSucc 2555521, Int.ofNat 2847303, Int.negSucc 826394, Int.negSucc 1150451, Int.ofNat 1414790, Int.negSucc 675454, Int.negSucc 600079,
    Int.ofNat 907212, Int.negSucc 382857, Int.negSucc 53699, Int.ofNat 625242, Int.negSucc 376399, Int.negSucc 55093, Int.ofNat 156753, Int.negSucc 238269,
    Int.ofNat 226576, Int.ofNat 258256, Int.negSucc 223680, Int.negSucc 236886, Int.negSucc 179144, Int.negSucc 87540, Int.ofNat 131605, Int.ofNat 67958,
    Int.negSucc 5516, Int.ofNat 150963, Int.ofNat 75896, Int.negSucc 95747, Int.negSucc 57776, Int.negSucc 38980, Int.negSucc 21382, Int.ofNat 31156,
    Int.ofNat 8923, Int.ofNat 5476, Int.ofNat 4358, Int.negSucc 8210, Int.ofNat 5572, Int.negSucc 937, Int.negSucc 2106, Int.ofNat 2488,
    Int.negSucc 1446, Int.ofNat 401, Int.ofNat 116, Int.negSucc 219, Int.ofNat 158, Int.negSucc 81, Int.ofNat 33, Int.negSucc 11
],
  [
    Int.ofNat 4222848145, Int.negSucc 8098858784, Int.ofNat 7412198536, Int.negSucc 7184165133, Int.ofNat 8052118418, Int.negSucc 9962609609, Int.ofNat 12085809539, Int.negSucc 13239288534,
    Int.ofNat 12550945431, Int.negSucc 9945795713, Int.ofNat 6173284602, Int.negSucc 2394317036, Int.negSucc 395226628, Int.ofNat 1766831082, Int.negSucc 1907440234, Int.ofNat 1363019018,
    Int.negSucc 689867929, Int.ofNat 217385247, Int.negSucc 10408529, Int.negSucc 25291871, Int.ofNat 6305046, Int.ofNat 4629746, Int.negSucc 1685471, Int.negSucc 812791,
    Int.negSucc 3627809, Int.ofNat 8578190, Int.negSucc 6981806, Int.negSucc 633693, Int.ofNat 7525122, Int.negSucc 7958836, Int.ofNat 3002045, Int.ofNat 2974957,
    Int.negSucc 4973860, Int.ofNat 3102831, Int.ofNat 234993, Int.negSucc 2265481, Int.ofNat 1650741, Int.negSucc 289077, Int.negSucc 982343, Int.ofNat 973788,
    Int.negSucc 47792, Int.negSucc 430774, Int.ofNat 747388, Int.negSucc 319193, Int.negSucc 236622, Int.ofNat 327577, Int.negSucc 271201, Int.ofNat 188671,
    Int.ofNat 254062, Int.negSucc 131152, Int.negSucc 212122, Int.negSucc 200171, Int.negSucc 131001, Int.ofNat 67409, Int.ofNat 47084, Int.ofNat 60802,
    Int.ofNat 148415, Int.ofNat 31253, Int.negSucc 22829, Int.negSucc 19805, Int.negSucc 100929, Int.negSucc 30776, Int.ofNat 38262, Int.negSucc 3300,
    Int.ofNat 21349, Int.ofNat 6171, Int.negSucc 16808, Int.ofNat 12407, Int.negSucc 2732, Int.negSucc 3995, Int.ofNat 5028, Int.negSucc 2899,
    Int.ofNat 702, Int.ofNat 370, Int.negSucc 547, Int.ofNat 377, Int.negSucc 189, Int.ofNat 76, Int.negSucc 25, Int.ofNat 7
],
  [
    Int.negSucc 3937453672, Int.ofNat 7904261470, Int.negSucc 7912803079, Int.ofNat 7689321306, Int.negSucc 6972347076, Int.ofNat 5574722993, Int.negSucc 3509831650, Int.ofNat 1053491792,
    Int.ofNat 1313154927, Int.negSucc 3075494658, Int.ofNat 3895405961, Int.negSucc 3748609662, Int.ofNat 2913811017, Int.negSucc 1824240094, Int.ofNat 869577576, Int.negSucc 256954134,
    Int.negSucc 11102653, Int.ofNat 57727688, Int.negSucc 23628318, Int.negSucc 5943690, Int.ofNat 10422395, Int.negSucc 4470685, Int.ofNat 2046784, Int.negSucc 4280712,
    Int.ofNat 4224605, Int.ofNat 882951, Int.negSucc 7098318, Int.ofNat 8770050, Int.negSucc 4030983, Int.negSucc 2661220, Int.ofNat 6761457, Int.negSucc 5484548,
    Int.ofNat 1312239, Int.ofNat 2355516, Int.negSucc 3468908, Int.ofNat 1897477, Int.negSucc 163037, Int.negSucc 978685, Int.ofNat 814925, Int.negSucc 122478,
    Int.negSucc 3239, Int.ofNat 72527, Int.ofNat 315408, Int.negSucc 402677, Int.ofNat 39627, Int.ofNat 147655, Int.negSucc 281072, Int.ofNat 401642,
    Int.ofNat 56073, Int.negSucc 147798, Int.negSucc 247890, Int.negSucc 177534, Int.negSucc 1714, Int.ofNat 32770, Int.ofNat 145033, Int.ofNat 120569,
    Int.negSucc 28439, Int.ofNat 63648, Int.ofNat 20012, Int.negSucc 149740, Int.negSucc 34705, Int.ofNat 26595, Int.negSucc 15490, Int.ofNat 43817,
    Int.ofNat 3924, Int.negSucc 23042, Int.ofNat 19911, Int.negSucc 6494, Int.negSucc 4593, Int.ofNat 7244, Int.negSucc 4481, Int.ofNat 1183,
    Int.ofNat 504, Int.negSucc 800, Int.ofNat 543, Int.negSucc 259, Int.ofNat 95, Int.negSucc 27, Int.ofNat 5, Int.negSucc 0
],
  [
    Int.negSucc 2023793483, Int.ofNat 4105206916, Int.negSucc 4310506708, Int.ofNat 4706562259, Int.negSucc 5235645398, Int.ofNat 5675882686, Int.negSucc 5705039478, Int.ofNat 5069261885,
    Int.negSucc 3752238016, Int.ofNat 2024655999, Int.negSucc 335230869, Int.negSucc 897111802, Int.ofNat 1463666009, Int.negSucc 1424695584, Int.ofNat 1027708091, Int.negSucc 557049586,
    Int.ofNat 204747000, Int.negSucc 27043497, Int.negSucc 20534885, Int.ofNat 12275654, Int.negSucc 58303, Int.negSucc 1455837, Int.negSucc 1043366, Int.negSucc 244235,
    Int.ofNat 4729372, Int.negSucc 6948062, Int.ofNat 4015326, Int.ofNat 1919367, Int.negSucc 5816131, Int.ofNat 5309981, Int.negSucc 1202863, Int.negSucc 2691485,
    Int.ofNat 4090520, Int.negSucc 2640395, Int.negSucc 78731, Int.ofNat 1779259, Int.negSucc 2289249, Int.ofNat 1261564, Int.negSucc 94994, Int.negSucc 595442,
    Int.ofNat 1089717, Int.negSucc 669958, Int.ofNat 404917, Int.negSucc 143391, Int.negSucc 387500, Int.ofNat 326646, Int.negSucc 205045, Int.ofNat 336535,
    Int.ofNat 107585, Int.negSucc 307200, Int.negSucc 242643, Int.negSucc 24718, Int.ofNat 21041, Int.ofNat 188753, Int.ofNat 93826, Int.negSucc 62736,
    Int.ofNat 132756, Int.ofNat 38678, Int.negSucc 163615, Int.negSucc 25311, Int.negSucc 13804, Int.negSucc 24659, Int.ofNat 73501, Int.negSucc 7296,
    Int.negSucc 23043, Int.ofNat 29230, Int.negSucc 15523, Int.negSucc 2083, Int.ofNat 9490, Int.negSucc 7450, Int.ofNat 2799, Int.ofNat 209,
    Int.negSucc 1080, Int.ofNat 868, Int.negSucc 459, Int.ofNat 186, Int.negSucc 60, Int.ofNat 16, Int.negSucc 3, Int.ofNat 0
]
]

private def st_LHA_ccc5_p5 : List (List Int) := [
  [
    Int.negSucc 96015509, Int.negSucc 297201692, Int.ofNat 1362797636, Int.negSucc 2062341607, Int.ofNat 1528616457, Int.ofNat 452754880, Int.negSucc 3269953272, Int.ofNat 5804663907,
    Int.negSucc 7035351789, Int.ofNat 6549299173, Int.negSucc 4687882716, Int.ofNat 2286480256, Int.negSucc 214572162, Int.negSucc 1008869974, Int.ofNat 1340081285, Int.negSucc 1078724068,
    Int.ofNat 617671167, Int.negSucc 238384083, Int.ofNat 39569951, Int.ofNat 16129997, Int.negSucc 9814509, Int.negSucc 965748, Int.negSucc 28931, Int.ofNat 4963185,
    Int.negSucc 5021134, Int.negSucc 61782, Int.ofNat 4748121, Int.negSucc 5122876, Int.ofNat 2019678, Int.ofNat 1547486, Int.negSucc 2608042, Int.ofNat 1575490,
    Int.ofNat 334260, Int.negSucc 1494949, Int.ofNat 1135613, Int.negSucc 380991, Int.negSucc 797092, Int.ofNat 1176812, Int.negSucc 876211, Int.ofNat 458732,
    Int.ofNat 530523, Int.negSucc 851778, Int.ofNat 762528, Int.negSucc 583297, Int.negSucc 192640, Int.ofNat 510723, Int.negSucc 335770, Int.ofNat 353467,
    Int.negSucc 99638, Int.negSucc 303704, Int.negSucc 22454, Int.ofNat 15524, Int.ofNat 175347, Int.ofNat 70737, Int.negSucc 40582, Int.ofNat 168116,
    Int.ofNat 19943, Int.negSucc 132054, Int.negSucc 5721, Int.negSucc 76883, Int.negSucc 24551, Int.ofNat 97392, Int.negSucc 26229, Int.negSucc 9007,
    Int.ofNat 35025, Int.negSucc 30288, Int.ofNat 6508, Int.ofNat 9814, Int.negSucc 11676, Int.ofNat 6253, Int.negSucc 1101, Int.negSucc 1177,
    Int.ofNat 1373, Int.negSucc 867, Int.ofNat 405, Int.negSucc 153, Int.ofNat 48, Int.negSucc 13, Int.ofNat 3, Int.negSucc 0
],
  [
    Int.ofNat 3135915392, Int.negSucc 5914786069, Int.ofNat 5133449777, Int.negSucc 4566322242, Int.ofNat 4682640265, Int.negSucc 5373730286, Int.ofNat 5964716602, Int.negSucc 5647003772,
    Int.ofNat 4024548331, Int.negSucc 1397794362, Int.negSucc 1393695285, Int.ofNat 3440924771, Int.negSucc 4229919290, Int.ofNat 3827822130, Int.negSucc 2731678951, Int.ofNat 1535549504,
    Int.negSucc 642600131, Int.ofNat 164500559, Int.negSucc 2503, Int.negSucc 15801479, Int.ofNat 613007, Int.ofNat 2998925, Int.ofNat 1178672, Int.negSucc 2067500,
    Int.negSucc 1532962, Int.ofNat 4281347, Int.negSucc 2864402, Int.negSucc 445534, Int.ofNat 2513552, Int.negSucc 1795006, Int.ofNat 70431, Int.ofNat 810270,
    Int.negSucc 576883, Int.negSucc 337232, Int.ofNat 457490, Int.negSucc 205581, Int.negSucc 247347, Int.ofNat 504454, Int.negSucc 196774, Int.ofNat 86923,
    Int.ofNat 103497, Int.negSucc 228448, Int.ofNat 114261, Int.negSucc 196766, Int.ofNat 80263, Int.ofNat 104151, Int.negSucc 104024, Int.ofNat 26935,
    Int.negSucc 119157, Int.negSucc 29169, Int.ofNat 5119, Int.ofNat 125810, Int.ofNat 58091, Int.ofNat 30143, Int.ofNat 171331, Int.negSucc 32458,
    Int.negSucc 67904, Int.ofNat 20878, Int.negSucc 144927, Int.negSucc 16415, Int.ofNat 103353, Int.negSucc 47293, Int.ofNat 21730, Int.ofNat 33401,
    Int.negSucc 49221, Int.ofNat 21528, Int.ofNat 7691, Int.negSucc 17096, Int.ofNat 11514, Int.negSucc 3134, Int.negSucc 1466, Int.ofNat 2268,
    Int.negSucc 1488, Int.ofNat 653, Int.negSucc 195, Int.ofNat 27, Int.ofNat 10, Int.negSucc 10, Int.ofNat 4, Int.negSucc 1
],
  [
    Int.ofNat 501690354, Int.negSucc 996889934, Int.ofNat 1023551488, Int.negSucc 1201953094, Int.ofNat 1664048013, Int.negSucc 2471734439, Int.ofNat 3542251070, Int.negSucc 4632364384,
    Int.ofNat 5409132470, Int.negSucc 5589256635, Int.ofNat 5074305006, Int.negSucc 4004770852, Int.ofNat 2695213631, Int.negSucc 1490301259, Int.ofNat 621942616, Int.negSucc 145870504,
    Int.negSucc 27051090, Int.ofNat 40941810, Int.negSucc 12831831, Int.negSucc 3053898, Int.ofNat 2380002, Int.ofNat 1709443, Int.negSucc 1220100, Int.negSucc 1612198,
    Int.ofNat 2776461, Int.negSucc 1005527, Int.negSucc 910045, Int.ofNat 1153221, Int.negSucc 71150, Int.negSucc 761389, Int.ofNat 167282, Int.ofNat 677976,
    Int.negSucc 1058688, Int.ofNat 303119, Int.ofNat 665963, Int.negSucc 910148, Int.ofNat 507773, Int.ofNat 306845, Int.negSucc 603924, Int.ofNat 356556,
    Int.ofNat 33865, Int.negSucc 353569, Int.ofNat 229399, Int.ofNat 20133, Int.negSucc 187027, Int.ofNat 176717, Int.negSucc 100902, Int.negSucc 167028,
    Int.ofNat 94941, Int.negSucc 45902, Int.ofNat 86353, Int.ofNat 79311, Int.ofNat 95465, Int.ofNat 154396, Int.negSucc 86222, Int.negSucc 2281,
    Int.ofNat 45625, Int.negSucc 191673, Int.negSucc 4564, Int.ofNat 78615, Int.negSucc 61977, Int.ofNat 71290, Int.ofNat 17483, Int.negSucc 69210,
    Int.ofNat 45505, Int.negSucc 281, Int.negSucc 23014, Int.ofNat 19861, Int.negSucc 7064, Int.negSucc 1684, Int.ofNat 3841, Int.negSucc 2642,
    Int.ofNat 1080, Int.negSucc 207, Int.negSucc 76, Int.ofNat 98, Int.negSucc 58, Int.ofNat 25, Int.negSucc 9, Int.ofNat 2
],
  [
    Int.negSucc 2817679977, Int.ofNat 5729189166, Int.negSucc 5945429411, Int.ofNat 6114464702, Int.negSucc 6034096796, Int.ofNat 5554765357, Int.negSucc 4647546715, Int.ofNat 3423263823,
    Int.negSucc 2097900204, Int.ofNat 914987427, Int.negSucc 61198428, Int.negSucc 392238039, Int.ofNat 496211142, Int.negSucc 382914083, Int.ofNat 199570130, Int.negSucc 51827935,
    Int.negSucc 20228838, Int.ofNat 30297753, Int.negSucc 13738732, Int.negSucc 708109, Int.ofNat 3817421, Int.ofNat 28119, Int.negSucc 3003528, Int.ofNat 2571825,
    Int.negSucc 410407, Int.negSucc 655631, Int.ofNat 222821, Int.ofNat 316141, Int.negSucc 42840, Int.negSucc 887007, Int.ofNat 1008603, Int.negSucc 187422,
    Int.negSucc 1138577, Int.ofNat 1558531, Int.negSucc 729573, Int.negSucc 624758, Int.ofNat 1624160, Int.negSucc 1311805, Int.ofNat 333121, Int.ofNat 700225,
    Int.negSucc 1177544, Int.ofNat 717825, Int.negSucc 162056, Int.negSucc 329460, Int.ofNat 502219, Int.negSucc 237517, Int.negSucc 55700, Int.negSucc 25708,
    Int.negSucc 110151, Int.ofNat 74694, Int.ofNat 136643, Int.ofNat 126281, Int.ofNat 112995, Int.negSucc 113153, Int.ofNat 57715, Int.ofNat 52139,
    Int.negSucc 204703, Int.ofNat 9019, Int.ofNat 19246, Int.negSucc 58838, Int.ofNat 131609, Int.negSucc 19215, Int.negSucc 79018, Int.ofNat 76200,
    Int.negSucc 19770, Int.negSucc 24495, Int.ofNat 30831, Int.negSucc 14899, Int.negSucc 111, Int.ofNat 5560, Int.negSucc 4552, Int.ofNat 2060,
    Int.negSucc 427, Int.negSucc 174, Int.ofNat 240, Int.negSucc 154, Int.ofNat 74, Int.negSucc 29, Int.ofNat 10, Int.negSucc 3
],
  [
    Int.negSucc 184409845, Int.ofNat 84607473, Int.ofNat 503422817, Int.negSucc 790160547, Int.ofNat 266021068, Int.ofNat 1101388573, Int.negSucc 2797293844, Int.ofNat 4044081619,
    Int.negSucc 4245307280, Int.ofNat 3306754650, Int.negSucc 1650718772, Int.negSucc 49598137, Int.ofNat 1227198742, Int.negSucc 1656187197, Int.ofNat 1464533091, Int.negSucc 970927694,
    Int.ofNat 480528873, Int.negSucc 158065644, Int.ofNat 17634773, Int.ofNat 9942515, Int.negSucc 16077, Int.negSucc 6742937, Int.ofNat 4024724, Int.ofNat 690158,
    Int.negSucc 1930869, Int.ofNat 942343, Int.negSucc 370040, Int.ofNat 1160969, Int.negSucc 1836070, Int.ofNat 986638, Int.ofNat 547765, Int.negSucc 1789703,
    Int.ofNat 1218563, Int.ofNat 211589, Int.negSucc 1309631, Int.ofNat 1387727, Int.negSucc 17002, Int.negSucc 1083015, Int.ofNat 1511636, Int.negSucc 985483,
    Int.negSucc 379551, Int.ofNat 1058950, Int.negSucc 1133881, Int.ofNat 656202, Int.ofNat 277019, Int.negSucc 663734, Int.ofNat 384302, Int.negSucc 251682,
    Int.negSucc 45254, Int.ofNat 192271, Int.ofNat 126823, Int.ofNat 44468, Int.negSucc 99495, Int.ofNat 125769, Int.ofNat 22058, Int.negSucc 194985,
    Int.ofNat 30617, Int.negSucc 61166, Int.negSucc 36031, Int.ofNat 183962, Int.negSucc 72922, Int.negSucc 64078, Int.ofNat 103028, Int.negSucc 53992,
    Int.negSucc 13340, Int.ofNat 40750, Int.negSucc 28252, Int.ofNat 6192, Int.ofNat 5949, Int.negSucc 7361, Int.ofNat 4335, Int.negSucc 1425,
    Int.negSucc 55, Int.ofNat 456, Int.negSucc 388, Int.ofNat 227, Int.negSucc 107, Int.ofNat 43, Int.negSucc 15, Int.ofNat 4
],
  [
    Int.ofNat 1426809421, Int.negSucc 2900082676, Int.ofNat 3038710189, Int.negSucc 3230515066, Int.ofNat 3333778141, Int.negSucc 3104901996, Int.ofNat 2311578690, Int.negSucc 903759068,
    Int.negSucc 882552948, Int.ofNat 2583125979, Int.negSucc 3711821496, Int.ofNat 3992954001, Int.negSucc 3480234743, Int.ofNat 2496665894, Int.negSucc 1450252161, Int.ofNat 643621901,
    Int.negSucc 182785136, Int.ofNat 5788157, Int.ofNat 18976999, Int.negSucc 1735464, Int.negSucc 6357205, Int.ofNat 1727279, Int.ofNat 4180435, Int.negSucc 4582440,
    Int.ofNat 2082698, Int.negSucc 321091, Int.ofNat 213368, Int.negSucc 151911, Int.negSucc 1255094, Int.ofNat 2468015, Int.negSucc 2565460, Int.ofNat 704136,
    Int.ofNat 1458028, Int.negSucc 2273900, Int.ofNat 1686858, Int.ofNat 56851, Int.negSucc 1067514, Int.ofNat 1046738, Int.negSucc 389432, Int.negSucc 502523,
    Int.ofNat 591158, Int.negSucc 144767, Int.negSucc 267989, Int.ofNat 516712, Int.negSucc 304833, Int.negSucc 226005, Int.ofNat 338045, Int.negSucc 137365,
    Int.negSucc 15996, Int.ofNat 127760, Int.negSucc 12910, Int.negSucc 67678, Int.ofNat 207745, Int.negSucc 41701, Int.negSucc 192732, Int.ofNat 73285,
    Int.negSucc 131362, Int.negSucc 15572, Int.ofNat 210338, Int.negSucc 120668, Int.negSucc 21986, Int.ofNat 109999, Int.negSucc 95850, Int.ofNat 15722,
    Int.ofNat 42231, Int.negSucc 45003, Int.ofNat 19591, Int.ofNat 2182, Int.negSucc 10009, Int.ofNat 8338, Int.negSucc 4014, Int.ofNat 791,
    Int.ofNat 608, Int.negSucc 819, Int.ofNat 581, Int.negSucc 312, Int.ofNat 138, Int.negSucc 52, Int.ofNat 17, Int.negSucc 5
],
  [
    Int.ofNat 1842764895, Int.negSucc 3073817406, Int.ofNat 1702063466, Int.negSucc 661698745, Int.ofNat 965269713, Int.negSucc 2885245293, Int.ofNat 5746999158, Int.negSucc 8291341150,
    Int.ofNat 9360859988, Int.negSucc 8491525171, Int.ofNat 6081790306, Int.negSucc 3098133283, Int.ofNat 544036906, Int.ofNat 984516339, Int.negSucc 1444310569, Int.ofNat 1191489366,
    Int.negSucc 688707815, Int.ofNat 268070928, Int.negSucc 47074507, Int.negSucc 13765765, Int.ofNat 5696211, Int.ofNat 7363440, Int.negSucc 6732440, Int.ofNat 126896,
    Int.ofNat 3139395, Int.negSucc 2470854, Int.ofNat 1088637, Int.negSucc 1407595, Int.ofNat 1760381, Int.negSucc 737452, Int.negSucc 1427976, Int.ofNat 3049363,
    Int.negSucc 2438860, Int.ofNat 426632, Int.ofNat 1592469, Int.negSucc 2246117, Int.ofNat 1323153, Int.negSucc 22215, Int.negSucc 818586, Int.ofNat 948172,
    Int.negSucc 383875, Int.negSucc 32226, Int.ofNat 78435, Int.negSucc 134052, Int.negSucc 39504, Int.ofNat 67468, Int.ofNat 273161, Int.negSucc 201794,
    Int.negSucc 16930, Int.negSucc 1851, Int.negSucc 50236, Int.ofNat 277272, Int.negSucc 118456, Int.negSucc 205166, Int.ofNat 139899, Int.negSucc 177076,
    Int.negSucc 14928, Int.ofNat 207415, Int.negSucc 145270, Int.ofNat 39584, Int.ofNat 89908, Int.negSucc 136150, Int.ofNat 61015, Int.ofNat 31476,
    Int.negSucc 61785, Int.ofNat 39484, Int.negSucc 6664, Int.negSucc 11665, Int.ofNat 13774, Int.negSucc 8160, Int.ofNat 2358, Int.ofNat 719,
    Int.negSucc 1446, Int.ofNat 1106, Int.negSucc 602, Int.ofNat 260, Int.negSucc 93, Int.ofNat 27, Int.negSucc 6, Int.ofNat 1
],
  [
    Int.negSucc 3901316899, Int.ofNat 7068972601, Int.negSucc 5424853513, Int.ofNat 4137386471, Int.negSucc 4260231845, Int.ofNat 5850794071, Int.negSucc 7872668665, Int.ofNat 8841521296,
    Int.negSucc 7755334739, Int.ofNat 4694460666, Int.negSucc 734027119, Int.negSucc 2703702217, Int.ofNat 4605348963, Int.negSucc 4772954487, Int.ofNat 3726993150, Int.negSucc 2270668475,
    Int.ofNat 1046531094, Int.negSucc 320055585, Int.ofNat 30877665, Int.ofNat 19927817, Int.negSucc 2710085, Int.negSucc 6001267, Int.negSucc 242275, Int.ofNat 5971180,
    Int.negSucc 5129526, Int.ofNat 1295943, Int.ofNat 760203, Int.negSucc 895662, Int.ofNat 1359858, Int.negSucc 2358021, Int.ofNat 2826130, Int.negSucc 1412186,
    Int.negSucc 1021175, Int.ofNat 2493776, Int.negSucc 2247653, Int.ofNat 587172, Int.ofNat 907326, Int.negSucc 1147410, Int.ofNat 664944, Int.ofNat 149007,
    Int.negSucc 476596, Int.ofNat 110514, Int.ofNat 88464, Int.negSucc 182162, Int.ofNat 150600, Int.ofNat 262651, Int.negSucc 247122, Int.negSucc 23522,
    Int.ofNat 48535, Int.negSucc 81843, Int.ofNat 291087, Int.negSucc 166810, Int.negSucc 217838, Int.ofNat 209694, Int.negSucc 197391, Int.negSucc 33164,
    Int.ofNat 173470, Int.negSucc 137317, Int.ofNat 116723, Int.ofNat 33504, Int.negSucc 166314, Int.ofNat 125301, Int.ofNat 1041, Int.negSucc 76395,
    Int.ofNat 69073, Int.negSucc 23484, Int.negSucc 12571, Int.ofNat 22437, Int.negSucc 14924, Int.ofNat 4419, Int.ofNat 1561, Int.negSucc 2847,
    Int.ofNat 1980, Int.negSucc 901, Int.ofNat 266, Int.negSucc 23, Int.negSucc 28, Int.ofNat 23, Int.negSucc 11, Int.ofNat 4
]
]

private def st_LHA_ccc5_p6 : List (List Int) := [
  [
    Int.ofNat 1358923580, Int.negSucc 2406993972, Int.ofNat 1703681480, Int.negSucc 1101173819, Int.ofNat 935391296, Int.negSucc 1076138116, Int.ofNat 990256105, Int.negSucc 135135697,
    Int.negSucc 1607854913, Int.ofNat 3784784030, Int.negSucc 5605854036, Int.ofNat 6396479874, Int.negSucc 5953005223, Int.ofNat 4594490044, Int.negSucc 2923027856, Int.ofNat 1487115374,
    Int.negSucc 559885892, Int.ofNat 121826159, Int.ofNat 6721303, Int.negSucc 11659501, Int.negSucc 320357, Int.ofNat 380080, Int.ofNat 3548741, Int.negSucc 3136261,
    Int.negSucc 549567, Int.ofNat 3141766, Int.negSucc 3075846, Int.ofNat 2102078, Int.negSucc 1344008, Int.ofNat 581334, Int.ofNat 785106, Int.negSucc 2316868,
    Int.ofNat 2658219, Int.negSucc 1424086, Int.negSucc 466355, Int.ofNat 1725268, Int.negSucc 1469873, Int.ofNat 440005, Int.ofNat 370186, Int.negSucc 569933,
    Int.ofNat 72063, Int.ofNat 257233, Int.negSucc 89644, Int.negSucc 108026, Int.ofNat 404264, Int.negSucc 345030, Int.negSucc 71909, Int.ofNat 253974,
    Int.negSucc 162642, Int.ofNat 255416, Int.negSucc 164993, Int.negSucc 218170, Int.ofNat 269539, Int.negSucc 213701, Int.negSucc 66551, Int.ofNat 134452,
    Int.negSucc 98804, Int.ofNat 184580, Int.negSucc 52936, Int.negSucc 167457, Int.ofNat 196952, Int.negSucc 58177, Int.negSucc 76230, Int.ofNat 107604,
    Int.negSucc 55711, Int.negSucc 7628, Int.ofNat 35052, Int.negSucc 27470, Int.ofNat 8946, Int.ofNat 3079, Int.negSucc 5833, Int.ofNat 3893,
    Int.negSucc 1484, Int.ofNat 149, Int.ofNat 250, Int.negSucc 234, Int.ofNat 132, Int.negSucc 57, Int.ofNat 21, Int.negSucc 6
],
  [
    Int.ofNat 2459109739, Int.negSucc 4720418005, Int.ofNat 4271361402, Int.negSucc 3924037983, Int.ofNat 4040420093, Int.negSucc 4774002483, Int.ofNat 5951118607, Int.negSucc 7121122044,
    Int.ofNat 7757491512, Int.negSucc 7507333677, Int.ofNat 6355972854, Int.negSucc 4621458150, Int.ofNat 2789980998, Int.negSucc 1292986655, Int.ofNat 346394933, Int.ofNat 76388542,
    Int.negSucc 155424213, Int.ofNat 93705568, Int.negSucc 25727946, Int.negSucc 3198201, Int.ofNat 3782610, Int.ofNat 1049658, Int.negSucc 693575, Int.negSucc 2751324,
    Int.ofNat 4413865, Int.negSucc 3189172, Int.ofNat 1020494, Int.ofNat 366731, Int.negSucc 1058262, Int.ofNat 1641026, Int.negSucc 1970615, Int.ofNat 1554587,
    Int.negSucc 137703, Int.negSucc 1158035, Int.ofNat 1541321, Int.negSucc 752392, Int.negSucc 464968, Int.ofNat 869911, Int.negSucc 551349, Int.negSucc 250551,
    Int.ofNat 718792, Int.negSucc 372030, Int.negSucc 81506, Int.ofNat 462088, Int.negSucc 464273, Int.ofNat 39641, Int.ofNat 253310, Int.negSucc 229396,
    Int.ofNat 266064, Int.negSucc 125546, Int.negSucc 204245, Int.ofNat 311995, Int.negSucc 252367, Int.negSucc 95199, Int.ofNat 122861, Int.negSucc 59432,
    Int.ofNat 221712, Int.negSucc 136753, Int.negSucc 136058, Int.ofNat 250708, Int.negSucc 136783, Int.negSucc 49628, Int.ofNat 143152, Int.negSucc 103406,
    Int.ofNat 9783, Int.ofNat 47406, Int.negSucc 46190, Int.ofNat 18158, Int.ofNat 3777, Int.negSucc 10117, Int.ofNat 7155, Int.negSucc 2694,
    Int.ofNat 97, Int.ofNat 669, Int.negSucc 584, Int.ofNat 327, Int.negSucc 143, Int.ofNat 52, Int.negSucc 16, Int.ofNat 4
],
  [
    Int.negSucc 3529021116, Int.ofNat 6652404551, Int.negSucc 5720414583, Int.ofNat 4918307502, Int.negSucc 4815341444, Int.ofNat 5490472210, Int.negSucc 6455703770, Int.ofNat 6950182860,
    Int.negSucc 6402744592, Int.ofNat 4763063326, Int.negSucc 2509770478, Int.ofNat 362913958, Int.ofNat 1094157481, Int.negSucc 1657697819, Int.ofNat 1503721710, Int.negSucc 1002797250,
    Int.ofNat 496038172, Int.negSucc 162987401, Int.ofNat 17692915, Int.ofNat 12828564, Int.negSucc 5447672, Int.negSucc 393815, Int.negSucc 983078, Int.ofNat 2802784,
    Int.negSucc 1515682, Int.negSucc 1165363, Int.ofNat 2622735, Int.negSucc 2394614, Int.ofNat 1601291, Int.negSucc 833340, Int.ofNat 133408, Int.ofNat 811468,
    Int.negSucc 1385446, Int.ofNat 1183571, Int.negSucc 270351, Int.negSucc 673305, Int.ofNat 718765, Int.negSucc 143041, Int.negSucc 589501, Int.ofNat 714054,
    Int.negSucc 93129, Int.negSucc 542079, Int.ofNat 834214, Int.negSucc 510235, Int.negSucc 113696, Int.ofNat 503420, Int.negSucc 523720, Int.ofNat 322033,
    Int.negSucc 1449, Int.negSucc 214670, Int.ofNat 340616, Int.negSucc 303322, Int.negSucc 113949, Int.ofNat 146816, Int.negSucc 36857, Int.ofNat 223141,
    Int.negSucc 196730, Int.negSucc 77895, Int.ofNat 272387, Int.negSucc 223440, Int.ofNat 7056, Int.ofNat 166745, Int.negSucc 163508, Int.ofNat 42435,
    Int.ofNat 56331, Int.negSucc 70108, Int.ofNat 32491, Int.ofNat 3061, Int.negSucc 15337, Int.ofNat 11548, Int.negSucc 4391, Int.ofNat 54,
    Int.ofNat 1209, Int.negSucc 1015, Int.ofNat 547, Int.negSucc 227, Int.ofNat 76, Int.negSucc 21, Int.ofNat 4, Int.negSucc 0
],
  [
    Int.ofNat 1837972325, Int.negSucc 3366302502, Int.ofNat 2649651031, Int.negSucc 2005370575, Int.ofNat 1822701842, Int.negSucc 2109701260, Int.ofNat 2477583249, Int.negSucc 2409192077,
    Int.ofNat 1613618765, Int.negSucc 224021841, Int.negSucc 1284416187, Int.ofNat 2376923200, Int.negSucc 2746338540, Int.ofNat 2430021781, Int.negSucc 1721802336, Int.ofNat 971719789,
    Int.negSucc 415064393, Int.ofNat 113830041, Int.negSucc 5276662, Int.negSucc 9505301, Int.ofNat 1555385, Int.ofNat 1981949, Int.negSucc 786952, Int.ofNat 229254,
    Int.negSucc 1353660, Int.ofNat 2223956, Int.negSucc 1689066, Int.ofNat 376545, Int.ofNat 609737, Int.negSucc 929648, Int.ofNat 892884, Int.negSucc 574317,
    Int.ofNat 87736, Int.ofNat 533944, Int.negSucc 826459, Int.ofNat 421921, Int.ofNat 304249, Int.negSucc 937725, Int.ofNat 797599, Int.negSucc 53961,
    Int.negSucc 617808, Int.ofNat 887436, Int.negSucc 446407, Int.negSucc 195724, Int.ofNat 522705, Int.negSucc 554203, Int.ofNat 245351, Int.ofNat 161394,
    Int.negSucc 279359, Int.ofNat 374174, Int.negSucc 328916, Int.negSucc 145094, Int.ofNat 201100, Int.negSucc 27267, Int.ofNat 186864, Int.negSucc 224345,
    Int.ofNat 3360, Int.ofNat 253281, Int.negSucc 310847, Int.ofNat 98296, Int.ofNat 171041, Int.negSucc 236181, Int.ofNat 95314, Int.ofNat 59483,
    Int.negSucc 100892, Int.ofNat 54116, Int.ofNat 554, Int.negSucc 22338, Int.ofNat 17788, Int.negSucc 6664, Int.negSucc 246, Int.ofNat 2124,
    Int.negSucc 1632, Int.ofNat 784, Int.negSucc 262, Int.ofNat 52, Int.ofNat 3, Int.negSucc 8, Int.ofNat 4, Int.negSucc 1
],
  [
    Int.ofNat 271250847, Int.negSucc 657949113, Int.ofNat 924038293, Int.negSucc 1165490882, Int.ofNat 1253272425, Int.negSucc 1209523643, Int.ofNat 1189710554, Int.negSucc 1357538216,
    Int.ofNat 1748179836, Int.negSucc 2224746860, Int.ofNat 2556806943, Int.negSucc 2561375916, Int.ofNat 2207120541, Int.negSucc 1618427270, Int.ofNat 992014843, Int.negSucc 490534459,
    Int.ofNat 181295910, Int.negSucc 40174585, Int.negSucc 57627, Int.ofNat 1622798, Int.ofNat 1972502, Int.negSucc 2099796, Int.ofNat 814405, Int.negSucc 374832,
    Int.ofNat 338001, Int.negSucc 27543, Int.negSucc 649287, Int.ofNat 975237, Int.negSucc 654827, Int.ofNat 73266, Int.ofNat 540566, Int.negSucc 752810,
    Int.ofNat 663042, Int.negSucc 234126, Int.negSucc 530238, Int.ofNat 1048134, Int.negSucc 1164885, Int.ofNat 532237, Int.ofNat 522295, Int.negSucc 1165723,
    Int.ofNat 1249099, Int.negSucc 552681, Int.negSucc 384954, Int.ofNat 814106, Int.negSucc 843538, Int.ofNat 399501, Int.ofNat 236841, Int.negSucc 425990,
    Int.ofNat 424473, Int.negSucc 286238, Int.negSucc 207852, Int.ofNat 260845, Int.negSucc 12827, Int.ofNat 124776, Int.negSucc 227113, Int.ofNat 96075,
    Int.ofNat 198641, Int.negSucc 388901, Int.ofNat 218180, Int.ofNat 149835, Int.negSucc 315695, Int.ofNat 170970, Int.ofNat 51996, Int.negSucc 137985,
    Int.ofNat 85814, Int.negSucc 5781, Int.negSucc 31307, Int.ofNat 27068, Int.negSucc 10324, Int.negSucc 696, Int.ofNat 3659, Int.negSucc 2675,
    Int.ofNat 1154, Int.negSucc 270, Int.negSucc 35, Int.ofNat 76, Int.negSucc 47, Int.ofNat 21, Int.negSucc 7, Int.ofNat 2
],
  [
    Int.negSucc 1210398689, Int.ofNat 2400869937, Int.negSucc 2349440962, Int.ofNat 2290400993, Int.negSucc 2254543796, Int.ofNat 2264046153, Int.negSucc 2312075585, Int.ofNat 2354127801,
    Int.negSucc 2319873724, Int.ofNat 2147634444, Int.negSucc 1819686448, Int.ofNat 1378889472, Int.negSucc 911109336, Int.ofNat 506960418, Int.negSucc 222811989, Int.ofNat 65729194,
    Int.negSucc 3899939, Int.negSucc 7244378, Int.ofNat 2632822, Int.ofNat 941096, Int.negSucc 981797, Int.negSucc 134136, Int.ofNat 406192, Int.negSucc 144379,
    Int.negSucc 88714, Int.ofNat 128374, Int.negSucc 182224, Int.ofNat 511718, Int.negSucc 688948, Int.ofNat 625320, Int.negSucc 162780, Int.negSucc 521225,
    Int.ofNat 1023328, Int.negSucc 1354717, Int.ofNat 1086927, Int.negSucc 362415, Int.negSucc 593626, Int.ofNat 1491371, Int.negSucc 1558652, Int.ofNat 930917,
    Int.ofNat 140422, Int.negSucc 1155766, Int.ofNat 1306811, Int.negSucc 844447, Int.ofNat 60972, Int.ofNat 680558, Int.negSucc 771946, Int.ofNat 423713,
    Int.negSucc 89874, Int.negSucc 290962, Int.ofNat 281098, Int.ofNat 32803, Int.ofNat 60043, Int.negSucc 235412, Int.ofNat 192009, Int.ofNat 133021,
    Int.negSucc 458401, Int.ofNat 350545, Int.ofNat 108624, Int.negSucc 394322, Int.ofNat 263692, Int.ofNat 31704, Int.negSucc 177413, Int.ofNat 126926,
    Int.negSucc 17689, Int.negSucc 40881, Int.ofNat 39348, Int.negSucc 15962, Int.negSucc 843, Int.ofNat 5695, Int.negSucc 4215, Int.ofNat 1752,
    Int.negSucc 308, Int.negSucc 166, Int.ofNat 192, Int.negSucc 113, Int.ofNat 50, Int.negSucc 18, Int.ofNat 5, Int.negSucc 1
],
  [
    Int.ofNat 979295233, Int.negSucc 1900758538, Int.ofNat 1760643597, Int.negSucc 1615283172, Int.ofNat 1533433898, Int.negSucc 1527982524, Int.ofNat 1545941310, Int.negSucc 1500774222,
    Int.ofNat 1326704749, Int.negSucc 1019366711, Int.ofNat 639325193, Int.negSucc 279172168, Int.ofNat 16605247, Int.ofNat 117516734, Int.negSucc 142731636, Int.ofNat 106496704,
    Int.negSucc 56206415, Int.ofNat 19495171, Int.negSucc 2653611, Int.negSucc 1120801, Int.ofNat 390033, Int.ofNat 130748, Int.ofNat 375169, Int.negSucc 871449,
    Int.ofNat 1085914, Int.negSucc 886138, Int.ofNat 674562, Int.negSucc 350160, Int.negSucc 227942, Int.ofNat 794060, Int.negSucc 1399157, Int.ofNat 1456466,
    Int.negSucc 1115778, Int.ofNat 369945, Int.ofNat 660070, Int.negSucc 1325760, Int.ofNat 1654462, Int.negSucc 1197061, Int.ofNat 171084, Int.ofNat 743886,
    Int.negSucc 1403962, Int.ofNat 1189858, Int.negSucc 400999, Int.negSucc 313548, Int.ofNat 826362, Int.negSucc 744615, Int.ofNat 174560, Int.ofNat 103561,
    Int.negSucc 268611, Int.ofNat 219666, Int.ofNat 116906, Int.ofNat 23742, Int.negSucc 283778, Int.ofNat 287170, Int.ofNat 87537, Int.negSucc 532205,
    Int.ofNat 480357, Int.ofNat 62169, Int.negSucc 470335, Int.ofNat 365350, Int.ofNat 1135, Int.negSucc 216582, Int.ofNat 175319, Int.negSucc 35431,
    Int.negSucc 49935, Int.ofNat 54081, Int.negSucc 23711, Int.negSucc 357, Int.ofNat 8020, Int.negSucc 6186, Int.ofNat 2589, Int.negSucc 405,
    Int.negSucc 312, Int.ofNat 335, Int.negSucc 194, Int.ofNat 85, Int.negSucc 30, Int.ofNat 9, Int.negSucc 2, Int.ofNat 0
],
  [
    Int.negSucc 437782512, Int.ofNat 826241439, Int.negSucc 708434534, Int.ofNat 590690055, Int.negSucc 532329914, Int.ofNat 541639622, Int.negSucc 571518861, Int.ofNat 551835582,
    Int.negSucc 437780600, Int.ofNat 238436397, Int.negSucc 11582671, Int.negSucc 171700552, Int.ofNat 264326326, Int.negSucc 263015082, Int.ofNat 199849233, Int.negSucc 119027768,
    Int.ofNat 53515886, Int.negSucc 15542613, Int.ofNat 661935, Int.ofNat 2117859, Int.negSucc 1290621, Int.ofNat 827149, Int.negSucc 749354, Int.ofNat 623053,
    Int.negSucc 86490, Int.negSucc 585181, Int.ofNat 1060590, Int.negSucc 1432823, Int.ofNat 1407957, Int.negSucc 1208186, Int.ofNat 586814, Int.ofNat 261390,
    Int.negSucc 1024229, Int.ofNat 1611588, Int.negSucc 1514827, Int.ofNat 956035, Int.negSucc 8886, Int.negSucc 1002997, Int.ofNat 1421511, Int.negSucc 1290151,
    Int.ofNat 509060, Int.ofNat 480836, Int.negSucc 990447, Int.ofNat 984505, Int.negSucc 446059, Int.negSucc 268246, Int.ofNat 483272, Int.negSucc 345084,
    Int.ofNat 40506, Int.ofNat 202695, Int.ofNat 56341, Int.negSucc 390304, Int.ofNat 366943, Int.ofNat 94666, Int.negSucc 624740, Int.ofNat 592313,
    Int.ofNat 30168, Int.negSucc 546269, Int.ofNat 467195, Int.negSucc 34036, Int.negSucc 254907, Int.ofNat 228967, Int.negSucc 58494, Int.negSucc 58149,
    Int.ofNat 71228, Int.negSucc 33823, Int.ofNat 906, Int.ofNat 10697, Int.negSucc 8715, Int.ofNat 3735, Int.negSucc 568, Int.negSucc 496,
    Int.ofNat 521, Int.negSucc 299, Int.ofNat 127, Int.negSucc 43, Int.ofNat 12, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0
]
]

private def st_LHA_ccc5_p7 : List (List Int) := [
  [
    Int.ofNat 91349995, Int.negSucc 145716874, Int.ofNat 59903263, Int.ofNat 17308380, Int.negSucc 37821344, Int.negSucc 3106967, Int.ofNat 63791535, Int.negSucc 85748962,
    Int.ofNat 33551446, Int.ofNat 82464459, Int.negSucc 214101493, Int.ofNat 305924830, Int.negSucc 325803581, Int.ofNat 278034531, Int.negSucc 193246631, Int.ofNat 107888691,
    Int.negSucc 45581596, Int.ofNat 12064547, Int.ofNat 129255, Int.negSucc 1752644, Int.ofNat 585639, Int.ofNat 253823, Int.negSucc 679396, Int.ofNat 992873,
    Int.negSucc 1469382, Int.ofNat 1684267, Int.negSucc 1592641, Int.ofNat 1151390, Int.negSucc 426834, Int.negSucc 279467, Int.ofNat 1040651, Int.negSucc 1442948,
    Int.ofNat 1492146, Int.negSucc 1106076, Int.ofNat 288762, Int.ofNat 455061, Int.negSucc 1067197, Int.ofNat 1161793, Int.negSucc 721437, Int.ofNat 150927,
    Int.ofNat 483275, Int.negSucc 690695, Int.ofNat 449391, Int.negSucc 128051, Int.negSucc 203084, Int.ofNat 243427, Int.ofNat 61695, Int.negSucc 165063,
    Int.ofNat 68387, Int.ofNat 192149, Int.negSucc 540744, Int.ofNat 398801, Int.ofNat 182092, Int.negSucc 742531, Int.ofNat 668056, Int.ofNat 35173,
    Int.negSucc 626713, Int.ofNat 558353, Int.negSucc 64185, Int.negSucc 293206, Int.ofNat 284471, Int.negSucc 84779, Int.negSucc 65618, Int.ofNat 90432,
    Int.negSucc 46232, Int.ofNat 2969, Int.ofNat 13826, Int.negSucc 11950, Int.ofNat 5261, Int.negSucc 773, Int.negSucc 773, Int.ofNat 793,
    Int.negSucc 442, Int.ofNat 177, Int.negSucc 51, Int.ofNat 9, Int.ofNat 0, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 92076288, Int.negSucc 198962530, Int.ofNat 232059532, Int.negSucc 257733392, Int.ofNat 256340389, Int.negSucc 228959052, Int.ofNat 197232411, Int.negSucc 186637275,
    Int.ofNat 208264276, Int.negSucc 250048315, Int.ofNat 285376194, Int.negSucc 289499864, Int.ofNat 254420283, Int.negSucc 190841398, Int.ofNat 120137634, Int.negSucc 61486034,
    Int.ofNat 24034783, Int.negSucc 6283609, Int.ofNat 932262, Int.negSucc 824489, Int.ofNat 1505594, Int.negSucc 1799546, Int.ofNat 1623904, Int.negSucc 1375424,
    Int.ofNat 992940, Int.negSucc 420989, Int.negSucc 212654, Int.ofNat 896515, Int.negSucc 1275789, Int.ofNat 1429983, Int.negSucc 1209113, Int.ofNat 686780,
    Int.negSucc 72507, Int.negSucc 608581, Int.ofNat 943807, Int.negSucc 954393, Int.ofNat 616474, Int.negSucc 21373, Int.negSucc 375812, Int.ofNat 559678,
    Int.negSucc 377862, Int.negSucc 37354, Int.ofNat 263391, Int.negSucc 265512, Int.negSucc 1932, Int.ofNat 366967, Int.negSucc 361112, Int.ofNat 23162,
    Int.ofNat 429624, Int.negSucc 680453, Int.ofNat 337532, Int.ofNat 360972, Int.negSucc 873911, Int.ofNat 686007, Int.ofNat 95959, Int.negSucc 714552,
    Int.ofNat 626870, Int.negSucc 77244, Int.negSucc 333613, Int.ofNat 337122, Int.negSucc 110249, Int.negSucc 72930, Int.ofNat 110612, Int.negSucc 60198,
    Int.ofNat 5781, Int.ofNat 17255, Int.negSucc 15844, Int.ofNat 7205, Int.negSucc 1049, Int.negSucc 1153, Int.ofNat 1173, Int.negSucc 639,
    Int.ofNat 235, Int.negSucc 51, Int.negSucc 3, Int.ofNat 10, Int.negSucc 6, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 140501356, Int.ofNat 280579624, Int.negSucc 278441147, Int.ofNat 273170159, Int.negSucc 264540548, Int.ofNat 254452669, Int.negSucc 245307833, Int.ofNat 237457614,
    Int.negSucc 227756862, Int.ofNat 210950894, Int.negSucc 183266479, Int.ofNat 145302347, Int.negSucc 102658498, Int.ofNat 62981668, Int.negSucc 32649963, Int.ofNat 13801079,
    Int.negSucc 4872536, Int.ofNat 1987334, Int.negSucc 1687922, Int.ofNat 1771637, Int.negSucc 1556296, Int.ofNat 1105233, Int.negSucc 511861, Int.negSucc 30851,
    Int.ofNat 637426, Int.negSucc 1094324, Int.ofNat 1406346, Int.negSucc 1439724, Int.ofNat 1161362, Int.negSucc 731885, Int.ofNat 110540, Int.ofNat 396206,
    Int.negSucc 775918, Int.ofNat 888432, Int.negSucc 669378, Int.ofNat 357327, Int.ofNat 48465, Int.negSucc 266626, Int.ofNat 246715, Int.negSucc 143298,
    Int.negSucc 47230, Int.ofNat 50713, Int.ofNat 141364, Int.negSucc 308463, Int.ofNat 376629, Int.negSucc 146020, Int.negSucc 365469, Int.ofNat 699130,
    Int.negSucc 646013, Int.ofNat 145120, Int.ofNat 613379, Int.negSucc 984226, Int.ofNat 623622, Int.ofNat 219944, Int.negSucc 805525, Int.ofNat 660978,
    Int.negSucc 62581, Int.negSucc 378422, Int.ofNat 382264, Int.negSucc 129863, Int.negSucc 81577, Int.ofNat 130593, Int.negSucc 74349, Int.ofNat 8926,
    Int.ofNat 20746, Int.negSucc 20120, Int.ofNat 9496, Int.negSucc 1459, Int.negSucc 1561, Int.ofNat 1628, Int.negSucc 891, Int.ofNat 317,
    Int.negSucc 54, Int.negSucc 20, Int.ofNat 24, Int.negSucc 13, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 92877071, Int.negSucc 184444659, Int.ofNat 180363152, Int.negSucc 173683430, Int.ofNat 164402653, Int.negSucc 152880674, Int.ofNat 139057886, Int.negSucc 122986002,
    Int.ofNat 104412662, Int.negSucc 83894246, Int.ofNat 62525132, Int.negSucc 42455332, Int.ofNat 25635582, Int.negSucc 13527778, Int.ofNat 6138175, Int.negSucc 2514352,
    Int.ofNat 1131416, Int.negSucc 649035, Int.ofNat 369789, Int.ofNat 47529, Int.negSucc 427921, Int.ofNat 822460, Int.negSucc 1040471, Int.ofNat 1167264,
    Int.negSucc 1128182, Int.ofNat 906869, Int.negSucc 600211, Int.ofNat 141868, Int.ofNat 223834, Int.negSucc 551389, Int.ofNat 687790, Int.negSucc 616168,
    Int.ofNat 457058, Int.negSucc 135903, Int.negSucc 64894, Int.ofNat 181987, Int.negSucc 170033, Int.negSucc 7245, Int.ofNat 52249, Int.negSucc 42428,
    Int.negSucc 135753, Int.ofNat 410986, Int.negSucc 453980, Int.ofNat 278330, Int.ofNat 161678, Int.negSucc 700605, Int.ofNat 849719, Int.negSucc 522176,
    Int.negSucc 170364, Int.ofNat 886403, Int.negSucc 1022312, Int.ofNat 464083, Int.ofNat 398653, Int.negSucc 885229, Int.ofNat 649154, Int.negSucc 13959,
    Int.negSucc 427501, Int.ofNat 415321, Int.negSucc 139062, Int.negSucc 93182, Int.ofNat 149516, Int.negSucc 87302, Int.ofNat 11701, Int.ofNat 24322,
    Int.negSucc 24573, Int.ofNat 11991, Int.negSucc 1966, Int.negSucc 1986, Int.ofNat 2146, Int.negSucc 1193, Int.ofNat 421, Int.negSucc 61,
    Int.negSucc 39, Int.ofNat 41, Int.negSucc 23, Int.ofNat 9, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 38660929, Int.ofNat 76400209, Int.negSucc 73699776, Int.ofNat 69296856, Int.negSucc 63390758, Int.ofNat 56202882, Int.negSucc 48043624, Int.ofNat 39287307,
    Int.negSucc 30393809, Int.ofNat 21958730, Int.negSucc 14532862, Int.ofNat 8649057, Int.negSucc 4435606, Int.ofNat 1852943, Int.negSucc 404923, Int.negSucc 276757,
    Int.ofNat 697990, Int.negSucc 963997, Int.ofNat 1220813, Int.negSucc 1370022, Int.ofNat 1408622, Int.negSucc 1322659, Int.ofNat 1076715, Int.negSucc 770084,
    Int.ofNat 337424, Int.ofNat 58737, Int.negSucc 451261, Int.ofNat 714633, Int.negSucc 825621, Int.ofNat 809963, Int.negSucc 618253, Int.ofNat 402776,
    Int.negSucc 145698, Int.negSucc 46848, Int.ofNat 141690, Int.negSucc 214297, Int.ofNat 230307, Int.negSucc 301805, Int.ofNat 409977, Int.negSucc 456136,
    Int.ofNat 412517, Int.negSucc 144465, Int.negSucc 308748, Int.ofNat 730332, Int.negSucc 948503, Int.ofNat 727513, Int.negSucc 71207, Int.negSucc 665089,
    Int.ofNat 1102727, Int.negSucc 937802, Int.ofNat 207655, Int.ofNat 605557, Int.negSucc 931110, Int.ofNat 582408, Int.ofNat 68762, Int.negSucc 477248,
    Int.ofNat 431538, Int.negSucc 134152, Int.negSucc 108889, Int.ofNat 166421, Int.negSucc 97607, Int.ofNat 13298, Int.ofNat 28058, Int.negSucc 28971,
    Int.ofNat 14498, Int.negSucc 2500, Int.negSucc 2426, Int.ofNat 2708, Int.negSucc 1535, Int.ofNat 546, Int.negSucc 73, Int.negSucc 61,
    Int.ofNat 61, Int.negSucc 34, Int.ofNat 15, Int.negSucc 5, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 11114438, Int.negSucc 21816861, Int.ofNat 20757140, Int.negSucc 18971073, Int.ofNat 16732724, Int.negSucc 14039555, Int.ofNat 11238881, Int.negSucc 8363431,
    Int.ofNat 5779174, Int.negSucc 3484665, Int.ofNat 1756818, Int.negSucc 466667, Int.negSucc 294783, Int.ofNat 760731, Int.negSucc 963269, Int.ofNat 1055328,
    Int.negSucc 1080184, Int.ofNat 1012131, Int.negSucc 939863, Int.ofNat 727595, Int.negSucc 559057, Int.ofNat 269177, Int.negSucc 64349, Int.negSucc 170241,
    Int.ofNat 331265, Int.negSucc 397224, Int.ofNat 463692, Int.negSucc 367001, Int.ofNat 362387, Int.negSucc 254933, Int.ofNat 235697, Int.negSucc 247456,
    Int.ofNat 190883, Int.negSucc 216279, Int.ofNat 21752, Int.ofNat 177842, Int.negSucc 453531, Int.ofNat 756591, Int.negSucc 737107, Int.ofNat 567094,
    Int.negSucc 38630, Int.negSucc 642685, Int.ofNat 1052624, Int.negSucc 1146466, Int.ofNat 658614, Int.ofNat 264494, Int.negSucc 960794, Int.ofNat 1246568,
    Int.negSucc 841015, Int.negSucc 119201, Int.ofNat 798518, Int.negSucc 917963, Int.ofNat 457828, Int.ofNat 178199, Int.negSucc 520315, Int.ofNat 426427,
    Int.negSucc 113076, Int.negSucc 128811, Int.ofNat 180140, Int.negSucc 103890, Int.ofNat 12952, Int.ofNat 32025, Int.negSucc 33066, Int.ofNat 16786,
    Int.negSucc 2964, Int.negSucc 2887, Int.ofNat 3292, Int.negSucc 1900, Int.ofNat 685, Int.negSucc 88, Int.negSucc 84, Int.ofNat 84,
    Int.negSucc 48, Int.ofNat 21, Int.negSucc 8, Int.ofNat 2, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 1954057, Int.ofNat 3793646, Int.negSucc 3497647, Int.ofNat 3010398, Int.negSucc 2423124, Int.ofNat 1740902, Int.negSucc 1088459, Int.ofNat 450531,
    Int.ofNat 36772, Int.negSucc 445145, Int.ofNat 649255, Int.negSucc 789591, Int.ofNat 752142, Int.negSucc 711012, Int.ofNat 548267, Int.negSucc 416156,
    Int.ofNat 211605, Int.negSucc 32221, Int.negSucc 155675, Int.ofNat 332889, Int.negSucc 433961, Int.ofNat 536921, Int.negSucc 503472, Int.ofNat 481165,
    Int.negSucc 340438, Int.ofNat 210297, Int.negSucc 72539, Int.negSucc 69031, Int.ofNat 89405, Int.negSucc 139700, Int.ofNat 59769, Int.negSucc 24403,
    Int.ofNat 13781, Int.negSucc 13117, Int.ofNat 169905, Int.negSucc 251180, Int.ofNat 352858, Int.negSucc 332425, Int.ofNat 73197, Int.ofNat 195124,
    Int.negSucc 562225, Int.ofNat 728974, Int.negSucc 523578, Int.ofNat 120479, Int.ofNat 489688, Int.negSucc 942968, Int.ofNat 837607, Int.negSucc 373257,
    Int.negSucc 346579, Int.ofNat 928357, Int.negSucc 826402, Int.ofNat 282197, Int.ofNat 299473, Int.negSucc 546665, Int.ofNat 396678, Int.negSucc 76058,
    Int.negSucc 151681, Int.ofNat 189267, Int.negSucc 105022, Int.ofNat 10107, Int.ofNat 36225, Int.negSucc 36599, Int.ofNat 18619, Int.negSucc 3249,
    Int.negSucc 3380, Int.ofNat 3874, Int.negSucc 2266, Int.ofNat 827, Int.negSucc 104, Int.negSucc 109, Int.ofNat 109, Int.negSucc 64,
    Int.ofNat 28, Int.negSucc 10, Int.ofNat 3, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 30499, Int.negSucc 72723, Int.negSucc 3259, Int.ofNat 44467, Int.negSucc 153198, Int.ofNat 200530, Int.negSucc 286857, Int.ofNat 288044,
    Int.negSucc 307463, Int.ofNat 239268, Int.negSucc 184377, Int.ofNat 66517, Int.ofNat 35556, Int.negSucc 158526, Int.ofNat 271430, Int.negSucc 357362,
    Int.ofNat 450684, Int.negSucc 470598, Int.ofNat 519007, Int.negSucc 465143, Int.ofNat 455358, Int.negSucc 355724, Int.ofNat 297211, Int.negSucc 209799,
    Int.ofNat 128314, Int.negSucc 98180, Int.ofNat 11350, Int.negSucc 14666, Int.negSucc 85982, Int.ofNat 139264, Int.negSucc 257190, Int.ofNat 402655,
    Int.negSucc 463458, Int.ofNat 542665, Int.negSucc 401221, Int.ofNat 172389, Int.ofNat 179878, Int.negSucc 615081, Int.ofNat 834112, Int.negSucc 883218,
    Int.ofNat 558765, Int.ofNat 62455, Int.negSucc 662334, Int.ofNat 1112311, Int.negSucc 1092671, Int.ofNat 524168, Int.ofNat 190097, Int.negSucc 849564,
    Int.ofNat 1060187, Int.negSucc 651645, Int.ofNat 73925, Int.ofNat 412202, Int.negSucc 545913, Int.ofNat 341393, Int.negSucc 25976, Int.negSucc 174821,
    Int.ofNat 192265, Int.negSucc 100287, Int.ofNat 4560, Int.ofNat 40529, Int.negSucc 39303, Int.ofNat 19776, Int.negSucc 3254, Int.negSucc 3911,
    Int.ofNat 4428, Int.negSucc 2610, Int.ofNat 961, Int.negSucc 119, Int.negSucc 135, Int.ofNat 136, Int.negSucc 80, Int.ofNat 37,
    Int.negSucc 14, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHA_ccc5_p8 : List (List Int) := [
  [
    Int.negSucc 72916, Int.ofNat 173390, Int.negSucc 154298, Int.ofNat 194459, Int.negSucc 185434, Int.ofNat 245636, Int.negSucc 249002, Int.ofNat 331457,
    Int.negSucc 342526, Int.ofNat 436245, Int.negSucc 440558, Int.ofNat 520822, Int.negSucc 500482, Int.ofNat 537045, Int.negSucc 482293, Int.ofNat 451941,
    Int.negSucc 370987, Int.ofNat 271944, Int.negSucc 194960, Int.ofNat 59908, Int.negSucc 29681, Int.negSucc 77442, Int.ofNat 37260, Int.negSucc 56905,
    Int.negSucc 16521, Int.ofNat 81064, Int.negSucc 84515, Int.ofNat 138753, Int.ofNat 13996, Int.negSucc 82745, Int.ofNat 316493, Int.negSucc 476495,
    Int.ofNat 522924, Int.negSucc 534967, Int.ofNat 199798, Int.ofNat 117389, Int.negSucc 562237, Int.ofNat 913028, Int.negSucc 850584, Int.ofNat 630525,
    Int.ofNat 22228, Int.negSucc 713492, Int.ofNat 1060928, Int.negSucc 1112524, Int.ofNat 556972, Int.ofNat 315409, Int.negSucc 828677, Int.ofNat 1046103,
    Int.negSucc 659308, Int.negSucc 138338, Int.ofNat 494496, Int.negSucc 510399, Int.ofNat 263220, Int.ofNat 31716, Int.negSucc 194515, Int.ofNat 187748,
    Int.negSucc 89551, Int.negSucc 3450, Int.ofNat 44646, Int.negSucc 40922, Int.ofNat 20083, Int.negSucc 2906, Int.negSucc 4483, Int.ofNat 4924,
    Int.negSucc 2905, Int.ofNat 1074, Int.negSucc 127, Int.negSucc 163, Int.ofNat 164, Int.negSucc 98, Int.ofNat 45, Int.negSucc 17,
    Int.ofNat 6, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 174003, Int.negSucc 344450, Int.ofNat 350489, Int.negSucc 350807, Int.ofNat 356849, Int.negSucc 361060, Int.ofNat 362687, Int.negSucc 368319,
    Int.ofNat 358561, Int.negSucc 360301, Int.ofNat 331154, Int.negSucc 322477, Int.ofNat 269093, Int.negSucc 245464, Int.ofNat 171485, Int.negSucc 133648,
    Int.ofNat 54896, Int.negSucc 10728, Int.negSucc 46735, Int.ofNat 84119, Int.negSucc 96101, Int.ofNat 115932, Int.negSucc 81132, Int.ofNat 84885,
    Int.negSucc 39556, Int.ofNat 42426, Int.negSucc 42878, Int.ofNat 56627, Int.negSucc 120196, Int.ofNat 126346, Int.negSucc 178550, Int.ofNat 130416,
    Int.negSucc 54834, Int.negSucc 59299, Int.ofNat 248058, Int.negSucc 331171, Int.ofNat 396516, Int.negSucc 300084, Int.ofNat 51933, Int.ofNat 193632,
    Int.negSucc 482484, Int.ofNat 558368, Int.negSucc 388798, Int.ofNat 82639, Int.ofNat 352471, Int.negSucc 626938, Int.ofNat 538491, Int.negSucc 254392,
    Int.negSucc 193057, Int.ofNat 528218, Int.negSucc 438107, Int.ofNat 168880, Int.ofNat 89641, Int.negSucc 206729, Int.ofNat 174860, Int.negSucc 73375,
    Int.negSucc 13229, Int.ofNat 48140, Int.negSucc 41234, Int.ofNat 19438, Int.negSucc 2173, Int.negSucc 5081, Int.ofNat 5335, Int.negSucc 3127,
    Int.ofNat 1151, Int.negSucc 125, Int.negSucc 191, Int.ofNat 190, Int.negSucc 115, Int.ofNat 54, Int.negSucc 21, Int.ofNat 7,
    Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 28404, Int.ofNat 33022, Int.negSucc 47425, Int.ofNat 13740, Int.negSucc 20291, Int.negSucc 22338, Int.ofNat 21154, Int.negSucc 69384,
    Int.ofNat 69879, Int.negSucc 116780, Int.ofNat 113941, Int.negSucc 148473, Int.ofNat 136913, Int.negSucc 145807, Int.ofNat 122769, Int.negSucc 96488,
    Int.ofNat 66638, Int.negSucc 8954, Int.negSucc 12025, Int.ofNat 75842, Int.negSucc 64851, Int.ofNat 91770, Int.negSucc 34850, Int.negSucc 9861,
    Int.ofNat 91842, Int.negSucc 191761, Int.ofNat 231663, Int.negSucc 297139, Int.ofNat 219444, Int.negSucc 142518, Int.negSucc 45554, Int.ofNat 255647,
    Int.negSucc 401311, Int.ofNat 535245, Int.negSucc 441055, Int.ofNat 262795, Int.ofNat 50799, Int.negSucc 426288, Int.ofNat 609051, Int.negSucc 672342,
    Int.ofNat 423124, Int.ofNat 32007, Int.negSucc 434519, Int.ofNat 748159, Int.negSucc 708451, Int.ofNat 308066, Int.ofNat 110003, Int.negSucc 507495,
    Int.ofNat 608805, Int.negSucc 334373, Int.ofNat 68664, Int.ofNat 139718, Int.negSucc 208047, Int.ofNat 153659, Int.negSucc 53053, Int.negSucc 23695,
    Int.ofNat 50494, Int.negSucc 40091, Int.ofNat 17831, Int.negSucc 1083, Int.negSucc 5674, Int.ofNat 5632, Int.negSucc 3257, Int.ofNat 1185,
    Int.negSucc 110, Int.negSucc 220, Int.ofNat 215, Int.negSucc 130, Int.ofNat 62, Int.negSucc 24, Int.ofNat 8, Int.negSucc 2,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 104263, Int.ofNat 224950, Int.negSucc 217509, Int.ofNat 244051, Int.negSucc 241968, Int.ofNat 276931, Int.negSucc 274139, Int.ofNat 312305,
    Int.negSucc 300530, Int.ofNat 332650, Int.negSucc 302784, Int.ofNat 316376, Int.negSucc 262073, Int.ofNat 244987, Int.negSucc 168752, Int.ofNat 116258,
    Int.negSucc 35865, Int.negSucc 40640, Int.ofNat 91414, Int.negSucc 160400, Int.ofNat 145082, Int.negSucc 165110, Int.ofNat 74860, Int.negSucc 23945,
    Int.negSucc 90638, Int.ofNat 180205, Int.negSucc 214999, Int.ofNat 254942, Int.negSucc 131372, Int.ofNat 46569, Int.ofNat 170203, Int.negSucc 329759,
    Int.ofNat 414759, Int.negSucc 454053, Int.ofNat 238412, Int.negSucc 21113, Int.negSucc 310785, Int.ofNat 579969, Int.negSucc 580622, Int.ofNat 477023,
    Int.negSucc 61534, Int.negSucc 387039, Int.ofNat 633913, Int.negSucc 717401, Int.ofNat 401137, Int.ofNat 120154, Int.negSucc 421623, Int.ofNat 598677,
    Int.negSucc 411511, Int.negSucc 25199, Int.ofNat 174742, Int.negSucc 196574, Int.ofNat 125367, Int.negSucc 30503, Int.negSucc 33550, Int.ofNat 51207,
    Int.negSucc 37450, Int.ofNat 15356, Int.ofNat 283, Int.negSucc 6215, Int.ofNat 5790, Int.negSucc 3281, Int.ofNat 1167, Int.negSucc 80,
    Int.negSucc 249, Int.ofNat 237, Int.negSucc 144, Int.ofNat 69, Int.negSucc 28, Int.ofNat 9, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 77295, Int.negSucc 153499, Int.ofNat 156997, Int.negSucc 158905, Int.ofNat 162970, Int.negSucc 167233, Int.ofNat 168802, Int.negSucc 173566,
    Int.ofNat 168664, Int.negSucc 171067, Int.ofNat 155763, Int.negSucc 152599, Int.ofNat 124934, Int.negSucc 113992, Int.ofNat 76665, Int.negSucc 58516,
    Int.ofNat 20947, Int.negSucc 153, Int.negSucc 22829, Int.ofNat 38829, Int.negSucc 34466, Int.ofNat 39955, Int.negSucc 10243, Int.ofNat 7444,
    Int.ofNat 22186, Int.negSucc 21600, Int.ofNat 13532, Int.ofNat 1375, Int.negSucc 59170, Int.ofNat 79972, Int.negSucc 137495, Int.ofNat 130901,
    Int.negSucc 101880, Int.ofNat 42313, Int.ofNat 85592, Int.negSucc 160655, Int.ofNat 246410, Int.negSucc 237810, Int.ofNat 125360, Int.ofNat 5341,
    Int.negSucc 206332, Int.ofNat 309626, Int.negSucc 282218, Int.ofNat 166445, Int.ofNat 72165, Int.negSucc 269940, Int.ofNat 286940, Int.negSucc 212901,
    Int.ofNat 7557, Int.ofNat 189946, Int.negSucc 172554, Int.ofNat 92358, Int.negSucc 8027, Int.negSucc 41500, Int.ofNat 49915, Int.negSucc 33415,
    Int.ofNat 12204, Int.ofNat 1799, Int.negSucc 6648, Int.ofNat 5789, Int.negSucc 3193, Int.ofNat 1096, Int.negSucc 35, Int.negSucc 278,
    Int.ofNat 255, Int.negSucc 154, Int.ofNat 74, Int.negSucc 30, Int.ofNat 10, Int.negSucc 3, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 22933, Int.negSucc 56163, Int.ofNat 47888, Int.negSucc 60370, Int.ofNat 53267, Int.negSucc 67212, Int.ofNat 59797, Int.negSucc 73273,
    Int.ofNat 63487, Int.negSucc 73105, Int.ofNat 58650, Int.negSucc 59851, Int.ofNat 39180, Int.negSucc 27676, Int.ofNat 1832, Int.ofNat 23387,
    Int.negSucc 48549, Int.ofNat 81281, Int.negSucc 94233, Int.ofNat 118871, Int.negSucc 105891, Int.ofNat 101679, Int.negSucc 56788, Int.ofNat 12015,
    Int.ofNat 49830, Int.negSucc 118376, Int.ofNat 157207, Int.negSucc 198138, Int.ofNat 170285, Int.negSucc 128869, Int.ofNat 33231, Int.ofNat 83072,
    Int.negSucc 173679, Int.ofNat 259182, Int.negSucc 243204, Int.ofNat 177124, Int.negSucc 44823, Int.negSucc 133279, Int.ofNat 238398, Int.negSucc 298985,
    Int.ofNat 227595, Int.negSucc 51150, Int.negSucc 117752, Int.ofNat 273297, Int.negSucc 295449, Int.ofNat 164127, Int.negSucc 14346, Int.negSucc 151163,
    Int.ofNat 218163, Int.negSucc 138486, Int.ofNat 57864, Int.ofNat 12041, Int.negSucc 46492, Int.ofNat 46489, Int.negSucc 28242, Int.ofNat 8647,
    Int.ofNat 3306, Int.negSucc 6914, Int.ofNat 5619, Int.negSucc 2996, Int.ofNat 977, Int.ofNat 21, Int.negSucc 304, Int.ofNat 268,
    Int.negSucc 161, Int.ofNat 78, Int.negSucc 32, Int.ofNat 11, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 74854, Int.ofNat 158086, Int.negSucc 152156, Int.ofNat 163441, Int.negSucc 158068, Int.ofNat 171134, Int.negSucc 163096, Int.ofNat 175014,
    Int.negSucc 160065, Int.ofNat 166116, Int.negSucc 139992, Int.ofNat 134475, Int.negSucc 95074, Int.ofNat 73548, Int.negSucc 24289, Int.negSucc 12624,
    Int.ofNat 59625, Int.negSucc 102200, Int.ofNat 126490, Int.negSucc 155169, Int.ofNat 136186, Int.negSucc 128966, Int.ofNat 63275, Int.negSucc 12807,
    Int.negSucc 68538, Int.ofNat 136795, Int.negSucc 171915, Int.ofNat 201715, Int.negSucc 141251, Int.ofNat 86912, Int.ofNat 40591, Int.negSucc 150446,
    Int.ofNat 224473, Int.negSucc 274154, Int.ofNat 189398, Int.negSucc 86337, Int.negSucc 87510, Int.ofNat 251143, Int.negSucc 290388, Int.ofNat 278930,
    Int.negSucc 103422, Int.negSucc 114901, Int.ofNat 256368, Int.negSucc 340570, Int.ofNat 233275, Int.negSucc 8980, Int.negSucc 132406, Int.ofNat 246389,
    Int.negSucc 199357, Int.ofNat 25416, Int.ofNat 27743, Int.negSucc 47922, Int.ofNat 41094, Int.negSucc 22323, Int.ofNat 5003, Int.ofNat 4643,
    Int.negSucc 6966, Int.ofNat 5284, Int.negSucc 2704, Int.ofNat 819, Int.ofNat 85, Int.negSucc 325, Int.ofNat 275, Int.negSucc 164,
    Int.ofNat 80, Int.negSucc 33, Int.ofNat 12, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 54734, Int.negSucc 111765, Int.ofNat 110564, Int.negSucc 114270, Int.ofNat 112925, Int.negSucc 117394, Int.ofNat 113803, Int.negSucc 117400,
    Int.ofNat 108851, Int.negSucc 109092, Int.ofNat 92985, Int.negSucc 87124, Int.ofNat 62419, Int.negSucc 48721, Int.ofNat 17993, Int.ofNat 2384,
    Int.negSucc 31251, Int.ofNat 52662, Int.negSucc 67232, Int.ofNat 80021, Int.negSucc 68909, Int.ofNat 63898, Int.negSucc 27136, Int.ofNat 3783,
    Int.ofNat 38311, Int.negSucc 65454, Int.ofNat 77522, Int.negSucc 83671, Int.ofNat 43242, Int.negSucc 14731, Int.negSucc 52431, Int.ofNat 93722,
    Int.negSucc 116125, Int.ofNat 118943, Int.negSucc 51924, Int.negSucc 7431, Int.ofNat 98292, Int.negSucc 157812, Int.ofNat 143464, Int.negSucc 105202,
    Int.negSucc 15333, Int.ofNat 123584, Int.negSucc 169461, Int.ofNat 171445, Int.negSucc 67988, Int.negSucc 65798, Int.ofNat 119961, Int.negSucc 144765,
    Int.ofNat 74583, Int.ofNat 37828, Int.negSucc 45742, Int.ofNat 34177, Int.negSucc 16143, Int.ofNat 1591, Int.ofNat 5671, Int.negSucc 6778,
    Int.ofNat 4801, Int.negSucc 2338, Int.ofNat 635, Int.ofNat 152, Int.negSucc 341, Int.ofNat 276, Int.negSucc 163, Int.ofNat 79,
    Int.negSucc 33, Int.ofNat 12, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

private def st_LHA_ccc5_p9 : List (List Int) := [
  [
    Int.negSucc 8967, Int.ofNat 16082, Int.negSucc 17953, Int.ofNat 16173, Int.negSucc 17911, Int.ofNat 16195, Int.negSucc 17549, Int.ofNat 15889,
    Int.negSucc 16553, Int.ofNat 15022, Int.negSucc 14741, Int.ofNat 13567, Int.negSucc 12305, Int.ofNat 11875, Int.negSucc 9966, Int.ofNat 10647,
    Int.negSucc 8774, Int.ofNat 10470, Int.negSucc 9303, Int.ofNat 10879, Int.negSucc 10356, Int.ofNat 9490, Int.negSucc 8247, Int.ofNat 2568,
    Int.ofNat 1492, Int.negSucc 11638, Int.ofNat 18907, Int.negSucc 27775, Int.ofNat 33916, Int.negSucc 31936, Int.ofNat 28590, Int.negSucc 11158,
    Int.negSucc 5698, Int.ofNat 27685, Int.negSucc 46515, Int.ofNat 49858, Int.negSucc 46918, Int.ofNat 21290, Int.ofNat 9908, Int.negSucc 38889,
    Int.ofNat 62280, Int.negSucc 55311, Int.ofNat 30603, Int.ofNat 6827, Int.negSucc 46722, Int.ofNat 59738, Int.negSucc 44163, Int.ofNat 14675,
    Int.ofNat 23152, Int.negSucc 40455, Int.ofNat 26404, Int.negSucc 10208, Int.negSucc 1314, Int.ofNat 6293, Int.negSucc 6350, Int.ofNat 4200,
    Int.negSucc 1926, Int.ofNat 439, Int.ofNat 214, Int.negSucc 349, Int.ofNat 270, Int.negSucc 158, Int.ofNat 77, Int.negSucc 32,
    Int.ofNat 11, Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 20087, Int.ofNat 42889, Int.negSucc 40465, Int.ofNat 43567, Int.negSucc 40965, Int.ofNat 44135, Int.negSucc 40558, Int.ofNat 43009,
    Int.negSucc 37431, Int.ofNat 37931, Int.negSucc 29383, Int.ofNat 26503, Int.negSucc 14653, Int.ofNat 7411, Int.ofNat 6565, Int.negSucc 17644,
    Int.ofNat 30261, Int.negSucc 42045, Int.ofNat 47641, Int.negSucc 54262, Int.ofNat 47215, Int.negSucc 42279, Int.ofNat 21631, Int.negSucc 3270,
    Int.negSucc 22475, Int.ofNat 46147, Int.negSucc 59575, Int.ofNat 70778, Int.negSucc 56671, Int.ofNat 40083, Int.negSucc 3359, Int.negSucc 34092,
    Int.ofNat 62021, Int.negSucc 84912, Int.ofNat 71122, Int.negSucc 46147, Int.negSucc 306, Int.ofNat 53296, Int.negSucc 76561, Int.ofNat 86867,
    Int.negSucc 52505, Int.negSucc 4330, Int.ofNat 48541, Int.negSucc 85159, Int.ofNat 74460, Int.negSucc 25255, Int.negSucc 12457, Int.ofNat 51180,
    Int.negSucc 53654, Int.ofNat 18534, Int.negSucc 4970, Int.negSucc 3517, Int.ofNat 6470, Int.negSucc 5710, Int.ofNat 3523, Int.negSucc 1496,
    Int.ofNat 248, Int.ofNat 267, Int.negSucc 348, Int.ofNat 258, Int.negSucc 149, Int.ofNat 72, Int.negSucc 30, Int.ofNat 11,
    Int.negSucc 3, Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 23843, Int.negSucc 49443, Int.ofNat 47876, Int.negSucc 49936, Int.ofNat 48042, Int.negSucc 50092, Int.ofNat 46994, Int.negSucc 48273,
    Int.ofNat 42862, Int.negSucc 42236, Int.ofNat 33498, Int.negSucc 29749, Int.ofNat 17411, Int.negSucc 9857, Int.negSucc 4704, Int.ofNat 15269,
    Int.negSucc 28287, Int.ofNat 38771, Int.negSucc 44421, Int.ofNat 49624, Int.negSucc 42524, Int.ofNat 37407, Int.negSucc 17364, Int.ofNat 1411,
    Int.ofNat 22236, Int.negSucc 41057, Int.ofNat 51132, Int.negSucc 58029, Int.ofNat 41643, Int.negSucc 26095, Int.negSucc 8326, Int.ofNat 37410,
    Int.negSucc 57665, Int.ofNat 70676, Int.negSucc 49743, Int.ofNat 24479, Int.ofNat 19011, Int.negSucc 59242, Int.ofNat 68860, Int.negSucc 67156,
    Int.ofNat 24865, Int.ofNat 26121, Int.negSucc 57930, Int.ofNat 77685, Int.negSucc 51293, Int.negSucc 242, Int.ofNat 28833, Int.negSucc 53568,
    Int.ofNat 40504, Int.negSucc 760, Int.negSucc 4927, Int.ofNat 6224, Int.negSucc 4913, Int.ofNat 2817, Int.negSucc 1080, Int.ofNat 76,
    Int.ofNat 307, Int.negSucc 338, Int.ofNat 241, Int.negSucc 137, Int.ofNat 66, Int.negSucc 28, Int.ofNat 10, Int.negSucc 3,
    Int.ofNat 1, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.negSucc 14345, Int.ofNat 29286, Int.negSucc 28738, Int.ofNat 29451, Int.negSucc 28655, Int.ofNat 29313, Int.negSucc 27767, Int.ofNat 27970,
    Int.negSucc 25045, Int.ofNat 24219, Int.negSucc 19357, Int.ofNat 16927, Int.negSucc 10014, Int.ofNat 5739, Int.ofNat 2391, Int.negSucc 7961,
    Int.ofNat 15148, Int.negSucc 20332, Int.ofNat 23347, Int.negSucc 25564, Int.ofNat 21584, Int.negSucc 18608, Int.ofNat 7830, Int.ofNat 81,
    Int.negSucc 12253, Int.ofNat 20783, Int.negSucc 25078, Int.ofNat 27251, Int.negSucc 17492, Int.ofNat 9342, Int.ofNat 8630, Int.negSucc 21518,
    Int.ofNat 29898, Int.negSucc 33499, Int.ofNat 19646, Int.negSucc 5843, Int.negSucc 16782, Int.ofNat 34146, Int.negSucc 34668, Int.ofNat 29621,
    Int.negSucc 3931, Int.negSucc 21591, Int.ofNat 34541, Int.negSucc 39459, Int.ofNat 19756, Int.ofNat 8813, Int.negSucc 21012, Int.ofNat 29678,
    Int.negSucc 17316, Int.negSucc 5561, Int.ofNat 5629, Int.negSucc 4026, Int.ofNat 2129, Int.negSucc 702, Int.negSucc 67, Int.ofNat 329,
    Int.negSucc 319, Int.ofNat 219, Int.negSucc 123, Int.ofNat 59, Int.negSucc 25, Int.ofNat 9, Int.negSucc 3, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.ofNat 4231, Int.negSucc 8390, Int.ofNat 8452, Int.negSucc 8389, Int.ofNat 8361, Int.negSucc 8266, Int.ofNat 8011, Int.negSucc 7796,
    Int.ofNat 7146, Int.negSucc 6695, Int.ofNat 5508, Int.negSucc 4731, Int.ofNat 2993, Int.negSucc 1900, Int.negSucc 148, Int.ofNat 1367,
    Int.negSucc 3150, Int.ofNat 4103, Int.negSucc 4818, Int.ofNat 5038, Int.negSucc 4066, Int.ofNat 3319, Int.negSucc 875, Int.negSucc 478,
    Int.ofNat 2921, Int.negSucc 3886, Int.ofNat 4160, Int.negSucc 3725, Int.ofNat 857, Int.ofNat 874, Int.negSucc 4721, Int.ofNat 5980,
    Int.negSucc 6338, Int.ofNat 5026, Int.negSucc 99, Int.negSucc 3318, Int.ofNat 8216, Int.negSucc 9650, Int.ofNat 6862, Int.negSucc 3025,
    Int.negSucc 4985, Int.ofNat 9944, Int.negSucc 10532, Int.ofNat 8160, Int.negSucc 12, Int.negSucc 7420, Int.ofNat 8532, Int.negSucc 7841,
    Int.ofNat 1635, Int.ofNat 4791, Int.negSucc 3125, Int.ofNat 1500, Int.negSucc 382, Int.negSucc 175, Int.ofNat 334, Int.negSucc 293,
    Int.ofNat 194, Int.negSucc 107, Int.ofNat 51, Int.negSucc 22, Int.ofNat 8, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 1318, Int.negSucc 2905, Int.ofNat 2647, Int.negSucc 2933, Int.ofNat 2654, Int.negSucc 2933, Int.ofNat 2579, Int.negSucc 2791,
    Int.ofNat 2292, Int.negSucc 2344, Int.ofNat 1638, Int.negSucc 1416, Int.ofNat 486, Int.ofNat 86, Int.negSucc 1149, Int.ofNat 2032,
    Int.negSucc 2964, Int.ofNat 3901, Int.negSucc 4276, Int.ofNat 4774, Int.negSucc 4157, Int.ofNat 3662, Int.negSucc 1955, Int.ofNat 275,
    Int.ofNat 1903, Int.negSucc 4096, Int.ofNat 5396, Int.negSucc 6534, Int.ofNat 5647, Int.negSucc 4261, Int.ofNat 1320, Int.ofNat 2171,
    Int.negSucc 4885, Int.ofNat 7400, Int.negSucc 7022, Int.ofNat 5269, Int.negSucc 1723, Int.negSucc 3136, Int.ofNat 5909, Int.negSucc 7711,
    Int.ofNat 6021, Int.negSucc 1622, Int.negSucc 2347, Int.ofNat 6278, Int.negSucc 6826, Int.ofNat 3678, Int.negSucc 577, Int.negSucc 3049,
    Int.ofNat 4356, Int.negSucc 2277, Int.ofNat 960, Int.negSucc 129, Int.negSucc 246, Int.ofNat 323, Int.negSucc 261, Int.ofNat 168,
    Int.negSucc 91, Int.ofNat 43, Int.negSucc 18, Int.ofNat 7, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
],
  [
    Int.negSucc 2774, Int.ofNat 5779, Int.negSucc 5547, Int.ofNat 5788, Int.negSucc 5495, Int.ofNat 5710, Int.negSucc 5257, Int.ofNat 5358,
    Int.negSucc 4621, Int.ofNat 4479, Int.negSucc 3351, Int.ofNat 2832, Int.negSucc 1299, Int.ofNat 339, Int.ofNat 1416, Int.negSucc 2700,
    Int.ofNat 4217, Int.negSucc 5432, Int.ofNat 6013, Int.negSucc 6520, Int.ofNat 5533, Int.negSucc 4727, Int.ofNat 2167, Int.negSucc 14,
    Int.negSucc 2987, Int.ofNat 5468, Int.negSucc 6833, Int.ofNat 7767, Int.negSucc 5892, Int.ofNat 3907, Int.ofNat 315, Int.negSucc 4174,
    Int.ofNat 6968, Int.negSucc 8977, Int.ofNat 6934, Int.negSucc 4066, Int.negSucc 1062, Int.ofNat 6280, Int.negSucc 8042, Int.ofNat 8524,
    Int.negSucc 4183, Int.negSucc 1727, Int.ofNat 5748, Int.negSucc 8772, Int.ofNat 6559, Int.negSucc 1058, Int.negSucc 2226, Int.ofNat 5489,
    Int.negSucc 4651, Int.ofNat 528, Int.ofNat 52, Int.negSucc 282, Int.ofNat 299, Int.negSucc 226, Int.ofNat 141, Int.negSucc 76,
    Int.ofNat 36, Int.negSucc 15, Int.ofNat 5, Int.negSucc 2, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0,
    Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0
],
  [
    Int.ofNat 2262, Int.negSucc 4662, Int.ofNat 4516, Int.negSucc 4656, Int.ofNat 4454, Int.negSucc 4568, Int.ofNat 4233, Int.negSucc 4255,
    Int.ofNat 3689, Int.negSucc 3525, Int.ofNat 2648, Int.negSucc 2206, Int.ofNat 1011, Int.negSucc 256, Int.negSucc 1107, Int.ofNat 2070,
    Int.negSucc 3237, Int.ofNat 4108, Int.negSucc 4537, Int.ofNat 4852, Int.negSucc 4073, Int.ofNat 3427, Int.negSucc 1469, Int.negSucc 105,
    Int.ofNat 2337, Int.negSucc 4060, Int.ofNat 4979, Int.negSucc 5524, Int.ofNat 3989, Int.negSucc 2491, Int.negSucc 680, Int.ofNat 3340,
    Int.negSucc 5216, Int.ofNat 6396, Int.negSucc 4569, Int.ofNat 2359, Int.ofNat 1482, Int.negSucc 5025, Int.ofNat 5900, Int.negSucc 5851,
    Int.ofNat 2237, Int.ofNat 2071, Int.negSucc 4723, Int.ofNat 6459, Int.negSucc 4218, Int.negSucc 47, Int.ofNat 2226, Int.negSucc 4266,
    Int.ofNat 3100, Int.ofNat 168, Int.negSucc 288, Int.ofNat 265, Int.negSucc 190, Int.ofNat 115, Int.negSucc 61, Int.ofNat 29,
    Int.negSucc 12, Int.ofNat 4, Int.negSucc 1, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0,
    Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0, Int.negSucc 0, Int.ofNat 0
]
]

def st_LHA_ccc5_M : List (List Int) := st_LHA_ccc5_p0 ++ st_LHA_ccc5_p1 ++ st_LHA_ccc5_p2 ++ st_LHA_ccc5_p3 ++ st_LHA_ccc5_p4 ++ st_LHA_ccc5_p5 ++ st_LHA_ccc5_p6 ++ st_LHA_ccc5_p7 ++ st_LHA_ccc5_p8 ++ st_LHA_ccc5_p9
def st_LHA_ccc5 : List (List Int) × Nat := (st_LHA_ccc5_M, 147168695191572)
private def c2_LHA_5_r0_e0_p0 : List (List Int) := [
  [
    Int.ofNat 51660159194243271, Int.negSucc 94067624992556380, Int.ofNat 69583542018917007, Int.negSucc 38202017114692876, Int.ofNat 9639191160313175, Int.ofNat 8976317049834206, Int.negSucc 15452983560676015, Int.ofNat 12372626516020623,
    Int.negSucc 4905613775445608, Int.negSucc 1977932649817847, Int.ofNat 5462358120870171, Int.negSucc 5310235102993548, Int.ofNat 2996840198362342, Int.negSucc 374423154648502, Int.negSucc 1332612701985793, Int.ofNat 1832642117759204,
    Int.negSucc 1495045035764229, Int.ofNat 874291021969688, Int.negSucc 361777581898653, Int.ofNat 86026713895071, Int.ofNat 3965232670506, Int.negSucc 9304553976061, Int.negSucc 637194564807, Int.ofNat 3010564777415,
    Int.negSucc 427850657794, Int.negSucc 1086338052377, Int.ofNat 534658397629, Int.ofNat 382758433377, Int.negSucc 408217625089, Int.ofNat 13403885372, Int.ofNat 244982052062, Int.negSucc 122949422997,
    Int.negSucc 36401611491, Int.ofNat 52719139860, Int.negSucc 12733142471, Int.negSucc 34836542080, Int.negSucc 42735678332, Int.ofNat 36516219262, Int.negSucc 20255133632, Int.negSucc 52836149888,
    Int.ofNat 77346594115, Int.negSucc 433546165, Int.negSucc 34922710926, Int.ofNat 95299774818, Int.negSucc 15791794117, Int.negSucc 46914013411, Int.ofNat 67745232812, Int.negSucc 55584148947,
    Int.negSucc 64135142248, Int.ofNat 64760977717, Int.negSucc 26258830280, Int.negSucc 34374735313, Int.ofNat 90502584779, Int.ofNat 22554538718, Int.negSucc 58848458786, Int.ofNat 17900283875,
    Int.ofNat 27651670336, Int.negSucc 66605129654, Int.negSucc 43275287320, Int.ofNat 78412377463, Int.ofNat 66868848082, Int.negSucc 47742095306, Int.negSucc 52625850214, Int.ofNat 26816665436,
    Int.ofNat 40516056855, Int.negSucc 8337747819, Int.negSucc 38801061228, Int.negSucc 12429358339, Int.ofNat 42386590472, Int.ofNat 58862213637, Int.ofNat 29077913515, Int.negSucc 8001191627,
    Int.negSucc 32660764934, Int.negSucc 36243392754, Int.negSucc 27164368216, Int.negSucc 16744690115, Int.negSucc 8242408342, Int.negSucc 3668994235, Int.negSucc 1353622083, Int.negSucc 467285097
],
  [
    Int.negSucc 75516603941734114, Int.ofNat 135801818305759019, Int.negSucc 95763572101543017, Int.ofNat 45246385943771999, Int.negSucc 751568359011135, Int.negSucc 25993012933562820, Int.ofNat 32014972587083355, Int.negSucc 22577858157015975,
    Int.ofNat 7124459832429247, Int.ofNat 5711291720349529, Int.negSucc 11451334937677114, Int.ofNat 10298600518296381, Int.negSucc 5379627501594505, Int.ofNat 246004810196254, Int.ofNat 2906040911300918, Int.negSucc 3684615668852364,
    Int.ofNat 2901448481434119, Int.negSucc 1648786218923157, Int.ofNat 657608227150338, Int.negSucc 143073809105911, Int.negSucc 15104792831064, Int.ofNat 18210164005660, Int.ofNat 2114959270890, Int.negSucc 5880050109823,
    Int.ofNat 421696604454, Int.ofNat 2543920352664, Int.negSucc 1176539902170, Int.negSucc 582058036845, Int.ofNat 827373316837, Int.negSucc 47105067247, Int.negSucc 222750912638, Int.negSucc 7565052554,
    Int.ofNat 274738150303, Int.negSucc 174045303637, Int.negSucc 164547941171, Int.ofNat 252102276477, Int.negSucc 221630101765, Int.negSucc 36382287639, Int.ofNat 107515210060, Int.negSucc 140732019545,
    Int.ofNat 109489200496, Int.ofNat 15003332177, Int.negSucc 17455725437, Int.ofNat 144639028421, Int.negSucc 60056120161, Int.negSucc 15285991256, Int.ofNat 76538876590, Int.negSucc 123207048141,
    Int.negSucc 62913850716, Int.ofNat 79773786266, Int.negSucc 53203820519, Int.negSucc 39513683464, Int.ofNat 155926471402, Int.ofNat 51842187267, Int.negSucc 110330977409, Int.ofNat 30728268422,
    Int.ofNat 51789092972, Int.negSucc 138114159703, Int.negSucc 68601659276, Int.ofNat 151133782486, Int.ofNat 114930242773, Int.negSucc 74360792906, Int.negSucc 104964107335, Int.ofNat 35335298787,
    Int.ofNat 96106955867, Int.negSucc 15494264813, Int.negSucc 89929524468, Int.negSucc 14767712531, Int.ofNat 84473364489, Int.ofNat 112751976896, Int.ofNat 62893753665, Int.negSucc 19130103301,
    Int.negSucc 65277087455, Int.negSucc 71502363286, Int.negSucc 55275390186, Int.negSucc 32598080750, Int.negSucc 16821027797, Int.negSucc 7099262907, Int.negSucc 2763660090, Int.negSucc 900170887
],
  [
    Int.ofNat 8509933806354011, Int.negSucc 10122425682123265, Int.negSucc 7253956202016509, Int.ofNat 26900202171371389, Int.negSucc 39930484200304600, Int.ofNat 41096120366501884, Int.negSucc 30899685351231887, Int.ofNat 14620143734931385,
    Int.ofNat 848699709909778, Int.negSucc 10387813447729504, Int.ofNat 12508638491964853, Int.negSucc 9068247413516108, Int.ofNat 3495612453983823, Int.ofNat 1191941585048158, Int.negSucc 3542037654179633, Int.ofNat 3686329556039961,
    Int.negSucc 2615817503313618, Int.ofNat 1351275254745335, Int.negSucc 468668861809322, Int.ofNat 62742287311136, Int.ofNat 33591989439284, Int.negSucc 16530805158095, Int.negSucc 4583964844974, Int.ofNat 5855685504965,
    Int.ofNat 187704792100, Int.negSucc 2377535749718, Int.ofNat 715849497161, Int.ofNat 983797551327, Int.negSucc 751841856064, Int.negSucc 90662843503, Int.ofNat 501690325661, Int.negSucc 195648992672,
    Int.negSucc 94187523853, Int.ofNat 77380427569, Int.ofNat 4751554001, Int.negSucc 71220491289, Int.negSucc 105462319190, Int.ofNat 89608912424, Int.negSucc 41299602148, Int.negSucc 110576286304,
    Int.ofNat 159859825630, Int.negSucc 1582976277, Int.negSucc 68231023031, Int.ofNat 187728325844, Int.negSucc 32388644208, Int.negSucc 91469894830, Int.ofNat 131175208175, Int.negSucc 111490525649,
    Int.negSucc 124827130007, Int.ofNat 128372311280, Int.negSucc 53323730828, Int.negSucc 65127161730, Int.ofNat 182329269431, Int.ofNat 40697514975, Int.negSucc 118306534758, Int.ofNat 38550383796,
    Int.ofNat 52291304437, Int.negSucc 134945831048, Int.negSucc 81577111362, Int.ofNat 159312475832, Int.ofNat 130426359410, Int.negSucc 98775982476, Int.negSucc 104118238138, Int.ofNat 57059653290,
    Int.ofNat 80542265262, Int.negSucc 19959168323, Int.negSucc 77456117523, Int.negSucc 22076172283, Int.ofNat 86426949105, Int.ofNat 117484690061, Int.ofNat 56298150604, Int.negSucc 17873711780,
    Int.negSucc 65991809281, Int.negSucc 72363352616, Int.negSucc 53804261300, Int.negSucc 32968516163, Int.negSucc 16157892422, Int.negSucc 7151791549, Int.negSucc 2630388195, Int.negSucc 902447479
],
  [
    Int.ofNat 58925588195624253, Int.negSucc 115032477441404075, Int.ofNat 106191409918549490, Int.negSucc 90734378455273233, Int.ofNat 69104236808267686, Int.negSucc 43718019890952666, Int.ofNat 18770702501177963, Int.ofNat 1153701880583171,
    Int.negSucc 12913451371869580, Int.ofNat 16029886129128363, Int.negSucc 12639387377637606, Int.ofNat 6288279715466930, Int.negSucc 316512309212576, Int.negSucc 3318856186032783, Int.ofNat 4317364869578637, Int.negSucc 3520416959200713,
    Int.ofNat 2089353231726536, Int.negSucc 872570845934239, Int.ofNat 187966430589987, Int.ofNat 45541676307086, Int.negSucc 52657280799719, Int.ofNat 10678153456740, Int.ofNat 8477238258486, Int.negSucc 5092214368165,
    Int.negSucc 1650862160071, Int.ofNat 2812157362236, Int.negSucc 435226453951, Int.negSucc 963415538442, Int.ofNat 647659166134, Int.ofNat 200041289940, Int.negSucc 244975749093, Int.negSucc 115480504217,
    Int.ofNat 321718959322, Int.negSucc 136992989863, Int.negSucc 207877625897, Int.ofNat 244202780188, Int.negSucc 188236688930, Int.negSucc 47756379075, Int.ofNat 92500450305, Int.negSucc 120354230879,
    Int.ofNat 112497061348, Int.negSucc 970358168, Int.negSucc 5547888393, Int.ofNat 150010883294, Int.negSucc 78287306505, Int.negSucc 6739866423, Int.ofNat 79548440725, Int.negSucc 139225395163,
    Int.negSucc 51365577896, Int.ofNat 85301189554, Int.negSucc 64007718631, Int.negSucc 29274051168, Int.ofNat 160707641339, Int.ofNat 39236628737, Int.negSucc 109840645289, Int.ofNat 37283789059,
    Int.ofNat 45506689126, Int.negSucc 143424294057, Int.negSucc 58354865302, Int.ofNat 159425899079, Int.ofNat 105337156611, Int.negSucc 82603981251, Int.negSucc 98557135635, Int.ofNat 40702333675,
    Int.ofNat 92986547052, Int.negSucc 19502825179, Int.negSucc 90171756854, Int.negSucc 10212209167, Int.ofNat 88976693197, Int.ofNat 111681766348, Int.ofNat 58950355727, Int.negSucc 22425956178,
    Int.negSucc 66877209744, Int.negSucc 71124938041, Int.negSucc 54202777354, Int.negSucc 31613090062, Int.negSucc 16128870824, Int.negSucc 6758414209, Int.negSucc 2600156674, Int.negSucc 842327648
],
  [
    Int.negSucc 89873149051875774, Int.ofNat 169798980359519231, Int.negSucc 142101426323100005, Int.ofNat 102539226423944855, Int.negSucc 59220951254480231, Int.ofNat 20360459648034494, Int.ofNat 7846403143768980, Int.negSucc 22681163507103262,
    Int.ofNat 25198708390648591, Int.negSucc 19289052883288008, Int.ofNat 9932004969882110, Int.negSucc 1396247134712194, Int.negSucc 3914865622350988, Int.ofNat 5641253243354227, Int.negSucc 4832779835434488, Int.ofNat 2989742419685483,
    Int.negSucc 1287701619120331, Int.ofNat 253977613342188, Int.ofNat 133412774836090, Int.negSucc 150096039907662, Int.ofNat 60208118214408, Int.ofNat 827973102659, Int.negSucc 12796015679687, Int.ofNat 3513904892127,
    Int.ofNat 3234607959414, Int.negSucc 2430145258108, Int.negSucc 477039270351, Int.ofNat 1471223613189, Int.negSucc 444293172549, Int.negSucc 417706010318, Int.ofNat 478346051256, Int.negSucc 33833509263,
    Int.negSucc 135325224196, Int.negSucc 20867257811, Int.ofNat 88557184649, Int.negSucc 64225284294, Int.negSucc 166828155173, Int.ofNat 133067092346, Int.negSucc 39194753076, Int.negSucc 123745206458,
    Int.ofNat 171515184800, Int.negSucc 2689057824, Int.negSucc 61252282266, Int.ofNat 176423557166, Int.negSucc 34752940127, Int.negSucc 82351423191, Int.ofNat 116209932174, Int.negSucc 112060655492,
    Int.negSucc 112667711663, Int.ofNat 123272149549, Int.negSucc 55555841433, Int.negSucc 53121412845, Int.ofNat 184853241731, Int.ofNat 27211961227, Int.negSucc 118981283357, Int.ofNat 46394630011,
    Int.ofNat 42567841366, Int.negSucc 139272795527, Int.negSucc 65864266036, Int.ofNat 165711402601, Int.ofNat 119582645910, Int.negSucc 107747905058, Int.negSucc 100056485718, Int.ofNat 66785241167,
    Int.ofNat 78696432561, Int.negSucc 29652632547, Int.negSucc 76682893317, Int.negSucc 13490229873, Int.ofNat 91146219873, Int.ofNat 116377594110, Int.ofNat 50644558656, Int.negSucc 23389129631,
    Int.negSucc 67853986552, Int.negSucc 71879335702, Int.negSucc 52208735910, Int.negSucc 31420946917, Int.negSucc 15202214815, Int.negSucc 6614168029, Int.negSucc 2410382762, Int.negSucc 811591458
],
  [
    Int.ofNat 71093949612246227, Int.negSucc 130049057525186882, Int.ofNat 97187594186827888, Int.negSucc 52964059667001610, Int.ofNat 9179424674715651, Int.ofNat 23951581502928046, Int.negSucc 40886164699259088, Int.ofNat 41796897478089672,
    Int.negSucc 31424344850587560, Int.ofNat 16510526774090372, Int.negSucc 3064672263999244, Int.negSucc 5437229911002023, Int.ofNat 8425068274399958, Int.negSucc 7408307591095396, Int.ofNat 4632344503356380, Int.negSucc 1939205302455130,
    Int.ofNat 237291609709278, Int.ofNat 419009052381202, Int.negSucc 424345385042458, Int.ofNat 213786808479157, Int.negSucc 45028758607298, Int.negSucc 18240226297065, Int.ofNat 15866058333994, Int.negSucc 146219957135,
    Int.negSucc 5277411464484, Int.ofNat 2219688281161, Int.ofNat 1217496873373, Int.negSucc 1364563758481, Int.ofNat 85905680449, Int.ofNat 624599156361, Int.negSucc 178687510788, Int.negSucc 339714276672,
    Int.ofNat 363538106101, Int.negSucc 36920490124, Int.negSucc 275636156319, Int.ofNat 201846292475, Int.negSucc 115689087260, Int.negSucc 58791821457, Int.ofNat 52783569716, Int.negSucc 79145748893,
    Int.ofNat 121942914393, Int.negSucc 34008843324, Int.ofNat 15985884124, Int.ofNat 161013742077, Int.negSucc 112454292432, Int.ofNat 7930236513, Int.ofNat 85524211965, Int.negSucc 168574760138,
    Int.negSucc 29655888018, Int.ofNat 95713087401, Int.negSucc 83997973895, Int.negSucc 8897915037, Int.ofNat 168543058081, Int.ofNat 13849178735, Int.negSucc 107462051050, Int.ofNat 49774820890,
    Int.ofNat 32198843377, Int.negSucc 152253183015, Int.negSucc 37332859302, Int.ofNat 174291694404, Int.ofNat 85324931794, Int.negSucc 98320324941, Int.negSucc 84566011265, Int.ofNat 51244237176,
    Int.ofNat 85416759655, Int.negSucc 27397256912, Int.negSucc 89439022796, Int.negSucc 925875964, Int.ofNat 97391644060, Int.ofNat 108983630690, Int.ofNat 50788961049, Int.negSucc 28799944763,
    Int.negSucc 69735157391, Int.negSucc 70190117722, Int.negSucc 51996740042, Int.negSucc 29678253726, Int.negSucc 14798453087, Int.negSucc 6114004111, Int.negSucc 2296507545, Int.negSucc 736037100
],
  [
    Int.negSucc 18652684557383233, Int.ofNat 27748345559269266, Int.negSucc 2732247920184150, Int.negSucc 28366956319931468, Int.ofNat 54443247552033520, Int.negSucc 67147436355666379, Int.ofNat 63827774741798780, Int.negSucc 47777525557085763,
    Int.ofNat 26016865325297817, Int.negSucc 5952146277446633, Int.negSucc 7443522430238944, Int.ofNat 12819974442092751, Int.negSucc 11882609951493603, Int.ofNat 7768390397223611, Int.negSucc 3372039379152562, Int.ofNat 359525248743891,
    Int.ofNat 935734484771182, Int.negSucc 1020336331246263, Int.ofNat 609971566959546, Int.negSucc 210115604251000, Int.ofNat 5610087540668, Int.ofNat 36715709997680, Int.negSucc 14883843327560, Int.negSucc 4856826382969,
    Int.ofNat 6709628054621, Int.negSucc 724295843519, Int.negSucc 2506739737061, Int.ofNat 1624545579001, Int.ofNat 341324192368, Int.negSucc 801561858669, Int.ofNat 257582376450, Int.ofNat 235959613997,
    Int.negSucc 119154949923, Int.negSucc 216800313548, Int.ofNat 194625321428, Int.negSucc 16339471013, Int.negSucc 266374411111, Int.ofNat 181771079273, Int.negSucc 22966305672, Int.negSucc 138105332504,
    Int.ofNat 177919078738, Int.negSucc 2188245419, Int.negSucc 42131927227, Int.ofNat 149347604595, Int.negSucc 39104726346, Int.negSucc 60560200721, Int.ofNat 85274211439, Int.negSucc 112024344377,
    Int.negSucc 86633120284, Int.ofNat 109702763853, Int.negSucc 58702520207, Int.negSucc 29645128558, Int.ofNat 184277107391, Int.ofNat 4155369152, Int.negSucc 116302435758, Int.ofNat 57951102558,
    Int.ofNat 24283360329, Int.negSucc 143469986189, Int.negSucc 37330722743, Int.ofNat 172748784945, Int.ofNat 98660703410, Int.negSucc 119544070437, Int.negSucc 91128467968, Int.ofNat 80944216719,
    Int.ofNat 74373054556, Int.negSucc 45070088081, Int.negSucc 74274483531, Int.ofNat 1469277829, Int.ofNat 98158629480, Int.ofNat 113262380758, Int.ofNat 41005930135, Int.negSucc 32207258600,
    Int.negSucc 70465645238, Int.negSucc 70713248404, Int.negSucc 49489822542, Int.negSucc 28899659452, Int.negSucc 13693082100, Int.negSucc 5786017486, Int.negSucc 2077166099, Int.negSucc 677301205
],
  [
    Int.negSucc 34812774895280698, Int.ofNat 74012205486481020, Int.negSucc 84415145076919992, Int.ofNat 94007386495899628, Int.negSucc 95434973024404537, Int.ofNat 84545344073120492, Int.negSucc 62372429715503753, Int.ofNat 34489104310812083,
    Int.negSucc 8288480267552197, Int.negSucc 10246826936462565, Int.ofNat 18672236965762421, Int.negSucc 18300237896460225, Int.ofNat 12789029350671118, Int.negSucc 6119821750948397, Int.ofNat 1029772126731813, Int.ofNat 1529292233344982,
    Int.negSucc 2000280346718845, Int.ofNat 1403506032046806, Int.negSucc 631423281979322, Int.ofNat 131003012286100, Int.ofNat 49554825098235, Int.negSucc 49360260730772, Int.ofNat 8016080104375, Int.ofNat 11119312208455,
    Int.negSucc 7152792112636, Int.negSucc 1027558781039, Int.ofNat 3328154332354, Int.negSucc 947141919319, Int.negSucc 1022072413195, Int.ofNat 951745850355, Int.ofNat 155589383234, Int.negSucc 624612523065,
    Int.ofNat 286175820996, Int.ofNat 148096348940, Int.negSucc 312342733447, Int.ofNat 80040197720, Int.negSucc 6581125870, Int.negSucc 43232366061, Int.negSucc 24511998533, Int.negSucc 21636005678,
    Int.ofNat 143838201252, Int.negSucc 82416610920, Int.ofNat 40695083650, Int.ofNat 176634571390, Int.negSucc 155413612110, Int.ofNat 23084938090, Int.ofNat 93280172001, Int.negSucc 204016852572,
    Int.negSucc 1331288820, Int.ofNat 108836470179, Int.negSucc 108728880254, Int.ofNat 20783085402, Int.ofNat 175419035866, Int.negSucc 23623988407, Int.negSucc 100506218974, Int.ofNat 66268241985,
    Int.ofNat 10875116614, Int.negSucc 160502051866, Int.negSucc 5181731772, Int.ofNat 191704670493, Int.ofNat 53971906544, Int.negSucc 119443634511, Int.negSucc 61208928070, Int.ofNat 66266876566,
    Int.ofNat 71042229692, Int.negSucc 38748353631, Int.negSucc 85307113110, Int.ofNat 13284085861, Int.ofNat 108352613088, Int.ofNat 103599139297, Int.ofNat 38007278465, Int.negSucc 37762062294,
    Int.negSucc 73166590656, Int.negSucc 68372856687, Int.negSucc 48570483428, Int.negSucc 26874603446, Int.negSucc 12938474062, Int.negSucc 5236710575, Int.negSucc 1895456489, Int.negSucc 598050593
]
]

private def c2_LHA_5_r0_e0_p1 : List (List Int) := [
  [
    Int.ofNat 61173770042833697, Int.negSucc 121764073770355836, Int.ofNat 118562960683236324, Int.negSucc 109432117889095374, Int.ofNat 91657960360926798, Int.negSucc 65456602441852310, Int.ofNat 34713979073782745, Int.negSucc 5667296889649942,
    Int.negSucc 15714068455237738, Int.ofNat 26181185109643321, Int.negSucc 26237100068229045, Int.ofNat 19386518925096068, Int.negSucc 10231120282785687, Int.ofNat 2516734947091287, Int.ofNat 1955432006896893, Int.negSucc 3289075651588657,
    Int.ofNat 2679206596803295, Int.negSucc 1456477903331985, Int.ofNat 476553879279224, Int.ofNat 353321390796, Int.negSucc 99410976809444, Int.ofNat 47131953274624, Int.ofNat 5510403157085, Int.negSucc 16704255106177,
    Int.ofNat 5396995568660, Int.ofNat 4033580522743, Int.negSucc 4140953272720, Int.ofNat 445586913273, Int.ofNat 1558608177763, Int.negSucc 818274577082, Int.negSucc 324136505040, Int.ofNat 493793501364,
    Int.ofNat 80640814503, Int.negSucc 499370094395, Int.ofNat 244798222172, Int.ofNat 109497886538, Int.negSucc 375360921357, Int.ofNat 195227665657, Int.ofNat 16786863214, Int.negSucc 135327164941,
    Int.ofNat 160857306716, Int.negSucc 741452718, Int.ofNat 541937736, Int.ofNat 97593436637, Int.negSucc 47916681509, Int.negSucc 17682792035, Int.ofNat 32428359151, Int.negSucc 110974344394,
    Int.negSucc 39718925250, Int.ofNat 81895141665, Int.negSucc 61994944653, Int.ofNat 9067625256, Int.ofNat 173819319955, Int.negSucc 28377119449, Int.negSucc 104959813942, Int.ofNat 70439129919,
    Int.negSucc 4772694952, Int.negSucc 142879454223, Int.ofNat 6358626184, Int.ofNat 174881338302, Int.ofNat 64169550044, Int.negSucc 129082933553, Int.negSucc 74354494318, Int.ofNat 95850416611,
    Int.ofNat 65775813183, Int.negSucc 64396413406, Int.negSucc 68573721316, Int.ofNat 23251008161, Int.ofNat 106043041953, Int.ofNat 106349391373, Int.ofNat 27241358297, Int.negSucc 43621885152,
    Int.negSucc 73109438419, Int.negSucc 68398345449, Int.negSucc 45604539011, Int.negSucc 25516112704, Int.negSucc 11754753851, Int.negSucc 4761704260, Int.negSucc 1674975344, Int.negSucc 521205712
],
  [
    Int.negSucc 52062479715143012, Int.ofNat 100725838476074892, Int.negSucc 90231009186412568, Int.ofNat 72317891203165867, Int.negSucc 47897839711169625, Int.ofNat 20030395813128069, Int.ofNat 6369084518507425, Int.negSucc 26099514509977313,
    Int.ofNat 35720047326732293, Int.negSucc 34929378447667414, Int.ofNat 26518568461661400, Int.negSucc 14980003072332414, Int.ofNat 4575409771215529, Int.ofNat 2141328104069111, Int.negSucc 4751814365200444, Int.ofNat 4400136898241109,
    Int.negSucc 2760086050843395, Int.ofNat 1156663364763145, Int.negSucc 193757655191178, Int.negSucc 137245653478468, Int.ofNat 121517291891009, Int.negSucc 26678411163164, Int.negSucc 21998549916262, Int.ofNat 18965266949146,
    Int.negSucc 1100189013204, Int.negSucc 6703669583402, Int.ofNat 3738927817441, Int.ofNat 1164953508668, Int.negSucc 2238693069846, Int.ofNat 627812659573, Int.ofNat 815657013575, Int.negSucc 739655620030,
    Int.negSucc 48064291237, Int.ofNat 366614776524, Int.negSucc 213354607099, Int.negSucc 152850378296, Int.ofNat 103292401857, Int.ofNat 35790637423, Int.negSucc 139144517765, Int.ofNat 34732882918,
    Int.ofNat 182064667738, Int.negSucc 134148696949, Int.ofNat 56100292449, Int.ofNat 190882233586, Int.negSucc 191119471899, Int.ofNat 29435708752, Int.ofNat 98251356567, Int.negSucc 230960348823,
    Int.ofNat 27024210126, Int.ofNat 119401853118, Int.negSucc 129111814934, Int.ofNat 57113780179, Int.ofNat 174272108971, Int.negSucc 69668174034, Int.negSucc 85391440296, Int.ofNat 82325161613,
    Int.negSucc 18648989182, Int.negSucc 161025201377, Int.ofNat 36871806658, Int.ofNat 204406356874, Int.ofNat 11753588631, Int.negSucc 141672007575, Int.negSucc 27359301430, Int.ofNat 83974640390,
    Int.ofNat 47259582763, Int.negSucc 52456518573, Int.negSucc 74325732431, Int.ofNat 32301000702, Int.ofNat 119435491342, Int.ofNat 94116662585, Int.ofNat 20373154614, Int.negSucc 48462934124,
    Int.negSucc 76170754544, Int.negSucc 65275146793, Int.negSucc 43875637039, Int.negSucc 23345615226, Int.negSucc 10710788715, Int.negSucc 4222372994, Int.negSucc 1451538952, Int.negSucc 448827579
],
  [
    Int.ofNat 19833404313580799, Int.negSucc 36030260138232651, Int.ofNat 25500934012595388, Int.negSucc 9410391764274031, Int.negSucc 9640759394727244, Int.ofNat 27870620475492538, Int.negSucc 41156529221167973, Int.ofNat 46423221271011638,
    Int.negSucc 42892504222253250, Int.ofNat 32455291071776161, Int.negSucc 18890322517976101, Int.ofNat 6303581518572331, Int.ofNat 2409567956501716, Int.negSucc 6357213010724811, Int.ofNat 6447548052469178, Int.negSucc 4494339964957097,
    Int.ofNat 2213602857366412, Int.negSucc 607004945821637, Int.negSucc 113404614695400, Int.ofNat 222338591271218, Int.negSucc 99717301285226, Int.negSucc 8916980021888, Int.ofNat 35960638743973, Int.negSucc 15498481328972,
    Int.negSucc 5302462360897, Int.ofNat 8974712381776, Int.negSucc 2491331540328, Int.negSucc 2402778096918, Int.ofNat 2267427444292, Int.ofNat 104427167305, Int.negSucc 1133877676944, Int.ofNat 421618152802,
    Int.ofNat 543335889088, Int.negSucc 733155228190, Int.ofNat 118381399304, Int.ofNat 308827207837, Int.negSucc 416164487668, Int.ofNat 124871291788, Int.ofNat 70249346675, Int.negSucc 83475926369,
    Int.ofNat 103962944903, Int.negSucc 7103301707, Int.ofNat 78914193957, Int.ofNat 17964193553, Int.negSucc 67242613745, Int.ofNat 52769183286, Int.negSucc 43347204594, Int.negSucc 109930900382,
    Int.ofNat 33044501257, Int.ofNat 36282975330, Int.negSucc 64265476857, Int.ofNat 64590638151, Int.ofNat 145544463098, Int.negSucc 68145941934, Int.negSucc 79118164804, Int.ofNat 79268289274,
    Int.negSucc 45368834136, Int.negSucc 131248809863, Int.ofNat 65660969307, Int.ofNat 164781250001, Int.ofNat 13245642166, Int.negSucc 129162711492, Int.negSucc 46413799492, Int.ofNat 105556954285,
    Int.ofNat 50714094490, Int.negSucc 83862092979, Int.negSucc 57417114969, Int.ofNat 51397221390, Int.ofNat 112604947541, Int.ofNat 93480633985, Int.ofNat 9509840681, Int.negSucc 56412487527,
    Int.negSucc 74849126597, Int.negSucc 64434610536, Int.negSucc 40576805065, Int.negSucc 21463807867, Int.negSucc 9554632864, Int.negSucc 3657198371, Int.negSucc 1254547445, Int.negSucc 366351364
],
  [
    Int.ofNat 13759861039267185, Int.negSucc 29680993965288953, Int.ofNat 35608504449364679, Int.negSucc 43668258814523947, Int.ofNat 51348672923766892, Int.negSucc 55804441954903104, Int.ofNat 54746147174435983, Int.negSucc 47374035891515907,
    Int.ofNat 34862715132108922, Int.negSucc 20046576873524532, Int.ofNat 6364410703152242, Int.ofNat 3444163942890325, Int.negSucc 8256786002326572, Int.ofNat 8692198212986308, Int.negSucc 6489496563856954, Int.ofNat 3562763169524614,
    Int.negSucc 1243676252489866, Int.ofNat 9163640931491, Int.ofNat 327951214455029, Int.negSucc 218559343139447, Int.ofNat 38859949081703, Int.ofNat 45767217650636, Int.negSucc 39141835024943, Int.ofNat 5293961653283,
    Int.ofNat 12259837189599, Int.negSucc 8859386495578, Int.negSucc 303132781453, Int.ofNat 4180925249695, Int.negSucc 2116007653742, Int.negSucc 742459969857, Int.ofNat 1377043338935, Int.negSucc 295235794441,
    Int.negSucc 631145116399, Int.ofNat 418678034121, Int.ofNat 127947085112, Int.negSucc 447803376312, Int.ofNat 129807441758, Int.ofNat 198337736180, Int.negSucc 253140723220, Int.ofNat 58279671642,
    Int.ofNat 226185185360, Int.negSucc 159085659246, Int.ofNat 46203986042, Int.ofNat 187128151100, Int.negSucc 192446205836, Int.ofNat 16268536282, Int.ofNat 89834107683, Int.negSucc 226248652561,
    Int.ofNat 46161830459, Int.ofNat 117677326397, Int.negSucc 130579688580, Int.ofNat 94433526711, Int.ofNat 154963157854, Int.negSucc 115721942135, Int.negSucc 58686733351, Int.ofNat 89953861280,
    Int.negSucc 54168760613, Int.negSucc 143436649165, Int.ofNat 84117448440, Int.ofNat 201328235977, Int.negSucc 37356011690, Int.negSucc 157480048960, Int.ofNat 15459511925, Int.ofNat 100702355213,
    Int.ofNat 12711007836, Int.negSucc 66254313240, Int.negSucc 52665481015, Int.ofNat 55204525950, Int.ofNat 126953627425, Int.ofNat 79064479839, Int.negSucc 1744772202, Int.negSucc 59620217852,
    Int.negSucc 77524692122, Int.negSucc 60535368324, Int.negSucc 37982896905, Int.negSucc 19310417653, Int.negSucc 8320664410, Int.negSucc 3179152420, Int.negSucc 1020842743, Int.negSucc 308116851
],
  [
    Int.negSucc 31820033541458192, Int.ofNat 63949089221999020, Int.negSucc 64472761035778030, Int.ofNat 64111351929056736, Int.negSucc 61413543911326448, Int.ofNat 55131010757536217, Int.negSucc 44843878557043488, Int.ofNat 31379891292879915,
    Int.negSucc 16757904974782728, Int.ofNat 3576931963301522, Int.ofNat 5916185622347439, Int.negSucc 10643798787145447, Int.ofNat 10994202103166944, Int.negSucc 8481214340769504, Int.ofNat 4986132886152052, Int.negSucc 2000677104208591,
    Int.ofNat 218619360831736, Int.ofNat 417933740056041, Int.negSucc 372257038509140, Int.ofNat 127551788101231, Int.ofNat 37470970916231, Int.negSucc 67787368312688, Int.ofNat 28335170046655, Int.ofNat 8844656863875,
    Int.negSucc 16561714996601, Int.ofNat 6112210803252, Int.ofNat 3630972390682, Int.negSucc 4638219008532, Int.ofNat 840607197594, Int.ofNat 1864522756081, Int.negSucc 1421217036488, Int.negSucc 313231975035,
    Int.ofNat 1069354386557, Int.negSucc 625081636996, Int.negSucc 252918381170, Int.ofNat 466963385766, Int.negSucc 273288135750, Int.negSucc 43558333202, Int.ofNat 90671295871, Int.ofNat 48242240983,
    Int.ofNat 11816668563, Int.negSucc 40342269906, Int.ofNat 193100338019, Int.negSucc 75472737259, Int.negSucc 105394754131, Int.ofNat 145990187858, Int.negSucc 130027934387, Int.negSucc 111164766304,
    Int.ofNat 127303477360, Int.negSucc 23149396550, Int.negSucc 63280735829, Int.ofNat 131482727244, Int.ofNat 93382359466, Int.negSucc 108615991674, Int.negSucc 35548099121, Int.ofNat 78147946859,
    Int.negSucc 93694420162, Int.negSucc 102193454362, Int.ofNat 135681692361, Int.ofNat 135157346054, Int.negSucc 53498008722, Int.negSucc 111766943738, Int.negSucc 5189615396, Int.ofNat 102181128301,
    Int.ofNat 27321240561, Int.negSucc 97105817564, Int.negSucc 38549489117, Int.ofNat 83503067246, Int.ofNat 114867254988, Int.ofNat 72703298510, Int.negSucc 11418724872, Int.negSucc 68756467806,
    Int.negSucc 74650479474, Int.negSucc 58449013165, Int.negSucc 34558239359, Int.negSucc 17030387576, Int.negSucc 7289037849, Int.negSucc 2592644546, Int.negSucc 863832758, Int.negSucc 232054718
],
  [
    Int.ofNat 30256461095749225, Int.negSucc 59597541004418906, Int.ofNat 56700582847438283, Int.negSucc 51466166720557154, Int.ofNat 43594890781976519, Int.negSucc 33188753814472906, Int.ofNat 21023414442534840, Int.negSucc 8575943606795716,
    Int.negSucc 2292369253437270, Int.ofNat 9918463731964038, Int.negSucc 13438306596337499, Int.ofNat 13100839448232232, Int.negSucc 10125258440337875, Int.ofNat 6167583740223507, Int.negSucc 2674321851777333, Int.ofNat 434468794409893,
    Int.ofNat 495428849639122, Int.negSucc 543134958003978, Int.ofNat 250570570706440, Int.ofNat 4414379440884, Int.negSucc 93135494393759, Int.ofNat 61838403447580, Int.negSucc 4630740540270, Int.negSucc 22077123644647,
    Int.ofNat 16141786480439, Int.negSucc 521875464088, Int.negSucc 6785147100943, Int.ofNat 4401421856382, Int.ofNat 571590833828, Int.negSucc 2311976424713, Int.ofNat 869763706800, Int.ofNat 836244783276,
    Int.negSucc 1060754467614, Int.ofNat 19737050038, Int.ofNat 661946018282, Int.negSucc 612973932614, Int.negSucc 17940332983, Int.ofNat 391145495259, Int.negSucc 279014598231, Int.ofNat 23180707642,
    Int.ofNat 235200162938, Int.negSucc 112264356663, Int.ofNat 3575985500, Int.ofNat 134822335012, Int.negSucc 127693568215, Int.negSucc 21339761803, Int.ofNat 51119483289, Int.negSucc 163129987054,
    Int.ofNat 47391595947, Int.ofNat 90476841913, Int.negSucc 96008837359, Int.ofNat 123463961211, Int.ofNat 106686068516, Int.negSucc 147187644729, Int.negSucc 19206998383, Int.ofNat 78151977403,
    Int.negSucc 89385019593, Int.negSucc 95917416010, Int.ofNat 126738264298, Int.ofNat 168679754916, Int.negSucc 83914004413, Int.negSucc 155922302789, Int.ofNat 60737730704, Int.ofNat 110350500031,
    Int.negSucc 30463278558, Int.negSucc 76242655952, Int.negSucc 17555775133, Int.ofNat 79674930211, Int.ofNat 126135475056, Int.ofNat 57396862640, Int.negSucc 26899405777, Int.negSucc 69527110939,
    Int.negSucc 75989375279, Int.negSucc 53964567426, Int.negSucc 31154278295, Int.negSucc 15062212015, Int.negSucc 5994110585, Int.negSucc 2210902572, Int.negSucc 650044308, Int.negSucc 190885153
],
  [
    Int.negSucc 16270129201834714, Int.ofNat 31333251962808543, Int.negSucc 27752774558001931, Int.ofNat 21966492985924171, Int.negSucc 14384754819922633, Int.ofNat 5768452646091829, Int.ofNat 2765025640901210, Int.negSucc 9914667040231871,
    Int.ofNat 14533323175422744, Int.negSucc 16013456001317200, Int.ofNat 14531425099120987, Int.negSucc 11005851067668328, Int.ofNat 6756245291012682, Int.negSucc 3016265187031027, Int.ofNat 529693914128106, Int.ofNat 589874673659924,
    Int.negSucc 713094069227454, Int.ofNat 386252556767559, Int.negSucc 46460325164707, Int.negSucc 111468082254033, Int.ofNat 102226695168724, Int.negSucc 29640804377083, Int.negSucc 21260701817517, Int.ofNat 27387465762419,
    Int.negSucc 9122140626566, Int.negSucc 6179600583407, Int.ofNat 8215734193133, Int.negSucc 2180926209188, Int.negSucc 2649041880139, Int.ofNat 2720051405650, Int.negSucc 243277575367, Int.negSucc 1432808320117,
    Int.ofNat 1034543283181, Int.ofNat 63944388224, Int.negSucc 694136682186, Int.ofNat 353777478695, Int.ofNat 108957780146, Int.negSucc 226946794055, Int.ofNat 7553046919, Int.ofNat 245690070521,
    Int.negSucc 68964822016, Int.negSucc 117617672979, Int.ofNat 308889732431, Int.negSucc 142265055256, Int.negSucc 164469600368, Int.ofNat 233207769016, Int.negSucc 195960432805, Int.negSucc 115167365716,
    Int.ofNat 220212559222, Int.negSucc 79704675564, Int.negSucc 54596126411, Int.ofNat 191884110990, Int.ofNat 18001595126, Int.negSucc 137164213252, Int.ofNat 21438055424, Int.ofNat 60457070221,
    Int.negSucc 137419713347, Int.negSucc 52364210109, Int.ofNat 201943966117, Int.ofNat 82549751285, Int.negSucc 127949949261, Int.negSucc 71414581413, Int.ofNat 47616811501, Int.ofNat 77942591193,
    Int.negSucc 4574169736, Int.negSucc 95484751444, Int.negSucc 10484286830, Int.ofNat 114245523997, Int.ofNat 109351724974, Int.ofNat 43187812663, Int.negSucc 33878277863, Int.negSucc 78325756038,
    Int.negSucc 71584996175, Int.negSucc 50380005856, Int.negSucc 27870130170, Int.negSucc 12582545686, Int.negSucc 5158571865, Int.negSucc 1671359539, Int.negSucc 539160269, Int.negSucc 129978032
],
  [
    Int.ofNat 877572343353186, Int.negSucc 917518188937987, Int.negSucc 1481850253800089, Int.ofNat 5096022651124837, Int.negSucc 9344310865545837, Int.ofNat 13451602464782983, Int.negSucc 16567668555864732, Int.ofNat 17966480250052883,
    Int.negSucc 17277215697538101, Int.ofNat 14644438445546193, Int.negSucc 10723287813115906, Int.ofNat 6474608160607015, Int.negSucc 2833574985395714, Int.ofNat 395939848751020, Int.ofNat 731739874575248, Int.negSucc 863070405681017,
    Int.ofNat 503043730801317, Int.negSucc 96088668024377, Int.negSucc 124960450192744, Int.ofNat 143741224732944, Int.negSucc 62066345834524, Int.negSucc 13939298990489, Int.ofNat 38075937095984, Int.negSucc 21865639407854,
    Int.negSucc 1499580265456, Int.ofNat 11167732695328, Int.negSucc 6790690308820, Int.negSucc 822196345992, Int.ofNat 3809592941900, Int.negSucc 1799762348514, Int.negSucc 1125317134008, Int.ofNat 1826824185947,
    Int.negSucc 630530932168, Int.negSucc 828616055477, Int.ofNat 1007722100627, Int.negSucc 388708576406, Int.negSucc 307448219902, Int.ofNat 448751194453, Int.negSucc 125528572510, Int.negSucc 45477144972,
    Int.ofNat 139107730413, Int.ofNat 35458075373, Int.negSucc 50419847817, Int.negSucc 144059469, Int.ofNat 16793714438, Int.negSucc 71370806706, Int.negSucc 33537360118, Int.negSucc 27258020996,
    Int.ofNat 28966312000, Int.ofNat 27788539616, Int.negSucc 15299902178, Int.ofNat 132107767535, Int.ofNat 24690984108, Int.negSucc 146170930666, Int.ofNat 28777119620, Int.ofNat 37206439748,
    Int.negSucc 113180296514, Int.negSucc 10940790112, Int.ofNat 150111774542, Int.ofNat 94571486037, Int.negSucc 112873558591, Int.negSucc 124646431788, Int.ofNat 95602775144, Int.ofNat 104790992223,
    Int.negSucc 74201118439, Int.negSucc 76844671538, Int.ofNat 30393646299, Int.ofNat 101497177628, Int.ofNat 112045086234, Int.ofNat 29160629464, Int.negSucc 52236870122, Int.negSucc 76220927056,
    Int.negSucc 70639070037, Int.negSucc 45680915092, Int.negSucc 23872250087, Int.negSucc 10942115410, Int.negSucc 3941898866, Int.negSucc 1399460706, Int.negSucc 367525365, Int.negSucc 104731476
]
]

private def c2_LHA_5_r0_e0_p2 : List (List Int) := [
  [
    Int.ofNat 8309121487649388, Int.negSucc 16901399907098343, Int.ofNat 17654051913990625, Int.negSucc 18600734116724849, Int.ofNat 19333134977777193, Int.negSucc 19397219044042530, Int.ofNat 18415690079652495, Int.negSucc 16223503228222467,
    Int.ofNat 12963553948746537, Int.negSucc 9090745030584658, Int.ofNat 5254564273740242, Int.negSucc 2092522712941736, Int.ofNat 15055457619603, Int.ofNat 916907155213453, Int.negSucc 966678232362350, Int.ofNat 566388401483822,
    Int.negSucc 119170182708056, Int.negSucc 142077746334939, Int.ofNat 182787916669834, Int.negSucc 96098246805769, Int.negSucc 1799141749239, Int.ofNat 45991201207033, Int.negSucc 36033467402149, Int.ofNat 6506112729943,
    Int.ofNat 12359313250794, Int.negSucc 12239824264331, Int.ofNat 2842196716536, Int.ofNat 4093152847222, Int.negSucc 4170199239906, Int.ofNat 563574389711, Int.ofNat 1886410202654, Int.negSucc 1632153839220,
    Int.negSucc 115344585213, Int.ofNat 1025606856617, Int.negSucc 722078945671, Int.negSucc 173416366603, Int.ofNat 560964022286, Int.negSucc 241513227672, Int.negSucc 192337562784, Int.ofNat 397410706484,
    Int.negSucc 58573317991, Int.negSucc 219494545110, Int.ofNat 341693896057, Int.negSucc 125397598689, Int.negSucc 223922365754, Int.ofNat 256245969150, Int.negSucc 194413854183, Int.negSucc 114649807300,
    Int.ofNat 266591175291, Int.negSucc 104379074087, Int.negSucc 31309824154, Int.ofNat 214291766637, Int.negSucc 67889616358, Int.negSucc 136104471614, Int.ofNat 75363467267, Int.ofNat 22557705108,
    Int.negSucc 153571442177, Int.ofNat 13964444166, Int.ofNat 237916626847, Int.ofNat 12651473892, Int.negSucc 190807445254, Int.negSucc 10592268321, Int.ofNat 103278251385, Int.ofNat 29607733075,
    Int.negSucc 41472674769, Int.negSucc 70318355648, Int.ofNat 26111188212, Int.ofNat 135173891392, Int.ofNat 92837187061, Int.ofNat 6344316294, Int.negSucc 55194832053, Int.negSucc 82682961566,
    Int.negSucc 65102871641, Int.negSucc 40628557132, Int.negSucc 21000972200, Int.negSucc 8514163924, Int.negSucc 3335416542, Int.negSucc 960173785, Int.negSucc 299196812, Int.negSucc 62666750
],
  [
    Int.negSucc 9858098522681667, Int.ofNat 19607956471639828, Int.negSucc 19238231627178179, Int.ofNat 18486570927084259, Int.negSucc 17202732256542294, Int.ofNat 15272559968400463, Int.negSucc 12691423350829408, Int.ofNat 9615320122496554,
    Int.negSucc 6363908458768256, Int.ofNat 3355301464458508, Int.negSucc 987211446657044, Int.negSucc 494690220116682, Int.ofNat 1079194130718554, Int.negSucc 981468238885747, Int.ofNat 543471851390544, Int.negSucc 92524744752385,
    Int.negSucc 172516417325956, Int.ofNat 217019820696196, Int.negSucc 124249248105152, Int.ofNat 9557571805249, Int.ofNat 52359155287919, Int.negSucc 50523284339955, Int.ofNat 17293463137270, Int.ofNat 10694845278529,
    Int.negSucc 16989939120241, Int.ofNat 7793295508674, Int.ofNat 2805985795388, Int.negSucc 6015044504234, Int.ofNat 2699008951201, Int.ofNat 1524770510901, Int.negSucc 2806843859010, Int.ofNat 1151885041567,
    Int.ofNat 769537200268, Int.negSucc 1407822210799, Int.ofNat 617291126237, Int.ofNat 235609439402, Int.negSucc 465932513325, Int.ofNat 186040550159, Int.ofNat 178112303739, Int.negSucc 43892642411,
    Int.negSucc 105141178418, Int.ofNat 238582668080, Int.negSucc 57004530458, Int.negSucc 218743762064, Int.ofNat 201036620551, Int.negSucc 98919903442, Int.negSucc 158728486561, Int.ofNat 157589035708,
    Int.ofNat 2280494123, Int.negSucc 63537959597, Int.ofNat 98971265227, Int.ofNat 108484738173, Int.negSucc 78891608736, Int.negSucc 100202213459, Int.ofNat 72343192778, Int.negSucc 31790509438,
    Int.negSucc 111674043649, Int.ofNat 104158383125, Int.ofNat 139222758148, Int.negSucc 21464200800, Int.negSucc 107752637050, Int.negSucc 55663408566, Int.ofNat 102772366873, Int.ofNat 76331878043,
    Int.negSucc 103578282170, Int.negSucc 61807184610, Int.ofNat 84558081682, Int.ofNat 114560782465, Int.ofNat 81459411633, Int.negSucc 3800101904, Int.negSucc 73617537574, Int.negSucc 77864671835,
    Int.negSucc 61253346753, Int.negSucc 36193079299, Int.negSucc 16791571838, Int.negSucc 7285972329, Int.negSucc 2317488422, Int.negSucc 790426142, Int.negSucc 179491018, Int.negSucc 49548010
],
  [
    Int.ofNat 6761562766016543, Int.negSucc 13286362959965635, Int.ofNat 12572956814169790, Int.negSucc 11382870849936120, Int.ofNat 9741688577255270, Int.negSucc 7729799181467714, Int.ofNat 5502014876455601, Int.negSucc 3284739373021659,
    Int.ofNat 1339126349961980, Int.ofNat 103469849714959, Int.negSucc 914163648489580, Int.ofNat 1113381863322980, Int.negSucc 866093351454277, Int.ofNat 419776290724567, Int.negSucc 11038667145069, Int.negSucc 215835132250317,
    Int.ofNat 240440587968782, Int.negSucc 137646203488289, Int.ofNat 12930715298938, Int.ofNat 59672005321355, Int.negSucc 63730327392765, Int.ofNat 28065789246721, Int.ofNat 7914915919127, Int.negSucc 21324351558224,
    Int.ofNat 13957299156764, Int.negSucc 322591058979, Int.negSucc 6891227986097, Int.ofNat 5318907577983, Int.negSucc 103436913144, Int.negSucc 3045655329891, Int.ofNat 2246341531590, Int.ofNat 150802635771,
    Int.negSucc 1709422720931, Int.ofNat 1245981353169, Int.ofNat 9423245052, Int.negSucc 804945267919, Int.ofNat 666290178975, Int.ofNat 29123982325, Int.negSucc 352687345715, Int.ofNat 316541614003,
    Int.ofNat 81450011213, Int.negSucc 255046750646, Int.ofNat 185887589501, Int.ofNat 3911331603, Int.negSucc 229040658848, Int.ofNat 149725193565, Int.negSucc 89793939525, Int.negSucc 90704585401,
    Int.ofNat 213563974058, Int.negSucc 68727699604, Int.ofNat 11948431853, Int.ofNat 164380901600, Int.negSucc 137620652419, Int.negSucc 90167100489, Int.ofNat 98674122318, Int.negSucc 31105962021,
    Int.negSucc 113681603042, Int.ofNat 81119015978, Int.ofNat 209479762815, Int.negSucc 55658910373, Int.negSucc 211999064678, Int.ofNat 54862995672, Int.ofNat 144155678688, Int.negSucc 35354987270,
    Int.negSucc 74367299454, Int.negSucc 17660265744, Int.ofNat 66749890905, Int.ofNat 136216464494, Int.ofNat 63673750705, Int.negSucc 33330682372, Int.negSucc 71936613554, Int.negSucc 79997880998,
    Int.negSucc 55309362535, Int.negSucc 30091181417, Int.negSucc 14540517697, Int.negSucc 5163415855, Int.negSucc 1930489046, Int.negSucc 477945371, Int.negSucc 143661776, Int.negSucc 24988034
],
  [
    Int.negSucc 2886459748752483, Int.ofNat 5587160576066961, Int.negSucc 5045045838521506, Int.ofNat 4193338803228285, Int.negSucc 3115239265530624, Int.ofNat 1930568541068138, Int.negSucc 787698343297095, Int.negSucc 159821408475733,
    Int.ofNat 787478727939677, Int.negSucc 1037286502152248, Int.ofNat 940362606107713, Int.negSucc 611883443501368, Int.ofNat 213096758152861, Int.ofNat 106007435805197, Int.negSucc 258847794568807, Int.ofNat 244518358828366,
    Int.negSucc 129733269649305, Int.ofNat 3740461779300, Int.ofNat 69477396883972, Int.negSucc 74150856998360, Int.ofNat 36199750744379, Int.ofNat 5507296597288, Int.negSucc 24787765702108, Int.ofNat 19667520236042,
    Int.negSucc 3895897810879, Int.negSucc 7299426379250, Int.ofNat 8164604109397, Int.negSucc 2527599202436, Int.negSucc 2735241054396, Int.ofNat 3635798350730, Int.negSucc 1341224060003, Int.negSucc 1209698009214,
    Int.ofNat 1734024073258, Int.negSucc 712374399193, Int.negSucc 486937517352, Int.ofNat 728535298192, Int.negSucc 153086072047, Int.negSucc 329349521896, Int.ofNat 385356926689, Int.ofNat 132272708201,
    Int.negSucc 403678856635, Int.ofNat 341317809098, Int.ofNat 41729887536, Int.negSucc 435377769159, Int.ofNat 312692302628, Int.negSucc 61522551115, Int.negSucc 273435852827, Int.ofNat 311089431873,
    Int.negSucc 9702119117, Int.negSucc 145794292533, Int.ofNat 199341540963, Int.ofNat 46873670178, Int.negSucc 166379866248, Int.negSucc 15774347900, Int.ofNat 90083443195, Int.negSucc 105018379848,
    Int.negSucc 74645010232, Int.ofNat 215151439034, Int.ofNat 88198554189, Int.negSucc 155860664764, Int.negSucc 60682202783, Int.ofNat 45034445254, Int.ofNat 68310792954, Int.ofNat 22984329033,
    Int.negSucc 99965302697, Int.negSucc 26905144692, Int.ofNat 130973096378, Int.ofNat 111905890190, Int.ofNat 35399760631, Int.negSucc 37426959879, Int.negSucc 86471611685, Int.negSucc 73313909832,
    Int.negSucc 48616678463, Int.negSucc 26374339253, Int.negSucc 10601468812, Int.negSucc 4354375344, Int.negSucc 1183564890, Int.negSucc 387489925, Int.negSucc 72715292, Int.negSucc 19426463
],
  [
    Int.ofNat 472807356829830, Int.negSucc 860962088399637, Int.ofNat 621236232377232, Int.negSucc 268114915323219, Int.negSucc 134101133566406, Int.ofNat 507465352079848, Int.negSucc 775340505625795, Int.ofNat 881035939999760,
    Int.negSucc 805978972621927, Int.ofNat 579585326290626, Int.negSucc 274081160818940, Int.negSucc 17435995973868, Int.ofNat 213880925441274, Int.negSucc 275619493287674, Int.ofNat 217339855235020, Int.negSucc 95715713476033,
    Int.negSucc 20239194209547, Int.ofNat 82488772797912, Int.negSucc 80985753345144, Int.ofNat 39759873674922, Int.ofNat 5221947082984, Int.negSucc 28049610387073, Int.ofNat 24703966535368, Int.negSucc 7664075521631,
    Int.negSucc 6732950645042, Int.ofNat 10241533908019, Int.negSucc 4890537824541, Int.negSucc 1968702725137, Int.ofNat 4654755293506, Int.negSucc 2817835809432, Int.negSucc 638282993504, Int.ofNat 2327126666306,
    Int.negSucc 1781268644041, Int.ofNat 89962317609, Int.ofNat 935782517736, Int.negSucc 788049218628, Int.ofNat 159595983599, Int.ofNat 367385461273, Int.negSucc 188391328127, Int.negSucc 75018110935,
    Int.ofNat 241585184903, Int.negSucc 97205947412, Int.negSucc 177885499135, Int.ofNat 182532968463, Int.negSucc 114424976965, Int.negSucc 95569244997, Int.ofNat 98064153205, Int.negSucc 22252658052,
    Int.ofNat 42961849181, Int.ofNat 28904326885, Int.ofNat 67902265612, Int.ofNat 32715448478, Int.negSucc 157445402544, Int.negSucc 2023695115, Int.ofNat 66473848104, Int.negSucc 83416571604,
    Int.negSucc 2295975680, Int.ofNat 123645512840, Int.ofNat 92478676705, Int.negSucc 93173551610, Int.negSucc 160789922226, Int.ofNat 95714167294, Int.ofNat 146767123018, Int.negSucc 94394938917,
    Int.negSucc 88870579061, Int.ofNat 55403236146, Int.ofNat 102033741538, Int.ofNat 109561489628, Int.ofNat 23425188498, Int.negSucc 68440109016, Int.negSucc 80669416239, Int.negSucc 69904108751,
    Int.negSucc 43123734930, Int.negSucc 20000680980, Int.negSucc 9052630282, Int.negSucc 2725298632, Int.negSucc 972429596, Int.negSucc 197854892, Int.negSucc 57340785, Int.negSucc 7729654
],
  [
    Int.ofNat 266590735440677, Int.negSucc 548462540727777, Int.ofNat 587174105025347, Int.negSucc 629939255044799, Int.ofNat 649880669436498, Int.negSucc 620754035088156, Int.ofNat 525984247872378, Int.negSucc 367056796448130,
    Int.ofNat 166979728764948, Int.ofNat 33460671815124, Int.negSucc 187739152746780, Int.ofNat 260427011093406, Int.negSucc 241862320082000, Int.ofNat 153529033408103, Int.negSucc 39285174773076, Int.negSucc 53274299264909,
    Int.ofNat 93964766583378, Int.negSucc 80505440639169, Int.ofNat 35652164440239, Int.ofNat 9517278778495, Int.negSucc 32260143760383, Int.ofNat 28829701586477, Int.negSucc 10532259151448, Int.negSucc 6345870528658,
    Int.ofNat 12236550280404, Int.negSucc 7632363194431, Int.negSucc 394627594990, Int.ofNat 4917564527748, Int.negSucc 4168098932947, Int.ofNat 440340963783, Int.ofNat 2237576382140, Int.negSucc 2374674693380,
    Int.ofNat 617475423171, Int.ofNat 961243598983, Int.negSucc 1192763487332, Int.ofNat 417622357432, Int.ofNat 498669276561, Int.negSucc 603172070275, Int.ofNat 195237886084, Int.ofNat 391187886314,
    Int.negSucc 481392349071, Int.ofNat 164171470019, Int.ofNat 212502900571, Int.negSucc 469580930736, Int.ofNat 218286789884, Int.ofNat 48482219344, Int.negSucc 282018640782, Int.ofNat 319021734786,
    Int.ofNat 11949790017, Int.negSucc 155946020524, Int.ofNat 214348844849, Int.negSucc 43329236721, Int.negSucc 182270238063, Int.ofNat 71905715284, Int.ofNat 60882921458, Int.negSucc 132876469559,
    Int.negSucc 5470628427, Int.ofNat 258966202868, Int.ofNat 11554498542, Int.negSucc 253913721884, Int.ofNat 14487889386, Int.ofNat 148127074836, Int.negSucc 5094092060, Int.negSucc 44600504483,
    Int.negSucc 50340911381, Int.ofNat 25660305969, Int.ofNat 150778972277, Int.ofNat 88245944798, Int.negSucc 18852042939, Int.negSucc 65791031802, Int.negSucc 87406081765, Int.negSucc 62705596087,
    Int.negSucc 34512246989, Int.negSucc 17289949672, Int.negSucc 5830675421, Int.negSucc 2269739433, Int.negSucc 503726233, Int.negSucc 158331601, Int.negSucc 22910996, Int.negSucc 5923092
],
  [
    Int.negSucc 153438106762516, Int.ofNat 299307835196771, Int.negSucc 275179424430891, Int.ofNat 231207964321933, Int.negSucc 164696088607426, Int.ofNat 76934059528333, Int.ofNat 24173639964547, Int.negSucc 123190142497837,
    Int.ofNat 199997856717562, Int.negSucc 235357066454669, Int.ofNat 219006032145232, Int.negSucc 155149181698709, Int.ofNat 64069840506220, Int.ofNat 24737129330766, Int.negSucc 83044300445361, Int.ofNat 96576729310257,
    Int.negSucc 69762222381528, Int.ofNat 23378094585476, Int.ofNat 17764520423690, Int.negSucc 36335865906103, Int.ofNat 30506496817631, Int.negSucc 10982880567126, Int.negSucc 7121422928456, Int.ofNat 14158549202763,
    Int.negSucc 9869409548141, Int.ofNat 859267936433, Int.ofNat 5364998258997, Int.negSucc 5771488684660, Int.ofNat 1993597207455, Int.ofNat 1769246731953, Int.negSucc 3022952016267, Int.ofNat 1641814690552,
    Int.ofNat 300407500006, Int.negSucc 1226118830788, Int.ofNat 799200061168, Int.ofNat 164691626618, Int.negSucc 506165434216, Int.ofNat 282093157942, Int.ofNat 356208006503, Int.negSucc 506146402532,
    Int.ofNat 183900426050, Int.ofNat 257885574482, Int.negSucc 554075498240, Int.ofNat 247736025064, Int.ofNat 118922518642, Int.negSucc 360450148822, Int.ofNat 266318343153, Int.ofNat 85141883739,
    Int.negSucc 176133974598, Int.ofNat 139599873621, Int.ofNat 103894572803, Int.negSucc 132125282249, Int.negSucc 105494930425, Int.ofNat 91500680790, Int.negSucc 16393643489, Int.negSucc 105856750065,
    Int.ofNat 152721042477, Int.ofNat 117993401440, Int.negSucc 96444863666, Int.negSucc 75587761967, Int.negSucc 28730611279, Int.ofNat 81355640463, Int.ofNat 93525560242, Int.negSucc 113675920711,
    Int.negSucc 69871483561, Int.ofNat 126711932128, Int.ofNat 118680757615, Int.ofNat 55229720954, Int.negSucc 21894241158, Int.negSucc 90597578313, Int.negSucc 79162609148, Int.negSucc 54075347708,
    Int.negSucc 30182203225, Int.negSucc 11573487510, Int.negSucc 4922384621, Int.negSucc 1200378607, Int.negSucc 409210314, Int.negSucc 63836300, Int.negSucc 17845507, Int.negSucc 1649283
],
  [
    Int.negSucc 47595141694311, Int.ofNat 100146367720850, Int.negSucc 114325896397380, Int.ofNat 135820536030967, Int.negSucc 160673228302470, Int.ofNat 182992322637955, Int.negSucc 195015210018202, Int.ofNat 189150229359571,
    Int.negSucc 160183336292291, Int.ofNat 108715331738401, Int.negSucc 42415532215685, Int.negSucc 24223053581900, Int.ofNat 74567564850709, Int.negSucc 95449307341714, Int.ofNat 83687848483594, Int.negSucc 47534300544717,
    Int.ofNat 4225830620660, Int.ofNat 28420710611928, Int.negSucc 39374037270429, Int.ofNat 29550875888374, Int.negSucc 9076337547223, Int.negSucc 8755335946864, Int.ofNat 15599559512591, Int.negSucc 11117517149389,
    Int.ofNat 1555787415128, Int.ofNat 5660615659408, Int.negSucc 6862042441667, Int.ofNat 3053252304137, Int.ofNat 1489217842489, Int.negSucc 3707676951529, Int.ofNat 2647870401720, Int.negSucc 268870791984,
    Int.negSucc 1440579006613, Int.ofNat 1527853556370, Int.negSucc 435115863430, Int.negSucc 426397091127, Int.ofNat 672329212885, Int.negSucc 145826758105, Int.negSucc 303106468523, Int.ofNat 373709022692,
    Int.negSucc 97897411583, Int.negSucc 266421058359, Int.ofNat 281347955589, Int.negSucc 172118122813, Int.negSucc 97492955673, Int.ofNat 166340797622, Int.negSucc 109850938171, Int.ofNat 120200922946,
    Int.ofNat 59236835902, Int.negSucc 52587736914, Int.ofNat 98409679478, Int.negSucc 128455961533, Int.negSucc 90988091144, Int.ofNat 108803844849, Int.negSucc 16154487069, Int.negSucc 63844167835,
    Int.ofNat 71394620077, Int.ofNat 170051414235, Int.negSucc 53142051660, Int.negSucc 244108060311, Int.ofNat 76603814945, Int.ofNat 202161869143, Int.negSucc 86373134017, Int.negSucc 99336481324,
    Int.ofNat 39005880999, Int.ofNat 82953136452, Int.ofNat 128186833768, Int.ofNat 43684500396, Int.negSucc 68161545858, Int.negSucc 82593754394, Int.negSucc 76031174310, Int.negSucc 47767793302,
    Int.negSucc 21261338237, Int.negSucc 9900605344, Int.negSucc 2677330413, Int.negSucc 990099554, Int.negSucc 167358282, Int.negSucc 50561943, Int.negSucc 4989971, Int.negSucc 1249239
]
]

private def c2_LHA_5_r0_e0_p3 : List (List Int) := [
  [
    Int.ofNat 71995869947291, Int.negSucc 142923214485134, Int.ofNat 139361952527436, Int.negSucc 131947131230290, Int.ofNat 118950528607071, Int.negSucc 98400950431005, Int.ofNat 69370017649995, Int.negSucc 32500950986230,
    Int.negSucc 8581946475391, Int.ofNat 47788160490900, Int.negSucc 76933155167074, Int.ofNat 88949456174256, Int.negSucc 80011507644534, Int.ofNat 52906996788738, Int.negSucc 16117912080798, Int.negSucc 17707588701262,
    Int.ofNat 37836022239883, Int.negSucc 38979540811302, Int.ofNat 24631321929444, Int.negSucc 4015447351260, Int.negSucc 12024128991890, Int.ofNat 17175262431345, Int.negSucc 11831529033082, Int.ofNat 1766793677732,
    Int.ofNat 5952615017893, Int.negSucc 7717925021932, Int.ofNat 4070005045311, Int.ofNat 893965195890, Int.negSucc 3803250224664, Int.ofNat 3243475948071, Int.negSucc 771403537191, Int.negSucc 1377932306271,
    Int.ofNat 1823923817676, Int.negSucc 744069417849, Int.negSucc 478888619627, Int.ofNat 984882687421, Int.negSucc 424294255253, Int.negSucc 318511994732, Int.ofNat 747074149774, Int.negSucc 455166047190,
    Int.negSucc 182555772135, Int.ofNat 532487722422, Int.negSucc 574107936225, Int.ofNat 67500577241, Int.ofNat 329045546901, Int.negSucc 416114932994, Int.ofNat 273500112097, Int.ofNat 172613927601,
    Int.negSucc 285989979841, Int.ofNat 175440523506, Int.ofNat 69292424892, Int.negSucc 222346127296, Int.ofNat 3037933752, Int.ofNat 123793749780, Int.negSucc 92838797043, Int.negSucc 72114743120,
    Int.ofNat 260040564530, Int.ofNat 62673731287, Int.negSucc 273214379336, Int.negSucc 8513760851, Int.ofNat 142591625795, Int.ofNat 5286958071, Int.negSucc 7963513864, Int.negSucc 65642190847,
    Int.negSucc 11982405062, Int.ofNat 163264331356, Int.ofNat 104249052183, Int.negSucc 14603403081, Int.negSucc 62188435292, Int.negSucc 93961621094, Int.negSucc 67640517904, Int.negSucc 36012240773,
    Int.negSucc 18414340100, Int.negSucc 5586497885, Int.negSucc 2242115766, Int.negSucc 413138599, Int.negSucc 134837592, Int.negSucc 14261796, Int.negSucc 3850733, Int.negSucc 182071
],
  [
    Int.negSucc 3857557698161, Int.ofNat 5649247031401, Int.ofNat 749618741132, Int.negSucc 11000001723841, Int.ofNat 24788610816999, Int.negSucc 40679941737311, Int.ofNat 56950734628836, Int.negSucc 70467230889839,
    Int.ofNat 78103971808481, Int.negSucc 76417509385697, Int.ofNat 63962446600344, Int.negSucc 41351752952666, Int.ofNat 12978990721976, Int.ofNat 14687450509300, Int.negSucc 34041003289259, Int.ofNat 40128948468969,
    Int.negSucc 32171698832300, Int.ofNat 14936310634299, Int.ofNat 3701715256197, Int.negSucc 15918852093985, Int.ofNat 17805842471791, Int.negSucc 10833253503141, Int.ofNat 437860831042, Int.ofNat 7171656424781,
    Int.negSucc 8766197388326, Int.ofNat 4947508371211, Int.ofNat 507383911620, Int.negSucc 4097522150410, Int.ofNat 4071684031033, Int.negSucc 1689267426617, Int.negSucc 933060438974, Int.ofNat 1942401910916,
    Int.negSucc 1233641953209, Int.negSucc 28441971193, Int.ofNat 849746005212, Int.negSucc 511483843693, Int.negSucc 143217514060, Int.ofNat 666254749560, Int.negSucc 483092720580, Int.negSucc 157428994061,
    Int.ofNat 533770848033, Int.negSucc 576277011774, Int.ofNat 73999106729, Int.ofNat 339380976880, Int.negSucc 413168063620, Int.ofNat 185105326572, Int.ofNat 180861733580, Int.negSucc 185724764933,
    Int.ofNat 91370224076, Int.ofNat 110425953547, Int.negSucc 99263516844, Int.negSucc 152413807314, Int.ofNat 67271595973, Int.ofNat 62348908307, Int.negSucc 100745789100, Int.ofNat 97833177885,
    Int.ofNat 116136074199, Int.negSucc 56579448506, Int.negSucc 64151772947, Int.negSucc 86613261535, Int.ofNat 74664184888, Int.ofNat 157749053688, Int.negSucc 120467808833, Int.negSucc 105181861181,
    Int.ofNat 133195468847, Int.ofNat 121289466334, Int.ofNat 62154852015, Int.negSucc 13058517936, Int.negSucc 97897896660, Int.negSucc 83714260762, Int.negSucc 55911756240, Int.negSucc 31526803918,
    Int.negSucc 10894177650, Int.negSucc 4748502085, Int.negSucc 960773464, Int.negSucc 338655013, Int.negSucc 38550116, Int.negSucc 11217300, Int.negSucc 563302, Int.negSucc 136765
],
  [
    Int.negSucc 32403073578745, Int.ofNat 65171884333748, Int.negSucc 65928838998528, Int.ofNat 66723754459239, Int.negSucc 66540381004061, Int.ofNat 64444007363260, Int.negSucc 59057515453032, Int.ofNat 49557793804163,
    Int.negSucc 35376464190944, Int.ofNat 17392395468301, Int.ofNat 2530812814490, Int.negSucc 20864749893082, Int.ofNat 33913960162884, Int.negSucc 38227233856600, Int.ofNat 32849759740723, Int.negSucc 19401344031175,
    Int.ofNat 2717084053322, Int.ofNat 11504897940494, Int.negSucc 18336657339096, Int.ofNat 16382277284507, Int.negSucc 7925714592810, Int.negSucc 2039092565089, Int.ofNat 8499845866325, Int.negSucc 9142823397792,
    Int.ofNat 4775584009469, Int.ofNat 907705643433, Int.negSucc 4726241252294, Int.ofNat 4770181572486, Int.negSucc 2219524623250, Int.negSucc 857377797817, Int.ofNat 2413894401035, Int.negSucc 1915740177176,
    Int.ofNat 471265061112, Int.ofNat 848692802471, Int.negSucc 963550201911, Int.ofNat 368215693687, Int.ofNat 409117075443, Int.negSucc 641276801153, Int.ofNat 280775650759, Int.ofNat 205637728025,
    Int.negSucc 518574325738, Int.ofNat 331129894179, Int.negSucc 54559007225, Int.negSucc 255482622852, Int.ofNat 300758753860, Int.negSucc 120052134682, Int.ofNat 67552253705, Int.ofNat 155240650338,
    Int.negSucc 156353984966, Int.ofNat 78039446206, Int.negSucc 52692913802, Int.negSucc 143367504319, Int.ofNat 105259934691, Int.ofNat 46218180281, Int.negSucc 74604982562, Int.ofNat 16301615923,
    Int.ofNat 198967085859, Int.negSucc 8105015352, Int.negSucc 303897614221, Int.ofNat 57258440742, Int.ofNat 255711868035, Int.negSucc 90237932193, Int.negSucc 110442616656, Int.ofNat 43422406822,
    Int.ofNat 68095265310, Int.ofNat 137639808844, Int.ofNat 55371859950, Int.negSucc 77105663517, Int.negSucc 86309265780, Int.negSucc 78837611089, Int.negSucc 49335512755, Int.negSucc 19821411385,
    Int.negSucc 9392223825, Int.negSucc 2105318014, Int.negSucc 801330992, Int.negSucc 98647073, Int.negSucc 30914877, Int.negSucc 1653778, Int.negSucc 432177, Int.ofNat 0
],
  [
    Int.ofNat 15248434917958, Int.negSucc 29604912196621, Int.ofNat 27199671898302, Int.negSucc 22862828856231, Int.ofNat 16811587449456, Int.negSucc 8739231259204, Int.negSucc 758849894187, Int.ofNat 11340606660889,
    Int.negSucc 21510565347071, Int.ofNat 29989352764844, Int.negSucc 34637998417684, Int.ofNat 34257183780652, Int.negSucc 27933659079424, Int.ofNat 16805275949409, Int.negSucc 3087605373744, Int.negSucc 9425225307305,
    Int.ofNat 17312565929450, Int.negSucc 18341603380519, Int.ofNat 12845546569709, Int.negSucc 3706339502175, Int.negSucc 5058702915230, Int.ofNat 9650557351324, Int.negSucc 8970009259858, Int.ofNat 4105079265525,
    Int.ofNat 1493530737905, Int.negSucc 5037455528909, Int.ofNat 4965403961744, Int.negSucc 2298755125152, Int.negSucc 874398342780, Int.ofNat 2583601711532, Int.negSucc 2165549048598, Int.ofNat 555534023125,
    Int.ofNat 973374218349, Int.negSucc 1279952709681, Int.ofNat 611881502874, Int.ofNat 483208636499, Int.negSucc 948589153718, Int.ofNat 674905409415, Int.ofNat 64739526877, Int.negSucc 745866710783,
    Int.ofNat 703187803161, Int.negSucc 338482797956, Int.negSucc 299424732559, Int.ofNat 613563420252, Int.negSucc 385926553007, Int.ofNat 65934520007, Int.ofNat 354917918047, Int.negSucc 342676267931,
    Int.ofNat 66383911118, Int.ofNat 171574768384, Int.negSucc 223001016646, Int.negSucc 69400869175, Int.ofNat 162609569248, Int.negSucc 27788163846, Int.negSucc 118167099281, Int.ofNat 238355192779,
    Int.ofNat 99265230050, Int.negSucc 299910442808, Int.negSucc 15468506996, Int.ofNat 160174520075, Int.negSucc 7084499083, Int.ofNat 14432322051, Int.negSucc 61561493194, Int.negSucc 41096594129,
    Int.ofNat 177792512771, Int.ofNat 115398500405, Int.negSucc 25672188724, Int.negSucc 64983964409, Int.negSucc 99402072236, Int.negSucc 69766405524, Int.negSucc 33560527727, Int.negSucc 17310722218,
    Int.negSucc 4346658300, Int.negSucc 1786451724, Int.negSucc 239173844, Int.negSucc 80685266, Int.negSucc 4613303, Int.negSucc 1296532, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9771260892979, Int.negSucc 19962794717387, Int.ofNat 21408651178398, Int.negSucc 23465056643714, Int.ofNat 26053406192795, Int.negSucc 28476824484105, Int.ofNat 30332089534194, Int.negSucc 30681722479214,
    Int.ofNat 28991814528880, Int.negSucc 24557377886826, Int.ofNat 17438321273322, Int.negSucc 8082760700847, Int.negSucc 2066349899277, Int.ofNat 11122978642139, Int.negSucc 16946980285675, Int.ofNat 18012023365393,
    Int.negSucc 14079839255816, Int.ofNat 6463983903361, Int.ofNat 2059615358165, Int.negSucc 8516836197890, Int.ofNat 10611774077115, Int.negSucc 8183739903898, Int.ofNat 2777413356319, Int.ofNat 2613865653464,
    Int.negSucc 5681133625661, Int.ofNat 5279342292490, Int.negSucc 2520972474282, Int.negSucc 763642815757, Int.ofNat 2584308006618, Int.negSucc 2382548458579, Int.ofNat 871551185347, Int.ofNat 739647645338,
    Int.negSucc 1182088736303, Int.ofNat 706501189173, Int.ofNat 373037534939, Int.negSucc 894376685096, Int.ofNat 662549750397, Int.ofNat 30198686008, Int.negSucc 756760705543, Int.ofNat 740044735093,
    Int.negSucc 324389938042, Int.negSucc 308439149818, Int.ofNat 604388193588, Int.negSucc 379411739371, Int.ofNat 1975265916, Int.ofNat 330529398230, Int.negSucc 205607896777, Int.ofNat 21200490340,
    Int.ofNat 128403138690, Int.negSucc 95583882881, Int.negSucc 174605246296, Int.ofNat 62755197098, Int.ofNat 123475766497, Int.negSucc 96821533417, Int.ofNat 66966325332, Int.ofNat 110823363426,
    Int.negSucc 64190705319, Int.negSucc 41689146302, Int.negSucc 102296994602, Int.ofNat 51572172317, Int.ofNat 207990704206, Int.negSucc 121990347318, Int.negSucc 140531209355, Int.ofNat 156565063837,
    Int.ofNat 128768497909, Int.ofNat 50990824375, Int.negSucc 14669975428, Int.negSucc 108858797366, Int.negSucc 87411076094, Int.negSucc 52670871083, Int.negSucc 29627253766, Int.negSucc 8451992139,
    Int.negSucc 3751105563, Int.negSucc 549808298, Int.negSucc 199576095, Int.negSucc 12242179, Int.negSucc 3697519, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 12028400329778, Int.ofNat 23920372857275, Int.negSucc 23273532785288, Int.ofNat 22195215495892, Int.negSucc 20314132209574, Int.ofNat 17631689781325, Int.negSucc 13792830870693, Int.ofNat 8949754811541,
    Int.negSucc 3069670081638, Int.negSucc 3212492129706, Int.ofNat 9327243603927, Int.negSucc 14099590976189, Int.ofNat 16648054093928, Int.negSucc 16048081538396, Int.ofNat 12265510674067, Int.negSucc 5935156453944,
    Int.negSucc 1310446655315, Int.ofNat 7399409506746, Int.negSucc 10546666244182, Int.ofNat 9745516940280, Int.negSucc 5749236049318, Int.ofNat 133755839493, Int.ofNat 4431883747091, Int.negSucc 6488384678581,
    Int.ofNat 5266619951221, Int.negSucc 2132557089574, Int.negSucc 1241417033247, Int.ofNat 3095005338220, Int.negSucc 2821337611506, Int.ofNat 1238432159600, Int.ofNat 637258404258, Int.negSucc 1388355502203,
    Int.ofNat 1105356069459, Int.negSucc 55947421726, Int.negSucc 741861038481, Int.ofNat 826475791765, Int.negSucc 318777332620, Int.negSucc 396933794686, Int.ofNat 671893259451, Int.negSucc 533135065520,
    Int.ofNat 13652142241, Int.ofNat 322223804296, Int.negSucc 418014872030, Int.ofNat 278910624350, Int.ofNat 57173789120, Int.negSucc 90379356698, Int.ofNat 202112442113, Int.negSucc 162158749455,
    Int.negSucc 10377793355, Int.ofNat 12315418156, Int.negSucc 134559349294, Int.ofNat 90559264784, Int.ofNat 76205375011, Int.negSucc 53408208176, Int.negSucc 20082309385, Int.ofNat 177464112071,
    Int.ofNat 33534283599, Int.negSucc 338048409269, Int.ofNat 35806516056, Int.ofNat 322069728689, Int.negSucc 106406838889, Int.negSucc 142725711024, Int.ofNat 75532826968, Int.ofNat 68505124503,
    Int.ofNat 132857085070, Int.ofNat 56665977709, Int.negSucc 96927067220, Int.negSucc 93327381167, Int.negSucc 76166344374, Int.negSucc 46837333866, Int.negSucc 15465997354, Int.negSucc 7412973816,
    Int.negSucc 1198965948, Int.negSucc 468140201, Int.negSucc 30937588, Int.negSucc 10036123, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7515743040, Int.ofNat 395450052580, Int.negSucc 1276040564159, Int.ofNat 2873699890885, Int.negSucc 4876749930075, Int.ofNat 7384952552195, Int.negSucc 9965645316205, Int.ofNat 12495900588444,
    Int.negSucc 14387843766923, Int.ofNat 15307032859604, Int.negSucc 14706750885590, Int.ofNat 12364758877795, Int.negSucc 8306375956429, Int.ofNat 2956849743132, Int.ofNat 2656472242326, Int.negSucc 7469106292988,
    Int.ofNat 10058167913066, Int.negSucc 9942988577344, Int.ofNat 6890777076070, Int.negSucc 2240735205736, Int.negSucc 2665654443088, Int.ofNat 5804768961779, Int.negSucc 6403064445786, Int.ofNat 4366517319764,
    Int.negSucc 1010777133814, Int.negSucc 2022226484717, Int.ofNat 3442243709600, Int.negSucc 2807590107406, Int.ofNat 980974142673, Int.ofNat 945843379513, Int.negSucc 1748067435786, Int.ofNat 1347880785877,
    Int.negSucc 92905334355, Int.negSucc 924416338620, Int.ofNat 1234103423338, Int.negSucc 651662669128, Int.negSucc 293338531081, Int.ofNat 869571280698, Int.negSucc 967077459161, Int.ofNat 320307377169,
    Int.ofNat 298938252925, Int.negSucc 673365285589, Int.ofNat 646415111241, Int.negSucc 91491250739, Int.negSucc 257268001580, Int.ofNat 458919145981, Int.negSucc 281177688142, Int.negSucc 103070413377,
    Int.ofNat 248519987984, Int.negSucc 179317860670, Int.negSucc 130597502481, Int.ofNat 184581907738, Int.ofNat 43964654719, Int.negSucc 154491780471, Int.ofNat 200966383995, Int.ofNat 136573679805,
    Int.negSucc 348159998204, Int.negSucc 20405615576, Int.ofNat 231283150302, Int.negSucc 40638846135, Int.negSucc 3187809680, Int.negSucc 29617587856, Int.negSucc 54110671986, Int.ofNat 189674771223,
    Int.ofNat 123615193278, Int.negSucc 55913012141, Int.negSucc 76986923498, Int.negSucc 100533112438, Int.negSucc 67826577064, Int.negSucc 26597426604, Int.negSucc 13769776524, Int.negSucc 2481192038,
    Int.negSucc 1041798301, Int.negSucc 74528774, Int.negSucc 25955491, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6780167224122, Int.negSucc 13597652853668, Int.ofNat 13671828391648, Int.negSucc 13729799113165, Int.ofNat 13633552036476, Int.negSucc 13261951151254, Int.ofNat 12395772308000, Int.negSucc 10919246810221,
    Int.ofNat 8635261470544, Int.negSucc 5607184818674, Int.ofNat 1867389649081, Int.ofNat 2125100038261, Int.negSucc 5962163091950, Int.ofNat 8820899545638, Int.negSucc 10198137193588, Int.ofNat 9501023909116,
    Int.negSucc 6906110318927, Int.ofNat 2817954667737, Int.ofNat 1536664407844, Int.negSucc 5052759401225, Int.ofNat 6542258389433, Int.negSucc 5797055682572, Int.ofNat 3157555394263, Int.ofNat 43029758891,
    Int.negSucc 2574065100906, Int.ofNat 3401756110864, Int.negSucc 2511345691172, Int.ofNat 674614379276, Int.ofNat 1081010148621, Int.negSucc 1667876936797, Int.ofNat 1220647194285, Int.ofNat 81371349839,
    Int.negSucc 1019258101427, Int.ofNat 1254218362617, Int.negSucc 627538287703, Int.negSucc 430648419143, Int.ofNat 995521616191, Int.negSucc 1051093691876, Int.ofNat 333767471156, Int.ofNat 420339107604,
    Int.negSucc 781021153491, Int.ofNat 655079359778, Int.negSucc 59438788689, Int.negSucc 351077166264, Int.ofNat 469203484548, Int.negSucc 145056171107, Int.negSucc 144741665160, Int.ofNat 184897289727,
    Int.negSucc 77961187919, Int.negSucc 214761334069, Int.ofNat 90867317415, Int.ofNat 190552929709, Int.negSucc 123944543545, Int.ofNat 45224273678, Int.ofNat 132722340015, Int.negSucc 130498081484,
    Int.negSucc 27151936987, Int.negSucc 43080008196, Int.ofNat 10089780039, Int.ofNat 223593057346, Int.negSucc 106438546756, Int.negSucc 177464012903, Int.ofNat 194153040022, Int.ofNat 148325275053,
    Int.ofNat 13874180412, Int.negSucc 31085907069, Int.negSucc 119201591237, Int.negSucc 88738573868, Int.negSucc 42901908326, Int.negSucc 23992364820, Int.negSucc 4873683839, Int.negSucc 2200052730,
    Int.negSucc 171302342, Int.negSucc 64023544, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_5_r0_e0_p4 : List (List Int) := [
  [
    Int.negSucc 2527526097128, Int.ofNat 4912018688137, Int.negSucc 4401119237602, Int.ofNat 3583576174257, Int.negSucc 2375068686347, Int.ofNat 841209982970, Int.ofNat 1043090165812, Int.negSucc 3146540913992,
    Int.ofNat 5345827130040, Int.negSucc 7389408310112, Int.ofNat 8963820064202, Int.negSucc 9763097115503, Int.ofNat 9423526173684, Int.negSucc 7883560070782, Int.ofNat 5078066865966, Int.negSucc 1572351026680,
    Int.negSucc 2196218546472, Int.ofNat 5127551966595, Int.negSucc 6775748155414, Int.ofNat 6401882891309, Int.negSucc 4482041889096, Int.ofNat 1416752582717, Int.ofNat 1470056475607, Int.negSucc 3340354674154,
    Int.ofNat 3588477623861, Int.negSucc 2310754662334, Int.ofNat 479707734112, Int.ofNat 1226821941630, Int.negSucc 1711021867229, Int.ofNat 1277193154734, Int.negSucc 76955227249, Int.negSucc 885628921691,
    Int.ofNat 1145286580234, Int.negSucc 688573395319, Int.negSucc 233333462765, Int.ofNat 823807263107, Int.negSucc 933705929406, Int.ofNat 423337622335, Int.ofNat 190974549687, Int.negSucc 606468855909,
    Int.ofNat 560991069897, Int.negSucc 197258290708, Int.negSucc 76986253595, Int.ofNat 322444039218, Int.negSucc 156693757237, Int.ofNat 61604278146, Int.negSucc 59088504231, Int.negSucc 77824157254,
    Int.ofNat 3598133944, Int.negSucc 66361415643, Int.ofNat 114438825304, Int.ofNat 49065164540, Int.negSucc 34417233474, Int.negSucc 12248971325, Int.ofNat 100342900942, Int.ofNat 61978747034,
    Int.negSucc 318813442277, Int.ofNat 338022851, Int.ofNat 394013238235, Int.negSucc 120612417114, Int.negSucc 211726264444, Int.ofNat 138598874188, Int.ofNat 97990657346, Int.ofNat 100094725198,
    Int.ofNat 41610542537, Int.negSucc 123174759352, Int.negSucc 102271009272, Int.negSucc 64715354068, Int.negSucc 39090813424, Int.negSucc 9086592763, Int.negSucc 4408878763, Int.negSucc 375978246,
    Int.negSucc 150765120, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3377040428354, Int.ofNat 6810384382466, Int.negSucc 7104588306367, Int.ofNat 7464117115554, Int.negSucc 7983790571043, Int.ofNat 8414961471363, Int.negSucc 8832071402149, Int.ofNat 8891051077344,
    Int.negSucc 8680004967108, Int.ofNat 7795657704757, Int.negSucc 6439499787696, Int.ofNat 4278748702646, Int.negSucc 1783839580641, Int.negSucc 1144796809970, Int.ofNat 3714098851327, Int.negSucc 5815105515240,
    Int.ofNat 6636071236657, Int.negSucc 6243246775724, Int.ofNat 4421606219698, Int.negSucc 1808002433212, Int.negSucc 983263595755, Int.ofNat 3108968133636, Int.negSucc 3887473537713, Int.ofNat 3313348841387,
    Int.negSucc 1559211902364, Int.negSucc 338028674306, Int.ofNat 1794489360595, Int.negSucc 2045849582739, Int.ofNat 1322560106746, Int.ofNat 4680546231, Int.negSucc 1080321011683, Int.ofNat 1448326888877,
    Int.negSucc 954692429966, Int.negSucc 4135702115, Int.ofNat 821150312378, Int.negSucc 1175275330873, Int.ofNat 751754116530, Int.negSucc 138324048133, Int.negSucc 556932690262, Int.ofNat 802676531132,
    Int.negSucc 529420065042, Int.ofNat 193465517796, Int.ofNat 353616888202, Int.negSucc 457363140480, Int.ofNat 313468279736, Int.negSucc 85460884208, Int.negSucc 251668556531, Int.ofNat 246290892689,
    Int.negSucc 74945338895, Int.negSucc 149705575526, Int.ofNat 165201090819, Int.ofNat 103391128426, Int.negSucc 168317004669, Int.ofNat 132171859677, Int.ofNat 181083675865, Int.negSucc 394601105737,
    Int.negSucc 45991380404, Int.ofNat 368466387897, Int.negSucc 83522593283, Int.negSucc 94488513916, Int.ofNat 44137583098, Int.negSucc 30296769661, Int.ofNat 179197544917, Int.ofNat 122525803983,
    Int.negSucc 103343488439, Int.negSucc 98291303846, Int.negSucc 90893560458, Int.negSucc 59273691188, Int.negSucc 16076857341, Int.negSucc 8382175785, Int.negSucc 788586718, Int.negSucc 339221520,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 3566883246478, Int.negSucc 7141350180122, Int.ofNat 6897894957782, Int.negSucc 6638776691160, Int.ofNat 6071112963067, Int.negSucc 5411427407782, Int.ofNat 4365395342210, Int.negSucc 3163252418342,
    Int.ofNat 1564560574240, Int.ofNat 133855506348, Int.negSucc 2045216402909, Int.ofNat 3769012077727, Int.negSucc 5266038924511, Int.ofNat 6099110757723, Int.negSucc 6201527436947, Int.ofNat 5333392618717,
    Int.negSucc 3667138231116, Int.ofNat 1408916442187, Int.ofNat 911674827819, Int.negSucc 2772383522471, Int.ofNat 3675378081417, Int.negSucc 3404894505908, Int.ofNat 2127749912151, Int.negSucc 313632400228,
    Int.negSucc 1269260373313, Int.ofNat 2135189177173, Int.negSucc 1841551785493, Int.ofNat 837722486148, Int.ofNat 593125745762, Int.negSucc 1465774403716, Int.ofNat 1625229354745, Int.negSucc 892556466846,
    Int.negSucc 271623052985, Int.ofNat 1104369515073, Int.negSucc 1474226385393, Int.ofNat 880690828417, Int.negSucc 55444408934, Int.negSucc 749709226247, Int.ofNat 1083517312933, Int.negSucc 670705218309,
    Int.ofNat 108698808144, Int.ofNat 514256999616, Int.negSucc 633313410334, Int.ofNat 339521052951, Int.ofNat 102646995757, Int.negSucc 357744110750, Int.ofNat 199083580989, Int.ofNat 29971073466,
    Int.negSucc 272512192775, Int.ofNat 105338745046, Int.ofNat 283775290303, Int.negSucc 176599564936, Int.negSucc 7779259838, Int.ofNat 203769240885, Int.negSucc 237078093331, Int.negSucc 50543656948,
    Int.ofNat 129194435674, Int.negSucc 45917744153, Int.ofNat 151592330513, Int.negSucc 47233872734, Int.negSucc 192001238715, Int.ofNat 224108078115, Int.ofNat 177500005439, Int.negSucc 54330862352,
    Int.negSucc 66627033725, Int.negSucc 118077524956, Int.negSucc 83020852262, Int.negSucc 26980923655, Int.negSucc 15109936113, Int.negSucc 1581692295, Int.negSucc 729840241, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 241423482276, Int.negSucc 607988869519, Int.ofNat 851157284503, Int.negSucc 1337477447254, Int.ofNat 1916088855555, Int.negSucc 2701421802970, Int.ofNat 3499122091755, Int.negSucc 4401250412250,
    Int.ofNat 5144535268869, Int.negSucc 5799387051596, Int.ofNat 6038475872488, Int.negSucc 5957693366069, Int.ofNat 5239058633896, Int.negSucc 4112703647111, Int.ofNat 2404406480395, Int.negSucc 573733258327,
    Int.negSucc 1334083235828, Int.ofNat 2733952073392, Int.negSucc 3511243419238, Int.ofNat 3354357653274, Int.negSucc 2380424880326, Int.ofNat 925772171456, Int.ofNat 670031041507, Int.negSucc 1643416374284,
    Int.ofNat 2001220874261, Int.negSucc 1292442874277, Int.ofNat 267225678058, Int.ofNat 939989779067, Int.negSucc 1517495614038, Int.ofNat 1341835364154, Int.negSucc 573861901841, Int.negSucc 556672006470,
    Int.ofNat 1193892404984, Int.negSucc 1350537669455, Int.ofNat 729536701088, Int.ofNat 123175129785, Int.negSucc 789884094651, Int.ofNat 980281785530, Int.negSucc 584287063657, Int.ofNat 14650235568,
    Int.ofNat 472345326727, Int.negSucc 462275263820, Int.ofNat 268461302129, Int.ofNat 94719351422, Int.negSucc 230040848914, Int.ofNat 7018654079, Int.ofNat 15943886689, Int.negSucc 92370489465,
    Int.negSucc 7877063791, Int.ofNat 232772787427, Int.negSucc 39510300637, Int.negSucc 80296854069, Int.ofNat 78773706382, Int.negSucc 24311209045, Int.ofNat 41510479075, Int.negSucc 181112579671,
    Int.negSucc 55069495067, Int.ofNat 407405093625, Int.negSucc 97319295187, Int.negSucc 302454334208, Int.ofNat 216930958968, Int.ofNat 167054064502, Int.ofNat 21381091021, Int.negSucc 2187647165,
    Int.negSucc 140375922203, Int.negSucc 106086783679, Int.negSucc 42917283368, Int.negSucc 25798919140, Int.negSucc 3035652438, Int.negSucc 1502612261, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2918112804357, Int.ofNat 5752433929231, Int.negSucc 5896182464441, Int.ofNat 5847394782405, Int.negSucc 5978634077117, Int.ofNat 5845058869532, Int.negSucc 5799807365451, Int.ofNat 5387238647408,
    Int.negSucc 4951024349447, Int.ofNat 4068813760966, Int.negSucc 3097078109643, Int.ofNat 1726711982608, Int.negSucc 346196612188, Int.negSucc 1157489977168, Int.ofNat 2403467463202, Int.negSucc 3304698704302,
    Int.ofNat 3651076123644, Int.negSucc 3290455092688, Int.ofNat 2419619024645, Int.negSucc 992023884244, Int.negSucc 342557623955, Int.ofNat 1575667341998, Int.negSucc 1996988219760, Int.ofNat 1852763013650,
    Int.negSucc 936103231001, Int.negSucc 162774369465, Int.ofNat 1129987847680, Int.negSucc 1552028282474, Int.ofNat 1235004455745, Int.negSucc 457059127309, Int.negSucc 528898869289, Int.ofNat 1146088415295,
    Int.negSucc 1253976839938, Int.ofNat 741598291209, Int.negSucc 39310888425, Int.negSucc 642883730056, Int.ofNat 848767074550, Int.negSucc 652443980520, Int.ofNat 264671593257, Int.ofNat 267827625865,
    Int.negSucc 344705703286, Int.ofNat 393748315493, Int.negSucc 208026397862, Int.negSucc 65105253754, Int.ofNat 51452135624, Int.negSucc 182715698051, Int.ofNat 131831831497, Int.ofNat 19266184311,
    Int.negSucc 43907735998, Int.ofNat 74262227298, Int.ofNat 76997255293, Int.negSucc 98069933459, Int.ofNat 25277217821, Int.ofNat 192170466432, Int.negSucc 357452581191, Int.negSucc 107484648686,
    Int.ofNat 519331324640, Int.negSucc 98573331894, Int.negSucc 275962202844, Int.ofNat 160298411372, Int.ofNat 66148497609, Int.ofNat 111244880197, Int.ofNat 88845706826, Int.negSucc 149926058322,
    Int.negSucc 120907237155, Int.negSucc 64627968411, Int.negSucc 41655448042, Int.negSucc 5578099488, Int.negSucc 2962292743, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1603833694530, Int.negSucc 3197625762500, Int.ofNat 3000704668956, Int.negSucc 2771327671901, Int.ofNat 2350701678070, Int.negSucc 1869964407796, Int.ofNat 1208737977063, Int.negSucc 473310104566,
    Int.negSucc 379675624457, Int.ofNat 1264542626653, Int.negSucc 2113680469909, Int.ofNat 2866645755749, Int.negSucc 3346268850690, Int.ofNat 3556158439348, Int.negSucc 3280711968703, Int.ofNat 2667882737013,
    Int.negSucc 1590527908829, Int.ofNat 398773084802, Int.ofNat 877242629958, Int.negSucc 1781407546807, Int.ofNat 2259144274505, Int.negSucc 2030905424186, Int.ofNat 1290229595962, Int.negSucc 135324879567,
    Int.negSucc 942010608677, Int.ofNat 1705102001976, Int.negSucc 1761994130794, Int.ofNat 1226225383508, Int.negSucc 224495444233, Int.negSucc 811048078170, Int.ofNat 1405839938031, Int.negSucc 1521905226738,
    Int.ofNat 865072219041, Int.negSucc 104295346394, Int.negSucc 738308196250, Int.ofNat 1109566190400, Int.negSucc 894431771798, Int.ofNat 487848059965, Int.ofNat 266626464900, Int.negSucc 580843088069,
    Int.ofNat 636839801583, Int.negSucc 387496397639, Int.negSucc 110153451864, Int.ofNat 328453393094, Int.negSucc 345514401250, Int.ofNat 83935347111, Int.ofNat 172197783287, Int.negSucc 237245947410,
    Int.ofNat 36221083699, Int.ofNat 333195317930, Int.negSucc 173145420805, Int.negSucc 117492860993, Int.ofNat 288840435008, Int.negSucc 303805874062, Int.negSucc 142161067522, Int.ofNat 405960873791,
    Int.negSucc 82004248078, Int.negSucc 81384120757, Int.ofNat 79253064971, Int.negSucc 114349252924, Int.ofNat 194586304355, Int.ofNat 184689413746, Int.negSucc 138634657494, Int.negSucc 117078123846,
    Int.negSucc 91979176815, Int.negSucc 63445418417, Int.negSucc 9818558126, Int.negSucc 5595441848, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 782086147167, Int.negSucc 1621002492226, Int.ofNat 1715748803052, Int.negSucc 1914061692054, Int.ofNat 2129264871712, Int.negSucc 2413535671635, Int.ofNat 2665436040640, Int.negSucc 2919603274221,
    Int.ofNat 3059878138995, Int.negSucc 3106678776623, Int.ofNat 2945713899063, Int.negSucc 2602854962732, Int.ofNat 2010331987782, Int.negSucc 1231782513307, Int.ofNat 309530045270, Int.ofNat 646571793071,
    Int.negSucc 1450456726951, Int.ofNat 2025564014076, Int.negSucc 2102298785974, Int.ofNat 1819324462770, Int.negSucc 962713099882, Int.ofNat 21686431077, Int.ofNat 1097831825936, Int.negSucc 1728987314533,
    Int.ofNat 1981812130669, Int.negSucc 1514166689181, Int.ofNat 589161562030, Int.ofNat 461755793512, Int.negSucc 1454155396667, Int.ofNat 1703277009837, Int.negSucc 1538680964310, Int.ofNat 629808658328,
    Int.ofNat 315844005695, Int.negSucc 1062678803918, Int.ofNat 1360000704617, Int.negSucc 910702424004, Int.ofNat 287762037176, Int.ofNat 479905181513, Int.negSucc 807314498506, Int.ofNat 677164575526,
    Int.negSucc 215340218809, Int.negSucc 256688305351, Int.ofNat 435974478135, Int.negSucc 295629235068, Int.negSucc 137802750625, Int.ofNat 240064328206, Int.negSucc 136063876167, Int.negSucc 76666856609,
    Int.ofNat 403694732917, Int.negSucc 102165455776, Int.negSucc 252523153050, Int.ofNat 247856685414, Int.negSucc 125587212736, Int.negSucc 90100907447, Int.ofNat 131463546689, Int.negSucc 95041814096,
    Int.ofNat 221137261489, Int.ofNat 9382626944, Int.negSucc 317916701073, Int.ofNat 249422781146, Int.ofNat 249269747928, Int.negSucc 100947751467, Int.negSucc 83528049121, Int.negSucc 123423593920,
    Int.negSucc 90812170774, Int.negSucc 16562931687, Int.negSucc 10132286589, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1342608707225, Int.ofNat 2636636575156, Int.negSucc 2652515364397, Int.ofNat 2565801804511, Int.negSucc 2514799194731, Int.ofNat 2348626603757, Int.negSucc 2166019026460, Int.ofNat 1862153557219,
    Int.negSucc 1482233896616, Int.ofNat 1009304076062, Int.negSucc 423988339699, Int.negSucc 154066957823, Int.ofNat 821726060770, Int.negSucc 1290412717314, Int.ofNat 1761646353850, Int.negSucc 1802911624440,
    Int.ofNat 1766801762990, Int.negSucc 1186781369345, Int.ofNat 591946816198, Int.ofNat 364733630454, Int.negSucc 1075190590651, Int.ofNat 1688805185753, Int.negSucc 1806198471213, Int.ofNat 1451407384163,
    Int.negSucc 750202131836, Int.negSucc 296816837234, Int.ofNat 1079655945633, Int.negSucc 1689018272959, Int.ofNat 1574574508759, Int.negSucc 1061191917957, Int.ofNat 167084597809, Int.ofNat 699498270440,
    Int.negSucc 1172656605816, Int.ofNat 1184842848957, Int.negSucc 678028785139, Int.ofNat 22020405780, Int.ofNat 551346707785, Int.negSucc 669092679647, Int.ofNat 528618741855, Int.negSucc 56470370326,
    Int.negSucc 229020220361, Int.ofNat 226586956295, Int.negSucc 176642513401, Int.negSucc 158471604651, Int.ofNat 118499560279, Int.ofNat 76832093013, Int.negSucc 79798744059, Int.ofNat 202419531152,
    Int.negSucc 4268048033, Int.negSucc 166493156442, Int.ofNat 104896768841, Int.negSucc 40243156697, Int.ofNat 57250738793, Int.negSucc 125139678927, Int.negSucc 161467796079, Int.ofNat 496480227876,
    Int.negSucc 24379231412, Int.negSucc 456319751001, Int.ofNat 262152757266, Int.ofNat 241819057451, Int.negSucc 36852592160, Int.negSucc 12545310515, Int.negSucc 155618792015, Int.negSucc 121429531740,
    Int.negSucc 26787630344, Int.negSucc 17598181971, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_5_r0_e0_p5 : List (List Int) := [
  [
    Int.ofNat 320137748699, Int.negSucc 538852005222, Int.ofNat 530678226670, Int.negSucc 314944059438, Int.ofNat 202879425855, Int.ofNat 125781313045, Int.negSucc 323710815377, Int.ofNat 737184897261,
    Int.negSucc 967035193238, Int.ofNat 1382531484989, Int.negSucc 1533314255296, Int.ofNat 1801443687331, Int.negSucc 1718008736250, Int.ofNat 1666107093374, Int.negSucc 1232888773641, Int.ofNat 789813207416,
    Int.negSucc 78541249962, Int.negSucc 571961182099, Int.ofNat 1206871282993, Int.negSucc 1617386498101, Int.ofNat 1694134517239, Int.negSucc 1459936224917, Int.ofNat 818312590785, Int.negSucc 57148932601,
    Int.negSucc 792521584416, Int.ofNat 1354402232395, Int.negSucc 1582447190142, Int.ofNat 1310111118618, Int.negSucc 715748949511, Int.negSucc 95787510404, Int.ofNat 723716993581, Int.negSucc 1106827879328,
    Int.ofNat 1003314925476, Int.negSucc 581546978446, Int.ofNat 97080950260, Int.ofNat 448334475521, Int.negSucc 496684276100, Int.ofNat 517198611465, Int.negSucc 232372829373, Int.negSucc 62657120162,
    Int.ofNat 69763214945, Int.negSucc 231899657692, Int.ofNat 101435995922, Int.negSucc 27868760972, Int.ofNat 62565327567, Int.ofNat 72332164112, Int.negSucc 29622920833, Int.negSucc 27134539912,
    Int.ofNat 117101454796, Int.negSucc 8874310094, Int.negSucc 170548958421, Int.ofNat 225328326016, Int.negSucc 199772359311, Int.negSucc 254387164775, Int.ofNat 607844029435, Int.negSucc 25534440285,
    Int.negSucc 448064448687, Int.ofNat 235481115651, Int.ofNat 133787710831, Int.ofNat 46232176465, Int.ofNat 95070570687, Int.negSucc 183453461386, Int.negSucc 150204802016, Int.negSucc 41552599269,
    Int.negSucc 29330303285, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 868940450294, Int.negSucc 1696324109731, Int.ofNat 1776807458288, Int.negSucc 1768827956800, Int.ofNat 1865856911930, Int.negSucc 1858001080174, Int.ofNat 1920056360286, Int.negSucc 1850700979727,
    Int.ofNat 1801045662231, Int.negSucc 1591474005718, Int.ofNat 1351769915494, Int.negSucc 943395289823, Int.ofNat 489238517063, Int.ofNat 89150722466, Int.negSucc 653292526883, Int.ofNat 1222123895756,
    Int.negSucc 1631351231285, Int.ofNat 1884710054659, Int.negSucc 1823049250750, Int.ofNat 1518632546263, Int.negSucc 893529192678, Int.ofNat 137713630036, Int.ofNat 677555424143, Int.negSucc 1347228401548,
    Int.ofNat 1667509806239, Int.negSucc 1679479474446, Int.ofNat 1146665073868, Int.negSucc 524724217894, Int.negSucc 370419163390, Int.ofNat 928682500585, Int.negSucc 1246860958975, Int.ofNat 1163662210353,
    Int.negSucc 610764684354, Int.ofNat 147355393240, Int.ofNat 527181756626, Int.negSucc 697819509450, Int.ofNat 684713363491, Int.negSucc 436842687695, Int.negSucc 59334433660, Int.ofNat 262769203641,
    Int.negSucc 418692794793, Int.ofNat 282016281430, Int.ofNat 8682669989, Int.negSucc 202471581137, Int.ofNat 214717355717, Int.negSucc 6881381767, Int.negSucc 171148660604, Int.ofNat 341948189984,
    Int.ofNat 5866632044, Int.negSucc 415812953160, Int.ofNat 310918735627, Int.negSucc 76709083148, Int.negSucc 308841094768, Int.ofNat 507089363558, Int.negSucc 26653498035, Int.negSucc 265443184946,
    Int.ofNat 189380310836, Int.negSucc 72871676372, Int.ofNat 134070211130, Int.ofNat 225524814266, Int.negSucc 200702700496, Int.negSucc 168882319864, Int.negSucc 61839862665, Int.negSucc 46928485257,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 564854868905, Int.ofNat 1154730544611, Int.negSucc 1055020441685, Int.ofNat 1004993642263, Int.negSucc 817022094502, Int.ofNat 680280481550, Int.negSucc 384562201597, Int.ofNat 151739426363,
    Int.ofNat 256691476640, Int.negSucc 567186520251, Int.ofNat 1046615685400, Int.negSucc 1357355570786, Int.ofNat 1788545920112, Int.negSucc 1949350600563, Int.ofNat 2139865230366, Int.negSucc 1972483123541,
    Int.ofNat 1739575336987, Int.negSucc 1168171902117, Int.ofNat 502598312347, Int.ofNat 283615037383, Int.negSucc 1080428572101, Int.ofNat 1606798129600, Int.negSucc 2013571346673, Int.ofNat 1817815166812,
    Int.negSucc 1497902256945, Int.ofNat 629761774290, Int.ofNat 149480886928, Int.negSucc 962194291271, Int.ofNat 1451138852790, Int.negSucc 1419157916322, Int.ofNat 1152281664440, Int.negSucc 357431726403,
    Int.negSucc 252293595498, Int.ofNat 833232158718, Int.negSucc 970834568218, Int.ofNat 695588209616, Int.negSucc 250975159152, Int.negSucc 281047625299, Int.ofNat 533720501475, Int.negSucc 466761961799,
    Int.ofNat 114633746964, Int.ofNat 180598041051, Int.negSucc 378919788795, Int.ofNat 182119604692, Int.ofNat 241861724217, Int.negSucc 283992458289, Int.ofNat 295893094767, Int.ofNat 113270693615,
    Int.negSucc 541237788805, Int.ofNat 272972471010, Int.ofNat 90954381767, Int.negSucc 270943502658, Int.ofNat 278062370806, Int.negSucc 68712089829, Int.ofNat 37453605795, Int.ofNat 152625142098,
    Int.negSucc 335616668764, Int.ofNat 209387603015, Int.ofNat 350696877288, Int.negSucc 201379186349, Int.negSucc 166459979471, Int.negSucc 88321375750, Int.negSucc 72109623688, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 619455168635, Int.ofNat 1378795381863, Int.negSucc 1306914215211, Int.ofNat 1509870033007, Int.negSucc 1496639279113, Int.ofNat 1740250417156, Int.negSucc 1758302479354, Int.ofNat 1993813097167,
    Int.negSucc 1990773100660, Int.ofNat 2135545233653, Int.negSucc 2033572078924, Int.ofNat 1979198891513, Int.negSucc 1696811621697, Int.ofNat 1351184461251, Int.negSucc 860030213496, Int.ofNat 228765987290,
    Int.ofNat 368583986598, Int.negSucc 1098957627563, Int.ofNat 1535875834492, Int.negSucc 2008124447560, Int.ofNat 1964039712474, Int.negSucc 1847199516562, Int.ofNat 1221987149633, Int.negSucc 536455712173,
    Int.negSucc 309456970996, Int.ofNat 1045308419324, Int.negSucc 1441566870782, Int.ofNat 1573059823170, Int.negSucc 1162777220621, Int.ofNat 600034598834, Int.ofNat 159688188742, Int.negSucc 713246368136,
    Int.ofNat 974414910860, Int.negSucc 824375385979, Int.ofNat 426694748075, Int.ofNat 119361581152, Int.negSucc 437558754321, Int.ofNat 468971157741, Int.negSucc 299144628089, Int.negSucc 163768644188,
    Int.ofNat 251595754041, Int.negSucc 231159062347, Int.ofNat 29179234086, Int.ofNat 399981738980, Int.negSucc 242288375781, Int.ofNat 58081202429, Int.ofNat 178020071662, Int.negSucc 413691432641,
    Int.ofNat 175804431943, Int.ofNat 106143275489, Int.negSucc 147069245907, Int.ofNat 91234320286, Int.negSucc 170370274503, Int.ofNat 339175174913, Int.ofNat 147740611393, Int.negSucc 578160393716,
    Int.ofNat 258069069527, Int.ofNat 432153037877, Int.negSucc 181582271138, Int.negSucc 130739438270, Int.negSucc 121085475496, Int.negSucc 106447539730, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 933550304182, Int.negSucc 1850298435192, Int.ofNat 1842737058861, Int.negSucc 1803694539934, Int.ofNat 1751348424867, Int.negSucc 1674436056081, Int.ofNat 1541559081019, Int.negSucc 1398104154778,
    Int.ofNat 1143541513797, Int.negSucc 904901591233, Int.ofNat 504340667210, Int.negSucc 167531593837, Int.negSucc 350773203826, Int.ofNat 728805943827, Int.negSucc 1248743247051, Int.ofNat 1530684063299,
    Int.negSucc 1850552316845, Int.ofNat 1853424209344, Int.negSucc 1771886526246, Int.ofNat 1385904050620, Int.negSucc 871437290013, Int.ofNat 215084298941, Int.ofNat 456743560507, Int.negSucc 1003440506429,
    Int.ofNat 1349374215814, Int.negSucc 1385831187150, Int.ofNat 1120438334699, Int.negSucc 629062732061, Int.ofNat 45331963667, Int.ofNat 493466995417, Int.negSucc 729387108609, Int.ofNat 818199113884,
    Int.negSucc 464737487434, Int.ofNat 181936663874, Int.ofNat 184976694467, Int.negSucc 364819119094, Int.ofNat 186317851393, Int.negSucc 152733264251, Int.negSucc 159491385187, Int.ofNat 140545626514,
    Int.ofNat 33759741078, Int.negSucc 38471050396, Int.ofNat 263264108244, Int.negSucc 106206571255, Int.negSucc 77364775885, Int.ofNat 111241799293, Int.negSucc 150454044348, Int.ofNat 136572989132,
    Int.negSucc 98248504725, Int.negSucc 9934019514, Int.ofNat 89811384315, Int.negSucc 308569606243, Int.ofNat 508839349185, Int.ofNat 177162846250, Int.negSucc 716346772348, Int.ofNat 275498185430,
    Int.ofNat 431070499110, Int.negSucc 141352963886, Int.negSucc 51042145864, Int.negSucc 159378868030, Int.negSucc 151006974966, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 236588174293, Int.ofNat 431301760458, Int.negSucc 403516398415, Int.ofNat 291577810678, Int.negSucc 191857821567, Int.ofNat 8891978122, Int.ofNat 163004257883, Int.negSucc 409851410239,
    Int.ofNat 640734998669, Int.negSucc 922472493528, Int.ofNat 1170213290560, Int.negSucc 1423005539358, Int.ofNat 1605722762567, Int.negSucc 1731882298576, Int.ofNat 1738788226052, Int.negSucc 1639708648668,
    Int.ofNat 1381143812191, Int.negSucc 1028423257350, Int.ofNat 520171029616, Int.negSucc 31303013125, Int.negSucc 541353655795, Int.ofNat 906511010961, Int.negSucc 1238435778335, Int.ofNat 1234701109862,
    Int.negSucc 1105628739987, Int.ofNat 746872163121, Int.negSucc 250211263150, Int.negSucc 118242898620, Int.ofNat 587557465445, Int.negSucc 599445866671, Int.ofNat 689861785734, Int.negSucc 400885102556,
    Int.ofNat 146257896551, Int.ofNat 15795604277, Int.negSucc 286971150319, Int.ofNat 144389051606, Int.negSucc 201866606959, Int.ofNat 77196733331, Int.ofNat 42027216556, Int.ofNat 45010863176,
    Int.ofNat 60316059337, Int.ofNat 11963753107, Int.negSucc 54437633974, Int.ofNat 66681417247, Int.negSucc 27031099780, Int.negSucc 17954439335, Int.ofNat 218398794903, Int.negSucc 388989634225,
    Int.ofNat 50320196870, Int.ofNat 285008960649, Int.negSucc 427221798880, Int.ofNat 479401898736, Int.ofNat 219458059743, Int.negSucc 694864256665, Int.ofNat 270003885476, Int.ofNat 322013334903,
    Int.negSucc 85852698210, Int.ofNat 78324739307, Int.negSucc 201440656342, Int.negSucc 205918602226, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 610463981027, Int.ofNat 1253920265321, Int.negSucc 1272327854805, Int.ofNat 1350125440159, Int.negSucc 1414791405650, Int.ofNat 1517465156806, Int.negSucc 1609735007655, Int.ofNat 1699968736284,
    Int.negSucc 1784574035391, Int.ofNat 1805378916371, Int.negSucc 1831205724286, Int.ofNat 1713176405916, Int.negSucc 1625458988459, Int.ofNat 1312511123782, Int.negSucc 1081794041383, Int.ofNat 577196496673,
    Int.negSucc 238302499905, Int.negSucc 347823043380, Int.ofNat 675160745809, Int.negSucc 1123065719124, Int.ofNat 1273665867544, Int.negSucc 1345959612603, Int.ofNat 1221720030228, Int.negSucc 840152026629,
    Int.ofNat 525423867257, Int.ofNat 92803510916, Int.negSucc 349926860289, Int.ofNat 777343232729, Int.negSucc 771665516997, Int.ofNat 706501896280, Int.negSucc 489651497490, Int.ofNat 66294455020,
    Int.ofNat 107420375748, Int.negSucc 415532094088, Int.ofNat 381136707846, Int.negSucc 276347196909, Int.ofNat 118093623965, Int.ofNat 140374098232, Int.negSucc 207756854154, Int.ofNat 166409329338,
    Int.negSucc 5407668474, Int.negSucc 169642209857, Int.ofNat 337461575196, Int.negSucc 84216515675, Int.negSucc 168598630733, Int.ofNat 368320476870, Int.negSucc 538188806761, Int.negSucc 4868751957,
    Int.ofNat 541905188523, Int.negSucc 472072287855, Int.ofNat 291978835742, Int.ofNat 239840775819, Int.negSucc 518099517585, Int.ofNat 261053310994, Int.ofNat 105923079436, Int.negSucc 25229364585,
    Int.ofNat 254737359384, Int.negSucc 244505188264, Int.negSucc 269982167363, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 958057942280, Int.negSucc 2023674091892, Int.ofNat 1898443228814, Int.negSucc 1989845338867, Int.ofNat 1830979521422, Int.negSucc 1892692794451, Int.ofNat 1673124871149, Int.negSucc 1678964545446,
    Int.ofNat 1368719397781, Int.negSucc 1287713505003, Int.ofNat 870062481274, Int.negSucc 682575961647, Int.ofNat 178588075040, Int.ofNat 100345821929, Int.negSucc 607028613770, Int.ofNat 907628800595,
    Int.negSucc 1267316077533, Int.ofNat 1469881060979, Int.negSucc 1513715965445, Int.ofNat 1499911733643, Int.negSucc 1147066610038, Int.ofNat 890742172714, Int.negSucc 266443116582, Int.negSucc 97387803515,
    Int.ofNat 651006467238, Int.negSucc 871887143500, Int.ofNat 993550247554, Int.negSucc 893533782191, Int.ofNat 529466610133, Int.negSucc 200203215481, Int.negSucc 261643029324, Int.ofNat 484690747217,
    Int.negSucc 560646738735, Int.ofNat 425464045459, Int.negSucc 124313462230, Int.negSucc 190323585851, Int.ofNat 328286477901, Int.negSucc 339792905828, Int.ofNat 85226305921, Int.ofNat 283637437515,
    Int.negSucc 331728910739, Int.ofNat 413029838101, Int.ofNat 24283585945, Int.negSucc 480400316800, Int.ofNat 462958685976, Int.negSucc 421073625962, Int.negSucc 130071710729, Int.ofNat 675195925266,
    Int.negSucc 429471579974, Int.ofNat 78608731158, Int.ofNat 210874815062, Int.negSucc 257631401501, Int.ofNat 271959971043, Int.negSucc 183413619667, Int.ofNat 27129001779, Int.ofNat 465224184471,
    Int.negSucc 285024235610, Int.negSucc 340412297980, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_5_r0_e0_p6 : List (List Int) := [
  [
    Int.negSucc 333353461861, Int.ofNat 547613467995, Int.negSucc 597780975574, Int.ofNat 415176008770, Int.negSucc 389226403368, Int.ofNat 149152868696, Int.negSucc 41252782799, Int.negSucc 242235124190,
    Int.ofNat 427880071146, Int.negSucc 722042071333, Int.ofNat 958693996068, Int.negSucc 1202904843340, Int.ofNat 1430868025367, Int.negSucc 1538538415529, Int.ofNat 1668338852445, Int.negSucc 1552586212197,
    Int.ofNat 1495296714569, Int.negSucc 1123853747745, Int.ofNat 851022845279, Int.negSucc 310496279702, Int.negSucc 84139384769, Int.ofNat 571350416437, Int.negSucc 871586153808, Int.ofNat 1044295699342,
    Int.negSucc 1030918387039, Int.ofNat 793615566161, Int.negSucc 448871108516, Int.ofNat 24698777483, Int.ofNat 361139876239, Int.negSucc 564555645123, Int.ofNat 597372495996, Int.negSucc 415537644947,
    Int.ofNat 47916373716, Int.ofNat 182715592506, Int.negSucc 466652919357, Int.ofNat 340875679169, Int.negSucc 90450268602, Int.negSucc 154262202350, Int.ofNat 567366211221, Int.negSucc 351913066644,
    Int.ofNat 163850200710, Int.ofNat 222406724809, Int.negSucc 670795149416, Int.ofNat 422951161038, Int.negSucc 131046465926, Int.negSucc 230716269017, Int.ofNat 589138724127, Int.negSucc 340691842003,
    Int.negSucc 12893543643, Int.ofNat 132081841363, Int.negSucc 28186548246, Int.ofNat 319590969926, Int.negSucc 483735705598, Int.ofNat 57699472888, Int.ofNat 686796003829, Int.negSucc 319107719554,
    Int.negSucc 412840446486, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 603967008682, Int.ofNat 1247062000270, Int.negSucc 1242760081877, Int.ofNat 1317051925211, Int.negSucc 1336114685964, Int.ofNat 1433498192718, Int.negSucc 1453109386582, Int.ofNat 1546790467663,
    Int.negSucc 1532858777459, Int.ofNat 1581003500681, Int.negSucc 1492432122475, Int.ofNat 1445205719330, Int.negSucc 1247042521513, Int.ofNat 1066603272125, Int.negSucc 753827580322, Int.ofNat 447258970199,
    Int.negSucc 71446871022, Int.negSucc 277842025193, Int.ofNat 601306761565, Int.negSucc 836714491233, Int.ofNat 970173057680, Int.negSucc 934958855562, Int.ofNat 814151247262, Int.negSucc 486383293514,
    Int.ofNat 211086381318, Int.ofNat 198394022940, Int.negSucc 394915812872, Int.ofNat 538469596448, Int.negSucc 495490948783, Int.ofNat 215142427749, Int.negSucc 55100213052, Int.negSucc 345655237480,
    Int.ofNat 329794149370, Int.negSucc 328618933297, Int.ofNat 118288318094, Int.ofNat 313982884727, Int.negSucc 328095877124, Int.ofNat 523822843412, Int.negSucc 190083510946, Int.negSucc 196815153205,
    Int.ofNat 351356225280, Int.negSucc 577093421169, Int.ofNat 287990078408, Int.ofNat 96774799333, Int.negSucc 240517940061, Int.ofNat 355955921350, Int.negSucc 278277583351, Int.ofNat 90338693907,
    Int.ofNat 36220892942, Int.ofNat 60303111045, Int.ofNat 405458222996, Int.negSucc 719969664924, Int.ofNat 56467978470, Int.ofNat 889635108547, Int.negSucc 343118245564, Int.negSucc 481647187567,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 601387434373, Int.negSucc 1224906286903, Int.ofNat 1180890166823, Int.negSucc 1180276358850, Int.ofNat 1107674251998, Int.negSucc 1076033091310, Int.ofNat 963211155196, Int.negSucc 887736624201,
    Int.ofNat 724423888279, Int.negSucc 594138274741, Int.ofNat 382144664632, Int.negSucc 197808394756, Int.negSucc 35576399172, Int.ofNat 250733052136, Int.negSucc 443966576694, Int.ofNat 640187283854,
    Int.negSucc 707111488218, Int.ofNat 821328736824, Int.negSucc 692656676397, Int.ofNat 683534681674, Int.negSucc 374650227380, Int.ofNat 263190079675, Int.ofNat 77692500482, Int.negSucc 203311343660,
    Int.ofNat 344705847347, Int.negSucc 394421105040, Int.ofNat 203621475277, Int.negSucc 183535731232, Int.negSucc 180378146896, Int.ofNat 162252846649, Int.negSucc 310371562050, Int.ofNat 202559319556,
    Int.ofNat 62779153406, Int.negSucc 116536226864, Int.ofNat 454381034859, Int.negSucc 295936082138, Int.ofNat 210946461501, Int.ofNat 4229963561, Int.negSucc 349994773299, Int.ofNat 336404506572,
    Int.negSucc 319757015304, Int.ofNat 178465623115, Int.ofNat 92141204020, Int.negSucc 178810299270, Int.ofNat 168718498481, Int.negSucc 297507554818, Int.ofNat 336263872780, Int.negSucc 23294031293,
    Int.negSucc 46948850411, Int.ofNat 512491446913, Int.negSucc 826784151302, Int.ofNat 19962123117, Int.ofNat 1042743562220, Int.negSucc 354298705489, Int.negSucc 540624394208, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 118158288286, Int.ofNat 231810860444, Int.negSucc 203609860361, Int.ofNat 174160075421, Int.negSucc 106558470110, Int.ofNat 62011439406, Int.ofNat 49284845408, Int.negSucc 94296800154,
    Int.ofNat 247565081316, Int.negSucc 270873736663, Int.ofNat 453570246406, Int.negSucc 425806493605, Int.ofNat 611293263500, Int.negSucc 503712955269, Int.ofNat 653737800618, Int.negSucc 456588955271,
    Int.ofNat 533046726926, Int.negSucc 280120405817, Int.ofNat 264243217546, Int.negSucc 45276446640, Int.negSucc 46981309192, Int.ofNat 115126825050, Int.negSucc 237852207566, Int.ofNat 94726667962,
    Int.negSucc 201091463090, Int.negSucc 64905637728, Int.negSucc 5916796951, Int.negSucc 157428756117, Int.ofNat 121581123437, Int.negSucc 11352576360, Int.ofNat 23888584568, Int.ofNat 246106374937,
    Int.negSucc 168072701154, Int.ofNat 268190948282, Int.negSucc 164642852408, Int.negSucc 16108342872, Int.ofNat 75529235760, Int.negSucc 228815522452, Int.ofNat 262811101360, Int.negSucc 179203675227,
    Int.ofNat 177257443332, Int.negSucc 94975877138, Int.negSucc 138646214493, Int.ofNat 199398053382, Int.negSucc 395120772109, Int.ofNat 572355011850, Int.ofNat 1450806744, Int.negSucc 321695755541,
    Int.ofNat 609512687442, Int.negSucc 770069933336, Int.negSucc 47385949151, Int.ofNat 1120725488794, Int.negSucc 351285772662, Int.negSucc 583874345745, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 124779364340, Int.ofNat 418743701644, Int.negSucc 263747227999, Int.ofNat 448979646463, Int.negSucc 302834204678, Int.ofNat 500485794738, Int.negSucc 356100004938, Int.ofNat 554778670515,
    Int.negSucc 405460167366, Int.ofNat 584470809934, Int.negSucc 427491628415, Int.ofNat 558046069309, Int.negSucc 399962609920, Int.ofNat 451510605032, Int.negSucc 313410146630, Int.ofNat 266032776219,
    Int.negSucc 183336600722, Int.ofNat 43048487533, Int.negSucc 52261067104, Int.negSucc 139553857053, Int.ofNat 29708370992, Int.negSucc 204061936659, Int.ofNat 42451504761, Int.negSucc 132455535172,
    Int.ofNat 20831266610, Int.negSucc 1683508059, Int.ofNat 27014042447, Int.ofNat 61025968508, Int.ofNat 78964126009, Int.negSucc 6069023852, Int.ofNat 122735728326, Int.negSucc 121382996094,
    Int.ofNat 107918380159, Int.negSucc 126472037959, Int.ofNat 43954674524, Int.ofNat 50173845182, Int.negSucc 91363015240, Int.ofNat 277207153913, Int.negSucc 306669157625, Int.ofNat 242712513831,
    Int.negSucc 229637228075, Int.negSucc 212041615061, Int.ofNat 466418549072, Int.negSucc 504326333958, Int.ofNat 631903065037, Int.ofNat 126792142261, Int.negSucc 662033588002, Int.ofNat 661970085387,
    Int.negSucc 559031661853, Int.negSucc 134087730061, Int.ofNat 1109808522542, Int.negSucc 334378772953, Int.negSucc 606771378911, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 302628492452, Int.negSucc 528493781476, Int.ofNat 601010446573, Int.negSucc 528109347047, Int.ofNat 584548501046, Int.negSucc 520691774216, Int.ofNat 545614411888, Int.negSucc 494251639622,
    Int.ofNat 470553707434, Int.negSucc 434750508130, Int.ofNat 348491629433, Int.negSucc 332098336310, Int.ofNat 180537583420, Int.negSucc 188374553534, Int.negSucc 10684695676, Int.negSucc 25144831066,
    Int.negSucc 177899399795, Int.ofNat 116208538339, Int.negSucc 261470519759, Int.ofNat 187451770100, Int.negSucc 221278139294, Int.ofNat 160085563815, Int.negSucc 76468874373, Int.ofNat 53964972597,
    Int.ofNat 79004040665, Int.negSucc 54186417656, Int.ofNat 120592418135, Int.negSucc 63907105923, Int.negSucc 3912064014, Int.ofNat 68530258946, Int.negSucc 183841804606, Int.ofNat 235100828038,
    Int.negSucc 187133507643, Int.ofNat 180593912064, Int.ofNat 103056074066, Int.negSucc 224024931596, Int.ofNat 416655556494, Int.negSucc 557120611896, Int.ofNat 236653286659, Int.negSucc 90511442365,
    Int.negSucc 410126817069, Int.ofNat 810062417075, Int.negSucc 531313882769, Int.ofNat 430657145405, Int.ofNat 325720278675, Int.negSucc 935279433418, Int.ofNat 644572020050, Int.negSucc 243934422843,
    Int.negSucc 224441440875, Int.ofNat 1011276548603, Int.negSucc 305491706329, Int.negSucc 606771378911, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 151681951660, Int.ofNat 226121808341, Int.negSucc 286971212491, Int.ofNat 190455445897, Int.negSucc 237100552085, Int.ofNat 119389682796, Int.negSucc 152978915983, Int.ofNat 16069749363,
    Int.negSucc 37528767114, Int.negSucc 108869832549, Int.ofNat 97142539198, Int.negSucc 232529228115, Int.ofNat 224774369474, Int.negSucc 318583753893, Int.ofNat 304943474219, Int.negSucc 325134226728,
    Int.ofNat 293914727559, Int.negSucc 225515060360, Int.ofNat 169809055820, Int.negSucc 38027869155, Int.negSucc 34379158868, Int.ofNat 154293616379, Int.negSucc 213412985248, Int.ofNat 225388997862,
    Int.negSucc 224714307600, Int.ofNat 90041029912, Int.ofNat 3322755767, Int.negSucc 183376710368, Int.ofNat 337663495339, Int.negSucc 344015799635, Int.ofNat 434259389055, Int.negSucc 140488311149,
    Int.ofNat 26888105470, Int.ofNat 337127677803, Int.negSucc 601405355405, Int.ofNat 544752430281, Int.negSucc 610502335722, Int.ofNat 46032896527, Int.ofNat 336269407352, Int.negSucc 640787339397,
    Int.ofNat 993710228232, Int.negSucc 410866663258, Int.ofNat 16362280826, Int.ofNat 536962365467, Int.negSucc 1033791007775, Int.ofNat 550587137067, Int.ofNat 99773582830, Int.negSucc 302464197448,
    Int.ofNat 841223380429, Int.negSucc 267798802416, Int.negSucc 583874345745, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 118098995975, Int.ofNat 213150100913, Int.negSucc 238976650443, Int.ofNat 223597432808, Int.negSucc 243491282342, Int.ofNat 237193108542, Int.negSucc 238807344012, Int.ofNat 240021348839,
    Int.negSucc 209205088670, Int.ofNat 214307274398, Int.negSucc 140150577197, Int.ofNat 145412293741, Int.negSucc 29453021074, Int.ofNat 34241543005, Int.ofNat 98066891487, Int.negSucc 88023130113,
    Int.ofNat 181169367856, Int.negSucc 153836728115, Int.ofNat 135266262275, Int.negSucc 80233598159, Int.negSucc 94752382457, Int.ofNat 169379067969, Int.negSucc 448875771141, Int.ofNat 500265330693,
    Int.negSucc 695497712984, Int.ofNat 653661811992, Int.negSucc 516905344329, Int.ofNat 338147125950, Int.ofNat 199154378705, Int.negSucc 447842831175, Int.ofNat 1031377198403, Int.negSucc 1140797822023,
    Int.ofNat 1121944622691, Int.negSucc 878791028348, Int.ofNat 27518898395, Int.ofNat 485587824328, Int.negSucc 1319409227321, Int.ofNat 1580808751748, Int.negSucc 1172447596116, Int.ofNat 705466358981,
    Int.ofNat 593007537826, Int.negSucc 1334706285771, Int.ofNat 1518865165786, Int.negSucc 1360320155808, Int.ofNat 193194969791, Int.ofNat 808579814736, Int.negSucc 896324043982, Int.ofNat 1039532623493,
    Int.negSucc 225163832282, Int.negSucc 540624394208, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_5_r0_e0_M : List (List Int) := c2_LHA_5_r0_e0_p0 ++ c2_LHA_5_r0_e0_p1 ++ c2_LHA_5_r0_e0_p2 ++ c2_LHA_5_r0_e0_p3 ++ c2_LHA_5_r0_e0_p4 ++ c2_LHA_5_r0_e0_p5 ++ c2_LHA_5_r0_e0_p6
private def c2_LHA_5_r0_e0 : List (List Int) × Nat := (c2_LHA_5_r0_e0_M, 339639853169885790)
private def c2_LHA_5_r0 : List (List (List Int) × Nat) := [c2_LHA_5_r0_e0]

private def c2_LHA_5_r1_e0_p0 : List (List Int) := [
  [
    Int.negSucc 36889730287118901, Int.ofNat 67183469487408548, Int.negSucc 49727482982736094, Int.ofNat 27348098479255580, Int.negSucc 6968849273952620, Int.negSucc 6326922415147749, Int.ofNat 10970738772264167, Int.negSucc 8795664363007658,
    Int.ofNat 3482636040862768, Int.ofNat 1424931475285174, Int.negSucc 3915243248383010, Int.ofNat 3812915957043483, Int.negSucc 2165456513315665, Int.ofNat 292340183316215, Int.ofNat 931600971549580, Int.negSucc 1295617043030560,
    Int.ofNat 1060792564432005, Int.negSucc 621694827578098, Int.ofNat 257755047920641, Int.negSucc 61491583283609, Int.negSucc 2717361017215, Int.ofNat 6606393274034, Int.ofNat 482432623972, Int.negSucc 2164884796922,
    Int.ofNat 334918623126, Int.ofNat 796701232647, Int.negSucc 412721466964, Int.negSucc 203342281073, Int.ofNat 245455877388, Int.ofNat 19823500662, Int.negSucc 163501610639, Int.ofNat 41077529247,
    Int.ofNat 68403495023, Int.negSucc 82421235686, Int.negSucc 6789478392, Int.ofNat 52394496754, Int.negSucc 26281743463, Int.negSucc 4095860206, Int.ofNat 39761011167, Int.negSucc 10922583124,
    Int.ofNat 10225986035, Int.ofNat 11139284758, Int.negSucc 19022804724, Int.ofNat 17381519793, Int.negSucc 24727707149, Int.negSucc 17439661423, Int.ofNat 27673822532, Int.negSucc 33415186220,
    Int.ofNat 3442322623, Int.ofNat 45318577192, Int.negSucc 22952394410, Int.ofNat 1157645268, Int.ofNat 35568261935, Int.negSucc 22191757697, Int.negSucc 31444873750, Int.ofNat 14288123391,
    Int.ofNat 14377499122, Int.negSucc 22141940879, Int.negSucc 5169683932, Int.ofNat 46138472541, Int.ofNat 17793338295, Int.negSucc 44444635777, Int.negSucc 25939485869, Int.ofNat 25131577688,
    Int.ofNat 27043822450, Int.negSucc 4127443048, Int.negSucc 21816945430, Int.negSucc 4496505559, Int.ofNat 24517492653, Int.ofNat 29574521545, Int.ofNat 12712220950, Int.negSucc 7260846949,
    Int.negSucc 19076431467, Int.negSucc 19553609383, Int.negSucc 14321207976, Int.negSucc 8497499805, Int.negSucc 4153295405, Int.negSucc 1796311832, Int.negSucc 660775041, Int.negSucc 222675143
],
  [
    Int.ofNat 53958894629062335, Int.negSucc 97057793840281470, Int.ofNat 68506586051746305, Int.negSucc 32472044565549233, Int.ofNat 714213741156359, Int.ofNat 18401547813205270, Int.negSucc 22744471238407538, Int.ofNat 16053304891705439,
    Int.negSucc 5052190617566530, Int.negSucc 4102111780445958, Int.ofNat 8207501341477655, Int.negSucc 7397324845775678, Int.ofNat 3892798861534377, Int.negSucc 224984440732064, Int.negSucc 2036424415113258, Int.ofNat 2606213800920230,
    Int.negSucc 2059083946974045, Int.ofNat 1172402080724374, Int.negSucc 468341176256464, Int.ofNat 102044235840104, Int.ofNat 10840855906472, Int.negSucc 13089351269981, Int.negSucc 1472331697153, Int.ofNat 4349416912202,
    Int.negSucc 521122695476, Int.negSucc 1522617119497, Int.ofNat 640694343052, Int.ofNat 553241869804, Int.negSucc 571410159422, Int.negSucc 87106161867, Int.ofNat 367286046983, Int.negSucc 228834155824,
    Int.negSucc 49195677408, Int.ofNat 63088577150, Int.negSucc 4417179303, Int.negSucc 6487495753, Int.negSucc 63519755575, Int.ofNat 137241010738, Int.negSucc 43528338528, Int.negSucc 38748540681,
    Int.ofNat 141419248550, Int.negSucc 86224050430, Int.negSucc 8273974558, Int.ofNat 67808658903, Int.negSucc 96127374934, Int.negSucc 5812943716, Int.ofNat 39041886549, Int.negSucc 53607155687,
    Int.ofNat 5586666967, Int.ofNat 72404308888, Int.negSucc 14489250696, Int.negSucc 24018482025, Int.ofNat 71741647160, Int.negSucc 17967917351, Int.negSucc 93524725692, Int.ofNat 39954228321,
    Int.ofNat 40004458532, Int.negSucc 65874022950, Int.ofNat 6373820274, Int.ofNat 92134888148, Int.ofNat 20651836705, Int.negSucc 74144112262, Int.negSucc 54442723586, Int.ofNat 42180159880,
    Int.ofNat 63543872220, Int.negSucc 11459970941, Int.negSucc 47138262378, Int.negSucc 3973374780, Int.ofNat 47083770070, Int.ofNat 58633605193, Int.ofNat 26611057787, Int.negSucc 15889848774,
    Int.negSucc 37779572155, Int.negSucc 39056170405, Int.negSucc 28753827517, Int.negSucc 16754299792, Int.negSucc 8370523610, Int.negSucc 3516486035, Int.negSucc 1333832384, Int.negSucc 433512007
],
  [
    Int.negSucc 6181987688932504, Int.ofNat 7440577379056949, Int.ofNat 4966154317413015, Int.negSucc 19004473721071116, Int.ofNat 28336608088673675, Int.negSucc 29213154040607772, Int.ofNat 21981643886648361, Int.negSucc 10396933482517485,
    Int.negSucc 628731045885520, Int.ofNat 7440434339079229, Int.negSucc 8967126006183626, Int.ofNat 6523197511357764, Int.negSucc 2548760330169517, Int.negSucc 803978212061858, Int.ofNat 2494509867099028, Int.negSucc 2611480902693547,
    Int.ofNat 1858118386907971, Int.negSucc 961768444893968, Int.ofNat 334336641488088, Int.negSucc 45124804346081, Int.negSucc 23757878401202, Int.ofNat 11735359762849, Int.ofNat 3347596725503, Int.negSucc 4234228463190,
    Int.negSucc 66297758852, Int.ofNat 1746159035585, Int.negSucc 588835049080, Int.negSucc 545223958208, Int.ofNat 429232196676, Int.ofNat 132588635424, Int.negSucc 337868689448, Int.ofNat 40323650104,
    Int.ofNat 162770833667, Int.negSucc 157571473098, Int.negSucc 25602004158, Int.ofNat 102525547154, Int.negSucc 41440216734, Int.negSucc 10680981905, Int.ofNat 70618715572, Int.negSucc 10846057930,
    Int.ofNat 16975103189, Int.ofNat 16403231354, Int.negSucc 31007967816, Int.ofNat 30942179216, Int.negSucc 51219069817, Int.negSucc 31200756988, Int.ofNat 53964223882, Int.negSucc 67222871149,
    Int.ofNat 8854549461, Int.ofNat 90895064564, Int.negSucc 47995263181, Int.ofNat 3401966674, Int.ofNat 72267291856, Int.negSucc 48091184721, Int.negSucc 62095589553, Int.ofNat 31765585378,
    Int.ofNat 26276491565, Int.negSucc 44778038081, Int.negSucc 7245281737, Int.ofNat 91982538106, Int.ofNat 33063480188, Int.negSucc 89917525197, Int.negSucc 50370969846, Int.ofNat 52326751805,
    Int.ofNat 53325735210, Int.negSucc 10157081995, Int.negSucc 43395840596, Int.negSucc 7563530691, Int.ofNat 49874278039, Int.ofNat 58897812929, Int.ofNat 24347639460, Int.negSucc 15440059463,
    Int.negSucc 38454906246, Int.negSucc 38990218187, Int.negSucc 28338476464, Int.negSucc 16722589174, Int.negSucc 8134574342, Int.negSucc 3500567279, Int.negSucc 1282849125, Int.negSucc 429977627
],
  [
    Int.negSucc 41929546069745152, Int.ofNat 81858956841312750, Int.negSucc 75582110881330999, Int.ofNat 64599079885293706, Int.negSucc 49216603135075047, Int.ofNat 31147878502302356, Int.negSucc 13376527301482420, Int.negSucc 831251037164053,
    Int.ofNat 9230825443143295, Int.negSucc 11472148155720874, Int.ofNat 9068969802578822, Int.negSucc 4544227076860808, Int.ofNat 278852234217658, Int.ofNat 2327505721947274, Int.negSucc 3055054344248488, Int.ofNat 2499182321514447,
    Int.negSucc 1486296119180584, Int.ofNat 621878209505696, Int.negSucc 134393781811954, Int.negSucc 32355366363551, Int.ofNat 37693036889585, Int.negSucc 7739713752374, Int.negSucc 6032734296444, Int.ofNat 3808585196632,
    Int.ofNat 962560746976, Int.negSucc 1738078164614, Int.ofNat 139696112766, Int.ofNat 804899848727, Int.negSucc 437107823432, Int.negSucc 259403060048, Int.ofNat 368925016620, Int.negSucc 138553761324,
    Int.negSucc 93712188827, Int.ofNat 38692775437, Int.ofNat 30555605150, Int.negSucc 5581610477, Int.negSucc 84076903188, Int.ofNat 148816131605, Int.negSucc 34638064082, Int.negSucc 53874080721,
    Int.ofNat 146939814128, Int.negSucc 83859668681, Int.negSucc 14273119915, Int.ofNat 70219442389, Int.negSucc 98600737793, Int.negSucc 2479289994, Int.ofNat 38076039415, Int.negSucc 56093997897,
    Int.ofNat 13499133734, Int.ofNat 68665797935, Int.negSucc 17648362210, Int.negSucc 18030890219, Int.ofNat 67640120440, Int.negSucc 21865694141, Int.negSucc 89882396411, Int.ofNat 41585185060,
    Int.ofNat 38382413953, Int.negSucc 67144170485, Int.ofNat 10353557054, Int.ofNat 94478893188, Int.ofNat 14080029943, Int.negSucc 77219192227, Int.negSucc 49067937881, Int.ofNat 45054501788,
    Int.ofNat 61376852201, Int.negSucc 14021847772, Int.negSucc 47258423945, Int.negSucc 1226581241, Int.ofNat 49176595439, Int.ofNat 57774981505, Int.ofNat 24501951413, Int.negSucc 17625111902,
    Int.negSucc 38458785457, Int.negSucc 38757427295, Int.negSucc 28155025287, Int.negSucc 16218554143, Int.negSucc 8020618161, Int.negSucc 3341592087, Int.negSucc 1254433739, Int.negSucc 404886165
],
  [
    Int.ofNat 64060798045412310, Int.negSucc 121038118574622031, Int.ofNat 101312571788388197, Int.negSucc 73131436586485901, Int.ofNat 42264053502029571, Int.negSucc 14558416903235819, Int.negSucc 5569682983572648, Int.ofNat 16176056167204721,
    Int.negSucc 18002524688174167, Int.ofNat 13812046545181257, Int.negSucc 7149149718512913, Int.ofNat 1057181142676481, Int.ofNat 2745165919798260, Int.negSucc 3994341922171661, Int.ofNat 3433082918208330, Int.negSucc 2128539995282393,
    Int.ofNat 919111559724796, Int.negSucc 182784126377958, Int.negSucc 94071345341371, Int.ofNat 106656521800566, Int.negSucc 42843920656633, Int.negSucc 652259165110, Int.ofNat 9281799668885, Int.negSucc 2625253891562,
    Int.negSucc 2225242282397, Int.ofNat 1809060247619, Int.ofNat 215260452727, Int.negSucc 844628177836, Int.ofNat 167094180633, Int.ofNat 389610722366, Int.negSucc 326469918766, Int.negSucc 93502205641,
    Int.ofNat 223258939581, Int.negSucc 123821176292, Int.negSucc 58133627536, Int.ofNat 88066283423, Int.negSucc 6872390252, Int.negSucc 13882743617, Int.ofNat 40388285197, Int.ofNat 21527376993,
    Int.ofNat 9137211047, Int.negSucc 2859560325, Int.negSucc 9988455979, Int.ofNat 20216940532, Int.negSucc 56767022089, Int.negSucc 20047957320, Int.ofNat 49484833064, Int.negSucc 67787460792,
    Int.ofNat 14632856007, Int.ofNat 90930722528, Int.negSucc 53521748677, Int.ofNat 6461756940, Int.ofNat 75083580749, Int.negSucc 58617048474, Int.negSucc 59559024631, Int.ofNat 41069743594,
    Int.ofNat 18765303186, Int.negSucc 46062929158, Int.ofNat 2279340635, Int.ofNat 90574374651, Int.ofNat 25157080200, Int.negSucc 92351073451, Int.negSucc 45562867597, Int.ofNat 58110756967,
    Int.ofNat 50824173478, Int.negSucc 15768477171, Int.negSucc 42460912099, Int.negSucc 3160918318, Int.ofNat 52229505531, Int.ofNat 57956071189, Int.ofNat 21086199463, Int.negSucc 18136423000,
    Int.negSucc 39276796003, Int.negSucc 38585790469, Int.negSucc 27418047319, Int.negSucc 15915114415, Int.negSucc 7632770973, Int.negSucc 3234987681, Int.negSucc 1172280932, Int.negSucc 386516330
],
  [
    Int.negSucc 50749224565556083, Int.ofNat 92846493799128214, Int.negSucc 69421700337984901, Int.ofNat 37888850770948080, Int.negSucc 6653374635864015, Int.negSucc 17004564787234764, Int.ofNat 29127150614283568, Int.negSucc 29825598263137140,
    Int.ofNat 22466888792028071, Int.negSucc 11850075521025421, Int.ofNat 2259145029427733, Int.ofNat 3821002296805342, Int.negSucc 5974586492968831, Int.ofNat 5269544188604620, Int.negSucc 3302744335816311, Int.ofNat 1387418724617836,
    Int.negSucc 173903596965867, Int.negSucc 296053747280524, Int.ofNat 301721765526068, Int.negSucc 152541389308791, Int.ofNat 32413449164714, Int.ofNat 12894431806801, Int.negSucc 11365499773200, Int.ofNat 306366291545,
    Int.ofNat 3583098769413, Int.negSucc 1378708000360, Int.negSucc 979110392910, Int.ofNat 1052658170842, Int.negSucc 30591640123, Int.negSucc 545933933780, Int.ofNat 285064044519, Int.ofNat 54090477674,
    Int.negSucc 147859725359, Int.negSucc 30161377357, Int.ofNat 91642773433, Int.ofNat 9650258104, Int.negSucc 124226664422, Int.ofNat 161076840762, Int.negSucc 10416313223, Int.negSucc 80942377551,
    Int.ofNat 150230059708, Int.negSucc 74793320983, Int.negSucc 25208328742, Int.ofNat 71583098135, Int.negSucc 100932829932, Int.ofNat 4248195453, Int.ofNat 35035279513, Int.negSucc 60282891162,
    Int.ofNat 29452296110, Int.ofNat 60404262108, Int.negSucc 24036640798, Int.negSucc 5137668476, Int.ofNat 58418761646, Int.negSucc 29986208890, Int.negSucc 80838670245, Int.ofNat 44065595203,
    Int.ofNat 34230708139, Int.negSucc 68288885136, Int.ofNat 18181221687, Int.ofNat 97952169247, Int.ofNat 1019373074, Int.negSucc 82652786180, Int.negSucc 37797708838, Int.ofNat 50426445604,
    Int.ofNat 56260462841, Int.negSucc 18928852291, Int.negSucc 46850498999, Int.ofNat 4315912757, Int.ofNat 53050604315, Int.ofNat 55744754863, Int.ofNat 20173924870, Int.negSucc 20953205422,
    Int.negSucc 39643999424, Int.negSucc 38067317153, Int.negSucc 26934493261, Int.negSucc 15170092955, Int.negSucc 7349335243, Int.negSucc 3011914294, Int.negSucc 1107107462, Int.negSucc 352440837
],
  [
    Int.ofNat 13405563223678056, Int.negSucc 19992235680983183, Int.ofNat 2139255142705889, Int.ofNat 20066925645742869, Int.negSucc 38709533572018168, Int.ofNat 47830414795117072, Int.negSucc 45527157840020742, Int.ofNat 34133246814986731,
    Int.negSucc 18643449588733954, Int.ofNat 4335936391972663, Int.ofNat 5236862124585200, Int.negSucc 9100724796393839, Int.ofNat 8459994826672354, Int.negSucc 5544472393587059, Int.ofNat 2416819552400946, Int.negSucc 268034374542311,
    Int.negSucc 659753914032224, Int.ofNat 724218622158445, Int.negSucc 434109331992396, Int.ofNat 149886354002969, Int.negSucc 4029903741935, Int.negSucc 26348144374330, Int.ofNat 10912411633327, Int.ofNat 3275680900561,
    Int.negSucc 4712759610413, Int.ofNat 647620212623, Int.ofNat 1588956641129, Int.negSucc 886956362898, Int.negSucc 449737571501, Int.ofNat 690391313672, Int.negSucc 170915357175, Int.negSucc 316738575099,
    Int.ofNat 258766849796, Int.negSucc 37002257091, Int.negSucc 93499260762, Int.ofNat 40222045833, Int.ofNat 50019382504, Int.negSucc 3855773489, Int.negSucc 19251490610, Int.ofNat 70906571646,
    Int.ofNat 4940303655, Int.negSucc 38999257579, Int.ofNat 23505991354, Int.ofNat 5023454426, Int.negSucc 66362296079, Int.negSucc 1562904498, Int.ofNat 40995048834, Int.negSucc 66535883093,
    Int.ofNat 23685474248, Int.ofNat 88469861713, Int.negSucc 60066639694, Int.ofNat 10834190157, Int.ofNat 77683253798, Int.negSucc 73882805565, Int.negSucc 54836617450, Int.ofNat 55414592610,
    Int.ofNat 6211207209, Int.negSucc 47475316372, Int.ofNat 18716473204, Int.ofNat 86519100744, Int.ofNat 11010969121, Int.negSucc 94213583348, Int.negSucc 36674050157, Int.ofNat 66286593363,
    Int.ofNat 45975414560, Int.negSucc 24684873078, Int.negSucc 40182605729, Int.ofNat 4482824590, Int.ofNat 55589673437, Int.ofNat 55773399355, Int.ofNat 15579008230, Int.negSucc 22413914439,
    Int.negSucc 40369814992, Int.negSucc 37743937829, Int.negSucc 25862966192, Int.negSucc 14605351906, Int.negSucc 6843666363, Int.negSucc 2826550711, Int.negSucc 1005475736, Int.negSucc 322331746
],
  [
    Int.ofNat 24728769570832375, Int.negSucc 52595493054553131, Int.ofNat 60043394894878323, Int.negSucc 66932250859475644, Int.ofNat 68012902891405732, Int.negSucc 60313650260673193, Int.ofNat 44557240509978015, Int.negSucc 24704944558064072,
    Int.ofNat 6022928443506409, Int.ofNat 7218390959164585, Int.negSucc 13264098518394626, Int.ofNat 13035908492696010, Int.negSucc 9132087534272544, Int.ofNat 4387762483766958, Int.negSucc 757440664482777, Int.negSucc 1074463650097607,
    Int.ofNat 1418204444873144, Int.negSucc 998232170861250, Int.ofNat 450299949665904, Int.negSucc 94017393494993, Int.negSucc 34995477958919, Int.ofNat 35232241391030, Int.negSucc 5859088334769, Int.negSucc 7750299132566,
    Int.ofNat 5023252681463, Int.ofNat 817259119096, Int.negSucc 2391905479152, Int.ofNat 706957301190, Int.ofNat 752206730493, Int.negSucc 735873896160, Int.negSucc 25484236258, Int.ofNat 318490730012,
    Int.negSucc 132706797887, Int.negSucc 162672805006, Int.ofNat 147591249668, Int.ofNat 61527431449, Int.negSucc 172863948418, Int.ofNat 150248392066, Int.ofNat 37519766339, Int.negSucc 109502904215,
    Int.ofNat 135808352642, Int.negSucc 52599812506, Int.negSucc 37425046063, Int.ofNat 65102723386, Int.negSucc 98506740560, Int.ofNat 14549228235, Int.ofNat 28026472512, Int.negSucc 64587638131,
    Int.ofNat 53061945093, Int.ofNat 46534091388, Int.negSucc 33604098246, Int.ofNat 15863836820, Int.ofNat 42503451448, Int.negSucc 42733071163, Int.negSucc 63314984767, Int.ofNat 45859151390,
    Int.ofNat 25898245469, Int.negSucc 66467043253, Int.ofNat 29380729417, Int.ofNat 99929715644, Int.negSucc 17960326018, Int.negSucc 88807710097, Int.negSucc 19979781695, Int.ofNat 57405830474,
    Int.ofNat 46824511499, Int.negSucc 25636302374, Int.negSucc 44626488037, Int.ofNat 12642473841, Int.ofNat 57995574523, Int.ofNat 51962479245, Int.ofNat 13479644136, Int.negSucc 25561819049,
    Int.negSucc 40992183361, Int.negSucc 36821690802, Int.negSucc 25063101439, Int.negSucc 13660179051, Int.negSucc 6413646130, Int.negSucc 2565335089, Int.negSucc 912791805, Int.negSucc 284698347
]
]

private def c2_LHA_5_r1_e0_p1 : List (List Int) := [
  [
    Int.negSucc 43591350740576284, Int.ofNat 86777240675155621, Int.negSucc 84524967993032253, Int.ofNat 78058734075699589, Int.negSucc 65434248464965261, Int.ofNat 46792816190268578, Int.negSucc 24893280115678313, Int.ofNat 4176028070579534,
    Int.ofNat 11100527262632575, Int.negSucc 18609714213618735, Int.ofNat 18695789105049449, Int.negSucc 13845471775610650, Int.ofNat 7333837029859524, Int.negSucc 1833360028213928, Int.negSucc 1365314045767785, Int.ofNat 2328667569685233,
    Int.negSucc 1903667154784070, Int.ofNat 1037278630947477, Int.negSucc 340351022901528, Int.ofNat 206238202524, Int.ofNat 71020252741782, Int.negSucc 34028682821916, Int.negSucc 3491326978481, Int.ofNat 11720732059941,
    Int.negSucc 3844573415228, Int.negSucc 2660854267921, Int.ofNat 2672701826568, Int.ofNat 12797344309, Int.negSucc 1363104199116, Int.ofNat 713868632521, Int.ofNat 252941842453, Int.negSucc 539505584153,
    Int.ofNat 167031838259, Int.ofNat 110086559273, Int.negSucc 85338225048, Int.negSucc 64399366607, Int.ofNat 112250516175, Int.ofNat 43100117164, Int.negSucc 112034902926, Int.ofNat 122730371689,
    Int.ofNat 17004400408, Int.negSucc 92730296571, Int.ofNat 63383038370, Int.negSucc 10310007874, Int.negSucc 78728379900, Int.ofNat 22559450033, Int.ofNat 27178642272, Int.negSucc 59811223194,
    Int.ofNat 34742545269, Int.ofNat 79644340260, Int.negSucc 63169990132, Int.ofNat 15276015546, Int.ofNat 76437790102, Int.negSucc 89610412083, Int.negSucc 47263547904, Int.ofNat 72147308518,
    Int.negSucc 10689528371, Int.negSucc 47711435421, Int.ofNat 42019485419, Int.ofNat 77469419366, Int.negSucc 10235378892, Int.negSucc 92232114216, Int.negSucc 22682151363, Int.ofNat 74349774670,
    Int.ofNat 37923953480, Int.negSucc 35860470653, Int.negSucc 35557090963, Int.ofNat 15556829124, Int.ofNat 59041952009, Int.ofNat 51495084115, Int.ofNat 7828561031, Int.negSucc 27883029489,
    Int.negSucc 41337312874, Int.negSucc 36250291586, Int.negSucc 23666992830, Int.negSucc 12858037255, Int.negSucc 5836556033, Int.negSucc 2322509296, Int.negSucc 805353077, Int.negSucc 247813394
],
  [
    Int.ofNat 37173744620688891, Int.negSucc 71930233498327677, Int.ofNat 64464064918296780, Int.negSucc 51712884712176570, Int.ofNat 34317203440336729, Int.negSucc 14449103484821453, Int.negSucc 4393113691288859, Int.ofNat 18500616187195746,
    Int.negSucc 25412506839661679, Int.ofNat 24901285432572166, Int.negSucc 18944696784532744, Int.ofNat 10738337038096746, Int.negSucc 3320918931376699, Int.negSucc 1480617455599033, Int.ofNat 3359328046393459, Int.negSucc 3123919415992554,
    Int.ofNat 1964298212298637, Int.negSucc 825267578726785, Int.ofNat 139410369991311, Int.ofNat 97271612570759, Int.negSucc 86676458437828, Int.ofNat 19303928422545, Int.ofNat 15537808949545, Int.negSucc 13494705589048,
    Int.ofNat 903861176246, Int.ofNat 4692314728141, Int.negSucc 2575610141412, Int.negSucc 839373479102, Int.ofNat 1581739587031, Int.negSucc 418721264196, Int.negSucc 614480775655, Int.ofNat 495563371081,
    Int.ofNat 51507841171, Int.negSucc 327626539081, Int.ofNat 132807510596, Int.ofNat 162022200533, Int.negSucc 193433384376, Int.ofNat 82852866726, Int.ofNat 108149613208, Int.negSucc 116427082518,
    Int.ofNat 83801069286, Int.negSucc 14039325967, Int.negSucc 42825954659, Int.ofNat 42168908212, Int.negSucc 86311016959, Int.ofNat 28479373213, Int.ofNat 15404677829, Int.negSucc 66667873297,
    Int.ofNat 82043008410, Int.ofNat 26763509194, Int.negSucc 45767476804, Int.ofNat 45012507906, Int.ofNat 18834313286, Int.negSucc 59990797841, Int.negSucc 34084853929, Int.ofNat 44843627432,
    Int.ofNat 11501019205, Int.negSucc 57541871084, Int.ofNat 42715790418, Int.ofNat 96193971406, Int.negSucc 41042950616, Int.negSucc 92824223267, Int.ofNat 4359258920, Int.ofNat 64362977782,
    Int.ofNat 31592456876, Int.negSucc 33076633987, Int.negSucc 38760664086, Int.ofNat 23465838891, Int.ofNat 62769241942, Int.ofNat 45689836497, Int.ofNat 4379394018, Int.negSucc 30928250903,
    Int.negSucc 42008915887, Int.negSucc 34827564828, Int.negSucc 22536110484, Int.negSucc 11775884862, Int.negSucc 5297219414, Int.negSucc 2052675822, Int.negSucc 698092880, Int.negSucc 211965250
],
  [
    Int.negSucc 14237255684699843, Int.ofNat 25881872304962325, Int.negSucc 18373667183791288, Int.ofNat 6894841900689992, Int.ofNat 6705547754987265, Int.negSucc 19735009159832611, Int.ofNat 29253687399313344, Int.negSucc 33063429794044853,
    Int.ofNat 30599274603847704, Int.negSucc 23198727192781042, Int.ofNat 13548408683317804, Int.negSucc 4574799047808569, Int.negSucc 1652728465134715, Int.ofNat 4489513161022095, Int.negSucc 4574856072261242, Int.ofNat 3196871995309366,
    Int.negSucc 1578086184616226, Int.ofNat 434569009407398, Int.ofNat 79754399204219, Int.negSucc 158517997062608, Int.ofNat 71735168788030, Int.ofNat 5735897567135, Int.negSucc 25240062260202, Int.ofNat 10995042742934,
    Int.ofNat 3658113876523, Int.negSucc 6102861336327, Int.ofNat 1448663381643, Int.ofNat 2052567202552, Int.negSucc 1867136299704, Int.ofNat 29478713113, Int.ofNat 854245943051, Int.negSucc 521142220741,
    Int.negSucc 132331366351, Int.ofNat 246143513078, Int.ofNat 37536276228, Int.negSucc 218588071725, Int.ofNat 131731147922, Int.ofNat 149572184185, Int.negSucc 220438110605, Int.ofNat 146572234201,
    Int.ofNat 56903005956, Int.negSucc 154257119054, Int.ofNat 95903574649, Int.negSucc 20623414813, Int.negSucc 88806129516, Int.ofNat 47707218457, Int.ofNat 6581585265, Int.negSucc 42426081075,
    Int.ofNat 45563622975, Int.ofNat 59343644904, Int.negSucc 56368377292, Int.ofNat 17956214314, Int.ofNat 65794658053, Int.negSucc 98675346504, Int.negSucc 36111302872, Int.ofNat 86106048259,
    Int.negSucc 29557769835, Int.negSucc 44687295157, Int.ofNat 70298638356, Int.ofNat 60809037155, Int.negSucc 38454298991, Int.negSucc 82200934028, Int.negSucc 2860784999, Int.ofNat 78449368845,
    Int.ofNat 25876823182, Int.negSucc 47157039358, Int.negSucc 27402523591, Int.ofNat 29770663492, Int.ofNat 61236045781, Int.ofNat 44109868659, Int.negSucc 1954441267, Int.negSucc 33897502093,
    Int.negSucc 41675635541, Int.negSucc 33882495720, Int.negSucc 20866111083, Int.negSucc 10779638534, Int.negSucc 4703235563, Int.negSucc 1780497316, Int.negSucc 597872808, Int.negSucc 173994788
],
  [
    Int.negSucc 9730947088260840, Int.ofNat 21007026328909971, Int.negSucc 25246507969837587, Int.ofNat 31016498297127586, Int.negSucc 36527120741342722, Int.ofNat 39748121672196168, Int.negSucc 39042559472980027, Int.ofNat 33832404632233762,
    Int.negSucc 24946618858762647, Int.ofNat 14399515668979206, Int.negSucc 4641354118911716, Int.negSucc 2370725308589822, Int.ofNat 5828629759248464, Int.negSucc 6165138941468174, Int.ofNat 4614193751030617, Int.negSucc 2538508502194246,
    Int.ofNat 888959857956073, Int.negSucc 8608328741629, Int.negSucc 233119693269419, Int.ofNat 156158681414251, Int.negSucc 28238806097003, Int.negSucc 32318433034675, Int.ofNat 27989340814951, Int.negSucc 4038218214754,
    Int.negSucc 8373025379438, Int.ofNat 6048732757148, Int.ofNat 396744006193, Int.negSucc 2998217362060, Int.ofNat 1411173271027, Int.ofNat 692063198964, Int.negSucc 1173869982593, Int.ofNat 298992218353,
    Int.ofNat 408828039243, Int.negSucc 387351934589, Int.negSucc 25209858796, Int.ofNat 271245660760, Int.negSucc 118013789885, Int.negSucc 63111034431, Int.ofNat 173730740788, Int.negSucc 67039100650,
    Int.negSucc 18348057096, Int.ofNat 33243351736, Int.negSucc 29640857127, Int.negSucc 2859248667, Int.negSucc 61639615389, Int.ofNat 44731391921, Int.negSucc 2099227488, Int.negSucc 63586865215,
    Int.ofNat 110116056656, Int.ofNat 3314492618, Int.negSucc 58754484580, Int.ofNat 78814813248, Int.negSucc 11348970337, Int.negSucc 80063956022, Int.ofNat 7934581493, Int.ofNat 38826266755,
    Int.negSucc 9948788719, Int.negSucc 36914455913, Int.ofNat 55649506366, Int.ofNat 81221264818, Int.negSucc 64244951191, Int.negSucc 90482512795, Int.ofNat 33322585137, Int.ofNat 68739245093,
    Int.ofNat 9871034292, Int.negSucc 39455415777, Int.negSucc 27240314573, Int.ofNat 35927579318, Int.ofNat 65509313429, Int.ofNat 36231368750, Int.negSucc 6852257646, Int.negSucc 36294617965,
    Int.negSucc 42101557682, Int.negSucc 31925672855, Int.negSucc 19410710221, Int.negSucc 9644913460, Int.negSucc 4104536915, Int.negSucc 1530376080, Int.negSucc 490224271, Int.negSucc 144030528
],
  [
    Int.ofNat 22668749242659499, Int.negSucc 45563155371590630, Int.ofNat 45952100694423274, Int.negSucc 45719347378299048, Int.ofNat 43827577175696605, Int.negSucc 39382635912992821, Int.ofNat 32079068149761336, Int.negSucc 22500707923166041,
    Int.ofNat 12081843604488626, Int.negSucc 2674137029916739, Int.negSucc 4117687824910832, Int.ofNat 7518769862682498, Int.negSucc 7798456632015232, Int.ofNat 6030005372833320, Int.negSucc 3552165006907502, Int.ofNat 1429335899638433,
    Int.negSucc 159118129754057, Int.negSucc 296466085302576, Int.ofNat 265585632667200, Int.negSucc 91805193678557, Int.negSucc 25874499638765, Int.ofNat 47927815381944, Int.negSucc 20114553924641, Int.negSucc 6125131983624,
    Int.ofNat 11566761888436, Int.negSucc 4045192238386, Int.negSucc 2876173249830, Int.ofNat 3557001976097, Int.negSucc 765299614867, Int.negSucc 1306411917587, Int.ofNat 1091220477587, Int.ofNat 1660560290,
    Int.negSucc 531231509139, Int.ofNat 194364484549, Int.ofNat 304982671531, Int.negSucc 335408484175, Int.ofNat 36899385677, Int.ofNat 304493140514, Int.negSucc 287970194618, Int.ofNat 102084879883,
    Int.ofNat 121450263573, Int.negSucc 196283906078, Int.ofNat 101039242195, Int.negSucc 23185314599, Int.negSucc 86521545029, Int.ofNat 66410179479, Int.negSucc 21806222056, Int.negSucc 9391732793,
    Int.ofNat 53297737809, Int.ofNat 22714406434, Int.negSucc 32711030071, Int.ofNat 16866330327, Int.ofNat 39127378628, Int.negSucc 91540886934, Int.negSucc 20913789662, Int.ofNat 89293979023,
    Int.negSucc 45358475531, Int.negSucc 35737741649, Int.ofNat 98176916194, Int.ofNat 34806999220, Int.negSucc 71044549616, Int.negSucc 60097528731, Int.ofNat 22313208469, Int.ofNat 73711512066,
    Int.ofNat 9648345698, Int.negSucc 55006723836, Int.negSucc 14726732698, Int.ofNat 45827470236, Int.ofNat 60447420172, Int.ofNat 32741477907, Int.negSucc 13185334994, Int.negSucc 39523844170,
    Int.negSucc 40852960431, Int.negSucc 30488827561, Int.negSucc 17568608273, Int.negSucc 8522077145, Int.negSucc 3548987542, Int.negSucc 1259679960, Int.negSucc 407091810, Int.negSucc 110080205
],
  [
    Int.negSucc 21622459982896541, Int.ofNat 42595744790659429, Int.negSucc 40540164050568786, Int.ofNat 36822376423283938, Int.negSucc 31225779462135371, Int.ofNat 23818747494650071, Int.negSucc 15149957978740674, Int.ofNat 6269038054730459,
    Int.ofNat 1497878638058350, Int.negSucc 6962992403183278, Int.ofNat 9505280372126900, Int.negSucc 9296126556422290, Int.ofNat 7199518368060412, Int.negSucc 4393521072954629, Int.ofNat 1909902774334430, Int.negSucc 313821041706690,
    Int.negSucc 351034701262780, Int.ofNat 387153436510781, Int.negSucc 179603054917343, Int.negSucc 2142166614715, Int.ofNat 65958760994656, Int.negSucc 44169362116001, Int.ofNat 3778097590608, Int.ofNat 15179062756420,
    Int.negSucc 10952143124388, Int.negSucc 11354858437, Int.ofNat 5043081545215, Int.negSucc 3110591028091, Int.negSucc 630719664082, Int.ofNat 1968792749173, Int.negSucc 975036770253, Int.negSucc 393645904906,
    Int.ofNat 671531603466, Int.negSucc 137681834292, Int.negSucc 301511331744, Int.ofNat 261976872439, Int.ofNat 115016699277, Int.negSucc 253325483655, Int.ofNat 170984191895, Int.ofNat 64670765914,
    Int.negSucc 154794557054, Int.ofNat 66044010023, Int.ofNat 10205753545, Int.negSucc 64443344614, Int.negSucc 26636749219, Int.ofNat 57955165958, Int.negSucc 18681146925, Int.negSucc 51972185419,
    Int.ofNat 125015137412, Int.negSucc 17338297376, Int.negSucc 68832267464, Int.ofNat 107511647344, Int.negSucc 42337104702, Int.negSucc 98287088601, Int.ofNat 58288095788, Int.ofNat 26608979291,
    Int.negSucc 36698432941, Int.negSucc 1619394627, Int.ofNat 63951208505, Int.ofNat 49616122565, Int.negSucc 80834644557, Int.negSucc 76695324348, Int.ofNat 61886254720, Int.ofNat 67141249103,
    Int.negSucc 16951795652, Int.negSucc 42190185267, Int.negSucc 8633158891, Int.ofNat 48300030297, Int.ofNat 63840880128, Int.ofNat 23239737358, Int.negSucc 19402921836, Int.negSucc 40698869283,
    Int.negSucc 40686112417, Int.negSucc 28064477279, Int.negSucc 15838275877, Int.negSucc 7431584148, Int.negSucc 2948830498, Int.negSucc 1051352254, Int.negSucc 311668701, Int.negSucc 88106559
],
  [
    Int.ofNat 11692295901718862, Int.negSucc 22524666720052907, Int.ofNat 19973122166629739, Int.negSucc 15848016993763918, Int.ofNat 10439491175862842, Int.negSucc 4287681438999162, Int.negSucc 1812654056274683, Int.ofNat 6934121888221051,
    Int.negSucc 10257172215463623, Int.ofNat 11344901992641929, Int.negSucc 10318512548624903, Int.ofNat 7828796116416852, Int.negSucc 4814339625809988, Int.ofNat 2154894393859874, Int.negSucc 382985727902217, Int.negSucc 417325494827325,
    Int.ofNat 507740233258140, Int.negSucc 276240530821461, Int.ofNat 34354070098860, Int.ofNat 78695863161059, Int.negSucc 72637948598049, Int.ofNat 21342083282255, Int.ofNat 14837395081183, Int.negSucc 19156712783759,
    Int.ofNat 6238108407953, Int.ofNat 4617329731339, Int.negSucc 5975017327922, Int.ofNat 1587390199699, Int.ofNat 1905658322070, Int.negSucc 2045166242601, Int.ofNat 269542468565, Int.ofNat 862201437682,
    Int.negSucc 615708818504, Int.negSucc 189373649248, Int.ofNat 574452357370, Int.negSucc 243783230428, Int.negSucc 201000967755, Int.ofNat 419301630641, Int.negSucc 226658997646, Int.negSucc 31093639122,
    Int.ofNat 176325982829, Int.negSucc 178219122580, Int.ofNat 63032192031, Int.negSucc 21577118610, Int.negSucc 60180557042, Int.ofNat 71480782883, Int.negSucc 56806997277, Int.ofNat 39374258458,
    Int.ofNat 55857864638, Int.negSucc 31325867141, Int.ofNat 11038160590, Int.ofNat 10937236904, Int.negSucc 8224134951, Int.negSucc 59198887266, Int.negSucc 2050109956, Int.ofNat 72443940182,
    Int.negSucc 50225727065, Int.negSucc 18612025930, Int.ofNat 115621582853, Int.ofNat 506411527, Int.negSucc 101326690655, Int.negSucc 24294095394, Int.ofNat 49969078839, Int.ofNat 55578616061,
    Int.negSucc 9568522420, Int.negSucc 54605261234, Int.ofNat 2666704842, Int.ofNat 60940873404, Int.ofNat 54839529697, Int.ofNat 17104507352, Int.negSucc 24778371315, Int.negSucc 43602811837,
    Int.negSucc 38431368602, Int.negSucc 26076083613, Int.negSucc 13972194530, Int.negSucc 6273165613, Int.negSucc 2478251648, Int.negSucc 810377575, Int.negSucc 250634084, Int.negSucc 61582666
],
  [
    Int.negSucc 720561559886500, Int.ofNat 842282569693467, Int.ofNat 873477220139224, Int.negSucc 3459570561352011, Int.ofNat 6502678082164621, Int.negSucc 9450671115608891, Int.ofNat 11696853665506656, Int.negSucc 12722039326120322,
    Int.ofNat 12259061466929140, Int.negSucc 10407729668919347, Int.ofNat 7632185297616543, Int.negSucc 4615839192572475, Int.ofNat 2025629692126606, Int.negSucc 288031529065429, Int.negSucc 518340644337478, Int.ofNat 614816333441657,
    Int.negSucc 359895051856375, Int.ofNat 70244782544726, Int.ofNat 87878433886099, Int.negSucc 102018933428525, Int.ofNat 44490557744066, Int.ofNat 9366950666540, Int.negSucc 26414798802543, Int.ofNat 14917070135753,
    Int.ofNat 1640078120602, Int.negSucc 8324044428279, Int.ofNat 4963466892136, Int.ofNat 715484460836, Int.negSucc 3070811219139, Int.ofNat 1718804209476, Int.ofNat 355349617278, Int.negSucc 1045152873313,
    Int.ofNat 359069617313, Int.ofNat 433204857555, Int.negSucc 453929230433, Int.negSucc 19175910011, Int.ofNat 457434959458, Int.negSucc 360384258564, Int.ofNat 32305256723, Int.ofNat 252603893119,
    Int.negSucc 264430359375, Int.ofNat 54823052505, Int.ofNat 66874275230, Int.negSucc 119314360820, Int.ofNat 12127959368, Int.ofNat 56130576421, Int.negSucc 22826590897, Int.negSucc 28092892823,
    Int.ofNat 109019693344, Int.negSucc 24491175214, Int.negSucc 69938540178, Int.ofNat 114009515669, Int.negSucc 62709181389, Int.negSucc 106098658442, Int.ofNat 103746549905, Int.ofNat 9595879926,
    Int.negSucc 62270109600, Int.ofNat 46088316780, Int.ofNat 62051417159, Int.negSucc 687600579, Int.negSucc 82014919632, Int.negSucc 47218637459, Int.ofNat 81393764242, Int.ofNat 56081754260,
    Int.negSucc 44058917718, Int.negSucc 38232385559, Int.ofNat 16686655178, Int.ofNat 57847535204, Int.ofNat 55356579337, Int.ofNat 7091285612, Int.negSucc 31779500766, Int.negSucc 43101496634,
    Int.negSucc 37350570532, Int.negSucc 23366787672, Int.negSucc 12074710059, Int.negSucc 5319395844, Int.negSucc 1933979507, Int.negSucc 655716911, Int.negSucc 175935760, Int.negSucc 47607199
]
]

private def c2_LHA_5_r1_e0_p2 : List (List Int) := [
  [
    Int.negSucc 5854511201374740, Int.ofNat 11913295661004833, Int.negSucc 12457120931563668, Int.ofNat 13143933628350931, Int.negSucc 13682278032479218, Int.ofNat 13747521434396746, Int.negSucc 13069207052908697, Int.ofNat 11527569090972332,
    Int.negSucc 9222218060248537, Int.ofNat 6475478920589311, Int.negSucc 3749330351052151, Int.ofNat 1498450416999301, Int.negSucc 16767597970181, Int.negSucc 650281666231197, Int.ofNat 688593922711106, Int.negSucc 404991738323521,
    Int.ofNat 86660566209569, Int.ofNat 100100808486296, Int.negSucc 129907770582319, Int.ofNat 68830405694218, Int.ofNat 659005007371, Int.negSucc 32065955067701, Int.ofNat 25135635231117, Int.negSucc 4238750423165,
    Int.negSucc 8970582850715, Int.ofNat 8706162732307, Int.negSucc 1847585431976, Int.negSucc 3205339597765, Int.ofNat 3232531385282, Int.negSucc 638313313693, Int.negSucc 1275095034997, Int.ofNat 1144393995398,
    Int.ofNat 8729654016, Int.negSucc 685590228295, Int.ofNat 493181525577, Int.ofNat 165967660925, Int.negSucc 455620071907, Int.ofNat 333505550622, Int.ofNat 16037619631, Int.negSucc 206436128157,
    Int.ofNat 159033666780, Int.negSucc 73630973029, Int.negSucc 11489962074, Int.negSucc 24327190585, Int.negSucc 7652726646, Int.ofNat 61851671813, Int.negSucc 91030256032, Int.ofNat 91541428687,
    Int.ofNat 53905930560, Int.negSucc 94499272751, Int.ofNat 67453061439, Int.ofNat 1797405807, Int.negSucc 73111681340, Int.ofNat 377852869, Int.ofNat 18463090939, Int.ofNat 29774320011,
    Int.negSucc 35365632010, Int.ofNat 6402358400, Int.ofNat 108902839875, Int.negSucc 36060864383, Int.negSucc 117928135247, Int.ofNat 21333872559, Int.ofNat 73867238938, Int.ofNat 22491575541,
    Int.negSucc 28421035384, Int.negSucc 41163259084, Int.ofNat 23398079901, Int.ofNat 70751062671, Int.ofNat 43000701780, Int.negSucc 1952982855, Int.negSucc 35148644749, Int.negSucc 44955481401,
    Int.negSucc 34216871456, Int.negSucc 20878115267, Int.negSucc 10354730575, Int.negSucc 4229714633, Int.negSucc 1576851227, Int.negSucc 464613850, Int.negSucc 136827420, Int.negSucc 29656335
],
  [
    Int.ofNat 6992053999815389, Int.negSucc 13908950042434330, Int.ofNat 13651171123456121, Int.negSucc 13124474065869789, Int.ofNat 12220843526302312, Int.negSucc 10857741025107327, Int.ofNat 9030349197911494, Int.negSucc 6848383372423392,
    Int.ofNat 4538457599751838, Int.negSucc 2397992742870927, Int.ofNat 710701310826395, Int.ofNat 347396354620926, Int.negSucc 766870512864854, Int.ofNat 699880003416771, Int.negSucc 389220377127250, Int.ofNat 68173992551807,
    Int.ofNat 121345339142812, Int.negSucc 153910258237588, Int.ofNat 88624226173342, Int.negSucc 7300585486090, Int.negSucc 36598183642440, Int.ofNat 35319166261791, Int.negSucc 11678304792200, Int.negSucc 8132954419062,
    Int.ofNat 12460766035378, Int.negSucc 5708141472446, Int.negSucc 2084816356255, Int.ofNat 4540884344802, Int.negSucc 2337472735559, Int.negSucc 676441734428, Int.ofNat 1620341290692, Int.negSucc 621632537037,
    Int.negSucc 590766466791, Int.ofNat 834078950179, Int.negSucc 133153887734, Int.negSucc 525227615615, Int.ofNat 658477042640, Int.negSucc 218740478062, Int.negSucc 226106476757, Int.ofNat 383757514876,
    Int.negSucc 259919146611, Int.negSucc 7341604508, Int.ofNat 103306917788, Int.negSucc 132871624189, Int.ofNat 48719896748, Int.ofNat 23386760751, Int.negSucc 3264260459, Int.ofNat 11437025275,
    Int.ofNat 46132713298, Int.negSucc 7748668468, Int.negSucc 54832376870, Int.ofNat 78278962370, Int.negSucc 57545612644, Int.negSucc 92332919957, Int.ofNat 122482672685, Int.negSucc 6631254870,
    Int.negSucc 75102155216, Int.ofNat 94636483267, Int.ofNat 45033304442, Int.negSucc 63663634705, Int.negSucc 60008874845, Int.negSucc 1891803194, Int.ofNat 81138933737, Int.ofNat 33688823177,
    Int.negSucc 62745938288, Int.negSucc 25038034165, Int.ofNat 45162285581, Int.ofNat 61091428178, Int.ofNat 38569579780, Int.negSucc 10785195374, Int.negSucc 41891247713, Int.negSucc 42624247220,
    Int.negSucc 32042829488, Int.negSucc 18160393803, Int.negSucc 8453170008, Int.negSucc 3480257801, Int.negSucc 1134087581, Int.negSucc 363908986, Int.negSucc 85796094, Int.negSucc 22118665
],
  [
    Int.negSucc 4808931442398178, Int.ofNat 9450186569775932, Int.negSucc 8944746290703958, Int.ofNat 8101086045368109, Int.negSucc 6936690520514024, Int.ofNat 5508024700399804, Int.negSucc 3924510485822762, Int.ofNat 2346882583422341,
    Int.negSucc 960904346046355, Int.negSucc 68291067982684, Int.ofNat 648311255838322, Int.negSucc 792771632940731, Int.ofNat 618542976176922, Int.negSucc 301414333059846, Int.ofNat 10090850004149, Int.ofNat 152396105588867,
    Int.negSucc 170900344293484, Int.ofNat 98520256013977, Int.negSucc 10102559111463, Int.negSucc 41440665555518, Int.ofNat 44433252395531, Int.negSucc 19174967202927, Int.negSucc 6179499805921, Int.ofNat 15459535160734,
    Int.negSucc 9882090333358, Int.negSucc 108761094259, Int.ofNat 5424156653316, Int.negSucc 4376889947235, Int.ofNat 520390217234, Int.ofNat 1881975946361, Int.negSucc 1615847535431, Int.ofNat 58210133334,
    Int.ofNat 919598344824, Int.negSucc 616652063452, Int.negSucc 171539400828, Int.ofNat 672514588942, Int.negSucc 433611132272, Int.negSucc 47263580584, Int.ofNat 346708266038, Int.negSucc 298197117866,
    Int.ofNat 28329783466, Int.ofNat 85612091944, Int.negSucc 84112690764, Int.negSucc 32281737617, Int.ofNat 49058378357, Int.ofNat 46009314803, Int.negSucc 105587127458, Int.ofNat 117185730302,
    Int.ofNat 51460556252, Int.negSucc 144183915413, Int.ofNat 112205848801, Int.negSucc 4772224925, Int.negSucc 137742695777, Int.ofNat 73671184576, Int.ofNat 36459875172, Int.negSucc 33343231492,
    Int.ofNat 3756411147, Int.ofNat 33757092827, Int.ofNat 65811461812, Int.negSucc 62800488799, Int.negSucc 107053946346, Int.ofNat 64820008249, Int.ofNat 84732018144, Int.negSucc 20579807839,
    Int.negSucc 41170045309, Int.negSucc 12517075725, Int.ofNat 43847375990, Int.ofNat 70124641693, Int.ofNat 24723879177, Int.negSucc 22055271329, Int.negSucc 42438903679, Int.negSucc 42739095216,
    Int.negSucc 28392531201, Int.negSucc 15364701138, Int.negSucc 7030750929, Int.negSucc 2556697023, Int.negSucc 895548542, Int.negSucc 230842504, Int.negSucc 64446720, Int.negSucc 11812960
],
  [
    Int.ofNat 2057835101290310, Int.negSucc 3983615682244412, Int.ofNat 3598149313238420, Int.negSucc 2992353789837705, Int.ofNat 2225146788787519, Int.negSucc 1381542010134204, Int.ofNat 566989667554090, Int.ofNat 109196147297630,
    Int.negSucc 558112277432351, Int.ofNat 738110113812377, Int.negSucc 670830813497399, Int.ofNat 438005087049454, Int.negSucc 154220497139430, Int.negSucc 73463347099273, Int.ofNat 183218564185860, Int.negSucc 173865933449516,
    Int.ofNat 92844427486287, Int.negSucc 3410875709569, Int.negSucc 48597804508427, Int.ofNat 52055846899455, Int.negSucc 25124216197334, Int.negSucc 4377737327924, Int.ofNat 17946903609198, Int.negSucc 14097504645572,
    Int.ofNat 2663914280561, Int.ofNat 5430357333346, Int.negSucc 6168482869645, Int.ofNat 2111913792257, Int.ofNat 1640426815010, Int.negSucc 2412713507607, Int.ofNat 835273681483, Int.ofNat 877317376804,
    Int.negSucc 1174478843332, Int.ofNat 358782727685, Int.ofNat 612310019341, Int.negSucc 812153629675, Int.ofNat 392801685778, Int.ofNat 180210606050, Int.negSucc 428560526357, Int.ofNat 306539174161,
    Int.negSucc 103345536391, Int.negSucc 76945400703, Int.ofNat 74775763702, Int.negSucc 86385496303, Int.ofNat 82637522542, Int.negSucc 44548907257, Int.ofNat 36535135463, Int.ofNat 66096076228,
    Int.negSucc 61275961737, Int.ofNat 32522078595, Int.negSucc 19079879978, Int.negSucc 9120703355, Int.negSucc 16748546990, Int.negSucc 48828111790, Int.ofNat 92225753936, Int.negSucc 12290486329,
    Int.negSucc 62524377440, Int.ofNat 121689000019, Int.ofNat 12824752531, Int.negSucc 121078546282, Int.negSucc 13997417943, Int.ofNat 51381049027, Int.ofNat 53285340277, Int.ofNat 2247553258,
    Int.negSucc 62285019103, Int.negSucc 2270946960, Int.ofNat 69383656590, Int.ofNat 54720390466, Int.ofNat 14178103496, Int.negSucc 27834589715, Int.negSucc 47492667119, Int.negSucc 38862383142,
    Int.negSucc 25206959435, Int.negSucc 12943556195, Int.negSucc 5314524598, Int.negSucc 2037619888, Int.negSucc 577853202, Int.negSucc 174776455, Int.negSucc 34712608, Int.negSucc 8490998
],
  [
    Int.negSucc 338868217178382, Int.ofNat 617416522312759, Int.negSucc 446460013885686, Int.ofNat 194598304072977, Int.ofNat 92554399402978, Int.negSucc 359390681556743, Int.ofNat 551406904537947, Int.negSucc 627944725374383,
    Int.ofNat 575706438189019, Int.negSucc 415250090139481, Int.ofNat 198016366207592, Int.ofNat 9905595804885, Int.negSucc 150464921631793, Int.ofNat 195397869884557, Int.negSucc 154724824878725, Int.ofNat 68813829120110,
    Int.ofNat 13426299364652, Int.negSucc 57583967208155, Int.ofNat 56563848542477, Int.negSucc 27292857844181, Int.negSucc 4548455677252, Int.ofNat 20569822515643, Int.negSucc 17877835760535, Int.ofNat 5397832102933,
    Int.ofNat 5160436556603, Int.negSucc 7904929669280, Int.ofNat 4164474654307, Int.ofNat 748901504560, Int.negSucc 2889360254984, Int.ofNat 1810692393131, Int.ofNat 329106702670, Int.negSucc 1346948507346,
    Int.ofNat 820706023623, Int.ofNat 379445237144, Int.negSucc 961206074271, Int.ofNat 706715285692, Int.ofNat 43482442160, Int.negSucc 531669109871, Int.ofNat 503391295333, Int.negSucc 192982223418,
    Int.negSucc 156867200016, Int.ofNat 195481837893, Int.negSucc 107795751311, Int.negSucc 22462206158, Int.ofNat 64406199658, Int.ofNat 35033397470, Int.negSucc 70975681355, Int.ofNat 77709417202,
    Int.ofNat 52311649417, Int.negSucc 146156874548, Int.ofNat 107196213894, Int.ofNat 225507503, Int.negSucc 168166880799, Int.ofNat 127165050460, Int.ofNat 46559524218, Int.negSucc 94065118505,
    Int.ofNat 59398191235, Int.ofNat 51650513983, Int.negSucc 13994293409, Int.negSucc 64286515328, Int.negSucc 59419730645, Int.ofNat 87055624236, Int.ofNat 73320018234, Int.negSucc 59801113575,
    Int.negSucc 40901332594, Int.ofNat 27464601316, Int.ofNat 58182610204, Int.ofNat 55164179291, Int.ofNat 1789500682, Int.negSucc 39428814973, Int.negSucc 45011496769, Int.negSucc 36860079213,
    Int.negSucc 21565328500, Int.negSucc 10156895440, Int.negSucc 4279466662, Int.negSucc 1345576689, Int.negSucc 441304033, Int.negSucc 95409543, Int.negSucc 25155700, Int.negSucc 3651057
],
  [
    Int.negSucc 189802664398457, Int.ofNat 390583186951741, Int.negSucc 418371223437211, Int.ofNat 449219697772681, Int.negSucc 463887297019759, Int.ofNat 443688256948867, Int.negSucc 376652403872858, Int.ofNat 263802769939579,
    Int.negSucc 121343219517929, Int.negSucc 21644770784252, Int.ofNat 132101968443242, Int.negSucc 184592264440133, Int.ofNat 172196229085621, Int.negSucc 109933616530627, Int.ofNat 29069138328894, Int.ofNat 36678952920483,
    Int.negSucc 65617383895258, Int.ofNat 56218544973119, Int.negSucc 24457861962039, Int.negSucc 7399002865284, Int.ofNat 23323080448623, Int.negSucc 20533804438464, Int.ofNat 7210348182695, Int.ofNat 5038542357638,
    Int.negSucc 9372632675897, Int.ofNat 6030591962289, Int.negSucc 216551989443, Int.negSucc 3294253910327, Int.ofNat 2937831475172, Int.negSucc 510566171369, Int.negSucc 1346010656304, Int.ofNat 1448541833398,
    Int.negSucc 234316367437, Int.negSucc 796646528294, Int.ofNat 984206592403, Int.negSucc 356431216684, Int.negSucc 310500668203, Int.ofNat 526063867721, Int.negSucc 338234638771, Int.negSucc 4100299336,
    Int.ofNat 113227020591, Int.negSucc 83481394836, Int.negSucc 14558953033, Int.negSucc 8815431729, Int.ofNat 111845753038, Int.negSucc 115192155895, Int.ofNat 64702083210, Int.ofNat 123198648830,
    Int.negSucc 172658806655, Int.ofNat 73517595398, Int.ofNat 32418953887, Int.negSucc 126680416075, Int.ofNat 51194812075, Int.ofNat 19768435949, Int.ofNat 8271358779, Int.ofNat 2687939639,
    Int.negSucc 20457960447, Int.ofNat 100550704510, Int.negSucc 24688344814, Int.negSucc 143943930780, Int.ofNat 43075993796, Int.ofNat 94696652294, Int.ofNat 690978608, Int.negSucc 29625027295,
    Int.negSucc 35190497305, Int.ofNat 26221206171, Int.ofNat 79405016486, Int.ofNat 37174058008, Int.negSucc 13952849225, Int.negSucc 40792855021, Int.negSucc 46985171611, Int.negSucc 32156719259,
    Int.negSucc 17766026798, Int.negSucc 8273732774, Int.negSucc 2912504171, Int.negSucc 1037253551, Int.negSucc 245457028, Int.negSucc 69746486, Int.negSucc 10925854, Int.negSucc 2526768
],
  [
    Int.ofNat 110393206872277, Int.negSucc 215380040019496, Int.ofNat 198289068542354, Int.negSucc 167001772314544, Int.ofNat 119717878938106, Int.negSucc 57147899280569, Int.negSucc 14952281825020, Int.ofNat 85804822723496,
    Int.negSucc 140893598033048, Int.ofNat 166691768623663, Int.negSucc 155605098481689, Int.ofNat 110769244129381, Int.negSucc 46311359396602, Int.negSucc 16572949787141, Int.ofNat 58023154792520, Int.negSucc 67613199137034,
    Int.ofNat 48657666678756, Int.negSucc 15735569249110, Int.negSucc 13356925922209, Int.ofNat 26374989439491, Int.negSucc 21974487711874, Int.ofNat 7785969081764, Int.ofNat 5327983832912, Int.negSucc 10568580329121,
    Int.ofNat 7575009247656, Int.negSucc 1204744339888, Int.negSucc 3353756875686, Int.ofNat 3761497834738, Int.negSucc 1279080731577, Int.negSucc 1232615449902, Int.ofNat 1947231006986, Int.negSucc 827925820289,
    Int.negSucc 637977165143, Int.ofNat 1321273743322, Int.negSucc 865371242102, Int.negSucc 17420782187, Int.ofNat 632495583398, Int.negSucc 657843429439, Int.ofNat 275471701624, Int.ofNat 50663534549,
    Int.negSucc 232578930400, Int.ofNat 156190176065, Int.negSucc 77944026210, Int.ofNat 40729138615, Int.ofNat 6837254100, Int.ofNat 25467391097, Int.ofNat 32497416089, Int.negSucc 40658693535,
    Int.ofNat 52310271026, Int.negSucc 73794892227, Int.ofNat 23235560159, Int.ofNat 23298359064, Int.negSucc 127769354082, Int.ofNat 117728610698, Int.ofNat 45714954020, Int.negSucc 116100096286,
    Int.ofNat 105217092893, Int.ofNat 46691868012, Int.negSucc 107199912154, Int.negSucc 30781603001, Int.ofNat 18933415602, Int.ofNat 69798789733, Int.ofNat 36795751364, Int.negSucc 74906281209,
    Int.negSucc 22891702529, Int.ofNat 66721620746, Int.ofNat 59786321853, Int.ofNat 26063614338, Int.negSucc 21734531561, Int.negSucc 49889825667, Int.negSucc 42107549903, Int.negSucc 28237596857,
    Int.negSucc 14662008437, Int.negSucc 5851254851, Int.negSucc 2267735749, Int.negSucc 591274665, Int.negSucc 181090586, Int.negSucc 30744654, Int.negSucc 7631622, Int.negSucc 778575
],
  [
    Int.ofNat 32932332412915, Int.negSucc 69377083172575, Int.ofNat 79594880951097, Int.negSucc 94999836689348, Int.ofNat 112951789271397, Int.negSucc 129097692250082, Int.ofNat 138073926808072, Int.negSucc 134299147542025,
    Int.ofNat 114187934357538, Int.negSucc 77971157446878, Int.ofNat 31206639483913, Int.ofNat 15966015581242, Int.negSucc 51598791640395, Int.ofNat 66433511696094, Int.negSucc 58084151772732, Int.ofNat 32496869770988,
    Int.negSucc 1850168179677, Int.negSucc 21108981877563, Int.ofNat 28584684339856, Int.negSucc 21202906619960, Int.ofNat 6236937498679, Int.ofNat 6807296624536, Int.negSucc 11936730525675, Int.ofNat 8831996849140,
    Int.negSucc 1986821206726, Int.negSucc 3399193651415, Int.ofNat 4521935408400, Int.negSucc 2202953180992, Int.negSucc 786407004218, Int.ofNat 2137166752955, Int.negSucc 1347800908071, Int.negSucc 271316407904,
    Int.ofNat 1365861281616, Int.negSucc 1158463051842, Int.ofNat 241734470395, Int.ofNat 612184616178, Int.negSucc 818397676071, Int.ofNat 415313087501, Int.ofNat 39484345216, Int.negSucc 315846861132,
    Int.ofNat 209926022097, Int.negSucc 19777944620, Int.negSucc 72084120973, Int.ofNat 32134236718, Int.ofNat 113083910499, Int.negSucc 113463697762, Int.ofNat 31814119416, Int.ofNat 150257777998,
    Int.negSucc 209235629069, Int.ofNat 71213508198, Int.ofNat 80963298627, Int.negSucc 210490441436, Int.ofNat 108890993589, Int.ofNat 88292989305, Int.negSucc 96803889297, Int.ofNat 39158604867,
    Int.ofNat 35535110685, Int.ofNat 18312880246, Int.negSucc 46513459503, Int.negSucc 105307261570, Int.ofNat 82825525787, Int.ofNat 104791739564, Int.negSucc 56569435546, Int.negSucc 47701462167,
    Int.ofNat 15149347853, Int.ofNat 51479645765, Int.ofNat 66951651644, Int.ofNat 10421832770, Int.negSucc 39050396110, Int.negSucc 46697436640, Int.negSucc 40307347365, Int.negSucc 23657647389,
    Int.negSucc 10883991363, Int.negSucc 4604870290, Int.negSucc 1333571183, Int.negSucc 440438487, Int.negSucc 81429270, Int.negSucc 21681770, Int.negSucc 2377956, Int.negSucc 518409
]
]

private def c2_LHA_5_r1_e0_p3 : List (List Int) := [
  [
    Int.negSucc 51179757091511, Int.ofNat 101661167865002, Int.negSucc 99178267145228, Int.ofNat 94074701480144, Int.negSucc 84975507289089, Int.ofNat 70609634889296, Int.negSucc 50149906659490, Int.ofNat 24187960322042,
    Int.ofNat 4887451364863, Int.negSucc 32592132090207, Int.ofNat 53302144307136, Int.negSucc 61803747364411, Int.ofNat 55569814205202, Int.negSucc 36372681491131, Int.ofNat 10438970426268, Int.ofNat 13431574402081,
    Int.negSucc 27428937281751, Int.ofNat 27952546769131, Int.negSucc 17395720077264, Int.ofNat 2425486785155, Int.ofNat 9205427755851, Int.negSucc 13022566749998, Int.ofNat 9163574712278, Int.negSucc 1927888848257,
    Int.negSucc 3848636231491, Int.ofNat 5293284080729, Int.negSucc 2976826698250, Int.negSucc 434692482617, Int.ofNat 2419675584859, Int.negSucc 2008655518456, Int.ofNat 305517470794, Int.ofNat 1241562128685,
    Int.negSucc 1493102583531, Int.ofNat 720838173372, Int.ofNat 300129085693, Int.negSucc 814264277327, Int.ofNat 635565027917, Int.negSucc 193263811552, Int.negSucc 172489190875, Int.ofNat 193731557182,
    Int.negSucc 96235095203, Int.ofNat 6610861321, Int.negSucc 48485273372, Int.ofNat 144533880443, Int.negSucc 81101974393, Int.negSucc 7630213351, Int.ofNat 172791198165, Int.negSucc 181954503766,
    Int.ofNat 34867871612, Int.ofNat 58186854900, Int.negSucc 119747514862, Int.ofNat 58072335015, Int.negSucc 9430196710, Int.ofNat 24798270189, Int.ofNat 38019311853, Int.negSucc 72103835770,
    Int.ofNat 101337126392, Int.ofNat 16124029284, Int.negSucc 164578699102, Int.ofNat 28089109652, Int.ofNat 98426621522, Int.ofNat 11009111955, Int.negSucc 13986468857, Int.negSucc 49404223008,
    Int.ofNat 10433023115, Int.ofNat 87301547352, Int.ofNat 44372934475, Int.negSucc 10706355467, Int.negSucc 40252936235, Int.negSucc 50622928329, Int.negSucc 34390349191, Int.negSucc 18673050208,
    Int.negSucc 8663768420, Int.negSucc 2814777462, Int.negSucc 1003345127, Int.negSucc 203143672, Int.negSucc 57996087, Int.negSucc 6863009, Int.negSucc 1599926, Int.negSucc 85928
],
  [
    Int.ofNat 3168979988899, Int.negSucc 4822360356340, Int.ofNat 381098143463, Int.ofNat 6897349332651, Int.negSucc 16549696278251, Int.ofNat 27810181889421, Int.negSucc 39224095124807, Int.ofNat 48809445816155,
    Int.negSucc 54128931066997, Int.ofNat 52954836193335, Int.negSucc 44067860828557, Int.ofNat 28081940049291, Int.negSucc 7974835128974, Int.negSucc 11532065629511, Int.ofNat 25107195091949, Int.negSucc 29184574011678,
    Int.ofNat 23217409087588, Int.negSucc 10656086981576, Int.negSucc 2945568390206, Int.ofNat 11871767893428, Int.negSucc 13441821319042, Int.ofNat 8526926617006, Int.negSucc 1140032655732, Int.negSucc 4435097613348,
    Int.ofNat 5746954781273, Int.negSucc 3297706717481, Int.negSucc 350461066512, Int.ofNat 2664682469701, Int.negSucc 2480393225981, Int.ofNat 664771692666, Int.ofNat 1236206349440, Int.negSucc 1865479620911,
    Int.ofNat 1204257792208, Int.ofNat 51063484282, Int.negSucc 906804462430, Int.ofNat 982256435128, Int.negSucc 510527175771, Int.negSucc 85157097992, Int.ofNat 318744325833, Int.negSucc 313887466248,
    Int.ofNat 119469656068, Int.ofNat 7594599348, Int.ofNat 7746256367, Int.ofNat 4103429004, Int.ofNat 41767300277, Int.ofNat 20953771356, Int.negSucc 77093462521, Int.ofNat 105358319496,
    Int.negSucc 102948229006, Int.negSucc 9360244083, Int.ofNat 99939375867, Int.negSucc 179140059681, Int.ofNat 100963064211, Int.ofNat 118222391901, Int.negSucc 153988045401, Int.ofNat 76878769133,
    Int.ofNat 70613125127, Int.negSucc 99416898246, Int.negSucc 30867708948, Int.negSucc 4506945545, Int.ofNat 73251954576, Int.ofNat 67236886049, Int.negSucc 84257921972, Int.negSucc 38468591255,
    Int.ofNat 69318819607, Int.ofNat 61486618658, Int.ofNat 31554895743, Int.negSucc 19191657400, Int.negSucc 53686965680, Int.negSucc 44240975304, Int.negSucc 29372800697, Int.negSucc 15046442612,
    Int.negSucc 5554204785, Int.negSucc 2139706223, Int.negSucc 477578772, Int.negSucc 146158174, Int.negSucc 18738712, Int.negSucc 4666884, Int.negSucc 268357, Int.negSucc 55021
],
  [
    Int.ofNat 22185598396157, Int.negSucc 44603280774669, Int.ofNat 45147378193435, Int.negSucc 45668210632985, Int.ofNat 45535256982182, Int.negSucc 44007350356140, Int.ofNat 40195173114761, Int.negSucc 33444418741398,
    Int.ofNat 23434069830019, Int.negSucc 10726374189115, Int.negSucc 3279600485575, Int.ofNat 16132607789779, Int.negSucc 25141611686507, Int.ofNat 27910078821284, Int.negSucc 23714328752159, Int.ofNat 13773263958227,
    Int.negSucc 1513825347465, Int.negSucc 8939960992707, Int.ofNat 14056857492725, Int.negSucc 12811091727605, Int.ofNat 6770631348797, Int.ofNat 442750173907, Int.negSucc 5352897623536, Int.ofNat 6112284816642,
    Int.negSucc 3429948025355, Int.negSucc 347450564320, Int.ofNat 2790902773190, Int.negSucc 2756353453114, Int.ofNat 963703591366, Int.ofNat 1119117208640, Int.negSucc 1979540729010, Int.ofNat 1474469737256,
    Int.negSucc 148578164035, Int.negSucc 902121399979, Int.ofNat 1122305087811, Int.negSucc 669529349868, Int.negSucc 46464948723, Int.ofNat 387633725549, Int.negSucc 374014858168, Int.ofNat 103892746570,
    Int.ofNat 95590213342, Int.negSucc 64824182406, Int.negSucc 54947579026, Int.ofNat 175689409511, Int.negSucc 79368665448, Int.negSucc 80955168335, Int.ofNat 242243553409, Int.negSucc 218852075888,
    Int.negSucc 18491016027, Int.ofNat 173840685505, Int.negSucc 227061775360, Int.ofNat 76994780994, Int.ofNat 132461583632, Int.negSucc 109610191896, Int.ofNat 34024160012, Int.ofNat 22829457565,
    Int.ofNat 20643996671, Int.negSucc 19735063667, Int.negSucc 132933835542, Int.ofNat 75699533051, Int.ofNat 132541853974, Int.negSucc 60956655333, Int.negSucc 53037484271, Int.ofNat 13658836183,
    Int.ofNat 45998991612, Int.ofNat 74198512011, Int.ofNat 13833070037, Int.negSucc 43222468630, Int.negSucc 48695240802, Int.negSucc 41963334714, Int.negSucc 23983395191, Int.negSucc 10227989472,
    Int.negSucc 4266951953, Int.negSucc 1058270130, Int.negSucc 347177721, Int.negSucc 48452393, Int.negSucc 12881004, Int.negSucc 795546, Int.negSucc 173868, Int.ofNat 0
],
  [
    Int.negSucc 10004126120624, Int.ofNat 19434302089525, Int.negSucc 17684584014563, Int.ofNat 14684815170780, Int.negSucc 10372658340207, Int.ofNat 4753599787322, Int.ofNat 1961073074213, Int.negSucc 9310439591918,
    Int.ofNat 16434021963344, Int.negSucc 22222412018699, Int.ofNat 25338184561466, Int.negSucc 24767295617189, Int.ofNat 20007889226014, Int.negSucc 11775951747343, Int.ofNat 1735194093622, Int.ofNat 7410984953646,
    Int.negSucc 13233539406245, Int.ofNat 14030360616620, Int.negSucc 10167702229203, Int.ofNat 3495810817868, Int.ofNat 2871852123346, Int.negSucc 6466597656116, Int.ofNat 6194114853961, Int.negSucc 3031473989593,
    Int.negSucc 801544832578, Int.ofNat 3208027576125, Int.negSucc 3115999672764, Int.ofNat 1265871227733, Int.ofNat 998430525317, Int.negSucc 2127456442708, Int.ofNat 1816880774135, Int.negSucc 528412265585,
    Int.negSucc 708108070434, Int.ofNat 1178518623950, Int.negSucc 886962341804, Int.ofNat 207631904622, Int.ofNat 252766085353, Int.negSucc 367171703108, Int.ofNat 174203275480, Int.negSucc 21568018289,
    Int.ofNat 6649659820, Int.negSucc 85504063918, Int.ofNat 166829488058, Int.negSucc 23397780983, Int.negSucc 108261358336, Int.ofNat 223853650828, Int.negSucc 183448151429, Int.negSucc 20730231157,
    Int.ofNat 113941055127, Int.negSucc 140567298872, Int.ofNat 73462536442, Int.negSucc 7244874032, Int.negSucc 575551324, Int.ofNat 87033928166, Int.negSucc 102148012280, Int.ofNat 73384815479,
    Int.ofNat 55228788948, Int.negSucc 179033971742, Int.ofNat 21186961564, Int.ofNat 111725267353, Int.ofNat 6338969989, Int.negSucc 4910119937, Int.negSucc 53631312757, Int.negSucc 582021132,
    Int.ofNat 96776230568, Int.ofNat 47284822380, Int.negSucc 15278650465, Int.negSucc 42407918369, Int.negSucc 53585646612, Int.negSucc 34773615425, Int.negSucc 17529424610, Int.negSucc 7942344626,
    Int.negSucc 2210131036, Int.negSucc 777406313, Int.negSucc 118743042, Int.negSucc 33673815, Int.negSucc 2241613, Int.negSucc 521603, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7649954590143, Int.ofNat 15607302154651, Int.negSucc 16591379739924, Int.ofNat 18021286395766, Int.negSucc 19779911909793, Int.ofNat 21417708329616, Int.negSucc 22609963792625, Int.ofNat 22706179063406,
    Int.negSucc 21326897468170, Int.ofNat 17948073451534, Int.negSucc 12663865004134, Int.ofNat 5727429872991, Int.ofNat 1725197637112, Int.negSucc 8457834318442, Int.ofNat 12787233392689, Int.negSucc 13763091865696,
    Int.ofNat 11031616570736, Int.negSucc 5678731416671, Int.negSucc 484656598138, Int.ofNat 5193911046544, Int.negSucc 6923111580279, Int.ofNat 5433185501738, Int.negSucc 1872416554547, Int.negSucc 1717631470963,
    Int.ofNat 3669079059998, Int.negSucc 3224523480387, Int.ofNat 1148635611181, Int.ofNat 1217423196285, Int.negSucc 2448206168092, Int.ofNat 2164293583929, Int.negSucc 771646814545, Int.negSucc 666649989797,
    Int.ofNat 1400640400988, Int.negSucc 1218541336684, Int.ofNat 473932764584, Int.ofNat 182042181981, Int.negSucc 522686657932, Int.ofNat 388877887082, Int.negSucc 161490157803, Int.negSucc 7692712943,
    Int.ofNat 58206897039, Int.ofNat 45874246260, Int.negSucc 29463769760, Int.ofNat 9863390205, Int.ofNat 82181030542, Int.negSucc 151964486367, Int.ofNat 124777125265, Int.negSucc 54284088050,
    Int.negSucc 100757776435, Int.ofNat 175503505468, Int.negSucc 174347330280, Int.ofNat 40688174116, Int.ofNat 195051778771, Int.negSucc 178515397921, Int.ofNat 36421461731, Int.ofNat 100360617600,
    Int.negSucc 109183079168, Int.negSucc 24198989681, Int.negSucc 3486374803, Int.ofNat 64910514624, Int.ofNat 88084912665, Int.negSucc 92394098085, Int.negSucc 51622576479, Int.ofNat 81920251936,
    Int.ofNat 63131635559, Int.ofNat 27759005084, Int.negSucc 21862493708, Int.negSucc 59346560842, Int.negSucc 45190106483, Int.negSucc 27845616965, Int.negSucc 13760211086, Int.negSucc 4348266318,
    Int.negSucc 1640730476, Int.negSucc 276005387, Int.negSucc 83446513, Int.negSucc 6010645, Int.negSucc 1487535, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 8967577221791, Int.negSucc 17813553175509, Int.ofNat 17313615471261, Int.negSucc 16457136988937, Int.ofNat 15013669579704, Int.negSucc 12950356463872, Int.ofNat 10049647884876, Int.negSucc 6388809607210,
    Int.ofNat 1982946031458, Int.ofNat 2740492452673, Int.negSucc 7334114653822, Int.ofNat 10973803924545, Int.negSucc 12992063508903, Int.ofNat 12723420120806, Int.negSucc 10122947668699, Int.ofNat 5607343522024,
    Int.negSucc 369592558257, Int.negSucc 4187348682610, Int.ofNat 6674275009755, Int.negSucc 6492706762375, Int.ofNat 3961411996273, Int.negSucc 368985996223, Int.negSucc 2652751527697, Int.ofNat 3877408427221,
    Int.negSucc 2961939733125, Int.ofNat 754353057771, Int.ofNat 1538590126374, Int.negSucc 2609136030882, Int.ofNat 2240080349426, Int.negSucc 762290482750, Int.negSucc 741753641425, Int.ofNat 1527114535392,
    Int.negSucc 1370596820825, Int.ofNat 539643636070, Int.ofNat 213582550209, Int.negSucc 623054602851, Int.ofNat 480469506975, Int.negSucc 140522203910, Int.negSucc 104501730028, Int.ofNat 141679507463,
    Int.ofNat 41310591888, Int.negSucc 156635999977, Int.ofNat 154927786667, Int.ofNat 51389568613, Int.negSucc 230367217814, Int.ofNat 278872527227, Int.negSucc 142643666338, Int.negSucc 159944873865,
    Int.ofNat 270126074940, Int.negSucc 207261517759, Int.ofNat 11882860095, Int.ofNat 201367299131, Int.negSucc 138274491307, Int.ofNat 19313413833, Int.ofNat 38649640079, Int.negSucc 6523341902,
    Int.ofNat 3357345521, Int.negSucc 136322380559, Int.ofNat 66634601537, Int.ofNat 160980718926, Int.negSucc 75776652670, Int.negSucc 65452095818, Int.ofNat 28302920088, Int.ofNat 46052884948,
    Int.ofNat 74547676818, Int.ofNat 10981919220, Int.negSucc 53190248406, Int.negSucc 51246254072, Int.negSucc 40737556682, Int.negSucc 22095264500, Int.negSucc 8052091435, Int.negSucc 3261975236,
    Int.negSucc 608797470, Int.negSucc 196146087, Int.negSucc 15354081, Int.negSucc 4037595, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 197307334431, Int.negSucc 660716860233, Int.ofNat 1345450827876, Int.negSucc 2533009888888, Int.ofNat 4060462161768, Int.negSucc 5944745755457, Int.ofNat 7907313982078, Int.negSucc 9838060184477,
    Int.ofNat 11300454748211, Int.negSucc 12082602578670, Int.ofNat 11712630964705, Int.negSucc 10125830972265, Int.ofNat 7182346431957, Int.negSucc 3361172293771, Int.negSucc 834928540655, Int.ofNat 4387149507294,
    Int.negSucc 6555019903212, Int.ofNat 6678780910840, Int.negSucc 4859933608549, Int.ofNat 1749577315090, Int.ofNat 1495930210532, Int.negSucc 3619480445030, Int.ofNat 3988985028948, Int.negSucc 2524568869085,
    Int.ofNat 230401238130, Int.ofNat 1907707944643, Int.negSucc 2774112356781, Int.ofNat 2275022256795, Int.negSucc 798039316832, Int.negSucc 724593658089, Int.ofNat 1528543402803, Int.negSucc 1438742615375,
    Int.ofNat 671716859328, Int.ofNat 102281376896, Int.negSucc 540294249891, Int.ofNat 472668240743, Int.negSucc 193152968278, Int.negSucc 48496790673, Int.ofNat 58231825086, Int.ofNat 93321046900,
    Int.negSucc 164032968144, Int.ofNat 142406373532, Int.ofNat 107877787446, Int.negSucc 263631878608, Int.ofNat 260085437542, Int.negSucc 122943338282, Int.negSucc 144878474569, Int.ofNat 218837999178,
    Int.negSucc 157260177329, Int.ofNat 43540287637, Int.ofNat 59609357271, Int.negSucc 60687618610, Int.ofNat 113902391755, Int.negSucc 91460819786, Int.ofNat 20708063945, Int.ofNat 89539839691,
    Int.negSucc 186902359961, Int.ofNat 16460098054, Int.ofNat 146325461099, Int.negSucc 14851934654, Int.negSucc 13802947766, Int.negSucc 42503188173, Int.negSucc 3691698459, Int.ofNat 106487035172,
    Int.ofNat 46071398107, Int.negSucc 30199310939, Int.negSucc 47870524233, Int.negSucc 54333072798, Int.negSucc 32669738003, Int.negSucc 14014241324, Int.negSucc 6102870755, Int.negSucc 1274765349,
    Int.negSucc 437537381, Int.negSucc 37403029, Int.negSucc 10442058, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5270119300431, Int.ofNat 10527295543741, Int.negSucc 10653930428694, Int.ofNat 10686114758074, Int.negSucc 10720193782311, Int.ofNat 10464057416081, Int.negSucc 9962535775342, Int.ofNat 8915388477024,
    Int.negSucc 7389450752827, Int.ofNat 5204475541036, Int.negSucc 2591346521564, Int.negSucc 342152362691, Int.ofNat 3108593740303, Int.negSucc 5311725028887, Int.ofNat 6424059340869, Int.negSucc 6158157127426,
    Int.ofNat 4516368401948, Int.negSucc 1852157066654, Int.negSucc 1025744518813, Int.ofNat 3323817180343, Int.negSucc 4206460250112, Int.ofNat 3545019031481, Int.negSucc 1566821169795, Int.negSucc 757974490626,
    Int.ofNat 2558197708785, Int.negSucc 3062881782310, Int.ofNat 2277070755661, Int.negSucc 670439147546, Int.negSucc 884244288038, Int.ofNat 1734621330472, Int.negSucc 1643119764370, Int.ofNat 874393229649,
    Int.negSucc 12843323558, Int.negSucc 575582774385, Int.ofNat 607999037903, Int.negSucc 392703103914, Int.ofNat 77457795000, Int.ofNat 64791229472, Int.negSucc 592110727, Int.negSucc 31320497932,
    Int.ofNat 92770730005, Int.ofNat 30015162436, Int.negSucc 143424958534, Int.ofNat 183726163647, Int.negSucc 164388270468, Int.ofNat 25459782827, Int.ofNat 90236590684, Int.negSucc 195328238320,
    Int.ofNat 185813994859, Int.negSucc 85662676317, Int.negSucc 57862991870, Int.ofNat 253305410087, Int.negSucc 173499681691, Int.negSucc 28781701722, Int.ofNat 144873987553, Int.negSucc 130686334697,
    Int.negSucc 24277749991, Int.ofNat 35331261903, Int.ofNat 43612658249, Int.ofNat 89022900531, Int.negSucc 93843920104, Int.negSucc 62430271865, Int.ofNat 105224241830, Int.ofNat 66525929999,
    Int.ofNat 10056917865, Int.negSucc 30888403199, Int.negSucc 64917603787, Int.negSucc 44022432542, Int.negSucc 22873932753, Int.negSucc 10727134175, Int.negSucc 2534348129, Int.negSucc 926496408,
    Int.negSucc 86970453, Int.negSucc 25757076, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_5_r1_e0_p4 : List (List Int) := [
  [
    Int.ofNat 2580459371174, Int.negSucc 5065455458739, Int.ofNat 4705855241640, Int.negSucc 4137961180201, Int.ofNat 3282781755219, Int.negSucc 2198407833007, Int.ofNat 842243560394, Int.ofNat 677713579620,
    Int.negSucc 2307266390404, Int.ofNat 3841463852827, Int.negSucc 5104708800905, Int.ofNat 5828292308616, Int.negSucc 5822579454078, Int.ofNat 4950428626101, Int.negSucc 3266542330391, Int.ofNat 1024066186104,
    Int.ofNat 1324601177049, Int.negSucc 3197005465067, Int.ofNat 4100323232645, Int.negSucc 3722886240691, Int.ofNat 2232591666564, Int.negSucc 68388315393, Int.negSucc 1912552465548, Int.ofNat 3110886839235,
    Int.negSucc 3007278109435, Int.ofNat 1879864514629, Int.negSucc 158351472035, Int.negSucc 1287969561352, Int.ofNat 1968180812236, Int.negSucc 1732302587626, Int.ofNat 821988892828, Int.ofNat 95297282146,
    Int.negSucc 739459648976, Int.ofNat 754436072183, Int.negSucc 446670487390, Int.ofNat 44881810202, Int.ofNat 196692986954, Int.negSucc 124281520698, Int.negSucc 18384583353, Int.ofNat 177652639468,
    Int.negSucc 130837716157, Int.negSucc 36265523542, Int.ofNat 242983930902, Int.negSucc 308917406876, Int.ofNat 171730205722, Int.ofNat 50559230687, Int.negSucc 315879555298, Int.ofNat 311655566901,
    Int.negSucc 105746756634, Int.negSucc 108843187925, Int.ofNat 285842598913, Int.negSucc 154309574159, Int.negSucc 41626464245, Int.ofNat 97866784625, Int.negSucc 48700156313, Int.ofNat 5819961672,
    Int.negSucc 102244932595, Int.ofNat 52457330582, Int.ofNat 183314361070, Int.negSucc 96154020742, Int.negSucc 89875478145, Int.ofNat 63711174951, Int.ofNat 55633994905, Int.ofNat 60581854147,
    Int.negSucc 81010121, Int.negSucc 67152072224, Int.negSucc 53115411775, Int.negSucc 34896890242, Int.negSucc 17670190454, Int.negSucc 4783736022, Int.negSucc 1862539606, Int.negSucc 193191312,
    Int.negSucc 60653761, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1696293880668, Int.negSucc 3495816216077, Int.ofNat 3671608968407, Int.negSucc 4025375837426, Int.ofNat 4393371673642, Int.negSucc 4843884550398, Int.ofNat 5177857720513, Int.negSucc 5420567815777,
    Int.ofNat 5352816752810, Int.negSucc 4983198958086, Int.ofNat 4142643436967, Int.negSucc 2904595979816, Int.ofNat 1275462833932, Int.ofNat 516150443444, Int.negSucc 2213107117684, Int.ofNat 3490060032292,
    Int.negSucc 3995462844910, Int.ofNat 3631596380532, Int.negSucc 2323492370319, Int.ofNat 530143177198, Int.ofNat 1418602647303, Int.negSucc 2748958048165, Int.ofNat 3235910617404, Int.negSucc 2583664107244,
    Int.ofNat 1222087245413, Int.ofNat 388192465324, Int.negSucc 1598891877719, Int.ofNat 1979075413932, Int.negSucc 1597292114483, Int.ofNat 652999307236, Int.ofNat 213566501533, Int.negSucc 744146947074,
    Int.ofNat 718717558187, Int.negSucc 370546161302, Int.negSucc 12945328456, Int.ofNat 186933537092, Int.negSucc 86209269069, Int.negSucc 114533688936, Int.ofNat 262352599379, Int.negSucc 138987171540,
    Int.negSucc 70905261189, Int.ofNat 336741783824, Int.negSucc 382964009458, Int.ofNat 159703034033, Int.ofNat 85665543510, Int.negSucc 335873370122, Int.ofNat 304553724903, Int.negSucc 79598902190,
    Int.negSucc 86251343526, Int.ofNat 181254250901, Int.negSucc 110723196583, Int.ofNat 67014036638, Int.negSucc 20678393275, Int.negSucc 42302169546, Int.ofNat 101417686576, Int.negSucc 171357906563,
    Int.ofNat 7485556071, Int.ofNat 200389624783, Int.negSucc 50159438873, Int.negSucc 52369285325, Int.negSucc 5572118292, Int.ofNat 7975979250, Int.ofNat 106631104422, Int.ofNat 37929287456,
    Int.negSucc 55316448377, Int.negSucc 55464425055, Int.negSucc 49515138592, Int.negSucc 27174996671, Int.negSucc 8570641475, Int.negSucc 3554160974, Int.negSucc 410292013, Int.negSucc 136470963,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2190507257632, Int.ofNat 4337408819546, Int.negSucc 4246036401040, Int.ofNat 4048414048274, Int.negSucc 3756569320246, Int.ofNat 3312702444276, Int.negSucc 2706061140692, Int.ofNat 1915641104325,
    Int.negSucc 931183942178, Int.negSucc 178262477400, Int.ofNat 1387719579625, Int.negSucc 2494548688040, Int.ofNat 3434851805033, Int.negSucc 3906233578587, Int.ofNat 3898887726800, Int.negSucc 3175794039948,
    Int.ofNat 1958870839773, Int.negSucc 275207155812, Int.negSucc 1365912969053, Int.ofNat 2719816817753, Int.negSucc 3302471529759, Int.ofNat 3048874616059, Int.negSucc 1979942262531, Int.ofNat 484120385932,
    Int.ofNat 948891995793, Int.negSucc 1875072310088, Int.ofNat 2020963618931, Int.negSucc 1493895502000, Int.ofNat 579053230033, Int.ofNat 247155416399, Int.negSucc 729609929195, Int.ofNat 706425559847,
    Int.negSucc 435528992993, Int.ofNat 70609333743, Int.ofNat 84807044382, Int.negSucc 36089295835, Int.negSucc 70027419611, Int.ofNat 195143366567, Int.negSucc 56894015654, Int.negSucc 94599004264,
    Int.ofNat 271421310763, Int.negSucc 319126934742, Int.ofNat 137962841917, Int.ofNat 34281055770, Int.negSucc 208001380456, Int.ofNat 241365618653, Int.negSucc 164820204032, Int.ofNat 51814410173,
    Int.ofNat 79517452699, Int.negSucc 145000380083, Int.ofNat 232830298462, Int.negSucc 107038154542, Int.negSucc 115587827431, Int.ofNat 185575596994, Int.negSucc 139342865895, Int.negSucc 41755384678,
    Int.ofNat 117512734591, Int.ofNat 8318411132, Int.ofNat 49487236905, Int.negSucc 72607870748, Int.negSucc 61354612255, Int.ofNat 129791862145, Int.ofNat 69088479637, Int.negSucc 25637089834,
    Int.negSucc 46194174236, Int.negSucc 64834849115, Int.negSucc 38794373840, Int.negSucc 14566493830, Int.negSucc 6435008283, Int.negSucc 833679398, Int.negSucc 293619344, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 341257179028, Int.ofNat 754232129711, Int.negSucc 906861827752, Int.ofNat 1197500399210, Int.negSucc 1552823489660, Int.ofNat 2019273129168, Int.negSucc 2499006143457, Int.ofNat 3015703371155,
    Int.negSucc 3434618434704, Int.ofNat 3751647056164, Int.negSucc 3805257150338, Int.ofNat 3590958525213, Int.negSucc 2977392227249, Int.ofNat 2034891018143, Int.negSucc 754930696625, Int.negSucc 639144696134,
    Int.ofNat 1998373997896, Int.negSucc 2988106524137, Int.ofNat 3452706974051, Int.negSucc 3177428779181, Int.ofNat 2282955030080, Int.negSucc 892774341704, Int.negSucc 536562855839, Int.ofNat 1698182830304,
    Int.negSucc 2212096778087, Int.ofNat 2033176284826, Int.negSucc 1307074559511, Int.ofNat 317754273546, Int.ofNat 452633565211, Int.negSucc 907690933355, Int.ofNat 810691152981, Int.negSucc 501802109290,
    Int.ofNat 92963690675, Int.ofNat 155660847910, Int.negSucc 129572909836, Int.ofNat 46086004863, Int.ofNat 137349802808, Int.negSucc 120076172719, Int.ofNat 13401652142, Int.ofNat 154464084664,
    Int.negSucc 289043062987, Int.ofNat 262117186384, Int.negSucc 118322928219, Int.negSucc 116346639961, Int.ofNat 269704283505, Int.negSucc 337440580767, Int.ofNat 187548518790, Int.ofNat 96115782108,
    Int.negSucc 241124235361, Int.ofNat 310939000281, Int.negSucc 104251075382, Int.negSucc 162869161416, Int.ofNat 182963021946, Int.negSucc 71979883632, Int.negSucc 31761232417, Int.negSucc 14980417651,
    Int.ofNat 31451172036, Int.ofNat 170396399368, Int.negSucc 104620331765, Int.negSucc 117486121116, Int.ofNat 116157667779, Int.ofNat 75600396042, Int.ofNat 20894241357, Int.negSucc 22156761818,
    Int.negSucc 77336415125, Int.negSucc 50941110827, Int.negSucc 23462628901, Int.negSucc 11045666184, Int.negSucc 1621775889, Int.negSucc 604510415, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1765302907749, Int.negSucc 3534870665877, Int.ofNat 3542849520088, Int.negSucc 3541864242518, Int.ofNat 3515959679698, Int.negSucc 3429616357577, Int.ofNat 3265546805477, Int.negSucc 2965072216025,
    Int.ofNat 2530645553253, Int.negSucc 1893017107572, Int.ofNat 1113396960397, Int.negSucc 139330404918, Int.negSucc 862629104003, Int.ofNat 1907472040617, Int.negSucc 2713630189893, Int.ofNat 3293304803870,
    Int.negSucc 3337669667507, Int.ofNat 2970267598876, Int.negSucc 2029879538643, Int.ofNat 847520222224, Int.ofNat 488499442126, Int.negSucc 1562508046335, Int.ofNat 2185147965173, Int.negSucc 2218060928841,
    Int.ofNat 1641676244048, Int.negSucc 801689592298, Int.negSucc 162252073859, Int.ofNat 751368218250, Int.negSucc 994491990421, Int.ofNat 763162515791, Int.negSucc 334470833972, Int.negSucc 56355334334,
    Int.ofNat 274185218200, Int.negSucc 178028838652, Int.negSucc 18146230879, Int.ofNat 233320531920, Int.negSucc 247785395201, Int.ofNat 91801226206, Int.ofNat 200529327065, Int.negSucc 389424721312,
    Int.ofNat 401211361464, Int.negSucc 202019523163, Int.negSucc 173398097930, Int.ofNat 369683294506, Int.negSucc 417621740766, Int.ofNat 208874413570, Int.ofNat 155507593030, Int.negSucc 280689135345,
    Int.ofNat 260197589862, Int.negSucc 70873748454, Int.negSucc 89728630305, Int.ofNat 100137383696, Int.negSucc 70608708018, Int.ofNat 54612001148, Int.negSucc 107088791713, Int.negSucc 2644121292,
    Int.ofNat 242225702099, Int.negSucc 87011443461, Int.negSucc 120781836401, Int.ofNat 65224676251, Int.ofNat 44087365058, Int.ofNat 76513981111, Int.ofNat 15334808858, Int.negSucc 82068996292,
    Int.negSucc 60576748434, Int.negSucc 35763552312, Int.negSucc 17951554266, Int.negSucc 3022245634, Int.negSucc 1191749105, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 723213584038, Int.ofNat 1451714715368, Int.negSucc 1289568335287, Int.ofNat 1135238490234, Int.negSucc 801991349242, Int.ofNat 474494615961, Int.ofNat 40512821199, Int.negSucc 532463913445,
    Int.ofNat 1189567607746, Int.negSucc 1760255454469, Int.ofNat 2411365263476, Int.negSucc 2852037666796, Int.ofNat 3222204952156, Int.negSucc 3234456765428, Int.ofNat 3026058502563, Int.negSucc 2406716943815,
    Int.ofNat 1556347084121, Int.negSucc 478548575458, Int.negSucc 604360323447, Int.ofNat 1505839194950, Int.negSucc 2082655694932, Int.ofNat 2143007712664, Int.negSucc 1799967301928, Int.ofNat 1049207317337,
    Int.negSucc 246734488598, Int.negSucc 479190126203, Int.ofNat 843017695080, Int.negSucc 852057619749, Int.ofNat 553723499035, Int.negSucc 161810419893, Int.negSucc 135179290123, Int.ofNat 200254275600,
    Int.negSucc 58881117860, Int.negSucc 152746677674, Int.ofNat 311450425647, Int.negSucc 206788875750, Int.ofNat 12726435364, Int.ofNat 317682389298, Int.negSucc 466942514448, Int.ofNat 376010698079,
    Int.negSucc 153978168938, Int.negSucc 231967430450, Int.ofNat 390305491580, Int.negSucc 355082590006, Int.ofNat 173253676042, Int.ofNat 104217054319, Int.negSucc 206103951578, Int.ofNat 200931162555,
    Int.negSucc 107905232257, Int.ofNat 67555578715, Int.ofNat 22666541220, Int.negSucc 164697318601, Int.ofNat 165018446579, Int.negSucc 104231150900, Int.negSucc 67357800801, Int.ofNat 219978464825,
    Int.negSucc 36454280142, Int.negSucc 51075676805, Int.negSucc 5993832029, Int.negSucc 24698118309, Int.ofNat 127093121519, Int.ofNat 58340554489, Int.negSucc 73599080303, Int.negSucc 63321203618,
    Int.negSucc 51475191536, Int.negSucc 27568701233, Int.negSucc 5398274765, Int.negSucc 2251081643, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1046154238076, Int.ofNat 2156812055157, Int.negSucc 2209879841161, Int.ofNat 2382658018474, Int.negSucc 2529770273069, Int.ofNat 2765303731435, Int.negSucc 2941535353036, Int.ofNat 3146314791573,
    Int.negSucc 3235309209579, Int.ofNat 3266064310588, Int.negSucc 3114094400971, Int.ofNat 2817392688531, Int.negSucc 2303379629597, Int.ofNat 1620004201825, Int.negSucc 783315108001, Int.negSucc 118483989594,
    Int.ofNat 977113235192, Int.negSucc 1676597819062, Int.ofNat 2088886486230, Int.negSucc 2153219319773, Int.ofNat 1847180880813, Int.negSucc 1259011184476, Int.ofNat 516335778982, Int.ofNat 170103134870,
    Int.negSucc 678107131921, Int.ofNat 841600492851, Int.negSucc 766649766357, Int.ofNat 435195795645, Int.negSucc 144074995370, Int.negSucc 88840946372, Int.ofNat 113910731611, Int.ofNat 22307389549,
    Int.negSucc 126239000626, Int.ofNat 246772563765, Int.negSucc 96121788623, Int.negSucc 67772655525, Int.ofNat 292858315904, Int.negSucc 414508817258, Int.ofNat 295967377092, Int.negSucc 125932454385,
    Int.negSucc 147453206308, Int.ofNat 306002850279, Int.negSucc 316997409269, Int.ofNat 217819326186, Int.negSucc 52419413948, Int.negSucc 107362402999, Int.ofNat 256560322115, Int.negSucc 228149170613,
    Int.ofNat 174379969159, Int.ofNat 23822115689, Int.negSucc 273450656364, Int.ofNat 221153181736, Int.negSucc 39119402200, Int.negSucc 103836737806, Int.ofNat 119544834304, Int.ofNat 6039561112,
    Int.ofNat 73471981815, Int.negSucc 68131767624, Int.negSucc 110259863503, Int.ofNat 155957457952, Int.ofNat 92328498594, Int.negSucc 47744917274, Int.negSucc 54261402017, Int.negSucc 69733074049,
    Int.negSucc 39886634054, Int.negSucc 9246659856, Int.negSucc 4076282976, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1603237545737, Int.negSucc 3178333260520, Int.ofNat 3170585258226, Int.negSucc 3096935553032, Int.ofNat 3027839436440, Int.negSucc 2866163069616, Int.ofNat 2682415694175, Int.negSucc 2371166362395,
    Int.ofNat 2014239341167, Int.negSucc 1506882079076, Int.ofNat 958621334444, Int.negSucc 280751226057, Int.negSucc 375814399940, Int.ofNat 1070029854660, Int.negSucc 1618714142710, Int.ofNat 2054878137697,
    Int.negSucc 2217959449098, Int.ofNat 2143239790596, Int.negSucc 1787030725710, Int.ofNat 1209465474596, Int.negSucc 550727937906, Int.negSucc 147449950303, Int.ofNat 612419621660, Int.negSucc 933169452695,
    Int.ofNat 871635928779, Int.negSucc 691363576576, Int.ofNat 321530273779, Int.negSucc 22336122667, Int.negSucc 139141129723, Int.ofNat 181949695462, Int.negSucc 4590384415, Int.negSucc 91927975889,
    Int.ofNat 217983959607, Int.negSucc 137956963899, Int.negSucc 28597036699, Int.ofNat 220480323877, Int.negSucc 379076852571, Int.ofNat 360564627170, Int.negSucc 210951688998, Int.negSucc 42011987162,
    Int.ofNat 268643005203, Int.negSucc 423355953572, Int.ofNat 346492822357, Int.negSucc 144970331961, Int.negSucc 104387292650, Int.ofNat 384750206714, Int.negSucc 333873551109, Int.ofNat 155415030383,
    Int.ofNat 82607370687, Int.negSucc 287646623187, Int.ofNat 193084712729, Int.negSucc 6034930264, Int.negSucc 68352105871, Int.ofNat 13130046882, Int.ofNat 1503421772, Int.ofNat 198852700543,
    Int.negSucc 93604683420, Int.negSucc 176428437473, Int.ofNat 150537158923, Int.ofNat 99689039812, Int.negSucc 3731352233, Int.negSucc 29563258427, Int.negSucc 88476440494, Int.negSucc 54116237827,
    Int.negSucc 15195614675, Int.negSucc 7079859905, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_5_r1_e0_p5 : List (List Int) := [
  [
    Int.negSucc 490228761054, Int.ofNat 1001126195814, Int.negSucc 863928963529, Int.ofNat 766239111046, Int.negSucc 512403379710, Int.ofNat 295509887137, Int.ofNat 66108026317, Int.negSucc 385938018394,
    Int.ofNat 815281999033, Int.negSucc 1180617103737, Int.ofNat 1583087938528, Int.negSucc 1879437646258, Int.ofNat 2105295490881, Int.negSucc 2182451834552, Int.ofNat 2080733840052, Int.negSucc 1835676641597,
    Int.ofNat 1369185670016, Int.negSucc 864694466063, Int.ofNat 216780879253, Int.ofNat 275207248566, Int.negSucc 744292675711, Int.ofNat 902143317297, Int.negSucc 921121611873, Int.ofNat 681795756264,
    Int.negSucc 358242662213, Int.ofNat 42561796259, Int.ofNat 205765514932, Int.negSucc 223843835274, Int.ofNat 148149393050, Int.ofNat 82140376570, Int.negSucc 244765454928, Int.ofNat 315052017430,
    Int.negSucc 201102455418, Int.negSucc 33135422983, Int.ofNat 323317391290, Int.negSucc 484382677078, Int.ofNat 483943107940, Int.negSucc 272525060349, Int.negSucc 102806057490, Int.ofNat 363301158605,
    Int.negSucc 551878190047, Int.ofNat 420339109413, Int.negSucc 85741062117, Int.negSucc 184056159147, Int.ofNat 433337408542, Int.negSucc 337833335481, Int.ofNat 87753455234, Int.ofNat 107123638419,
    Int.negSucc 191122811901, Int.ofNat 131052083659, Int.negSucc 72554484657, Int.ofNat 27447335752, Int.negSucc 22249387003, Int.negSucc 57711183581, Int.ofNat 263541559995, Int.negSucc 72998670056,
    Int.negSucc 186441627119, Int.ofNat 109284070534, Int.ofNat 66588463436, Int.ofNat 54028417649, Int.ofNat 11368308797, Int.negSucc 104326839653, Int.negSucc 68346638225, Int.negSucc 23968207342,
    Int.negSucc 11799766509, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 688864043158, Int.ofNat 1391209837145, Int.negSucc 1443994414841, Int.ofNat 1515552590618, Int.negSucc 1622163409546, Int.ofNat 1722203862893, Int.negSucc 1846809227240, Int.ofNat 1921862371437,
    Int.negSucc 2003731834069, Int.ofNat 1980528142338, Int.negSucc 1944427987916, Int.ofNat 1752620175991, Int.negSucc 1542314574816, Int.ofNat 1161930667253, Int.negSucc 794047543152, Int.ofNat 309084348750,
    Int.ofNat 87968866518, Int.negSucc 484740323140, Int.ofNat 710216341922, Int.negSucc 820251084113, Int.ofNat 747825252208, Int.negSucc 549098695844, Int.ofNat 282077417366, Int.negSucc 13198743367,
    Int.negSucc 157393918749, Int.ofNat 196487934933, Int.negSucc 93176839985, Int.negSucc 99139985460, Int.ofNat 293927830947, Int.negSucc 368224056634, Int.ofNat 325486660922, Int.negSucc 54091698842,
    Int.negSucc 207927166892, Int.ofNat 509561200287, Int.negSucc 591580936682, Int.ofNat 444730956272, Int.negSucc 181012594301, Int.negSucc 258931550463, Int.ofNat 471268156967, Int.negSucc 536049678490,
    Int.ofNat 369255120431, Int.ofNat 598404290, Int.negSucc 222895724551, Int.ofNat 353388244694, Int.negSucc 275950564234, Int.ofNat 106567363483, Int.ofNat 42074603368, Int.negSucc 86403564272,
    Int.ofNat 117791889648, Int.negSucc 209990052083, Int.ofNat 121257534361, Int.ofNat 33316207818, Int.negSucc 138361162628, Int.ofNat 238173150723, Int.negSucc 23406750333, Int.negSucc 123262134998,
    Int.ofNat 45110874077, Int.negSucc 9078947178, Int.ofNat 115533355580, Int.ofNat 63885372247, Int.negSucc 112840377145, Int.negSucc 79352257062, Int.negSucc 36299418681, Int.negSucc 18879626415,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 898732055189, Int.negSucc 1806988915276, Int.ofNat 1781550379530, Int.negSucc 1770782368846, Int.ofNat 1717827892037, Int.negSucc 1667492946980, Int.ofNat 1563531121590, Int.negSucc 1446533116644,
    Int.ofNat 1267187930451, Int.negSucc 1064116971962, Int.ofNat 803523686397, Int.negSucc 526003785402, Int.ofNat 219586273221, Int.ofNat 69440502672, Int.negSucc 336455106066, Int.ofNat 529737852332,
    Int.negSucc 653763356450, Int.ofNat 656850772806, Int.negSucc 593537582283, Int.ofNat 415329364559, Int.negSucc 250900516436, Int.ofNat 43899797425, Int.ofNat 41686188952, Int.negSucc 86240913068,
    Int.negSucc 1016312665, Int.ofNat 142447733419, Int.negSucc 256688613086, Int.ofNat 371899561806, Int.negSucc 262353379310, Int.ofNat 149617293760, Int.ofNat 167727933760, Int.negSucc 390543091464,
    Int.ofNat 540249658185, Int.negSucc 549171293519, Int.ofNat 288609727793, Int.negSucc 36968357205, Int.negSucc 305548323399, Int.ofNat 468932579487, Int.negSucc 438755872872, Int.ofNat 298406524184,
    Int.negSucc 33397816315, Int.negSucc 166810065523, Int.ofNat 275213147244, Int.negSucc 263443640707, Int.ofNat 232996432673, Int.negSucc 62333095357, Int.negSucc 87139416278, Int.ofNat 185196522553,
    Int.negSucc 315003645939, Int.ofNat 150736774606, Int.ofNat 122838248660, Int.negSucc 187238831056, Int.ofNat 149352157215, Int.ofNat 18640660678, Int.negSucc 3705563691, Int.negSucc 17640272190,
    Int.negSucc 112572885126, Int.ofNat 166950681199, Int.ofNat 117273834942, Int.negSucc 109240504708, Int.negSucc 82719924053, Int.negSucc 52802802959, Int.negSucc 29010157662, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 436684426528, Int.ofNat 864381380769, Int.negSucc 824177940167, Int.ofNat 763631820365, Int.negSucc 675520673493, Int.ofNat 561087929618, Int.negSucc 429630148147, Int.ofNat 265362970805,
    Int.negSucc 106822133313, Int.negSucc 87684061456, Int.ofNat 237391101032, Int.negSucc 421247525101, Int.ofNat 508104979318, Int.negSucc 626815365568, Int.ofNat 600208066914, Int.negSucc 613903370493,
    Int.ofNat 467972187030, Int.negSucc 389838073457, Int.ofNat 197987526042, Int.negSucc 105754766270, Int.negSucc 1835699864, Int.ofNat 21112202030, Int.ofNat 39267232350, Int.negSucc 89295161609,
    Int.ofNat 244591353830, Int.negSucc 240407032929, Int.ofNat 293943126682, Int.negSucc 130416645887, Int.negSucc 21337267151, Int.ofNat 245535221384, Int.negSucc 442393469536, Int.ofNat 479951185461,
    Int.negSucc 457869803093, Int.ofNat 232667743598, Int.ofNat 14641918016, Int.negSucc 263428006629, Int.ofNat 430902170604, Int.negSucc 450029584263, Int.ofNat 322550985531, Int.negSucc 128850557645,
    Int.negSucc 112685004455, Int.ofNat 333704594685, Int.negSucc 346793984312, Int.ofNat 341205672444, Int.negSucc 103452356510, Int.negSucc 192151427772, Int.ofNat 280553050095, Int.negSucc 308507734029,
    Int.ofNat 107813792974, Int.ofNat 157382956078, Int.negSucc 170149211905, Int.ofNat 66734731259, Int.ofNat 17866059707, Int.ofNat 124400447836, Int.negSucc 52779840392, Int.negSucc 213903984596,
    Int.ofNat 194541034024, Int.ofNat 156066867122, Int.negSucc 89594226563, Int.negSucc 73433518036, Int.negSucc 73796877581, Int.negSucc 42824518454, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 140645149692, Int.ofNat 231776743456, Int.negSucc 312522222209, Int.ofNat 290570983555, Int.negSucc 398081068093, Int.ofNat 392226091665, Int.negSucc 512405481513, Int.ofNat 503320829131,
    Int.negSucc 611597706248, Int.ofNat 574667265723, Int.negSucc 639710577690, Int.ofNat 554225434269, Int.negSucc 550147378373, Int.ofNat 416251097298, Int.negSucc 342116493320, Int.ofNat 197524439529,
    Int.negSucc 91860251400, Int.ofNat 8415091206, Int.ofNat 62984999046, Int.negSucc 22540755399, Int.ofNat 16437153275, Int.ofNat 131050039476, Int.negSucc 178853313776, Int.ofNat 306527625989,
    Int.negSucc 289363578247, Int.ofNat 246899248810, Int.negSucc 95843118457, Int.negSucc 119216101615, Int.ofNat 318208474862, Int.negSucc 494939883187, Int.ofNat 541198951723, Int.negSucc 453862362063,
    Int.ofNat 246935177942, Int.ofNat 45094241435, Int.negSucc 341962909881, Int.ofNat 498475491838, Int.negSucc 569366727512, Int.ofNat 383572189730, Int.negSucc 102135835549, Int.negSucc 173682423341,
    Int.ofNat 480505971684, Int.negSucc 442544197572, Int.ofNat 312636903168, Int.negSucc 42513479482, Int.negSucc 285460412553, Int.ofNat 320178319978, Int.negSucc 216290974766, Int.ofNat 46812166150,
    Int.ofNat 92606548627, Int.negSucc 99878162863, Int.ofNat 57334560443, Int.negSucc 37132997601, Int.ofNat 204247063543, Int.negSucc 44639205520, Int.negSucc 277534571312, Int.ofNat 189702637325,
    Int.ofNat 163835286437, Int.negSucc 52199272452, Int.negSucc 46940920314, Int.negSucc 99119254485, Int.negSucc 60751061063, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 240934628098, Int.negSucc 513802463660, Int.ofNat 477024295305, Int.negSucc 499902486862, Int.ofNat 457297400052, Int.negSucc 462070416906, Int.ofNat 409442274249, Int.negSucc 385307187833,
    Int.ofNat 319790289839, Int.negSucc 260704229406, Int.ofNat 187670576271, Int.negSucc 101447030472, Int.ofNat 40947425638, Int.ofNat 44044771069, Int.negSucc 58444532006, Int.ofNat 98818304389,
    Int.negSucc 37629555459, Int.ofNat 1461167476, Int.ofNat 126936378298, Int.negSucc 219844043567, Int.ofNat 342826552326, Int.negSucc 402311747842, Int.ofNat 407960467818, Int.negSucc 323339735409,
    Int.ofNat 156689637392, Int.ofNat 86389257692, Int.negSucc 322886772308, Int.ofNat 560348838215, Int.negSucc 641813112230, Int.ofNat 626306569318, Int.negSucc 426065856105, Int.ofNat 95145429300,
    Int.ofNat 212542883374, Int.negSucc 563262084250, Int.ofNat 632453813294, Int.negSucc 591735889521, Int.ofNat 333389606509, Int.ofNat 80591355907, Int.negSucc 318988485220, Int.ofNat 546801716702,
    Int.negSucc 443375378516, Int.ofNat 185373233143, Int.ofNat 51887678331, Int.negSucc 267957764124, Int.ofNat 276825687958, Int.negSucc 147088359156, Int.ofNat 36042830648, Int.negSucc 28733170102,
    Int.negSucc 29664231200, Int.ofNat 137351247155, Int.negSucc 124319383799, Int.ofNat 201093683044, Int.ofNat 3051552222, Int.negSucc 277363108090, Int.ofNat 153208366596, Int.ofNat 128737111783,
    Int.ofNat 1225538034, Int.negSucc 548271305, Int.negSucc 127972839723, Int.negSucc 82842355995, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 19813454023, Int.ofNat 44119705467, Int.negSucc 29948829193, Int.ofNat 25282772548, Int.negSucc 3037924963, Int.negSucc 8072674604, Int.ofNat 33219137490, Int.negSucc 44474290298,
    Int.ofNat 61743978235, Int.negSucc 61908154787, Int.ofNat 54693186915, Int.negSucc 29033911129, Int.negSucc 19679292925, Int.ofNat 81798499555, Int.negSucc 175297019497, Int.ofNat 266036586225,
    Int.negSucc 374391651152, Int.ofNat 454079304516, Int.negSucc 505471692771, Int.ofNat 508884871216, Int.negSucc 417680609764, Int.ofNat 297267800273, Int.negSucc 39444331426, Int.negSucc 168575607681,
    Int.ofNat 477017865858, Int.negSucc 629462444823, Int.ofNat 754032189597, Int.negSucc 693922071777, Int.ofNat 470039070768, Int.negSucc 202850393646, Int.negSucc 230697962790, Int.ofNat 470384030984,
    Int.negSucc 699465373302, Int.ofNat 659002402613, Int.negSucc 424904254430, Int.ofNat 154345727008, Int.ofNat 249985039334, Int.negSucc 415115341390, Int.ofNat 473185957164, Int.negSucc 353647502319,
    Int.ofNat 106527182354, Int.ofNat 85390351015, Int.negSucc 172994878438, Int.ofNat 209184000500, Int.negSucc 184926184172, Int.ofNat 95076904440, Int.negSucc 108963492670, Int.negSucc 14663064564,
    Int.ofNat 257838719599, Int.negSucc 199659362338, Int.ofNat 124108615481, Int.ofNat 67259044542, Int.negSucc 210395723832, Int.ofNat 96569693092, Int.ofNat 49019987560, Int.ofNat 65019609480,
    Int.ofNat 65205965595, Int.negSucc 158856103625, Int.negSucc 108615533416, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 24369885775, Int.negSucc 84453998836, Int.ofNat 57582468264, Int.negSucc 102337906646, Int.ofNat 86480522384, Int.negSucc 142080370633, Int.ofNat 141602012183, Int.negSucc 209514896836,
    Int.ofNat 229340922833, Int.negSucc 306868207675, Int.ofNat 348507432164, Int.negSucc 422853610561, Int.ofNat 478042887696, Int.negSucc 520524114665, Int.ofNat 565394961282, Int.negSucc 532466423621,
    Int.ofNat 529545202759, Int.negSucc 380665449992, Int.ofNat 297528200615, Int.negSucc 34146061839, Int.negSucc 121784750754, Int.ofNat 414470365815, Int.negSucc 568715406660, Int.ofNat 726450747550,
    Int.negSucc 761092042094, Int.ofNat 639483398882, Int.negSucc 487199808206, Int.ofNat 120964603135, Int.ofNat 134303043318, Int.negSucc 474119517042, Int.ofNat 621528651638, Int.negSucc 633400439777,
    Int.ofNat 530666336818, Int.negSucc 226247411989, Int.negSucc 19066935843, Int.ofNat 282707352690, Int.negSucc 407691921891, Int.ofNat 387003403295, Int.negSucc 278461743424, Int.ofNat 144562033601,
    Int.ofNat 48901556567, Int.negSucc 131487226565, Int.ofNat 201132261035, Int.negSucc 302527312616, Int.ofNat 175273739210, Int.negSucc 78080259641, Int.negSucc 70200960685, Int.ofNat 338031278811,
    Int.negSucc 223794561255, Int.ofNat 23864250550, Int.ofNat 115903207212, Int.negSucc 101678413270, Int.ofNat 39338602520, Int.negSucc 63865624290, Int.ofNat 130090025217, Int.ofNat 145665530737,
    Int.negSucc 189622201335, Int.negSucc 136950020393, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_5_r1_e0_p6 : List (List Int) := [
  [
    Int.negSucc 227973097489, Int.ofNat 474734231197, Int.negSucc 463551780279, Int.ofNat 493750621698, Int.negSucc 484379395609, Int.ofNat 527417143272, Int.negSucc 511428927767, Int.ofNat 564745639378,
    Int.negSucc 529992007545, Int.ofNat 584556583318, Int.negSucc 514939506372, Int.ofNat 553367239207, Int.negSucc 431835231327, Int.ofNat 430221372705, Int.negSucc 247887722054, Int.ofNat 185318191998,
    Int.ofNat 42706656706, Int.negSucc 165877488354, Int.ofNat 385002103405, Int.negSucc 528203791062, Int.ofNat 647471710067, Int.negSucc 730563787585, Int.ofNat 665054496020, Int.negSucc 609378248165,
    Int.ofNat 356702028370, Int.negSucc 158057714216, Int.negSucc 150484982536, Int.ofNat 377034256852, Int.negSucc 536998950944, Int.ofNat 616667509582, Int.negSucc 523290309963, Int.ofNat 377771042501,
    Int.negSucc 141614699960, Int.negSucc 103222776874, Int.ofNat 277212915367, Int.negSucc 385354118371, Int.ofNat 418301633041, Int.negSucc 282416851785, Int.ofNat 199208347287, Int.ofNat 28433040605,
    Int.negSucc 223091279927, Int.ofNat 273679617524, Int.negSucc 385077792180, Int.ofNat 202401972118, Int.ofNat 44776655942, Int.negSucc 159808183460, Int.ofNat 324129325630, Int.negSucc 187095455505,
    Int.negSucc 35632007769, Int.ofNat 123779434290, Int.ofNat 3591633393, Int.ofNat 2819448811, Int.negSucc 186413676902, Int.ofNat 185520799899, Int.ofNat 232096508176, Int.negSucc 217687316071,
    Int.negSucc 166088322605, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 276052619065, Int.negSucc 480978155534, Int.ofNat 545757106983, Int.negSucc 467886643025, Int.ofNat 523198546462, Int.negSucc 435537897512, Int.ofNat 474101428092, Int.negSucc 372106400690,
    Int.ofNat 382637402913, Int.negSucc 262307169477, Int.ofNat 231779486036, Int.negSucc 93369267103, Int.ofNat 12949605483, Int.ofNat 133485576743, Int.negSucc 258414483775, Int.ofNat 387587681754,
    Int.negSucc 526662076996, Int.ofNat 598096918736, Int.negSucc 693728760985, Int.ofNat 664659177461, Int.negSucc 650901278461, Int.ofNat 504337493676, Int.negSucc 350978370862, Int.ofNat 125575294779,
    Int.ofNat 113982467259, Int.negSucc 322046162747, Int.ofNat 508380516930, Int.negSucc 592586291489, Int.ofNat 583061059873, Int.negSucc 497633924037, Int.ofNat 279692687719, Int.negSucc 72321696183,
    Int.negSucc 178423644999, Int.ofNat 391578452608, Int.negSucc 439199298524, Int.ofNat 509167135436, Int.negSucc 302632282529, Int.ofNat 124818892271, Int.ofNat 102866964380, Int.negSucc 381979276860,
    Int.ofNat 361490426381, Int.negSucc 342574705143, Int.ofNat 142728303748, Int.ofNat 166426249582, Int.negSucc 223150309687, Int.ofNat 230059153137, Int.negSucc 116249117276, Int.negSucc 14932308180,
    Int.ofNat 85950880695, Int.ofNat 58549040993, Int.ofNat 2380152815, Int.negSucc 288851210095, Int.ofNat 220967218983, Int.ofNat 312873165373, Int.negSucc 240371024126, Int.negSucc 193769709706,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 97908943841, Int.ofNat 196389321322, Int.negSucc 177553429492, Int.ofNat 157024042539, Int.negSucc 121156472291, Int.ofNat 75637884158, Int.negSucc 22925983990, Int.negSucc 50615143695,
    Int.ofNat 119346003096, Int.negSucc 219496486956, Int.ofNat 299888034308, Int.negSucc 415716477025, Int.ofNat 496165256449, Int.negSucc 602455359253, Int.ofNat 661254277098, Int.negSucc 718365503998,
    Int.ofNat 725117990995, Int.negSucc 689666222057, Int.ofNat 615079993280, Int.negSucc 465038207240, Int.ofNat 300238036484, Int.negSucc 66976804983, Int.negSucc 154609339418, Int.ofNat 372170070976,
    Int.negSucc 567081138517, Int.ofNat 638756366249, Int.negSucc 699053146010, Int.ofNat 556061841551, Int.negSucc 413957637111, Int.ofNat 139350451694, Int.ofNat 153128235285, Int.negSucc 343535538696,
    Int.ofNat 585859592135, Int.negSucc 519651209832, Int.ofNat 480264721903, Int.negSucc 227256171676, Int.negSucc 86184690452, Int.ofNat 249431927213, Int.negSucc 464487821418, Int.ofNat 377617700321,
    Int.negSucc 198259707217, Int.ofNat 32292164210, Int.ofNat 199516603254, Int.negSucc 222150929847, Int.ofNat 128604519967, Int.negSucc 57400149664, Int.ofNat 76001941961, Int.ofNat 21213178908,
    Int.ofNat 35563951926, Int.ofNat 41441067125, Int.negSucc 343987949649, Int.ofNat 229190357879, Int.ofNat 375672750376, Int.negSucc 255311073854, Int.negSucc 217496612935, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 204606334410, Int.ofNat 424143826881, Int.negSucc 429859552529, Int.ofNat 466651240202, Int.negSucc 489512950084, Int.ofNat 546860005919, Int.negSucc 580100277860, Int.ofNat 652625544221,
    Int.negSucc 684523783738, Int.ofNat 760241854319, Int.negSucc 772868072603, Int.ofNat 830833000277, Int.negSucc 801271756372, Int.ofNat 811859521678, Int.negSucc 718593364461, Int.ofNat 650015706692,
    Int.negSucc 486066739154, Int.ofNat 320053963330, Int.negSucc 109861252280, Int.negSucc 135412755596, Int.ofNat 326616929794, Int.negSucc 578340755890, Int.ofNat 660317515799, Int.negSucc 800231351500,
    Int.ofNat 709018596546, Int.negSucc 630838883133, Int.ofNat 395281490436, Int.negSucc 100334727478, Int.negSucc 136214798425, Int.ofNat 474845121052, Int.negSucc 537132476628, Int.ofNat 651556344010,
    Int.negSucc 490732064779, Int.ofNat 265504771898, Int.negSucc 37650995598, Int.negSucc 287036618754, Int.ofNat 364697856837, Int.negSucc 402421665850, Int.ofNat 298435825459, Int.negSucc 64713680159,
    Int.negSucc 56345718811, Int.ofNat 137495917625, Int.negSucc 169117329071, Int.ofNat 98451484279, Int.negSucc 46599329166, Int.ofNat 182062802838, Int.negSucc 36606741999, Int.negSucc 60618338105,
    Int.ofNat 109728401404, Int.negSucc 336021610589, Int.ofNat 207959771381, Int.ofNat 410167584312, Int.negSucc 260865419756, Int.negSucc 234896341970, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 468757287070, Int.negSucc 887412162698, Int.ofNat 938806646202, Int.negSucc 890355764039, Int.ofNat 937288538395, Int.negSucc 886209442788, Int.ofNat 916843993106, Int.negSucc 855160651235,
    Int.ofNat 851614977917, Int.negSucc 769528120932, Int.ofNat 710131600586, Int.negSucc 599864896323, Int.ofNat 465651108612, Int.negSucc 327857120252, Int.ofNat 114613481230, Int.ofNat 33920237525,
    Int.negSucc 299961461834, Int.ofNat 421954582139, Int.negSucc 673092885321, Int.ofNat 717644756599, Int.negSucc 853642537005, Int.ofNat 780697113775, Int.negSucc 712274046521, Int.ofNat 529339240864,
    Int.negSucc 250819900159, Int.ofNat 36310771239, Int.ofNat 319206818324, Int.negSucc 442416651523, Int.ofNat 644264436209, Int.negSucc 593835887157, Int.ofNat 487539068455, Int.negSucc 305585904640,
    Int.ofNat 1157085806, Int.ofNat 163576015000, Int.negSucc 344954035266, Int.ofNat 373693843123, Int.negSucc 271356652135, Int.ofNat 182551429957, Int.negSucc 32637784123, Int.negSucc 78198222180,
    Int.ofNat 59425133359, Int.negSucc 115414666373, Int.ofNat 166171232672, Int.negSucc 86821654918, Int.ofNat 234339375676, Int.negSucc 55135172468, Int.negSucc 194235351339, Int.ofNat 186643165118,
    Int.negSucc 265917811416, Int.ofNat 160705352619, Int.ofNat 410463499421, Int.negSucc 256407566684, Int.negSucc 244107963224, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 292170535949, Int.ofNat 544080944689, Int.negSucc 561539730713, Int.ofNat 492987849597, Int.negSucc 490409632735, Int.ofNat 386121875041, Int.negSucc 364226443727, Int.ofNat 217412037631,
    Int.negSucc 176875307182, Int.negSucc 13708005235, Int.ofNat 69059181329, Int.negSucc 292077695250, Int.ofNat 351553908284, Int.negSucc 575898306221, Int.ofNat 619619518042, Int.negSucc 792012749304,
    Int.ofNat 793246032198, Int.negSucc 848372199754, Int.ofNat 783769587436, Int.negSucc 673107426569, Int.ofNat 540266249068, Int.negSucc 274702327225, Int.ofNat 108141448138, Int.ofNat 211822252284,
    Int.negSucc 343112869802, Int.ofNat 552589142843, Int.negSucc 578645613271, Int.ofNat 551967443551, Int.negSucc 453944981103, Int.ofNat 230364963315, Int.negSucc 67782969087, Int.negSucc 143110209011,
    Int.ofNat 267814289528, Int.negSucc 287111421354, Int.ofNat 302543507388, Int.negSucc 201755092759, Int.ofNat 108208700395, Int.negSucc 83135805466, Int.negSucc 52738745487, Int.ofNat 61365252932,
    Int.negSucc 110580350712, Int.ofNat 285665254321, Int.negSucc 146171769445, Int.ofNat 189606199452, Int.negSucc 19153514469, Int.negSucc 313865089322, Int.ofNat 248417395753, Int.negSucc 151206052270,
    Int.ofNat 95692087944, Int.ofNat 376546307455, Int.negSucc 242442177249, Int.negSucc 244107963224, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 180306100241, Int.ofNat 289818818676, Int.negSucc 384088577283, Int.ofNat 337841557441, Int.negSucc 451639839502, Int.ofNat 428772767421, Int.negSucc 553503649517, Int.ofNat 550093083758,
    Int.negSucc 670186407307, Int.ofNat 678289531482, Int.negSucc 769709533925, Int.ofNat 776337632378, Int.negSucc 808334257110, Int.ofNat 796256394606, Int.negSucc 739280449834, Int.ofNat 691449338064,
    Int.negSucc 532627904999, Int.ofNat 440884826694, Int.negSucc 203140577845, Int.ofNat 78644032424, Int.ofNat 169185422749, Int.negSucc 290795897531, Int.ofNat 451405465461, Int.negSucc 518956610938,
    Int.ofNat 520351571993, Int.negSucc 493013474921, Int.ofNat 352800448082, Int.negSucc 231319835548, Int.ofNat 65961942098, Int.ofNat 94084094492, Int.negSucc 164040778994, Int.ofNat 273492611292,
    Int.negSucc 252664504903, Int.ofNat 238122832184, Int.negSucc 234405862422, Int.ofNat 95823373186, Int.negSucc 107723650069, Int.negSucc 42585776618, Int.ofNat 173926915627, Int.negSucc 163975562722,
    Int.ofNat 369013800788, Int.negSucc 177678772499, Int.ofNat 54441259268, Int.ofNat 62385515068, Int.negSucc 374275506950, Int.ofNat 276159788011, Int.negSucc 20253332185, Int.ofNat 23976154055,
    Int.ofNat 314280980955, Int.negSucc 220511615784, Int.negSucc 234896341970, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 780326624223, Int.negSucc 1563521875413, Int.ofNat 1552774233330, Int.negSucc 1540591010044, Int.ofNat 1521695760467, Int.negSucc 1480220048332, Int.ofNat 1446036856359, Int.negSucc 1355861096614,
    Int.ofNat 1294088654884, Int.negSucc 1135285144022, Int.ofNat 1032084034096, Int.negSucc 792782130523, Int.ofNat 639067341954, Int.negSucc 327678385001, Int.ofNat 127795482419, Int.ofNat 214925190569,
    Int.negSucc 434707553800, Int.ofNat 732501647992, Int.negSucc 921075579239, Int.ofNat 1079422922674, Int.negSucc 1170125484830, Int.ofNat 1119257334194, Int.negSucc 1054741945499, Int.ofNat 803741318252,
    Int.negSucc 571227370568, Int.ofNat 232525063197, Int.ofNat 105946737038, Int.negSucc 364735462131, Int.ofNat 668145805901, Int.negSucc 734413452739, Int.ofNat 826284055851, Int.negSucc 718366915635,
    Int.ofNat 493951093578, Int.negSucc 306595504490, Int.negSucc 122058211148, Int.ofNat 327858291535, Int.negSucc 595380439643, Int.ofNat 750525553453, Int.negSucc 533071538414, Int.ofNat 447241479903,
    Int.ofNat 37797401466, Int.negSucc 405292062953, Int.ofNat 502855704108, Int.negSucc 639405453335, Int.ofNat 295367392977, Int.ofNat 150541370718, Int.negSucc 185767544250, Int.ofNat 400052924304,
    Int.negSucc 192917217667, Int.negSucc 217496612935, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_5_r1_e0_M : List (List Int) := c2_LHA_5_r1_e0_p0 ++ c2_LHA_5_r1_e0_p1 ++ c2_LHA_5_r1_e0_p2 ++ c2_LHA_5_r1_e0_p3 ++ c2_LHA_5_r1_e0_p4 ++ c2_LHA_5_r1_e0_p5 ++ c2_LHA_5_r1_e0_p6
private def c2_LHA_5_r1_e0 : List (List Int) × Nat := (c2_LHA_5_r1_e0_M, 170079524905029566)
private def c2_LHA_5_r1 : List (List (List Int) × Nat) := [c2_LHA_5_r1_e0]

private def c2_LHA_5_r2_e0_p0 : List (List Int) := [
  [
    Int.ofNat 31627993448111247, Int.negSucc 57608599201908543, Int.ofNat 42661651028584364, Int.negSucc 23494991680764530, Int.ofNat 6034539858037332, Int.ofNat 5366156747712393, Int.negSucc 9359857108365060, Int.ofNat 7510873291805688,
    Int.negSucc 2967697149023110, Int.negSucc 1235285291564039, Int.ofNat 3372089962244621, Int.negSucc 3288256749930892, Int.ofNat 1877890266072927, Int.negSucc 270391084921289, Int.negSucc 783527261590048, Int.ofNat 1101235843181384,
    Int.negSucc 904665348466719, Int.ofNat 531249535942570, Int.negSucc 220614600640393, Int.ofNat 52746946422085, Int.ofNat 2326903772032, Int.negSucc 5709404110853, Int.negSucc 355842954808, Int.ofNat 1830057485610,
    Int.negSucc 276275578404, Int.negSucc 687903289369, Int.ofNat 348998510446, Int.ofNat 188688948877, Int.negSucc 249978907871, Int.ofNat 12814596340, Int.ofNat 117796170984, Int.negSucc 53651814382,
    Int.negSucc 30869405506, Int.ofNat 41790758327, Int.ofNat 9893432398, Int.negSucc 18562319642, Int.negSucc 2509754890, Int.ofNat 27644899338, Int.negSucc 14475512369, Int.negSucc 21909548041,
    Int.ofNat 33274798437, Int.negSucc 24009880288, Int.negSucc 14322076816, Int.ofNat 32876375807, Int.negSucc 28565877609, Int.ofNat 5175962140, Int.ofNat 26488634016, Int.negSucc 26165130155,
    Int.ofNat 12258030976, Int.ofNat 17678542669, Int.negSucc 23746066239, Int.ofNat 1038254044, Int.ofNat 14615252320, Int.negSucc 14283135216, Int.negSucc 13088771570, Int.ofNat 20328498310,
    Int.ofNat 12221100312, Int.negSucc 21440123475, Int.ofNat 2455941007, Int.ofNat 27513467560, Int.negSucc 11489991391, Int.negSucc 33004203045, Int.ofNat 3127334582, Int.ofNat 32551712167,
    Int.ofNat 18620572142, Int.negSucc 15799715473, Int.negSucc 27679291225, Int.negSucc 4513359692, Int.ofNat 20865609090, Int.ofNat 24254961885, Int.ofNat 11467597374, Int.negSucc 4295565522,
    Int.negSucc 12787596905, Int.negSucc 13041103163, Int.negSucc 9532029543, Int.negSucc 5492805198, Int.negSucc 2678021111, Int.negSucc 1123055145, Int.negSucc 412520509, Int.negSucc 134912370
],
  [
    Int.negSucc 46286032869912601, Int.ofNat 83272505260814977, Int.negSucc 58821149619658836, Int.ofNat 27953611008560108, Int.negSucc 736718112835999, Int.negSucc 15663707776768895, Int.ofNat 19414915096388325, Int.negSucc 13708926043553162,
    Int.ofNat 4298196313868179, Int.ofNat 3543862112847169, Int.negSucc 7068413167673428, Int.ofNat 6381606085357725, Int.negSucc 3380371004933004, Int.ofNat 231824392241743, Int.ofNat 1716611596002725, Int.negSucc 2216323371239210,
    Int.ofNat 1756554419721911, Int.negSucc 1002114899615356, Int.ofNat 401120961237148, Int.negSucc 87734680397143, Int.negSucc 9077412256716, Int.ofNat 11167320548748, Int.ofNat 1279143467385, Int.negSucc 3705657492995,
    Int.ofNat 375484226246, Int.ofNat 1447930216795, Int.negSucc 736278611834, Int.negSucc 332005343068, Int.ofNat 413731464308, Int.ofNat 26600659621, Int.negSucc 216035934398, Int.ofNat 43836693361,
    Int.ofNat 166149943542, Int.negSucc 140476917373, Int.ofNat 16349529703, Int.ofNat 86061579872, Int.negSucc 66858937534, Int.ofNat 28373964235, Int.negSucc 9891627720, Int.negSucc 471781971,
    Int.ofNat 6513572655, Int.negSucc 39873530214, Int.ofNat 27274777439, Int.negSucc 3378404386, Int.negSucc 28572277738, Int.ofNat 28675942127, Int.ofNat 15850564381, Int.negSucc 23807997776,
    Int.ofNat 14920424645, Int.ofNat 32919796968, Int.negSucc 41138173554, Int.negSucc 9705326892, Int.ofNat 45284860558, Int.negSucc 38994449403, Int.negSucc 28992303999, Int.ofNat 55332555145,
    Int.ofNat 7344099875, Int.negSucc 36370177330, Int.ofNat 15009785314, Int.ofNat 38105171533, Int.negSucc 15761543182, Int.negSucc 59303015058, Int.negSucc 4508714113, Int.ofNat 70045602561,
    Int.ofNat 40121590566, Int.negSucc 37476128507, Int.negSucc 52576131173, Int.negSucc 7980332763, Int.ofNat 40002217099, Int.ofNat 49820025102, Int.ofNat 22349918946, Int.negSucc 8977063323,
    Int.negSucc 25295118883, Int.negSucc 26299756396, Int.negSucc 18897544350, Int.negSucc 10979081035, Int.negSucc 5319943995, Int.negSucc 2230181734, Int.negSucc 820661389, Int.negSucc 266387295
],
  [
    Int.ofNat 5373202801351873, Int.negSucc 6526694428208091, Int.negSucc 4109199716230151, Int.ofNat 16151045090050851, Int.negSucc 24170153890828298, Int.ofNat 24950725565675474, Int.negSucc 18783025820355975, Int.ofNat 8876352657365064,
    Int.ofNat 564342386896295, Int.negSucc 6405325381530154, Int.ofNat 7722323010664725, Int.negSucc 5634287707332308, Int.ofNat 2227839305791591, Int.ofNat 652817849941839, Int.negSucc 2112736621977758, Int.ofNat 2223949141108884,
    Int.negSucc 1586306349575604, Int.ofNat 822559753495601, Int.negSucc 286464444754264, Int.ofNat 38847589906667, Int.ofNat 20389642691948, Int.negSucc 10176969893045, Int.negSucc 2749180422180, Int.ofNat 3574617004477,
    Int.ofNat 86744550256, Int.negSucc 1514769532892, Int.ofNat 493648728731, Int.ofNat 506932526975, Int.negSucc 461780647511, Int.negSucc 43166840253, Int.ofNat 241172504933, Int.negSucc 73055147833,
    Int.negSucc 79223572477, Int.ofNat 72032228670, Int.ofNat 36662839810, Int.negSucc 41170655283, Int.negSucc 10791445037, Int.ofNat 59015910423, Int.negSucc 27861093097, Int.negSucc 45426537643,
    Int.ofNat 64684526074, Int.negSucc 44685220086, Int.negSucc 29615159836, Int.ofNat 63817716527, Int.negSucc 54415629757, Int.ofNat 9879405636, Int.ofNat 52058013790, Int.negSucc 51764283149,
    Int.ofNat 25052900366, Int.ofNat 34538534277, Int.negSucc 48531525889, Int.ofNat 3961281247, Int.ofNat 28693284132, Int.negSucc 30323747438, Int.negSucc 23965862731, Int.ofNat 41057961420,
    Int.ofNat 22658839529, Int.negSucc 42268638363, Int.ofNat 5791942630, Int.ofNat 54456582711, Int.negSucc 24209666648, Int.negSucc 66118717463, Int.ofNat 8312498274, Int.ofNat 66028410592,
    Int.ofNat 35392072302, Int.negSucc 33027057358, Int.negSucc 54806781240, Int.negSucc 7712288102, Int.ofNat 42585101601, Int.ofNat 48270669091, Int.ofNat 22071007291, Int.negSucc 9249999877,
    Int.negSucc 25813448128, Int.negSucc 25996123939, Int.negSucc 18853994832, Int.negSucc 10806314611, Int.negSucc 5240801452, Int.negSucc 2188089979, Int.negSucc 800024309, Int.negSucc 260472909
],
  [
    Int.ofNat 35845511098344175, Int.negSucc 69984814671595715, Int.ofNat 64627961431128459, Int.negSucc 55248371617617951, Int.ofNat 42102275850785431, Int.negSucc 26649843004736188, Int.ofNat 11441040245858974, Int.ofNat 728197114372695,
    Int.negSucc 7932169635660042, Int.ofNat 9864610452505388, Int.negSucc 7815244951589556, Int.ofNat 3940884736953758, Int.negSucc 280653389260203, Int.negSucc 1963446995489445, Int.ofNat 2598964685764753, Int.negSucc 2132514771504893,
    Int.ofNat 1270769562186588, Int.negSucc 532791715669110, Int.ofNat 115737510779137, Int.ofNat 27362267926605, Int.negSucc 32166931374556, Int.ofNat 6619936060926, Int.ofNat 5191854375067, Int.negSucc 3250256268978,
    Int.negSucc 899984797987, Int.ofNat 1635721672368, Int.negSucc 298657005072, Int.negSucc 567718791870, Int.ofNat 316615078160, Int.ofNat 168115984188, Int.negSucc 224604928120, Int.negSucc 21417859577,
    Int.ofNat 197236646555, Int.negSucc 118392500998, Int.negSucc 10514935069, Int.ofNat 86040085739, Int.negSucc 52738121802, Int.ofNat 23263826970, Int.negSucc 19227015787, Int.ofNat 8254553371,
    Int.ofNat 8434242271, Int.negSucc 50108047721, Int.ofNat 35995993401, Int.negSucc 3173634641, Int.negSucc 34966015307, Int.ofNat 36246703675, Int.ofNat 12749578052, Int.negSucc 26097705582,
    Int.ofNat 19777512321, Int.ofNat 29233179075, Int.negSucc 41933415327, Int.negSucc 7047464167, Int.ofNat 43844098643, Int.negSucc 40217678822, Int.negSucc 27238333915, Int.ofNat 57474755923,
    Int.ofNat 4663535982, Int.negSucc 37869517334, Int.ofNat 19132753376, Int.ofNat 37150018386, Int.negSucc 20560624324, Int.negSucc 57593252950, Int.negSucc 172327349, Int.ofNat 70410119828,
    Int.ofNat 37327437489, Int.negSucc 40211526105, Int.negSucc 51977261054, Int.negSucc 4933933470, Int.ofNat 41618170026, Int.ofNat 49167362638, Int.ofNat 20748934877, Int.negSucc 10341481338,
    Int.negSucc 25754619735, Int.negSucc 26099833854, Int.negSucc 18491805522, Int.negSucc 10613849084, Int.negSucc 5094991687, Int.negSucc 2115184754, Int.negSucc 771538980, Int.negSucc 248210959
],
  [
    Int.negSucc 54841266170003303, Int.ofNat 103622777123029134, Int.negSucc 86746554899932448, Int.ofNat 62631795550905491, Int.negSucc 36210699122661811, Int.ofNat 12485297923796067, Int.ofNat 4763813624860897, Int.negSucc 13867266403249907,
    Int.ofNat 15452705250628961, Int.negSucc 11878776014516109, Int.ofNat 6176768275779985, Int.negSucc 953213400342498, Int.negSucc 2316063424256098, Int.ofNat 3400235112467680, Int.negSucc 2931171126946554, Int.ofNat 1821050526580533,
    Int.negSucc 788177564807164, Int.ofNat 157925610678268, Int.ofNat 79858104081186, Int.negSucc 91236920583847, Int.ofNat 36879467446667, Int.ofNat 384525065461, Int.negSucc 7831399621775, Int.ofNat 2183066575252,
    Int.ofNat 1964485458992, Int.negSucc 1590072374458, Int.negSucc 205205947149, Int.ofNat 798411122321, Int.negSucc 279191413613, Int.negSucc 235093436292, Int.ofNat 223474042566, Int.ofNat 36295218695,
    Int.negSucc 117898125152, Int.ofNat 28277511865, Int.ofNat 84248700554, Int.negSucc 47330504915, Int.negSucc 29104440474, Int.ofNat 67287528119, Int.negSucc 22854114042, Int.negSucc 48942856284,
    Int.ofNat 56946129287, Int.negSucc 34061743588, Int.negSucc 31283028441, Int.ofNat 56435074580, Int.negSucc 45664095770, Int.ofNat 8916111132, Int.ofNat 48397666949, Int.negSucc 49451030158,
    Int.ofNat 26604695108, Int.ofNat 31685802439, Int.negSucc 51250280637, Int.ofNat 9545278638, Int.ofNat 26923163598, Int.negSucc 35458798718, Int.negSucc 17161472669, Int.ofNat 42083618494,
    Int.ofNat 17041123192, Int.negSucc 40049825155, Int.ofNat 8510411877, Int.ofNat 52212157551, Int.negSucc 27736391930, Int.negSucc 65958391820, Int.ofNat 14365798916, Int.ofNat 68474665283,
    Int.ofNat 29724630823, Int.negSucc 37175008186, Int.negSucc 52884058332, Int.negSucc 3717290273, Int.ofNat 44974856639, Int.ofNat 47416215108, Int.ofNat 19449762148, Int.negSucc 11179929380,
    Int.negSucc 26461996361, Int.negSucc 25702749081, Int.negSucc 18217385707, Int.negSucc 10275540579, Int.negSucc 4905057944, Int.negSucc 2020819582, Int.negSucc 728691432, Int.negSucc 234044870
],
  [
    Int.ofNat 43493758399339497, Int.negSucc 79580520553581935, Int.ofNat 59524305738499412, Int.negSucc 32519819503250213, Int.ofNat 5758963355173044, Int.ofNat 14525603142695345, Int.negSucc 24940256098859914, Int.ofNat 25571535941530851,
    Int.negSucc 19293622671900911, Int.ofNat 10210746029257576, Int.negSucc 1991654052728337, Int.negSucc 3230641876901662, Int.ofNat 5093130932384527, Int.negSucc 4504425978277007, Int.ofNat 2829252156343075, Int.negSucc 1192377652740502,
    Int.ofNat 152879623178163, Int.ofNat 251260911949802, Int.negSucc 257557520785155, Int.ofNat 130567722233962, Int.negSucc 27825627903516, Int.negSucc 11029023842483, Int.ofNat 9785542796895, Int.negSucc 258890750286,
    Int.negSucc 3156631492802, Int.ofNat 1325192456139, Int.ofNat 690025999864, Int.negSucc 827322689655, Int.ofNat 2031085657, Int.ofNat 409383520515, Int.negSucc 174310612841, Int.negSucc 158612667694,
    Int.ofNat 228597517448, Int.negSucc 56600482215, Int.negSucc 57194175532, Int.ofNat 73593875983, Int.negSucc 21993525042, Int.ofNat 17648259117, Int.negSucc 40317428242, Int.ofNat 23420198493,
    Int.ofNat 15114648090, Int.negSucc 70146701936, Int.ofNat 50672264792, Int.negSucc 763768369, Int.negSucc 47325597944, Int.ofNat 49781998186, Int.ofNat 7355043915, Int.negSucc 30430298799,
    Int.ofNat 28982924502, Int.ofNat 21622712259, Int.negSucc 42879938689, Int.negSucc 1603574320, Int.ofNat 40011126560, Int.negSucc 41923911438, Int.negSucc 23244632206, Int.ofNat 60718493742,
    Int.negSucc 457243480, Int.negSucc 40328946713, Int.ofNat 26954783868, Int.ofNat 34977142285, Int.negSucc 30039553866, Int.negSucc 53634110591, Int.ofNat 8744888638, Int.ofNat 70373288776,
    Int.ofNat 31284071793, Int.negSucc 45165926705, Int.negSucc 50296290404, Int.ofNat 1167866268, Int.ofNat 44579446151, Int.ofNat 47567266727, Int.ofNat 17484488442, Int.negSucc 12954733551,
    Int.negSucc 26552332661, Int.negSucc 25629528141, Int.negSucc 17667495565, Int.negSucc 9899886230, Int.negSucc 4664012383, Int.negSucc 1898965047, Int.negSucc 680463893, Int.negSucc 215020926
],
  [
    Int.negSucc 11544916570686186, Int.ofNat 17247148964160334, Int.negSucc 1947268414493700, Int.negSucc 17091585552844343, Int.ofNat 33090874121536845, Int.negSucc 40944503919961392, Int.ofNat 39014760604892306, Int.negSucc 29289680167685460,
    Int.ofNat 16039249748440047, Int.negSucc 3782244836769572, Int.negSucc 4433986582524693, Int.ofNat 7766514559928280, Int.negSucc 7238377668385956, Int.ofNat 4754399036461390, Int.negSucc 2080406012127905, Int.ofNat 238963106978054,
    Int.ofNat 559240914228450, Int.negSucc 617804420300341, Int.ofNat 371394983863180, Int.negSucc 128681561870874, Int.ofNat 3802357000088, Int.ofNat 22392267016354, Int.negSucc 9242523358033, Int.negSucc 2906794182390,
    Int.ofNat 4145510586698, Int.negSucc 616708328726, Int.negSucc 1415028966871, Int.ofNat 896906654008, Int.ofNat 189668421218, Int.negSucc 460845587186, Int.ofNat 86719355143, Int.ofNat 218436229347,
    Int.negSucc 130883371283, Int.negSucc 67099648758, Int.ofNat 147232120395, Int.negSucc 38565881448, Int.negSucc 59621803958, Int.ofNat 70438435434, Int.negSucc 10028425717, Int.negSucc 49442009405,
    Int.ofNat 37346771856, Int.negSucc 15275327739, Int.negSucc 29583393740, Int.ofNat 39347757647, Int.negSucc 29651837929, Int.ofNat 8942353051, Int.ofNat 39523174872, Int.negSucc 43748471665,
    Int.ofNat 28976961347, Int.ofNat 25730103819, Int.negSucc 54419343092, Int.ofNat 18451716718, Int.ofNat 23507400013, Int.negSucc 43408952167, Int.negSucc 5442550624, Int.ofNat 43191373765,
    Int.ofNat 6935385267, Int.negSucc 35153904017, Int.ofNat 13250837973, Int.ofNat 46745941486, Int.negSucc 33027115144, Int.negSucc 64032071433, Int.ofNat 23954124340, Int.ofNat 71389458156,
    Int.ofNat 19983866623, Int.negSucc 43563811288, Int.negSucc 48832060625, Int.ofNat 3058987066, Int.ofNat 48363535204, Int.ofNat 45550441024, Int.ofNat 15015345223, Int.negSucc 14228032128,
    Int.negSucc 27325633804, Int.negSucc 25103974595, Int.negSucc 17140891921, Int.negSucc 9416731668, Int.negSucc 4378541326, Int.negSucc 1763917335, Int.negSucc 621510252, Int.negSucc 195047477
],
  [
    Int.negSucc 21123012063248016, Int.ofNat 44940216452719239, Int.negSucc 51339149455792264, Int.ofNat 57272104340135738, Int.negSucc 58239794385534888, Int.ofNat 51689470499924081, Int.negSucc 38229953502012399, Int.ofNat 21245086522062148,
    Int.negSucc 5241556211297234, Int.negSucc 6119649575162615, Int.ofNat 11326677220801143, Int.negSucc 11158696897224931, Int.ofNat 7833783087366917, Int.negSucc 3777798633836828, Int.ofNat 667068598364617, Int.ofNat 907845656984299,
    Int.negSucc 1208465007869172, Int.ofNat 853069173021932, Int.negSucc 385700664448099, Int.ofNat 80948110020196, Int.ofNat 29807973438302, Int.negSucc 30221026731719, Int.ofNat 5105171259406, Int.ofNat 6654776114067,
    Int.negSucc 4405701045452, Int.negSucc 589657465765, Int.ofNat 1976204569431, Int.negSucc 611710737646, Int.negSucc 629594493734, Int.ofNat 585962903943, Int.ofNat 45210340011, Int.negSucc 337901632018,
    Int.ofNat 191873313429, Int.ofNat 63129456282, Int.negSucc 98986012903, Int.ofNat 27481399130, Int.ofNat 23502942629, Int.ofNat 21898920312, Int.negSucc 74618783841, Int.ofNat 38107933367,
    Int.ofNat 31336484771, Int.negSucc 96891183453, Int.ofNat 64684376090, Int.ofNat 7196326231, Int.negSucc 63580009557, Int.ofNat 65376815313, Int.ofNat 1236384666, Int.negSucc 35862899257,
    Int.ofNat 41080701443, Int.ofNat 9798296924, Int.negSucc 42587953354, Int.ofNat 6687075105, Int.ofNat 31997928017, Int.negSucc 42571355905, Int.negSucc 16134444952, Int.ofNat 62843376765,
    Int.negSucc 7362339596, Int.negSucc 42525634897, Int.ofNat 37292345265, Int.ofNat 31088730845, Int.negSucc 43580349019, Int.negSucc 46478358086, Int.ofNat 22446568127, Int.ofNat 68448415404,
    Int.ofNat 21230621179, Int.negSucc 51208399597, Int.negSucc 46595337197, Int.ofNat 10210575749, Int.ofNat 48294264344, Int.ofNat 44479168916, Int.ofNat 12482658037, Int.negSucc 16562041192,
    Int.negSucc 27450233769, Int.negSucc 24764843152, Int.negSucc 16409810052, Int.negSucc 8874023315, Int.negSucc 4064563408, Int.negSucc 1607381431, Int.negSucc 560492952, Int.negSucc 172395682
]
]

private def c2_LHA_5_r2_e0_p1 : List (List Int) := [
  [
    Int.ofNat 37322980372156385, Int.negSucc 74305767042117341, Int.ofNat 72396902036952279, Int.negSucc 66888324982159716, Int.ofNat 56108216222925153, Int.negSucc 40168739380198686, Int.ofNat 21424299164458822, Int.negSucc 3673284456293897,
    Int.negSucc 9435405727565963, Int.ofNat 15901449190090986, Int.negSucc 16009176015355099, Int.ofNat 11879559716907900, Int.negSucc 6313479115887483, Int.ofNat 1601321105042123, Int.ofNat 1146632880075719, Int.negSucc 1981662483952649,
    Int.ofNat 1625457451020104, Int.negSucc 887678263987634, Int.ofNat 292240671311315, Int.negSucc 845846037331, Int.negSucc 60530441820689, Int.ofNat 29067754704552, Int.ofNat 3097444396389, Int.negSucc 10218148382187,
    Int.ofNat 3456870165584, Int.ofNat 2228243479226, Int.negSucc 2416913354183, Int.ofNat 206372273670, Int.ofNat 921030712279, Int.negSucc 469021752007, Int.negSucc 265951837876, Int.ofNat 400476489001,
    Int.negSucc 38516376142, Int.negSucc 215202228234, Int.ofNat 184832321863, Int.ofNat 5993510332, Int.negSucc 91219334022, Int.ofNat 51674073684, Int.ofNat 11911610938, Int.negSucc 36321586927,
    Int.negSucc 1604052979, Int.ofNat 9813844084, Int.negSucc 17266564457, Int.ofNat 7516562903, Int.negSucc 6274315187, Int.ofNat 12556562986, Int.ofNat 22307663684, Int.negSucc 32655797450,
    Int.ofNat 31726735383, Int.ofNat 15384503632, Int.negSucc 55936962629, Int.ofNat 29500690165, Int.ofNat 17994237162, Int.negSucc 52757898963, Int.ofNat 11082808250, Int.ofNat 43467700239,
    Int.negSucc 8207348654, Int.negSucc 26135904563, Int.ofNat 20127313705, Int.ofNat 35746703436, Int.negSucc 39060099593, Int.negSucc 57857962714, Int.ofNat 36002797042, Int.ofNat 72844825747,
    Int.ofNat 6099491186, Int.negSucc 51162681524, Int.negSucc 41556259369, Int.ofNat 12599781935, Int.ofNat 51804687822, Int.ofNat 42069933031, Int.ofNat 8771146392, Int.negSucc 18101964340,
    Int.negSucc 28094428920, Int.negSucc 24061165074, Int.negSucc 15620702120, Int.negSucc 8274944900, Int.negSucc 3709606001, Int.negSucc 1447478626, Int.negSucc 493734587, Int.negSucc 149823929
],
  [
    Int.negSucc 31879514943440830, Int.ofNat 61692852116975093, Int.negSucc 55309166975179435, Int.ofNat 44401496467884489, Int.negSucc 29512019642828364, Int.ofNat 12494464315148966, Int.ofNat 3659306346416334, Int.negSucc 15772303515605427,
    Int.ofNat 21731122543973198, Int.negSucc 21331624935080060, Int.ofNat 16258737734529384, Int.negSucc 9244114118331534, Int.ofNat 2890654707663162, Int.ofNat 1232257838325132, Int.negSucc 2855183619269449, Int.ofNat 2665552547988118,
    Int.negSucc 1679856602416393, Int.ofNat 707509783953186, Int.negSucc 120503830588327, Int.negSucc 82776457964379, Int.ofNat 74251151567353, Int.negSucc 16685363806569, Int.negSucc 13249265163469, Int.ofNat 11625678057064,
    Int.negSucc 860772071265, Int.negSucc 4017513993263, Int.ofNat 2273121245923, Int.ofNat 612405206364, Int.negSucc 1321403369852, Int.ofNat 365379967077, Int.ofNat 473958098142, Int.negSucc 425525859539,
    Int.ofNat 1540008122, Int.ofNat 219261803154, Int.negSucc 84325234837, Int.negSucc 67064597501, Int.ofNat 65590200395, Int.ofNat 49837556275, Int.negSucc 114840580160, Int.ofNat 38169322078,
    Int.ofNat 60417914061, Int.negSucc 120538288335, Int.ofNat 66744916509, Int.ofNat 23430868173, Int.negSucc 77992920134, Int.ofNat 76121187049, Int.negSucc 3599180912, Int.negSucc 40065412920,
    Int.ofNat 53046133383, Int.negSucc 6202739845, Int.negSucc 38902766861, Int.ofNat 17459593547, Int.ofNat 17590362248, Int.negSucc 39844995863, Int.negSucc 4909455885, Int.ofNat 60367436110,
    Int.negSucc 14695436266, Int.negSucc 42369247151, Int.ofNat 47633622403, Int.ofNat 24835038634, Int.negSucc 59344773386, Int.negSucc 35083162335, Int.ofNat 40492826669, Int.ofNat 62605342506,
    Int.ofNat 6458614499, Int.negSucc 56468875596, Int.negSucc 39592713858, Int.ofNat 21708379894, Int.ofNat 51777272298, Int.ofNat 39232553566, Int.ofNat 5758366339, Int.negSucc 20735820651,
    Int.negSucc 28109905575, Int.negSucc 23362363858, Int.negSucc 14721609305, Int.negSucc 7598858817, Int.negSucc 3351300736, Int.negSucc 1274894615, Int.negSucc 428155710, Int.negSucc 127015190
],
  [
    Int.ofNat 12261911211934348, Int.negSucc 22303184540874386, Int.ofNat 15871188520738113, Int.negSucc 6034159568134852, Int.negSucc 5627864098188373, Int.ofNat 16811434901212963, Int.negSucc 24998209657338313, Int.ofNat 28301280971572984,
    Int.negSucc 26229344316592913, Int.ofNat 19920064537901530, Int.negSucc 11669048343562974, Int.ofNat 3982163122342786, Int.ofNat 1364320037441789, Int.negSucc 3811627620780122, Int.ofNat 3901175238685961, Int.negSucc 2732366563947051,
    Int.ofNat 1351690414280186, Int.negSucc 373824153723644, Int.negSucc 67124801077541, Int.ofNat 135413039296338, Int.negSucc 61458312611176, Int.negSucc 4925477924819, Int.ofNat 21820476138772, Int.negSucc 9693358529254,
    Int.negSucc 2975857869992, Int.ofNat 5264997948065, Int.negSucc 1477441816930, Int.negSucc 1483656177470, Int.ofNat 1355767782231, Int.ofNat 84138316887, Int.negSucc 755451948643, Int.ofNat 387064178842,
    Int.ofNat 218633354359, Int.negSucc 349977349153, Int.ofNat 131498195662, Int.ofNat 88162157281, Int.negSucc 91951439531, Int.negSucc 5518378245, Int.ofNat 32853092357, Int.ofNat 6129211407,
    Int.negSucc 62288684446, Int.ofNat 32330032969, Int.ofNat 14568385524, Int.negSucc 40588505120, Int.ofNat 20915486056, Int.ofNat 22790218901, Int.negSucc 4994869057, Int.negSucc 14998248790,
    Int.ofNat 33821904241, Int.ofNat 97073289, Int.negSucc 52913416329, Int.ofNat 39952675441, Int.ofNat 10308417968, Int.negSucc 60642337943, Int.ofNat 30889365742, Int.ofNat 41709260855,
    Int.negSucc 27920538881, Int.negSucc 11877674358, Int.ofNat 28841573013, Int.ofNat 16846228681, Int.negSucc 44202586438, Int.negSucc 44272563760, Int.ofNat 48469515398, Int.ofNat 69963053206,
    Int.negSucc 11297169820, Int.negSucc 58119183025, Int.negSucc 29951158478, Int.ofNat 24493417968, Int.ofNat 53932456255, Int.ofNat 36281420128, Int.ofNat 911337749, Int.negSucc 22332998210,
    Int.negSucc 28378921519, Int.negSucc 22433520392, Int.negSucc 13685408385, Int.negSucc 6922365952, Int.negSucc 2961922543, Int.negSucc 1107984271, Int.negSucc 362451609, Int.negSucc 105088208
],
  [
    Int.ofNat 8281633376771128, Int.negSucc 17889800025086492, Int.ofNat 21530761294739746, Int.negSucc 26490135662601300, Int.ofNat 31235381163520611, Int.negSucc 34026348613601031, Int.ofNat 33457509189534317, Int.negSucc 29028004896521693,
    Int.ofNat 21441567117227267, Int.negSucc 12418665035359624, Int.ofNat 4056927159021459, Int.ofNat 1964408655881093, Int.negSucc 4947204655757666, Int.ofNat 5255875840933915, Int.negSucc 3942709599132001, Int.ofNat 2173475499073249,
    Int.negSucc 763613040665349, Int.ofNat 9411838729757, Int.ofNat 198823818904933, Int.negSucc 133752646962498, Int.ofNat 24429275549327, Int.ofNat 27596599413415, Int.negSucc 24061312894020, Int.ofNat 3550813014618,
    Int.ofNat 7213471999640, Int.negSucc 5392119537254, Int.negSucc 96959590708, Int.ofNat 2391659904341, Int.negSucc 1210799813959, Int.negSucc 493315456840, Int.ofNat 863622804528, Int.negSucc 188384723158,
    Int.negSucc 347770831955, Int.ofNat 304176054698, Int.ofNat 43388990350, Int.negSucc 185193887459, Int.ofNat 63675954220, Int.ofNat 105121997566, Int.negSucc 134866861246, Int.ofNat 4834123972,
    Int.ofNat 96566249375, Int.negSucc 121199750652, Int.ofNat 43234950648, Int.ofNat 46231643470, Int.negSucc 79757982395, Int.ofNat 72779442411, Int.negSucc 5539386093, Int.negSucc 38996429226,
    Int.ofNat 60054088014, Int.negSucc 25398569263, Int.negSucc 29372107344, Int.ofNat 29505357490, Int.negSucc 4819623606, Int.negSucc 31085238386, Int.ofNat 10979672596, Int.ofNat 48940479240,
    Int.negSucc 20184920208, Int.negSucc 36925447528, Int.ofNat 53636556539, Int.ofNat 15611565587, Int.negSucc 73396491952, Int.negSucc 18863742919, Int.ofNat 60898686141, Int.ofNat 50729857352,
    Int.negSucc 13043136108, Int.negSucc 58337058742, Int.negSucc 27953016948, Int.ofNat 34496529703, Int.ofNat 53618054057, Int.ofNat 31232899060, Int.negSucc 2446190667, Int.negSucc 24858857588,
    Int.negSucc 28132608666, Int.negSucc 21308706971, Int.negSucc 12647028186, Int.negSucc 6165826928, Int.negSucc 2591748509, Int.negSucc 939332599, Int.negSucc 300273404, Int.negSucc 85115648
],
  [
    Int.negSucc 19409282135044061, Int.ofNat 39015696967381797, Int.negSucc 39360141196942011, Int.ofNat 39178794180694939, Int.negSucc 37581316201503959, Int.ofNat 33798733085925965, Int.negSucc 27564955960757586, Int.ofNat 19375337095206964,
    Int.negSucc 10454647585984265, Int.ofNat 2387880666936624, Int.ofNat 3448339387430941, Int.negSucc 6385383865352262, Int.ofNat 6648303528573260, Int.negSucc 5151735047180788, Int.ofNat 3040454462060629, Int.negSucc 1226703162902325,
    Int.ofNat 139079213022190, Int.ofNat 252503519536482, Int.negSucc 227276844522315, Int.ofNat 78929432290774, Int.ofNat 22020778482877, Int.negSucc 41225439362454, Int.ofNat 17566143768166, Int.ofNat 4995872280366,
    Int.negSucc 9912184537840, Int.ofNat 3670026107791, Int.ofNat 2149080026214, Int.negSucc 2813547774949, Int.ofNat 512680159019, Int.ofNat 1146009390598, Int.negSucc 932266602970, Int.negSucc 36204567563,
    Int.ofNat 545361556386, Int.negSucc 316415799504, Int.negSucc 52956727995, Int.ofNat 155788500088, Int.negSucc 16685365565, Int.negSucc 94837224904, Int.ofNat 23968158279, Int.ofNat 88718802750,
    Int.negSucc 130351997296, Int.ofNat 34253398823, Int.ofNat 70290491544, Int.negSucc 96384426737, Int.ofNat 42884687033, Int.ofNat 40741518197, Int.negSucc 39606982766, Int.ofNat 8113036642,
    Int.ofNat 33043787491, Int.negSucc 18538367281, Int.negSucc 42093125038, Int.ofNat 44840760783, Int.ofNat 1325283228, Int.negSucc 62330018357, Int.ofNat 49842329866, Int.ofNat 36713231265,
    Int.negSucc 49443082406, Int.ofNat 7182328264, Int.ofNat 38165523097, Int.negSucc 10909857880, Int.negSucc 46213748441, Int.negSucc 20400326560, Int.ofNat 58115974570, Int.ofNat 59216283852,
    Int.negSucc 30257030449, Int.negSucc 61586453232, Int.negSucc 13446666445, Int.ofNat 37582960468, Int.ofNat 53075916433, Int.ofNat 27614973137, Int.negSucc 8035974454, Int.negSucc 26264177462,
    Int.negSucc 27777091932, Int.negSucc 20130073390, Int.negSucc 11417895578, Int.negSucc 5459734791, Int.negSucc 2207693624, Int.negSucc 782599018, Int.negSucc 243197146, Int.negSucc 66414877
],
  [
    Int.ofNat 18563908502554322, Int.negSucc 36574236170468343, Int.ofNat 34820544711381251, Int.negSucc 31646114868596647, Int.ofNat 26863102331337703, Int.negSucc 20526854120346051, Int.ofNat 13104137041527987, Int.negSucc 5491405570301005,
    Int.negSucc 1176071482868097, Int.ofNat 5879344510309683, Int.negSucc 8082630772707290, Int.ofNat 7928157069672404, Int.negSucc 6151845939659353, Int.ofNat 3760822705918616, Int.negSucc 1639030888434287, Int.ofNat 272684587839643,
    Int.ofNat 298313802359495, Int.negSucc 330931137611295, Int.ofNat 154080973954332, Int.ofNat 1516416122615, Int.negSucc 56475858931367, Int.ofNat 38048173435586, Int.negSucc 3424290188473, Int.negSucc 13071914275067,
    Int.ofNat 9705410094062, Int.negSucc 449462759811, Int.negSucc 3971507051533, Int.ofNat 2521121853448, Int.ofNat 440305292835, Int.negSucc 1487603141620, Int.ofNat 629788321546, Int.ofNat 463762400886,
    Int.negSucc 634409603877, Int.ofNat 153446642204, Int.ofNat 264460280864, Int.negSucc 233551734542, Int.negSucc 21450552375, Int.ofNat 155064294367, Int.negSucc 89577989706, Int.negSucc 69853695991,
    Int.ofNat 115419837292, Int.negSucc 72512400223, Int.negSucc 13058055158, Int.ofNat 65139081619, Int.negSucc 55179108973, Int.ofNat 47490237685, Int.negSucc 4447467527, Int.negSucc 28056762437,
    Int.ofNat 56447003693, Int.negSucc 44947655558, Int.negSucc 12733039988, Int.ofNat 40498922047, Int.negSucc 34281221318, Int.negSucc 14516151022, Int.ofNat 30690031090, Int.ofNat 24802758147,
    Int.negSucc 20850966088, Int.negSucc 23053403852, Int.ofNat 49315566993, Int.ofNat 3244584101, Int.negSucc 79187482913, Int.ofNat 1513826111, Int.ofNat 79170806615, Int.ofNat 31504130075,
    Int.negSucc 35663037089, Int.negSucc 53801543556, Int.negSucc 10858444397, Int.ofNat 46489140747, Int.ofNat 52089003559, Int.ofNat 20260258677, Int.negSucc 11518114523, Int.negSucc 28160054494,
    Int.negSucc 27133815210, Int.negSucc 18577560036, Int.negSucc 10290984206, Int.negSucc 4691319126, Int.negSucc 1858244423, Int.negSucc 635455446, Int.negSucc 190648850, Int.negSucc 51144343
],
  [
    Int.negSucc 10088592285053678, Int.ofNat 19440974805187354, Int.negSucc 17256040827259369, Int.ofNat 13722400596426589, Int.negSucc 9086792761058642, Int.ofNat 3810128310845800, Int.ofNat 1428236821035682, Int.negSucc 5834051833733532,
    Int.ofNat 8704051066308087, Int.negSucc 9661125917641730, Int.ofNat 8805643916749725, Int.negSucc 6691805623212972, Int.ofNat 4121899471419381, Int.negSucc 1849522605587644, Int.ofNat 332591256645592, Int.ofNat 354600943777288,
    Int.negSucc 434056795595546, Int.ofNat 237012599956249, Int.negSucc 30036733317715, Int.negSucc 67156568022901, Int.ofNat 62412963673376, Int.negSucc 18642680978021, Int.negSucc 12491188022750, Int.ofNat 16468781856549,
    Int.negSucc 5648705410793, Int.negSucc 3624747863000, Int.ofNat 4880122559173, Int.negSucc 1322084750649, Int.negSucc 1587247130272, Int.ofNat 1683688386414, Int.negSucc 221273318144, Int.negSucc 734960117510,
    Int.ofNat 599914572904, Int.ofNat 16212923844, Int.negSucc 280608312007, Int.ofNat 101181584924, Int.ofNat 142989514082, Int.negSucc 158471288202, Int.negSucc 51050596440, Int.ofNat 193469388526,
    Int.negSucc 165114117775, Int.negSucc 4473539826, Int.ofNat 138252656032, Int.negSucc 136016483561, Int.ofNat 46971758593, Int.ofNat 61649269866, Int.negSucc 71493929567, Int.ofNat 32315520278,
    Int.ofNat 25616747919, Int.negSucc 35622477911, Int.negSucc 20863742490, Int.ofNat 37296763919, Int.negSucc 6695611241, Int.negSucc 51667312385, Int.ofNat 60501239413, Int.ofNat 27874343349,
    Int.negSucc 66541790115, Int.ofNat 27451093776, Int.ofNat 45403026156, Int.negSucc 44766854117, Int.negSucc 42566520268, Int.ofNat 14380186483, Int.ofNat 60741385871, Int.ofNat 37493171969,
    Int.negSucc 47060716012, Int.negSucc 57934609931, Int.ofNat 7260778139, Int.ofNat 49665165589, Int.ofNat 47592434436, Int.ofNat 15939346085, Int.negSucc 17114836899, Int.negSucc 29100615794,
    Int.negSucc 25975467788, Int.negSucc 17166003969, Int.negSucc 8966086892, Int.negSucc 4009301547, Int.negSucc 1517111065, Int.negSucc 502634623, Int.negSucc 146945021, Int.negSucc 37116684
],
  [
    Int.ofNat 691952233294417, Int.negSucc 869625390282832, Int.negSucc 604134412776953, Int.ofNat 2826749526501145, Int.negSucc 5444659935283783, Int.ofNat 7985322705473770, Int.negSucc 9928609001623521, Int.ofNat 10828656413829927,
    Int.negSucc 10454408921572290, Int.ofNat 8888926792505177, Int.negSucc 6527379789147671, Int.ofNat 3953965310862210, Int.negSucc 1739922474227601, Int.ofNat 252006986871162, Int.ofNat 440560590089771, Int.negSucc 525391818446082,
    Int.ofNat 308498944556803, Int.negSucc 60763336071915, Int.negSucc 75001741410285, Int.ofNat 87605756448817, Int.negSucc 38563574450423, Int.negSucc 7722368307283, Int.ofNat 22688991147475, Int.negSucc 13232056782998,
    Int.negSucc 805299350075, Int.ofNat 6597687763075, Int.negSucc 4003051044322, Int.negSucc 602518845269, Int.ofNat 2432443193382, Int.negSucc 1240337188248, Int.negSucc 509982998239, Int.ofNat 1070499991500,
    Int.negSucc 453218666765, Int.negSucc 252557979834, Int.ofNat 393010376501, Int.negSucc 95429465308, Int.negSucc 159775452855, Int.ofNat 117938062914, Int.ofNat 53337982556, Int.negSucc 155398612435,
    Int.ofNat 75155748369, Int.ofNat 39599096908, Int.negSucc 88670847596, Int.ofNat 61174252226, Int.ofNat 3306550699, Int.ofNat 622361015, Int.negSucc 1833786928, Int.negSucc 5718952095,
    Int.ofNat 38420695551, Int.negSucc 59034317995, Int.ofNat 8420528638, Int.ofNat 47139856024, Int.negSucc 64618827260, Int.ofNat 8549591850, Int.ofNat 50863561285, Int.negSucc 12251761375,
    Int.negSucc 14120520657, Int.ofNat 908894513, Int.ofNat 28841971470, Int.negSucc 11399772124, Int.negSucc 68394102535, Int.ofNat 23289346943, Int.ofNat 87941821603, Int.ofNat 5686961756,
    Int.negSucc 57220051715, Int.negSucc 40338348018, Int.ofNat 11123275327, Int.ofNat 54710580701, Int.ofNat 45504340300, Int.ofNat 6806980119, Int.negSucc 20391297598, Int.negSucc 29834853790,
    Int.negSucc 24851979481, Int.negSucc 15277866642, Int.negSucc 7824070903, Int.negSucc 3302718840, Int.negSucc 1216322139, Int.negSucc 388619354, Int.negSucc 107484278, Int.negSucc 27018476
]
]

private def c2_LHA_5_r2_e0_p2 : List (List Int) := [
  [
    Int.ofNat 4960272035008732, Int.negSucc 10097389387826947, Int.ofNat 10568905274225685, Int.negSucc 11166524965171146, Int.ofNat 11640377293315778, Int.negSucc 11711608613815937, Int.ofNat 11147482439881724, Int.negSucc 9843715750812897,
    Int.ofNat 7883933876011957, Int.negSucc 5542577847111092, Int.ofNat 3214570945318745, Int.negSucc 1289373932636721, Int.ofNat 19838176427003, Int.ofNat 553656362461251, Int.negSucc 588769846402167, Int.ofNat 347383282885529,
    Int.negSucc 75153984773282, Int.negSucc 85140505457343, Int.ofNat 111251887413723, Int.negSucc 59306080336366, Int.negSucc 227794033275, Int.ofNat 27427245408503, Int.negSucc 21863832938791, Int.ofNat 4152560277289,
    Int.ofNat 7197838465970, Int.negSucc 7243468925823, Int.ofNat 1632101733773, Int.ofNat 2501263423641, Int.negSucc 2548315127456, Int.ofNat 425347967240, Int.ofNat 1102863479139, Int.negSucc 968030873052,
    Int.ofNat 62358698176, Int.ofNat 485637763715, Int.negSucc 302727559807, Int.negSucc 132306442324, Int.ofNat 282380889587, Int.negSucc 97364150538, Int.negSucc 188654937337, Int.ofNat 249944009473,
    Int.negSucc 111182396828, Int.negSucc 84327902225, Int.ofNat 181368882198, Int.negSucc 125424056353, Int.ofNat 24868474720, Int.ofNat 72466049911, Int.negSucc 84603257000, Int.ofNat 50541763701,
    Int.ofNat 7471392917, Int.negSucc 43663347023, Int.ofNat 10917427445, Int.ofNat 11353006644, Int.negSucc 10472951815, Int.negSucc 23388201008, Int.ofNat 53313262421, Int.ofNat 15996050236,
    Int.negSucc 69610302515, Int.ofNat 41079716210, Int.ofNat 46294346009, Int.negSucc 75874723104, Int.negSucc 31294276765, Int.ofNat 55627248701, Int.ofNat 52274091018, Int.ofNat 4198954612,
    Int.negSucc 56393797028, Int.negSucc 43710533827, Int.ofNat 29515118130, Int.ofNat 57479674464, Int.ofNat 36458079124, Int.ofNat 1921251691, Int.negSucc 24981494496, Int.negSucc 30053409621,
    Int.negSucc 22867557016, Int.negSucc 13704485186, Int.negSucc 6532466462, Int.negSucc 2697092954, Int.negSucc 945714114, Int.negSucc 287736112, Int.negSucc 78348730, Int.negSucc 17858304
],
  [
    Int.negSucc 5960557920186070, Int.ofNat 11858334963150170, Int.negSucc 11642108504199853, Int.ofNat 11198230757910870, Int.negSucc 10433429369994383, Int.ofNat 9276159742708455, Int.negSucc 7721046189129915, Int.ofNat 5860959693042322,
    Int.negSucc 3888900523228135, Int.ofNat 2059182947770101, Int.negSucc 614806237410413, Int.negSucc 292653167193917, Int.ofNat 654147027497347, Int.negSucc 598831480227937, Int.ofNat 334048434049766, Int.negSucc 59333716872356,
    Int.negSucc 103410469302367, Int.ofNat 131971547202844, Int.negSucc 76492999789120, Int.ofNat 6859466280129, Int.ofNat 31070822810097, Int.negSucc 30472139599673, Int.ofNat 10570486704851, Int.ofNat 6263658140400,
    Int.negSucc 10156679593834, Int.ofNat 4640966899225, Int.ofNat 1739491220465, Int.negSucc 3721058401525, Int.ofNat 1814224777689, Int.ofNat 737867700906, Int.negSucc 1545310454474, Int.ofNat 758606855567,
    Int.ofNat 277760808785, Int.negSucc 551051297886, Int.ofNat 170857497851, Int.ofNat 201139762761, Int.negSucc 199690040708, Int.negSucc 78953425073, Int.ofNat 245614040962, Int.negSucc 170271133125,
    Int.negSucc 52592336778, Int.ofNat 184814420281, Int.negSucc 141229512946, Int.ofNat 18655700577, Int.ofNat 82600864788, Int.negSucc 53149622719, Int.ofNat 1243122045, Int.ofNat 21349098169,
    Int.ofNat 7651425449, Int.negSucc 58369362145, Int.ofNat 25073687676, Int.ofNat 45903467612, Int.negSucc 82588875698, Int.ofNat 31234991447, Int.ofNat 65057340610, Int.negSucc 54909427373,
    Int.negSucc 147159973, Int.ofNat 32400516198, Int.negSucc 9300155301, Int.negSucc 25720913700, Int.negSucc 34313326243, Int.ofNat 41212205878, Int.ofNat 78333077873, Int.negSucc 22600095859,
    Int.negSucc 70680965079, Int.negSucc 17373837409, Int.ofNat 35094973867, Int.ofNat 55841821774, Int.ofNat 32886583918, Int.negSucc 7682341168, Int.negSucc 27618281672, Int.negSucc 29255476995,
    Int.negSucc 21269202261, Int.negSucc 11669696938, Int.negSucc 5463397588, Int.negSucc 2115150465, Int.negSucc 711976207, Int.negSucc 210414727, Int.negSucc 52358326, Int.negSucc 12204796
],
  [
    Int.ofNat 4110283454059671, Int.negSucc 8077799627035472, Int.ofNat 7647424688413399, Int.negSucc 6928571295897586, Int.ofNat 5935763477197542, Int.negSucc 4716550760240703, Int.ofNat 3364051635897318, Int.negSucc 2015248525998788,
    Int.ofNat 829061370246189, Int.ofNat 53083018104074, Int.negSucc 551501741642188, Int.ofNat 677259748597912, Int.negSucc 529710925976511, Int.ofNat 259041366137735, Int.negSucc 9624579878973, Int.negSucc 130009641081871,
    Int.ofNat 146482799599046, Int.negSucc 84898769082485, Int.ofNat 9159752470657, Int.ofNat 35332503783950, Int.negSucc 38410642276967, Int.ofNat 17150986535313, Int.ofNat 4442129792612, Int.negSucc 12611151268062,
    Int.ofNat 8209682026901, Int.negSucc 60947114995, Int.negSucc 4277573999150, Int.ofNat 3347171539585, Int.negSucc 175741783273, Int.negSucc 1749545028122, Int.ofNat 1453945008023, Int.negSucc 101050284725,
    Int.negSucc 723896315208, Int.ofNat 559871885809, Int.ofNat 45021671814, Int.negSucc 368682211912, Int.ofNat 196808171766, Int.ofNat 125201285184, Int.negSucc 287091425868, Int.ofNat 156979948325,
    Int.ofNat 51002220465, Int.negSucc 161426152076, Int.ofNat 148039469771, Int.negSucc 43802232911, Int.negSucc 16338208127, Int.ofNat 57204359309, Int.negSucc 65677716348, Int.ofNat 55313483863,
    Int.negSucc 21092856700, Int.negSucc 36873379650, Int.ofNat 48307393221, Int.negSucc 31700444740, Int.negSucc 7601955026, Int.ofNat 22123099528, Int.ofNat 21344746612, Int.ofNat 3789452878,
    Int.negSucc 48800913665, Int.ofNat 37198898244, Int.ofNat 36151949887, Int.negSucc 88910639470, Int.negSucc 12419624231, Int.ofNat 91493910928, Int.ofNat 30914353415, Int.negSucc 35962735293,
    Int.negSucc 52691784829, Int.negSucc 17558111692, Int.ofNat 48509101252, Int.ofNat 57309528850, Int.ofNat 20005081469, Int.negSucc 12729734048, Int.negSucc 30153601343, Int.negSucc 28576554140,
    Int.negSucc 18647863298, Int.negSucc 10058807734, Int.negSucc 4337832750, Int.negSucc 1626969728, Int.negSucc 523407469, Int.negSucc 142777069, Int.negSucc 35834351, Int.negSucc 7108743
],
  [
    Int.negSucc 1762977105363279, Int.ofNat 3413160406702370, Int.negSucc 3083792414492036, Int.ofNat 2566044800032721, Int.negSucc 1910002070315615, Int.ofNat 1188223070958668, Int.negSucc 490691775822468, Int.negSucc 89005302192211,
    Int.ofNat 474705909237488, Int.negSucc 630387978866802, Int.ofNat 574264453546383, Int.negSucc 375897963322002, Int.ofNat 133279273626885, Int.ofNat 61942214610341, Int.negSucc 156525755579372, Int.ofNat 149172390858260,
    Int.negSucc 80172829100223, Int.ofNat 3585200049899, Int.ofNat 41299184581659, Int.negSucc 44769451451627, Int.ofNat 22115944963742, Int.ofNat 2956371256281, Int.negSucc 14722196682141, Int.ofNat 11720797149776,
    Int.negSucc 2314739027704, Int.negSucc 4418320170251, Int.ofNat 4993853477429, Int.negSucc 1636205442756, Int.negSucc 1468877036048, Int.ofNat 2126949845235, Int.negSucc 841284430055, Int.negSucc 502239698219,
    Int.ofNat 801609284199, Int.negSucc 234406972148, Int.negSucc 341817348075, Int.ofNat 350520757552, Int.ofNat 22057550432, Int.negSucc 357443916157, Int.ofNat 321490299778, Int.negSucc 34935860785,
    Int.negSucc 223985630400, Int.ofNat 272291033989, Int.negSucc 117987839832, Int.negSucc 52312398127, Int.ofNat 141313003988, Int.negSucc 87647366341, Int.ofNat 7449166192, Int.ofNat 36782594768,
    Int.negSucc 26847778511, Int.negSucc 32560126577, Int.ofNat 23016742689, Int.ofNat 34351455650, Int.negSucc 70306954746, Int.ofNat 40673253026, Int.ofNat 65050856651, Int.negSucc 85903549190,
    Int.ofNat 15324496876, Int.ofNat 62029693501, Int.negSucc 56503002195, Int.negSucc 35109923492, Int.ofNat 21788960736, Int.ofNat 48389609899, Int.ofNat 44165829895, Int.negSucc 45497791887,
    Int.negSucc 67612540035, Int.ofNat 12092692127, Int.ofNat 55403047066, Int.ofNat 47401361193, Int.ofNat 14822925658, Int.negSucc 20873280399, Int.negSucc 31678457039, Int.negSucc 26222553695,
    Int.negSucc 16694317331, Int.negSucc 8126559936, Int.negSucc 3427252034, Int.negSucc 1205316059, Int.negSucc 362237691, Int.negSucc 98000065, Int.negSucc 21166844, Int.negSucc 4525109
],
  [
    Int.ofNat 292249115376777, Int.negSucc 532806880898257, Int.ofNat 386393346681132, Int.negSucc 170529907066488, Int.negSucc 75685191309737, Int.ofNat 304806829060912, Int.negSucc 470041024227640, Int.ofNat 536590638540024,
    Int.negSucc 492797222687327, Int.ofNat 356164831860473, Int.negSucc 170491959669859, Int.negSucc 7609976371586, Int.ofNat 128414415962604, Int.negSucc 167473305659546, Int.ofNat 133145067051955, Int.negSucc 59790150098534,
    Int.negSucc 10808527614199, Int.ofNat 49072782332518, Int.negSucc 48808064750186, Int.ofNat 24205552933184, Int.ofNat 2815768615956, Int.negSucc 16671129450870, Int.ofNat 14704457507446, Int.negSucc 4494484143888,
    Int.negSucc 4191795030827, Int.ofNat 6353879860872, Int.negSucc 3163462730046, Int.negSucc 942254108059, Int.ofNat 2700893034350, Int.negSucc 1750471049281, Int.negSucc 68727024107, Int.ofNat 1025427617131,
    Int.negSucc 729234433729, Int.negSucc 53649011628, Int.ofNat 437494603999, Int.negSucc 236409821867, Int.negSucc 185030364470, Int.ofNat 343215068892, Int.negSucc 179009832556, Int.negSucc 110712416730,
    Int.ofNat 240686368803, Int.negSucc 156961569453, Int.ofNat 17834415311, Int.ofNat 82784385609, Int.negSucc 52086422247, Int.ofNat 13567694138, Int.negSucc 18482579198, Int.ofNat 41411981305,
    Int.negSucc 48135967460, Int.negSucc 18252111694, Int.ofNat 78887768969, Int.negSucc 75382410600, Int.ofNat 143743254, Int.ofNat 73048048437, Int.negSucc 31300770120, Int.negSucc 4980123853,
    Int.negSucc 1297116496, Int.ofNat 7703908641, Int.ofNat 12895236763, Int.negSucc 66977180549, Int.ofNat 10425889198, Int.ofNat 103729867614, Int.negSucc 152447340, Int.negSucc 71110622578,
    Int.negSucc 32874455474, Int.ofNat 17294232701, Int.ofNat 58184713970, Int.ofNat 46404157126, Int.ofNat 478147065, Int.negSucc 25375392815, Int.negSucc 31470303226, Int.negSucc 24633697990,
    Int.negSucc 13823837615, Int.negSucc 6634659458, Int.negSucc 2566327984, Int.negSucc 854863913, Int.negSucc 249756577, Int.negSucc 58955888, Int.negSucc 13489157, Int.negSucc 2196361
],
  [
    Int.ofNat 161837412664918, Int.negSucc 333122572734321, Int.ofNat 357106692446971, Int.negSucc 383804289675944, Int.ofNat 396766682027281, Int.negSucc 379911956422804, Int.ofNat 322959098026740, Int.negSucc 226661871955912,
    Int.ofNat 104835737119354, Int.ofNat 17692909702010, Int.negSucc 112590397732629, Int.ofNat 157999093441206, Int.negSucc 147846627667644, Int.ofNat 94830205420217, Int.negSucc 25617585421458, Int.negSucc 30958620882715,
    Int.ofNat 56215507269375, Int.negSucc 48709529811095, Int.ofNat 21900582668416, Int.ofNat 5241825060533, Int.negSucc 19077741995320, Int.ofNat 17091626151768, Int.negSucc 6190469054723, Int.negSucc 3938785866741,
    Int.ofNat 7474718544169, Int.negSucc 4707161409765, Int.negSucc 87209647546, Int.ofNat 2905898790433, Int.negSucc 2532503303023, Int.ofNat 511829165713, Int.ofNat 1047002942491, Int.negSucc 1122219817672,
    Int.ofNat 249459273512, Int.ofNat 497890604422, Int.negSucc 537504335565, Int.ofNat 31869048513, Int.ofNat 388028269424, Int.negSucc 426370655043, Int.ofNat 115321016956, Int.ofNat 206988644920,
    Int.negSucc 299698481270, Int.ofNat 200218383242, Int.negSucc 7025564462, Int.negSucc 104501863160, Int.ofNat 129570764728, Int.negSucc 81874442866, Int.ofNat 21655536227, Int.ofNat 24299710981,
    Int.negSucc 51911228942, Int.ofNat 21574928867, Int.negSucc 7470188997, Int.ofNat 12671635356, Int.negSucc 15921268555, Int.ofNat 23259734764, Int.ofNat 45159816754, Int.negSucc 81952113364,
    Int.ofNat 20127182757, Int.ofNat 74071076703, Int.negSucc 90432771466, Int.negSucc 34036619126, Int.ofNat 83740774181, Int.ofNat 39114941368, Int.negSucc 11245168158, Int.negSucc 53193917769,
    Int.negSucc 42224702622, Int.ofNat 40725318906, Int.ofNat 64619320048, Int.ofNat 29317477837, Int.negSucc 5890053135, Int.negSucc 30081858511, Int.negSucc 31514774127, Int.negSucc 21147236709,
    Int.negSucc 11744625003, Int.negSucc 5040915368, Int.negSucc 1874998742, Int.negSucc 593178437, Int.negSucc 153707577, Int.negSucc 37653830, Int.negSucc 6659483, Int.negSucc 1290231
],
  [
    Int.negSucc 94787705137085, Int.ofNat 184984377739309, Int.negSucc 170373395213924, Int.ofNat 143661698955609, Int.negSucc 103196614155212, Int.ofNat 49636321751976, Int.ofNat 12207141652280, Int.negSucc 73050178938640,
    Int.ofNat 120537308126161, Int.negSucc 142979942198537, Int.ofNat 133864360194470, Int.negSucc 95726662366931, Int.ofNat 40613751179385, Int.ofNat 13401880462404, Int.negSucc 49289833320622, Int.ofNat 58021511011867,
    Int.negSucc 42329631498443, Int.ofNat 14489891793229, Int.ofNat 10282339862414, Int.negSucc 21630476665582, Int.ofNat 18211388510526, Int.negSucc 6548998935337, Int.negSucc 4341488464270, Int.ofNat 8626200131257,
    Int.negSucc 6097308680039, Int.ofNat 769756840269, Int.ofNat 3027630356263, Int.negSucc 3350050967062, Int.ofNat 1335031671786, Int.ofNat 765558467848, Int.negSucc 1397247829076, Int.ofNat 674581881733,
    Int.ofNat 296039743821, Int.negSucc 638835911922, Int.ofNat 229507190768, Int.ofNat 326063113139, Int.negSucc 525123321070, Int.ofNat 253083174050, Int.ofNat 166877407431, Int.negSucc 382283105389,
    Int.ofNat 290707228206, Int.negSucc 31117771061, Int.negSucc 144286723740, Int.ofNat 173965090841, Int.negSucc 58919498702, Int.negSucc 30775496205, Int.ofNat 29590895132, Int.ofNat 7471818054,
    Int.negSucc 47938412310, Int.negSucc 3179945282, Int.ofNat 83747737927, Int.negSucc 86684163616, Int.ofNat 4471843768, Int.ofNat 104543418070, Int.negSucc 81728173415, Int.negSucc 8579714753,
    Int.ofNat 59498533317, Int.negSucc 42278953173, Int.negSucc 18645856084, Int.negSucc 3899630668, Int.ofNat 29353546520, Int.ofNat 75452419329, Int.negSucc 31076355975, Int.negSucc 84101288961,
    Int.ofNat 267636130, Int.ofNat 51441493894, Int.ofNat 53545957058, Int.ofNat 24971160165, Int.negSucc 18082357208, Int.negSucc 33134414955, Int.negSucc 28624644976, Int.negSucc 18860759661,
    Int.negSucc 9102407699, Int.negSucc 3815859359, Int.negSucc 1312279549, Int.negSucc 375224702, Int.negSucc 98499929, Int.negSucc 18988629, Int.negSucc 3914080, Int.negSucc 468395
],
  [
    Int.negSucc 28170930459194, Int.ofNat 59369857356396, Int.negSucc 68154541086762, Int.ofNat 81426022954158, Int.negSucc 96906147782432, Int.ofNat 110885491598427, Int.negSucc 118753705610902, Int.ofNat 115711318487260,
    Int.negSucc 98659908921530, Int.ofNat 67726517153399, Int.negSucc 27651806505874, Int.negSucc 12965002931379, Int.ofNat 43835597503489, Int.negSucc 57060488284540, Int.ofNat 50422670421046, Int.negSucc 28987182277997,
    Int.ofNat 2971272366352, Int.ofNat 16683763627050, Int.negSucc 23397676228635, Int.ofNat 17541098113607, Int.negSucc 5279861408873, Int.negSucc 5457681107020, Int.ofNat 9601901378878, Int.negSucc 6932518532531,
    Int.ofNat 1210827753664, Int.ofNat 3222362970862, Int.negSucc 4066547947881, Int.ofNat 2060523691937, Int.ofNat 503987506274, Int.negSucc 1702555648296, Int.ofNat 1216409042514, Int.negSucc 29608250111,
    Int.negSucc 707264929419, Int.ofNat 559758689510, Int.ofNat 49078561731, Int.negSucc 497628162848, Int.ofNat 426917540741, Int.negSucc 53485470845, Int.negSucc 281783023765, Int.ofNat 338756664688,
    Int.negSucc 151184404274, Int.negSucc 26879136091, Int.ofNat 122297976869, Int.negSucc 86487853051, Int.ofNat 39665543541, Int.negSucc 40254930562, Int.ofNat 38868394613, Int.negSucc 11005006077,
    Int.negSucc 58348079906, Int.ofNat 86453828871, Int.negSucc 54303415793, Int.negSucc 15092634308, Int.ofNat 68404407217, Int.negSucc 22593723341, Int.ofNat 8437793798, Int.negSucc 28396857466,
    Int.ofNat 1213342188, Int.ofNat 53729025523, Int.negSucc 80950807911, Int.negSucc 19360657602, Int.ofNat 119615256191, Int.ofNat 13464412535, Int.negSucc 69287589740, Int.negSucc 38594979494,
    Int.ofNat 2693654823, Int.ofNat 58305470555, Int.ofNat 56576645185, Int.ofNat 5114076413, Int.negSucc 24453298195, Int.negSucc 33264387655, Int.negSucc 27117767980, Int.negSucc 15027013915,
    Int.negSucc 7186066949, Int.negSucc 2701284334, Int.negSucc 857569668, Int.negSucc 241580920, Int.negSucc 50965254, Int.negSucc 11173862, Int.negSucc 1449466, Int.negSucc 251194
]
]

private def c2_LHA_5_r2_e0_p3 : List (List Int) := [
  [
    Int.ofNat 44179831583334, Int.negSucc 87770060127237, Int.ofNat 85673698264100, Int.negSucc 81343999828865, Int.ofNat 73599797201045, Int.negSucc 61333629454446, Int.ofNat 43820500428096, Int.negSucc 21539852739466,
    Int.negSucc 3487078391766, Int.ofNat 27437844951208, Int.negSucc 45501991589379, Int.ofNat 53186061906377, Int.negSucc 48284494746731, Int.ofNat 32224456899562, Int.negSucc 10274975899146, Int.negSucc 10127881929307,
    Int.ofNat 22285772037688, Int.negSucc 23138893862663, Int.ofNat 14583281539594, Int.negSucc 2280403545780, Int.negSucc 7349475523917, Int.ofNat 10455160248942, Int.negSucc 7257355162134, Int.ofNat 1260889686774,
    Int.ofNat 3447075734245, Int.negSucc 4561099423348, Int.ofNat 2606964554745, Int.ofNat 241556669424, Int.negSucc 1840248638670, Int.ofNat 1590986293985, Int.negSucc 291979620832, Int.negSucc 760259888910,
    Int.ofNat 832858724384, Int.negSucc 192974900843, Int.negSucc 507499380949, Int.ofNat 661871603005, Int.negSucc 310489095519, Int.negSucc 186742503380, Int.ofNat 460589853010, Int.negSucc 367005148130,
    Int.ofNat 107173471263, Int.ofNat 133265215505, Int.negSucc 205130958096, Int.ofNat 151521623195, Int.negSucc 41513418159, Int.negSucc 31515304148, Int.ofNat 45099597336, Int.negSucc 41506674347,
    Int.ofNat 2567709666, Int.negSucc 9640863782, Int.ofNat 46766890695, Int.negSucc 33818051305, Int.negSucc 6089349723, Int.ofNat 89087459517, Int.negSucc 91577650613, Int.negSucc 11364534238,
    Int.ofNat 100971966474, Int.negSucc 85322371816, Int.negSucc 44475864853, Int.ofNat 80095136505, Int.ofNat 34382310066, Int.ofNat 5976780051, Int.negSucc 47228342181, Int.negSucc 60830803367,
    Int.ofNat 36161923079, Int.ofNat 70969596217, Int.ofNat 33823927865, Int.negSucc 2301755436, Int.negSucc 31008821193, Int.negSucc 34087180274, Int.negSucc 22486740681, Int.negSucc 12469323195,
    Int.negSucc 5164293305, Int.negSucc 1833892777, Int.negSucc 555570654, Int.negSucc 128850513, Int.negSucc 30048477, Int.negSucc 4238964, Int.negSucc 777059, Int.negSucc 51723
],
  [
    Int.negSucc 3199646300578, Int.ofNat 5096208954460, Int.negSucc 1258059259759, Int.negSucc 5029236221739, Int.ofNat 13389333244913, Int.negSucc 23170295505163, Int.ofNat 33135037184754, Int.negSucc 41602713901971,
    Int.ofNat 46461579211636, Int.negSucc 45824000751446, Int.ofNat 38563743479387, Int.negSucc 25226789998120, Int.ofNat 8222109851277, Int.ofNat 8359517999523, Int.negSucc 20106168327416, Int.ofNat 23834740077688,
    Int.negSucc 19176286696205, Int.ofNat 8860835662820, Int.ofNat 2319360795646, Int.negSucc 9689343456353, Int.ofNat 10901800226283, Int.negSucc 6761755035342, Int.ofNat 594895921495, Int.ofNat 4041798549116,
    Int.negSucc 5089487272220, Int.ofNat 3069017437619, Int.negSucc 11038370096, Int.negSucc 1924733938771, Int.ofNat 1927410499905, Int.negSucc 652811086734, Int.negSucc 621402892806, Int.ofNat 947173238204,
    Int.negSucc 395702742064, Int.negSucc 397296134537, Int.ofNat 730457246518, Int.negSucc 455216233457, Int.negSucc 105611502463, Int.ofNat 485949971291, Int.negSucc 467001762422, Int.ofNat 170600760894,
    Int.ofNat 143918639510, Int.negSucc 234945009216, Int.ofNat 162785506919, Int.negSucc 11194967608, Int.negSucc 58622329930, Int.ofNat 8213502067, Int.ofNat 31918694227, Int.negSucc 30155441997,
    Int.negSucc 47588792862, Int.ofNat 117281321579, Int.negSucc 74091606123, Int.negSucc 40935881997, Int.ofNat 134881250937, Int.negSucc 72354236816, Int.negSucc 30582521496, Int.ofNat 59020734596,
    Int.negSucc 41013242997, Int.ofNat 1267056702, Int.negSucc 11543821914, Int.ofNat 4846402058, Int.ofNat 95739703174, Int.negSucc 18635832066, Int.negSucc 98546832731, Int.negSucc 3637782359,
    Int.ofNat 51593428667, Int.ofNat 56115459118, Int.ofNat 30813909795, Int.negSucc 18411179340, Int.negSucc 35629214069, Int.negSucc 30073453095, Int.negSucc 19803262999, Int.negSucc 9142977041,
    Int.negSucc 3665128411, Int.negSucc 1197702882, Int.negSucc 306987594, Int.negSucc 76177089, Int.negSucc 11729285, Int.negSucc 2272453, Int.negSucc 163671, Int.negSucc 25001
],
  [
    Int.negSucc 19099839855738, Int.ofNat 38398462391877, Int.negSucc 38953877422222, Int.ofNat 39488752904112, Int.negSucc 39552939515649, Int.ofNat 38415052980749, Int.negSucc 35399244679636, Int.ofNat 29833576770062,
    Int.negSucc 21516867925039, Int.ofNat 10800948124546, Int.ofNat 1056105380894, Int.negSucc 12086700749601, Int.ofNat 19922917303978, Int.negSucc 22604495473085, Int.ofNat 19414718632764, Int.negSucc 11411529287746,
    Int.ofNat 1397406771889, Int.ofNat 7138713709332, Int.negSucc 11275943251922, Int.ofNat 10144249220800, Int.negSucc 5079373847828, Int.negSucc 900801232424, Int.ofNat 4905294398252, Int.negSucc 5434820978345,
    Int.ofNat 3114138325474, Int.ofNat 100930682963, Int.negSucc 2193792932747, Int.ofNat 2305101973149, Int.negSucc 974140363807, Int.negSucc 515963812412, Int.ofNat 1129863322550, Int.negSucc 713186994669,
    Int.negSucc 163348743152, Int.ofNat 717168507461, Int.negSucc 654891388777, Int.ofNat 127843933368, Int.ofNat 359600972036, Int.negSucc 500808511536, Int.ofNat 320937004837, Int.ofNat 5977974,
    Int.negSucc 163878864003, Int.ofNat 178100275881, Int.negSucc 97109001036, Int.ofNat 29870590323, Int.negSucc 27435297353, Int.ofNat 16597729543, Int.ofNat 25366818149, Int.negSucc 87152580572,
    Int.ofNat 86939037123, Int.negSucc 33784519369, Int.negSucc 26839371095, Int.ofNat 74723250381, Int.negSucc 33913317988, Int.ofNat 20578369147, Int.negSucc 32087827903, Int.negSucc 23192263865,
    Int.ofNat 86008803634, Int.negSucc 78107686721, Int.negSucc 46681718599, Int.ofNat 133906884903, Int.ofNat 19670191655, Int.negSucc 75504859530, Int.negSucc 36463052840, Int.negSucc 3381287845,
    Int.ofNat 58902672187, Int.ofNat 64020509490, Int.ofNat 4693728588, Int.negSucc 26816416828, Int.negSucc 35042962509, Int.negSucc 28474019477, Int.negSucc 14924058658, Int.negSucc 6832123603,
    Int.negSucc 2418675902, Int.negSucc 689360774, Int.negSucc 182157556, Int.negSucc 30737996, Int.negSucc 6289892, Int.negSucc 491691, Int.negSucc 79005, Int.ofNat 0
],
  [
    Int.ofNat 9261224530832, Int.negSucc 18046051561334, Int.ofNat 16583096227338, Int.negSucc 14074407758172, Int.ofNat 10448239778353, Int.negSucc 5709646914655, Int.ofNat 8465757167, Int.ofNat 6261168162684,
    Int.negSucc 12407613482133, Int.ofNat 17470920707019, Int.negSucc 20357699643105, Int.ofNat 20155492189552, Int.negSucc 16477724331984, Int.ofNat 9834621109751, Int.negSucc 1680475939318, Int.negSucc 5824963303511,
    Int.ofNat 10554757004862, Int.negSucc 11198237252612, Int.ofNat 7953316695468, Int.negSucc 2467368841576, Int.negSucc 2766013456447, Int.ofNat 5652317842655, Int.negSucc 5346537598566, Int.ofNat 2703317448402,
    Int.ofNat 498389644027, Int.negSucc 2450267481533, Int.ofNat 2469049571305, Int.negSucc 1045561011333, Int.negSucc 568791623576, Int.ofNat 1303676195751, Int.negSucc 940759240269, Int.negSucc 51510048169,
    Int.ofNat 799015150838, Int.negSucc 890585352113, Int.ofNat 368971434504, Int.ofNat 288115543791, Int.negSucc 619746767198, Int.ofNat 537386429356, Int.negSucc 170674962479, Int.negSucc 156101103986,
    Int.ofNat 291857163799, Int.negSucc 224765652083, Int.ofNat 87330204346, Int.ofNat 30628202823, Int.negSucc 70258722754, Int.ofNat 40070283895, Int.negSucc 29264027252, Int.ofNat 10262171080,
    Int.negSucc 28222204104, Int.ofNat 65749782470, Int.negSucc 17835406383, Int.negSucc 54882046364, Int.ofNat 120090751722, Int.negSucc 77842171090, Int.negSucc 53568784529, Int.ofNat 124271586686,
    Int.negSucc 77278735274, Int.negSucc 56392856362, Int.ofNat 90839578768, Int.ofNat 25039843135, Int.ofNat 6823642939, Int.negSucc 38440659093, Int.negSucc 72097773226, Int.ofNat 36980017186,
    Int.ofNat 79695278365, Int.ofNat 32874546920, Int.negSucc 4317047498, Int.negSucc 33710333357, Int.negSucc 36369335130, Int.negSucc 22309320709, Int.negSucc 11842193395, Int.negSucc 4569464456,
    Int.negSucc 1458785032, Int.negSucc 410983174, Int.negSucc 76354286, Int.negSucc 16494588, Int.negSucc 1404166, Int.negSucc 237016, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 5658822475832, Int.negSucc 11616099222187, Int.ofNat 12436611737880, Int.negSucc 13716919861874, Int.ofNat 15230855334507, Int.negSucc 16739855948338, Int.ofNat 17834979564343, Int.negSucc 18114705271090,
    Int.ofNat 17109494156665, Int.negSucc 14524871096018, Int.ofNat 10275226469109, Int.negSucc 4713564138320, Int.negSucc 1371353372887, Int.ofNat 6814092817783, Int.negSucc 10342702965181, Int.ofNat 11058422487799,
    Int.negSucc 8752111657171, Int.ofNat 4275781962511, Int.ofNat 845806586908, Int.negSucc 4721252191411, Int.ofNat 6149688126296, Int.negSucc 4869063149820, Int.ofNat 1941159523445, Int.ofNat 1072314947288,
    Int.negSucc 2719846361833, Int.ofNat 2519423462447, Int.negSucc 1041724588755, Int.negSucc 595116851813, Int.ofNat 1352490229649, Int.negSucc 1017795960707, Int.ofNat 20026523805, Int.ofNat 813992462945,
    Int.negSucc 974792290964, Int.ofNat 473191355401, Int.ofNat 243962385971, Int.negSucc 681825004661, Int.ofNat 631049394360, Int.negSucc 238531149273, Int.negSucc 156897392364, Int.ofNat 348002786824,
    Int.negSucc 248573635766, Int.ofNat 68957301907, Int.ofNat 60376915784, Int.negSucc 74060658405, Int.negSucc 17331705653, Int.ofNat 39583266863, Int.ofNat 12019432853, Int.negSucc 94198352746,
    Int.ofNat 127736086885, Int.negSucc 34367875552, Int.negSucc 96395510106, Int.ofNat 160925958957, Int.negSucc 57517155758, Int.negSucc 64817277010, Int.ofNat 75433979432, Int.negSucc 46833349272,
    Int.ofNat 7426260611, Int.ofNat 3939063842, Int.negSucc 18367190376, Int.ofNat 101956690489, Int.negSucc 8292875997, Int.negSucc 114931684389, Int.ofNat 230923588, Int.ofNat 61308032770,
    Int.ofNat 55333506331, Int.ofNat 30221903009, Int.negSucc 22831371781, Int.negSucc 39739372233, Int.negSucc 30217719567, Int.negSucc 18995650924, Int.negSucc 8059937234, Int.negSucc 2907467132,
    Int.negSucc 874928355, Int.negSucc 179902133, Int.negSucc 41017218, Int.negSucc 3816564, Int.negSucc 675935, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 7050963352336, Int.ofNat 13995373160466, Int.negSucc 13637922767109, Int.ofNat 12973530550666, Int.negSucc 11880896215806, Int.ofNat 10262357637314, Int.negSucc 7997331544975, Int.ofNat 5087002054625,
    Int.negSucc 1589130910110, Int.negSucc 2191704864016, Int.ofNat 5855855300589, Int.negSucc 8751413269799, Int.ofNat 10313163315897, Int.negSucc 10002481024749, Int.ofNat 7786686064741, Int.negSucc 4012034780322,
    Int.negSucc 320830685451, Int.ofNat 4058940437387, Int.negSucc 6052400464296, Int.ofNat 5824973659711, Int.negSucc 3653808630760, Int.ofNat 613867513490, Int.ofNat 1964231574675, Int.negSucc 3073429884434,
    Int.ofNat 2497913446388, Int.negSucc 872652679875, Int.negSucc 752222653008, Int.ofNat 1500893319808, Int.negSucc 1151762458951, Int.ofNat 139556430132, Int.ofNat 765311623275, Int.negSucc 1050160843188,
    Int.ofNat 619859010485, Int.ofNat 85596315294, Int.negSucc 613683844606, Int.ofNat 684037338936, Int.negSucc 354068388662, Int.negSucc 26906875943, Int.ofNat 280285968403, Int.negSucc 263912676308,
    Int.ofNat 129612002734, Int.negSucc 26796701298, Int.negSucc 10805251080, Int.negSucc 13135016501, Int.ofNat 118775106, Int.ofNat 59685748793, Int.negSucc 117105291997, Int.ofNat 89283908547,
    Int.negSucc 2815884392, Int.negSucc 60804811797, Int.ofNat 102262605649, Int.negSucc 48662159118, Int.ofNat 6319260915, Int.negSucc 4891147989, Int.negSucc 54118525076, Int.ofNat 100845716362,
    Int.negSucc 56283255447, Int.negSucc 74877044004, Int.ofNat 148038177437, Int.ofNat 24917847470, Int.negSucc 97550888231, Int.negSucc 28600172468, Int.ofNat 5270982293, Int.ofNat 60300128966,
    Int.ofNat 67510694377, Int.negSucc 1805337948, Int.negSucc 33762914844, Int.negSucc 36422655031, Int.negSucc 27988780325, Int.negSucc 13232886759, Int.negSucc 5452120639, Int.negSucc 1757024097,
    Int.negSucc 402256214, Int.negSucc 96789454, Int.negSucc 9884020, Int.negSucc 1834682, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 139971143383, Int.ofNat 474697410694, Int.negSucc 1031087050435, Int.ofNat 1953599711957, Int.negSucc 3178624105108, Int.ofNat 4651798365796, Int.negSucc 6222822999345, Int.ofNat 7724876985342,
    Int.negSucc 8888449019392, Int.ofNat 9451572114682, Int.negSucc 9126924906149, Int.ofNat 7762576296059, Int.negSucc 5352682256910, Int.ofNat 2188059834855, Int.ofNat 1212298489557, Int.negSucc 4106475181356,
    Int.ofNat 5810848679927, Int.negSucc 5852178126032, Int.ofNat 4299361219662, Int.negSucc 1689249610092, Int.negSucc 978720712573, Int.ofNat 2784193554874, Int.negSucc 3106051164151, Int.ofNat 2073553464857,
    Int.negSucc 340401578943, Int.negSucc 1145983143561, Int.ofNat 1683924231922, Int.negSucc 1191289482266, Int.ofNat 69302399653, Int.ofNat 888934232807, Int.negSucc 1227152031773, Int.ofNat 805427568206,
    Int.negSucc 18414749024, Int.negSucc 627229990051, Int.ofNat 837434988244, Int.negSucc 556609288240, Int.ofNat 105387894966, Int.ofNat 265115330902, Int.negSucc 378220368941, Int.ofNat 276443140122,
    Int.negSucc 96847195763, Int.negSucc 28300739673, Int.ofNat 76330600150, Int.negSucc 71469811014, Int.ofNat 31677363328, Int.negSucc 40570892999, Int.ofNat 40639851146, Int.negSucc 33793879851,
    Int.ofNat 42178960379, Int.ofNat 33019404072, Int.negSucc 103749259897, Int.ofNat 118851468288, Int.negSucc 35705992590, Int.negSucc 104248544067, Int.ofNat 143718386267, Int.negSucc 57973848390,
    Int.negSucc 83226855946, Int.ofNat 117742897271, Int.ofNat 21681153433, Int.negSucc 18186830487, Int.negSucc 28277123491, Int.negSucc 70431208644, Int.ofNat 42627997202, Int.ofNat 91241271730,
    Int.ofNat 25291691711, Int.negSucc 14308365748, Int.negSucc 37741170253, Int.negSucc 37418205105, Int.negSucc 20131016674, Int.negSucc 9603100619, Int.negSucc 3326340816, Int.negSucc 853834638,
    Int.negSucc 216855864, Int.negSucc 24414120, Int.negSucc 4744869, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4184212015573, Int.negSucc 8388800894433, Int.ofNat 8446965153586, Int.negSucc 8489290775949, Int.ofNat 8461412397592, Int.negSucc 8255367664430, Int.ofNat 7786384500487, Int.negSucc 6924692893987,
    Int.ofNat 5624281676893, Int.negSucc 3827385695814, Int.ofNat 1654936101923, Int.ofNat 754823255369, Int.negSucc 3025500086405, Int.ofNat 4836862735730, Int.negSucc 5725321865615, Int.ofNat 5522502015237,
    Int.negSucc 4141883846865, Int.ofNat 1990426109702, Int.ofNat 410695692906, Int.negSucc 2283869372149, Int.ofNat 3112888509097, Int.negSucc 2689013869619, Int.ofNat 1317161810799, Int.ofNat 302645926232,
    Int.negSucc 1472526050392, Int.ofNat 1662765500283, Int.negSucc 975764108635, Int.negSucc 171096692953, Int.ofNat 1073193308772, Int.negSucc 1302070765861, Int.ofNat 815797170332, Int.ofNat 35764780810,
    Int.negSucc 730618027345, Int.ofNat 943355294467, Int.negSucc 649933199288, Int.ofNat 118129418937, Int.ofNat 326232698976, Int.negSucc 455686712423, Int.ofNat 336214199601, Int.negSucc 76873610894,
    Int.negSucc 92309761602, Int.ofNat 105505939464, Int.negSucc 49514031574, Int.negSucc 40804412920, Int.ofNat 19219885368, Int.ofNat 73074647398, Int.negSucc 123142321577, Int.ofNat 97981899465,
    Int.ofNat 38339734446, Int.negSucc 160469175245, Int.ofNat 169632120754, Int.negSucc 17902812881, Int.negSucc 124924826700, Int.ofNat 107557057497, Int.negSucc 41011306580, Int.negSucc 17030420138,
    Int.ofNat 43780250846, Int.negSucc 31257221091, Int.ofNat 83514581917, Int.ofNat 2261361272, Int.negSucc 129534645422, Int.ofNat 10130025822, Int.ofNat 83858672095, Int.ofNat 49498421245,
    Int.ofNat 19255761569, Int.negSucc 30962450407, Int.negSucc 44393872409, Int.negSucc 28182769509, Int.negSucc 15846339826, Int.negSucc 5930199052, Int.negSucc 1720697059, Int.negSucc 461498318,
    Int.negSucc 57570287, Int.negSucc 11704010, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_5_r2_e0_p4 : List (List Int) := [
  [
    Int.negSucc 1831294552142, Int.ofNat 3588989237217, Int.negSucc 3279729707077, Int.ofNat 2811000112820, Int.negSucc 2087607586028, Int.ofNat 1192991539493, Int.negSucc 56393607971, Int.negSucc 1190634485528,
    Int.ofNat 2546637030151, Int.negSucc 3794398066294, Int.ofNat 4838975062297, Int.negSucc 5409198519891, Int.ofNat 5399671645115, Int.negSucc 4652042024634, Int.ofNat 3252802239490, Int.negSucc 1372480502201,
    Int.negSucc 596336556953, Int.ofNat 2207477903123, Int.negSucc 3055542074040, Int.ofNat 2914635215625, Int.negSucc 1907156459180, Int.ofNat 412987440779, Int.ofNat 955770911395, Int.negSucc 1696703806117,
    Int.ofNat 1553257281398, Int.negSucc 697328097666, Int.negSucc 400129466527, Int.ofNat 1174871057208, Int.negSucc 1293677746495, Int.ofNat 750083672200, Int.ofNat 68663895171, Int.negSucc 746043382437,
    Int.ofNat 941306890290, Int.negSucc 654638760781, Int.ofNat 157236470443, Int.ofNat 295239861456, Int.negSucc 423027144016, Int.ofNat 323483501617, Int.negSucc 106503186551, Int.negSucc 52979123659,
    Int.ofNat 50038896010, Int.negSucc 4710223304, Int.negSucc 26242389481, Int.negSucc 22764566355, Int.ofNat 115762583808, Int.negSucc 149419313284, Int.ofNat 68276129584, Int.ofNat 68403022009,
    Int.negSucc 130911015895, Int.ofNat 132060052701, Int.negSucc 30093705843, Int.negSucc 58036653766, Int.ofNat 48323008369, Int.negSucc 67856379162, Int.ofNat 81632776850, Int.negSucc 10426478918,
    Int.negSucc 100423790925, Int.ofNat 149804317626, Int.ofNat 36732896033, Int.negSucc 135638230825, Int.negSucc 17348194648, Int.ofNat 36491620289, Int.ofNat 59980478117, Int.ofNat 61248598560,
    Int.negSucc 14510990790, Int.negSucc 44608811508, Int.negSucc 35916811971, Int.negSucc 24401142919, Int.negSucc 9939335338, Int.negSucc 3291930813, Int.negSucc 933091011, Int.negSucc 129710836,
    Int.negSucc 27561057, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1712447758241, Int.ofNat 3487501060030, Int.negSucc 3648560965079, Int.ofNat 3911124594803, Int.negSucc 4223751515038, Int.ofNat 4559284034409, Int.negSucc 4836614176294, Int.ofNat 4996093769773,
    Int.negSucc 4936427150160, Int.ofNat 4592672019799, Int.negSucc 3893178509844, Int.ofNat 2843861851603, Int.negSucc 1490574925569, Int.negSucc 3138771082, Int.ofNat 1433796429130, Int.negSucc 2512721978591,
    Int.ofNat 3026323278120, Int.negSucc 2809017911849, Int.ofNat 1938228256442, Int.negSucc 626569472810, Int.negSucc 694111318995, Int.ofNat 1615754257813, Int.negSucc 1829661049840, Int.ofNat 1291442952612,
    Int.negSucc 291893844051, Int.negSucc 768245722764, Int.ofNat 1368547524958, Int.negSucc 1352752444159, Int.ofNat 723773244475, Int.ofNat 120758761016, Int.negSucc 787922970041, Int.ofNat 1019647438183,
    Int.negSucc 745212544025, Int.ofNat 260043489037, Int.ofNat 224065855805, Int.negSucc 444111797308, Int.ofNat 402357631973, Int.negSucc 223656623271, Int.ofNat 36631922783, Int.ofNat 55373521821,
    Int.negSucc 62589347812, Int.ofNat 51832239672, Int.negSucc 65633991758, Int.ofNat 67424798858, Int.negSucc 82211581454, Int.ofNat 52191529953, Int.ofNat 21729109259, Int.negSucc 40996153886,
    Int.ofNat 93661997628, Int.negSucc 111229358140, Int.ofNat 56052557850, Int.ofNat 36456743394, Int.negSucc 142804882021, Int.ofNat 139403156055, Int.negSucc 13044912367, Int.negSucc 127561789860,
    Int.ofNat 147777404706, Int.ofNat 37000667356, Int.negSucc 76606930131, Int.negSucc 18866099621, Int.negSucc 41857823877, Int.ofNat 49988274378, Int.ofNat 98732516110, Int.ofNat 9708462832,
    Int.negSucc 33240316583, Int.negSucc 40906329544, Int.negSucc 34850905079, Int.negSucc 15622477868, Int.negSucc 5976534203, Int.negSucc 1792450803, Int.negSucc 279457131, Int.negSucc 62012378,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 2033155979803, Int.negSucc 4023296656124, Int.ofNat 3958565074548, Int.negSucc 3789646239962, Int.ofNat 3567345119978, Int.negSucc 3195599591933, Int.ofNat 2726459106591, Int.negSucc 2068519910667,
    Int.ofNat 1303219544350, Int.negSucc 377463252207, Int.negSucc 564746303955, Int.ofNat 1508137059572, Int.negSucc 2245767667248, Int.ofNat 2716857519516, Int.negSucc 2739131902392, Int.ofNat 2317584170023,
    Int.negSucc 1458003129793, Int.ofNat 346298291338, Int.ofNat 757210007694, Int.negSucc 1579485289202, Int.ofNat 1834239659961, Int.negSucc 1504063656217, Int.ofNat 628638634279, Int.ofNat 393027970412,
    Int.negSucc 1254406924978, Int.ofNat 1569683819807, Int.negSucc 1276558589594, Int.ofNat 518663022655, Int.ofNat 374705604970, Int.negSucc 988783109914, Int.ofNat 1145126579876, Int.negSucc 810439351640,
    Int.ofNat 237370438232, Int.ofNat 290772516737, Int.negSucc 554852068368, Int.ofNat 516731030315, Int.negSucc 266623500283, Int.ofNat 20576887301, Int.ofNat 135623394201, Int.negSucc 147295965115,
    Int.ofNat 54716790169, Int.negSucc 11237444106, Int.negSucc 10825706018, Int.negSucc 41725961336, Int.ofNat 116188862051, Int.negSucc 82716120211, Int.ofNat 1320158388, Int.ofNat 128038877374,
    Int.negSucc 194869966435, Int.ofNat 120506269457, Int.ofNat 66052448094, Int.negSucc 197302775044, Int.ofNat 127660112595, Int.ofNat 3022839093, Int.negSucc 81453640576, Int.ofNat 96908621341,
    Int.negSucc 15808833387, Int.ofNat 22297129374, Int.ofNat 11540803265, Int.negSucc 122901349567, Int.ofNat 22926218815, Int.ofNat 114293378542, Int.ofNat 35396194325, Int.negSucc 6839408864,
    Int.negSucc 40178704090, Int.negSucc 45716324147, Int.negSucc 22943284100, Int.negSucc 10289339255, Int.negSucc 3270810145, Int.negSucc 576140010, Int.negSucc 133420571, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 100546291490, Int.ofNat 171351621204, Int.negSucc 19996907513, Int.negSucc 187827721970, Int.ofNat 504479466060, Int.negSucc 860647959901, Int.ofNat 1284816505133, Int.negSucc 1698506496826,
    Int.ofNat 2091676216507, Int.negSucc 2379245927682, Int.ofNat 2513951409411, Int.negSucc 2432785820447, Int.ofNat 2088297401135, Int.negSucc 1501874075208, Int.ofNat 691357008685, Int.ofNat 183904429760,
    Int.negSucc 1016789875177, Int.ofNat 1564715765724, Int.negSucc 1739194673606, Int.ofNat 1418139001243, Int.negSucc 715801611418, Int.negSucc 206891182612, Int.ofNat 1043846007530, Int.negSucc 1524290736472,
    Int.ofNat 1485475242190, Int.negSucc 940905018366, Int.ofNat 110748071682, Int.ofNat 679806324997, Int.negSucc 1144904966788, Int.ofNat 1121365379587, Int.negSucc 697503347782, Int.ofNat 103245622709,
    Int.ofNat 403570439926, Int.negSucc 585697453222, Int.ofNat 506024359679, Int.negSucc 214364774158, Int.negSucc 40457940544, Int.ofNat 143450494096, Int.negSucc 125141636698, Int.negSucc 4330452113,
    Int.ofNat 48950938192, Int.ofNat 32241625, Int.negSucc 94577727819, Int.ofNat 177433333657, Int.negSucc 126322408914, Int.negSucc 29940608127, Int.ofNat 184215928990, Int.negSucc 197755454807,
    Int.ofNat 105306285391, Int.ofNat 62136311545, Int.negSucc 168040822254, Int.ofNat 93229338822, Int.negSucc 23955799710, Int.ofNat 8775591909, Int.ofNat 52691951529, Int.negSucc 99553573792,
    Int.ofNat 110565954529, Int.ofNat 55331339257, Int.negSucc 169857652990, Int.negSucc 6001947925, Int.ofNat 92953686857, Int.ofNat 53093729608, Int.ofNat 34145807503, Int.negSucc 31223404199,
    Int.negSucc 54140812518, Int.negSucc 31311111247, Int.negSucc 16778558330, Int.negSucc 5666871735, Int.negSucc 1137370577, Int.negSucc 274689412, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1126293411343, Int.ofNat 2256649892601, Int.negSucc 2279995293478, Int.ofNat 2299603059421, Int.negSucc 2315383156258, Int.ofNat 2292911395352, Int.negSucc 2223184549429, Int.ofNat 2066086649575,
    Int.negSucc 1812602545020, Int.ofNat 1434347356437, Int.negSucc 942138808289, Int.ofNat 348671160114, Int.ofNat 292076506608, Int.negSucc 905243629278, Int.ofNat 1397022207024, Int.negSucc 1660111459882,
    Int.ofNat 1626158404636, Int.negSucc 1257114163078, Int.ofNat 610876177791, Int.ofNat 185497224300, Int.negSucc 944678684133, Int.ofNat 1440604662049, Int.negSucc 1554975707645, Int.ofNat 1198246398289,
    Int.negSucc 538795641144, Int.negSucc 266504207414, Int.ofNat 891314788878, Int.negSucc 1169888004438, Int.ofNat 1034469658748, Int.negSucc 557308678272, Int.ofNat 29141383464, Int.ofNat 418307743938,
    Int.negSucc 550848766876, Int.ofNat 456058864855, Int.negSucc 224322119466, Int.negSucc 3353708871, Int.ofNat 79199376060, Int.negSucc 70164433944, Int.ofNat 11609632806, Int.ofNat 4649412997,
    Int.ofNat 59351208361, Int.negSucc 138216332658, Int.ofNat 146220845389, Int.negSucc 80835142021, Int.negSucc 40112518378, Int.ofNat 163609638841, Int.negSucc 141306216997, Int.ofNat 86606235980,
    Int.negSucc 16774097378, Int.negSucc 77962587898, Int.ofNat 102778838469, Int.negSucc 112504512821, Int.ofNat 77472768317, Int.ofNat 55510123803, Int.negSucc 162035303568, Int.ofNat 146168455186,
    Int.ofNat 77004003128, Int.negSucc 157309189212, Int.negSucc 15890338421, Int.ofNat 30962074119, Int.ofNat 54029215062, Int.ofNat 83227686184, Int.negSucc 13449335801, Int.negSucc 55943890538,
    Int.negSucc 39373452812, Int.negSucc 25868311515, Int.negSucc 9314371395, Int.negSucc 2151297632, Int.negSucc 541530554, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 501879956171, Int.negSucc 965455380924, Int.ofNat 907148212721, Int.negSucc 769461761806, Int.ofNat 606337827242, Int.negSucc 360597390956, Int.ofNat 87842519620, Int.ofNat 256138992908,
    Int.negSucc 607438506025, Int.ofNat 982778443427, Int.negSucc 1307693648045, Int.ofNat 1562473748996, Int.negSucc 1678200761841, Int.ofNat 1611536117591, Int.negSucc 1345771426687, Int.ofNat 855003077019,
    Int.negSucc 234796071822, Int.negSucc 486413282202, Int.ofNat 1095639786333, Int.negSucc 1544746974197, Int.ofNat 1622514179957, Int.negSucc 1377891444959, Int.ofNat 783876686256, Int.negSucc 41941493091,
    Int.negSucc 661830124787, Int.ofNat 1142217493397, Int.negSucc 1223318184310, Int.ofNat 983339829024, Int.negSucc 459010344703, Int.negSucc 68229436168, Int.ofNat 467873044894, Int.negSucc 610118465791,
    Int.ofNat 503437360418, Int.negSucc 279319582378, Int.ofNat 46878112551, Int.ofNat 95717025796, Int.negSucc 117010753194, Int.ofNat 88784621568, Int.negSucc 60507870941, Int.ofNat 40790473409,
    Int.negSucc 84126005054, Int.ofNat 86381908852, Int.negSucc 57463774876, Int.ofNat 31108709305, Int.ofNat 75291309497, Int.negSucc 124841108517, Int.ofNat 140867724095, Int.negSucc 115370461423,
    Int.negSucc 15554717573, Int.ofNat 161210413113, Int.negSucc 209184978524, Int.ofNat 86128452499, Int.ofNat 90560663031, Int.negSucc 161745185585, Int.ofNat 127184107618, Int.ofNat 47771509631,
    Int.negSucc 88721628398, Int.ofNat 7367600073, Int.negSucc 58276425457, Int.ofNat 35433086586, Int.ofNat 127568701985, Int.ofNat 10451646886, Int.negSucc 46301096049, Int.negSucc 44990944909,
    Int.negSucc 37605214042, Int.negSucc 14505236882, Int.negSucc 3900900473, Int.negSucc 1022891047, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 606934247595, Int.negSucc 1237084168632, Int.ofNat 1268418768896, Int.negSucc 1341886182575, Int.ofNat 1408417945021, Int.negSucc 1502313263717, Int.ofNat 1556642183538, Int.negSucc 1610031528766,
    Int.ofNat 1574190159991, Int.negSucc 1499173082580, Int.ofNat 1282481723203, Int.negSucc 999473345948, Int.ofNat 556687367739, Int.negSucc 72083495126, Int.negSucc 506465758522, Int.ofNat 1017911919612,
    Int.negSucc 1460142665111, Int.ofNat 1677643394868, Int.negSucc 1653140600901, Int.ofNat 1336636188706, Int.negSucc 769530953896, Int.ofNat 76908706134, Int.ofNat 626973565419, Int.negSucc 1126300953447,
    Int.ofNat 1347333487789, Int.negSucc 1200933967621, Int.ofNat 777081654793, Int.negSucc 212157865853, Int.negSucc 312830522675, Int.ofNat 633495764027, Int.negSucc 684408620822, Int.ofNat 520439210759,
    Int.negSucc 216601724811, Int.negSucc 29737756281, Int.ofNat 181057981490, Int.negSucc 187850496109, Int.ofNat 83479779315, Int.negSucc 21404817857, Int.negSucc 32110790505, Int.negSucc 20639049753,
    Int.ofNat 110732487828, Int.negSucc 125697657380, Int.ofNat 106915466007, Int.ofNat 31141237549, Int.negSucc 181965458313, Int.ofNat 235179568186, Int.negSucc 148723979722, Int.negSucc 29511280738,
    Int.ofNat 203048663849, Int.negSucc 241803978475, Int.ofNat 62681357226, Int.ofNat 100569352398, Int.negSucc 105095347604, Int.ofNat 94123512210, Int.negSucc 30329755646, Int.ofNat 1788058412,
    Int.ofNat 59201119678, Int.negSucc 146089033229, Int.ofNat 4528135840, Int.ofNat 150701602569, Int.ofNat 34080895160, Int.negSucc 21159765610, Int.negSucc 45547975368, Int.negSucc 51333501878,
    Int.negSucc 21360579870, Int.negSucc 6784466415, Int.negSucc 1852262167, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 601368989209, Int.ofNat 1177718168403, Int.negSucc 1157019977396, Int.ofNat 1082292144079, Int.negSucc 1001847977535, Int.ofNat 857610113667, Int.negSucc 691734632965, Int.ofNat 454293479590,
    Int.negSucc 183918758551, Int.negSucc 148791578383, Int.ofNat 503417893375, Int.negSucc 875221377643, Int.ofNat 1218392497984, Int.negSucc 1490509851842, Int.ofNat 1648761661304, Int.negSucc 1636239407930,
    Int.ofNat 1441413660612, Int.negSucc 1046537228514, Int.ofNat 504140234349, Int.ofNat 116127451063, Int.negSucc 708762188667, Int.ofNat 1141648629056, Int.negSucc 1344935243917, Int.ofNat 1241240283637,
    Int.negSucc 892999422020, Int.ofNat 378511588417, Int.ofNat 154094644063, Int.negSucc 529630779762, Int.ofNat 714146908807, Int.negSucc 608128492335, Int.ofNat 384182694385, Int.negSucc 82418180894,
    Int.negSucc 129189116386, Int.ofNat 178373875805, Int.negSucc 142769016612, Int.ofNat 2912411558, Int.ofNat 52092590762, Int.negSucc 26837925921, Int.negSucc 61469668095, Int.ofNat 187120859929,
    Int.negSucc 196907135060, Int.ofNat 93643146631, Int.ofNat 80100693042, Int.negSucc 231732158894, Int.ofNat 270401100643, Int.negSucc 115140624738, Int.negSucc 68714509107, Int.ofNat 172830570172,
    Int.negSucc 200429639810, Int.ofNat 71071918945, Int.ofNat 43904689159, Int.negSucc 43660087082, Int.ofNat 96689572445, Int.negSucc 120466081699, Int.ofNat 68469639875, Int.ofNat 114317318059,
    Int.negSucc 199878518485, Int.negSucc 22031837730, Int.ofNat 138291174602, Int.ofNat 48625459855, Int.ofNat 20818268749, Int.negSucc 38682846891, Int.negSucc 65375182595, Int.negSucc 29659108541,
    Int.negSucc 11322807735, Int.negSucc 3217086923, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_5_r2_e0_p5 : List (List Int) := [
  [
    Int.negSucc 223096140720, Int.ofNat 466822449985, Int.negSucc 514770785405, Int.ofNat 601976415245, Int.negSucc 714167054890, Int.ofNat 857245353239, Int.negSucc 1016820858848, Int.ofNat 1186372571025,
    Int.negSucc 1352034563747, Int.ofNat 1487980707666, Int.negSucc 1585459989718, Int.ofNat 1596821147253, Int.negSucc 1531415432718, Int.ofNat 1328277925164, Int.negSucc 1036666839239, Int.ofNat 603823366463,
    Int.negSucc 136467912474, Int.negSucc 387636227922, Int.ofNat 821098981919, Int.negSucc 1157003498736, Int.ofNat 1282291927956, Int.negSucc 1193881605754, Int.ofNat 913281349173, Int.negSucc 464667512631,
    Int.ofNat 25562396137, Int.ofNat 394149730259, Int.negSucc 590368825957, Int.ofNat 636936447503, Int.negSucc 480656497520, Int.ofNat 244189364736, Int.negSucc 39207604088, Int.negSucc 111326147637,
    Int.ofNat 105872704728, Int.negSucc 58030816764, Int.negSucc 7784005331, Int.ofNat 24498998543, Int.ofNat 52389674140, Int.negSucc 144142849763, Int.ofNat 194816397539, Int.negSucc 170361676791,
    Int.ofNat 32856692481, Int.ofNat 133848015005, Int.negSucc 202362647354, Int.ofNat 222433782590, Int.negSucc 99505258555, Int.negSucc 48625130750, Int.ofNat 98364479267, Int.negSucc 152882895652,
    Int.ofNat 139482422223, Int.negSucc 58200528924, Int.negSucc 28837650431, Int.ofNat 150037445954, Int.negSucc 174892254550, Int.ofNat 83741193224, Int.ofNat 139031456539, Int.negSucc 199690185424,
    Int.negSucc 24738751347, Int.ofNat 85132989162, Int.ofNat 46021663849, Int.ofNat 76399667617, Int.negSucc 23355386478, Int.negSucc 76845046643, Int.negSucc 38659029272, Int.negSucc 18141074311,
    Int.negSucc 5361811538, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 785778017490, Int.negSucc 1600623073936, Int.ofNat 1583731402558, Int.negSucc 1621140805115, Int.ofNat 1602764347902, Int.negSucc 1626848277020, Int.ofNat 1576425715149, Int.negSucc 1548790430641,
    Int.ofNat 1423393640088, Int.negSucc 1297239778803, Int.ofNat 1057172171420, Int.negSucc 800164797019, Int.ofNat 440559121338, Int.negSucc 72508153760, Int.negSucc 338205832128, Int.ofNat 713111276620,
    Int.negSucc 1022333626523, Int.ofNat 1233086657344, Int.negSucc 1268032697328, Int.ofNat 1179168123396, Int.negSucc 887694951718, Int.ofNat 540819425249, Int.negSucc 100231178028, Int.negSucc 256172106849,
    Int.ofNat 529930692138, Int.negSucc 635116333249, Int.ofNat 577116102358, Int.negSucc 423903184743, Int.ofNat 200346331108, Int.negSucc 27071593641, Int.negSucc 80989794767, Int.ofNat 111933108216,
    Int.negSucc 73688335913, Int.ofNat 49819623528, Int.negSucc 50509771371, Int.ofNat 72616115151, Int.negSucc 140284765308, Int.ofNat 137092803897, Int.negSucc 102726804714, Int.ofNat 34613444606,
    Int.ofNat 103979766744, Int.negSucc 144382902958, Int.ofNat 181468207858, Int.negSucc 156778926501, Int.ofNat 36055965679, Int.ofNat 62581098203, Int.negSucc 170839119279, Int.ofNat 225577944543,
    Int.negSucc 136547808826, Int.negSucc 63887009747, Int.ofNat 218982511638, Int.negSucc 171214714050, Int.ofNat 58086976364, Int.ofNat 112529722514, Int.negSucc 150871522933, Int.ofNat 8308133877,
    Int.ofNat 69963933, Int.ofNat 23090444446, Int.ofNat 136916803919, Int.negSucc 944291394, Int.negSucc 81757931962, Int.negSucc 46977902017, Int.negSucc 27913081548, Int.negSucc 8578898461,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 550872567037, Int.ofNat 1081967475962, Int.negSucc 1050892197570, Int.ofNat 979719095946, Int.negSucc 889835689884, Int.ofNat 759759557929, Int.negSucc 599249366695, Int.ofNat 403644817887,
    Int.negSucc 168366374120, Int.negSucc 84114791572, Int.ofNat 372978370123, Int.negSucc 640963649776, Int.ofNat 920450723544, Int.negSucc 1121487842137, Int.ofNat 1289035531811, Int.negSucc 1320567932808,
    Int.ofNat 1275531987746, Int.negSucc 1077510236867, Int.ofNat 800499580954, Int.negSucc 432638370486, Int.ofNat 48780116214, Int.ofNat 296569784836, Int.negSucc 560254294731, Int.ofNat 678212676925,
    Int.negSucc 664942094523, Int.ofNat 526196434630, Int.negSucc 308019737723, Int.ofNat 103595904947, Int.ofNat 81350887262, Int.negSucc 150647204401, Int.ofNat 158401301580, Int.negSucc 113264749144,
    Int.ofNat 33801660103, Int.negSucc 34298139687, Int.ofNat 22783674284, Int.negSucc 85884026360, Int.ofNat 137294498081, Int.negSucc 115314753704, Int.ofNat 95898077729, Int.ofNat 42793110428,
    Int.negSucc 159371924765, Int.ofNat 227507241988, Int.negSucc 233867972954, Int.ofNat 98739247678, Int.ofNat 103972226802, Int.negSucc 247961826873, Int.ofNat 260919844116, Int.negSucc 140867827167,
    Int.negSucc 100751820799, Int.ofNat 247529637033, Int.negSucc 131645124117, Int.ofNat 33401052488, Int.ofNat 43166350745, Int.negSucc 83843898499, Int.ofNat 72610943606, Int.negSucc 94544558680,
    Int.negSucc 15241504252, Int.ofNat 189260241584, Int.ofNat 24119164781, Int.negSucc 75556748417, Int.negSucc 52611777472, Int.negSucc 41260784165, Int.negSucc 13182209830, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 217529037873, Int.ofNat 457922872935, Int.negSucc 488841979195, Int.ofNat 563365728918, Int.negSucc 643206769831, Int.ofNat 758970835692, Int.negSucc 872915771443, Int.ofNat 1006320990819,
    Int.negSucc 1124229191199, Int.ofNat 1233629637741, Int.negSucc 1307416351562, Int.ofNat 1335509926723, Int.negSucc 1307663246689, Int.ofNat 1200222891758, Int.negSucc 1030741537720, Int.ofNat 774451631184,
    Int.negSucc 481177517093, Int.ofNat 143292647214, Int.ofNat 173274975661, Int.negSucc 445745802716, Int.ofNat 636916997672, Int.negSucc 696771428344, Int.ofNat 670167332960, Int.negSucc 498839278336,
    Int.ofNat 316499038021, Int.negSucc 77759927569, Int.negSucc 79205941110, Int.ofNat 171368692047, Int.negSucc 185203555744, Int.ofNat 93962312761, Int.negSucc 39677578755, Int.negSucc 49538813801,
    Int.ofNat 26852234309, Int.ofNat 39825406797, Int.negSucc 119499023401, Int.ofNat 221083873365, Int.negSucc 188702192747, Int.ofNat 100758555098, Int.ofNat 67230035782, Int.negSucc 247986143868,
    Int.ofNat 315779727852, Int.negSucc 240573652566, Int.ofNat 69333897814, Int.ofNat 169488606142, Int.negSucc 306824820077, Int.ofNat 227983219797, Int.negSucc 91548487584, Int.negSucc 88144127628,
    Int.ofNat 210405033966, Int.negSucc 106498792524, Int.ofNat 51777239173, Int.negSucc 33380830227, Int.negSucc 38659233353, Int.ofNat 146299295767, Int.negSucc 170173082840, Int.negSucc 55746507107,
    Int.ofNat 219053053162, Int.ofNat 44689198480, Int.negSucc 54086214318, Int.negSucc 53164484718, Int.negSucc 58611840336, Int.negSucc 19459452607, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 619510204343, Int.negSucc 1258099825957, Int.ofNat 1245332225494, Int.negSucc 1267698762380, Int.ofNat 1253206337685, Int.negSucc 1264690918818, Int.ofNat 1230542533880, Int.negSucc 1207407714102,
    Int.ofNat 1129686016755, Int.negSucc 1044439823892, Int.ofNat 902759845984, Int.negSucc 737047182180, Int.ofNat 530829639469, Int.negSucc 294485631229, Int.ofNat 60412724350, Int.ofNat 193236486020,
    Int.negSucc 378475981752, Int.ofNat 560494420482, Int.negSucc 611805051778, Int.ofNat 643841393215, Int.negSucc 533211491145, Int.ofNat 414760824329, Int.negSucc 223544934084, Int.ofNat 57679641070,
    Int.ofNat 60773955413, Int.negSucc 142248069167, Int.ofNat 103496057520, Int.negSucc 73146320714, Int.negSucc 27022374882, Int.ofNat 58050267629, Int.negSucc 42289877871, Int.negSucc 22156489243,
    Int.ofNat 157312861572, Int.negSucc 233127945923, Int.ofNat 264136196176, Int.negSucc 187208803875, Int.ofNat 5129319275, Int.ofNat 179499625388, Int.negSucc 307278350268, Int.ofNat 337446964258,
    Int.negSucc 173686160593, Int.negSucc 15276508341, Int.ofNat 182153280337, Int.negSucc 290308177922, Int.ofNat 182285261290, Int.negSucc 59874816476, Int.negSucc 25300120160, Int.ofNat 140033323445,
    Int.negSucc 132773605741, Int.ofNat 121850635995, Int.negSucc 75681484159, Int.negSucc 41921739605, Int.ofNat 199506455719, Int.negSucc 204016888170, Int.negSucc 80841985263, Int.ofNat 215400984520,
    Int.ofNat 52474832530, Int.negSucc 14870799094, Int.negSucc 46309862684, Int.negSucc 80033100471, Int.negSucc 27605269977, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 407411652822, Int.ofNat 823097986332, Int.negSucc 786742496121, Int.ofNat 767788201216, Int.negSucc 698556936214, Int.ofNat 649891464656, Int.negSucc 541632550753, Int.ofNat 461129679896,
    Int.negSucc 312216803302, Int.ofNat 204450401177, Int.negSucc 26033726002, Int.negSucc 90881894370, Int.ofNat 268059031078, Int.negSucc 360475427123, Int.ofNat 488245722040, Int.negSucc 517239648198,
    Int.ofNat 548951060157, Int.negSucc 495465154574, Int.ofNat 419523990385, Int.negSucc 311190032055, Int.ofNat 176323511222, Int.negSucc 84890603558, Int.negSucc 19064888881, Int.ofNat 32140785341,
    Int.negSucc 47192604770, Int.ofNat 2799995081, Int.ofNat 31315983041, Int.negSucc 34304981282, Int.ofNat 17911797307, Int.ofNat 72335647594, Int.negSucc 160198111800, Int.ofNat 239236004482,
    Int.negSucc 276047038577, Int.ofNat 198058159498, Int.negSucc 76168692707, Int.negSucc 93643994066, Int.ofNat 261468984660, Int.negSucc 283493432947, Int.ofNat 271994697794, Int.negSucc 120826264304,
    Int.negSucc 58936827127, Int.ofNat 140308877769, Int.negSucc 231301885605, Int.ofNat 191263310613, Int.negSucc 93631603689, Int.ofNat 33235404942, Int.ofNat 101595774618, Int.negSucc 202114617518,
    Int.ofNat 209320217641, Int.negSucc 64354932508, Int.negSucc 90162450496, Int.ofNat 210277754970, Int.negSucc 190147730511, Int.negSucc 75777931970, Int.ofNat 175648004368, Int.ofNat 40612577197,
    Int.ofNat 41623669451, Int.negSucc 30428190997, Int.negSucc 105073708512, Int.negSucc 37643549970, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 46068839288, Int.negSucc 60149578558, Int.ofNat 64730551654, Int.negSucc 7080374681, Int.negSucc 14921648091, Int.ofNat 93184085737, Int.negSucc 137384736164, Int.ofNat 225825617722,
    Int.negSucc 282279813892, Int.ofNat 363250102966, Int.negSucc 415362979738, Int.ofNat 465278088507, Int.negSucc 492488956277, Int.ofNat 489340413355, Int.negSucc 475653330240, Int.ofNat 412943178136,
    Int.negSucc 358997190968, Int.ofNat 258852503411, Int.negSucc 188022096314, Int.ofNat 98354099692, Int.negSucc 44652542258, Int.ofNat 8965501871, Int.ofNat 12457879087, Int.ofNat 1996852067,
    Int.ofNat 10025269362, Int.negSucc 4870174616, Int.ofNat 41610528397, Int.negSucc 98172096908, Int.ofNat 146538065889, Int.negSucc 225480255047, Int.ofNat 219181517551, Int.negSucc 205967850613,
    Int.ofNat 117526087382, Int.ofNat 26451643741, Int.negSucc 115775780279, Int.ofNat 253062990759, Int.negSucc 249614406193, Int.ofNat 213769262454, Int.negSucc 136400240465, Int.negSucc 32748453520,
    Int.ofNat 122158074726, Int.negSucc 216346763800, Int.ofNat 257016257063, Int.negSucc 164675716134, Int.ofNat 29077292204, Int.ofNat 136079398372, Int.negSucc 266923752288, Int.ofNat 261109440974,
    Int.negSucc 15957748788, Int.negSucc 151338969046, Int.ofNat 178076034974, Int.negSucc 143741922175, Int.negSucc 36094527652, Int.ofNat 108090921497, Int.ofNat 6465296923, Int.ofNat 111178332195,
    Int.negSucc 5266534336, Int.negSucc 132662554889, Int.negSucc 49354876627, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 206924006069, Int.negSucc 427431607457, Int.ofNat 424170196249, Int.negSucc 447326437181, Int.ofNat 450814357323, Int.negSucc 478201975725, Int.ofNat 481066964946, Int.negSucc 502928761277,
    Int.ofNat 495381845203, Int.negSucc 499112124962, Int.ofNat 472158531350, Int.negSucc 446374400133, Int.ofNat 397112112385, Int.negSucc 338186946626, Int.ofNat 275147792158, Int.negSucc 193354778782,
    Int.ofNat 136710769838, Int.negSucc 56115097574, Int.ofNat 27112169144, Int.ofNat 25747153963, Int.negSucc 24439899854, Int.ofNat 39338061696, Int.negSucc 35892494289, Int.ofNat 29043045813,
    Int.negSucc 63683294787, Int.ofNat 62977502067, Int.negSucc 138252691977, Int.ofNat 151528576015, Int.negSucc 201766349249, Int.ofNat 203362936730, Int.negSucc 146312883506, Int.ofNat 104493882106,
    Int.ofNat 48486331093, Int.negSucc 127295386584, Int.ofNat 239503241191, Int.negSucc 289183149094, Int.ofNat 232874361764, Int.negSucc 161433416849, Int.negSucc 15435444391, Int.ofNat 187606428281,
    Int.negSucc 283260420744, Int.ofNat 310995523393, Int.negSucc 194961665059, Int.negSucc 42639824290, Int.ofNat 222809604766, Int.negSucc 280986464254, Int.ofNat 245850080964, Int.ofNat 28623683197,
    Int.negSucc 185071662864, Int.ofNat 126025497815, Int.negSucc 95101980590, Int.ofNat 28463255890, Int.ofNat 31024280307, Int.negSucc 46464532395, Int.ofNat 185864624147, Int.ofNat 27590378511,
    Int.negSucc 161104883209, Int.negSucc 62230061834, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_5_r2_e0_p6 : List (List Int) := [
  [
    Int.negSucc 218247333216, Int.ofNat 452524140899, Int.negSucc 429600966882, Int.ofNat 439557844726, Int.negSucc 406824224435, Int.ofNat 409534766641, Int.negSucc 363087046383, Int.ofNat 356574880974,
    Int.negSucc 293965915010, Int.ofNat 277539125995, Int.negSucc 201288222980, Int.ofNat 177779952947, Int.negSucc 98558505375, Int.ofNat 74999302147, Int.negSucc 11550509528, Int.negSucc 3971744885,
    Int.ofNat 31582120313, Int.negSucc 37371293226, Int.ofNat 21443053062, Int.negSucc 29260422086, Int.negSucc 12395297721, Int.negSucc 19061047779, Int.negSucc 7430424755, Int.negSucc 57663054558,
    Int.ofNat 81509196853, Int.negSucc 151367457944, Int.ofNat 213174012893, Int.negSucc 222039593536, Int.ofNat 250472719521, Int.negSucc 151999900032, Int.ofNat 76374408509, Int.ofNat 82834527995,
    Int.negSucc 227851271388, Int.ofNat 311509057700, Int.negSucc 360068360784, Int.ofNat 267432877829, Int.negSucc 99803967352, Int.negSucc 92729489799, Int.ofNat 299993463494, Int.negSucc 372475368704,
    Int.ofNat 288000483413, Int.negSucc 135644178252, Int.negSucc 128116809765, Int.ofNat 297035966051, Int.negSucc 239787974556, Int.ofNat 178876731019, Int.ofNat 34205397773, Int.negSucc 169432552215,
    Int.ofNat 89165561941, Int.negSucc 75391541850, Int.ofNat 96193155003, Int.negSucc 32194379863, Int.negSucc 108498382171, Int.ofNat 255145986268, Int.ofNat 64648106864, Int.negSucc 188207992025,
    Int.negSucc 75470500522, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 75681315008, Int.negSucc 127493579941, Int.ofNat 143246374895, Int.negSucc 113400726817, Int.ofNat 119865533883, Int.negSucc 87604321598, Int.ofNat 84691519645, Int.negSucc 55760891798,
    Int.ofNat 44919605890, Int.negSucc 27519539961, Int.ofNat 11857360864, Int.negSucc 15092547275, Int.negSucc 1787424169, Int.negSucc 27458676493, Int.ofNat 10523429745, Int.negSucc 60080133392,
    Int.ofNat 38409425238, Int.negSucc 85676590768, Int.ofNat 48930145134, Int.negSucc 58715922279, Int.negSucc 449589552, Int.ofNat 53862679504, Int.negSucc 123507329663, Int.ofNat 222601414872,
    Int.negSucc 261439338039, Int.ofNat 330330134003, Int.negSucc 286338685795, Int.ofNat 234877864874, Int.negSucc 97975089502, Int.negSucc 76322860195, Int.ofNat 228457907556, Int.negSucc 376124446289,
    Int.ofNat 410824489731, Int.negSucc 342409149510, Int.ofNat 201249648487, Int.ofNat 52104873110, Int.negSucc 243921308478, Int.ofNat 365817309141, Int.negSucc 390032179674, Int.ofNat 196369114332,
    Int.negSucc 17087161748, Int.negSucc 167951076892, Int.ofNat 307649998849, Int.negSucc 184686591656, Int.ofNat 110907872554, Int.negSucc 1882971362, Int.negSucc 116694027700, Int.ofNat 94711374857,
    Int.negSucc 100851369837, Int.ofNat 141566998061, Int.negSucc 60643144444, Int.negSucc 165987763290, Int.ofNat 307908897890, Int.ofNat 100948964711, Int.negSucc 211537056806, Int.negSucc 88048917276,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 49776285988, Int.ofNat 70777236210, Int.negSucc 101063777476, Int.ofNat 72787082490, Int.negSucc 106191503250, Int.ofNat 78326443816, Int.negSucc 116202123821, Int.ofNat 89420938178,
    Int.negSucc 131330287216, Int.ofNat 106250904793, Int.negSucc 147720202390, Int.ofNat 123412416060, Int.negSucc 153742056191, Int.ofNat 126187839749, Int.negSucc 128548436796, Int.ofNat 90855834868,
    Int.negSucc 48216637635, Int.negSucc 4898045086, Int.ofNat 95694208628, Int.negSucc 158449410118, Int.ofNat 269029426059, Int.negSucc 315468426355, Int.ofNat 381213612880, Int.negSucc 369327432450,
    Int.ofNat 320195614996, Int.negSucc 220988931239, Int.ofNat 49944474817, Int.ofNat 108359970424, Int.negSucc 291467492328, Int.ofNat 408342077422, Int.negSucc 430158422133, Int.ofNat 396347119409,
    Int.negSucc 201643563305, Int.ofNat 20775994448, Int.ofNat 197424075364, Int.negSucc 360315754574, Int.ofNat 342491439643, Int.negSucc 309576548493, Int.ofNat 105630565908, Int.ofNat 82443505052,
    Int.negSucc 155296365831, Int.ofNat 262310842777, Int.negSucc 166462020245, Int.ofNat 88253638999, Int.negSucc 46370402158, Int.negSucc 66946906611, Int.ofNat 145862136850, Int.negSucc 163706188363,
    Int.ofNat 145835032400, Int.negSucc 43163488145, Int.negSucc 205215110228, Int.ofNat 334944872051, Int.ofNat 130998415790, Int.negSucc 228765864613, Int.negSucc 98830417350, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 102672047871, Int.negSucc 212398401574, Int.ofNat 204188740623, Int.negSucc 207894758933, Int.ofNat 199416532226, Int.negSucc 196174865278, Int.ofNat 186857237561, Int.negSucc 171548119485,
    Int.ofNat 159023126283, Int.negSucc 125439478217, Int.ofNat 105462612634, Int.negSucc 48185394529, Int.ofNat 15727160454, Int.ofNat 65644753377, Int.negSucc 113033084422, Int.ofNat 207455589574,
    Int.negSucc 263796681298, Int.ofNat 343288261943, Int.negSucc 388488095385, Int.ofNat 410992477541, Int.negSucc 412084160455, Int.ofNat 341442534393, Int.negSucc 268849095171, Int.ofNat 111106910411,
    Int.ofNat 30550997154, Int.negSucc 199167466359, Int.ofNat 346701816384, Int.negSucc 405542354729, Int.ofNat 456874145685, Int.negSucc 340266684591, Int.ofNat 234916771826, Int.negSucc 31319174973,
    Int.negSucc 163376753589, Int.ofNat 260228677147, Int.negSucc 370919438084, Int.ofNat 280717209624, Int.negSucc 196052925484, Int.ofNat 66631222488, Int.ofNat 116423070015, Int.negSucc 140752648100,
    Int.ofNat 218356313625, Int.negSucc 199614992224, Int.ofNat 115513730724, Int.negSucc 53089137620, Int.negSucc 62979110117, Int.ofNat 219028850205, Int.negSucc 234833261359, Int.ofNat 105135335484,
    Int.ofNat 17411401888, Int.negSucc 216652126157, Int.ofNat 331183077289, Int.ofNat 149959021243, Int.negSucc 238054912106, Int.negSucc 106736850738, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2784449289, Int.ofNat 21554522047, Int.ofNat 4329799304, Int.ofNat 809981418, Int.ofNat 34473292157, Int.negSucc 41823758614, Int.ofNat 85668992433, Int.negSucc 107456661673,
    Int.ofNat 157355906149, Int.negSucc 194523885098, Int.ofNat 244487186228, Int.negSucc 294523313922, Int.ofNat 333340313509, Int.negSucc 386996004213, Int.ofNat 398072023304, Int.negSucc 436909813344,
    Int.ofNat 402199396738, Int.negSucc 400470078127, Int.ofNat 310701467178, Int.negSucc 245714111495, Int.ofNat 115137554994, Int.ofNat 13392125851, Int.negSucc 137832973688, Int.ofNat 289076763517,
    Int.negSucc 341198096561, Int.ofNat 436410138370, Int.negSucc 375149797118, Int.ofNat 341364439419, Int.negSucc 200121795729, Int.ofNat 39953522469, Int.ofNat 79299965513, Int.negSucc 255362514457,
    Int.ofNat 271229654615, Int.negSucc 316343810964, Int.ofNat 251708102720, Int.negSucc 126032105235, Int.ofNat 54449439062, Int.ofNat 115084374727, Int.negSucc 179113595540, Int.ofNat 227644985752,
    Int.negSucc 246923399854, Int.ofNat 150195944033, Int.ofNat 4020472979, Int.negSucc 122347034513, Int.ofNat 276273594880, Int.negSucc 277125871583, Int.ofNat 32182510264, Int.ofNat 104920795071,
    Int.negSucc 197976816298, Int.ofNat 296987679585, Int.ofNat 154780454327, Int.negSucc 238372749222, Int.negSucc 110922609591, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 165363666974, Int.ofNat 303687544267, Int.negSucc 338344096832, Int.ofNat 317080575921, Int.negSucc 359646647927, Int.ofNat 341056813424, Int.negSucc 389548307444, Int.ofNat 369286746519,
    Int.negSucc 418304414339, Int.ofNat 390883329645, Int.negSucc 430471330314, Int.ofNat 389972438809, Int.negSucc 405483975086, Int.ofNat 347503087743, Int.negSucc 322145692673, Int.ofNat 247259301004,
    Int.negSucc 169028991610, Int.ofNat 86862590805, Int.ofNat 40242257807, Int.negSucc 109358115778, Int.ofNat 254564381705, Int.negSucc 284831577624, Int.ofNat 390856791271, Int.negSucc 365051498422,
    Int.ofNat 370900959906, Int.negSucc 296242502691, Int.ofNat 181174301285, Int.negSucc 90950507475, Int.negSucc 88435661322, Int.ofNat 156104099772, Int.negSucc 281354098362, Int.ofNat 306119402493,
    Int.negSucc 281706724910, Int.ofNat 251537074221, Int.negSucc 98410905809, Int.negSucc 2463112397, Int.ofNat 149624466242, Int.negSucc 270328107731, Int.ofNat 285286148698, Int.negSucc 247422268496,
    Int.ofNat 133785437216, Int.ofNat 111472982500, Int.negSucc 224456503758, Int.ofNat 285529522370, Int.negSucc 262836265641, Int.negSucc 49226296972, Int.ofNat 195233269503, Int.negSucc 154687629766,
    Int.ofNat 238101829694, Int.ofNat 144925667607, Int.negSucc 229683394401, Int.negSucc 110922609591, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 190435423772, Int.negSucc 401003027591, Int.ofNat 379488705380, Int.negSucc 395171894649, Int.ofNat 373635493189, Int.negSucc 379797217293, Int.ofNat 358264259288, Int.negSucc 347833980934,
    Int.ofNat 325406833536, Int.negSucc 290104268361, Int.ofNat 265505231662, Int.negSucc 198060540566, Int.ofNat 170430435517, Int.negSucc 68732457826, Int.ofNat 38701149442, Int.ofNat 88539668734,
    Int.negSucc 117755533866, Int.ofNat 246205773068, Int.negSucc 268215766976, Int.ofNat 358827806515, Int.negSucc 364568428917, Int.ofNat 375775435662, Int.negSucc 355355187498, Int.ofNat 267442295822,
    Int.negSucc 213644397357, Int.ofNat 54414122943, Int.ofNat 30317606255, Int.negSucc 181838885980, Int.ofNat 272652012242, Int.negSucc 324247805921, Int.ofNat 363561117822, Int.negSucc 277660049646,
    Int.ofNat 200263005669, Int.negSucc 37883266073, Int.negSucc 138744932061, Int.ofNat 252397309477, Int.negSucc 351443765717, Int.ofNat 328098193810, Int.negSucc 164358082620, Int.ofNat 35870030760,
    Int.ofNat 223408537208, Int.negSucc 320573184301, Int.ofNat 236832641917, Int.negSucc 186258669499, Int.negSucc 114108679939, Int.ofNat 264176155201, Int.negSucc 98112976499, Int.ofNat 164249645337,
    Int.ofNat 122468780236, Int.negSucc 212952997837, Int.negSucc 106736850738, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 28460334430, Int.ofNat 84488893912, Int.negSucc 30384312672, Int.ofNat 34429791542, Int.ofNat 49235907518, Int.negSucc 65895842261, Int.ofNat 180748132281, Int.negSucc 214660225395,
    Int.ofNat 358124627089, Int.negSucc 403570820053, Int.ofNat 564842429352, Int.negSucc 611806151198, Int.ofNat 767630504121, Int.negSucc 800186064646, Int.ofNat 913037172556, Int.negSucc 909638354353,
    Int.ofNat 932599574683, Int.negSucc 870255432119, Int.ofNat 763149775419, Int.negSucc 627120466348, Int.ofNat 384334915547, Int.negSucc 182810382574, Int.negSucc 137458560373, Int.ofNat 358839900400,
    Int.negSucc 628577161560, Int.ofNat 784007703629, Int.negSucc 851979298003, Int.ofNat 841478536742, Int.negSucc 636003386637, Int.ofNat 412295517421, Int.negSucc 41014740555, Int.negSucc 302495346823,
    Int.ofNat 570933287346, Int.negSucc 778591408855, Int.ofNat 718081038275, Int.negSucc 545207065589, Int.ofNat 225917896848, Int.ofNat 223672878696, Int.negSucc 450536527360, Int.ofNat 650646537204,
    Int.negSucc 553652271054, Int.ofNat 196309090593, Int.ofNat 26778834687, Int.negSucc 366344933722, Int.ofNat 424244935701, Int.negSucc 132184953903, Int.ofNat 96998130869, Int.ofNat 167010653478,
    Int.negSucc 189974056657, Int.negSucc 98830417350, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_5_r2_e0_M : List (List Int) := c2_LHA_5_r2_e0_p0 ++ c2_LHA_5_r2_e0_p1 ++ c2_LHA_5_r2_e0_p2 ++ c2_LHA_5_r2_e0_p3 ++ c2_LHA_5_r2_e0_p4 ++ c2_LHA_5_r2_e0_p5 ++ c2_LHA_5_r2_e0_p6
private def c2_LHA_5_r2_e0 : List (List Int) × Nat := (c2_LHA_5_r2_e0_M, 293678440918213532)
private def c2_LHA_5_r2 : List (List (List Int) × Nat) := [c2_LHA_5_r2_e0]

private def c2_LHA_5_r3_e0_p0 : List (List Int) := [
  [
    Int.negSucc 30899926347945178, Int.ofNat 56294313150588545, Int.negSucc 41720635284446992, Int.ofNat 23026507404487909, Int.negSucc 5986116368204725, Int.negSucc 5154282337773817, Int.ofNat 9074538727074306, Int.negSucc 7291768093856182,
    Int.ofNat 2870812317062468, Int.ofNat 1229078825183981, Int.negSucc 3319638634604742, Int.ofNat 3243645665828811, Int.negSucc 1868583564042543, Int.ofNat 295248030611066, Int.ofNat 741767356253553, Int.negSucc 1060946230308071,
    Int.ofNat 876279746317742, Int.negSucc 516161217096291, Int.ofNat 214890354092352, Int.negSucc 51568885535169, Int.negSucc 2203177577347, Int.ofNat 5574683037091, Int.ofNat 326866835941, Int.negSucc 1796520040520,
    Int.ofNat 296707183416, Int.ofNat 642466273889, Int.negSucc 328154745641, Int.negSucc 179807963449, Int.ofNat 234351164081, Int.ofNat 453923876, Int.negSucc 118693777786, Int.ofNat 60109883042,
    Int.ofNat 30374168521, Int.negSucc 37040850035, Int.negSucc 6017903967, Int.ofNat 18447534036, Int.negSucc 2507903417, Int.negSucc 20582211211, Int.ofNat 6797503748, Int.ofNat 9147797310,
    Int.negSucc 15200480728, Int.ofNat 301675564, Int.ofNat 17595852126, Int.negSucc 12539126450, Int.ofNat 723528817, Int.ofNat 19347431053, Int.negSucc 17099402546, Int.ofNat 2720074069,
    Int.ofNat 13103392937, Int.negSucc 22084067564, Int.ofNat 1514155355, Int.ofNat 10328636256, Int.negSucc 15512530075, Int.ofNat 1639489528, Int.ofNat 18164312964, Int.ofNat 688066919,
    Int.negSucc 10030719106, Int.ofNat 5140818563, Int.ofNat 6262775915, Int.negSucc 22090141282, Int.negSucc 17719835075, Int.ofNat 21115263453, Int.ofNat 26423277880, Int.negSucc 335316077,
    Int.negSucc 17793658445, Int.negSucc 14436920351, Int.ofNat 881778515, Int.ofNat 8050171584, Int.ofNat 1752549448, Int.negSucc 3821139770, Int.negSucc 3696870236, Int.negSucc 588678715,
    Int.ofNat 2952763380, Int.ofNat 4050230624, Int.ofNat 3389618679, Int.ofNat 2240835068, Int.ofNat 1152885832, Int.ofNat 534730634, Int.ofNat 202102859, Int.ofNat 71777599
],
  [
    Int.ofNat 45256198532552110, Int.negSucc 81444258744264478, Int.ofNat 57597424639416656, Int.negSucc 27481633171429513, Int.ofNat 907992903088783, Int.ofNat 15132053602458301, Int.negSucc 18838679396102107, Int.ofNat 13309891227262654,
    Int.negSucc 4146772297179881, Int.negSucc 3506038243724779, Int.ofNat 6957289925031886, Int.negSucc 6298012138988377, Int.ofNat 3370353571021724, Int.negSucc 287425677006720, Int.negSucc 1631443955907919, Int.ofNat 2137096464531795,
    Int.negSucc 1702189151211675, Int.ofNat 973959091671582, Int.negSucc 390851734995957, Int.ofNat 85809842789787, Int.ofNat 8765042973329, Int.negSucc 10984483829796, Int.negSucc 1150881738427, Int.ofNat 3570088863478,
    Int.negSucc 388187085159, Int.negSucc 1370514652835, Int.ofNat 670466282304, Int.ofNat 370164062298, Int.negSucc 444854744768, Int.ofNat 18754886049, Int.ofNat 198153250545, Int.negSucc 52787535382,
    Int.negSucc 101940770416, Int.ofNat 74707528090, Int.ofNat 41157591554, Int.negSucc 99801937267, Int.ofNat 42412260336, Int.ofNat 15002221200, Int.negSucc 48195029514, Int.ofNat 29593542833,
    Int.negSucc 18646477576, Int.ofNat 8550826462, Int.ofNat 11331143853, Int.negSucc 22680035958, Int.ofNat 34251536253, Int.negSucc 1830797962, Int.negSucc 19405368056, Int.ofNat 23664497605,
    Int.negSucc 4501041485, Int.negSucc 26411859861, Int.ofNat 3558996688, Int.ofNat 12657756462, Int.negSucc 23315270115, Int.negSucc 3350368612, Int.ofNat 42461498186, Int.negSucc 2420985282,
    Int.negSucc 22783815041, Int.ofNat 20874907468, Int.ofNat 1197421284, Int.negSucc 43404486136, Int.negSucc 24790492292, Int.ofNat 31826737313, Int.ofNat 54075138778, Int.ofNat 5685475541,
    Int.negSucc 42330144385, Int.negSucc 27396875852, Int.ofNat 4736070247, Int.ofNat 12992008744, Int.ofNat 4618824448, Int.negSucc 7181065018, Int.negSucc 8385908588, Int.negSucc 424616723,
    Int.ofNat 5705619345, Int.ofNat 8045112741, Int.ofNat 6908638690, Int.ofNat 4349272191, Int.ofNat 2364021316, Int.ofNat 1030093949, Int.ofNat 414723910, Int.ofNat 137652816
],
  [
    Int.negSucc 5360348320366382, Int.ofNat 6600246626915234, Int.ofNat 3789160750041617, Int.negSucc 15562952292737608, Int.ofNat 23425005521665320, Int.negSucc 24231495633335603, Int.ofNat 18254185247777520, Int.negSucc 8613355185159776,
    Int.negSucc 592569463381962, Int.ofNat 6301382800118847, Int.negSucc 7600585416391171, Int.ofNat 5571292890826284, Int.negSucc 2244003111885186, Int.negSucc 580603699889518, Int.ofNat 2023637055715343, Int.negSucc 2149260138665202,
    Int.ofNat 1539069194376486, Int.negSucc 800236927317157, Int.ofNat 279476088135491, Int.negSucc 38220896371496, Int.negSucc 19800144673878, Int.ofNat 9964035681322, Int.ofNat 2646986014691, Int.negSucc 3524096228362,
    Int.negSucc 21551452393, Int.ofNat 1419613771501, Int.negSucc 459159264169, Int.negSucc 483899403697, Int.ofNat 430725823622, Int.ofNat 69601153766, Int.negSucc 246134114279, Int.ofNat 91241574647,
    Int.ofNat 74788699327, Int.negSucc 63203491920, Int.negSucc 25565093195, Int.ofNat 36766191973, Int.ofNat 3530521149, Int.negSucc 46565108746, Int.ofNat 12798234502, Int.ofNat 20939006744,
    Int.negSucc 31010791188, Int.ofNat 465853011, Int.ofNat 34315987092, Int.negSucc 23227428913, Int.ofNat 945361294, Int.ofNat 37102241086, Int.negSucc 32367385417, Int.ofNat 4789149463,
    Int.ofNat 25153776883, Int.negSucc 43366123872, Int.ofNat 3294587210, Int.ofNat 20271092850, Int.negSucc 31306559318, Int.ofNat 4490296992, Int.ofNat 36398285407, Int.ofNat 28850888,
    Int.negSucc 19388468888, Int.ofNat 10551382435, Int.ofNat 11248019632, Int.negSucc 44248258923, Int.negSucc 34372142860, Int.ofNat 43368970123, Int.ofNat 52695243430, Int.negSucc 2327405069,
    Int.negSucc 36180465238, Int.negSucc 28000278312, Int.ofNat 2306035597, Int.ofNat 16070850131, Int.ofNat 3260929413, Int.negSucc 7861274131, Int.negSucc 7293055121, Int.negSucc 967726606,
    Int.ofNat 6011938431, Int.ofNat 8121452045, Int.ofNat 6728252359, Int.ofNat 4420126549, Int.ofNat 2263322354, Int.ofNat 1043525829, Int.ofNat 393193204, Int.ofNat 138734999
],
  [
    Int.negSucc 34863714972998211, Int.ofNat 68073693102320523, Int.negSucc 62877805058998209, Int.ofNat 53770178701907616, Int.negSucc 40990652860434483, Int.ofNat 25952492395913591, Int.negSucc 11134716965643100, Int.negSucc 737470365786856,
    Int.ofNat 7780448544806502, Int.negSucc 9685268711145399, Int.ofNat 7699571099425802, Int.negSucc 3921127615109951, Int.ofNat 339215407142873, Int.ofNat 1868514122781977, Int.negSucc 2507686964568087, Int.ofNat 2067550570313082,
    Int.negSucc 1235757000824917, Int.ofNat 519592448400688, Int.negSucc 113544443122468, Int.negSucc 26361173931584, Int.ofNat 31386572300437, Int.negSucc 6592420481424, Int.negSucc 4983424796192, Int.ofNat 3153074906398,
    Int.ofNat 844742484051, Int.negSucc 1557708813970, Int.ofNat 253679919592, Int.ofNat 593323659964, Int.negSucc 347574609069, Int.negSucc 119958413539, Int.ofNat 209063851339, Int.ofNat 7247702532,
    Int.negSucc 130460357690, Int.ofNat 54706247893, Int.ofNat 63507731276, Int.negSucc 97179151365, Int.ofNat 26921657292, Int.ofNat 21154343744, Int.negSucc 42068984244, Int.ofNat 23580205657,
    Int.negSucc 19572134374, Int.ofNat 13468332747, Int.ofNat 10514483735, Int.negSucc 26859043140, Int.ofNat 38866619185, Int.negSucc 2459026723, Int.negSucc 23344163273, Int.ofNat 27987059834,
    Int.negSucc 6457737075, Int.negSucc 28552188851, Int.ofNat 7110953192, Int.ofNat 11008574563, Int.negSucc 23944201479, Int.negSucc 729336844, Int.ofNat 42143980591, Int.negSucc 4116616201,
    Int.negSucc 22893077319, Int.ofNat 22217608923, Int.negSucc 359510724, Int.negSucc 45656179056, Int.negSucc 21477158130, Int.ofNat 34970296700, Int.ofNat 52015336180, Int.ofNat 3110071853,
    Int.negSucc 42940411970, Int.negSucc 26494138204, Int.ofNat 6196824793, Int.ofNat 13064258221, Int.ofNat 3807164919, Int.negSucc 7420939321, Int.negSucc 8191156187, Int.negSucc 72064723,
    Int.ofNat 5977923452, Int.ofNat 8053559504, Int.ofNat 6809569954, Int.ofNat 4232218578, Int.ofNat 2273183756, Int.ofNat 983167214, Int.ofNat 390936779, Int.ofNat 129090369
],
  [
    Int.ofNat 53454670305603588, Int.negSucc 101009348280902535, Int.ofNat 84575762187804249, Int.negSucc 61086612977448535, Int.ofNat 35338829144045062, Int.negSucc 12201349765735346, Int.negSucc 4640062282452481, Int.ofNat 13550278883695296,
    Int.negSucc 15129347229887789, Int.ofNat 11665999297035910, Int.negSucc 6110219143300165, Int.ofNat 1004877415618247, Int.ofNat 2204357582064657, Int.negSucc 3284233447312317, Int.ofNat 2844700732328993, Int.negSucc 1772837444870901,
    Int.ofNat 769961464220883, Int.negSucc 155913982601039, Int.negSucc 76820006981522, Int.ofNat 88710532396310, Int.negSucc 36058676708313, Int.negSucc 286735176475, Int.ofNat 7638340419803, Int.negSucc 2209511329808,
    Int.negSucc 1833623725004, Int.ofNat 1494733609852, Int.ofNat 215343126256, Int.negSucc 763175039395, Int.ofNat 251316125905, Int.ofNat 261752174173, Int.negSucc 239362552235, Int.negSucc 2250889800,
    Int.ofNat 104414196443, Int.negSucc 22731952228, Int.negSucc 62843818597, Int.ofNat 30793443740, Int.ofNat 29854531963, Int.negSucc 59925200284, Int.ofNat 8703967210, Int.ofNat 28136404787,
    Int.negSucc 31608150524, Int.ofNat 76962597, Int.ofNat 30727818984, Int.negSucc 17187074847, Int.negSucc 80409462, Int.ofNat 31460339257, Int.negSucc 26483562926, Int.ofNat 3127584407,
    Int.ofNat 21395633555, Int.negSucc 40564252608, Int.ofNat 4180236115, Int.ofNat 18806122490, Int.negSucc 31884021061, Int.ofNat 8134502451, Int.ofNat 36382274050, Int.negSucc 4019790664,
    Int.negSucc 17210288180, Int.ofNat 11327466154, Int.ofNat 7179179344, Int.negSucc 44201494005, Int.negSucc 30850091487, Int.ofNat 46471924891, Int.ofNat 51962509342, Int.negSucc 7191663307,
    Int.negSucc 37821599426, Int.negSucc 25287085994, Int.ofNat 3910503992, Int.ofNat 15870186541, Int.ofNat 2515634318, Int.negSucc 8469910973, Int.negSucc 6969392581, Int.negSucc 334626323,
    Int.ofNat 6317296485, Int.ofNat 8168387473, Int.ofNat 6570744214, Int.ofNat 4235707164, Int.ofNat 2138728253, Int.ofNat 968386109, Int.ofNat 361581640, Int.ofNat 125073051
],
  [
    Int.negSucc 42467393991899067, Int.ofNat 77714645667120080, Int.negSucc 58161082638538748, Int.ofNat 31823719112729050, Int.negSucc 5706740621169752, Int.negSucc 14114170540267656, Int.ofNat 24322566851878954, Int.negSucc 24989117822681548,
    Int.ofNat 18902601983310577, Int.negSucc 10057231258931716, Int.ofNat 2031472104833054, Int.ofNat 3086394427576108, Int.negSucc 4931334523379384, Int.ofNat 4380444716966296, Int.negSucc 2760532576376788, Int.ofNat 1169138782315168,
    Int.negSucc 154855453949031, Int.negSucc 241758863409967, Int.ofNat 250041392568001, Int.negSucc 127310040477715, Int.ofNat 27372662786691, Int.ofNat 10598592826245, Int.negSucc 9525819655440, Int.ofNat 286164522473,
    Int.ofNat 3035967142393, Int.negSucc 1270320287225, Int.negSucc 689571636156, Int.ofNat 834723589769, Int.negSucc 36090914180, Int.negSucc 358320346700, Int.ofNat 166772186371, Int.ofNat 134283241990,
    Int.negSucc 160319861725, Int.ofNat 648226466, Int.ofNat 99723403188, Int.negSucc 80054414422, Int.negSucc 5428082129, Int.ofNat 27927026988, Int.negSucc 26259986710, Int.ofNat 12368271999,
    Int.negSucc 22987798958, Int.ofNat 22926810570, Int.ofNat 10127058057, Int.negSucc 35163045376, Int.ofNat 46529596838, Int.negSucc 2515732277, Int.negSucc 30983890136, Int.ofNat 35460727758,
    Int.negSucc 9606628798, Int.negSucc 32556909230, Int.ofNat 13744772334, Int.ofNat 7719984233, Int.negSucc 24844315179, Int.ofNat 4560567878, Int.ofNat 40909139647, Int.negSucc 7305009685,
    Int.negSucc 22760459199, Int.ofNat 24371603640, Int.negSucc 3418125207, Int.negSucc 49641615991, Int.negSucc 14755542069, Int.ofNat 41064850009, Int.ofNat 47392612354, Int.negSucc 2165861022,
    Int.negSucc 43638114245, Int.negSucc 24485253744, Int.ofNat 8909070874, Int.ofNat 13089493929, Int.ofNat 2160241151, Int.negSucc 7847400693, Int.negSucc 7723759121, Int.ofNat 629646326,
    Int.ofNat 6488764252, Int.ofNat 8046768346, Int.ofNat 6598076971, Int.ofNat 4000199933, Int.ofNat 2097321172, Int.ofNat 894018272, Int.ofNat 346590406, Int.ofNat 113297416
],
  [
    Int.ofNat 11355915533436591, Int.negSucc 17008804044354569, Int.ofNat 2070363059352696, Int.ofNat 16531597602708837, Int.negSucc 32187970165929836, Int.ofNat 39913147282205823, Int.negSucc 38096479057673106, Int.ofNat 28660834332916247,
    Int.negSucc 15759190590576760, Int.ofNat 3796917954699754, Int.ofNat 4245718698771978, Int.negSucc 7532927317356918, Int.ofNat 7049654941549368, Int.negSucc 4646483954357514, Int.ofNat 2045142944096084, Int.negSucc 247102661523506,
    Int.negSucc 536853550626329, Int.ofNat 598910074238731, Int.negSucc 361485482528349, Int.ofNat 125778957475691, Int.negSucc 4021767339296, Int.negSucc 21777741020737, Int.ofNat 9106058084386, Int.ofNat 2698913330315,
    Int.negSucc 3950938968313, Int.ofNat 559091798406, Int.ofNat 1383846117166, Int.negSucc 855360031022, Int.negSucc 206006211060, Int.ofNat 491325920055, Int.negSucc 124950475925, Int.negSucc 159325849986,
    Int.ofNat 107297035463, Int.ofNat 63401388724, Int.negSucc 108578303963, Int.ofNat 3588310790, Int.ofNat 72641291285, Int.negSucc 71790940873, Int.negSucc 2609443868, Int.ofNat 36750819811,
    Int.negSucc 28713163319, Int.ofNat 25729911, Int.ofNat 21583548281, Int.negSucc 5953059883, Int.ofNat 25388360, Int.ofNat 19421702983, Int.negSucc 15738173113, Int.ofNat 1439047492,
    Int.ofNat 13311580841, Int.negSucc 34754180913, Int.ofNat 5941866695, Int.ofNat 15433393280, Int.negSucc 31964125788, Int.ofNat 14152514979, Int.ofNat 35623478980, Int.negSucc 10700402267,
    Int.negSucc 13126808972, Int.ofNat 12493162779, Int.negSucc 290933728, Int.negSucc 43302706454, Int.negSucc 23967390003, Int.ofNat 50563055664, Int.ofNat 49804990735, Int.negSucc 14860757190,
    Int.negSucc 40064563158, Int.negSucc 20519363977, Int.ofNat 6484929178, Int.ofNat 15178121170, Int.ofNat 1241357199, Int.negSucc 9315320359, Int.negSucc 6361530561, Int.ofNat 726130337,
    Int.ofNat 6778841428, Int.ofNat 8194578899, Int.ofNat 6294704070, Int.ofNat 3930384707, Int.ofNat 1940392769, Int.ofNat 851874994, Int.ofNat 313437445, Int.ofNat 104796904
],
  [
    Int.ofNat 20521584048729081, Int.negSucc 43681353241033754, Int.ofNat 49953869145852665, Int.negSucc 55791479636595571, Int.ofNat 56799880974928166, Int.negSucc 50477134058210438, Int.ofNat 37401320331319146, Int.negSucc 20859507586845225,
    Int.ofNat 5242461794935032, Int.ofNat 5872944029130115, Int.negSucc 10997907153075631, Int.ofNat 10876592541150544, Int.negSucc 7661523157984379, Int.ofNat 3715897055229755, Int.negSucc 678800123055769, Int.negSucc 866680465921951,
    Int.ofNat 1169365721362876, Int.negSucc 829102693028915, Int.ofNat 376144505580813, Int.negSucc 79558934651932, Int.negSucc 28727364395283, Int.ofNat 29437258108472, Int.negSucc 5080497899919, Int.negSucc 6411470232327,
    Int.ofNat 4269753637279, Int.ofNat 562975143587, Int.negSucc 1915035676990, Int.ofNat 611536603260, Int.ofNat 587468062488, Int.negSucc 540347797819, Int.negSucc 33778157789, Int.ofNat 301595763058,
    Int.negSucc 131185494218, Int.negSucc 99756457406, Int.ofNat 123649002992, Int.negSucc 28622675031, Int.negSucc 50873980230, Int.ofNat 23304044215, Int.ofNat 3410195548, Int.negSucc 595817002,
    Int.negSucc 31253823039, Int.ofNat 34796004457, Int.ofNat 12742496562, Int.negSucc 46520245558, Int.ofNat 53428630662, Int.ofNat 180706702, Int.negSucc 41163470129, Int.ofNat 43295165162,
    Int.negSucc 12468891643, Int.negSucc 37513560405, Int.ofNat 22231553618, Int.ofNat 2863335063, Int.negSucc 25179668403, Int.ofNat 12431745024, Int.ofNat 37567328588, Int.negSucc 11459496465,
    Int.negSucc 21682127539, Int.ofNat 26139599342, Int.negSucc 7786356327, Int.negSucc 54118113057, Int.negSucc 4640140239, Int.ofNat 49514691087, Int.ofNat 39374493313, Int.negSucc 10262001799,
    Int.negSucc 43409022676, Int.negSucc 21006280578, Int.ofNat 12398000033, Int.ofNat 12830808215, Int.negSucc 318447452, Int.negSucc 8346284283, Int.negSucc 6843073385, Int.ofNat 1665124840,
    Int.ofNat 7165380809, Int.ofNat 7980142527, Int.ofNat 6252013968, Int.ofNat 3659079694, Int.ofNat 1848626463, Int.ofNat 771677305, Int.ofNat 287652165, Int.ofNat 92666805
]
]

private def c2_LHA_5_r3_e0_p1 : List (List Int) := [
  [
    Int.negSucc 36393263923950057, Int.ofNat 72465463213352849, Int.negSucc 70634090189627470, Int.ofNat 65305605854097238, Int.negSucc 54838963505886256, Int.ofNat 39329904878630904, Int.negSucc 21061991366367660, Int.ofNat 3733448960566899,
    Int.ofNat 9093453477388818, Int.negSucc 15455302348622257, Int.ofNat 15613094130268670, Int.negSucc 11622147869602541, Int.ofNat 6208731320123588, Int.negSucc 1609688270146937, Int.negSucc 1083997631013762, Int.ofNat 1913739538829420,
    Int.negSucc 1577906859566020, Int.ofNat 864552175283174, Int.negSucc 285883346474457, Int.ofNat 1624884078144, Int.ofNat 58787562322732, Int.negSucc 28482403489568, Int.negSucc 2812288897095, Int.ofNat 9810331869207,
    Int.negSucc 3305706490376, Int.negSucc 2186379195875, Int.ofNat 2352242178395, Int.negSucc 185107552858, Int.negSucc 918195382487, Int.ofNat 515950230257, Int.ofNat 191676189461, Int.negSucc 314316472166,
    Int.ofNat 12625743889, Int.ofNat 192875747765, Int.negSucc 124562584081, Int.negSucc 61845882587, Int.ofNat 119157119820, Int.negSucc 65599857277, Int.negSucc 23029365241, Int.ofNat 39257710199,
    Int.negSucc 17959411184, Int.ofNat 2874929068, Int.ofNat 2767539560, Int.ofNat 10466890838, Int.ofNat 4500932545, Int.negSucc 1842616300, Int.negSucc 15062898, Int.ofNat 1579193017,
    Int.negSucc 1064405201, Int.negSucc 24884162567, Int.ofNat 8934146104, Int.ofNat 9136714242, Int.negSucc 30279870868, Int.ofNat 22128771791, Int.ofNat 33124650814, Int.negSucc 19595862556,
    Int.negSucc 6762987209, Int.ofNat 13801404725, Int.negSucc 11802720632, Int.negSucc 40406083163, Int.negSucc 12442937770, Int.ofNat 53932541999, Int.ofNat 44833874173, Int.negSucc 24409313197,
    Int.negSucc 42078768229, Int.negSucc 13549050321, Int.ofNat 9801820263, Int.ofNat 13527113754, Int.negSucc 572365190, Int.negSucc 10123849034, Int.negSucc 5380808775, Int.ofNat 2194447506,
    Int.ofNat 7322535765, Int.ofNat 8127949628, Int.ofNat 5885503916, Int.ofNat 3511522860, Int.ofNat 1682616850, Int.ofNat 706390363, Int.ofNat 254843963, Int.ofNat 81086940
],
  [
    Int.ofNat 31164403308373030, Int.negSucc 60319475283920372, Int.ofNat 54108585091497130, Int.negSucc 43488084178609328, Int.ofNat 28977065487663033, Int.negSucc 12373614575832870, Int.negSucc 3410224765717093, Int.ofNat 15274428124861783,
    Int.negSucc 21148188783886841, Int.ofNat 20817892353324871, Int.negSucc 15913254446242320, Int.ofNat 9091180246054509, Int.negSucc 2891602579927292, Int.negSucc 1146915732878090, Int.ofNat 2751439391616720, Int.negSucc 2584601865638773,
    Int.ofNat 1634342803142692, Int.negSucc 690692775065611, Int.ofNat 118926643383400, Int.ofNat 80006031341305, Int.negSucc 72386115634661, Int.ofNat 16498231910337, Int.ofNat 12726133089933, Int.negSucc 11276769167581,
    Int.ofNat 869365853914, Int.ofNat 3860958223203, Int.negSucc 2179477371096, Int.negSucc 592749786425, Int.ofNat 1278164863971, Int.negSucc 349062907129, Int.negSucc 431096121728, Int.ofNat 385750964957,
    Int.ofNat 30880067874, Int.negSucc 220312270037, Int.ofNat 84759989612, Int.ofNat 69564073655, Int.negSucc 89673849230, Int.negSucc 8670101837, Int.ofNat 44891141658, Int.negSucc 7265643929,
    Int.negSucc 44884927709, Int.ofNat 42935109552, Int.ofNat 21568747088, Int.negSucc 56900258105, Int.ofNat 52803544416, Int.ofNat 7929546792, Int.negSucc 50593470896, Int.ofNat 46617219430,
    Int.negSucc 13155875468, Int.negSucc 41298076030, Int.ofNat 30208259491, Int.negSucc 3337897367, Int.negSucc 23511250675, Int.ofNat 22325727402, Int.ofNat 30457468642, Int.negSucc 15554681248,
    Int.negSucc 18650056796, Int.ofNat 25498322773, Int.negSucc 12988598136, Int.negSucc 56792442411, Int.ofNat 8349481716, Int.ofNat 58925190143, Int.ofNat 27188563841, Int.negSucc 21013681944,
    Int.negSucc 40874869272, Int.negSucc 15641710654, Int.ofNat 15849412122, Int.ofNat 11949481988, Int.negSucc 3503566535, Int.negSucc 8732302680, Int.negSucc 5381893404, Int.ofNat 2990903813,
    Int.ofNat 7889625712, Int.ofNat 7794532242, Int.ofNat 5749400365, Int.ofNat 3221324093, Int.ofNat 1546262819, Int.ofNat 628645029, Int.ofNat 221863675, Int.ofNat 70160619
],
  [
    Int.negSucc 12067493194927679, Int.ofNat 21968433611658665, Int.negSucc 15691351366111356, Int.ofNat 6085773978726837, Int.ofNat 5312549281253936, Int.negSucc 16260434115180883, Int.ofNat 24300426327418330, Int.negSucc 27584990504768985,
    Int.ofNat 25623276946249038, Int.negSucc 19512825345416549, Int.ofNat 11484937451478799, Int.negSucc 3983464757039713, Int.negSucc 1252334474028230, Int.ofNat 3667071983920805, Int.negSucc 3779441907455703, Int.ofNat 2656438906239170,
    Int.negSucc 1318210231289092, Int.ofNat 366730668734460, Int.ofNat 63917683813730, Int.negSucc 131646988683530, Int.ofNat 60154863197926, Int.ofNat 4452981218431, Int.negSucc 21059868217302, Int.ofNat 9370344043020,
    Int.ofNat 2903026978499, Int.negSucc 5119673938239, Int.ofNat 1442523157302, Int.ofNat 1451895852549, Int.negSucc 1346596709871, Int.ofNat 3165034280, Int.ofNat 640203213530, Int.negSucc 289877842547,
    Int.negSucc 227886281028, Int.ofNat 300658254990, Int.negSucc 52858511158, Int.negSucc 161126930162, Int.ofNat 135495333883, Int.negSucc 24156940590, Int.negSucc 44824849471, Int.ofNat 23818023913,
    Int.ofNat 1854895158, Int.ofNat 14482785026, Int.negSucc 28563709636, Int.ofNat 28392989994, Int.ofNat 17901734678, Int.negSucc 33271059084, Int.ofNat 18346011598, Int.ofNat 6066299562,
    Int.negSucc 22552347285, Int.negSucc 10821459009, Int.ofNat 13312398718, Int.negSucc 577606669, Int.negSucc 25264045316, Int.ofNat 30791748751, Int.ofNat 27810871372, Int.negSucc 29505927237,
    Int.ofNat 1710494032, Int.ofNat 14817005024, Int.negSucc 27330824806, Int.negSucc 34191088070, Int.ofNat 4859885301, Int.ofNat 54183165974, Int.ofNat 35281389012, Int.negSucc 34118312861,
    Int.negSucc 42585709866, Int.negSucc 4599667424, Int.ofNat 13402606280, Int.ofNat 10436065580, Int.negSucc 2863342964, Int.negSucc 10497865040, Int.negSucc 3935415317, Int.ofNat 3990338998,
    Int.ofNat 7842329739, Int.ofNat 7882580785, Int.ofNat 5333427399, Int.ofNat 2996590662, Int.ofNat 1385471046, Int.ofNat 547625214, Int.ofNat 192914912, Int.ofNat 57384146
],
  [
    Int.negSucc 7998349121978023, Int.ofNat 17295767376966383, Int.negSucc 20863217291899863, Int.ofNat 25728664460209555, Int.negSucc 30397580352170475, Int.ofNat 33170389514132381, Int.negSucc 32670272239488399, Int.ofNat 28399673970451926,
    Int.negSucc 21035320930174374, Int.ofNat 12248497601084000, Int.negSucc 4084170806054220, Int.negSucc 1814482525604417, Int.ofNat 4757057907483268, Int.negSucc 5089356448126612, Int.ofNat 3831279888302700, Int.negSucc 2118182851045824,
    Int.ofNat 747426306867857, Int.negSucc 11690222160619, Int.negSucc 192905708034928, Int.ofNat 130546688370436, Int.negSucc 24301552836165, Int.negSucc 26554488786745, Int.ofNat 23332393430464, Int.negSucc 3500359199408,
    Int.negSucc 6934716726111, Int.ofNat 5176001452236, Int.ofNat 140149481598, Int.negSucc 2341574697699, Int.ofNat 1207046763976, Int.ofNat 445815780980, Int.negSucc 791121834744, Int.ofNat 172500241038,
    Int.ofNat 322873067572, Int.negSucc 256690388096, Int.negSucc 68138974108, Int.ofNat 188171452222, Int.negSucc 81545494365, Int.negSucc 74626588518, Int.ofNat 80869790962, Int.ofNat 2924520202,
    Int.negSucc 57226274050, Int.ofNat 36132735194, Int.ofNat 37526884699, Int.negSucc 57128723166, Int.ofNat 35773967267, Int.ofNat 21084898990, Int.negSucc 52819494823, Int.ofNat 38930513218,
    Int.negSucc 10190593966, Int.negSucc 40229651308, Int.ofNat 34157282978, Int.negSucc 10370575783, Int.negSucc 17943001077, Int.ofNat 32824520972, Int.ofNat 17876475766, Int.negSucc 18007604826,
    Int.negSucc 12552532912, Int.ofNat 19672848124, Int.negSucc 18105582679, Int.negSucc 54112480724, Int.ofNat 22677622892, Int.ofNat 66631110395, Int.ofNat 10759964424, Int.negSucc 33543500575,
    Int.negSucc 34622914039, Int.negSucc 8134697724, Int.ofNat 18098968592, Int.ofNat 10059197759, Int.negSucc 7032111028, Int.negSucc 8746973786, Int.negSucc 3210774057, Int.ofNat 4515115821,
    Int.ofNat 8498216280, Int.ofNat 7427302063, Int.ofNat 5080780172, Int.ofNat 2708888021, Int.ofNat 1216039512, Int.ofNat 479445105, Int.ofNat 157375712, Int.ofNat 48698862
],
  [
    Int.ofNat 18927024489606338, Int.negSucc 38052322410857885, Int.ofNat 38405865168551445, Int.negSucc 38256724959078611, Int.ofNat 36733402071563550, Int.negSucc 33080720051613244, Int.ofNat 27032208129446575, Int.negSucc 19063797595895603,
    Int.ofNat 10364830342756173, Int.negSucc 2480236589119044, Int.negSucc 3243297811196250, Int.ofNat 6145770490336177, Int.negSucc 6437966328240596, Int.ofNat 5005412458322089, Int.negSucc 2962254870867773, Int.ofNat 1199676032198313,
    Int.negSucc 139385146946753, Int.negSucc 244320880812180, Int.ofNat 221385813543770, Int.negSucc 77483199563032, Int.negSucc 20945419438996, Int.ofNat 39918786318490, Int.negSucc 17079500354680, Int.negSucc 4820816582399,
    Int.ofNat 9611533141375, Int.negSucc 3564562763203, Int.negSucc 2071980067781, Int.ofNat 2745190711377, Int.negSucc 546546167744, Int.negSucc 1001948959829, Int.ofNat 802989847521, Int.ofNat 102570732235,
    Int.negSucc 514737489220, Int.ofNat 242585022402, Int.ofNat 134813258957, Int.negSucc 235896984092, Int.ofNat 74010129498, Int.ofNat 50613107542, Int.negSucc 44951183375, Int.negSucc 18090988383,
    Int.ofNat 22058277246, Int.ofNat 42340536503, Int.negSucc 68187220001, Int.ofNat 37857594349, Int.ofNat 43649198740, Int.negSucc 69962479122, Int.ofNat 32923852886, Int.ofNat 16805379823,
    Int.negSucc 48474124651, Int.ofNat 5558223153, Int.ofNat 18373446778, Int.negSucc 12611426390, Int.negSucc 15434884147, Int.ofNat 37415747112, Int.ofNat 19046223627, Int.negSucc 37963030936,
    Int.ofNat 10810681323, Int.ofNat 14887945170, Int.negSucc 45084474472, Int.negSucc 23665713184, Int.ofNat 27936600455, Int.ofNat 48621206898, Int.ofNat 19503397443, Int.negSucc 41356723301,
    Int.negSucc 39922455050, Int.ofNat 5378818674, Int.ofNat 16511358035, Int.ofNat 5640282665, Int.negSucc 5424201914, Int.negSucc 9958449115, Int.negSucc 1970264498, Int.ofNat 5938064870,
    Int.ofNat 8205633767, Int.ofNat 7378723917, Int.ofNat 4642657326, Int.ofNat 2416913465, Int.ofNat 1073667985, Int.ofNat 392448895, Int.ofNat 134567946, Int.ofNat 36639117
],
  [
    Int.negSucc 18180631764007798, Int.ofNat 35824943381448741, Int.negSucc 34124564973781521, Int.ofNat 31042613110165421, Int.negSucc 26392104558410581, Int.ofNat 20222187426424756, Int.negSucc 12983247960262512, Int.ofNat 5546138471030691,
    Int.ofNat 982441847620490, Int.negSucc 5605665017455722, Int.ofNat 7794893533224200, Int.negSucc 7681754462635000, Int.ofNat 5978240291578544, Int.negSucc 3664122402986280, Int.ofNat 1602461596800398, Int.negSucc 270835270563311,
    Int.negSucc 288088376242255, Int.ofNat 322108523700664, Int.negSucc 150859451012218, Int.negSucc 683652159972, Int.ofNat 54559432045156, Int.negSucc 36944274326689, Int.ofNat 3394137302470, Int.ofNat 12617424638314,
    Int.negSucc 9347601798736, Int.ofNat 375409891522, Int.ofNat 3918154001690, Int.negSucc 2505254240813, Int.negSucc 337250597397, Int.ofNat 1366870540995, Int.negSucc 566388448821, Int.negSucc 413190474212,
    Int.ofNat 532483009540, Int.negSucc 61222024917, Int.negSucc 307918028967, Int.ofNat 236527052279, Int.ofNat 10402231792, Int.negSucc 147297831627, Int.ofNat 77900278554, Int.ofNat 31760771934,
    Int.negSucc 49487356802, Int.ofNat 2771084286, Int.ofNat 53557708597, Int.negSucc 33189972421, Int.negSucc 4053604375, Int.ofNat 34990449761, Int.negSucc 38996503316, Int.ofNat 14747077650,
    Int.negSucc 3806622475, Int.negSucc 29823676368, Int.ofNat 30343941141, Int.negSucc 17170307877, Int.negSucc 6958619494, Int.ofNat 41416544679, Int.negSucc 918975981, Int.negSucc 17029630886,
    Int.negSucc 2655091294, Int.ofNat 5879670733, Int.negSucc 21714878652, Int.negSucc 41636058496, Int.ofNat 35387005610, Int.ofNat 68442114981, Int.negSucc 8485579528, Int.negSucc 45771199136,
    Int.negSucc 23822886446, Int.ofNat 1284637660, Int.ofNat 17798368152, Int.ofNat 6847919846, Int.negSucc 10218976028, Int.negSucc 8081830927, Int.negSucc 329130906, Int.ofNat 6079736158,
    Int.ofNat 8799501558, Int.ofNat 6828514345, Int.ofNat 4262257322, Int.ofNat 2154641643, Int.ofNat 888204830, Int.ofNat 338583263, Int.ofNat 101197172, Int.ofNat 30571775
],
  [
    Int.ofNat 9957788543073423, Int.negSucc 19197740573336743, Int.ofNat 17066686936235875, Int.negSucc 13618223026259041, Int.ofNat 9090449880241090, Int.negSucc 3930346161748373, Int.negSucc 1201239210216456, Int.ofNat 5529523854492435,
    Int.negSucc 8366192155572149, Int.ofNat 9338916463306819, Int.negSucc 8540279586324914, Int.ofNat 6506269784591579, Int.negSucc 4017239505425280, Int.ofNat 1808787975043834, Int.negSucc 330370924611183, Int.negSucc 342080392248595,
    Int.ofNat 422207478449623, Int.negSucc 231667537343096, Int.ofNat 30235336059487, Int.ofNat 64811393598578, Int.negSucc 60617747602182, Int.ofNat 18223380597951, Int.ofNat 12028217300598, Int.negSucc 15929164722743,
    Int.ofNat 5459025945504, Int.ofNat 3524106233720, Int.negSucc 4731600342962, Int.ofNat 1323837236461, Int.ofNat 1461722999416, Int.negSucc 1521729021639, Int.ofNat 152551874925, Int.ofNat 716945309191,
    Int.negSucc 522231322376, Int.negSucc 92900198629, Int.ofNat 342391872914, Int.negSucc 176034034819, Int.negSucc 79658079068, Int.ofNat 113457275329, Int.ofNat 4099260470, Int.negSucc 73756030582,
    Int.ofNat 20791638665, Int.ofNat 86676100725, Int.negSucc 97379166698, Int.ofNat 23770988361, Int.ofNat 78215522709, Int.negSucc 97360905217, Int.ofNat 33688670918, Int.ofNat 32420317068,
    Int.negSucc 70435372802, Int.ofNat 19916149773, Int.ofNat 21732408892, Int.negSucc 23343605847, Int.negSucc 63211032, Int.ofNat 37575557269, Int.ofNat 7334026923, Int.negSucc 41030033598,
    Int.ofNat 17022006845, Int.ofNat 13212986828, Int.negSucc 60256393173, Int.negSucc 8978437042, Int.ofNat 54164726898, Int.ofNat 35220342885, Int.negSucc 3004988118, Int.negSucc 42913257666,
    Int.negSucc 32396347066, Int.ofNat 14474398802, Int.ofNat 18035625968, Int.negSucc 604170435, Int.negSucc 7834433391, Int.negSucc 8066329028, Int.ofNat 478429395, Int.ofNat 7750004187,
    Int.ofNat 8270044936, Int.ofNat 6570468346, Int.ofNat 3839367572, Int.ofNat 1817884941, Int.ofNat 773950988, Int.ofNat 256061288, Int.ofNat 85284071, Int.ofNat 20706926
],
  [
    Int.negSucc 790618652058393, Int.ofNat 1077391946071940, Int.ofNat 367013233916900, Int.negSucc 2547232441144314, Int.ofNat 5119108823604889, Int.negSucc 7621997899257389, Int.ofNat 9547776509214407, Int.negSucc 10459471048748683,
    Int.ofNat 10128370254746162, Int.negSucc 8631694873664584, Int.ofNat 6351597956064872, Int.negSucc 3856275364731614, Int.ofNat 1703293266477266, Int.negSucc 252599121640819, Int.negSucc 425392343764106, Int.ofNat 511059578510281,
    Int.negSucc 301461104466745, Int.ofNat 60464884167368, Int.ofNat 72162018349700, Int.negSucc 84966122070875, Int.ofNat 37534377157842, Int.ofNat 7403795042871, Int.negSucc 21965752726917, Int.ofNat 12793653668184,
    Int.ofNat 842192371529, Int.negSucc 6460072094276, Int.ofNat 3978851025066, Int.ofNat 465543491385, Int.negSucc 2210448210623, Int.ofNat 1114677461961, Int.ofNat 491362283107, Int.negSucc 928703453077,
    Int.ofNat 292349929390, Int.ofNat 361673361789, Int.negSucc 447085425761, Int.ofNat 104923927274, Int.ofNat 156750191619, Int.negSucc 154295062811, Int.ofNat 11494667710, Int.ofNat 54649764098,
    Int.ofNat 3244424723, Int.negSucc 54638170074, Int.ofNat 50008956106, Int.ofNat 26073019274, Int.negSucc 61320231468, Int.ofNat 38228485542, Int.negSucc 2722237240, Int.negSucc 25114286950,
    Int.ofNat 3104384890, Int.negSucc 7603572603, Int.ofNat 17043860779, Int.negSucc 21625677961, Int.ofNat 8762585802, Int.ofNat 44717758890, Int.negSucc 24029704642, Int.negSucc 11699240678,
    Int.ofNat 10572099716, Int.negSucc 16794378794, Int.negSucc 22112961827, Int.negSucc 15619276804, Int.ofNat 42224208845, Int.ofNat 59154179865, Int.negSucc 26986287154, Int.negSucc 54133999172,
    Int.negSucc 9075793045, Int.ofNat 11511129081, Int.ofNat 13858658517, Int.ofNat 2282536818, Int.negSucc 12089470848, Int.negSucc 6446833866, Int.ofNat 3039086676, Int.ofNat 7456780259,
    Int.ofNat 8614150121, Int.ofNat 5980508392, Int.ofNat 3344260273, Int.ofNat 1600738451, Int.ofNat 592921097, Int.ofNat 218164432, Int.ofNat 57834210, Int.ofNat 17033730
]
]

private def c2_LHA_5_r3_e0_p2 : List (List Int) := [
  [
    Int.negSucc 4755397738252651, Int.ofNat 9686247521736425, Int.negSucc 10155022313187522, Int.ofNat 10752438427409233, Int.negSucc 11234225524567009, Int.ofNat 11327184122694611, Int.negSucc 10802473709815074, Int.ofNat 9555863608398105,
    Int.negSucc 7666305223206249, Int.ofNat 5399224832994948, Int.negSucc 3138753477202646, Int.ofNat 1265031233805791, Int.negSucc 26329449879664, Int.negSucc 535787476553836, Int.ofNat 573000903640179, Int.negSucc 339547303418969,
    Int.ofNat 74695956941918, Int.ofNat 81877991248514, Int.negSucc 107934466500772, Int.ofNat 57771108421510, Int.ofNat 21032525720, Int.negSucc 26486809458276, Int.ofNat 21126955004348, Int.negSucc 3952018363096,
    Int.negSucc 7029396964984, Int.ofNat 7067924087780, Int.negSucc 1630514581484, Int.negSucc 2332722877963, Int.ofNat 2384698547424, Int.negSucc 365751691525, Int.negSucc 1024909801664, Int.ofNat 846768635657,
    Int.ofNat 34090427654, Int.negSucc 533700559386, Int.ofNat 328949539628, Int.ofNat 74846818824, Int.negSucc 236675950268, Int.ofNat 87069561418, Int.ofNat 94434983254, Int.negSucc 94465611751,
    Int.negSucc 23514873854, Int.ofNat 124866136364, Int.negSucc 82553924472, Int.negSucc 23830050751, Int.ofNat 104113350797, Int.negSucc 92627411345, Int.ofNat 12059438100, Int.ofNat 45464945195,
    Int.negSucc 74896020695, Int.ofNat 26700388380, Int.ofNat 19297879079, Int.negSucc 27042029071, Int.ofNat 19858739635, Int.ofNat 26189200536, Int.negSucc 5194960606, Int.negSucc 34004558194,
    Int.ofNat 14931191828, Int.ofNat 9087383988, Int.negSucc 64508083764, Int.ofNat 7663582820, Int.ofNat 76843514426, Int.ofNat 14170995522, Int.negSucc 30122791326, Int.negSucc 36066644305,
    Int.negSucc 19075290684, Int.ofNat 19979705449, Int.ofNat 16768079901, Int.negSucc 7254919371, Int.negSucc 9444497287, Int.negSucc 4627063240, Int.ofNat 3225499781, Int.ofNat 9055946243,
    Int.ofNat 7914364210, Int.ofNat 5474405213, Int.ofNat 2975474036, Int.ofNat 1253496900, Int.ofNat 511012460, Int.ofNat 149024791, Int.ofNat 48163726, Int.ofNat 10081422
],
  [
    Int.ofNat 5770896253172437, Int.negSucc 11482944840127363, Int.ofNat 11278974471045381, Int.negSucc 10856932674085736, Int.ofNat 10124774329980081, Int.negSucc 9011302493837144, Int.ofNat 7509498869493242, Int.negSucc 5708214129826554,
    Int.ofNat 3794234231045725, Int.negSucc 2014940187739025, Int.ofNat 607530040827195, Int.ofNat 279048896078193, Int.negSucc 634487678471892, Int.ofNat 583285365838246, Int.negSucc 326813833057745, Int.ofNat 59450040100162,
    Int.ofNat 99544435075113, Int.negSucc 128021437312213, Int.ofNat 74451204499156, Int.negSucc 6849178643050, Int.negSucc 30064691188257, Int.ofNat 29532978611005, Int.negSucc 10221332731919, Int.negSucc 6111612348003,
    Int.ofNat 9905067823285, Int.negSucc 4576121081575, Int.negSucc 1539633975580, Int.ofNat 3440934490691, Int.negSucc 1614624267292, Int.negSucc 735713489610, Int.ofNat 1402341051415, Int.negSucc 567661265144,
    Int.negSucc 432806224003, Int.ofNat 640670993196, Int.negSucc 235089758759, Int.negSucc 179155060224, Int.ofNat 218732528456, Int.negSucc 30736847951, Int.negSucc 83074485787, Int.ofNat 20983679302,
    Int.ofNat 102516153233, Int.negSucc 101339435496, Int.ofNat 1900891734, Int.ofNat 111226036377, Int.negSucc 109931209610, Int.ofNat 16949556188, Int.ofNat 50662892235, Int.negSucc 67875299965,
    Int.ofNat 6026543929, Int.ofNat 22274412434, Int.negSucc 2720220841, Int.negSucc 20013592388, Int.ofNat 24104847043, Int.ofNat 39405908636, Int.negSucc 45077233638, Int.negSucc 3696173310,
    Int.ofNat 24470612652, Int.negSucc 44389101335, Int.negSucc 17994946960, Int.ofNat 23733577209, Int.ofNat 38836328138, Int.ofNat 34508869165, Int.negSucc 39224522391, Int.negSucc 54019431129,
    Int.ofNat 6850334030, Int.ofNat 20319970462, Int.ofNat 6153645286, Int.negSucc 3139663846, Int.negSucc 11619666296, Int.negSucc 3694943777, Int.ofNat 6395755703, Int.ofNat 8372832337,
    Int.ofNat 7837136352, Int.ofNat 4915755212, Int.ofNat 2409880559, Int.ofNat 1092931889, Int.ofNat 354121966, Int.ofNat 125725021, Int.ofNat 28571643, Int.ofNat 8200678
],
  [
    Int.negSucc 3995203258379132, Int.ofNat 7852457122311508, Int.negSucc 7436442263395298, Int.ofNat 6740921757061417, Int.negSucc 5779258862503369, Int.ofNat 4596752503777547, Int.negSucc 3283232263803405, Int.ofNat 1971430090486988,
    Int.negSucc 816000533689792, Int.negSucc 45018656695000, Int.ofNat 533204390122288, Int.negSucc 658471075871185, Int.ofNat 516782811760041, Int.negSucc 254127000936570, Int.ofNat 11177159629354, Int.ofNat 125387210052318,
    Int.negSucc 142128780938097, Int.ofNat 82650518492356, Int.negSucc 9140463003568, Int.negSucc 34132868531368, Int.ofNat 37170603990631, Int.negSucc 16531741150529, Int.negSucc 4416590937669, Int.ofNat 12341505498904,
    Int.negSucc 8053189935123, Int.ofNat 183117209996, Int.ofNat 4014789488956, Int.negSucc 3127433444572, Int.ofNat 157621180919, Int.ofNat 1593647897990, Int.negSucc 1228797071701, Int.negSucc 67423472203,
    Int.ofNat 791838541187, Int.negSucc 570825977035, Int.negSucc 48594900562, Int.ofNat 349909201219, Int.negSucc 219356371554, Int.negSucc 49079525159, Int.ofNat 141844712885, Int.negSucc 20507638603,
    Int.negSucc 95582598480, Int.ofNat 105795195292, Int.ofNat 3547846731, Int.negSucc 90680014252, Int.ofNat 90703032296, Int.negSucc 37795478818, Int.negSucc 29487910129, Int.ofNat 43379444349,
    Int.negSucc 49875961588, Int.ofNat 22444173357, Int.ofNat 7715553727, Int.negSucc 19021484638, Int.ofNat 40439929596, Int.ofNat 914579924, Int.negSucc 15235280796, Int.negSucc 13757561565,
    Int.negSucc 504706315, Int.ofNat 2366857285, Int.negSucc 47852802144, Int.ofNat 21585930919, Int.ofNat 85090835894, Int.negSucc 10521233053, Int.negSucc 55740588391, Int.negSucc 20386610361,
    Int.negSucc 957597838, Int.ofNat 19249481936, Int.ofNat 11885323589, Int.negSucc 12476125665, Int.negSucc 9481613556, Int.ofNat 75069164, Int.ofNat 5904046644, Int.ofNat 9495919773,
    Int.ofNat 7080954316, Int.ofNat 4186090490, Int.ofNat 2124388283, Int.ofNat 775029086, Int.ofNat 302748364, Int.ofNat 75196192, Int.ofNat 23585412, Int.ofNat 4061802
],
  [
    Int.ofNat 1719235798521347, Int.negSucc 3328922191598028, Int.ofNat 3008905779710308, Int.negSucc 2505655217103969, Int.ofNat 1867524435812429, Int.negSucc 1164851273418103, Int.ofNat 484972085423040, Int.ofNat 80957767655760,
    Int.negSucc 458588348852895, Int.ofNat 612372914054594, Int.negSucc 559604888824942, Int.ofNat 367615433239886, Int.negSucc 131739861785052, Int.negSucc 58661714691072, Int.ofNat 151395967880190, Int.negSucc 144889845414847,
    Int.ofNat 78147874315297, Int.negSucc 3777120347776, Int.negSucc 39905477594946, Int.ofNat 43352479461995, Int.negSucc 21387465838126, Int.negSucc 2929850093707, Int.ofNat 14334860073513, Int.negSucc 11408308908626,
    Int.ofNat 2327130908990, Int.ofNat 4155741007235, Int.negSucc 4670613941426, Int.ofNat 1476902741741, Int.ofNat 1429388021493, Int.negSucc 1938923482591, Int.ofNat 643844306710, Int.ofNat 637812140722,
    Int.negSucc 885283445609, Int.ofNat 289773018440, Int.ofNat 271182667670, Int.negSucc 339454909860, Int.ofNat 56799216273, Int.ofNat 160382735288, Int.negSucc 94421208033, Int.negSucc 92504260297,
    Int.ofNat 185648478039, Int.negSucc 75594487717, Int.negSucc 92105199264, Int.ofNat 174974486022, Int.negSucc 107966743604, Int.negSucc 31529538038, Int.ofNat 96234715286, Int.negSucc 89227129983,
    Int.ofNat 2769510855, Int.ofNat 46005944899, Int.negSucc 20427007071, Int.negSucc 7426995102, Int.ofNat 29090911755, Int.ofNat 23836335127, Int.negSucc 52970320845, Int.ofNat 1377674711,
    Int.ofNat 33750744900, Int.negSucc 65371430326, Int.negSucc 9561862102, Int.ofNat 68035458335, Int.ofNat 23295149266, Int.negSucc 5139405044, Int.negSucc 39475999093, Int.negSucc 41476059942,
    Int.ofNat 19084456485, Int.ofNat 24632786086, Int.negSucc 3783911936, Int.negSucc 8222111151, Int.negSucc 8206252631, Int.ofNat 17044047, Int.ofNat 9032645689, Int.ofNat 8572624106,
    Int.ofNat 6501101935, Int.ofNat 3724469286, Int.ofNat 1558596855, Int.ofNat 671355757, Int.ofNat 183805340, Int.ofNat 63022435, Int.ofNat 11714792, Int.ofNat 3278414
],
  [
    Int.negSucc 287455495978800, Int.ofNat 524510434304829, Int.negSucc 381754431745408, Int.ofNat 171141279148054, Int.ofNat 69291423637163, Int.negSucc 293417682619172, Int.ofNat 455577819523093, Int.negSucc 521780274650654,
    Int.ofNat 480406324444188, Int.negSucc 348314769003681, Int.ofNat 167955245545495, Int.ofNat 5519996843445, Int.negSucc 123606145321026, Int.ofNat 162237041676072, Int.negSucc 129377000427466, Int.ofNat 58316238171025,
    Int.ofNat 10250951373096, Int.negSucc 47491776902543, Int.ofNat 47287020023430, Int.negSucc 23405664844952, Int.negSucc 2827992641491, Int.ofNat 16286525861407, Int.negSucc 14369328436646, Int.ofNat 4508777440086,
    Int.ofNat 3882596871080, Int.negSucc 5940714750773, Int.ofNat 2920533822589, Int.ofNat 926530823702, Int.negSucc 2459896167262, Int.ofNat 1442375663723, Int.ofNat 306249645435, Int.negSucc 1151340414436,
    Int.ofNat 759358730676, Int.ofNat 48009990321, Int.negSucc 464633813334, Int.ofNat 304762935575, Int.ofNat 31853178253, Int.negSucc 155982623281, Int.ofNat 32875176176, Int.ofNat 133111824797,
    Int.negSucc 116581332590, Int.negSucc 14336483645, Int.ofNat 137346816600, Int.negSucc 127349225112, Int.ofNat 15305762225, Int.ofNat 56034352221, Int.negSucc 70146214593, Int.ofNat 17584445358,
    Int.ofNat 2313610877, Int.ofNat 9225404195, Int.negSucc 10049159761, Int.negSucc 1281164938, Int.ofNat 53995782232, Int.negSucc 32340435789, Int.negSucc 20279223471, Int.ofNat 17256610068,
    Int.negSucc 28728891782, Int.negSucc 5969581603, Int.negSucc 4650334846, Int.ofNat 26727813759, Int.ofNat 67143363847, Int.negSucc 30701765075, Int.negSucc 69915636080, Int.ofNat 443351006,
    Int.ofNat 17995631108, Int.ofNat 11259163171, Int.ofNat 3695103934, Int.negSucc 14135241725, Int.negSucc 7333947573, Int.ofNat 5150533365, Int.ofNat 7999528965, Int.ofNat 8864811882,
    Int.ofNat 5816569369, Int.ofNat 2868996633, Int.ofNat 1366883954, Int.ofNat 417089098, Int.ofNat 156435705, Int.ofNat 31566555, Int.ofNat 9619634, Int.ofNat 1270070
],
  [
    Int.negSucc 156927246774471, Int.ofNat 323127548881720, Int.negSucc 346755410639190, Int.ofNat 373158185100117, Int.negSucc 386342653019650, Int.ofNat 370533314297721, Int.negSucc 315679946792051, Int.ofNat 222355387989995,
    Int.negSucc 103964175266197, Int.negSucc 15416571011100, Int.ofNat 108133798564345, Int.negSucc 152850068700104, Int.ofNat 143488201856671, Int.negSucc 92313682169934, Int.ofNat 25204183177445, Int.ofNat 29762546709362,
    Int.negSucc 54353062079502, Int.ofNat 47117946063159, Int.negSucc 21102896744981, Int.negSucc 5221621821293, Int.ofNat 18633834435539, Int.negSucc 16670316405108, Int.ofNat 6108280503569, Int.ofNat 3691867258925,
    Int.negSucc 7078924127319, Int.ofNat 4433063714972, Int.ofNat 115682812829, Int.negSucc 2695172432249, Int.ofNat 2237900712620, Int.negSucc 272159000028, Int.negSucc 1160762291148, Int.ofNat 1140793316770,
    Int.negSucc 261501938259, Int.negSucc 477167596952, Int.ofNat 512683614000, Int.negSucc 106670795696, Int.negSucc 213259753626, Int.ofNat 194299193379, Int.ofNat 54522473125, Int.negSucc 197337373308,
    Int.ofNat 136846247879, Int.ofNat 52657311746, Int.negSucc 175023836834, Int.ofNat 145402535486, Int.negSucc 29524412375, Int.negSucc 83556374704, Int.ofNat 96762482812, Int.negSucc 66851648968,
    Int.negSucc 2364739038, Int.ofNat 45405213937, Int.negSucc 26310911019, Int.ofNat 18681044427, Int.ofNat 13813814047, Int.negSucc 208220983, Int.negSucc 36124858253, Int.negSucc 4481294215,
    Int.ofNat 31810039014, Int.negSucc 61841609514, Int.ofNat 476520575, Int.ofNat 98471437821, Int.negSucc 810190292, Int.negSucc 50665752841, Int.negSucc 25301150606, Int.negSucc 16270706844,
    Int.ofNat 22273278850, Int.ofNat 21670155586, Int.negSucc 12634156722, Int.negSucc 11207953512, Int.negSucc 2217064637, Int.ofNat 4105394006, Int.ofNat 10251453223, Int.ofNat 7916268065,
    Int.ofNat 4804668729, Int.ofNat 2542816773, Int.ofNat 877640348, Int.ofNat 360420271, Int.ofNat 79513088, Int.ofNat 26382366, Int.ofNat 3736742, Int.ofNat 1021046
],
  [
    Int.ofNat 92908367398587, Int.negSucc 181384838128719, Int.ofNat 167236783017091, Int.negSucc 141354816423119, Int.ofNat 102066654661736, Int.negSucc 49998058567031, Int.negSucc 10237419489835, Int.ofNat 69606186025052,
    Int.negSucc 116110160483963, Int.ofNat 138317485528322, Int.negSucc 129851081650057, Int.ofNat 93088266598641, Int.negSucc 39715512672449, Int.negSucc 12718272227012, Int.ofNat 47613482043039, Int.negSucc 56158041382661,
    Int.ofNat 40968543979503, Int.negSucc 13963964389021, Int.negSucc 10061914402296, Int.ofNat 21064375666651, Int.negSucc 17735275786312, Int.ofNat 6462822334175, Int.ofNat 4047742978918, Int.negSucc 8127569207149,
    Int.ofNat 5695567341003, Int.negSucc 617951268033, Int.negSucc 2878975597967, Int.ofNat 3041592071330, Int.negSucc 1014575020201, Int.negSucc 990382461655, Int.ofNat 1504334426113, Int.negSucc 738424803931,
    Int.negSucc 264656602033, Int.ofNat 626351327336, Int.negSucc 322921948268, Int.negSucc 114806928520, Int.ofNat 242666985413, Int.negSucc 30152407072, Int.negSucc 198258240604, Int.ofNat 211571844937,
    Int.negSucc 319972159, Int.negSucc 192259186256, Int.ofNat 217721474038, Int.negSucc 77260825623, Int.negSucc 98427661159, Int.ofNat 133721725211, Int.negSucc 78566248733, Int.negSucc 21898741971,
    Int.ofNat 55590135808, Int.negSucc 5718934754, Int.negSucc 19916386668, Int.ofNat 13779380813, Int.ofNat 49932687917, Int.negSucc 55652028716, Int.negSucc 21414755319, Int.ofNat 47370561576,
    Int.negSucc 57202910509, Int.negSucc 13566855465, Int.ofNat 56830895463, Int.ofNat 18932048444, Int.ofNat 18379033532, Int.negSucc 36698730810, Int.negSucc 62341319769, Int.ofNat 18364212585,
    Int.ofNat 31059924440, Int.negSucc 1773184773, Int.negSucc 5724531480, Int.negSucc 10856503136, Int.negSucc 2980144800, Int.ofNat 9259914525, Int.ofNat 8986586018, Int.ofNat 7249259595,
    Int.ofNat 4288885655, Int.ofNat 1709023842, Int.ofNat 769476053, Int.ofNat 187260364, Int.ofNat 67652138, Int.ofNat 10328897, Int.ofNat 3064579, Int.ofNat 273994
],
  [
    Int.ofNat 26682472684976, Int.negSucc 56334411431634, Int.ofNat 64904986396687, Int.negSucc 77898319256166, Int.ofNat 93059119616301, Int.negSucc 106834225941255, Int.ofNat 114691808798110, Int.negSucc 111996445878261,
    Int.ofNat 95667398231116, Int.negSucc 65835682233028, Int.ofNat 27045926843624, Int.ofNat 12327675393019, Int.negSucc 42304319324127, Int.ofNat 55171362877131, Int.negSucc 48757021649772, Int.ofNat 27971594223029,
    Int.negSucc 2722419815306, Int.negSucc 16333233279244, Int.ofNat 22849396769156, Int.negSucc 17152330134052, Int.ofNat 5300636664198, Int.ofNat 5081880120262, Int.negSucc 9051306010621, Int.ofNat 6508903806603,
    Int.negSucc 1077513692215, Int.negSucc 3022593719501, Int.ofNat 3669221997269, Int.negSucc 1650027336009, Int.negSucc 788675634950, Int.ofNat 1814449373276, Int.negSucc 1223711323038, Int.negSucc 4431538561,
    Int.ofNat 732220667721, Int.negSucc 626914749670, Int.ofNat 87539282474, Int.ofNat 269747014747, Int.negSucc 202783178154, Int.negSucc 60872527244, Int.ofNat 225838165234, Int.negSucc 116847248081,
    Int.negSucc 86620612960, Int.ofNat 200764198950, Int.negSucc 148258809287, Int.negSucc 6114738893, Int.ofNat 90423112494, Int.negSucc 94964850148, Int.ofNat 34635207593, Int.negSucc 3899261480,
    Int.negSucc 1114746801, Int.ofNat 15133768059, Int.negSucc 18164126755, Int.ofNat 50856248026, Int.negSucc 20098240241, Int.negSucc 26703508064, Int.ofNat 7308046040, Int.negSucc 24857602525,
    Int.ofNat 14770363135, Int.negSucc 19224911641, Int.ofNat 7163147793, Int.ofNat 90841321072, Int.negSucc 23083388913, Int.negSucc 83134153208, Int.negSucc 1353715012, Int.ofNat 15010291988,
    Int.ofNat 13828627851, Int.ofNat 10945715875, Int.negSucc 16342983495, Int.negSucc 10435009483, Int.ofNat 4737140774, Int.ofNat 7598986268, Int.ofNat 9692573567, Int.ofNat 6475724602,
    Int.ofNat 3069929551, Int.ofNat 1518036296, Int.ofNat 412230817, Int.ofNat 162189069, Int.ofNat 26846894, Int.ofNat 8645468, Int.ofNat 823988, Int.ofNat 220316
]
]

private def c2_LHA_5_r3_e0_p3 : List (List Int) := [
  [
    Int.negSucc 42709879422142, Int.ofNat 84859119444486, Int.negSucc 82875280004364, Int.ofNat 78743855202593, Int.negSucc 71327579340292, Int.ofNat 59529278308026, Int.negSucc 42643198755725, Int.ofNat 21113246395519,
    Int.ofNat 3107718150505, Int.negSucc 26316143003951, Int.ofNat 43847488620846, Int.negSucc 51322110175960, Int.ofNat 46602940531679, Int.negSucc 31046083950249, Int.ofNat 9786858301183, Int.ofNat 9985360749867,
    Int.negSucc 21739613483952, Int.ofNat 22550978012752, Int.negSucc 14239940324560, Int.ofNat 2347145475022, Int.ofNat 6947343291105, Int.negSucc 9908575625758, Int.ofNat 6836890679672, Int.negSucc 1119591526761,
    Int.negSucc 3266424923478, Int.ofNat 4191956359611, Int.negSucc 2209745423543, Int.negSucc 516039359730, Int.ofNat 1957571892731, Int.negSucc 1612982495012, Int.ofNat 288549088940, Int.ofNat 722721218727,
    Int.negSucc 829607280202, Int.ofNat 270161343180, Int.ofNat 277385882463, Int.negSucc 350949637471, Int.ofNat 61159186123, Int.ofNat 252789110712, Int.negSucc 271341932920, Int.ofNat 45381539213,
    Int.ofNat 201702465522, Int.negSucc 264767203745, Int.ofNat 130239090896, Int.ofNat 53075850702, Int.negSucc 166142665633, Int.ofNat 124645310508, Int.negSucc 39970618793, Int.negSucc 43164210950,
    Int.ofNat 70935323999, Int.negSucc 16158143792, Int.negSucc 2727088010, Int.ofNat 9455389816, Int.ofNat 20008324009, Int.negSucc 45016089506, Int.negSucc 23962916482, Int.ofNat 57338585363,
    Int.negSucc 60600755642, Int.negSucc 17374136544, Int.ofNat 107455760783, Int.ofNat 572233304, Int.negSucc 48408730298, Int.negSucc 23469924637, Int.negSucc 29647005426, Int.ofNat 24000711484,
    Int.ofNat 31372775887, Int.negSucc 14073241164, Int.negSucc 12680660681, Int.negSucc 3218176974, Int.ofNat 2643012565, Int.ofNat 11131999571, Int.ofNat 8557150910, Int.ofNat 5061702157,
    Int.ofNat 2755159970, Int.ofNat 847607452, Int.ofNat 363299550, Int.ofNat 65658015, Int.ofNat 22941921, Int.ofNat 2339970, Int.ofNat 677889, Int.ofNat 30583
],
  [
    Int.ofNat 3169490202131, Int.negSucc 5085495418708, Int.ofNat 1373260324629, Int.ofNat 4697491595890, Int.negSucc 12785238740706, Int.ofNat 22244172506479, Int.negSucc 31897351340465, Int.ofNat 40101620920118,
    Int.negSucc 44825222252307, Int.ofNat 44222600880764, Int.negSucc 37208174579998, Int.ofNat 24299950538555, Int.negSucc 7834290837152, Int.negSucc 8220941317062, Int.ofNat 19597545457275, Int.negSucc 23198511527507,
    Int.ofNat 18700376805780, Int.negSucc 8726305454961, Int.negSucc 2034574211303, Int.ofNat 9123287851394, Int.negSucc 10244002509451, Int.ofNat 6286418359631, Int.negSucc 425948094355, Int.negSucc 3853832963951,
    Int.ofNat 4680134888308, Int.negSucc 2598694440463, Int.negSucc 365524813567, Int.ofNat 2133870206090, Int.negSucc 2018147218517, Int.ofNat 668209571022, Int.ofNat 604647773569, Int.negSucc 979235800956,
    Int.ofNat 515651735481, Int.ofNat 138118828158, Int.negSucc 389274892347, Int.ofNat 168953679631, Int.ofNat 195942365045, Int.negSucc 313621029396, Int.ofNat 130063090554, Int.ofNat 176317848430,
    Int.negSucc 307799719124, Int.ofNat 196622833882, Int.ofNat 20050710249, Int.negSucc 186650057871, Int.ofNat 154377527140, Int.negSucc 43066940707, Int.negSucc 51608141602, Int.ofNat 59624709053,
    Int.ofNat 6329196858, Int.negSucc 19664709824, Int.negSucc 6828767423, Int.ofNat 65490725371, Int.negSucc 49175830506, Int.negSucc 46704404143, Int.ofNat 57994666344, Int.negSucc 48494262728,
    Int.negSucc 12972842593, Int.ofNat 55355249668, Int.ofNat 6023047402, Int.ofNat 31878490711, Int.negSucc 30104198127, Int.negSucc 80836796306, Int.ofNat 19918804472, Int.ofNat 38889762547,
    Int.negSucc 2754059387, Int.negSucc 3909787176, Int.negSucc 12401996008, Int.negSucc 5433715270, Int.ofNat 10224311647, Int.ofNat 9449698035, Int.ofNat 7601020219, Int.ofNat 4568240606,
    Int.ofNat 1625578704, Int.ofNat 759372103, Int.ofNat 151145497, Int.ofNat 57292924, Int.ofNat 6281975, Int.ofNat 1970697, Int.ofNat 94164, Int.ofNat 24707
],
  [
    Int.ofNat 18390927069973, Int.negSucc 36975505320789, Int.ofNat 37509738475705, Int.negSucc 38026575791156, Int.ofNat 38086387791786, Int.negSucc 36983954969446, Int.ofNat 34066782177338, Int.negSucc 28678185383512,
    Int.ofNat 20634028982553, Int.negSucc 10256874973536, Int.negSucc 1211025340895, Int.ofNat 11896193884242, Int.negSucc 19466636709855, Int.ofNat 22073747348079, Int.negSucc 18974394332213, Int.ofNat 11259784100605,
    Int.negSucc 1582000421755, Int.negSucc 6621611210246, Int.ofNat 10610768300202, Int.negSucc 9514662646821, Int.ofNat 4709972859563, Int.ofNat 921600645802, Int.negSucc 4583917242785, Int.ofNat 4911923447131,
    Int.negSucc 2574106712450, Int.negSucc 507283869435, Int.ofNat 2392800589814, Int.negSucc 2341414096437, Int.ofNat 925012454040, Int.ofNat 561020938520, Int.negSucc 1176889816182, Int.ofNat 793283755942,
    Int.negSucc 30465122354, Int.negSucc 436304040172, Int.ofNat 357616339148, Int.ofNat 42484688398, Int.negSucc 300370557812, Int.ofNat 252554183815, Int.ofNat 34118317523, Int.negSucc 260717195439,
    Int.ofNat 257744285027, Int.negSucc 92809898497, Int.negSucc 101277688957, Int.ofNat 156302258958, Int.negSucc 107841202510, Int.ofNat 18221394178, Int.ofNat 20411076060, Int.negSucc 20364617992,
    Int.ofNat 33483352293, Int.negSucc 22917677082, Int.ofNat 42000604420, Int.negSucc 16514561328, Int.negSucc 31104804799, Int.ofNat 8477153493, Int.negSucc 31915810882, Int.ofNat 32105690419,
    Int.negSucc 15327287084, Int.negSucc 15477227367, Int.ofNat 105188460719, Int.negSucc 17146151227, Int.negSucc 99447372669, Int.ofNat 2628091242, Int.ofNat 16898461555, Int.ofNat 13041249018,
    Int.ofNat 16885319318, Int.negSucc 18665051854, Int.negSucc 13439158077, Int.ofNat 5821252449, Int.ofNat 7700294729, Int.ofNat 10264180627, Int.ofNat 6841065206, Int.ofNat 2901478111,
    Int.ofNat 1477916938, Int.ofNat 327531193, Int.ofNat 134670064, Int.ofNat 15958466, Int.ofNat 5418776, Int.ofNat 275056, Int.ofNat 78077, Int.ofNat 0
],
  [
    Int.negSucc 8839072004637, Int.ofNat 17224724500817, Int.negSucc 15805365330225, Int.ofNat 13389773911690, Int.negSucc 9881429862705, Int.ofNat 5313394987091, Int.ofNat 198424517725, Int.negSucc 6243124178481,
    Int.ofNat 12183329431255, Int.negSucc 17059702993838, Int.ofNat 19849264476445, Int.negSucc 19639107806523, Int.ofNat 16092997986778, Int.negSucc 9675032979804, Int.ofNat 1827462895496, Int.ofNat 5397904318188,
    Int.negSucc 9923781734660, Int.ofNat 10538397361145, Int.negSucc 7425402249121, Int.ofNat 2229950917827, Int.ofNat 2678079977016, Int.negSucc 5272411569127, Int.ofNat 4829981822189, Int.negSucc 2197918550758,
    Int.negSucc 853653030371, Int.ofNat 2620972361229, Int.negSucc 2504223311991, Int.ofNat 1022459113733, Int.ofNat 556908316681, Int.negSucc 1292148396506, Int.ofNat 961166916790, Int.negSucc 120199569810,
    Int.negSucc 482939153500, Int.ofNat 503976950683, Int.negSucc 67524992951, Int.negSucc 330778704538, Int.ofNat 393307757858, Int.negSucc 112032128275, Int.negSucc 230654901258, Int.ofNat 367780523860,
    Int.negSucc 238321121924, Int.negSucc 19851129722, Int.ofNat 192697938894, Int.negSucc 219024634977, Int.ofNat 89662688174, Int.ofNat 30449319435, Int.negSucc 81059895897, Int.ofNat 73919745485,
    Int.ofNat 2700363387, Int.negSucc 14656713990, Int.negSucc 7224168451, Int.ofNat 32829783125, Int.negSucc 36868601855, Int.negSucc 52080764875, Int.ofNat 76966336503, Int.negSucc 46085550912,
    Int.negSucc 36681141200, Int.ofNat 118543016819, Int.negSucc 2201086312, Int.negSucc 58745860252, Int.negSucc 15253261451, Int.negSucc 35756294374, Int.ofNat 24253864465, Int.ofNat 41206311155,
    Int.negSucc 17692529646, Int.negSucc 15476612927, Int.negSucc 2180529794, Int.ofNat 2150685297, Int.ofNat 12184102719, Int.ofNat 9068847538, Int.ofNat 4803563833, Int.ofNat 2669090010,
    Int.ofNat 667968807, Int.ofNat 297885860, Int.ofNat 38391688, Int.ofNat 14105682, Int.ofNat 763206, Int.ofNat 234231, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 5529918939222, Int.ofNat 11349186167036, Int.negSucc 12139324996815, Int.ofNat 13376617223909, Int.negSucc 14835693422717, Int.ofNat 16295979008114, Int.negSucc 17352043178802, Int.ofNat 17632060816402,
    Int.negSucc 16665953523583, Int.ofNat 14194298143189, Int.negSucc 10108125728407, Int.ofNat 4783820780712, Int.ofNat 1058818778217, Int.negSucc 6251308921088, Int.ofNat 9630914169348, Int.negSucc 10284965203951,
    Int.ofNat 8098340770654, Int.negSucc 3840793811998, Int.negSucc 940780680162, Int.ofNat 4503811987580, Int.negSucc 5670087992860, Int.ofNat 4285478151041, Int.negSucc 1392398316260, Int.negSucc 1478621949248,
    Int.ofNat 2936712982123, Int.negSucc 2608682084278, Int.ofNat 1046436526511, Int.ofNat 585440781419, Int.negSucc 1373190738759, Int.ofNat 1099712838721, Int.negSucc 246037706633, Int.negSucc 445570301734,
    Int.ofNat 553664756344, Int.negSucc 155688434424, Int.negSucc 299528858246, Int.ofNat 440892632530, Int.negSucc 181718130604, Int.negSucc 195216678707, Int.ofNat 410703935085, Int.negSucc 314333844998,
    Int.ofNat 21865590907, Int.ofNat 199102707869, Int.negSucc 258426208334, Int.ofNat 117768118412, Int.ofNat 37174752457, Int.negSucc 90270985736, Int.ofNat 55352430902, Int.ofNat 22193412933,
    Int.negSucc 15887133872, Int.negSucc 29251297168, Int.ofNat 72190001711, Int.negSucc 35964979195, Int.negSucc 77117850248, Int.ofNat 73610176904, Int.negSucc 36839714112, Int.negSucc 20619681046,
    Int.ofNat 69452921375, Int.negSucc 8869639571, Int.ofNat 27105496942, Int.negSucc 19426151766, Int.negSucc 95330577573, Int.ofNat 23364726709, Int.ofNat 51519561227, Int.negSucc 7923356590,
    Int.negSucc 5360263487, Int.negSucc 12079394396, Int.negSucc 6907261292, Int.ofNat 12127837412, Int.ofNat 10222588174, Int.ofNat 7338714792, Int.ofNat 4449081968, Int.ofNat 1281257335,
    Int.ofNat 619660319, Int.ofNat 87519748, Int.ofNat 34786534, Int.ofNat 2013979, Int.ofNat 667994, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 6914706499260, Int.negSucc 13712847764473, Int.ofNat 13387090808301, Int.negSucc 12737539835253, Int.ofNat 11709561277396, Int.negSucc 10146124797523, Int.ofNat 7996728896439, Int.negSucc 5195637842232,
    Int.ofNat 1867541097085, Int.ofNat 1765936915550, Int.negSucc 5250472000203, Int.ofNat 8034943657076, Int.negSucc 9511858822757, Int.ofNat 9241319748555, Int.negSucc 7140678638579, Int.ofNat 3610854359668,
    Int.ofNat 429238915650, Int.negSucc 3841046828260, Int.ofNat 5569144545772, Int.negSucc 5181122358084, Int.ofNat 2988485533418, Int.negSucc 64743903132, Int.negSucc 2326177305738, Int.ofNat 3226092997211,
    Int.negSucc 2509496900120, Int.ofNat 813056794676, Int.ofNat 806303007863, Int.negSucc 1555498295506, Int.ofNat 1238472023606, Int.negSucc 341248519657, Int.negSucc 447769912061, Int.ofNat 655577507183,
    Int.negSucc 297220167049, Int.negSucc 199118856543, Int.ofNat 460126201677, Int.negSucc 289239145164, Int.negSucc 79782420546, Int.ofNat 361609295544, Int.negSucc 369852857422, Int.ofNat 127150154997,
    Int.ofNat 117838498195, Int.negSucc 236689750643, Int.ofNat 170388976584, Int.negSucc 43432091078, Int.negSucc 45053521466, Int.ofNat 52016487995, Int.negSucc 20529541202, Int.ofNat 33740849940,
    Int.negSucc 26989245016, Int.ofNat 38538112301, Int.negSucc 16614522817, Int.negSucc 47733190680, Int.ofNat 27798391263, Int.negSucc 39331253470, Int.ofNat 34171900519, Int.ofNat 8960766169,
    Int.negSucc 38941814592, Int.ofNat 106117992506, Int.negSucc 8870702838, Int.negSucc 122398109114, Int.ofNat 11274346595, Int.ofNat 30160173421, Int.ofNat 7272657181, Int.ofNat 18676930039,
    Int.negSucc 20357589379, Int.negSucc 16547669464, Int.ofNat 8868171546, Int.ofNat 8832847797, Int.ofNat 10264569014, Int.ofNat 6786694662, Int.ofNat 2308976187, Int.ofNat 1210737568,
    Int.ofNat 189146288, Int.ofNat 81317239, Int.ofNat 5059651, Int.ofNat 1813127, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 23882139158, Int.negSucc 129059470338, Int.ofNat 668157070751, Int.negSucc 1538680171309, Int.ofNat 2714620263540, Int.negSucc 4109784175870, Int.ofNat 5614455356231, Int.negSucc 7037027418375,
    Int.ofNat 8153291130180, Int.negSucc 8684568704971, Int.ofNat 8390342094132, Int.negSucc 7102421864499, Int.ofNat 4850573987395, Int.negSucc 1892124642842, Int.negSucc 1245421532568, Int.ofNat 3883287745383,
    Int.negSucc 5352455383099, Int.ofNat 5252820361618, Int.negSucc 3651877992061, Int.ofNat 1119565904888, Int.ofNat 1399323453837, Int.negSucc 3014678272404, Int.ofNat 3177142825416, Int.negSucc 2059745791787,
    Int.ofNat 304943946795, Int.ofNat 1136694799792, Int.negSucc 1680064229176, Int.ofNat 1223958720657, Int.negSucc 257867344876, Int.negSucc 546156907185, Int.ofNat 768970322649, Int.negSucc 379139028702,
    Int.negSucc 188744245558, Int.ofNat 537836568798, Int.negSucc 432942401428, Int.ofNat 27456815432, Int.ofNat 356663764963, Int.negSucc 471742354761, Int.ofNat 280166688454, Int.ofNat 32247943755,
    Int.negSucc 260604285257, Int.ofNat 269810493964, Int.negSucc 150362582413, Int.negSucc 22523239443, Int.ofNat 109309179374, Int.negSucc 84582227053, Int.ofNat 48914894085, Int.ofNat 17324236916,
    Int.negSucc 12136885926, Int.negSucc 27561953527, Int.ofNat 26192185994, Int.negSucc 8322095202, Int.negSucc 80042779310, Int.ofNat 84987362732, Int.negSucc 14331307304, Int.negSucc 63366185314,
    Int.ofNat 129427307445, Int.negSucc 677020644, Int.negSucc 89337108563, Int.negSucc 1560725429, Int.negSucc 26323149038, Int.ofNat 20479456703, Int.ofNat 49318904793, Int.negSucc 22928303477,
    Int.negSucc 20960063221, Int.ofNat 1837875787, Int.ofNat 3483594588, Int.ofNat 12974001177, Int.ofNat 9337843867, Int.ofNat 3902716184, Int.ofNat 2217525841, Int.ofNat 387648066,
    Int.ofNat 180239440, Int.ofNat 12113146, Int.ofNat 4689123, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 3771019105472, Int.ofNat 7573938367763, Int.negSucc 7615201115217, Int.ofNat 7667601597014, Int.negSucc 7626903180097, Int.ofNat 7446754627786, Int.negSucc 6991587266848, Int.ofNat 6200114765476,
    Int.negSucc 4970414389994, Int.ofNat 3316383003532, Int.negSucc 1291065741010, Int.negSucc 901690274106, Int.ofNat 2971198004127, Int.negSucc 4547311911376, Int.ofNat 5263139430919, Int.negSucc 4914755779532,
    Int.ofNat 3492677434486, Int.negSucc 1367881192136, Int.negSucc 922702753089, Int.ofNat 2641481223394, Int.negSucc 3326074551152, Int.ofNat 2773595426149, Int.negSucc 1361793897015, Int.negSucc 287179415899,
    Int.ofNat 1435798996375, Int.negSucc 1680034330657, Int.ofNat 1086097572077, Int.negSucc 112948240148, Int.negSucc 622372468111, Int.ofNat 774179622613, Int.negSucc 359821841861, Int.negSucc 232587919206,
    Int.ofNat 585649626670, Int.negSucc 479445208482, Int.ofNat 53976790867, Int.ofNat 391635235815, Int.negSucc 541814814340, Int.ofNat 354530063373, Int.negSucc 924997140, Int.negSucc 299137844724,
    Int.ofNat 329731416824, Int.negSucc 188155922518, Int.negSucc 24606346188, Int.ofNat 143776352127, Int.negSucc 100171321153, Int.ofNat 19982142722, Int.ofNat 43459789474, Int.negSucc 5506503557,
    Int.negSucc 56930087914, Int.ofNat 67026186029, Int.negSucc 6999924608, Int.negSucc 115566708597, Int.ofNat 90874232592, Int.negSucc 8906290404, Int.negSucc 48462125538, Int.ofNat 95513325603,
    Int.negSucc 15634657051, Int.negSucc 6279990755, Int.negSucc 3218540326, Int.negSucc 97594143427, Int.ofNat 24848210679, Int.ofNat 69649646136, Int.negSucc 17416547355, Int.negSucc 13179947076,
    Int.negSucc 8172433846, Int.negSucc 6217636602, Int.ofNat 14475412187, Int.ofNat 11278935626, Int.ofNat 6171340930, Int.ofNat 3795353299, Int.ofNat 753476452, Int.ofNat 378838167,
    Int.ofNat 27659505, Int.ofNat 11566504, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_5_r3_e0_p4 : List (List Int) := [
  [
    Int.ofNat 1539578393221, Int.negSucc 2995339416392, Int.ofNat 2729560498217, Int.negSucc 2286166098661, Int.ofNat 1643804934149, Int.negSucc 817598218780, Int.negSucc 194316751580, Int.ofNat 1324901331608,
    Int.negSucc 2516017594422, Int.ofNat 3610944620614, Int.negSucc 4478672816139, Int.ofNat 4901408862048, Int.negSucc 4762588919871, Int.ofNat 3939449753889, Int.negSucc 2525757067957, Int.ofNat 691646847834,
    Int.ofNat 1160133139782, Int.negSucc 2630664195819, Int.ofNat 3308592531902, Int.negSucc 3041093234849, Int.ofNat 1930612205741, Int.negSucc 404744139394, Int.negSucc 980502083654, Int.ofNat 1724361626041,
    Int.negSucc 1635126121219, Int.ofNat 879558617899, Int.ofNat 66195383585, Int.negSucc 715899914009, Int.ofNat 783503518304, Int.negSucc 345036346069, Int.negSucc 231412509625, Int.ofNat 589070414299,
    Int.negSucc 487462193320, Int.ofNat 88003003586, Int.ofNat 357723520261, Int.negSucc 543896209584, Int.ofNat 383581118374, Int.negSucc 56823692005, Int.negSucc 254594182411, Int.ofNat 327732020637,
    Int.negSucc 211478817220, Int.ofNat 22696201596, Int.ofNat 95684038450, Int.negSucc 90838615369, Int.ofNat 33492312206, Int.ofNat 10669035257, Int.ofNat 31439710675, Int.negSucc 49449211644,
    Int.ofNat 39040343302, Int.negSucc 758020899, Int.negSucc 89122746948, Int.ofNat 60514541079, Int.negSucc 25443473287, Int.ofNat 6390120949, Int.ofNat 50509659844, Int.negSucc 55019129850,
    Int.ofNat 80416572260, Int.ofNat 7390220003, Int.negSucc 145811345631, Int.ofNat 19830916653, Int.ofNat 59952429341, Int.negSucc 5220715945, Int.ofNat 10953721781, Int.negSucc 18726639697,
    Int.negSucc 18441888537, Int.ofNat 13563183687, Int.ofNat 11252686487, Int.ofNat 9095718556, Int.ofNat 6040749904, Int.ofNat 1388827314, Int.ofNat 754947579, Int.ofNat 60287638,
    Int.ofNat 27237252, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1620810445142, Int.negSucc 3291346325801, Int.ofNat 3429703638635, Int.negSucc 3645244329180, Int.ofNat 3903244889098, Int.negSucc 4165138975628, Int.ofNat 4367733056554, Int.negSucc 4444805628531,
    Int.ofNat 4314828794469, Int.negSucc 3911037305067, Int.ofNat 3182261333076, Int.negSucc 2132913643293, Int.ofNat 824919270782, Int.ofNat 588320916270, Int.negSucc 1899440172585, Int.ofNat 2844919582179,
    Int.negSucc 3221787764563, Int.ofNat 2894294795458, Int.negSucc 1953355822723, Int.ofNat 614008536543, Int.ofNat 690784008578, Int.negSucc 1604831655715, Int.ofNat 1815725784688, Int.negSucc 1361495809289,
    Int.ofNat 473196284745, Int.ofNat 403204528420, Int.negSucc 876990842134, Int.ofNat 805320292297, Int.negSucc 276159987545, Int.negSucc 310241287957, Int.ofNat 661310885000, Int.negSucc 558393991432,
    Int.ofNat 136213098438, Int.ofNat 332235128670, Int.negSucc 581402680991, Int.ofNat 476689763160, Int.negSucc 153170003671, Int.negSucc 191012664514, Int.ofNat 351738538836, Int.negSucc 303788601857,
    Int.ofNat 112187839732, Int.ofNat 46915475867, Int.negSucc 122764412780, Int.ofNat 111643443983, Int.negSucc 32628858789, Int.ofNat 18979713040, Int.ofNat 1183635143, Int.ofNat 2524914261,
    Int.negSucc 29299192514, Int.negSucc 15522176785, Int.ofNat 39199162462, Int.negSucc 85626075333, Int.ofNat 63461593520, Int.ofNat 38112888159, Int.negSucc 92820070394, Int.ofNat 123016309491,
    Int.ofNat 15620882675, Int.negSucc 138786490853, Int.ofNat 13102565868, Int.ofNat 10373656935, Int.ofNat 8416129150, Int.ofNat 48056374677, Int.negSucc 26318836605, Int.negSucc 28377352686,
    Int.ofNat 9222414686, Int.ofNat 7585614833, Int.ofNat 12425575098, Int.ofNat 8871904144, Int.ofNat 2426745471, Int.ofNat 1425656502, Int.ofNat 125522380, Int.ofNat 61283818,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 1728951455033, Int.ofNat 3427273786134, Int.negSucc 3339423888269, Int.ofNat 3174006504065, Int.negSucc 2924046560779, Int.ofNat 2556460471809, Int.negSucc 2068833764419, Int.ofNat 1431040148616,
    Int.negSucc 674327659265, Int.negSucc 200480133070, Int.ofNat 1094059708248, Int.negSucc 1953824980917, Int.ofNat 2608793369495, Int.negSucc 2987447201848, Int.ofNat 2925570003629, Int.negSucc 2447843293031,
    Int.ofNat 1542543019973, Int.negSucc 438197408221, Int.negSucc 674811788077, Int.ofNat 1469714407436, Int.negSucc 1771933582874, Int.ofNat 1497658057540, Int.negSucc 781853696855, Int.negSucc 68250161549,
    Int.ofNat 736264849981, Int.negSucc 930296067777, Int.ofNat 652850008669, Int.negSucc 53990623037, Int.negSucc 506720502352, Int.ofNat 753578109354, Int.negSucc 568541314711, Int.ofNat 82913101441,
    Int.ofNat 422858720894, Int.negSucc 669076708705, Int.ofNat 561414226364, Int.negSucc 190050834920, Int.negSucc 216247983849, Int.ofNat 418001633747, Int.negSucc 394446002012, Int.ofNat 157814894471,
    Int.ofNat 67760466181, Int.negSucc 174968564097, Int.ofNat 162441428613, Int.negSucc 32271629968, Int.negSucc 34137188398, Int.ofNat 35804668189, Int.ofNat 21039151692, Int.negSucc 74518853481,
    Int.ofNat 30072485768, Int.ofNat 48237041332, Int.negSucc 145003496606, Int.ofNat 85455871334, Int.ofNat 50608929913, Int.negSucc 96459801879, Int.ofNat 113071855634, Int.ofNat 1370735157,
    Int.negSucc 75242634721, Int.ofNat 15358330169, Int.negSucc 68044406635, Int.ofNat 17275627744, Int.ofNat 84794707415, Int.negSucc 27888899734, Int.negSucc 28812220689, Int.ofNat 1187252008,
    Int.negSucc 1091027373, Int.ofNat 15597459633, Int.ofNat 11866802628, Int.ofNat 4017224047, Int.ofNat 2548785830, Int.ofNat 249807341, Int.ofNat 131853063, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 211542460572, Int.ofNat 451454181832, Int.negSucc 595857465164, Int.ofNat 791758560396, Int.negSucc 1091588569789, Int.ofNat 1420016180028, Int.negSucc 1814257298053, Int.ofNat 2179738024981,
    Int.negSucc 2529689079209, Int.ofNat 2750542904001, Int.negSucc 2837182441101, Int.ofNat 2684204940599, Int.negSucc 2304569004128, Int.ofNat 1661962487926, Int.negSucc 843817664340, Int.negSucc 63661435039,
    Int.ofNat 890653154826, Int.negSucc 1475677647604, Int.ofNat 1686034789630, Int.negSucc 1464524801334, Int.ofNat 892086877262, Int.negSucc 142903717119, Int.negSucc 520197174042, Int.ofNat 873429245307,
    Int.negSucc 802411182758, Int.ofNat 368038913854, Int.ofNat 210908187012, Int.negSucc 647640129744, Int.ofNat 748597428308, Int.negSucc 449016450660, Int.negSucc 48699036185, Int.ofNat 525049517432,
    Int.negSucc 705967550520, Int.ofNat 540397803076, Int.negSucc 156021213972, Int.negSucc 263290802455, Int.ofNat 444307951822, Int.negSucc 397726024737, Int.ofNat 156975467132, Int.ofNat 84374781114,
    Int.negSucc 177673707736, Int.ofNat 142028085579, Int.negSucc 21291144032, Int.negSucc 39851770900, Int.ofNat 21760438299, Int.ofNat 60803451419, Int.negSucc 83804432383, Int.ofNat 13567241367,
    Int.ofNat 57146777624, Int.negSucc 144837892564, Int.ofNat 76266598051, Int.ofNat 38899902687, Int.negSucc 58886996809, Int.ofNat 87853172402, Int.negSucc 41660446205, Int.ofNat 9882868769,
    Int.ofNat 30420736343, Int.negSucc 143748428297, Int.ofNat 18787870741, Int.ofNat 101054420705, Int.negSucc 22674673822, Int.negSucc 12681365924, Int.negSucc 9588603241, Int.negSucc 14837882370,
    Int.ofNat 17733619577, Int.ofNat 14105572477, Int.ofNat 6294080357, Int.ofNat 4307217518, Int.ofNat 475481468, Int.ofNat 271462189, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 1309190051454, Int.negSucc 2625530586919, Int.ofNat 2632705875536, Int.negSucc 2642619038628, Int.ofNat 2630350708685, Int.negSucc 2587505071358, Int.ofNat 2481675882339, Int.negSucc 2298766740832,
    Int.ofNat 2008791008049, Int.negSucc 1607946775488, Int.ofNat 1088648816285, Int.negSucc 483644060069, Int.negSucc 170906821174, Int.ofNat 788194084865, Int.negSucc 1295447664317, Int.ofNat 1580808326142,
    Int.negSucc 1602039740265, Int.ofNat 1311835634094, Int.negSucc 794058379186, Int.ofNat 138398057229, Int.ofNat 451788522701, Int.negSucc 829488433832, Int.ofNat 868297235393, Int.negSucc 566731401719,
    Int.ofNat 68473699240, Int.ofNat 453941848726, Int.negSucc 729140016367, Int.ofNat 698635940596, Int.negSucc 324327181922, Int.negSucc 167741884137, Int.ofNat 572616259483, Int.negSucc 708448644231,
    Int.ofNat 506816699488, Int.negSucc 138742419586, Int.negSucc 249994769012, Int.ofNat 434186788740, Int.negSucc 390779732014, Int.ofNat 186214884558, Int.ofNat 31092506918, Int.negSucc 148157638370,
    Int.ofNat 134963634349, Int.negSucc 56563026159, Int.ofNat 17190159698, Int.ofNat 4404110556, Int.ofNat 44885010937, Int.negSucc 50008317336, Int.negSucc 10085384630, Int.ofNat 28744002068,
    Int.negSucc 90782657134, Int.ofNat 73691657458, Int.negSucc 25215291812, Int.negSucc 7899897662, Int.ofNat 91401760507, Int.negSucc 95607022527, Int.ofNat 69717357212, Int.ofNat 48695892060,
    Int.negSucc 180562775157, Int.ofNat 17140589808, Int.ofNat 79307760631, Int.negSucc 13218031629, Int.ofNat 22803548296, Int.negSucc 20887717927, Int.negSucc 31318608642, Int.ofNat 17781105515,
    Int.ofNat 14108724393, Int.ofNat 9320347807, Int.ofNat 6863622326, Int.ofNat 866028369, Int.ofNat 535168315, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 598460233702, Int.ofNat 1160045645314, Int.negSucc 1098949149998, Int.ofNat 961051192841, Int.negSucc 795991875147, Int.ofNat 549640656058, Int.negSucc 279123451832, Int.negSucc 64943786724,
    Int.ofNat 408155329030, Int.negSucc 786438831312, Int.ofNat 1102599422346, Int.negSucc 1376403410151, Int.ofNat 1500278517515, Int.negSucc 1493868463671, Int.ofNat 1281165256920, Int.negSucc 917106318110,
    Int.ofNat 412702113005, Int.ofNat 123600247921, Int.negSucc 585718262083, Int.ofNat 872165567256, Int.negSucc 875469393613, Int.ofNat 631536327837, Int.negSucc 157742155803, Int.negSucc 331948085565,
    Int.ofNat 722948259526, Int.negSucc 818552958861, Int.ofNat 612921055002, Int.negSucc 168433023803, Int.negSucc 337466407346, Int.ofNat 681918285561, Int.negSucc 752786850657, Int.ofNat 517001159648,
    Int.negSucc 114895153373, Int.negSucc 271871300948, Int.ofNat 475180961406, Int.negSucc 453181340230, Int.ofNat 237013088534, Int.negSucc 8102292818, Int.negSucc 162782935202, Int.ofNat 197146282402,
    Int.negSucc 111146550815, Int.ofNat 47022269687, Int.ofNat 30433194838, Int.negSucc 18656272003, Int.negSucc 25238630880, Int.ofNat 21658431629, Int.negSucc 24249359622, Int.negSucc 51258549126,
    Int.ofNat 100445435023, Int.negSucc 107515643151, Int.ofNat 21042343237, Int.ofNat 126757803264, Int.negSucc 130078912973, Int.ofNat 82913219440, Int.ofNat 51475858073, Int.negSucc 161253282515,
    Int.ofNat 21615693144, Int.ofNat 16218301425, Int.negSucc 4425884923, Int.ofNat 72219565307, Int.negSucc 29863433678, Int.negSucc 45216865878, Int.ofNat 14811734844, Int.ofNat 9993135521,
    Int.ofNat 13018702647, Int.ofNat 10274790303, Int.ofNat 1510080540, Int.ofNat 1010873486, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 444014729665, Int.ofNat 890190052926, Int.negSucc 944144941516, Int.ofNat 998070197109, Int.negSucc 1091398871790, Int.ofNat 1170346685396, Int.negSucc 1261519173434, Int.ofNat 1312432652673,
    Int.negSucc 1333817513600, Int.ofNat 1282801496968, Int.negSucc 1157938942785, Int.ofNat 943087772982, Int.negSucc 638199089572, Int.ofNat 275930158568, Int.ofNat 126602269851, Int.negSucc 481234932584,
    Int.ofNat 759211632025, Int.negSucc 855714415290, Int.ofNat 776315058331, Int.negSucc 482813439364, Int.ofNat 68347879322, Int.ofNat 388997234590, Int.negSucc 740335582180, Int.ofNat 876576886426,
    Int.negSucc 738861635528, Int.ofNat 356633168714, Int.ofNat 148418298243, Int.negSucc 593396141777, Int.ofNat 832812578381, Int.negSucc 760371668520, Int.ofNat 436984494354, Int.ofNat 7241645712,
    Int.negSucc 397925561413, Int.ofNat 550329440925, Int.negSucc 494057509134, Int.ofNat 224710101539, Int.ofNat 45236996698, Int.negSucc 214941834911, Int.ofNat 248124792302, Int.negSucc 117399086662,
    Int.ofNat 5963951032, Int.ofNat 69124709782, Int.negSucc 43151674391, Int.negSucc 43447425177, Int.ofNat 83418711067, Int.negSucc 52782665036, Int.negSucc 69955981078, Int.ofNat 134293147006,
    Int.negSucc 145843848580, Int.ofNat 21625332503, Int.ofNat 150942693691, Int.negSucc 128326639511, Int.ofNat 71519762140, Int.ofNat 25184386745, Int.negSucc 101710151949, Int.ofNat 39932208795,
    Int.negSucc 71052649619, Int.negSucc 617564720, Int.ofNat 120892141764, Int.negSucc 34286130204, Int.negSucc 48858081939, Int.ofNat 8424518272, Int.negSucc 51384248, Int.ofNat 17105983382,
    Int.ofNat 14363896977, Int.ofNat 2521803637, Int.ofNat 1830500636, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 513551995409, Int.negSucc 1017211373178, Int.ofNat 999664334115, Int.negSucc 958451838250, Int.ofNat 902758635079, Int.negSucc 813696805646, Int.ofNat 700123734544, Int.negSucc 544371631007,
    Int.ofNat 359584265974, Int.negSucc 137270256968, Int.negSucc 99568825946, Int.ofNat 341074002376, Int.negSucc 553086621491, Int.ofNat 706024357708, Int.negSucc 767027628304, Int.ofNat 705409736873,
    Int.negSucc 519753224809, Int.ofNat 216085598643, Int.ofNat 148991053574, Int.negSucc 508820868593, Int.ofNat 774869433023, Int.negSucc 858400504272, Int.ofNat 738625549909, Int.negSucc 394285118435,
    Int.negSucc 44532256928, Int.ofNat 504473243320, Int.negSucc 789515161420, Int.ofNat 844985291193, Int.negSucc 633870396428, Int.ofNat 226657337659, Int.ofNat 182841671877, Int.negSucc 508282390707,
    Int.ofNat 564253839770, Int.negSucc 430834247189, Int.ofNat 153763829463, Int.ofNat 112250841374, Int.negSucc 230214190587, Int.ofNat 217918404327, Int.negSucc 85259539280, Int.negSucc 28108755756,
    Int.ofNat 64602222591, Int.negSucc 1071284498, Int.negSucc 70052132126, Int.ofNat 97382689474, Int.negSucc 39061990640, Int.negSucc 107700536856, Int.ofNat 137163527313, Int.negSucc 124267571199,
    Int.ofNat 21771206666, Int.ofNat 122431576586, Int.negSucc 103401299018, Int.ofNat 79775534248, Int.negSucc 25417587561, Int.negSucc 42029036849, Int.ofNat 70776904079, Int.negSucc 150295478279,
    Int.negSucc 2045577844, Int.ofNat 148859790228, Int.negSucc 33890068713, Int.negSucc 34441327297, Int.negSucc 901740644, Int.negSucc 16959146722, Int.ofNat 21062852220, Int.ofNat 18567413349,
    Int.ofNat 4034726345, Int.ofNat 3179290579, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_5_r3_e0_p5 : List (List Int) := [
  [
    Int.ofNat 42730274504, Int.negSucc 106412037591, Int.ofNat 128214940318, Int.negSucc 190634565667, Int.ofNat 250958460670, Int.negSucc 346285289339, Int.ofNat 430931602660, Int.negSucc 536227692897,
    Int.ofNat 613216324511, Int.negSucc 683991139226, Int.ofNat 700665564146, Int.negSucc 675329389807, Int.ofNat 574597922765, Int.negSucc 405500353109, Int.ofNat 171959926069, Int.ofNat 116083848446,
    Int.negSucc 397627179491, Int.ofNat 662541287439, Int.negSucc 802778845115, Int.ofNat 837138762519, Int.negSucc 668300471858, Int.ofNat 385074857168, Int.ofNat 27163191717, Int.negSucc 420728526241,
    Int.ofNat 724969585713, Int.negSucc 845191378672, Int.ofNat 722754415694, Int.negSucc 438355976598, Int.ofNat 25244687791, Int.ofNat 316366645701, Int.negSucc 531840578449, Int.ofNat 528164378401,
    Int.negSucc 352319111947, Int.ofNat 103944433288, Int.ofNat 111932798846, Int.negSucc 209442768243, Int.ofNat 178008188861, Int.negSucc 81367005310, Int.ofNat 6601272218, Int.ofNat 31817986057,
    Int.ofNat 29787160594, Int.negSucc 58475695284, Int.ofNat 51928651750, Int.negSucc 21748946623, Int.negSucc 97047313900, Int.ofNat 107113128089, Int.negSucc 95300962104, Int.ofNat 49354426027,
    Int.ofNat 51564895918, Int.negSucc 86399400771, Int.ofNat 130297042786, Int.negSucc 77801233419, Int.negSucc 17608387740, Int.ofNat 101792168398, Int.negSucc 191103572795, Int.negSucc 3363262544,
    Int.ofNat 139499141373, Int.negSucc 31010322883, Int.ofNat 2463538935, Int.negSucc 11713799536, Int.negSucc 39826754695, Int.ofNat 24173873364, Int.ofNat 21798734051, Int.ofNat 6186314608,
    Int.ofNat 5298817633, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 343307541894, Int.ofNat 689613806316, Int.negSucc 682826209641, Int.ofNat 680275514892, Int.negSucc 659845805286, Int.ofNat 638689689335, Int.negSucc 584540693144, Int.ofNat 523313541738,
    Int.negSucc 411005707893, Int.ofNat 289255860561, Int.negSucc 104951974745, Int.negSucc 77095155494, Int.ofNat 311708366774, Int.negSucc 507769447801, Int.ofNat 713443049196, Int.negSucc 822351977173,
    Int.ofNat 875237945829, Int.negSucc 784460440084, Int.ofNat 595421108314, Int.negSucc 286826137707, Int.negSucc 79414529557, Int.ofNat 437747713541, Int.negSucc 728943862988, Int.ofNat 853023141800,
    Int.negSucc 810453444959, Int.ofNat 570290897047, Int.negSucc 224631690246, Int.negSucc 150180717480, Int.ofNat 439667682732, Int.negSucc 567509849672, Int.ofNat 510199990106, Int.negSucc 324236010281,
    Int.ofNat 67085256055, Int.ofNat 119663122594, Int.negSucc 223157122556, Int.ofNat 206915889119, Int.negSucc 105583336292, Int.ofNat 43278525194, Int.ofNat 32357469301, Int.negSucc 6931767590,
    Int.negSucc 26086412651, Int.ofNat 23869014669, Int.negSucc 40202750978, Int.negSucc 38976003387, Int.ofNat 84362726659, Int.negSucc 117192549851, Int.ofNat 97342115087, Int.negSucc 4507743958,
    Int.negSucc 96290439558, Int.ofNat 199261673240, Int.negSucc 108123743061, Int.negSucc 31548727064, Int.ofNat 116302019488, Int.negSucc 183880439349, Int.ofNat 4142594498, Int.ofNat 89135574294,
    Int.negSucc 29840748670, Int.ofNat 59453419391, Int.negSucc 21914655690, Int.negSucc 65155108343, Int.ofNat 25662222958, Int.ofNat 22394769784, Int.ofNat 9092078657, Int.ofNat 8478108213,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 4818747607, Int.ofNat 13316758152, Int.negSucc 27737933309, Int.ofNat 88029506748, Int.negSucc 140682823109, Int.ofNat 237681665187, Int.negSucc 326662625956, Int.ofNat 452883353316,
    Int.negSucc 565343328653, Int.ofNat 696680203018, Int.negSucc 798844731758, Int.ofNat 886757616246, Int.negSucc 920612719306, Int.ofNat 898291513216, Int.negSucc 799273778065, Int.ofNat 615944798604,
    Int.negSucc 361163057731, Int.ofNat 42309553525, Int.ofNat 290232335030, Int.negSucc 600563349081, Int.ofNat 826063962910, Int.negSucc 918556652296, Int.ofNat 859061515244, Int.negSucc 633643441995,
    Int.ofNat 306357210228, Int.ofNat 69715850288, Int.negSucc 395714714295, Int.ofNat 582650560849, Int.negSucc 623066294313, Int.ofNat 463500437390, Int.negSucc 243278469020, Int.negSucc 30381409654,
    Int.ofNat 210449025560, Int.negSucc 267290978338, Int.ofNat 237163025405, Int.negSucc 89392409311, Int.ofNat 1215819832, Int.ofNat 69182173440, Int.negSucc 50347779352, Int.negSucc 29112678912,
    Int.ofNat 64780277901, Int.negSucc 76815215297, Int.negSucc 6662337981, Int.ofNat 101160616016, Int.negSucc 180914622966, Int.ofNat 130232741840, Int.negSucc 1562757115, Int.negSucc 121571333815,
    Int.ofNat 237624797919, Int.negSucc 110707967206, Int.negSucc 52154678890, Int.ofNat 105240091355, Int.negSucc 147670095658, Int.ofNat 27096248884, Int.ofNat 11930936160, Int.negSucc 34317852581,
    Int.ofNat 125778493285, Int.negSucc 29524874677, Int.negSucc 86770387093, Int.ofNat 24913667129, Int.ofNat 18221183776, Int.ofNat 12810907685, Int.ofNat 13027337010, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 439472289114, Int.negSucc 885703450185, Int.ofNat 892684930330, Int.negSucc 910859919915, Int.ofNat 924697926141, Int.negSucc 942262672542, Int.ofNat 946157983086, Int.negSucc 940350476754,
    Int.ofNat 907673606531, Int.negSucc 846794482525, Int.ofNat 746487133813, Int.negSucc 600055780071, Int.ofNat 412667831963, Int.negSucc 174102716416, Int.negSucc 81338239749, Int.ofNat 365157528649,
    Int.negSucc 608142054362, Int.ofNat 825025904897, Int.negSucc 927488000554, Int.ofNat 942840946734, Int.negSucc 808316863738, Int.ofNat 571746909343, Int.negSucc 248920133186, Int.negSucc 109134481337,
    Int.ofNat 397123921280, Int.negSucc 614865234555, Int.ofNat 633734669476, Int.negSucc 549118477948, Int.ofNat 308813643533, Int.negSucc 54224028170, Int.negSucc 161894314232, Int.ofNat 291912774709,
    Int.negSucc 259156198275, Int.ofNat 173898741759, Int.negSucc 20747668847, Int.negSucc 68642423785, Int.ofNat 78798268886, Int.negSucc 18070722238, Int.negSucc 74774804459, Int.ofNat 120992517477,
    Int.negSucc 81558974313, Int.negSucc 46491124246, Int.ofNat 140749191711, Int.negSucc 220262988092, Int.ofNat 125535480086, Int.ofNat 42605742369, Int.negSucc 133791372890, Int.ofNat 220455519727,
    Int.negSucc 102810727972, Int.negSucc 40385875487, Int.ofNat 75394988736, Int.negSucc 119102452210, Int.ofNat 64566540528, Int.negSucc 64345512881, Int.negSucc 45561651814, Int.ofNat 184383095779,
    Int.negSucc 33641317478, Int.negSucc 96813750517, Int.ofNat 21741963240, Int.ofNat 6992216402, Int.ofNat 17307225636, Int.ofNat 19230830824, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 326280787610, Int.ofNat 660816937460, Int.negSucc 625080061113, Int.ofNat 605108719528, Int.negSucc 536722209436, Int.ofNat 482448144827, Int.negSucc 372793664195, Int.ofNat 276658603384,
    Int.negSucc 120005820104, Int.negSucc 19020823547, Int.ofNat 214683844718, Int.negSucc 379421465621, Int.ofNat 579663196884, Int.negSucc 724711415439, Int.ofNat 863452902583, Int.negSucc 919353261166,
    Int.ofNat 916914661627, Int.negSucc 822706822589, Int.ofNat 636812156896, Int.negSucc 397986919681, Int.ofNat 86673143242, Int.ofNat 183937284756, Int.negSucc 451750376725, Int.ofNat 579169045963,
    Int.negSucc 626821079257, Int.ofNat 519908942494, Int.negSucc 333958750031, Int.ofNat 106849805683, Int.ofNat 111009199470, Int.negSucc 227021567033, Int.ofNat 261511288580, Int.negSucc 184488117874,
    Int.ofNat 70880799711, Int.ofNat 29541562752, Int.negSucc 64598485772, Int.ofNat 34914070216, Int.ofNat 59242902458, Int.negSucc 109234060039, Int.ofNat 111750115485, Int.negSucc 43658839010,
    Int.negSucc 112874266128, Int.ofNat 160676924932, Int.negSucc 195922683656, Int.ofNat 100732554305, Int.ofNat 67871289496, Int.negSucc 119720106626, Int.ofNat 175253841772, Int.negSucc 108878467016,
    Int.ofNat 14319599698, Int.ofNat 46492499602, Int.negSucc 127866590184, Int.ofNat 106664722216, Int.negSucc 111215236136, Int.negSucc 60400906989, Int.ofNat 217673712491, Int.negSucc 35160927650,
    Int.negSucc 87852172601, Int.ofNat 16608264638, Int.negSucc 13195234323, Int.ofNat 22419324605, Int.ofNat 27280946053, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 129120152587, Int.ofNat 280559293552, Int.negSucc 291693709657, Int.ofNat 345610583812, Int.negSucc 388923055501, Int.ofNat 468592233316, Int.negSucc 537747168984, Int.ofNat 630032725866,
    Int.negSucc 709691708811, Int.ofNat 790151328801, Int.negSucc 852541781687, Int.ofNat 884637862682, Int.negSucc 891609673251, Int.ofNat 835229577202, Int.negSucc 751918689322, Int.ofNat 585790184635,
    Int.negSucc 407247177573, Int.ofNat 159622136719, Int.ofNat 62633699136, Int.negSucc 299265370462, Int.ofNat 461105937393, Int.negSucc 565718252250, Int.ofNat 570455888134, Int.negSucc 484743983487,
    Int.ofNat 334160698631, Int.negSucc 140400077185, Int.negSucc 36725040137, Int.ofNat 162862819366, Int.negSucc 219499167448, Int.ofNat 188120727416, Int.negSucc 118292374061, Int.ofNat 37523640059,
    Int.ofNat 26497847708, Int.negSucc 4249242080, Int.negSucc 11485161111, Int.ofNat 85730863977, Int.negSucc 100413658087, Int.ofNat 49879443829, Int.negSucc 5516356815, Int.negSucc 130949330283,
    Int.ofNat 150115480341, Int.negSucc 147403650226, Int.ofNat 92011562154, Int.ofNat 41368629515, Int.negSucc 97793229250, Int.ofNat 157902747001, Int.negSucc 137617440659, Int.ofNat 81361508103,
    Int.ofNat 37918530640, Int.negSucc 175417739091, Int.ofNat 139139975934, Int.negSucc 114752257435, Int.negSucc 72237585578, Int.ofNat 215125579027, Int.negSucc 36815527514, Int.negSucc 55646752554,
    Int.ofNat 10691957489, Int.negSucc 43198468557, Int.ofNat 27845229595, Int.ofNat 37201290073, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 425233002930, Int.negSucc 862597305831, Int.ofNat 857751569332, Int.negSucc 875749213118, Int.ofNat 872586563468, Int.negSucc 887803116006, Int.ofNat 873996883752, Int.negSucc 870806247250,
    Int.ofNat 828764542353, Int.negSucc 787016386536, Int.ofNat 698628055149, Int.negSucc 600752460086, Int.ofNat 457253287584, Int.negSucc 301063508608, Int.ofNat 116618250413, Int.ofNat 70263761470,
    Int.negSucc 249476049244, Int.ofNat 405644747070, Int.negSucc 511413404202, Int.ofNat 563790206605, Int.negSucc 544454246459, Int.ofNat 458444654705, Int.negSucc 329318120999, Int.ofNat 154882073068,
    Int.negSucc 10039721578, Int.negSucc 133262767940, Int.ofNat 189906742601, Int.negSucc 207871788955, Int.ofNat 168086108435, Int.negSucc 85673138913, Int.ofNat 47958424924, Int.ofNat 20328087099,
    Int.ofNat 12780618991, Int.negSucc 21790080119, Int.ofNat 54671438835, Int.negSucc 84188679459, Int.ofNat 20467748104, Int.ofNat 1818098721, Int.negSucc 102202782289, Int.ofNat 144185985668,
    Int.negSucc 143810242477, Int.ofNat 109300129195, Int.negSucc 1806079547, Int.negSucc 100152076305, Int.ofNat 197588748475, Int.negSucc 173116310744, Int.ofNat 112673246799, Int.ofNat 54778997173,
    Int.negSucc 233303279879, Int.ofNat 151772941135, Int.negSucc 84051222812, Int.negSucc 74300366785, Int.ofNat 179253474998, Int.negSucc 42293895843, Int.negSucc 1631821829, Int.ofNat 5736761613,
    Int.negSucc 82208727350, Int.ofNat 33156120622, Int.ofNat 48775024763, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 336500542106, Int.ofNat 674445222744, Int.negSucc 652466775606, Int.ofNat 632853018861, Int.negSucc 587067042795, Int.ofNat 542448306174, Int.negSucc 467498632970, Int.ofNat 393000462480,
    Int.negSucc 285544323438, Int.ofNat 180167102330, Int.negSucc 45304788728, Int.negSucc 81631261434, Int.ofNat 223418249244, Int.negSucc 347144749173, Int.ofNat 457562278613, Int.negSucc 539885875798,
    Int.ofNat 572363046733, Int.negSucc 576746909870, Int.ofNat 502069609241, Int.negSucc 419997291632, Int.ofNat 258474940197, Int.negSucc 129616301762, Int.negSucc 38547890836, Int.ofNat 139938486568,
    Int.negSucc 215607144469, Int.ofNat 235912085675, Int.negSucc 182246553516, Int.ofNat 141746213727, Int.negSucc 31765915477, Int.ofNat 5637740124, Int.ofNat 40453348891, Int.negSucc 15117955913,
    Int.negSucc 34700742618, Int.ofNat 56101071838, Int.negSucc 100567129907, Int.ofNat 47107118474, Int.ofNat 6829720934, Int.negSucc 104146597972, Int.ofNat 175142452157, Int.negSucc 193351841988,
    Int.ofNat 121960823399, Int.ofNat 4402981058, Int.negSucc 138730597904, Int.ofNat 265977587923, Int.negSucc 188915639350, Int.ofNat 83670198214, Int.ofNat 84599349109, Int.negSucc 263940935167,
    Int.ofNat 145133670420, Int.negSucc 46645317866, Int.negSucc 63798677026, Int.ofNat 126501225497, Int.negSucc 54649970970, Int.ofNat 66017843427, Int.ofNat 3665160711, Int.negSucc 127395082168,
    Int.ofNat 37841983117, Int.ofNat 61498944267, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_5_r3_e0_p6 : List (List Int) := [
  [
    Int.negSucc 25085570940, Int.ofNat 57013934262, Int.negSucc 75606171870, Int.ofNat 105928988836, Int.negSucc 149732408970, Int.ofNat 198890428014, Int.negSucc 264357886128, Int.ofNat 323133372505,
    Int.negSucc 401065037411, Int.ofNat 453562922365, Int.negSucc 527053414857, Int.ofNat 550684053331, Int.negSucc 595995017828, Int.ofNat 566721335999, Int.negSucc 560137497838, Int.ofNat 465019380914,
    Int.negSucc 396410353762, Int.ofNat 250174618796, Int.negSucc 137486683503, Int.negSucc 9129557260, Int.ofNat 118063634650, Int.negSucc 195560640732, Int.ofNat 246881733705, Int.negSucc 214640231787,
    Int.ofNat 191403742845, Int.negSucc 85618960648, Int.ofNat 32452571397, Int.ofNat 44398227364, Int.negSucc 56585267857, Int.ofNat 29940156369, Int.ofNat 15005427328, Int.negSucc 94462499489,
    Int.ofNat 121579078293, Int.negSucc 120822203036, Int.ofNat 48469680225, Int.ofNat 57746001973, Int.negSucc 180938780119, Int.ofNat 225001903524, Int.negSucc 226948349159, Int.ofNat 93125577145,
    Int.ofNat 82403613588, Int.negSucc 191847987229, Int.ofNat 303465411034, Int.negSucc 172112540023, Int.ofNat 15207857307, Int.ofNat 107950057390, Int.negSucc 249327141795, Int.ofNat 130649604748,
    Int.negSucc 32290979894, Int.negSucc 44599686403, Int.ofNat 81642134650, Int.negSucc 74615628303, Int.ofNat 133532953716, Int.ofNat 6045688124, Int.negSucc 174009562704, Int.ofNat 41385577174,
    Int.ofNat 74583826025, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 258676852090, Int.negSucc 546904291016, Int.ofNat 522689113332, Int.negSucc 556757819299, Int.ofNat 534375363679, Int.negSucc 567545543606, Int.ofNat 539740048607, Int.negSucc 562189467898,
    Int.ofNat 519374428353, Int.negSucc 518457973039, Int.ofNat 451997749688, Int.negSucc 416420392922, Int.ofNat 324350422552, Int.negSucc 251264683747, Int.ofNat 145068910872, Int.negSucc 47743802360,
    Int.negSucc 44640205687, Int.ofNat 134826848880, Int.negSucc 177158344116, Int.ofNat 222217778207, Int.negSucc 192922818715, Int.ofNat 174343118731, Int.negSucc 93628640930, Int.ofNat 37150042759,
    Int.ofNat 30317217973, Int.negSucc 61892530303, Int.ofNat 53638852419, Int.negSucc 15736571987, Int.negSucc 56002941488, Int.ofNat 125542728467, Int.negSucc 161610058675, Int.ofNat 156608781897,
    Int.negSucc 81485145583, Int.negSucc 45236936175, Int.ofNat 150814634311, Int.negSucc 274849260620, Int.ofNat 242621477476, Int.negSucc 179008328361, Int.ofNat 21851671206, Int.ofNat 183654496068,
    Int.negSucc 225927602522, Int.ofNat 277263846138, Int.negSucc 134490925894, Int.negSucc 44227809733, Int.ofNat 114759055150, Int.negSucc 205852291850, Int.ofNat 123168556942, Int.negSucc 54293442456,
    Int.negSucc 26537314369, Int.ofNat 67519853144, Int.negSucc 99612837656, Int.ofNat 184924146090, Int.ofNat 13573798959, Int.negSucc 216040367848, Int.ofNat 43351419846, Int.ofNat 87014463696,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 179207308286, Int.ofNat 349687495974, Int.negSucc 347596485398, Int.ofNat 328999618221, Int.negSucc 313724458948, Int.ofNat 285051641788, Int.negSucc 253726204956, Int.ofNat 214963713881,
    Int.negSucc 166388340909, Int.ofNat 119933811823, Int.negSucc 57698737150, Int.ofNat 10689394236, Int.ofNat 54034287542, Int.negSucc 89064279003, Int.ofNat 137788168500, Int.negSucc 146474696286,
    Int.ofNat 160019695067, Int.negSucc 135310576380, Int.ofNat 107421836057, Int.negSucc 60679299559, Int.ofNat 11661698715, Int.ofNat 25201821864, Int.negSucc 50600906118, Int.ofNat 44227663095,
    Int.negSucc 8192657496, Int.negSucc 39999278100, Int.ofNat 120359694397, Int.negSucc 156151140266, Int.ofNat 195667318365, Int.negSucc 156019769407, Int.ofNat 73948096434, Int.ofNat 24623899796,
    Int.negSucc 185736267813, Int.ofNat 228359662112, Int.negSucc 293732983606, Int.ofNat 202792224554, Int.negSucc 65256259277, Int.negSucc 56918529827, Int.ofNat 240420165521, Int.negSucc 228737720840,
    Int.ofNat 212459788957, Int.negSucc 99788405690, Int.negSucc 61417517521, Int.ofNat 112846207101, Int.negSucc 172973246907, Int.ofNat 130524328162, Int.negSucc 99965454074, Int.negSucc 21223291287,
    Int.ofNat 94670590226, Int.negSucc 124048934572, Int.ofNat 206645602839, Int.ofNat 25749692807, Int.negSucc 247328197460, Int.ofNat 43469612089, Int.ofNat 97669295986, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 19206210728, Int.negSucc 31753523665, Int.ofNat 30653865371, Int.negSucc 17023993483, Int.ofNat 8578022435, Int.ofNat 9776408647, Int.negSucc 23790414107, Int.ofNat 42648947034,
    Int.negSucc 58728924618, Int.ofNat 71736605923, Int.negSucc 84723073147, Int.ofNat 84602680434, Int.negSucc 89009157388, Int.ofNat 71131344190, Int.negSucc 64208825100, Int.ofNat 32268292177,
    Int.negSucc 17772668594, Int.negSucc 11650394416, Int.ofNat 22430898852, Int.negSucc 23098889241, Int.ofNat 17576794109, Int.ofNat 29329593619, Int.negSucc 51370989463, Int.ofNat 130987448186,
    Int.negSucc 147153777852, Int.ofNat 199512123149, Int.negSucc 176893615632, Int.ofNat 132141785079, Int.negSucc 65823158582, Int.negSucc 77353274843, Int.ofNat 136247195354, Int.negSucc 265635899586,
    Int.ofNat 247765494607, Int.negSucc 223432227704, Int.ofNat 130507566117, Int.ofNat 38934271446, Int.negSucc 113196702395, Int.ofNat 237845806712, Int.negSucc 218015874239, Int.ofNat 163995118573,
    Int.negSucc 79242180991, Int.negSucc 48424568382, Int.ofNat 121172140055, Int.negSucc 183264303567, Int.ofNat 147113091922, Int.negSucc 136714262165, Int.negSucc 36286692105, Int.ofNat 155889164990,
    Int.negSucc 140937834879, Int.ofNat 191930336527, Int.ofNat 40886415309, Int.negSucc 262886376152, Int.ofNat 41693011950, Int.ofNat 105482839665, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 9881413001, Int.negSucc 38819760369, Int.ofNat 20553542354, Int.negSucc 40139053134, Int.ofNat 22115398674, Int.negSucc 40919161394, Int.ofNat 22314845868, Int.negSucc 38052873660,
    Int.ofNat 18726644734, Int.negSucc 28694671511, Int.ofNat 10628026971, Int.negSucc 12875330982, Int.ofNat 1690578027, Int.ofNat 3428727354, Int.ofNat 1780965075, Int.ofNat 7114871851,
    Int.ofNat 24606543754, Int.negSucc 17463308625, Int.ofNat 77922083829, Int.negSucc 75607904556, Int.ofNat 147884888818, Int.negSucc 145791909341, Int.ofNat 189799381404, Int.negSucc 175814125533,
    Int.ofNat 145785129142, Int.negSucc 111300184423, Int.negSucc 2750100080, Int.ofNat 46553367148, Int.negSucc 183344819679, Int.ofNat 203545769420, Int.negSucc 255214380784, Int.ofNat 223462701057,
    Int.negSucc 134435555147, Int.ofNat 61426124692, Int.ofNat 90993305630, Int.negSucc 153198806671, Int.ofNat 224383389182, Int.negSucc 216271370868, Int.ofNat 157672549310, Int.negSucc 59176456238,
    Int.negSucc 52408314558, Int.ofNat 152767244854, Int.negSucc 235951302586, Int.ofNat 156131509241, Int.negSucc 130626599932, Int.negSucc 71044966423, Int.ofNat 228614683215, Int.negSucc 144271712640,
    Int.ofNat 143147869048, Int.ofNat 56471941797, Int.negSucc 260060376481, Int.ofNat 38211721140, Int.ofNat 109619421612, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 2401566520, Int.ofNat 10733894987, Int.negSucc 4219166086, Int.ofNat 11776757259, Int.negSucc 2593243008, Int.ofNat 14176986650, Int.negSucc 574770066, Int.ofNat 18936936632,
    Int.negSucc 47952962, Int.ofNat 28261292822, Int.negSucc 4876959910, Int.ofNat 45622950557, Int.negSucc 20786424570, Int.ofNat 74392732288, Int.negSucc 53043546124, Int.ofNat 114116290390,
    Int.negSucc 101020635717, Int.ofNat 154967161144, Int.negSucc 151074255893, Int.ofNat 174215159291, Int.negSucc 173562801523, Int.ofNat 141946130938, Int.negSucc 133056946527, Int.ofNat 41381637280,
    Int.negSucc 15903538363, Int.negSucc 103561332038, Int.ofNat 138436229993, Int.negSucc 219377436642, Int.ofNat 236254848187, Int.negSucc 219869470284, Int.ofNat 186791877225, Int.negSucc 78113645316,
    Int.negSucc 5965060347, Int.ofNat 127890194466, Int.negSucc 202948029140, Int.ofNat 248767045602, Int.negSucc 219427160273, Int.ofNat 159992347609, Int.negSucc 13334150965, Int.negSucc 113145661996,
    Int.ofNat 200926717776, Int.negSucc 293835397296, Int.ofNat 139427812102, Int.negSucc 66566888638, Int.negSucc 115980171875, Int.ofNat 284183894763, Int.negSucc 131189572690, Int.ofNat 71229112097,
    Int.ofNat 69782225090, Int.negSucc 239178795018, Int.ofNat 33419848055, Int.ofNat 109619421612, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.ofNat 24051305955, Int.negSucc 9446429533, Int.ofNat 49941889637, Int.negSucc 13121631044, Int.ofNat 55743380588, Int.negSucc 21485870243, Int.ofNat 66302197389, Int.negSucc 36419453862,
    Int.ofNat 82643616071, Int.negSucc 60085567417, Int.ofNat 105213502201, Int.negSucc 93433872726, Int.ofNat 132224110930, Int.negSucc 133469185702, Int.ofNat 157263222304, Int.negSucc 169843681389,
    Int.ofNat 167383249400, Int.negSucc 183128096283, Int.ofNat 144428211215, Int.negSucc 149041869382, Int.ofNat 72928895697, Int.negSucc 52458194676, Int.negSucc 44951738050, Int.ofNat 91250692998,
    Int.negSucc 174494666454, Int.ofNat 222135302803, Int.negSucc 248985273334, Int.ofNat 252586466015, Int.negSucc 200421301478, Int.ofNat 127567204574, Int.negSucc 16739793931, Int.negSucc 101129053902,
    Int.ofNat 208680685859, Int.negSucc 263842007028, Int.ofNat 294492385059, Int.negSucc 194088118544, Int.ofNat 108099000792, Int.ofNat 70413700917, Int.negSucc 224314749556, Int.ofNat 239912089837,
    Int.negSucc 306280137088, Int.ofNat 88869944602, Int.ofNat 42080571825, Int.negSucc 156390819629, Int.ofNat 299615346701, Int.negSucc 103054283431, Int.negSucc 7659008394, Int.ofNat 78551522331,
    Int.negSucc 203490953587, Int.ofNat 27842524731, Int.ofNat 105482839665, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
],
  [
    Int.negSucc 232118764801, Int.ofNat 483777976406, Int.negSucc 465698895586, Int.ofNat 484075801951, Int.negSucc 468541960127, Int.ofNat 481350811026, Int.negSucc 467860541646, Int.ofNat 468592946713,
    Int.negSucc 454677016122, Int.ofNat 434694011233, Int.negSucc 415362900199, Int.ofNat 364830806064, Int.negSucc 332437445814, Int.ofNat 243164247319, Int.negSucc 188869286579, Int.ofNat 59848285565,
    Int.ofNat 21744529449, Int.negSucc 176541421459, Int.ofNat 278868733209, Int.negSucc 423946448887, Int.ofNat 518809193143, Int.negSucc 599437940733, Int.ofNat 634979241638, Int.negSucc 597194174710,
    Int.ofNat 517001948771, Int.negSucc 346095468589, Int.ofNat 136195129294, Int.ofNat 106000779958, Int.negSucc 363401454533, Int.ofNat 542723052901, Int.negSucc 669951218411, Int.ofNat 656115705987,
    Int.negSucc 499715667895, Int.ofNat 283787029946, Int.ofNat 85354156590, Int.negSucc 338682017178, Int.ofNat 570115169100, Int.negSucc 634439179690, Int.ofNat 427732483321, Int.negSucc 242871521310,
    Int.negSucc 171803493179, Int.ofNat 388648409784, Int.negSucc 423079583303, Int.ofNat 400805987818, Int.negSucc 55327852590, Int.negSucc 142798425446, Int.ofNat 192815670860, Int.negSucc 232991214877,
    Int.ofNat 22041755267, Int.ofNat 97669295986, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0,
    Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0, Int.ofNat 0
]
]

private def c2_LHA_5_r3_e0_M : List (List Int) := c2_LHA_5_r3_e0_p0 ++ c2_LHA_5_r3_e0_p1 ++ c2_LHA_5_r3_e0_p2 ++ c2_LHA_5_r3_e0_p3 ++ c2_LHA_5_r3_e0_p4 ++ c2_LHA_5_r3_e0_p5 ++ c2_LHA_5_r3_e0_p6
private def c2_LHA_5_r3_e0 : List (List Int) × Nat := (c2_LHA_5_r3_e0_M, 416475531661054562)
private def c2_LHA_5_r3 : List (List (List Int) × Nat) := [c2_LHA_5_r3_e0]

private def c2_LHA_5_pms : List BSMonomPM := [
  BSMonomPM.mk 56 0x29839e55cee094bf0 0xa8cb82e00b2dd032498 true 0x23b44647c495a4347c9ec3e9c2c1eca9f05e8b6a47def81d89fd379f75e179646e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000182f554079db0ea2637339e6b34269c5079b5601e848c381953804143719be366500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004bd41ea78da51a417cb4abbb4ea06de7e5dfce3ff7e6d803c9ca1025ff557018780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004826a6a657dc90b1a31de28b8865cef56c0409075c38e219ba794fcc0a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006cf321dfb59797612b9375d76d2bd2959cd5f002272c807d13cf126880bb077380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a79191be63f8370ac4f656de83d15baa803e22d324718b7675a05e8fb280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057acaefdf5345063c0a29ab99d8370711dd460feb86bc5a3db58843bd20ef5ac60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034e3810d39432450b173fdafd127f3e6521a5ec71752c80eb9ccc756a9a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c3ab82af2f83bd26f330dbfc948dd0900514627230759413265ee2aa1c0ab120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ee4a3f749c436739f908541149abec3602f1a57f5da4191166d1be537d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f06d11c61abda6cb4a75b620e466068333901d17edde9a5036b77fb177af9d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000076d282b774ff5490ea74fe0efa05377dc5742984a7c951df8ee7f7d43400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039c66d63427471b0c0d4a358cbef1198e54169ebb29831895ce90553efbd9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b4ff6210582f04659e38bf18d6e08bc4573fc92fc0ac2eb89c60d11a60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2bb032b9350ee55508c4d341b4b1108d1f19949643aed7622d8fa0bf34e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ed27597d6b76de3bffd6c8ca2555eb140ccc5ad13f5b3b3564b0fc10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001588a9e6a8e6a8a84d3f4e246bfa562a5e3f4fb01fc499ea1887dff094000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a066922a6a3b0dd47de166904d663a284eac7f9b953302933257c1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022ef0872342c212e0305c122d88e81a994c29d30ec151c6f6b2949181c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b7cd41dc5cc52873009686f1c49b01f42bd6a663e4a899a0655ba3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c09f5b468a41fe792701838457a79ae39609f45825dcb860cdce74f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004018c7c49628aec971c6466596f1ece0def11cef7be1bc2af4266d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b93b43533e3fd6586eb29d68a09495e8466ecbc012babf6ebf53dac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f94bdea9f746745339932fe212bc594a1553ebf386a7568684fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002211eb7ca06148ee0680dc1736098eeaf6c9dcee1ff2e410042b350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000093049587102b825c3e43953cd2a5ad690fcc2a7c566ab98b359000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000151ec1d0b30fee5918aae253816b7e5948a5be103afc302c7b65400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000093e60012f9f93582ab237d340ad49d80e50bfc91f587880cb800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a62d106126ea6f2030bbd72c05fcbd924839eb64749149e7ce000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007216b9ad1d76d49b6d4ae5dd500fa79d9097c96ae0b104f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040a91449c4228ce48b14e979ac5e3ee364d67fef316dc3e24000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000437e67a778e4e04f529fc8dd3a9aeec28e1f34201a095d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013cac145a4e46fc73d9d4046f0c3c63c631e002529dab5e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e7e6ddf600ec58b2ed95445ca7348ca1dad1d36685c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b86032844df0d9b839b43bb8253c44e3434c67ec23e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a6d868dccb131af33352ff16e9a354bff4047e514800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd6cd0d61096fda3b0771fe4e220180aea1d747c300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a8dac66adaa0d23522274f4853d7c421648f1b100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e946e2c6a8af725483f811c5c09c59784abd9d74000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007eade43baa49352bee42ce3df39c186abceab980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031a265f9cc16ac506eedc1faf5241acf56926e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010a6204681076ea7bc0e70c8b8950bb2f1e8e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000393a6464d97a7137f9974275a211eddd9d60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000179917e47000d9c1022ce82923712c7684000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ce30004199234e8f0efabb15711c9724000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000150b078a1086eaaafaff8b1f311d6dde0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000168fb1c653f9980dc019da00aba8d60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa1ccbbbff05efdafc417d48fc590000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068b288c29e12499526564573e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028cfd30ba513f478b63ee61ad000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd49b60a5bb2f44dcbdccbb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f0b516ebca566d275ecf8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fbd470e110d360bec0e 0x45ece237d14cdaa61151f5e078f4f9945fd2c5fe497b7eb90d52bc3b96da618040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000909896dddbe4f8923659ed151766e5122c822d9affbdce5302f4b7f3b6d78b8e6c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000301a4ee5f12d20995af77baaafc220d1da81693957226e4920adce7ceb15d64763000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062a94d0c8e85d97976a154268cff3f57b79f3556d549f5b381d07d14b8b073987800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000258332a31cb120247f01efd29947f69fabb8093218132468ae8725d2ce60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006835249f8c546009fedac404b27847f21320a60aba30e001a177d5b248ff1ad6c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a3b69c8c0a38b1d5dd3c4f64d5f88e49993cf218c0937e53024588e4a0e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041acf92119161459a36467e79f393f98956c5a21f07cb84fa3a4f77e04cbc788800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000545f34d7f1da65e81c6a91b5072fe6004b81717c789c4a5ca60c85bbaf200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001afe0fb6238b775496f1c9a0551d5489b25d4311f58261911ca1f5b8163469730000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b773de03014df5f41582ffe3ae88ce558c1dba9f0ca5fe019a8b672474000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ac54d22b23e76ff6a9569b591d61c72fb9bd73ca59c4f6161b42014e15f288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000645ee65210bb4526b54430cdac1b32999ed3bf300bfe52fbbe2bd9be040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001928381ddaba0a54266c1c681ccbac723844703725821f648b0cd7acf55f96000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032adc27840393f7fd51aa74a65fbd43033b69aac20a416256504dc846800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d43d9813063fd875b020b6f0efa9655a465cc97c3c8750ea5fbb31e11ba80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000110d27e4eda3f5e81bfdad06d65a9f38f7e18bb5f9461856718947236000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000714f984809d6fbb49f4b9be3edfb9247920c4fd5b0266555fb1c290266a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004025234cbb1564eab3c9088c8ee593453d2e7ed42f3cd62d7655d8d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a1cd2612aa8512af4aca4770d0b153cc215d832746cea4c0823378f4300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ae55ccdf95f79fbb536257685bb62416b7405a2ecf6f77bc76d960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b486cecb899035c76930b2242ec5f510cb41c8f1191d704310059fc18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015e851443f669d88f7e61a462ff82dcfd65ba209215b2411d9ce0400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009eaf80e7e43a1afc8929a0c8d1f55dc442d05c2bdd407ccec2760fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002121ffa5ac999b7f93a7e760a6641e1715e1d0a0b1f3f6fbf0010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e7222a6f3a476f72bb58f40fbdd89bebb644fe1b3d2c02837f3900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000261d6c971db4c279227514036b396b33ef3e25d07b68075752000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003cfcd436d112447947ca6beae789f6afd0d61245b74c681a4bc80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002191220fd0c0c50b35050994d2836bd22dbbeffd7ba8af2280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ab11699c4320a89b3dc15007a458d62260e3645e2bfdf2a480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016ae6ba17620af3a623e0d3875cfcbd9b1b2525650905e90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009386dbeb871f5ea60da1f269093dda5461d72aa1c58ffe980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bbc4c386db23efd01ca1f5ade5c62832be05037ae7c32000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027eae430a02317ef784d5b28a649d8159058cf1202998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049e9a1cdff2fb923d3ff0267143ca448df4ccb9875d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085ca477dc3dce7b692be0853bfa91b52978ac4a54b50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015e0a6d33ff1ef5f319b901d60d902b7bfc5eecf98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001557b91aa4ee2d1e0b99002958188abe281954fe6a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c8184d49b958cbc2a46cde55ac0b88909fe897800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002891475a430e207205ff7d8dfbe273410c717368000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c057156672d364288d00929eadd4802501c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037c27dbe371b8e0a13563f97cbd84c005de060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014e653cb1cb472266ae8e49494fd8c8a6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000355a93470c9348c3d34dc7164e056e75e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017be191042e647f99c4afcba07fde24c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021cea1c049cb69a5bffdb257d62748c6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010325d438da9fdbd2014ebad681df40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d25ceabdbc317e7f87f0aee9f724000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005cf65ff8dba23af7968f02d2c3c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002afe7ecedf0c7b7afa90ff7d0800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d8520dfa5fbbea30255cffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033108aff54ec969bfe4c9c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e336fde3543a82b4b05 0x253bffb2665ed70b56873c8f9eba2b9c752a7dba46ee6815ea006fdd04439fc58a56c8c7d6a74f6c21963f1086ecb1833f6b7e1b6 0x4f26e90658f7f70421c3d7bc0932fb8948e60e2b3191363fff26cafce57687204710d9ed4a638af30a3f56f9d74a418a238d6e3f1,
  BSMonomPM.mk 56 0x202c4c0cafa514dd0 0x7e824e0b67f0bd12be9 true 0x36b443b7a51968033fc74aa9da37a98fdc85c93169a7a175dcd70000aa8e832a880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007128c62195929ef3725fe263d269873a37b89c8b2ad91f1b6a30a5f9889f303c8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025a8be734d1452f5740d1d2a7fecbfa015ff05d1f06f45919fd3060dc05b62900800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d464c6d7643b93e6cb0edb6c471825e3d332e673875b6771020d34cf71aeb3fb8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e073e5338590d0ef47b90dc266428a34ed129c258551bda78d48a22ce000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051a8c3794201855e9f6cafdac6e3cbda82e8e502cd0b3af6c5e1a20625dd43e4e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a4dee6d72e84c449625487519b34e53faa370266f1f3ac357d91847a184000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000337e886d17f916917fc5d39e1b40ea38f33baa13b1ceb87618ed05418ce07a5840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022a9442041819f209aa380b3d316247c2e0a7079f1fc9852d3fb31ac8620000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000152d8d2ee46ee986845243608ab04f9fbd03d59c88d3fd99204a3bd3af158da600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034d7af8fd028d9fb80cfc1a13d61f027df1e03880d515254b4f08fd2e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060660ba2ccf92827e74119a9072875a8f2548bb70c53fd133969cca791e82f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c9a9e4ab6649f8c80f84175f480b31d7801dc347db17728293c5a6d0c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013c55d79d0b9ab9855c9e2e2315cb85d2a77fa3809555dc5373107aa0374110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000175097480cbeab9bbb515ba60ff02fb874b021f5bd8f4386458f77bf5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003032f5a8c7c5b37c56d3e1f6d46a5d0b8862b1aa9f21af88839a202c33b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008197d32b251bb34557c4573ec623307e72a16874c1ef9ce766c382900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005941856a365224b64ef7ea78b7edc2ed2eeddfcef2b3bfdf060d09f66d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f6302f694bdedf844991a8982298bb8b73d87cb433e2545c2f011e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fa3784b3cdabc21c543e095e339ba0233edab2d1ff2e6de1ebb349a50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057b096ca40878eca8d87a629438bfe83257fc0a55252febc7fdf740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008ea7860780cd4b70c1c5e5dd9e75a66be997142e9d313b7257021b0c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b4e8c4838079de99a7e0083377cd1f432a4baecfafd3b24339f4a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007da58ac1dbe29176d5a969ab93eb8a59b41cb39e0827e745a8d25680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001184a8c0707e24e9d9e253e4af0d625beb1a2c7753762b320ab900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057a771219cfe47712b57d84d8025efba754e7fb3dc35584a3ef6400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000149da18da48f058b2fb0c45c63a05652a5460467a4c1c4fdeb40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000308814c1a8eeb27aac6c88bb38c24c2258a5201ffbba97b9c7d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000128d07956bb78eeb60ffc360e44e1d3f1593abd7cb17532f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000154dfa884dbfb207548b75831c7463e57a229d9ca415c56cdd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ccb7a1c465086cc64d6fdaa3913802569c51debec5f84c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000076256c0f693131afc1d1bbbd3c53e10b753005fc1ac2372800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c082bccce8189d543493944fcdf9d72b6bbfe17f54e200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002014bd63825fec66fce7c11efa0810c037fe0baf72d6a20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b589972948454a58c02c82fd90b8a93c4e8210cfff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006be3e8d52ed702277bad2befbbd4e7e136bc4e2c764000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d12933bbff8caeccd719cf97ed15bc3c84a46f918000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001140eeb1d08ed8092877ff61645074b746570b7b8a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e91a31451a523b6fb36044d3bf2330c05d1b210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020ca3aa0499cf95eba970dad246d5cf005236e10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000773f6c56166bc525e166cb024fe3963802fd200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cc91d121026fe69b930d36c86dc802ec6b2e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d312650ee558f6fa2a9a2fc0b70fa16fda00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a0c6a92322cf70d2aca2a34117e6092fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f3ae9f9e6dc73582e1aae12ba6790f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001997007b444377ebd4097f6ecca8b40200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a806f10b30d96e40cbb20dd2c007c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000959137d9fa19ccff51b22176758a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c68fa09881a5bce0d78ef7cce00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ce178f9bc222f55c5109fd06400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000916300e9008572198e1dcf400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002088e0782f8d5c91e7311e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b2820d3b8b8f9eda339 0x1befd3097433c2a09e4eca0dc753fbff42d65de82317a344db135b91e2b148768000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012ee2bb93a7cf1dbcdc4117e1e17494cc569180847c9debf2a590e40f3e97a6e1100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b60c080e97d0b221d01dffc4c18a4832436a8ef3b71aae7bf49cd51f1fd3ba0e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a470e36a02be43c8d972b9ab9c1100f189fc7268834d32595c2944bd3800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000555a72cf3a23527d1ad7db4711cfde548d464c0798103740a154e6632f10432d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b3d8b24f68453cea886638c1bdb670835eb7f54201703f3cb16e2e4bf280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044b8f8d3e3b90f283d546f2b508db32daf6db31b5f05b45f80e0c0de356d07274000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001541ce5b71282f2b229934a3ba9ec4c0eeaa20c91c91d66a0e0da065850000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022b09f6cd8674aaae2d959568cd9658973e73c4fad078acbee472cf93bf678310000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e8523dcff443b15de9e39aa2114950661060c3e9420f55fa818aa13ca800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bcb48a217e14649e8b5f3c07e42205f83539540773e6b38b0546a659c7da08c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033d73a0c5ae38011c5802ee1c33b5641d8d3f01efb3222290f3c0dfee48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d6259eea85053636b3bc719e93569c817edafa7c695b8a33be4fccfc119c2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022108dd09acb7f36044310f547505cf84738c4bcbc27d409e0ab37bfd200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ff466744ef65abcb60aea714078a1a43e84668ead7157c85e5bd38a5018c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e69b2930ef96710ee265a2bae7c1d9c07bf9060cc53f3707e54c199d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010f3909c635368332871e147c75b8be2a93e278d8e0817cf4707f6eeb920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000428f9e8edc041332e92c9a0bfff1494211c36f910e9988603e927dec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b89708b41df7906fd2714c5c84afc425e17f0375837b7a4369341399f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000da3db864555d37933bbad5dd63577d70c3fa34606a516e289b57620000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022c4e4b88437f0e4af4f47d0861b0fec533aea0b5edd30c3f98f3abd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020aa4d8a91b092125a924bf987cac8b3c740420d9e5caf77f5f4908000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002277deb80d94beeb71f0519cd83c92b904295d9170794e2e35820c8a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a4c925dc9b18238cbc8bcdbf8b6d4e5c913fc81b8da85d1357fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b01b8eb0e6814a1fb48743cf6addf09a8e16f416a5c4dbd47ec4f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ea2389af0e95a197ff17c67038e83a9146bc77e7474415326700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010c88dc5ee970c61722e06fc691cd084cc7dfca02529fb9a943fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050df6c0cd5cbfaae9b542ae5190106166d7e7ff2211f48ee0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000846e49ac47cfafa0857f3f832a9d7a984ae6a5e6e094954bf8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fb58abe3c3416f844e407e41c478460258f56789d3a8801000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033b1d96dcf3cd32837dc907236571c7d42da385aecf50238c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002674677af098a7b26ca0cb239219abb52e3a7376d906640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe0d3e814ba93807a88703a197adf61f424bf264bf25060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011b6d0bd004c5286e2515eb5468443b5c647f8bded458000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ccd983ef9ab139f81b35609368aa1edb52a141024b90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062c53871ce4a3529fd619e1a3cf54644d99fd4296a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b2d0c8c8d1d85a7b2ee9c3f50a99d69546f43a73cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019a9f825920f1b16cd08fdd22410a1a70c210bfef00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018bb349138343f39f20cbe7134b45e23fe51c1a08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004dd293372854c85714ec451400af829e27154d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280926f6af50f91a049ba1aea5a6211c3e742600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a6a86c4445fec1d5f9be62fae90397ef496e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002da0b90c7c03b3a44aa17a2e426fb7079b300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0586e971c16e37798164cabc60dceecb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022c748ddec977238f08e7b3f18ce411e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d95ae21308c89942ea209319021c42200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001094fd1d5b2d3f3e41d6241274920300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e80c890077f6cf0d9c9518c963400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000481c9e719b2e4ec762db37834540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001aa7ebf91b89d7d083acac93a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000917fd28f0af6a3d173baf550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000228ffa6d6dbe556f1b1b16000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b483fa239f4b8c6801d 0x3decc6705a853cb1bd2c5df0ede4fca0ab5ad22ff39ad0595632751288489a697aca8fef1f9b2e7ec0f9d4ac1bab326b1a39329d7 0x1d22712b04d4524db70e5a4dc8b3f0d805f2d73c7535983f9c9602e52002608a35d719ad8ed89d2806a8f0c929c83c990f7625e83,
  BSMonomPM.mk 56 0x1c06e3e2cfddf9c23 0x60ea794be10db0a7b9e true 0x187aa92a42aa115eabd6d732c714c2458a5a7be41383281e69840eab85d0d8755e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000109865bf4cc7ac82a2412a076c6360129b2125e068acfce024c55cd2c09d6455b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000341525de9578a28264ba67a14e6321a2a680ce4884cdcfccb8563fd2757b12840c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004aea5223cd10d50cac8d136364e800da71d1170e4242e529479e038faaf63bea800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b942eb2e507882a2e08017ee8da937486289ba00a1aeeed2299976fee8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c5d57f322eadc2f251f4e2c61f3e54b1430d679e7fd561500fb0778d4bacfbb400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032dd657ac25fccf99e3e7780d52b0754b372bfc15709191999ecfa05b480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e7faaa8b536937c001684902fafc22c8c13f2b829454ccf94a14b1f2027cb9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009d4a68932b7b1677b78f44b76dd5f1cc5c40de3803c7d47b5da0bf6fa600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a615e004cd38b58ca0cb85c1c7e0cc5e09e15a72164d4353260af10ea2ab9ec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd0a4796709737c8c1fad61a24e5d0c680f909b2bf7ee1445c895f2ad80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027fee89ac1bc31eee7a99f2885e5be9dfc218bfa50ea616d2cb3d1bf9ccd0c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac56ab86abef418f4d907f2f2f98bfcfe45be495a5c40f9485a9e9f7a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070f001cbb9322b0eac2e70f1b39ee8fd5d0f0036d3ce3ff54485ef1a73344000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005354c5afe4df0ff9f2ad0b6addd21ec09ff199c38fc84b5859d103d5800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000efd630f01a0964d8556fd678564f922cd78c4a4f974e6440497e229fec40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ace0fe652e97f33019f7281554bfd5ec061a4c0b48675ef831eddf8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000186795d794f9806e950a34f2e3ae2b181f7188d6edd6dbf4f88f404bde800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006037e0847c62c7ad680fd9250f699f69fc92db80a4c1b173aca4ed000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ee583f4a6f3a49b55ae6fb92b2fc353e5b5cb73921255b055262820c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f8faf68d7bdfe3f5de0ac292601d3810a49e51f4f558d7b8bffd28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001eba0da1e68539c97b435919d132119c6c371490323a97ca828241c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001db6cd2e7e53cd160d164da71f497dbb14df41ece5a0fefb75e6c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000182a8c07da103efc84d30aed4a2eb305c36a9e9f7f8a39ebde2fd8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a8e002698824369a270457a38e284dfa5653483ab4191c83cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f15c769210e98905162f122d583885a205b2c2b56208bd4c26180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e3299bc518e265aa4b2d8634d34046bd323efca1f1ca975580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077a675d5fd3ce0fc3390b0499128e19fb97aace48f149a493800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000263d6cd062ae7a2030464a12ee2c2f8cd6032547673b42de00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002efcea2b63544e576c00aaa1733f2e13ec9eda85df693cc28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000182b293f5c7614cb01b2b6e6b261de4f62008b41e7670f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e885710dbf18a4c291e64619175fe654ca0f46f22cf614000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ba0b7a13127168a4c105e9b84803ef1c2120c5dfef840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038165e9fa85ac2b7ffcf31f5f585ce0d67d31c3162fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004398e243b038dc57c3e35a50fb76fb5efdffedf6de00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a66407293bff31463053bd85a406c5dd0c81678528000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124b8b49633900ae391940b1150ae0fcb4f44b655000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000173b01e94f5fb2480d45d9a6a28368a9334113a7c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039c6689c870ecefdae5cc33056c8906c015bb700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025f74369b2efef4fe14b5ea4722980a6bc17240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080ea688e0e531fa31be55fc111df1f2cbda8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b9da715ae3424bcaf65561a062b1f9075080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c1e33a452d22290a74db3cde372d11ac70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021531989dde48e7d83e8c1ce426f655100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b6cbf6afaa2306d4840889e7b0c2e9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fb4c8c01c00b32c181c747120879a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006012dfc85518311dc06c80bc73870000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042031dd321b8f2fc8b222b5d4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001718f45535600cf30bb6880688000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e972c3ca132f9528bf907700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d24cd6312e943c9ab10880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fd5ea329744a851119 0x2fec5ff1a799c4c2425ddf638889cb836e20710bd008bfbda24447a9b2dc753710000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000632d34e6bac44cdbcbd5027314dd27b04a2cd747d41943e8847191c2540255e5400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002105d1629cebe407ea6926b43f7c236447e48f072859cd11f332810f4957d2076a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043cd366d467102f5cbe6233204eeb63b0ae4bf512905256b62449d3f00255a24c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009420e359c8213b334ede976bdfd96f3c0e1354cce5de8c423a69b98c600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047b3072bd0681184fd9132e6b959acfbeb31d226f3c8dcfd52ceeedc97a5d00ee8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001315b8b7cbb3a5ae290fe32ec9d2868e93abe8055b8733ec8c9467acf140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d40547f307eb0d064b15f5634b104ec871d45d4e747fb82ff61f4999b4fff6440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006491ccbcd4a2397deacee5617d31b1d8477e12b7cde7681c4f081e8850000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012a0fc308f4412907f8ebf1e8dec3ddb04874442f061500639cbdaf66978cde80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ca9f2c37c3d31f2752da11b610354640d345213375e20bc6119b63ab400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054e557f5030c6d5ad431db7ccb572b9574d4d21a6810684338b95d684f29d400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d05d4c14aaedf8cda3ef3e92d4751f7f756b133f39cfafe1ddc0e92e4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000116fbb1b69555f116bf86536d331c8b12df9c680092fc3174189a19a8c479d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e91e58636f1b27b2fb3beeb0d8eb4428150a1b2a8adcbc63ea2a676000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a947cb2fe626ae2410f23562257215564a9b93860eb31aa6de93c16e8ee0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003190b9b5fc46ee9b0de3318b89349f2aa81288840eed88c8710957e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f02df26055e5c771946cfcee0b3e4a417a402546a04e0c1661255c2a100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d400fb4e21fed200dd74360b678e2697b2ce812b49799ba26331e2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007143a90fbe0f5bfd707119f394304773f71fe239cf32713fbcd55ac9600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000283e79f3a5a8e9e0100581d48c9a1ec6eacef074083226a0b3b7100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ef568596428ba1a6e1966930bf13210353b810ecddb7812d045223b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000593d5ddea025b54320cba3ad417baebf122e30811a5c13290cf4600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007035e62912e86e862aa8970179203cb9da2dec975d50015ebd3d0ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000093546fdb748cf1d879a86eaf9354794ef966fad4ab9d48dac3b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e9a2f1251cdfa408563d8b83157019ab8011d6393327eb0bcf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b7848bd6de76312392a719d575c9b7209daede4b939e11853800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bbad2926e7ee96b5c74a7cd25466dc2b01f5b68ae8747bce1e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ade32341ed2f8fd3420ed145c71648e748b7a9b39ff99a82000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000134df5b644ce2e2970dc572169c096455727cdb5abdc699b2d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007dc8bce4222f3c16bcace5607d5d6b773a5fb13dd58c9b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006bbf9566439d47e3292e71da16e70788cfde14369e2c17c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004568605017b0669b73a501cc9760aeff1eda0b0f5cf9e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d7953bc189de30ffb3922db57b650ef03198fb886083c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d0ecb15f9774cf8d5d352b72925092e19474dcb5a3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063f25a741a79060315f68683e40202e22e89ce0d785000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000921b293843141e9898709a4d32a77963ec0cb5410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001021267b3384fda64f11940ddaa9222b2730b75b29000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021e09a0813583ddd1739c4dfe988590d3323115400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ef2df7b91af11896de8ddd0c0ad3dadf73078b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a5b74f7d2b5393ee7d4ccb223254f6d416be00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aa7da321ee37e13ae708a3b4ff551eaa1580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a6b7d52711cd083ff4609036c592e2365a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028497b15a8d02bca54c40080ec88ddfbf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c8c538175d0daae3201e43bdacfcd4d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001870362297edaace4b1b606ca4fde10e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008ffcd2f7d0c2d29e28e701965c17100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008baa6e92e43ec2cb67336f5f33980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034d28556e9868350f8786da281000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019d6c5072bec722a0a856f4c34000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b0311c87aa77ed560eb40a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a24560258b990e2ce3c4a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000932a4e16694817e3e0f 0x1987758b0240458969e94d0a183e35339724c0d20711bc2bd5e6b1a896a962c8207b9011968c7ceb750bd7b35f32e8f44dbe08191 0x36407d268caa6cf9ff555f5bd406a60e30a3b1e8edc8d9fcb4b1fa3e8926722c312f9f010efa9d13d7217d059b726fcc0694d0e39,
  BSMonomPM.mk 56 0x109ac431f8cbe44c6 0x69ba22e796b64af4511 true 0x1f9f828f0b61236d98db51bb8ced000947cb216fc9eedb64ab89f79a39127311f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041af582336fd7dcdaeb114cccc2c84b04926177c455e479d63b915e5d0b5e5088c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015f5fbd362a48139ca8486b86066da896a2bb02ac80e4977e1eb3de639801bb52500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d4be3c27bf9b6c1fe07d072e536a7d92b201b3eaab59ae825b26f4f44097e50d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c9a775412874c7448a057e01780dddb804946e5304e51ecd7995586a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000302583272753b1b16b31ed4eff159d94e5b543a0f17ad3baff6fc5b3ff178e58a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061f155789c3c3b7b306731c77164e4da580561d03d77da6520712e489c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e8fdcbebca307a752928f054af4defb8fbe11e9f52e9d8c168e19592d94f36f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000224d6128feb3bd1d1320e9c1ec0aa723e85b60cbf50726673571578f5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ca9d94a13471743710c45eb4a73ff52bd646eb897946505e5a5eadc516206c5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049617daff15973e3bfebcc22c81cafdb31e77c54bcf9ef280136cdcbf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a226d712912e8fae6f31a748fa3a2567e82bf945b182c74d2594d13119ee98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050049e8f2398ca68fa465b8af1556443c45d5fd5639b2842cd48de4280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0a14524afd727d95e24dbfab8bb23a2b7a19c8a88e3b45f7cc1e533221d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000337badd05dafd65566ad417c0da0549871fa7d0e8479e947c31e1291800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dad78f2527fafed0a04334806e8cde3c2baba7fee07ef46076a1d16c1e50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001555480767454ebb7a69fdd5cefd9303a60cf6c1e8c670011465fd7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037a8b0352e7cb07e6c6462af7ec7e8c9852947ab051dfde563981d9c86a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006078ce6e0ffeb4242711abbc6b62d1f764580ad1340686670447be0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050c1c02cd9586485ce6efe5f50405dd0ae1fc0b78a10e813740ff672c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001359266532b280f684e2300ced5785d7569537a3a6cd289e24a6980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005bc405f9f6c023616e4f24204fd2b3b75351d18293e56ecf769da2ad0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d4e0ba172da34e919d2018243f44f6c68823b4fdee01a3ac7b700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000525dd660a3525a4b2cdb68d6152fb85f4fecfcb29220605b05304a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ef30bac65ff06caa6aa0f377fff4249e523183ea9def2ed0460000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ab501fe7126a03d6246c05869e23d82d957abc4488f1120942d600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067c655a065705f94529d091bbf1f01c08d4aed6394adabb1940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000214d63d4835f8bbb3b2d5a1371741dd692d0bafc0f7e904c39c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067bf6e416da522939f3bc59176eebf348699575f82f5a4e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f05e093239b99a83e030f30308ca8169c688adea8a5d360890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f2ede1ae6b10d7cbacfed6ac05bdf967a02164d4d691b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055e1c2b931a67a75f6bcfdea2d1c5cef08f13fb17ab7ec4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e1b37830a73011730e2d7e23083809da1a8cae838afe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000181e2b90d1794b7d339302e14c2777ac52bbea04fe6754000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000145f898972f30c63d31e242a3c7e2bd7fbdf3f84b550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000542856870a310802c91ac5a0296939ba44972f892ad0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c27924cc427b598174ca7944a6adc5e93853b5c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e01ee27ccfcf09187d90b9aaa3c1848bcd19fa1e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a7c93dab24e6513a8d113581dbf668e701312ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bc7d8c2c01939ab9f40e70ba10f87ea6d8da0400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004aa4733cea1a1b894dca4a02129fe34d5769a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027a70d3d7d2a7f9dc15182b7d0ef523c5ad78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000918f75205d149fe487dd6c733dc393bf93800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026d5a0aea77d48094abae9f840cff24a27000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b945db102d3de970f9f2a61ab2a8c4a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000186a4f41e7998cd30407132ec8c50a9e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c496f27d89ae369d0aa454ac143680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008fe49488d0ae07c1bbb8dc49cc730000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035f9ca939ff59d336f0fe8974000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b31fb6f8125ae1a4569beccc800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000802da8c5bcc5a94d8eac70800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c5aafac393aed7550be4e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a185ab285bd4df4252d 0x102e973e280fcd85a0cac34839c25325e97cf1b21e0f84ab638b4c76cbdb1cd2c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b03575e7436a0b82ed95961ce02c7397ee56017a94dc57e7a565ee29e3c3b0064000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022b6980efc2e8c4db5d9092f886e8fa569e4e7e9116955505704af8ae33bb51cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000322c7447f02620d0f707c1e54a8b2b755aae97d52849f9e0b747596e7ddd94c680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000177e4c8e6cbbe8d9415f0e3a3185ab0d485e8a754d4ed141385f8d2f2280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028a60c05b26a686ae9651c37b8a654d70d7b7f43b100a2c912830db951b0d2a6c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010d3c9d0eba9c886f0defca9e4ead19897198c6f5091350ecb6d7c0ad9800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014a9c721fc2f6b745b713c6c4a90aeebd50f6a6e4749621c509fc9bb83097b180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000374a89f7f175be8d9ef19977cb0d613977f4d7752fef3661b4fa91077b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000714d770fe4987e37d01961c652160a8e33f3a46f07107528a6ddbc1a93b8dc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052721d6e869b9499e4ebe2529e72838e87d9e6317eea9f2f8931792030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b7f8a3aa71eaede00174770ce3369dd44ede83b3ff446f7f2ccd5b8f2e04a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000441f51ce9719c3d17fe7b136b95a5ef7e6dab5ff76b5434494e37087e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e55e6ba574c803c419c91ef5cdcbbc9d7f5da7675b0f03d5c3bb001063940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022deeda49d01a88ccccd561b52072c0369c1d58e9add98036dac2224000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a806c7a23759c991ce74a3e6edcf157393b525196f36d4f3e8e369f46560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bdd1ff4199ffe9118e3f8732b50f330e9b90ef9b2e2b8dfdc250bca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000114ade650d8cb5f2ec5a7ba4f52bd48d38edae796570fc51db8cf18d58800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d0209cbef5df4bd4bbc5fcaef9c71c978d8457e3fc52538db842a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000162ce55c1217aa2a10df2bcca3f16552ca31426f46e83bbb42d0c3dcc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b038adfdb8512fc0086e130529377dd9c49735cfcb0a5cffc1ce0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001660474f001df25dfd51cc533d892ff52d6fbb3398fe1dd93eb793860000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f7fbc2c4fb9429fd9f713f8f667bac04bd9338b0cb2934302e98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011e393bf7b06452d9fac9bca2bb048cf6dce36e0772e1734b244e100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000176d001ca7dbab618d9783fa48f0c3759c7f91f85c950d98c9b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b5fb3a5c5dd3ed8946871bc66da203e41c47de450b77a8d72cb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ad583398de52e49b52ed8ef633ea30f2d8efc44ce52ce4238000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c15b27457139d5acfc066f9e78c3a6fd636766083f9d2fec200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000176f7818112b68d91467c90d7de8d72bb22cecace1f18cd5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024fef4d4131b36f421db9ea89b68e77812c1dd07584eff7140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fa0ef862e8e708f8b03b7000976e861fb534e5a7388988000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bbba94eac2c7190a7c4f36a6598b3e19e41d174f5973420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ef68a51e82d9f442e2f38ee19944253b8bc227a3aa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e8af05adfe6103dc9267047ce8e083832ba164b83d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030b2437f08ca97c9cf5dd17d4eb3ba620a50fcc66c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008e3f013b0fbf1db100988caa0e6184745eb7e3b4f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000deae00cbf1b43d88810ff6e7c29a26f595f51c0400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014815a6fd206eccdcf8fa27f67ab06dd6cb9e3120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e6dda8154ea15257ade2cc25cc973b3b0b15a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022ac6519811238c7dfcd24dc9b87e16557d8a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d7adff1bc23a431dbca408734ba54b66d06000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002948987e67a9fcd47016bbb524c7152dd8e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ae0a46322cd73c4b35e05046fa5267a500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020b624f5573a5dfee9572b12a06ec6cfc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ad6113b1586c7e1280fea43f69d4f4400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff37db1aaa8a998b26d119ae09da9800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060045a668204f08b2f442fc650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044ce38293080ec4b5aafa85819c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017f722bd6154831beeb415af480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000086cc269b54a39dbd0dc159f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e7beda70a30c197118b840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008aa4f35729dc135e0be 0x23d09b893a15d055688cd61cebd09922088161795ee24eb6287b0fe2131542e3cb3969ed3f5c4fe749de49205be18c7c45bedd07b 0x10e0fb42e333493b7cba61179cefcb18cf47dea7bd817b0bbe91928d09600b3b0257fb8e1841f1e6514c4669b92d82daede92d6b2
]

private theorem c2_LHA_5_hne :
    (bsSlice 20 4 raw_sep_bpL_cH_2a_uvs).isEmpty = false := by decide +kernel

private theorem c2_LHA_5_hp0 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice 20 1 raw_sep_bpL_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt c2_LHA_5_r0) = true := by decide +kernel

private theorem c2_LHA_5_hp1 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice (20 + 1) 1 raw_sep_bpL_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt c2_LHA_5_r1) = true := by decide +kernel

private theorem c2_LHA_5_hp2 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice (20 + 2) 1 raw_sep_bpL_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt c2_LHA_5_r2) = true := by decide +kernel

private theorem c2_LHA_5_hp3 :
    bBSTube2DListEq (bsC2T2DSubFast10 false (bsSlice ((20 + 2) + 1) 1 raw_sep_bpL_cH_2a_uvs) raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a)
      (bsT2DListOfInt c2_LHA_5_r3) = true := by decide +kernel

private theorem c2_LHA_5_hpm :
    bBSMonomPMListEq (bsChunkPMsNeg litMctx56 20 4 raw_sep_bpL_cH_2a_uvs) c2_LHA_5_pms = true := by decide +kernel

private theorem c2_LHA_5_hs0 :
    bsCheckSliceFast 56 80 8 0 c2_LHA_5_pms ((c2_LHA_5_r0 ++ c2_LHA_5_r1) ++ (c2_LHA_5_r2 ++ c2_LHA_5_r3)) st_LHA_ccc5.1 2241100242035 = true := by decide +kernel

private theorem c2_LHA_5_hs1 :
    bsCheckSliceFast 56 80 8 8 c2_LHA_5_pms ((c2_LHA_5_r0 ++ c2_LHA_5_r1) ++ (c2_LHA_5_r2 ++ c2_LHA_5_r3)) st_LHA_ccc5.1 442612966164 = true := by decide +kernel

private theorem c2_LHA_5_hs2 :
    bsCheckSliceFast 56 80 8 16 c2_LHA_5_pms ((c2_LHA_5_r0 ++ c2_LHA_5_r1) ++ (c2_LHA_5_r2 ++ c2_LHA_5_r3)) st_LHA_ccc5.1 17988781900 = true := by decide +kernel

private theorem c2_LHA_5_hs3 :
    bsCheckSliceFast 56 80 8 24 c2_LHA_5_pms ((c2_LHA_5_r0 ++ c2_LHA_5_r1) ++ (c2_LHA_5_r2 ++ c2_LHA_5_r3)) st_LHA_ccc5.1 302703141 = true := by decide +kernel

private theorem c2_LHA_5_hs4 :
    bsCheckSliceFast 56 80 8 32 c2_LHA_5_pms ((c2_LHA_5_r0 ++ c2_LHA_5_r1) ++ (c2_LHA_5_r2 ++ c2_LHA_5_r3)) st_LHA_ccc5.1 63835780 = true := by decide +kernel

private theorem c2_LHA_5_hs5 :
    bsCheckSliceFast 56 80 8 40 c2_LHA_5_pms ((c2_LHA_5_r0 ++ c2_LHA_5_r1) ++ (c2_LHA_5_r2 ++ c2_LHA_5_r3)) st_LHA_ccc5.1 30573991 = true := by decide +kernel

private theorem c2_LHA_5_hs6 :
    bsCheckSliceFast 56 80 8 48 c2_LHA_5_pms ((c2_LHA_5_r0 ++ c2_LHA_5_r1) ++ (c2_LHA_5_r2 ++ c2_LHA_5_r3)) st_LHA_ccc5.1 21028223 = true := by decide +kernel

private theorem c2_LHA_5_hs7 :
    bsCheckSliceFast 56 80 8 56 c2_LHA_5_pms ((c2_LHA_5_r0 ++ c2_LHA_5_r1) ++ (c2_LHA_5_r2 ++ c2_LHA_5_r3)) st_LHA_ccc5.1 12674078 = true := by decide +kernel

private theorem c2_LHA_5_hs8 :
    bsCheckSliceFast 56 80 8 64 c2_LHA_5_pms ((c2_LHA_5_r0 ++ c2_LHA_5_r1) ++ (c2_LHA_5_r2 ++ c2_LHA_5_r3)) st_LHA_ccc5.1 5351370 = true := by decide +kernel

private theorem c2_LHA_5_hs9 :
    bsCheckSliceFast 56 80 8 72 c2_LHA_5_pms ((c2_LHA_5_r0 ++ c2_LHA_5_r1) ++ (c2_LHA_5_r2 ++ c2_LHA_5_r3)) st_LHA_ccc5.1 1159887 = true := by decide +kernel

private theorem c2_LHA_5_hj :
    bsCheckConv80JoinFast c2_LHA_5_pms ((c2_LHA_5_r0 ++ c2_LHA_5_r1) ++ (c2_LHA_5_r2 ++ c2_LHA_5_r3)) st_LHA_ccc5 (2241100242035 + 442612966164) (17988781900 + 302703141) (63835780 + 30573991) (21028223 + 12674078) (5351370 + 1159887) = true := by decide +kernel

theorem cert_LHA_ccc5 :
    bTube2DEq (fStageC2Chunk false 20 4 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs)
      st_LHA_ccc5 = true :=
  cert_fStageC2Chunk_v10 false 20 raw_sep_bpL_cH_2a_uvs raw_sep_bpH_cH_2a_uvs lit_pURev_bpH_cH_2a
    c2_LHA_5_r0 c2_LHA_5_r1 c2_LHA_5_r2 c2_LHA_5_r3 c2_LHA_5_pms st_LHA_ccc5 2241100242035 442612966164 17988781900 302703141 63835780 30573991 21028223 12674078 5351370 1159887
    eq_pURev_bpH_cH_2a c2_LHA_5_hne c2_LHA_5_hp0 c2_LHA_5_hp1 c2_LHA_5_hp2 c2_LHA_5_hp3 c2_LHA_5_hpm c2_LHA_5_hs0 c2_LHA_5_hs1 c2_LHA_5_hs2 c2_LHA_5_hs3 c2_LHA_5_hs4 c2_LHA_5_hs5 c2_LHA_5_hs6 c2_LHA_5_hs7 c2_LHA_5_hs8 c2_LHA_5_hs9 c2_LHA_5_hj

end TruthMines.UnconditionalPrimeGaps
